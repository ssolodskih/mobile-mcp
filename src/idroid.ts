import { ChildProcess, execFileSync, spawn } from "node:child_process";
import path from "node:path";
import zlib from "node:zlib";

import { getAdbPath } from "./android";
import { MobilecliDevice } from "./mobilecli";
import { ActionableError, Button, ForegroundApp, GesturePoint, InstalledApp, LaunchAppOptions, Orientation, Robot, ScreenElement, ScreenSize, ScreenshotOptions, SwipeDirection } from "./robot";
import { validatePackageName } from "./utils";

// iOS running inside iDroid (https://github.com/tiann/iDroid) on an Android phone.
//
// Two channels, both reached over adb as the iDroid app's own user (`run-as`, the app is
// debuggable), so nothing listens on a port any other app on the phone could connect to:
// - iDroid's panel link (files/panel.sock): touches, buttons, a hardware keyboard and the
//   screen's pictures, in the iOS panel's own coordinates (0..1 across the panel);
// - iDroid's automation daemon inside iOS (guest/automation, docs/automation.md in iDroid):
//   the accessibility tree of the apps on screen, the installed apps, launching and ending
//   them, opening URLs, typing into the focused field.

export const IDROID_DEVICE_PREFIX = "idroid:";
const PACKAGE = "dev.idroid.panel";
const PANEL_SOCKET = "files/panel.sock";
export const AGENT_SOCKET = "files/root/private/var/mobile/Library/idroid-automation/automation.sock";
const AGENT_TIMEOUT = 30_000;
const FRAME_TIMEOUT = 20_000;
const SETUP_HINT = "This iDroid has no automation daemon: update the iDroid app, then start iOS again.";

export const isIdroidDeviceId = (deviceId: string): boolean => deviceId.startsWith(IDROID_DEVICE_PREFIX);

const sleep = (ms: number) => new Promise(resolve => setTimeout(resolve, ms));

// a panel link record's magic: four ASCII letters read as a little-endian u32
const magic = (s: string): number => (s.charCodeAt(0) | s.charCodeAt(1) << 8 | s.charCodeAt(2) << 16 | s.charCodeAt(3) << 24) >>> 0;

const MAGIC = {
	frame: magic("IDFB"),
	touch: magic("IDTC"),
	key: magic("IDKY"),
	keyboard: magic("IDKB"),
	keyboardKey: magic("IDKK"),
	sensor: magic("IDSN"),
	noPictures: magic("IDNP"),
};

const enum Phase { Down = 0, Move = 1, Up = 2 }

const record = (...words: Array<{ u32: number } | { f32: number }>): Buffer => {
	const buf = Buffer.alloc(words.length * 4);
	words.forEach((w, i) => {
		if ("u32" in w) {
			buf.writeUInt32LE(w.u32 >>> 0, i * 4);
		} else {
			buf.writeFloatLE(w.f32, i * 4);
		}
	});
	return buf;
};

export const touchRecord = (phase: number, x: number, y: number, finger = 0): Buffer =>
	record({ u32: MAGIC.touch }, { u32: finger }, { u32: phase }, { f32: x }, { f32: y });

export const buttonRecord = (page: number, usage: number, down: boolean): Buffer =>
	record({ u32: MAGIC.key }, { u32: page }, { u32: usage }, { u32: down ? 1 : 0 }, { u32: 0 });

export const keyboardKeyRecord = (slot: number, usage: number, down: boolean): Buffer =>
	record({ u32: MAGIC.keyboardKey }, { u32: slot }, { u32: 0x07 }, { u32: usage }, { u32: down ? 1 : 0 });

// 'IDKB', slot, then kernel/hostlink.h's DeviceInfo (180 bytes); all zero detaches the slot
export const keyboardRecord = (slot: number, attach: boolean): Buffer => {
	const buf = Buffer.alloc(8 + 180);
	buf.writeUInt32LE(MAGIC.keyboard, 0);
	buf.writeUInt32LE(slot, 4);
	if (attach) {
		buf.writeUInt32LE(0x1209, 8); // vendor (pid.codes)
		buf.writeUInt32LE(0x0001, 12); // product
		buf.writeUInt32LE(0x1 | 0x8 | 0xff00, 16); // present, USB, has modifiers E0..E7
		buf.write("mobile-mcp-keyboard", 20, 39, "utf8");
		buf.write("mobile-mcp keyboard", 60, 127, "utf8");
	}

	return buf;
};

const sensorRecord = (sensor: number, x: number, y = 0, z = 0): Buffer =>
	record({ u32: MAGIC.sensor }, { u32: sensor }, { f32: x }, { f32: y }, { f32: z });

// HID keyboard usages (page 7) for a US layout: character -> [usage, shift]
const HID_KEYS: Record<string, [number, boolean]> = (() => {
	const map: Record<string, [number, boolean]> = {};
	for (let i = 0; i < 26; i++) {
		map[String.fromCharCode(97 + i)] = [0x04 + i, false];
		map[String.fromCharCode(65 + i)] = [0x04 + i, true];
	}

	"1234567890".split("").forEach((c, i) => {
		map[c] = [0x1e + i, false];
	});
	"!@#$%^&*()".split("").forEach((c, i) => {
		map[c] = [0x1e + i, true];
	});
	const pairs: Array<[string, string, number]> = [
		["-", "_", 0x2d], ["=", "+", 0x2e], ["[", "{", 0x2f], ["]", "}", 0x30], ["\\", "|", 0x31],
		[";", ":", 0x33], ["'", "\"", 0x34], ["`", "~", 0x35], [",", "<", 0x36], [".", ">", 0x37], ["/", "?", 0x38],
	];
	for (const [plain, shifted, usage] of pairs) {
		map[plain] = [usage, false];
		map[shifted] = [usage, true];
	}

	map["\n"] = [0x28, false];
	map["\t"] = [0x2b, false];
	map[" "] = [0x2c, false];
	return map;
})();

const HID_ENTER = 0x28;
const HID_BACKSPACE = 0x2a;
const HID_LEFT_SHIFT = 0xe1;
const KEYBOARD_SLOT = 7;

export const keyStrokes = (text: string): Array<[number, boolean]> => {
	const out: Array<[number, boolean]> = [];
	for (const ch of text) {
		const key = HID_KEYS[ch];
		if (!key) {
			throw new ActionableError(`Cannot type "${ch}" on iDroid yet: only US keyboard characters (ASCII) can be typed`);
		}

		out.push(key);
	}

	return out;
};

// ---------------------------------------------------------------------------------------
// pictures

const CRC_TABLE = (() => {
	const table = new Uint32Array(256);
	for (let n = 0; n < 256; n++) {
		let c = n;
		for (let k = 0; k < 8; k++) {
			c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
		}

		table[n] = c >>> 0;
	}

	return table;
})();

const crc32 = (buf: Buffer): number => {
	let c = 0xffffffff;
	for (let i = 0; i < buf.length; i++) {
		c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
	}

	return (c ^ 0xffffffff) >>> 0;
};

const pngChunk = (type: string, data: Buffer): Buffer => {
	const head = Buffer.alloc(8);
	head.writeUInt32BE(data.length, 0);
	head.write(type, 4, "ascii");
	const crc = Buffer.alloc(4);
	crc.writeUInt32BE(crc32(Buffer.concat([head.subarray(4), data])), 0);
	return Buffer.concat([head, data, crc]);
};

// an RGB PNG of RGBA pixels (alpha dropped, the panel is opaque)
export const encodePng = (rgba: Buffer, width: number, height: number): Buffer => {
	const row = width * 3 + 1;
	const raw = Buffer.alloc(row * height);
	for (let y = 0; y < height; y++) {
		let o = y * row + 1;
		let i = y * width * 4;
		for (let x = 0; x < width; x++) {
			raw[o++] = rgba[i];
			raw[o++] = rgba[i + 1];
			raw[o++] = rgba[i + 2];
			i += 4;
		}
	}

	const ihdr = Buffer.alloc(13);
	ihdr.writeUInt32BE(width, 0);
	ihdr.writeUInt32BE(height, 4);
	ihdr[8] = 8; // bit depth
	ihdr[9] = 2; // RGB
	return Buffer.concat([
		Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
		pngChunk("IHDR", ihdr),
		pngChunk("IDAT", zlib.deflateSync(raw, { level: 6 })),
		pngChunk("IEND", Buffer.alloc(0)),
	]);
};

export interface Picture {
	width: number;
	height: number;
	rgba: Buffer;
}

// part of a picture, in its pixels
export const crop = (pic: Picture, x: number, y: number, width: number, height: number): Picture => {
	const x0 = Math.max(0, Math.min(pic.width - 1, Math.round(x)));
	const y0 = Math.max(0, Math.min(pic.height - 1, Math.round(y)));
	const w = Math.max(1, Math.min(pic.width - x0, Math.round(width)));
	const h = Math.max(1, Math.min(pic.height - y0, Math.round(height)));
	const out = Buffer.alloc(w * h * 4);
	for (let row = 0; row < h; row++) {
		pic.rgba.copy(out, row * w * 4, ((y0 + row) * pic.width + x0) * 4, ((y0 + row) * pic.width + x0 + w) * 4);
	}

	return { width: w, height: h, rgba: out };
};

// a smaller picture, each pixel the average of the ones it covers
export const downscale = (pic: Picture, width: number, height: number): Picture => {
	if (width >= pic.width && height >= pic.height) {
		return pic;
	}

	const out = Buffer.alloc(width * height * 4);
	const sx = pic.width / width;
	const sy = pic.height / height;
	for (let y = 0; y < height; y++) {
		const y0 = Math.floor(y * sy);
		const y1 = Math.max(y0 + 1, Math.floor((y + 1) * sy));
		for (let x = 0; x < width; x++) {
			const x0 = Math.floor(x * sx);
			const x1 = Math.max(x0 + 1, Math.floor((x + 1) * sx));
			let r = 0, g = 0, b = 0, a = 0, n = 0;
			for (let yy = y0; yy < y1; yy++) {
				let i = (yy * pic.width + x0) * 4;
				for (let xx = x0; xx < x1; xx++) {
					r += pic.rgba[i];
					g += pic.rgba[i + 1];
					b += pic.rgba[i + 2];
					a += pic.rgba[i + 3];
					i += 4;
					n++;
				}
			}

			const o = (y * width + x) * 4;
			out[o] = r / n;
			out[o + 1] = g / n;
			out[o + 2] = b / n;
			out[o + 3] = a / n;
		}
	}

	return { width, height, rgba: out };
};

// Reads the panel link's server-to-client records: 16-byte headers, a frame ('IDFB') followed by
// width * height * 4 bytes of RGBA. Records this client never opted into (cursor, colour
// matrix) carry payloads too, but are not sent to it.
export class PanelStreamParser {
	private chunks: Buffer[] = [];
	private length = 0;

	public push(chunk: Buffer): Picture[] {
		this.chunks.push(chunk);
		this.length += chunk.length;
		const frames: Picture[] = [];
		for (;;) {
			if (this.length < 16) {
				break;
			}

			const head = this.peek(16);
			const kind = head.readUInt32LE(0);
			const payload = kind === MAGIC.frame ? head.readUInt32LE(4) * head.readUInt32LE(8) * 4 : 0;
			if (this.length < 16 + payload) {
				break;
			}

			const whole = this.take(16 + payload);
			if (kind === MAGIC.frame) {
				frames.push({ width: head.readUInt32LE(4), height: head.readUInt32LE(8), rgba: whole.subarray(16) });
			}
		}

		return frames;
	}

	private peek(n: number): Buffer {
		if (this.chunks[0].length < n) {
			this.chunks = [Buffer.concat(this.chunks)];
		}

		return this.chunks[0].subarray(0, n);
	}

	private take(n: number): Buffer {
		const all = this.chunks.length === 1 ? this.chunks[0] : Buffer.concat(this.chunks);
		const out = all.subarray(0, n);
		const rest = all.subarray(n);
		this.chunks = rest.length ? [rest] : [];
		this.length = rest.length;
		return out;
	}
}

// ---------------------------------------------------------------------------------------
// the accessibility tree

export interface AgentNode {
	i: number;
	parent: number;
	depth: number;
	type: string;
	label?: string;
	value?: string;
	identifier?: string;
	hint?: string;
	traits: string[];
	rect: { x: number; y: number; width: number; height: number };
	enabled: boolean;
	selected?: boolean;
	focused?: boolean;
	offscreen?: boolean;
	app?: string;
	pid: number;
}

export interface AgentTree {
	ok: boolean;
	screen: { width: number; height: number; scale: number };
	apps: Array<{ pid: number; bundleId: string; name: string; nodes: number }>;
	nodes: AgentNode[];
	truncated: boolean;
}

const INTERACTIVE_TYPES = new Set(["Button", "TextField", "SecureTextField", "SearchField", "Switch", "Slider", "Link", "Key", "TabBar"]);

// The elements worth showing a model: anything with text, and controls even without it.
// Containers that only repeat their single child's text are left out.
export const treeToElements = (tree: AgentTree): ScreenElement[] => {
	const out: ScreenElement[] = [];
	const seen = new Set<string>();
	for (const node of tree.nodes) {
		if (node.offscreen) {
			continue;
		}

		const hasText = !!(node.label || node.value || node.identifier);
		if (!hasText && !INTERACTIVE_TYPES.has(node.type)) {
			continue;
		}

		// a button's own text and icon come again as its children: the button's label says it
		const parent = node.parent >= 0 ? tree.nodes[node.parent] : undefined;
		if (parent && parent.label && INTERACTIVE_TYPES.has(parent.type) && !INTERACTIVE_TYPES.has(node.type)) {
			continue;
		}

		// a text that reads its children's texts together: the children are in it
		if (parent && parent.type === "StaticText" && node.type === "StaticText" && node.label && parent.label?.includes(node.label)) {
			continue;
		}

		const rect = {
			x: Math.round(node.rect.x),
			y: Math.round(node.rect.y),
			width: Math.round(node.rect.width),
			height: Math.round(node.rect.height),
		};
		const key = `${node.type}|${node.label}|${node.value}|${node.identifier}|${rect.x},${rect.y},${rect.width},${rect.height}`;
		if (seen.has(key)) {
			continue;
		}

		seen.add(key);
		const element: ScreenElement = {
			type: node.type,
			// a row's switch has no label of its own: the row's is its
			label: node.label ?? (INTERACTIVE_TYPES.has(node.type) && parent && INTERACTIVE_TYPES.has(parent.type) ? parent.label : undefined),
			value: node.value,
			identifier: node.identifier,
			rect,
		};
		if (node.focused) {
			element.focused = true;
		}

		if (node.selected) {
			element.selected = true;
		}

		if (node.type === "Switch" && node.value !== undefined) {
			element.checked = node.value === "1";
		}

		if (!node.enabled) {
			element.enabled = false;
		}

		out.push(element);
	}

	return out;
};

// ---------------------------------------------------------------------------------------
// adb

const adbArgs = (serial: string, args: string[]): string[] => ["-s", serial, ...args];

const adbText = (serial: string, args: string[], timeout = 15_000): string =>
	execFileSync(getAdbPath(), adbArgs(serial, args), { timeout, maxBuffer: 16 * 1024 * 1024 }).toString();

// Connections to Unix sockets in the app's private directory, as the app's user. Windows'
// adb runs `adb shell` stdin and stdout as text (\n becomes \r\n going out, a 0x1a byte ends
// the input coming in), so binary goes through exec-in and exec-out, which are raw both there
// and everywhere else; `shell -T` carries the agent's JSON lines, kept to ASCII.
const runAs = (command: string): string => `run-as ${PACKAGE} ${command}`;

const spawnAdb = (serial: string, args: string[]): ChildProcess =>
	spawn(getAdbPath(), adbArgs(serial, args), { stdio: ["pipe", "pipe", "pipe"], windowsHide: true });

// text lines both ways
const openTextSocket = (serial: string, socketPath: string): ChildProcess =>
	spawnAdb(serial, ["shell", "-T", runAs(`nc -U ${socketPath}`)]);

// raw bytes in, whatever comes back is thrown away on the phone
const openInputSocket = (serial: string, socketPath: string): ChildProcess =>
	spawnAdb(serial, ["exec-in", runAs(`sh -c 'nc -U ${socketPath} >/dev/null'`)]);

// raw bytes out
const openOutputSocket = (serial: string, socketPath: string): ChildProcess =>
	spawnAdb(serial, ["exec-out", runAs(`nc -U ${socketPath}`)]);

// JSON with every character outside ASCII escaped, which a text pipe cannot mangle
export const asciiJson = (value: unknown): string =>
	JSON.stringify(value).replace(/[\u007f-\uffff]/g, ch => `\\u${ch.charCodeAt(0).toString(16).padStart(4, "0")}`);

const explainSocketError = (stderr: string, what: string): ActionableError => {
	const text = stderr.trim();
	if (/not debuggable|unknown package|is unknown/i.test(text)) {
		return new ActionableError(`Cannot reach iDroid's files with run-as (${text}). The iDroid app must be installed and debuggable.`);
	}

	if (/No such file|Connection refused|ECONNREFUSED/i.test(text)) {
		return what === "agent"
			? new ActionableError(`iDroid's automation daemon is not running inside iOS. ${SETUP_HINT}`)
			: new ActionableError("iOS is not running in iDroid (no panel link). Open the iDroid app and wait for the Home Screen.");
	}

	if (/unknown option|invalid option|usage:/i.test(text)) {
		return new ActionableError(`The phone's nc cannot open Unix sockets (${text}).`);
	}

	return new ActionableError(`iDroid ${what} connection closed${text ? `: ${text}` : ""}`);
};

// One long-lived connection to the agent; requests carry ids, answers come back in order.
class AgentClient {
	private child: ChildProcess | null = null;
	private pending = new Map<number, { resolve: (v: any) => void; reject: (e: Error) => void; timer: NodeJS.Timeout }>();
	private nextId = 1;
	private buffer = "";
	private stderr = "";

	public constructor(private readonly serial: string) {}

	public request<T = any>(req: Record<string, unknown>, timeoutMs = AGENT_TIMEOUT): Promise<T> {
		const child = this.ensure();
		const id = this.nextId++;
		return new Promise<T>((resolve, reject) => {
			const timer = setTimeout(() => {
				this.pending.delete(id);
				reject(new ActionableError(`iDroid's automation daemon did not answer "${req.cmd}" in ${timeoutMs / 1000} s`));
			}, timeoutMs);
			this.pending.set(id, { resolve, reject, timer });
			child.stdin!.write(asciiJson({ ...req, id }) + "\n");
		}).then(answer => {
			const a = answer as any;
			if (!a || a.ok !== true) {
				throw new ActionableError(`iDroid automation: ${a?.error ?? "no answer"}`);
			}

			return answer;
		});
	}

	public close(): void {
		this.child?.kill();
		this.child = null;
	}

	private ensure(): ChildProcess {
		if (this.child) {
			return this.child;
		}

		const child = openTextSocket(this.serial, AGENT_SOCKET);
		this.child = child;
		this.buffer = "";
		this.stderr = "";
		child.stdout!.setEncoding("utf8");
		child.stdout!.on("data", (chunk: string) => {
			this.buffer += chunk;
			let nl: number;
			while ((nl = this.buffer.indexOf("\n")) >= 0) {
				const line = this.buffer.slice(0, nl).replace(/\r+$/, "");
				this.buffer = this.buffer.slice(nl + 1);
				let answer: any;
				try {
					answer = JSON.parse(line);
				} catch {
					continue;
				}

				const waiter = this.pending.get(answer.id);
				if (waiter) {
					clearTimeout(waiter.timer);
					this.pending.delete(answer.id);
					waiter.resolve(answer);
				}
			}
		});
		child.stderr!.on("data", (chunk: Buffer) => {
			this.stderr += chunk.toString();
		});
		child.stdin!.on("error", () => {});
		const fail = (spawnError?: Error) => {
			if (this.child === child) {
				this.child = null;
			}

			const error = spawnError ? new ActionableError(`Cannot run adb: ${spawnError.message}`) : explainSocketError(this.stderr, "agent");
			for (const [id, waiter] of this.pending) {
				clearTimeout(waiter.timer);
				waiter.reject(error);
				this.pending.delete(id);
			}
		};
		child.on("exit", () => fail());
		child.on("error", err => fail(err));
		return child;
	}
}

// The panel link for input. It asks for no pictures the GPU's host shows itself (under
// hardware rendering: none at all) and throws away any it still gets.
class PanelInput {
	private child: ChildProcess | null = null;
	private stderr = "";

	public constructor(private readonly serial: string) {}

	public send(...records: Buffer[]): void {
		const child = this.ensure();
		child.stdin!.write(Buffer.concat(records));
	}

	public close(): void {
		this.child?.kill();
		this.child = null;
	}

	public lastError(): string {
		return this.stderr;
	}

	private ensure(): ChildProcess {
		if (this.child && this.child.exitCode === null) {
			return this.child;
		}

		const child = openInputSocket(this.serial, PANEL_SOCKET);
		this.child = child;
		this.stderr = "";
		child.stdout!.resume();
		child.stderr!.on("data", (chunk: Buffer) => {
			this.stderr += chunk.toString();
		});
		child.on("exit", () => {
			if (this.child === child) {
				this.child = null;
			}
		});
		child.on("error", () => {
			if (this.child === child) {
				this.child = null;
			}
		});
		child.stdin!.on("error", () => {});
		child.stdin!.write(record({ u32: MAGIC.noPictures }, { u32: 1 }, { u32: 0 }, { u32: 0 }, { u32: 0 }));
		return child;
	}
}

// One picture off a fresh panel link connection: the link sends the current one first.
const grabFrame = (serial: string): Promise<Picture> => new Promise((resolve, reject) => {
	const child = openOutputSocket(serial, PANEL_SOCKET);
	const parser = new PanelStreamParser();
	let stderr = "";
	let first = true;
	let done = false;
	const finish = (error: Error | null, pic?: Picture) => {
		if (done) {
			return;
		}

		done = true;
		clearTimeout(timer);
		child.kill();
		if (error) {
			reject(error);
		} else {
			resolve(pic!);
		}
	};

	const timer = setTimeout(() => finish(new ActionableError("iDroid sent no picture of the screen in time")), FRAME_TIMEOUT);
	child.stdout!.on("data", (chunk: Buffer) => {
		// exec-out has no stderr of its own: run-as's or nc's complaint arrives as the output
		if (first && chunk.length >= 2 && chunk.subarray(0, 2).toString("latin1") !== "ID") {
			stderr += chunk.toString();
			return;
		}

		first = false;
		const frames = parser.push(chunk);
		if (frames.length) {
			finish(null, frames[frames.length - 1]);
		}
	});
	child.stderr!.on("data", (chunk: Buffer) => {
		stderr += chunk.toString();
	});
	child.on("exit", () => finish(explainSocketError(stderr, "panel")));
	child.on("error", err => finish(new ActionableError(`Cannot run adb: ${err.message}`)));
	child.stdin!.on("error", () => {});
});

// ---------------------------------------------------------------------------------------
// devices

export class IdroidDeviceManager {
	// adb devices on which iDroid runs iOS: the app's process is up and its panel link is there
	public listDevices(): MobilecliDevice[] {
		let serials: string[];
		try {
			serials = execFileSync(getAdbPath(), ["devices"], { timeout: 10_000 }).toString()
				.split("\n")
				.map(line => line.trim().split(/\s+/))
				.filter(parts => parts.length >= 2 && parts[1] === "device")
				.map(parts => parts[0]);
		} catch {
			return [];
		}

		const devices: MobilecliDevice[] = [];
		for (const serial of serials) {
			try {
				const probe = adbText(serial, ["shell", `pidof ${PACKAGE} >/dev/null && run-as ${PACKAGE} sh -c 'test -S ${PANEL_SOCKET} && echo panel; cat files/root/System/Library/CoreServices/SystemVersion.plist 2>/dev/null' ; getprop ro.product.model`], 10_000);
				if (!probe.includes("panel")) {
					continue;
				}

				const version = /<key>ProductVersion<\/key>\s*<string>([^<]+)<\/string>/.exec(probe)?.[1] ?? "";
				const product = /<key>ProductName<\/key>\s*<string>([^<]+)<\/string>/.exec(probe)?.[1] ?? "iOS";
				const lines = probe.trim().split("\n");
				const model = lines[lines.length - 1].trim();
				devices.push({
					id: `${IDROID_DEVICE_PREFIX}${serial}`,
					name: `iDroid ${product} on ${model}`,
					platform: "ios",
					type: "real",
					version,
					state: "online",
				});
			} catch {
				// a phone without iDroid, or one that stopped answering
			}
		}

		return devices;
	}
}

// ---------------------------------------------------------------------------------------
// the robot

interface AgentInfo {
	screen: { width: number; height: number; scale: number };
	iosVersion: string;
	model: string;
}

export class IdroidRobot implements Robot {
	private readonly serial: string;
	private readonly agent: AgentClient;
	private readonly panel: PanelInput;
	private screen: ScreenSize | null = null;
	private refs = new Map<string, { x: number; y: number }>();

	public constructor(deviceId: string) {
		this.serial = deviceId.slice(IDROID_DEVICE_PREFIX.length);
		this.agent = new AgentClient(this.serial);
		this.panel = new PanelInput(this.serial);
	}

	public async getScreenSize(): Promise<ScreenSize> {
		if (!this.screen) {
			const info = await this.agent.request<AgentInfo>({ cmd: "info" });
			if (!info.screen || info.screen.width <= 0) {
				throw new ActionableError("iDroid's automation daemon cannot tell the screen size");
			}

			this.screen = { width: info.screen.width, height: info.screen.height, scale: info.screen.scale || 1 };
		}

		return this.screen;
	}

	// screen points -> 0..1 across the panel
	private async normalize(x: number, y: number): Promise<[number, number]> {
		const s = await this.getScreenSize();
		const clamp = (v: number) => Math.min(1, Math.max(0, v));
		return [clamp(x / s.width), clamp(y / s.height)];
	}

	private async gesture(points: Array<[number, number]>, durationMs: number, holdMs = 0): Promise<void> {
		const [x0, y0] = points[0];
		this.panel.send(touchRecord(Phase.Down, x0, y0));
		if (holdMs > 0) {
			await sleep(holdMs);
		}

		const steps = Math.max(1, Math.round(durationMs / 16));
		for (let k = 1; k <= steps; k++) {
			await sleep(durationMs / steps);
			const t = k / steps;
			const segment = Math.min(points.length - 2, Math.floor(t * (points.length - 1)));
			const local = t * (points.length - 1) - segment;
			const [ax, ay] = points[segment];
			const [bx, by] = points[segment + 1];
			this.panel.send(touchRecord(Phase.Move, ax + (bx - ax) * local, ay + (by - ay) * local));
		}

		const [xe, ye] = points[points.length - 1];
		this.panel.send(touchRecord(Phase.Up, xe, ye));
	}

	public async tap(x: number, y: number): Promise<void> {
		const [nx, ny] = await this.normalize(x, y);
		this.panel.send(touchRecord(Phase.Down, nx, ny));
		await sleep(60);
		this.panel.send(touchRecord(Phase.Up, nx, ny));
	}

	public async doubleTap(x: number, y: number): Promise<void> {
		await this.tap(x, y);
		await sleep(90);
		await this.tap(x, y);
	}

	public async longPress(x: number, y: number, duration: number): Promise<void> {
		const [nx, ny] = await this.normalize(x, y);
		this.panel.send(touchRecord(Phase.Down, nx, ny));
		await sleep(Math.max(100, duration));
		this.panel.send(touchRecord(Phase.Up, nx, ny));
	}

	public async swipe(direction: SwipeDirection): Promise<void> {
		const s = await this.getScreenSize();
		await this.swipeFromCoordinate(s.width / 2, s.height / 2, direction, Math.round(Math.min(s.width, s.height) * 0.6));
	}

	public async swipeFromCoordinate(x: number, y: number, direction: SwipeDirection, distance?: number): Promise<void> {
		const s = await this.getScreenSize();
		const d = distance || Math.round(Math.min(s.width, s.height) * 0.6);
		const end = {
			up: [x, y - d],
			down: [x, y + d],
			left: [x - d, y],
			right: [x + d, y],
		}[direction];
		const from = await this.normalize(x, y);
		const to = await this.normalize(end[0], end[1]);
		await this.gesture([from, to], 300);
	}

	public async drag(from: GesturePoint, to: GesturePoint, hold?: number): Promise<void> {
		const a = this.point(from);
		const b = this.point(to);
		await this.gesture([await this.normalize(a.x, a.y), await this.normalize(b.x, b.y)], 600, hold ?? 0);
	}

	private point(p: GesturePoint): { x: number; y: number } {
		if ("ref" in p) {
			const at = this.refs.get(p.ref);
			if (!at) {
				throw new ActionableError(`Unknown element ref ${p.ref}: list the elements on screen again`);
			}

			return at;
		}

		return p;
	}

	public async tapByRef(ref: string): Promise<void> {
		const p = this.point({ ref });
		await this.tap(p.x, p.y);
	}

	public async doubleTapByRef(ref: string): Promise<void> {
		const p = this.point({ ref });
		await this.doubleTap(p.x, p.y);
	}

	public async longPressByRef(ref: string, duration: number): Promise<void> {
		const p = this.point({ ref });
		await this.longPress(p.x, p.y, duration);
	}

	public async getElementsOnScreen(): Promise<ScreenElement[]> {
		const tree = await this.agent.request<AgentTree>({ cmd: "tree" });
		this.screen = { width: tree.screen.width, height: tree.screen.height, scale: tree.screen.scale || 1 };
		const elements = treeToElements(tree);
		this.refs.clear();
		elements.forEach((element, i) => {
			element.ref = `@e${i + 1}`;
			this.refs.set(element.ref, { x: element.rect.x + element.rect.width / 2, y: element.rect.y + element.rect.height / 2 });
		});
		return elements;
	}

	public async getRawUIHierarchy(): Promise<unknown> {
		return this.agent.request({ cmd: "tree", offscreen: true });
	}

	public async getScreenshot(options?: ScreenshotOptions): Promise<Buffer> {
		let pic = await grabFrame(this.serial);
		if (options?.clip) {
			const s = await this.getScreenSize();
			const k = pic.width / s.width;
			pic = crop(pic, options.clip.x * k, options.clip.y * k, options.clip.width * k, options.clip.height * k);
		}

		let factor = 1;
		if (options?.maxSize) {
			factor = Math.min(1, options.maxSize / Math.max(pic.width, pic.height));
		} else if (options?.scale) {
			factor = Math.min(1, options.scale);
		}

		if (factor < 1) {
			pic = downscale(pic, Math.max(1, Math.round(pic.width * factor)), Math.max(1, Math.round(pic.height * factor)));
		}

		return encodePng(pic.rgba, pic.width, pic.height);
	}

	public async listApps(): Promise<InstalledApp[]> {
		const answer = await this.agent.request<{ apps: Array<{ bundleId: string; name: string; hidden: boolean }> }>({ cmd: "apps" });
		return answer.apps.filter(app => !app.hidden).map(app => ({ packageName: app.bundleId, appName: app.name }));
	}

	public async getForegroundApp(): Promise<ForegroundApp> {
		const answer = await this.agent.request<{ bundleId: string; name: string }>({ cmd: "foreground" });
		return { packageName: answer.bundleId, appName: answer.name || answer.bundleId };
	}

	public async launchApp(packageName: string, options: LaunchAppOptions = {}): Promise<void> {
		validatePackageName(packageName);
		if (options.locale || (options.arguments ?? []).length || Object.keys(options.environment ?? {}).length) {
			throw new ActionableError("Launch options (locale, arguments, environment) are not supported on iDroid");
		}

		await this.agent.request({ cmd: "launch", bundleId: packageName });
	}

	public async terminateApp(packageName: string): Promise<void> {
		validatePackageName(packageName);
		await this.agent.request({ cmd: "terminate", bundleId: packageName });
	}

	// The way iDroid's own "Install in iOS" takes an IPA: pushed to the phone's Downloads,
	// opened in iDroid's installer through a content:// URI.
	public async installApp(appPath: string): Promise<void> {
		if (!/\.(ipa|tipa)$/i.test(appPath)) {
			throw new ActionableError("iDroid installs .ipa files (unencrypted builds) only");
		}

		const before = new Set((await this.listApps()).map(app => app.packageName));
		const name = `mobile-mcp-${Date.now()}${path.extname(appPath).toLowerCase()}`;
		const remote = `/sdcard/Download/${name}`;
		adbText(this.serial, ["push", appPath, remote], 300_000);
		adbText(this.serial, ["shell", "content", "call", "--method", "scan_file", "--uri", "content://media", "--arg", remote]);
		const row = adbText(this.serial, ["shell", `content query --uri content://media/external/file --projection _id:_data --where "_data LIKE '%${name}'"`]);
		const id = /_id=(\d+)/.exec(row)?.[1];
		if (!id) {
			throw new ActionableError(`Android's media store did not index ${remote}`);
		}

		adbText(this.serial, ["shell", "am", "start", "-a", "android.intent.action.VIEW", "-d", `content://media/external/file/${id}`,
			"-t", "application/octet-stream", "-n", `${PACKAGE}/.InstallActivity`, "--grant-read-uri-permission"]);
		const deadline = Date.now() + 180_000;
		while (Date.now() < deadline) {
			await sleep(3000);
			try {
				const now = await this.listApps();
				if (now.some(app => !before.has(app.packageName))) {
					return;
				}
			} catch {
				// iOS rebuilds its app list meanwhile
			}
		}

		throw new ActionableError("iDroid's installer started, but no new app showed up in 3 minutes. Look at the iDroid app for its message.");
	}

	public async uninstallApp(_bundleId: string): Promise<void> {
		throw new ActionableError("Uninstalling is not supported on iDroid yet: remove the app from the iOS Home Screen");
	}

	public async openUrl(url: string): Promise<void> {
		await this.agent.request({ cmd: "openurl", url });
	}

	private async withKeyboard(strokes: Array<[number, boolean]>): Promise<void> {
		this.panel.send(keyboardRecord(KEYBOARD_SLOT, true));
		await sleep(700);
		try {
			for (const [usage, shift] of strokes) {
				if (shift) {
					this.panel.send(keyboardKeyRecord(KEYBOARD_SLOT, HID_LEFT_SHIFT, true));
				}

				this.panel.send(keyboardKeyRecord(KEYBOARD_SLOT, usage, true));
				await sleep(12);
				this.panel.send(keyboardKeyRecord(KEYBOARD_SLOT, usage, false));
				if (shift) {
					this.panel.send(keyboardKeyRecord(KEYBOARD_SLOT, HID_LEFT_SHIFT, false));
				}

				await sleep(12);
			}

			await sleep(300);
		} finally {
			this.panel.send(keyboardRecord(KEYBOARD_SLOT, false));
		}
	}

	public async sendKeys(text: string): Promise<void> {
		// the agent inserts the text into the focused field through accessibility (any script);
		// where that does not take, a hardware keyboard types it (US characters only)
		let typed = false;
		let why = "";
		try {
			const answer = await this.agent.request<{ changed: boolean; secure: boolean }>({ cmd: "type", text });
			typed = answer.changed || answer.secure;
		} catch (error: any) {
			why = String(error?.message ?? error);
		}

		if (!typed) {
			let strokes: Array<[number, boolean]>;
			try {
				strokes = keyStrokes(text);
			} catch (error: any) {
				throw new ActionableError(why ? `${why}; ${error.message}` : error.message);
			}

			await this.withKeyboard(strokes);
		}
	}

	public async fillText(text: string): Promise<void> {
		const answer = await this.agent.request<{ changed: boolean }>({ cmd: "fill", text });
		if (!answer.changed) {
			throw new ActionableError("The focused field did not take the new text");
		}
	}

	public async pressButton(button: Button | string): Promise<void> {
		const consumer = (usage: number) => {
			this.panel.send(buttonRecord(0x0c, usage, true));
			return sleep(80).then(() => this.panel.send(buttonRecord(0x0c, usage, false)));
		};

		switch (button) {
			case "HOME":
				// an iPhone without a Home button: the swipe up from the bottom edge
				await this.gesture([[0.5, 0.998], [0.5, 0.55]], 220);
				return;
			case "APP_SWITCH":
				await this.gesture([[0.5, 0.998], [0.5, 0.7], [0.5, 0.62]], 600);
				return;
			case "BACK":
				// iOS has no Back button; most apps go back on a swipe from the left edge
				await this.gesture([[0.002, 0.5], [0.75, 0.5]], 300);
				return;
			case "VOLUME_UP":
				return consumer(0xe9);
			case "VOLUME_DOWN":
				return consumer(0xea);
			case "POWER":
			case "LOCK":
				return consumer(0x30);
			case "ENTER":
				return this.withKeyboard([[HID_ENTER, false]]);
			case "BACKSPACE":
				return this.withKeyboard([[HID_BACKSPACE, false]]);
			default:
				throw new ActionableError(`Button "${button}" is not supported on iDroid. Use HOME, BACK, APP_SWITCH, VOLUME_UP, VOLUME_DOWN, POWER, ENTER or BACKSPACE`);
		}
	}

	public async setOrientation(orientation: Orientation): Promise<void> {
		// which way up the phone is held, as UIDeviceOrientation numbers it (kernel/hostlink.h 'IDSN' 5)
		this.panel.send(sensorRecord(5, orientation === "portrait" ? 1 : 3));
		this.screen = null;
	}

	public async getOrientation(): Promise<Orientation> {
		// the app in front lays itself out across the screen as the interface is turned
		const answer = await this.agent.request<{ frame?: { width: number; height: number } }>({ cmd: "foreground" });
		return answer.frame && answer.frame.width > answer.frame.height ? "landscape" : "portrait";
	}
}
