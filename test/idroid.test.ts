import { expect, test } from "@playwright/test";
import zlib from "node:zlib";

import {
	AgentTree,
	PanelStreamParser,
	asciiJson,
	buttonRecord,
	crop,
	downscale,
	encodePng,
	isIdroidDeviceId,
	keyStrokes,
	keyboardKeyRecord,
	keyboardRecord,
	touchRecord,
	treeToElements,
} from "../src/idroid";

const u32 = (buf: Buffer, i: number) => buf.readUInt32LE(i * 4);

test("touch records are kernel/hostlink.h's 'IDTC': magic, finger, phase, x, y", () => {
	const rec = touchRecord(2, 0.25, 0.75, 1);
	expect(rec.length).toBe(20);
	expect(rec.subarray(0, 4).toString("ascii")).toBe("IDTC");
	expect(u32(rec, 1)).toBe(1);
	expect(u32(rec, 2)).toBe(2);
	expect(rec.readFloatLE(12)).toBeCloseTo(0.25);
	expect(rec.readFloatLE(16)).toBeCloseTo(0.75);
});

test("button and keyboard key records carry page, usage and down", () => {
	const button = buttonRecord(0x0c, 0xe9, true);
	expect(button.subarray(0, 4).toString("ascii")).toBe("IDKY");
	expect([u32(button, 1), u32(button, 2), u32(button, 3), u32(button, 4)]).toEqual([0x0c, 0xe9, 1, 0]);

	const key = keyboardKeyRecord(7, 0x04, false);
	expect(key.subarray(0, 4).toString("ascii")).toBe("IDKK");
	expect([u32(key, 1), u32(key, 2), u32(key, 3), u32(key, 4)]).toEqual([7, 0x07, 0x04, 0]);
});

test("a keyboard is attached with a DeviceInfo and detached with zeros", () => {
	const attach = keyboardRecord(7, true);
	expect(attach.length).toBe(8 + 180);
	expect(attach.subarray(0, 4).toString("ascii")).toBe("IDKB");
	expect(u32(attach, 1)).toBe(7);
	expect(u32(attach, 4) & 1).toBe(1);
	expect(attach.subarray(60, 79).toString("utf8")).toBe("mobile-mcp keyboard");

	const detach = keyboardRecord(7, false);
	expect(detach.length).toBe(188);
	expect(detach.subarray(8).every(b => b === 0)).toBe(true);
});

test("text becomes US keyboard strokes, shifted where needed", () => {
	expect(keyStrokes("Hi! 0")).toEqual([[0x0b, true], [0x0c, false], [0x1e, true], [0x2c, false], [0x27, false]]);
	expect(() => keyStrokes("привет")).toThrow(/only US keyboard characters/);
});

const header = (magic: string, a: number, b: number, c: number) => {
	const buf = Buffer.alloc(16);
	buf.write(magic, 0, "ascii");
	buf.writeUInt32LE(a, 4);
	buf.writeUInt32LE(b, 8);
	buf.writeUInt32LE(c, 12);
	return buf;
};

test("the stream parser skips 16-byte records and reassembles a frame split across chunks", () => {
	const pixels = Buffer.from([1, 2, 3, 255, 4, 5, 6, 255]);
	const stream = Buffer.concat([header("IDPW", 1, 60, 0), header("IDSR", 1, 0, 0), header("IDFB", 2, 1, 9), pixels]);
	const parser = new PanelStreamParser();
	const seen = [];
	for (let i = 0; i < stream.length; i += 5) {
		seen.push(...parser.push(stream.subarray(i, i + 5)));
	}

	expect(seen.length).toBe(1);
	expect(seen[0].width).toBe(2);
	expect(seen[0].height).toBe(1);
	expect([...seen[0].rgba]).toEqual([...pixels]);
});

test("pictures encode as an RGB PNG with the pixels in place", () => {
	const rgba = Buffer.from([10, 20, 30, 255, 40, 50, 60, 255, 70, 80, 90, 255, 100, 110, 120, 255]);
	const png = encodePng(rgba, 2, 2);
	expect(png.subarray(1, 4).toString("ascii")).toBe("PNG");
	expect(png.readUInt32BE(16)).toBe(2);
	expect(png.readUInt32BE(20)).toBe(2);
	expect(png[25]).toBe(2); // colour type RGB
	const idatAt = png.indexOf("IDAT");
	const length = png.readUInt32BE(idatAt - 4);
	const raw = zlib.inflateSync(png.subarray(idatAt + 4, idatAt + 4 + length));
	expect([...raw]).toEqual([0, 10, 20, 30, 40, 50, 60, 0, 70, 80, 90, 100, 110, 120]);
});

test("downscale averages the pixels each output pixel covers, crop keeps a region", () => {
	const rgba = Buffer.from([
		0, 0, 0, 255, 100, 100, 100, 255,
		200, 200, 200, 255, 100, 100, 100, 255,
	]);
	const small = downscale({ width: 2, height: 2, rgba }, 1, 1);
	expect([...small.rgba]).toEqual([100, 100, 100, 255]);
	const part = crop({ width: 2, height: 2, rgba }, 1, 1, 5, 5);
	expect(part.width).toBe(1);
	expect(part.height).toBe(1);
	expect([...part.rgba]).toEqual([100, 100, 100, 255]);
});

test("tree nodes become screen elements: text or controls, on screen, without repeats", () => {
	const node = (i: number, type: string, extra: object) => ({
		i, parent: -1, depth: 0, type, traits: [], rect: { x: 10.4, y: 20.6, width: 100, height: 44 }, enabled: true, pid: 5, ...extra,
	});
	const tree: AgentTree = {
		ok: true,
		screen: { width: 390, height: 844, scale: 3 },
		apps: [{ pid: 5, bundleId: "com.apple.Preferences", name: "Settings", nodes: 6 }],
		truncated: false,
		nodes: [
			node(0, "Other", {}),
			node(1, "Button", { label: "Wi-Fi" }),
			node(2, "Button", { label: "Wi-Fi" }),
			node(3, "Switch", { label: "Airplane Mode", value: "1" }),
			node(4, "StaticText", { label: "Hidden", offscreen: true }),
			node(5, "TextField", { enabled: false, focused: true }),
			node(6, "Image", { label: "lightbulb", parent: 1 }),
			node(7, "StaticText", { label: "Wi-Fi", parent: 1 }),
			node(8, "StaticText", { label: "Verse of the day, Psalm 46:1" }),
			node(9, "StaticText", { label: "Psalm 46:1", parent: 8 }),
		],
	};
	const elements = treeToElements(tree);
	expect(elements.map(e => e.label)).toEqual(["Wi-Fi", "Airplane Mode", undefined, "Verse of the day, Psalm 46:1"]);
	expect(elements[0].rect).toEqual({ x: 10, y: 21, width: 100, height: 44 });
	expect(elements[1].checked).toBe(true);
	expect(elements[2].enabled).toBe(false);
	expect(elements[2].focused).toBe(true);
});

test("iDroid device ids are prefixed", () => {
	expect(isIdroidDeviceId("idroid:R58N20ABCDE")).toBe(true);
	expect(isIdroidDeviceId("R58N20ABCDE")).toBe(false);
});

test("agent requests are JSON in ASCII, with no byte a text pipe would change", () => {
	const line = asciiJson({ cmd: "type", text: "Привет 😀\u001a\r\n" });
	expect(/^[\x20-\x7e]*$/.test(line)).toBe(true);
	expect(JSON.parse(line).text).toBe("Привет 😀\u001a\r\n");
});
