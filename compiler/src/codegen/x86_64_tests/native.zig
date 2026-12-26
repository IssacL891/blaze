const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const x = @import("../x86_64.zig");
const x_module = @import("../x86_64/module.zig");
const a = std.testing.allocator;
const expect = std.testing.expect;
const Builder = ssa.SsaBuilder;
const fixtures = @import("fixtures.zig");
const builder = fixtures.builder;
const sumTo = fixtures.sumTo;
const has = fixtures.has;
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;
const math = std.math;
const lang = std.lang;

test "x86 native module covers every SSA opcode and rebases address patches" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const callee = try m.addFunction(a, try sumTo());
    var b = try builder("all_ops");
    defer b.deinit();
    const n = try b.param(0);
    const d = try b.constU64(3);
    _ = try b.argumentArea(.outgoing, 16, .system);
    const ptr = try b.stackAlloc(32, 16);
    _ = try b.strPtr(try m.addRodata(a, "x"), 1);
    _ = try b.globalAddr(24);
    _ = try b.threadAddr(2);
    const sym = try m.internExternSym(a, "symbol");
    _ = try b.externAddr(sym);
    _ = try b.gep(ptr, d, 2);
    try b.store8(ptr, n, 0);
    try b.store16(ptr, n, 2);
    try b.store32(ptr, n, 4);
    try b.store64(ptr, n, 8);
    _ = try b.load8(ptr, 0);
    _ = try b.load16(ptr, 2);
    _ = try b.load32(ptr, 4);
    _ = try b.load64(ptr, 8);
    try b.sfiStore8(n, d);
    try b.sfiStore64(n, d);
    _ = try b.sfiLoad8(n);
    _ = try b.sfiLoad64(n);
    _ = try b.call(callee, .u64, &.{n});
    _ = try b.callIndirect(try b.fnPtr(callee), .u64, &.{n});
    _ = try b.syscall(39, &.{});
    const packet = try b.load128(.u8x16, ptr, 0);
    try b.store128(ptr, try b.v128(.vxor128, packet, packet), 0);
    // Only the optimizer makes one, from an address and a distance as a load has them.
    const peeked = try b.load128(.u8x16, ptr, 0);
    b.insts.items(.op)[peeked] = .peek128;
    try b.store128(ptr, peeked, 16);
    _ = try b.vector(.vxor128, ptr, ptr, ptr);
    const fp = try b.reinterpret(n, .f64);
    const g = try b.constTyped(.f64, @bitCast(@as(f64, 3)));
    for (std.enums.values(ssa.Op)) |op| switch (op) {
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => _ = try b.select(.u64, try b.cmp(op, fp, g), d, n),
        .fadd, .fsub, .fmul, .fdiv => _ = try b.binop(op, .f64, fp, g),
        else => if (op.isCompare()) {
            _ = try b.select(.u64, try b.cmp(op, n, d), d, n);
        } else if (op.isBinary()) {
            _ = try b.binop(op, .u64, n, d);
        },
    };
    _ = try b.convertFloat(fp, .f32, false);
    _ = try b.fneg(fp);
    _ = try b.fsqrt(fp);
    _ = try b.convertFloat(n, .f64, true);
    _ = try b.convertFloat(n, .f64, false);
    _ = try b.convertFloat(fp, .u64, true);
    _ = try b.convertFloat(fp, .u64, false);
    _ = try b.memchr(ptr, n, d);
    _ = try b.atomicLoad(.u64, ptr);
    try b.atomicStore(.u64, ptr, n);
    _ = try b.atomicRmwAdd(.u64, ptr, n);
    _ = try b.atomicRmwSub(.u64, ptr, n);
    _ = try b.atomicRmwXchg(.u64, ptr, n);
    _ = try b.atomicRmwAnd(.u64, ptr, n);
    _ = try b.atomicRmwOr(.u64, ptr, n);
    _ = try b.atomicRmwXor(.u64, ptr, n);
    _ = try b.atomicCas(.u64, ptr, d, n);
    try b.atomicFence();
    // finish strips nop and copy. Install them after linearization.
    _ = try b.add(n, d);
    try b.ret(try b.add(n, d));
    const id = try m.addFunction(a, try b.finish());
    const insts = &m.functions.items[id].insts;
    insts.set(insts.len - 3, .{ .op = .nop, .ty = .void });
    // The unused operand of a copy can hold a borrow proof, so nothing of the addition may stay.
    insts.set(insts.len - 2, .{ .op = .copy, .ty = .u64, .lhs = insts.items(.lhs)[insts.len - 2] });
    var fault = try builder("fault");
    defer fault.deinit();
    try fault.trap();
    const fault_id = try m.addFunction(a, try fault.finish());
    var covered: std.EnumSet(ssa.Op) = .{};
    for (m.functions.items) |f| for (f.insts.items(.op)) |op| covered.insert(op);
    // A landing pad compiles, but its module needs a personality, which the tables name.
    var pads: ssa.Module = .{};
    defer pads.deinit(a);
    var caller = try builder("caller");
    defer caller.deinit();
    const returned = try caller.call(0, .u64, &.{try caller.param(0)});
    const normal = try caller.createBlock();
    const pad = try caller.createBlock();
    try caller.unwind(normal, pad);
    try caller.sealBlock(normal);
    try caller.sealBlock(pad);
    caller.switchToBlock(normal);
    try caller.ret(returned);
    caller.switchToBlock(pad);
    try caller.ret(try caller.reinterpret(try caller.caught(.cleanup), .u64));
    _ = try pads.addFunction(a, try caller.finish());
    for (pads.functions.items[0].insts.items(.op)) |op| covered.insert(op);
    try testing.expectError(error.NoUnwindTables, x.compileModule(a, &pads, .native));
    // A word of an ARM processor, here CRC32CX. `codegen/vendor.zig` makes none for x86-64, so it is refused, not
    // guessed at.
    var foreign: ssa.Module = .{};
    defer foreign.deinit(a);
    var word = try builder("arm_word");
    defer word.deinit();
    try word.ret(try word.encoded(@bitCast(@as(u32, 0x9ac05c00)), .u64, &.{ try word.param(0), try word.constU64(3) }));
    _ = try foreign.addFunction(a, try word.finish());
    for (foreign.functions.items[0].insts.items(.op)) |op| covered.insert(op);
    try testing.expectError(error.UnsupportedOp, x.compileModule(a, &foreign, .native));
    var missing = covered.complement().iterator();
    while (missing.next()) |op| debug.print("no function has {t}\n", .{op});
    try testing.expectEqual(std.EnumSet(ssa.Op).len, covered.count());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    try expect(has(c.functionBytes(fault_id), &.{ 0x0f, 0x0b }));
    const code = c.functionBytes(id);
    for ([_]u8{ 0x58, 0x5c, 0x59, 0x5e, 0x51 }) |opcode| try expect(has(code, &.{ 0xf2, 0x0f, opcode }));
    try expect(mem.count(u8, code, "\x0f\x2e") >= 4);
    try expect(mem.count(u8, code, "\x0f\x2a") >= 2);
    try expect(mem.count(u8, code, "\x0f\x2c") >= 2);
    for ([_][]const u8{ "\x66\x0f\x74", "\x66\x0f\xd7", "\x0f\xbc", "\x49\xf7\xe2", "\x0f\xae\xf0" }) |bytes| {
        try expect(has(code, bytes));
    }
    try expect(mem.count(u8, code, "\xf0\x49\x0f\xc1") == 2);
    try expect(mem.count(u8, code, "\xf0\x49\x0f\xb1") == 4);
    // Carry, borrow and unsigned comparison each materialize a zero-extended flag.
    try expect(mem.count(u8, code, "\x0f\x92\xc0\x0f\xb6\xc0") == 3);
    for ([_][]const u8{
        "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0", // ordered equality
        "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0", // unordered or unequal
        "\x0f\x97\xc0", "\x0f\x93\xc0", // reversed < and <=
        "\x4c\x31\xd0", // negate by toggling the sign bit
        "\x44\x38\x14\x01", // scalar memchr tail
        "\x49\x8b\x02",
        "\x49\x89\x02",
        "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1", // neg then lock xadd
        "\x4c\x21\xd9", "\x4c\x09\xd9", "\x4c\x31\xd9", // CAS loop updates
    }) |pattern| try expect(has(code, pattern));
    for ([_][]const u8{
        "\x49\x8b\x02",                     "\x49\x89\x02",         "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1\x02", "\x4c\x01\xd0\x0f\x92", "\x4c\x29\xd0\x0f\x92",
        "\x0f\x94\xc0\x0f\x9b",             "\x0f\x95\xc0\x0f\x9a", "\x2e\xc8\x0f\x97",
        "\x2e\xc8\x0f\x93",                 "\x48\x0f\xba\xe8\x3f", "\xf2\x0f\x58\xc0",
    }) |seq| try expect(has(code, seq));
    for ([_]u8{ 0x21, 0x09, 0x31 }) |opcode| {
        try expect(has(code, &.{ 0x4c, opcode, 0xd9, 0xf0, 0x49, 0x0f, 0xb1, 0x0a, 0x75 }));
    }
    try expect(c.global_patches.items.len == 2 and c.extern_patches.items.len == 1);
    const global = c.global_patches.items[0];
    const thread = c.global_patches.items[1];
    try testing.expectEqual(2, thread.target.thread);
    try expect(mem.allEqual(u8, c.asBytes()[thread.word_idx..][0..x_module.thread_site], 0x90));
    const ext = c.extern_patches.items[0];
    try expect(try global.global() == 24 and ext.sym_id == sym);
    for ([_]u32{ global.word_idx, ext.word_idx }, [_][]const u8{
        "\x48\x8d\x05\x00\x00\x00\x00",
        "\x48\x8b\x05\x00\x00\x00\x00",
    }) |at, site| {
        try expect(at >= c.fn_byte_offsets.items[id] + 3);
        try testing.expectEqualSlices(u8, site, c.asBytes()[at - 3 ..][0..7]);
    }
}

test "x86 eight arguments use aligned SysV and Win64 frames and home space" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "last", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    try leaf.ret(try leaf.param(7));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("caller");
    defer b.deinit();
    const v = try b.param(0);
    try b.ret(try b.call(target, .u64, &@as([8]ssa.ValueId, @splat(v))));
    const caller = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }, [_]u8{ 8, 56 }) |mode, last| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        const frame = c.fn_frame_sizes.items[caller];
        try expect(frame >= last + 8 and frame % 16 == 0);
        const code = c.functionBytes(caller);
        try expect(mem.startsWith(u8, code, "\x55\x48\x89\xe5"));
        try expect(has(code, &.{ 0x24, last }));
        try expect(has(c.functionBytes(target), &.{ 0x24, @intCast(c.fn_frame_sizes.items[target] + 16 + last) }));
    }
}

test "x86 parallel layout preserves function order and fuses single-use comparisons" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for (0..18) |i| {
        var b = try builder("patch");
        defer b.deinit();
        try b.ret(try b.globalAddr(@intCast(i * 8)));
        _ = try m.addFunction(a, try b.finish());
    }
    const loop = try m.addFunction(a, try sumTo());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    try expect(c.global_patches.items.len == 18);
    for (c.global_patches.items, 0..) |p, i| {
        try expect(try p.global() == i * 8);
        try expect(p.word_idx >= c.fn_byte_offsets.items[i]);
        try expect(p.word_idx + 4 <= c.fn_byte_offsets.items[i + 1]);
    }
    try expect(has(c.functionBytes(loop), "\x4c\x39\xce\x0f\x84"));
}

const JitArena = @import("../jit.zig").JitArena;
const live_x86 = @import("builtin").cpu.arch == .x86_64;

fn publish(m: *ssa.Module) !JitArena {
    // JitArena.callN uses the host C ABI, including Win64 argument registers and shadow space.
    const abi: x.CodegenMode = if (@import("builtin").os.tag == .windows) .native_windows else .native;
    var image = try x.compileModule(a, m, abi);
    defer image.deinit(a);
    return JitArena.load(a, &image);
}

test "x86 live SSE2 arithmetic comparisons sqrt and integer conversions" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const FloatOp = enum {
        fadd,
        fsub,
        fmul,
        fdiv,
        fcmp_eq,
        fcmp_ne,
        fcmp_lt,
        fcmp_le,
        fsqrt,
        fneg,
        i64_to_f64,
        f64_to_i64,
        u64_to_f64,
        f64_to_u64,
    };
    const cases = [_]struct { op: FloatOp, input: u64, expected: u64 }{
        .{ .op = .fadd, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 6)) },
        .{ .op = .fsub, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fmul, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 8)) },
        .{ .op = .fdiv, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fcmp_eq, .input = @bitCast(@as(f64, 2)), .expected = 1 },
        .{ .op = .fcmp_ne, .input = @bitCast(@as(f64, 4)), .expected = 1 },
        .{ .op = .fcmp_lt, .input = @bitCast(@as(f64, -1)), .expected = 1 },
        .{ .op = .fcmp_le, .input = @bitCast(@as(f64, 4)), .expected = 0 },
        .{ .op = .fsqrt, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fneg, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .i64_to_f64, .input = @bitCast(@as(i64, -4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .f64_to_i64, .input = @bitCast(@as(f64, -4.75)), .expected = @bitCast(@as(i64, -4)) },
        .{ .op = .u64_to_f64, .input = 0xc000000000000000, .expected = 0x43e8000000000000 },
        .{ .op = .f64_to_u64, .input = 0x43e8000000000000, .expected = 0xc000000000000000 },
    };
    for (cases) |case| {
        errdefer debug.print("{s}\n", .{@tagName(case.op)});
        var b = try builder(@tagName(case.op));
        defer b.deinit();
        const input = try b.param(0);
        const v = try b.reinterpret(input, .f64);
        const two = try b.constTyped(.f64, @bitCast(@as(f64, 2)));
        const result = switch (case.op) {
            .fsqrt => try b.fsqrt(v),
            .fneg => try b.fneg(v),
            .i64_to_f64, .u64_to_f64 => try b.convertFloat(input, .f64, case.op == .i64_to_f64),
            .f64_to_i64, .f64_to_u64 => try b.convertFloat(v, .u64, case.op == .f64_to_i64),
            .fcmp_eq => try b.cmp(.fcmp_eq, v, two),
            .fcmp_ne => try b.cmp(.fcmp_ne, v, two),
            .fcmp_lt => try b.cmp(.fcmp_lt, v, two),
            .fcmp_le => try b.cmp(.fcmp_le, v, two),
            .fadd => try b.fadd(v, two),
            .fsub => try b.fsub(v, two),
            .fmul => try b.fmul(v, two),
            .fdiv => try b.fdiv(v, two),
        };
        try b.ret(if (b.insts.items(.ty)[result].isFloat()) try b.reinterpret(result, .u64) else result);
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    for (cases, 0..) |case, i| {
        errdefer debug.print("{s}\n", .{@tagName(case.op)});
        try testing.expectEqual(case.expected, try arena.call1(@intCast(i), case.input));
    }
}

test "x86 live LOCK atomics return old values and update memory" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const Operation = enum {
        atomic_store,
        atomic_rmw_add,
        atomic_rmw_sub,
        atomic_rmw_xchg,
        atomic_rmw_and,
        atomic_rmw_or,
        atomic_rmw_xor,
        atomic_cas,
    };
    const cases = [_]struct { op: Operation, old: u64, new: u64 }{
        .{ .op = .atomic_store, .old = 5, .new = 5 },
        .{ .op = .atomic_rmw_add, .old = 5, .new = 10 },
        .{ .op = .atomic_rmw_sub, .old = 10, .new = 8 },
        .{ .op = .atomic_rmw_xchg, .old = 8, .new = 7 },
        .{ .op = .atomic_rmw_and, .old = 7, .new = 5 },
        .{ .op = .atomic_rmw_or, .old = 5, .new = 7 },
        .{ .op = .atomic_rmw_xor, .old = 7, .new = 2 },
        .{ .op = .atomic_cas, .old = 2, .new = 5 },
        .{ .op = .atomic_cas, .old = 5, .new = 5 },
    };
    for (cases, 0..) |case, i| {
        const op = case.op;
        errdefer debug.print("{s} step {d}\n", .{ @tagName(op), i });
        var b = try builder(@tagName(op));
        defer b.deinit();
        const p = try b.param(0);
        const k = try b.constU64(5);
        const old = switch (op) {
            .atomic_store => blk: {
                try b.atomicStore(.u64, p, k);
                try b.atomicFence();
                break :blk try b.atomicLoad(.u64, p);
            },
            .atomic_rmw_add => try b.atomicRmwAdd(.u64, p, k),
            .atomic_rmw_sub => try b.atomicRmwSub(.u64, p, try b.constU64(2)),
            .atomic_rmw_xchg => try b.atomicRmwXchg(.u64, p, try b.constU64(7)),
            .atomic_rmw_and => try b.atomicRmwAnd(.u64, p, k),
            .atomic_rmw_or => try b.atomicRmwOr(.u64, p, try b.constU64(2)),
            .atomic_rmw_xor => try b.atomicRmwXor(.u64, p, k),
            .atomic_cas => try b.atomicCas(.u64, p, try b.constU64(2), k),
        };
        try b.ret(old);
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    var cell: u64 = 0;
    for (cases, 0..) |case, i| {
        errdefer debug.print("{s} step {d}\n", .{ @tagName(case.op), i });
        try testing.expectEqual(case.old, try arena.call1(@intCast(i), @intFromPtr(&cell)));
        try testing.expectEqual(case.new, cell);
    }
}

test "x86 live SSE2 memchr vector boundaries scalar tail and miss" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("scan");
    defer b.deinit();
    var bytes: [38]u8 = @splat(0);
    try b.ret(try b.memchr(try b.param(0), try b.constU64(255), try b.constU64(bytes.len)));
    const scan = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    for ([_]usize{ 0, 15, 16, 37 }) |i| {
        bytes[i] = 255;
        try testing.expectEqual(@as(u64, i), try arena.call1(scan, @intFromPtr(&bytes)));
        bytes[i] = 0;
    }
    try testing.expectEqual(@as(u64, math.maxInt(u64)), try arena.call1(scan, @intFromPtr(&bytes)));
}

test "x86 live eight arguments recursive call and fused cmp jcc" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "decimal", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    var value = try leaf.param(0);
    const ten = try leaf.constU64(10);
    for (1..8) |i| value = try leaf.add(try leaf.mul(value, ten), try leaf.param(@intCast(i)));
    const local = try leaf.stackAlloc(128, 128);
    try leaf.ret(try leaf.add(value, try leaf.bitAnd(local, try leaf.constU64(127))));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("recur");
    defer b.deinit();
    const n = try b.param(0);
    const step = try b.createBlock();
    const base = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), step, base);
    try b.sealBlock(step);
    b.switchToBlock(step);
    const rec = try b.call(1, .u64, &.{try b.sub(n, try b.constU64(1))});
    try b.ret(try b.add(n, rec));
    try b.sealBlock(base);
    b.switchToBlock(base);
    var args: [8]ssa.ValueId = undefined;
    for (&args, 1..) |*arg, i| arg.* = try b.constU64(@intCast(i));
    try b.ret(try b.call(target, .u64, &args));
    const entry = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 12345678), try arena.call1(entry, 0));
    try testing.expectEqual(@as(u64, 12345733), try arena.call1(entry, 10));
}

test "x86 native frames exceed IXTV1 capacity" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("large");
    defer b.deinit();
    const ptr = try b.stackAlloc(65536, 16);
    try b.store64(ptr, try b.param(0), 65528);
    try b.ret(try b.load64(ptr, 65528));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
        try expect(image.fn_frame_sizes.items[0] >= 65536);
    }
    try testing.expectError(error.FrameTooLarge, x.compileModule(a, &m, .sfi_x86_64_v1_strict));
}

test "x86 live integer comparison and select at signed and unsigned boundaries" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const ops = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    for (ops) |op| {
        var b = try Builder.init(a, "choose", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const lhs = try b.param(0);
        const rhs = try b.param(1);
        const cond = try b.cmp(op, lhs, rhs);
        try b.ret(try b.select(.u64, cond, try b.param(2), lhs));
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    const values = [_]u64{ 0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0xffff_ffff_ffff_ffff };
    const yes: u64 = 0x1234_5678_90ab_cdef;
    for (values) |lhs| {
        for (values) |rhs| {
            const l: i64 = @bitCast(lhs);
            const r: i64 = @bitCast(rhs);
            const checks = [_]bool{ lhs == rhs, lhs != rhs, l < r, l <= r, lhs < rhs, lhs <= rhs };
            for (checks, 0..) |take, i| {
                try testing.expectEqual(if (take) yes else lhs, try arena.call3(@intCast(i), lhs, rhs, yes));
            }
        }
    }
    var image = try x.compileModule(a, &m, .native);
    defer image.deinit(a);
    const code = image.functionBytes(4);
    try expect(has(code, "\x0f\x92\xc0\x0f\xb6\xc0")); // setb al, movzx eax, al
    try expect(has(code, "\x49\x0f\x44\xc3")); // cmove rax, r11
}

test "x86 native loop falls through to the header and body without jump trampolines" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try m.addFunction(a, try sumTo());
    for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
        const code = image.functionBytes(id);
        try expect(!has(code, "\xe9\x00\x00\x00\x00"));
        try expect(!has(code, "\x0f\x84\x05\x00\x00\x00\xe9"));
    }
    if (comptime live_x86) {
        var arena = try publish(&m);
        defer arena.deinit();
        for ([_]u64{ 0, 1, 2, 127, 65535 }) |n| {
            try testing.expectEqual(n * (n + 1) / 2, try arena.call1(id, n));
        }
    }
}

test "x86 native arithmetic uses allocated operands without staging through r10" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try Builder.init(a, "mix", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const p = try b.param(0);
    const q = try b.param(1);
    const r = try b.param(2);
    const sum = try b.add(p, q);
    const diff = try b.sub(r, sum);
    try b.ret(try b.bitXor(try b.mul(diff, p), q));
    const id = try m.addFunction(a, try b.finish());
    var image = try x.compileModule(a, &m, .native);
    defer image.deinit(a);
    const code = image.functionBytes(id);
    try expect(!has(code, "\x4c\x01\xd0")); // add rax, r10
    try expect(!has(code, "\x49\x0f\xaf\xc2")); // imul rax, r10
    if (comptime live_x86) {
        var arena = try publish(&m);
        defer arena.deinit();
        var prng = std.Random.DefaultPrng.init(912);
        const random = prng.random();
        for (0..1024) |_| {
            const u = random.int(u64);
            const v = random.int(u64);
            const w = random.int(u64);
            const expected = ((w -% (u +% v)) *% u) ^ v;
            try testing.expectEqual(expected, try arena.call3(id, u, v, w));
        }
    }
}

test "x86 fused float equality with an adjacent false block preserves both unordered and unequal edges" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("equal");
    defer b.deinit();
    const no = try b.createBlock();
    const yes = try b.createBlock();
    const v = try b.reinterpret(try b.param(0), .f64);
    const two = try b.constTyped(.f64, @bitCast(@as(f64, 2)));
    try b.branch(try b.cmp(.fcmp_eq, v, two), yes, no);
    b.switchToBlock(no);
    try b.sealBlock(no);
    try b.ret(try b.constU64(0));
    b.switchToBlock(yes);
    try b.sealBlock(yes);
    try b.ret(try b.constU64(1));
    const id = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
    }
    if (comptime live_x86) {
        var arena = try publish(&m);
        defer arena.deinit();
        for ([_]f64{ 2, 3, math.nan(f64) }) |v0| {
            try testing.expectEqual(@as(u64, @intFromBool(v0 == 2)), try arena.call1(id, @bitCast(v0)));
        }
    }
}

test "x86 native scalar FP chain keeps adjacent left operands in xmm0" {
    inline for (.{ f32, f64 }) |F| {
        const ty: ssa.IrType = if (F == f32) .f32 else .f64;
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try Builder.init(a, "chain", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const u = try b.param(0);
        const v = try b.param(1);
        const product = try b.fmul(u, v);
        const root = try b.fsqrt(product);
        const delta = try b.fsub(root, v);
        try b.ret(try b.fdiv(delta, u));
        const id = try m.addFunction(a, try b.finish());
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var c = try x.compileModule(a, &m, mode);
            defer c.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var image = try @import("../jit.zig").JitArena.load(a, &c);
                defer image.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try image.getFn(*const fn (F, F) callconv(abi) F, id);
                try testing.expectEqual(@as(F, 0.25), run(4, 1));
                try expect(math.isNan(run(-1, 1)));
                try expect(math.signbit(run(-1, -0.0)));
            }
            const prefix: u8 = if (F == f32) 0xf3 else 0xf2;
            try expect(has(c.functionBytes(id), &.{ prefix, 0x0f, 0x59, 0xc1, prefix, 0x0f, 0x51, 0xc0 }));
        }
    }
}

test "x86 native scalar FP keeps shared values and stops at negation and calls" {
    var m = ssa.Module{};
    defer m.deinit(a);
    var g = try Builder.init(a, "double", &.{.f64}, .f64);
    defer g.deinit();
    g.switchToBlock(try g.createBlock());
    try g.sealBlock(0);
    const param = try g.param(0);
    try g.ret(try g.fadd(param, param));
    const twice = try m.addFunction(a, try g.finish());
    var b = try Builder.init(a, "boundary", &.{ .f64, .f64 }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const u = try b.param(0);
    const v = try b.param(1);
    const product = try b.fmul(u, v);
    const diff = try b.fsub(product, v);
    const square = try b.fmul(diff, diff);
    const flip = try b.fneg(square);
    const arg = try b.fsub(flip, u);
    const called = try b.call(twice, .f64, &.{arg});
    try b.ret(try b.fsub(product, called));
    const id = try m.addFunction(a, try b.finish());
    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var image = try @import("../jit.zig").JitArena.load(a, &c);
            defer image.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try image.getFn(*const fn (f64, f64) callconv(abi) f64, id);
            try testing.expectEqual(@as(f64, 28), run(2, 3));
            try expect(math.isNan(run(math.nan(f64), 1)));
        }
    }
}

test "x86 native local FP keeps shared operands across adjacent arithmetic" {
    inline for (.{ f32, f64 }) |F| {
        const ty: ssa.IrType = if (F == f32) .f32 else .f64;
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try Builder.init(a, "local", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const u = try b.param(0);
        const v = try b.param(1);
        const square = try b.fmul(u, u);
        const second = try b.fmul(v, v);
        const sum = try b.fadd(square, second);
        const root = try b.fsqrt(sum);
        const delta = try b.fsub(root, v);
        try b.ret(try b.fdiv(delta, root));
        const id = try m.addFunction(a, try b.finish());
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var c = try x.compileModule(a, &m, mode);
            defer c.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var image = try @import("../jit.zig").JitArena.load(a, &c);
                defer image.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try image.getFn(*const fn (F, F) callconv(abi) F, id);
                try testing.expectEqual(@as(F, 0.2), run(3, 4));
                try expect(math.isNan(run(-0.0, 0)));
                try expect(math.isNan(run(math.nan(F), 1)));
            }
            const code = c.functionBytes(id);
            // The return value and the f64 incoming parameter move from xmm0 to rax.
            try testing.expectEqual(@as(usize, if (F == f64) 2 else 1), mem.count(u8, code, "\x66\x48\x0f\x7e\xc0"));
        }
    }
}

test "x86 native adjacent scalar store writes exactly one field before reloading aliases" {
    inline for (.{ f32, f64 }) |F| {
        const ty: ssa.IrType = if (F == f32) .f32 else .f64;
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try Builder.init(a, "field", &.{ .u64, .u64, ty }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const ptr = try b.param(0);
        const alias = try b.param(1);
        const u = try b.param(2);
        const before = try b.load64(alias, 8);
        const square = try b.fmul(u, u);
        if (F == f32) try b.store32(ptr, square, 8) else try b.store64(ptr, square, 8);
        const after = try b.load64(alias, 8);
        try b.ret(try b.add(before, after));
        const id = try m.addFunction(a, try b.finish());
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var c = try x.compileModule(a, &m, mode);
            defer c.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var image = try @import("../jit.zig").JitArena.load(a, &c);
                defer image.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try image.getFn(*const fn (usize, usize, F) callconv(abi) u64, id);
                var buf = [_]u64{ 9, 0x1234567800000001, 17 };
                const addr = @intFromPtr(&buf);
                const result: u64 = if (F == f32) 0x1234567841100000 else 0x4022000000000000;
                try testing.expectEqual(buf[1] +% result, run(addr, addr, 3));
                try testing.expectEqualSlices(u64, &.{ 9, result, 17 }, &buf);
            }
            // SysV moves the incoming double out of xmm0 once.
            const incoming: usize = if (F == f64 and mode == .native) 1 else 0;
            try testing.expectEqual(incoming, mem.count(u8, c.functionBytes(id), "\x66\x48\x0f\x7e\xc0"));
        }
    }
}

test "x86 native adjacent loads expire scratch at a store and preserve a large offset base" {
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try builder("address");
    defer b.deinit();
    const addr = try b.param(0);
    const frame = try b.stackAlloc(16, 8);
    try b.store64(frame, try b.constU64(7), 0);
    try b.store64(frame, try b.constU64(9), 8);
    const first = try b.load64(frame, 0);
    const second = try b.load64(frame, 8);
    const high = try b.load64(addr, 0x80000000);
    try b.store64(frame, high, 8);
    const updated = try b.load64(frame, 8);
    const last = try b.load64(addr, 0x80000008);
    try b.ret(try b.add(try b.add(first, second), try b.add(updated, last)));
    const id = try m.addFunction(a, try b.finish());
    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var image = try @import("../jit.zig").JitArena.load(a, &c);
            defer image.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try image.getFn(*const fn (usize) callconv(abi) u64, id);
            const data = [_]u64{ 15, 111 };
            try testing.expectEqual(@as(u64, 142), run(@intFromPtr(&data) -% 0x80000000));
        }
    }
}

test "x86 native materializes packed float halves without copying high bits" {
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try builder("packed");
    defer b.deinit();
    const packed_bits = try b.param(0);
    const shift = try b.constU64(32);
    const low = try b.reinterpret(packed_bits, .f32);
    const high = try b.reinterpret(try b.lsr(packed_bits, shift), .f32);
    const diff = try b.fsub(low, high);
    try b.ret(try b.reinterpret(diff, .u64));
    const id = try m.addFunction(a, try b.finish());
    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var image = try @import("../jit.zig").JitArena.load(a, &c);
            defer image.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try image.getFn(*const fn (u64) callconv(abi) u64, id);
            try testing.expectEqual(@as(u64, 0xbf800000), run(0x4080000040400000));
            try testing.expectEqual(@as(u64, 0x80000000), run(0x0000000080000000));
        }
    }
}

test "x86 native local FP follows the declared convention under register pressure" {
    inline for (.{ ssa.convention.Choice.win64, ssa.convention.Choice.sysv }) |choice| {
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try Builder.init(a, "pressure", &.{ .f64, .f64 }, .f64);
        defer b.deinit();
        b.convention = choice;
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const u = try b.param(0);
        const v = try b.param(1);
        var values: [6]ssa.ValueId = undefined;
        for (&values) |*item| item.* = try b.fmul(u, v);
        var sum = try b.fadd(values[0], values[1]);
        for (values[2..]) |value| sum = try b.fadd(sum, value);
        try b.ret(sum);
        const id = try m.addFunction(a, try b.finish());
        var c = try x.compileModule(a, &m, .native);
        defer c.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var image = try @import("../jit.zig").JitArena.load(a, &c);
            defer image.deinit();
            const abi: lang.CallingConvention = if (choice == .sysv)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try image.getFn(*const fn (f64, f64) callconv(abi) f64, id);
            try testing.expectEqual(@as(f64, 36), run(2, 3));
        }
        try testing.expectEqual(choice == .sysv, has(c.functionBytes(id), "\x66\x0f\x6f\xf0"));
    }
}

test "x86 native byte move zero extends after a displaced store and preserves neighboring bytes" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try Builder.init(a, "byte", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const ptr = try b.param(0);
    const value = try b.param(1);
    try b.store8(ptr, value, 129);
    try b.ret(try b.load8(ptr, 129));
    const id = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
        try expect(has(image.functionBytes(id), "\x0f\xb6"));
    }
    if (comptime live_x86) {
        var arena = try publish(&m);
        defer arena.deinit();
        var data: [131]u8 = @splat(0x55);
        for (0..256) |byte| {
            try testing.expectEqual(@as(u64, byte), try arena.call2(id, @intFromPtr(&data), 0xffff_ff00 | byte));
            try testing.expectEqual(byte, data[129]);
            try testing.expectEqual(@as(u8, 0x55), data[128]);
            try testing.expectEqual(@as(u8, 0x55), data[130]);
        }
    }
}
