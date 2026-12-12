"""Enumerate two reused AND/OR values below the output negation of L-meta-97013."""

import argparse
from collections import Counter
import ctypes
from itertools import permutations
import json
from pathlib import Path


TABLE = 27018376255036494321698597066071
EDGES = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]


def complement(row):
    return 1 ^ ((TABLE >> row) & 1)


def care_rows():
    rows = range(128)
    bits = [1 << i for i in range(7)]
    assert complement(0) == 0 and complement(127) == 1
    assert all(complement(r) <= complement(r | bit) for r in rows for bit in bits)
    positive = [r for r in rows if complement(r) and all(not r & b or not complement(r ^ b) for b in bits)]
    negative = [r for r in rows if not complement(r) and all(r & b or complement(r | b) for b in bits)]
    assert (positive, negative) == ([3, 5, 9, 17, 22, 33, 42, 65, 76, 112], [1, 14, 50, 60, 84, 90, 102, 104])
    return positive, negative


def base_data():
    positive, negative = care_rows()
    care = positive + negative
    positions = {r: i for i, r in enumerate(care)}
    atoms = tuple(sum(((r >> v) & 1) << i for i, r in enumerate(care)) for v in range(7))
    maps = []
    for p in permutations(range(4)):
        coordinate = [0] + [1 + EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES]
        image = [sum(((r >> i) & 1) << j for i, j in enumerate(coordinate)) for r in range(128)]
        assert len(set(image)) == 128 and all(complement(r) == complement(image[r]) for r in range(128))
        permutation = [1 << positions[image[r]] for r in care]
        low = [sum(b for i, b in enumerate(permutation[:9]) if mask >> i & 1) for mask in range(512)]
        high = [sum(b for i, b in enumerate(permutation[9:]) if mask >> i & 1) for mask in range(512)]
        maps.append((low, high))
    assert len(maps) == 24
    return positive, negative, atoms, maps


def layers(atoms, maximum):
    levels = [set(atoms)]
    known = set(atoms)
    for gates in range(1, maximum + 1):
        result = set()
        for left in range((gates - 1) // 2 + 1):
            for a in levels[left]:
                for b in levels[gates - 1 - left]:
                    result.add(a & b)
                    result.add(a | b)
        result.difference_update(known)
        known.update(result)
        levels.append(result)
    return levels


def orbit_representatives(gates, atoms, maps):
    first = layers(atoms, gates - 1)
    pairs = set()
    for cost, signatures in enumerate(first):
        after = gates - max(cost, 1)
        for x in signatures:
            for level in layers((*atoms, x), after):
                pairs.update(tuple(sorted((x, y))) for y in level)

    pending = pairs.copy()
    representatives = []
    for a, b in sorted(pairs):
        if (a, b) not in pending:
            continue
        representatives.append([a, b])
        for lo, hi in maps:
            x, y = lo[a & 511] | hi[a >> 9], lo[b & 511] | hi[b >> 9]
            key = tuple(sorted((x, y)))
            assert key in pairs
            pending.discard(key)
    assert not pending
    return len(pairs), representatives


def solver(library, atoms, first_rows, second_rows):
    native = ctypes.CDLL(str(library.resolve())).fill_formula_costs
    uintp = ctypes.POINTER(ctypes.c_uint)
    native.argtypes = [uintp, uintp, ctypes.c_uint, ctypes.c_uint, ctypes.POINTER(ctypes.c_ubyte)]
    native.restype = None
    n, m = 1 << first_rows, 1 << second_rows
    raw_first = [sum(1 << i for i, a in enumerate(atoms) if not (p & ~a)) for p in range(n)]
    raw_second = [sum(1 << i for i, a in enumerate(atoms) if not (q & (a >> first_rows))) for q in range(m)]
    work_first, work_second = (ctypes.c_uint * n)(), (ctypes.c_uint * m)()
    costs = (ctypes.c_ubyte * (n * m))()

    def cost(a, b):
        for i, raw in enumerate(raw_first):
            work_first[i] = raw | (0 if i & ~a else 128) | (0 if i & ~b else 256)
        a >>= first_rows
        b >>= first_rows
        for i, raw in enumerate(raw_second):
            work_second[i] = raw | (0 if i & a else 128) | (0 if i & b else 256)
        native(work_first, work_second, n - 1, m - 1, costs)
        return costs[-1]

    return cost


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gates', type=int, default=4)
    parser.add_argument('--prepare', type=Path)
    parser.add_argument('--representatives', type=Path)
    parser.add_argument('--library', type=Path, default=Path('formula.so'))
    parser.add_argument('--shards', type=int, default=1)
    parser.add_argument('--part', type=int, default=0)
    parser.add_argument('--journal', type=Path)
    args = parser.parse_args()
    positive, negative, atoms, maps = base_data()
    if args.representatives:
        d = json.loads(args.representatives.read_text())
        assert d['gates'] == args.gates
        pairs, representatives = d['pairs'], d['representatives']
    else:
        pairs, representatives = orbit_representatives(args.gates, atoms, maps)
    data = dict(gates=args.gates, pairs=pairs, orbits=len(representatives))
    print(json.dumps(data), flush=True)
    if args.prepare:
        args.prepare.write_text(json.dumps(data | {'representatives': representatives}) + '\n', encoding='utf-8')
        return

    outer = solver(args.library, atoms, len(positive), len(negative))
    assert outer(atoms[0], atoms[0]) == 16
    histogram = Counter()
    limit = 15 - args.gates
    survivors = []
    journal = args.journal.open('x', encoding='utf-8') if args.journal else None
    try:
        for index in range(args.part, len(representatives), args.shards):
            x, y = representatives[index]
            cost = outer(x, y)
            histogram[cost] += 1
            if journal:
                journal.write(json.dumps({'index': index, 'outer': cost}) + '\n')
            if cost <= limit:
                survivors.append([index, x, y, cost])
            if histogram.total() % 250 == 0:
                if journal:
                    journal.flush()
                print(json.dumps(dict(part=args.part, checked=histogram.total(), minimum=min(histogram))), flush=True)
    finally:
        if journal:
            journal.close()
    if args.gates == 4 and args.shards == 1:
        assert (pairs, len(representatives)) == (120842, 6211)
        assert sorted(histogram.items()) == [(12, 46), (13, 410), (14, 1509), (15, 2494), (16, 1752)]
        assert not survivors
    print(json.dumps(dict(part=args.part, checked=histogram.total(), histogram=sorted(histogram.items()), survivors=survivors)), flush=True)


if __name__ == '__main__':
    main()
