"""Exact inner signature layers five and six, with a native outer formula DP."""

import argparse
from collections import Counter
import ctypes
from itertools import permutations
import json
from pathlib import Path
from time import monotonic


TABLE = 27018376255036494321698597066071
ROWS = range(128)
COORDINATES = range(7)
EDGES = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]


def target(row):
    return 1 ^ (TABLE >> row & 1)


def sample_rows():
    assert all(target(row) <= target(row | (1 << i)) for row in ROWS for i in COORDINATES)
    assert all(target(1 << i) == 0 and target(127 ^ (1 << i)) == 1 for i in COORDINATES)
    positive = [r for r in ROWS if target(r) and all(not (r & (1 << i)) or not target(r ^ (1 << i))
                                                   for i in COORDINATES)]
    negative = [r for r in ROWS if not target(r) and all(r & (1 << i) or target(r | (1 << i))
                                                        for i in COORDINATES)]
    assert positive == [3, 5, 9, 17, 22, 33, 42, 65, 76, 112]
    assert negative == [1, 14, 50, 60, 84, 90, 102, 104]
    return positive, negative


def signature_symmetries(care, negated):
    position = {r: i for i, r in enumerate(care)}
    maps = []
    images = set()
    for vertices in permutations(range(4)):
        permutation = [0] + [1 + EDGES.index(tuple(sorted((vertices[i], vertices[j])))) for i, j in EDGES]
        relabel = [sum((r >> i & 1) << j for i, j in enumerate(permutation)) for r in ROWS]
        assert len(set(relabel)) == 128
        assert all(target(r) == target(relabel[r]) for r in ROWS)
        images.add(permutation[1])
        if permutation[negated] == negated:
            maps.append([1 << position[relabel[r]] for r in care])
    assert images == set(range(1, 7))
    assert len(maps) == (4 if negated else 24)
    return maps


def signature_layers(atoms, maximum):
    layers = [atoms]
    known = set(atoms)
    for k in range(1, maximum + 1):
        layer = set()
        for i in range((k - 1) // 2 + 1):
            for a in layers[i]:
                for b in layers[k - 1 - i]:
                    layer.add(a & b)
                    layer.add(a | b)
        layer.difference_update(known)
        known.update(layer)
        layers.append(sorted(layer))
    return layers


def outer_solver(library, atoms, on_count, off_count):
    native = ctypes.CDLL(str(library.resolve())).fill_formula_costs
    native.argtypes = [ctypes.POINTER(ctypes.c_uint), ctypes.POINTER(ctypes.c_uint), ctypes.c_uint,
                       ctypes.c_uint, ctypes.POINTER(ctypes.c_ubyte)]
    native.restype = None
    p_size, q_size = 1 << on_count, 1 << off_count
    raw_p = [sum(1 << i for i, a in enumerate(atoms) if not (p & ~a)) for p in range(p_size)]
    raw_q = [sum(1 << i for i, a in enumerate(atoms) if not (q & (a >> on_count))) for q in range(q_size)]
    work_p = (ctypes.c_uint * p_size)()
    work_q = (ctypes.c_uint * q_size)()
    costs = (ctypes.c_ubyte * (p_size * q_size))()
    helper_bit = 1 << len(atoms)

    def outer_minimum(helper):
        for i, available in enumerate(raw_p):
            work_p[i] = available | (0 if i & ~helper else helper_bit)
        for i, available in enumerate(raw_q):
            work_q[i] = available | (0 if i & (helper >> on_count) else helper_bit)
        native(work_p, work_q, p_size - 1, q_size - 1, costs)
        return costs[-1]

    return outer_minimum


def run(library, negated, output):
    def record(**values):
        line = json.dumps({"negated": negated, **values}, sort_keys=True)
        output.write(line + "\n")
        output.flush()
        print(line, flush=True)

    positive, negative = sample_rows()
    care = positive + negative
    atoms = [sum((r >> i & 1) << j for j, r in enumerate(care)) for i in COORDINATES]
    atoms.append(atoms[negated] ^ ((1 << len(care)) - 1))
    maps = signature_symmetries(care, negated)
    outer = outer_solver(library, atoms, len(positive), len(negative))
    assert outer(atoms[0]) == 16
    layers = signature_layers(atoms, 6)
    expected = [56, 338, 1224, 3621] if negated else [56, 310, 1016, 2868]
    assert [len(layer) for layer in layers[1:5]] == expected
    record(event="start", signature_layers=list(map(len, layers)), symmetry_count=len(maps))

    for k in [5, 6]:
        start = monotonic()
        layer = set(layers[k])
        remaining = layer.copy()
        histogram = Counter()
        cheapest = None
        for signature in layers[k]:
            if signature not in remaining:
                continue
            for mapping in maps:
                image = sum(bit for i, bit in enumerate(mapping) if signature >> i & 1)
                assert image in layer
                remaining.discard(image)
            bound = k + outer(signature)
            histogram[bound] += 1
            if cheapest is None or bound < cheapest[0]:
                cheapest = [bound, signature]
            done = histogram.total()
            if done % 500 == 0:
                record(event="progress", helper_gates=k, orbits=done, minimum_so_far=cheapest[0])
        assert not remaining
        record(event="complete", helper_gates=k, signatures=len(layers[k]), orbits=histogram.total(),
               minimum=cheapest[0], cheapest_signature=cheapest[1], histogram=sorted(histogram.items()),
               seconds=round(monotonic() - start, 2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--negated", required=True, choices=[0, 1], type=int)
    parser.add_argument("--log", required=True, type=Path)
    args = parser.parse_args()
    with args.log.open("x", encoding="utf-8") as output:
        run(args.library, args.negated, output)
