# Raw-negation shared cones of five and six gates

For the L-meta-97013 truth table, consider a circuit of at most 16 gates with exactly two NOTs, exactly one direct raw-input negation, and exactly one reused binary gate after NOTs are traced. Its reused gate has **seven to nine binary gates in its cone**, including that gate. In the circuit retained below the output NOT, the reused gate is read at most four times. If it is read four times, there are seven binary gates in its cone and seven outside it.

The [four-read exclusion](../four-reads/README.md) reduces the possible number of retained reads to two or three.

The previous reductions put the nonraw NOT at the output and reduce to at most 14 binary gates computing the complement. The positive raw literals and the one negated raw literal are available as free leaves in this binary count. Cutting reads of the reused gate leaves an inner and an outer formula. The companion calculation excludes cones of size at most four. The bound for the outer formula excludes cones of size at least ten and gives \(q\ge d+3\) when the retained outer formula has \(q\) binary gates and \(d\ge4\) reads of the helper. [Companion replay](../README.md) · [Outer formula bound](../clamp.md)

## Verified extension

On the same 18 boundary inputs of the complement, enumerate signatures at their minimum inner costs. Starting from the eight available literal columns, a gate combines two earlier columns by bitwise AND or OR. For each retained signature the native recurrence computes the exact outer separator minimum, counting one for each binary gate and permitting the helper arbitrarily often. The recurrence splits the positive obligations at OR and the negative obligations at AND. A permitted literal or helper that meets both obligations costs zero. All costs in the table refer to the sample labels. They lower-bound the costs of a circuit computing the full table.

All 24 ordinary-coordinate symmetries are verified on the 128-row truth table. Input zero is distinguished, and input one represents the six ordinary inputs. Within each of those two cases the replay checks that the symmetry subgroup fixing the negated raw input preserves each inner signature layer. The outer minimum is invariant under that relabeling, so the calculation takes one representative per orbit.

| Negated input | Minimum inner signature cost | Signatures | Orbits | Minimum combined binary cost | Recorded seconds |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 5 | 7,041 | 391 | 16 | 8.45 |
| 0 | 6 | 13,344 | 696 | 16 | 14.85 |
| 1 | 5 | 8,942 | 2,465 | 16 | 51.39 |
| 1 | 6 | 16,193 | 4,390 | 16 | 90.36 |

An actual inner formula with at most six gates has a signature with minimum cost at most six. Using that minimum cost can only decrease its combined cost with the outer formula. The previous layers and the four rows above exceed the 14-binary-gate budget, so the actual cone size is at least seven. With at most seven binary gates outside the cone, \(q\ge d+3\) for \(d\ge4\) implies \(d\le4\). Four reads force \(q=7\) and leave exactly seven gates in the cone.

## Replay

Build the included C recurrence and run the two input cases with Python 3.10 or later on a system supporting shared libraries.

```sh
cc -O3 -shared -fPIC -o formula.so formula.c
python3 replay.py --library ./formula.so --negated 0 --log ./rerun0.jsonl
python3 replay.py --library ./formula.so --negated 1 --log ./rerun1.jsonl
```

The replay creates each log at a new path and flushes progress every 500 orbit representatives. The included [input-zero log](raw0.jsonl) and [ordinary-input log](raw1.jsonl) preserve the completed histograms. The recorded run used the existing native build of the same local recurrence. Its SHA-256 was `23bd32d305c327d667659a8ee83eef11a0a051bcad39875ad788f0f20aaad027`.
