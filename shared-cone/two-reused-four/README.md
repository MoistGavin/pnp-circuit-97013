# Four binary gates cannot supply both reused values

Consider the [seven-input truth table](../README.md) of L-meta-97013.
Suppose an AND/OR/NOT circuit computing it uses at most 16 gates, exactly
one NOT, and exactly two reused binary gates. Count a reuse when at least
two binary operand slots trace back to the same binary output through
any intervening negation. The union of the two reused gates and their
binary ancestors must contain **at least five binary gates**.

The [one-NOT reduction](../README.md) gives a positive circuit of at most
15 binary gates computing the complement $g$. Both reused gates must
remain reused inside this circuit by the single-reuse bound there. The
[two- and three-gate check](../two-reused.md) leaves the four-gate case
as the next possibility.

## Why the search covers four gates

Call the two reused outputs $x,y$ in topological order. Suppose their
cones have four gates in union. Every other gate in that union has a
single reader. It follows that the cone of $x$ is a formula with
$1\le k\le 3$ gates. Cutting reads of $x$ in the computation of $y$
leaves a formula with $4-k$ gates over raw inputs and the extra leaf
$x$. A gate strictly below $x$ feeding both formulas would create a
third reused output. Cutting both shared values out of the rest of
the circuit likewise leaves a formula with at most 11 gates.

Record a gate by the bits of its output on the 10 minimal true rows
and 8 maximal false rows of $g$. Each AND and OR acts bitwise on these
signatures. Build the raw-input formula layers in order of increasing
size, keeping each signature at its first appearance. Every tree splits
at the root into two smaller trees, and substituting a cheaper subtree
with the same signature preserves all 18 bits.

For every candidate $x$ of minimum cost $c\le 3$, the verifier adds $x$
to the free leaves and enumerates $y$ up to cost $4-\max(c,1)$. Since
$c\le k$, this includes every actual pair. It permits extra pairs,
including signatures that coincide with raw inputs. The budget for the
outer formula stays 11 because the assumed circuit used four inner gates.

The two extra leaves can exchange names freely. The verifier also checks
24 input permutations on all 128 rows. Each fixes coordinate zero and
permutes the six edges of a tetrahedron by a vertex permutation. They
preserve $g$ and the outer formula minimum. After sorting each pair and
removing this symmetry, 120,842 pairs give 6,211 orbits.

## Outer formula cost

For each representative, a separator must be true on every minimal true
row and false on every maximal false row. For any two subsets of these
obligations, a leaf meeting both costs zero. At an OR, partition the
true rows between the two children and give every false row to both.
At an AND, exchange the roles. A child assigned no rows on the split
side could be discarded, so only nontrivial partitions are necessary.
Minimize the sum of the children's costs plus one for the root. The
recurrence gives the exact minimum by induction on the number of
obligations. The raw inputs already give a separator of cost 16 for
every subproblem, so a one-byte table with sentinel 254 suffices.

| Minimum outer binary gates | Orbits |
| ---: | ---: |
| 12 | 46 |
| 13 | 410 |
| 14 | 1,509 |
| 15 | 2,494 |
| 16 | 1,752 |

Every representative needs at least 12 outer gates. This exceeds the
available 11 and rules out a four-gate union. The unrestricted minimum
for the original circuit remains open in this analysis.

## Replay

On Linux with Python 3.10 or later and a C compiler, run

    python3 -B run.py --jobs 3

Leave Python assertions enabled. The runner builds [the recurrence](formula.c)
in a temporary directory, regenerates the orbits with [verify.py](verify.py),
checks every index, and compares the histogram and survivor list with
[result.json](result.json).
