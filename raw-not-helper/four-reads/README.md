# Four retained reads are impossible in the one-raw-NOT case of L-meta-97013

Let \(f\) be the seven-input function with decimal truth table
\(\mathtt{27018376255036494321698597066071}\). The row for
\((x_0,\ldots,x_6)\) has index \(\sum_i 2^i x_i\), with bit zero least
significant. Count each binary AND or OR and unary NOT as one gate.
Consider the output cone of a circuit for \(f\) with at most 16 gates,
exactly two NOTs, exactly one NOT directly on a raw input, and exactly
one reused binary gate after tracing through NOTs. Then the reused
binary gate has **two or three retained reads** below the output NOT
identified in the reduction below.

An operand slot is one of the two input positions of a binary gate.
Trace a slot backward through any intervening NOT gates until it
reaches a binary gate or raw input. A binary gate is reused if at least
two traced slots reach it, including two slots of the same consumer.
Retained reads count these slots only in the binary circuit kept
after the reduction. The output wire does not count as a slot.

## Reduction to four helper leaves

Write \(g=\neg f\), and let the raw NOT be \(\neg x_i\). Replace the
other NOT's output by a free input \(y\) and fix \(x_i=b\). The
resulting function \(H_b(u,y)\) is monotone in the other six raw inputs
\(u\) and in \(y\). The original table has \(f(b,0^6)=1\) and
\(f(b,1^6)=0\) for either \(b\). Thus \(H_b(0^6,1)=1\) and
\(H_b(1^6,0)=0\). Monotonicity implies \(H_b(u,y)=y\) for every
\(u,y\). The other NOT already computes \(f\). Its operand cone
computes \(g\) with at most 14 binary gates over the leaves
\(x_0,\ldots,x_6,\neg x_i\).

The supplied verifier independently checks that for every \(i\), an
AND/OR formula over those leaves needs at least 16 binary gates to
separate the 10 minimal true and eight maximal false inputs of \(g\).
The recurrence tries a permitted leaf, a partition of the true
samples at an OR, and a partition of the false samples at an AND.
An empty part would let the other child solve the parent state.
Consequently the reused gate still has at least two reads in the
retained circuit. Its definition and the remainder, after cutting
each read, are formulas. Let \(h\) denote that gate, \(k\) the binary
gate count of its definition, \(F\) the outer formula and \(q\) its
binary gate count. Then \(k+q\le14\).

The prior seven-to-nine-gate shared-cone bound gives \(k\ge7\) and
at most four retained reads. Four reads require \(k=q=7\).
The proof here uses that prior result to reduce to this equality case.
The finite checks below run from a standalone file.
[Prior bounds and replay](https://github.com/MoistGavin/pnp-circuit-97013/blob/main/raw-not-helper/layers-5-6/README.md)

## Replacing the outer formula

The equality case has eight outer leaves. Four are \(h\), leaving
four raw-literal positions. For the set \(R\) of raw coordinates
appearing in these positions and an assignment \(r\) on \(R\), define

\[
A(r)=g(r,0^{\overline R}),\qquad B(r)=g(r,1^{\overline R}).
\]

The verifier checks monotonicity of \(g\), so each cofactor for
fixed \(r\) takes values between \(A(r)\) and \(B(r)\). Monotonicity
of \(F\) in \(h\) gives \(F(0,r)\le A(r)\) and \(F(1,r)\ge B(r)\).
For example, when \(A(r)=0\), the all-zero completion with actual
helper value yields output zero, which forces \(F(0,r)=0\).
If \(A(r)=0\) and \(B(r)=1\), the outer formula must act as the
identity on \(h\). If \(A(r)=B(r)\), the cofactor is constant.
It follows that the single-use expression \(A(r)\lor(h\land B(r))\)
computes \(g\) when \(h\) is replaced by its original definition.

Across the 35 possible four-coordinate sets, the costs of these
single-use expressions, simplifying constants, are distributed as
follows. The calculation builds the two monotone endpoint functions
at their minimum formula sizes on four raw coordinates and charges
the remaining gates in the displayed expression.

| Expression cost | Four-coordinate sets |
| ---: | ---: |
| 0 | 3 |
| 3 | 12 |
| 4 | 4 |
| 7 | 12 |
| 11 | 4 |

The code also checks that every set of at most three coordinates
is contained in a four-coordinate set permitting cost at most seven.
The preceding replacement proof still applies on such an enlarged
set, with \(F\) ignoring the extra coordinates. Thus only four
supports require further examination. They are
\(\{0,1,2,4\},\{0,1,3,5\},\{0,2,3,6\},\{0,4,5,6\}\).
Using each support's ascending coordinate order, the endpoint
truth-table masks are \(60072\) and \(65534\) in every case.

## Completing the four exceptional supports

On an exceptional support of size four, each raw coordinate must
appear exactly once among the four raw leaves. The verifier uses
a table indexed by the number of helper leaves and the subset of
raw leaves. The base states are one helper leaf or one raw literal.
At an internal gate, split the raw set and partition the helper
leaves between two nonempty children, then combine their signatures
using AND and OR. A signature is the 32-bit truth table on four raw
bits followed by the helper bit. The verifier tests no local raw
negation and then a negation in each of the four raw positions. These
cover every sign assignment possible with a single raw NOT.

A signature is admissible if it meets the endpoint inequalities.
To replace an admissible \(F\) by an expression \(K\) with one helper
leaf, impose both true and false obligations. If the target cofactor
is mixed, require \(K(0,r)=0\) and \(K(1,r)=1\). If the target cofactor
is constant \(c\), require \(K(h,r)=c\) for every \(h\) for which
\(F(h,r)=c\). The latter domain includes the actual value of the
original helper for every full input extending \(r\). A separator
of these obligations therefore preserves the full target function.

| Local raw negation | Enumerated signatures | Admissible signatures | Maximum single-use replacement cost |
| --- | ---: | ---: | ---: |
| None | 953 | 26 | 4 |
| Coordinate 0 | 953 | 3 | 3 |
| Each other coordinate | 953 | 13 | 3 |

The verifier checks the replacement costs by generating binary
formulas with exactly one \(h\) leaf. Arbitrary copies of the original
available raw literals are permitted. In every case a replacement
costs at most seven binary gates. Substituting the original
seven-gate definition for its single helper leaf gives a formula
for \(g\) with at most 14 binary gates. This contradicts the verified
16-gate formula lower bound and excludes four retained reads.

## Replay

Run with Node.js from this directory. The program uses only the Node
standard library. It verifies the hypotheses about the truth table,
the signed formula minima, every endpoint support and every
exceptional signature check. The recorded run used Node.js 24.19.0.

```sh
node verify.mjs
```

The expected output is in [replay.log](replay.log).
