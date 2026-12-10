# A shared-cone bound for two NOTs with a raw negation

Let \(f\) have decimal truth table \(27018376255036494321698597066071\), indexed by \(\sum_{i=0}^6 2^i x_i\). Suppose an AND/OR/NOT circuit for \(f\) uses at most 16 gates, with exactly two NOTs and exactly one NOT directly negating a raw input. If exactly one binary gate is reused after tracing operands through NOTs, the cone of that gate contains **at least five binary gates**, including the gate itself. Any number of reads of the reused gate is allowed.

## Reduction to binary formulas with one free negative literal

Let the raw NOT be \(\neg x_i\). Replace the other NOT's output by a free input \(y\), and fix \(x_i=b\). The resulting circuit computes a function \(H_b(u,y)\) increasing in the remaining raw inputs \(u\) and in \(y\), because the raw NOT now supplies a constant. The truth table gives \(f(b,0^6)=1\) and \(f(b,1^6)=0\) for both values of \(b\), with the fixed bit at position \(i\). Hence \(H_b(0^6,1)=1\) and \(H_b(1^6,0)=0\), so \(H_b(u,y)=y\) identically. The NOT replaced by \(y\) already computes \(f\). This applies in either gate order. If the other NOT directly negates \(\neg x_i\), its output equals \(x_i\), which contradicts the nonconstant cofactors.

The operand of the output NOT computes \(g=\neg f\). Retain its ancestors, allowing the literals \(x_0,\ldots,x_6,\neg x_i\) as free leaves. There are at most 14 binary gates. If the reuse disappears, these gates already form a formula. Otherwise the cone of the reused gate is an inner formula and cutting all reads of its output leaves an outer formula. Any other gate shared between these formulas would itself be a second reused gate. The binary costs of the two formulas thus sum to the cost of the remaining circuit. The cone of a surviving shared gate has the same binary ancestors as it did before pruning.

## Exact sample check

Use the 10 minimal true and eight maximal false inputs of \(g\) as samples. The verifier enumerates minimum-cost inner signatures on these samples, starting with the eight literal columns and combining every pair of smaller signatures with AND and OR. This covers all gate pairs at size one, both polarities of the specified input, and repeated operands. At each higher cost a minimum formula has minimum child formulas for their signatures, since replacing a child by a cheaper formula with the same sample values preserves the parent signature. If an actual cone of size \(k\) has a signature with a cheaper cost \(t\le k\), using \(t\) in the sum gives a valid lower bound on the cost of that circuit.

For each signature, compute the least outer binary formula cost with the helper available as another free leaf. The recurrence partitions the positive sample obligations at an OR root and the negative obligations at an AND root. The unsplit side is required at both child formulas. A single permitted leaf meets a state at cost zero. An empty part can be dropped with the root because the other child satisfies the full state. This gives an exact separator cost on the samples. A formula that separates them with a negative literal can differ from \(g\) elsewhere, so the check uses these costs only as lower bounds for computing the full table.

The verifier checks all 24 vertex permutations of the ordinary \(K_4\) on all 128 rows. They fix input zero and map input one onto each of the six ordinary inputs. Thus only \(i=0\) and \(i=1\) are needed, and for each fixed \(i\) its stabilizer is used to group the inner signatures. Each stabilizer element preserves the leaf alphabet, costs, and sample labels. The check examines every orbit without sampling.

| Negated input | Minimum inner signature cost | Signatures | Orbits | Minimum combined binary cost |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 56 | 10 | 16 |
| 0 | 2 | 310 | 30 | 16 |
| 0 | 3 | 1,016 | 79 | 16 |
| 0 | 4 | 2,868 | 174 | 16 |
| 1 | 1 | 56 | 26 | 15 |
| 1 | 2 | 338 | 116 | 15 |
| 1 | 3 | 1,224 | 383 | 16 |
| 1 | 4 | 3,621 | 1,044 | 16 |

Without a reused binary gate, the binary formula minimum on the samples is 16 for either choice of the negated input. This also covers an inner signature of cost zero, which duplicates an available literal. Every combined lower bound is above 14, so the cone of the reused binary gate must have at least five binary gates.

## Replay

Run `node verify.mjs` in this directory using Node.js and its standard library. The verifier checks the cofactor endpoints and ordinary-input symmetry, and asserts each row of the table. It applies the same separator recurrence as the [earlier formula computations](https://github.com/MoistGavin/pnp-circuit-97013/blob/main/formula/README.md), with one specified negative literal made available in both formulas.

The [complementary upper bound](clamp.md) limits the cone to nine binary gates and at most six reads after pruning.

The [extension through signature cost six](layers-5-6/README.md) then narrows the cone to seven through nine binary gates and at most four reads.
