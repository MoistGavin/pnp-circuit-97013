# Small shared cones for L-meta-97013

Let \(f\) be the seven-input function with decimal truth table \(27018376255036494321698597066071\), indexed by \(\sum_{i=0}^6 2^i x_i\). Write \(g=\neg f\). A binary AND/OR circuit for \(g\) with exactly one reused gate needs at least **16 binary gates** if the reused gate and all its binary ancestors together have at most eight gates. The bound allows any number of reads of the reused gate.

This excludes that class from circuits for \(f\) with exactly one NOT and at most 16 total gates. Indeed, replacing the NOT output by an independent input \(y\) gives a monotone outer function \(H(x,y)\). The endpoints of \(f\) give \(H(0^7,1)=1\) and \(H(1^7,0)=0\), so \(H(x,y)=y\). Keeping only the NOT and its ancestors leaves a positive circuit for \(g\) below the NOT. A formula for \(g\) already needs 16 binary gates, so a putative smaller positive circuit retains the reused gate. [Earlier formula proof and replay](https://github.com/MoistGavin/pnp-circuit-97013/blob/main/formula/README.md)

## Separating formulas

Cut every use of the one shared gate. Its definition becomes an inner formula, and the remaining gates form an outer formula on the raw inputs and a free leaf for the inner output. A binary gate inside the inner cone cannot also feed the outer formula directly, since that would introduce a second reused gate. The two formula sizes therefore sum to the circuit's binary gate count.

The verifier derives the 10 minimal true and eight maximal false inputs of \(g\), and records each formula's outputs on these 18 inputs as a bit mask. On these samples, it enumerates the signatures of all positive inner formulas up to minimum cost eight. At cost zero the available signatures are the seven raw input columns. At cost \(t\), combine every pair of signatures from layers whose costs sum to \(t-1\) by AND or OR. A minimum formula has minimum children for their respective signatures because a cheaper child with the same signature could replace one of them. Recording a signature only at its first cost is therefore exhaustive for minimum signature costs. It also covers an inner formula of structural size \(k\) whose signature occurs at some cheaper cost \(t\le k\).

For each inner signature, the verifier computes the least number of binary gates in an outer formula that separates the samples, permitting the helper leaf freely. A state asks for truth on a nonempty subset of the positive samples and falsity on a nonempty subset of the negative samples. A leaf costs zero if its signature meets both obligations. At OR, try each nonempty bipartition of the positive subset, with the full negative subset for both children. At AND, partition the negative subset, with the full positive subset for both children. The partition follows by assigning each sample on the split side to a child that meets its obligation. An empty part is dispensable because the other child alone supplies a separator. The two children cost the sum of their minima, and the root adds one. This recurrence allows arbitrary helper multiplicity and gives the exact outer minimum for each signature.

Permuting the vertices of the ordinary \(K_4\) relabels the six ordinary inputs and fixes input zero. The verifier checks all 24 permutations on all 128 inputs. Each relabeling preserves the positive and negative sample sets and gives a size-preserving bijection of inner and outer formulas. One representative therefore suffices per signature orbit. The verifier checks that all computed images remain in their minimum-cost layer. There is no sampling of signatures or of formulas for the outer recurrence.

| Minimum inner signature cost | Signatures | Orbits | Minimum sum of inner and outer costs |
| ---: | ---: | ---: | ---: |
| 1 | 42 | 6 | 16 |
| 2 | 251 | 25 | 16 |
| 3 | 944 | 73 | 16 |
| 4 | 2,567 | 163 | 16 |
| 5 | 6,856 | 376 | 16 |
| 6 | 13,412 | 707 | 16 |
| 7 | 20,406 | 1,023 | 17 |
| 8 | 26,200 | 1,300 | 17 |

For a zero-cost signature, the helper is identical on the samples to a raw input. The outer minimum is 16 for each of these seven signatures as well. Thus for every helper cone size at most eight, its actual size plus the outer minimum is at least 16. The result uses the sample bound directly. The 18 rows also determine every monotone function separating them, since they are the minimal true and maximal false inputs of \(g\).

For a helper with exactly seven or eight binary gates, the sum is at least 17. If its minimum signature cost equals its actual size, the corresponding table entry gives 17. If its signature is cheaper, charging the actual size instead adds at least one to the lower bound of 16. This also excludes those two helper sizes in a 17-gate circuit for \(f\) with exactly one NOT and exactly one reused binary gate.

## Replay

Run `node verify-small-cone.mjs` in this directory. The verifier needs only Node.js and its standard library. It prints and checks one record for each row of the table. The binary formula recurrence follows the earlier local `circuit97013_single_shared.py` and `circuit97013_formula.c` implementations. The JavaScript replay checks all eight layers without the native library.
