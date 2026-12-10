# One-NOT circuits with at most one reused binary gate

Let \(f\) be the Boolean function with decimal truth table \(27018376255036494321698597066071\), indexed by \(\sum_{i=0}^6 2^i x_i\), and put \(g=\neg f\). A circuit for \(f\) with one NOT and at most one reused binary gate requires **at least 17 gates**. Reuse is counted after tracing each operand through NOTs. The known 17-gate formula uses one NOT and attains the bound. [Formula upper bound](../formula/README.md)

## The positive circuit and its two formulas

Replace the circuit's sole NOT output by a free input \(y\). The resulting output \(H(x,y)\) is monotone in all its inputs. The endpoint values \(f(0^7)=1\) and \(f(1^7)=0\) imply \(H(0^7,1)=1\) and \(H(1^7,0)=0\). Consequently \(H(x,y)=y\) for every \(x,y\), so the sole NOT already computes \(f\).

Keep just the ancestor cone of the NOT. Its operand is a positive AND/OR circuit computing \(g\) with at most 15 binary gates. The minimum monotone formula size of \(g\) is 16, so the reused binary gate must still be present and reused there. The verifier recovers the 16-gate formula minimum independently on the minimal true and maximal false rows. Its separator recurrence partitions positive obligations at OR and negative obligations at AND, and tests each raw variable as a leaf of cost zero. These rows determine a monotone function. [Earlier formula calculation](https://github.com/MoistGavin/pnp-circuit-97013/blob/main/formula/README.md)

Call the reused gate's output \(h\), let \(k\) be the number of binary gates in its cone, and let \(q\) count the other binary gates. The cone of \(h\) is a formula. Every ancestor gate of \(h\) reaches the output through \(h\), since a distinct path would branch at a second reused binary gate. Cutting all \(d\ge 2\) reads of \(h\) turns the rest of the circuit into a formula \(F(h,x_R)\), where \(R\) consists of its distinct raw input coordinates. Its \(q+1\) leaves give \(|R|\le q+1-d\).

Suppose the full circuit has at most 16 gates. The positive circuit then has \(k+q\le 15\). The outer-formula checks below exclude \(q\le 7\), forcing \(k\le 7\). The independent [small-cone check](small-cone.md) proves \(k+q\ge 16\) whenever \(k\le 8\), a contradiction. The no-reuse case is already a formula.

## Replacing the outer formula when it has at most four gates

For an assignment \(r\) to \(R\), put \(A(r)=g(r,0^{\overline R})\) and \(B(r)=g(r,1^{\overline R})\). Whenever \(A=B\), the cofactor of \(g\) is constant. When \(A=0\) and \(B=1\), the cofactor is nonconstant, so the monotone function \(F(\cdot,r)\) on the helper input must be the identity. Thus the circuit computes

\[
g(x)=A(x_R)\lor\bigl(h(x)\land B(x_R)\bigr).
\]

If \(q\le 4\), then \(|R|\le 3\). The verifier checks the following facts on all supports of that size. Write \(z=x_0\).

- When \(|R|\le 1\), the extrema are \(A=0\) and \(B=1\).
- When \(|R|=2\), \(B=1\). The function \(A\) is \(z\land a\) if \(R\) contains \(z\) and one other input \(a\), and zero otherwise.
- When \(|R|=3\) and \(z\) is absent, \(B=1\). The function \(A\) is the conjunction of all three inputs for each of the four ordinary star triples, and zero otherwise.
- When \(|R|=3\) and \(R\) contains \(z,a,b\), \(A=z\land(a\lor b)\). Here \(B=1\) except for the three coordinate sets \(\{0,1,6\},\{0,2,5\},\{0,3,4\}\), where \(B=z\lor a\lor b\).

Outside the three exceptional supports, the displayed expression has one occurrence of \(h\) and costs at most \(|R|\le q\) gates. On an exceptional support, \(q\le 4\) and the leaf count force \(q=4\) and \(d=2\). For each \(r\), monotonicity in the helper input implies \(F(0,r)\le A(r)\) and \(F(1,r)\ge B(r)\). The verifier enumerates the truth tables of four-gate formulas on \(h,z,a,b\) using two copies of \(h\) and filters by those inequalities. The six possible functions are

\[
h,\quad h\lor za,\quad h\lor zb,\quad h\lor zab,\quad h\lor z(a\lor b),\quad h\land(z\lor a\lor b).
\]

Each expression uses \(h\) once and at most three gates. Substituting the cone formula for that occurrence in either case gives a monotone formula for \(g\) with at most \(k+q\le 15\) gates. This contradicts the formula minimum, so \(q\ge 5\) and \(k\le 10\).

## Outer formulas with five to seven gates

For each set \(R\) with at most \(q-1\) raw coordinates, enumerate the monotone truth tables of formulas with up to \(q\) binary gates on \(h,x_R\). Build one table of minimum costs with arbitrary uses of \(h\), one with at most one use, and one with zero uses. A binary gate joins two arbitrary formulas for the first table, one zero-use and one at-most-one-use formula for the second, or two zero-use formulas for the third. A formula for the outer function with at most one \(h\) and at most \(q\) gates would give a formula for \(g\) with at most 15 gates, so discard such outer functions.

For each remaining outer function, check \(F(0,r)\le A(r)\) and \(F(1,r)\ge B(r)\) for all \(r\). When \(F(0,r)=0\) and \(F(1,r)=1\), the actual helper must agree with \(g\) on every input whose projection to \(R\) is \(r\). Apply that requirement to the minimal true and maximal false inputs of \(g\). The formula verifier's subset costs give a lower bound on \(k\) over each resulting set of sample obligations.

| Outer gates \(q\) | Maximum helper gates \(15-q\) | Retained pairs of \(R\) and outer function | Minimum helper cost on the required samples |
| ---: | ---: | ---: | ---: |
| 5 | 10 | 15 | 14 |
| 6 | 9 | 364 | 13 |
| 7 | 8 | 4,156 | 11 |

Each minimum exceeds the helper budget. Thus \(q\ge 8\) and \(k\le 7\).

## Higher multiplicity

Here \(d\) counts reads in the remaining positive circuit. If \(d\ge 4\) and \(q\le d+2\), then \(|R|\le 3\). For \(q\le 5\) the support has size at most two and the inexpensive replacement above applies. For \(q\ge 6\) the direct expression \(A\lor(h\land B)\) uses at most six gates on every support of size at most three, including the exceptional ones. Both cases again contradict the formula minimum. Thus \(q\ge d+3\) and \(k\le 12-d\) when \(d\ge4\). Three reads are covered by the bound \(k\le10\).

## Replay

Run the three checks from this directory with Node.js and its standard library.

```sh
node verify.mjs
node verify-large-cone.mjs
node verify-small-cone.mjs
```

The first covers the cofactor cases for an outer formula with at most four gates. The second checks the exact counts and helper floors in the table. The third enumerates the inner signatures for cones up to eight gates and computes the outer minimum for each orbit.
