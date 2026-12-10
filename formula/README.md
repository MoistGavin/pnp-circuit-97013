# Exact formula sizes for L-meta-97013

Let \(f(x)\) be the Boolean function whose bit table is \(27018376255036494321698597066071\). Number the variables \(x_0,\ldots,x_6\) and use the bit at index \(\sum_i 2^i x_i\). Over binary AND, binary OR, and unary NOT, with each gate costing one, the minimum formula size is **17 gates for \(f\)** and **16 gates for \(\neg f\)**. For \(f\), fixing the output gate to AND or to OR raises the exact minimum to **18** in each case. The same lower bounds apply to circuits in which only input wires may fan out more than once.

## Exact lower bound from 25 inputs

Let \(A\) be the following inputs on which \(\neg f\) is true and \(B\) those on which \(\neg f\) is false. The verifier derives the minimal true inputs and maximal false inputs directly from the bit table, then appends the additional inputs in this display.

| Set | Input indices |
| --- | --- |
| \(A\) | 3, 5, 9, 17, 22, 33, 42, 65, 76, 112, 127 |
| \(B\) | 1, 14, 50, 60, 84, 90, 102, 104, 2, 4, 8, 16, 32, 64 |

For each nonempty \(R\subseteq A,C\subseteq B\), compute two separator costs. In phase zero the formula must be true on \(R\) and false on \(C\). In phase one it must have the opposite values.

A single variable contributes a zero-gate candidate exactly when it has the prescribed values on both sets. For phase zero, a root OR can partition \(R\) between its children, and each child must be false on all of \(C\). A root AND partitions \(C\), and each child must be true on all of \(R\). For phase one the operators exchange roles. In each case inspect all nonempty bipartitions, adding one to the sum of the two child costs. Given any valid separator with a binary root, assign each sample on the partitioned side to one child that supplies the required value. If one side of the partition is empty, a single child already separates the entire state without the root gate. Thus empty partitions cannot improve the optimum. Conversely each bipartition and pair of child separators gives the corresponding valid formula.

Call the resulting minima \(D_0,D_1\), with root NOT omitted from those candidates. Two adjacent NOT gates can be canceled. A formula with root NOT can therefore take one plus a separator of the opposite phase whose root is a variable or binary gate. The exact costs are
\[
\min(D_0,1+D_1),\qquad \min(D_1,1+D_0).
\]
The binary candidates only refer to proper subrectangles, so the recurrence is finite. Its final costs are \(16,17\). Any formula for the full function must separate these samples. The row and column splits use the same structure as the Karchmer–Wigderson formula correspondence, with the two phases accounting for the cost of internal NOT gates. [Karchmer and Wigderson, *Monotone circuits for connectivity require super-logarithmic depth*](https://doi.org/10.1137/0403021)

For \(f\), the best nonempty split at an AND root and the best at an OR root each cost 18 on these samples. If a split has an empty side, one child alone already separates every sample. That child costs at least 17, and the root adds one more gate. Every optimal 17-gate formula for \(f\) therefore has a NOT at the root. A 16-gate circuit with a binary root must gain at least two gate occurrences when its shared gates are unfolded into a formula.

A second separator calculation proves that **every circuit of at most 16 gates for \(f\) must reuse a binary gate**, even allowing reuse of raw-input negations. [Binary reuse proof and replay](../binary-reuse/README.md)

## Matching formulas

The replay reconstructs a formula with one NOT gate at the root. Its child is the following monotone 16-gate formula for \(\neg f\).

\[
\begin{aligned}
&[x_6\land((x_4\land x_5)\lor(x_2\land x_3)\lor x_0)]\\
{}\lor{}&[x_1\land((x_3\land x_5)\lor(x_2\land x_4))]\\
{}\lor{}&[x_0\land(x_1\lor x_2\lor x_3\lor x_4\lor x_5)].
\end{aligned}
\]
The verifier counts the reconstructed gates and evaluates both outputs on all 128 inputs. It also finds monotone 16-gate formulas for the complement with each type of binary root. Applying De Morgan's law at their roots produces the matching 18-gate witnesses for \(f\).

~~~sh
node formula-97013.mjs
~~~

The replay uses Node.js and the standard library. It allocates about 352 MiB for the dynamic-programming tables.
