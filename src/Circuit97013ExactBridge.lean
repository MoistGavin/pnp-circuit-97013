import Circuit97013ExactPacks
import Circuit97013ExactCheck00
import Circuit97013ExactCheck01
import Circuit97013ExactCheck02
import Circuit97013ExactCheck03
import Circuit97013ExactCheck04
import Circuit97013ExactCheck05
import Circuit97013ExactCheck06
import Circuit97013ExactCheck07
import Circuit97013ExactCheck08
import Circuit97013ExactCheck09
import Circuit97013ExactCheck10
import Circuit97013ExactCheck11
import Circuit97013ExactCheck12
import Circuit97013ExactCheck13
import Circuit97013ExactCheck14
import Circuit97013ExactCheck15
import Circuit97013ExactCheck16
import Circuit97013ExactCheck17
import Circuit97013ExactCheck18
import Circuit97013ExactCheck19
import Circuit97013ExactCheck20
import Circuit97013ExactCheck21
import Circuit97013ExactCheck22
import Circuit97013ExactCheck23
import Circuit97013ExactCheck24
import Circuit97013ExactCheck25
import Circuit97013ExactCheck26
import Circuit97013ExactCheck27
import Circuit97013ExactCheck28
import Circuit97013ExactCheck29
import Circuit97013ExactCheck30
import Circuit97013ExactCheck31
import Circuit97013ExactCheck32
import Circuit97013ExactCheck33
import Circuit97013ExactCheck34
import Circuit97013ExactCheck35
import Circuit97013ExactCheck36
import Circuit97013ExactCheck37
import Circuit97013ExactCheck38

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem exact_formula : originalFormula = Fparts := by
  have r6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  have r7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  simp only [originalFormula, enc2, enc, formula_sources, formula_gates, formula_lex,
    r6, r7, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    match0, match1, match2, match3, match4, match5, match6, match7, match8, match9, match10, match11, match12, match13, match14, match15, match16, match17, match18, match19, match20, match21, match22, match23, match24, match25, match26, match27, match28, match29, match30, match31, match32, match33, match34, match35, match36, match37, match38, Fparts]

#print axioms exact_formula

end VerifyCircuit97013Cofactor8Replay
