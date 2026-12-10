import PEqualNP.Library.LRAT.LinkN2

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def cofactorTarget (x : Fin 5 → Bool) : Bool :=
  (56038239 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def cofactorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

noncomputable def sourceRows (e j : Nat) : List (List Nat) :=
  cofactorRows.flatMap fun r => (List.range (5 + j + 1)).flatMap fun k => srcEq 5 7 e j k r

noncomputable def gateRows (j : Nat) : List (List Nat) :=
  cofactorRows.flatMap fun r => gateCl 5 7 j r

noncomputable def lexRows (j : Nat) : List (List Nat) :=
    (List.range (5 + j + 1)).flatMap fun a =>
      ((List.range a).map fun b => [Q (ix 5 7 1 j a), Q (ix 5 7 1 (j + 1) b)] ++ lexBase 5 7 j) ++
      (List.range (5 + j + 1)).flatMap fun c =>
        ((List.range c).map fun d =>
          [Q (ix 5 7 1 j a), Q (ix 5 7 1 (j + 1) a), Q (ix 5 7 2 j c), Q (ix 5 7 2 (j + 1) d)] ++
            lexBase 5 7 j) ++
        [[Q (ix 5 7 1 j a), Q (ix 5 7 1 (j + 1) a), Q (ix 5 7 2 j c), Q (ix 5 7 2 (j + 1) c),
            Q (ix 5 7 0 j 1)] ++ lexBase 5 7 j,
         [Q (ix 5 7 1 j a), Q (ix 5 7 1 (j + 1) a), Q (ix 5 7 2 j c), Q (ix 5 7 2 (j + 1) c),
            Q (ix 5 7 0 (j + 1) 0)] ++ lexBase 5 7 j]

noncomputable def originalFormula : List (List Nat) :=
  enc2 5 7 (rowFun 5 cofactorTarget) cofactorRows

theorem formula_sources :
    fSrcEq 5 7 cofactorRows =
      [1, 2].flatMap (fun e => (List.range 7).flatMap (sourceRows e)) := rfl

theorem formula_gates :
    fGate 5 7 cofactorRows = (List.range 7).flatMap gateRows := rfl

theorem formula_lex :
    fLex 5 7 = (List.range 6).flatMap lexRows := rfl

end VerifyCircuit97013Cofactor8Replay
