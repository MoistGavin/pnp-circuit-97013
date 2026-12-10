import VerifyCircuit97013Conditional13

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace VerifyCircuit97013CofactorFacts

open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013Conditional13

private def row (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

private def witnesses : Fin 6 → Fin 6 → Fin 2 → Nat := ![ ![ ![ 0, 0 ], ![ 36, 1 ], ![ 34, 1 ], ![ 48, 1 ], ![ 40, 1 ], ![ 6, 1 ] ], ![ ![ 4, 2 ], ![ 0, 0 ], ![ 1, 34 ], ![ 1, 50 ], ![ 1, 42 ], ![ 1, 6 ] ], ![ ![ 2, 4 ], ![ 1, 36 ], ![ 0, 0 ], ![ 1, 52 ], ![ 1, 44 ], ![ 1, 6 ] ], ![ ![ 2, 8 ], ![ 1, 44 ], ![ 1, 42 ], ![ 0, 0 ], ![ 1, 40 ], ![ 1, 14 ] ], ![ ![ 2, 16 ], ![ 1, 52 ], ![ 1, 50 ], ![ 1, 48 ], ![ 0, 0 ], ![ 1, 22 ] ], ![ ![ 2, 32 ], ![ 1, 36 ], ![ 1, 34 ], ![ 1, 48 ], ![ 1, 40 ], ![ 0, 0 ] ] ]

private theorem checks :
    ∀ p q : Fin 6, q ≠ p → ∀ b : Bool,
      let x := row (witnesses p q ⟨b.toNat, by cases b <;> decide⟩)
      falseCofactor (Function.update (Function.update x q (!x q)) p b) ≠
        falseCofactor (Function.update x p b) := by decide +kernel

/-- Fixing one input preserves essential dependence on each other input. -/
theorem all_restrictions_lossless (p q : Fin 6) (different : q ≠ p) (b : Bool) :
    Dep (fun x => falseCofactor (Function.update x p b)) q :=
  ⟨row (witnesses p q ⟨b.toNat, by cases b <;> decide⟩), checks p q different b⟩

/-- Its increasing complement is true on exactly five assignments of Hamming weight two. -/
theorem two_input_count :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun ij => ij.1 < ij.2 ∧ falseCofactor (fun i => decide (i = ij.1 ∨ i = ij.2)) = false)).card = 5 := by
  decide +kernel

theorem endpoints : falseCofactor (fun _ => false) = true ∧
    falseCofactor (fun _ => true) = false := by decide +kernel

#print axioms all_restrictions_lossless
#print axioms two_input_count

end VerifyCircuit97013CofactorFacts
