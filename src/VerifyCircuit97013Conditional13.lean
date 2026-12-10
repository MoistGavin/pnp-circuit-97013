
import VerifyCircuit97013PaidEdge
import Circuit97013ExactCofactor

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace VerifyCircuit97013Conditional13

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013PaidEdge

abbrev Inputs := Fin 7 → Bool

def target (x : Inputs) : Bool := (27018376255036494321698597066071 : Nat).testBit (tableIndex x)

def falseCofactor (x : Fin 6 → Bool) : Bool := (5934155881076055 : Nat).testBit (tableIndex x)

private def row (r : Nat) : Inputs := fun i => r.testBit i.val

private def fixed (p : Fin 7) (b : Bool) (x : Inputs) : Bool :=
  target (Function.update x p b)

private def keepingRows : Fin 7 → Fin 2 → Nat := ![![0, 0], ![20, 0], ![18, 0], ![34, 0], ![6, 0], ![10, 0], ![12, 0]]

private theorem keep_check :
    ∀ p : Fin 7, p ≠ 0 → ∀ b : Bool,
      let x := row (keepingRows p ⟨b.toNat, by cases b <;> decide⟩)
      fixed 0 b (Function.update x p (!x p)) ≠ fixed 0 b x := by decide +kernel

private theorem keeps_first : Keeps target 0 := by
  intro p outside _ b
  exact ⟨row (keepingRows p ⟨b.toNat, by cases b <;> decide⟩), keep_check p outside b⟩

private def separateRows : Fin 7 → Fin 7 → Fin 3 → Nat := ![![![0, 0, 0], ![4, 20, 4], ![2, 18, 2], ![2, 34, 2], ![2, 6, 2], ![2, 10, 2], ![2, 12, 2]], ![![20, 4, 4], ![0, 0, 0], ![1, 1, 40], ![1, 1, 20], ![1, 1, 40], ![1, 1, 20], ![1, 1, 12]], ![![18, 2, 2], ![1, 1, 40], ![0, 0, 0], ![1, 1, 18], ![1, 1, 72], ![1, 1, 10], ![1, 1, 18]], ![![34, 2, 2], ![1, 1, 20], ![1, 1, 18], ![0, 0, 0], ![1, 1, 6], ![1, 1, 68], ![1, 1, 34]], ![![6, 2, 2], ![1, 1, 40], ![1, 1, 72], ![1, 1, 6], ![0, 0, 0], ![1, 1, 6], ![1, 1, 6]], ![![10, 2, 2], ![1, 1, 20], ![1, 1, 10], ![1, 1, 68], ![1, 1, 6], ![0, 0, 0], ![1, 1, 10]], ![![12, 2, 2], ![1, 1, 12], ![1, 1, 18], ![1, 1, 34], ![1, 1, 6], ![1, 1, 10], ![0, 0, 0]]]

private theorem sep_check :
    ∀ p q : Fin 7, p ≠ q →
      let a := row (separateRows p q 0)
      let b := row (separateRows p q 1)
      let c := row (separateRows p q 2)
      (target (set2 a p true q false) ≠ target (set2 a p false q false)) ∧
      (target (set2 b p false q true) ≠ target (set2 b p false q false)) ∧
      (target (set2 c p true q false) ≠ target (set2 c p false q true)) := by decide +kernel

private theorem no_funnel : NoFunnel target := by
  apply noFunnel_of_sep
  intro p q different _ _
  obtain ⟨ha, hb, hc⟩ := sep_check p q different
  exact ⟨⟨row (separateRows p q 0), ha⟩, ⟨row (separateRows p q 1), hb⟩,
    ⟨row (separateRows p q 2), hc⟩⟩

private theorem nc_check : ∀ (p : Fin 7) (b : Bool), fixed p b (row 0) ≠ fixed p b (row 127) := by
  decide +kernel

private theorem nc : RestrNC target := fun p _ b => ⟨row 0, row 127, nc_check p b⟩

private def proj6 : Fin 7 → (Fin 7 → Fin 6) := ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 3, 4, 5], ![0, 1, 0, 2, 3, 5, 4], ![0, 1, 2, 0, 5, 3, 4], ![0, 1, 3, 5, 0, 2, 4], ![0, 1, 5, 3, 2, 0, 4], ![0, 5, 1, 3, 2, 4, 0]]
private def proj5 : Fin 7 → (Fin 7 → Fin 5) := ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 3, 4], ![0, 0, 0, 1, 2, 4, 3], ![0, 0, 1, 0, 4, 2, 3], ![0, 0, 2, 4, 0, 1, 3], ![0, 0, 4, 2, 1, 0, 3], ![0, 4, 0, 2, 1, 3, 0]]

private theorem false_eq :
    ∀ (p : Fin 7), p ≠ 0 → ∀ x : Fin 6 → Bool, fixed p false (x ∘ proj6 p) = falseCofactor x := by
  decide +kernel

private theorem true_zero_eq :
    ∀ (p : Fin 7), p ≠ 0 → ∀ x : Fin 5 → Bool,
      fixed p true (Function.update (x ∘ proj5 p) 0 false) =
        VerifyCircuit97013Cofactor8Replay.cofactorTarget x := by
  decide +kernel

private theorem true_dep_check :
    ∀ p : Fin 7, p ≠ 0 → fixed p true (Function.update (row 0) 0 true) ≠ fixed p true (row 0) := by
  decide +kernel

private theorem true_nc_check :
    ∀ p : Fin 7, p ≠ 0 → fixed p true (Function.update (row 0) 0 false) ≠
        fixed p true (Function.update (row 127) 0 false) := by
  decide +kernel

private theorem project_size {m n : Nat} (pi : Fin n → Fin m)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) (s : Nat)
    (eq : ∀ x, f (x ∘ pi) = g x)
    (h : HasCircuitSize n f s) : HasCircuitSize m g s := by
  obtain ⟨C, fanin, size, eval⟩ := relabel_size pi f s h
  exact ⟨C, fanin, size, fun x => (eval x).trans (eq x)⟩

private theorem true_floor (p : Fin 7) (outside : p ≠ 0) (s : Nat)
    (h : HasCircuitSize 7 (fixed p true) s) : 9 ≤ s := by
  by_contra tooSmall
  obtain ⟨C, fanin, size, eval⟩ := h
  have cap : HasCircuitSize 7 (fixed p true) (7 + 1) := ⟨C, fanin, by omega, eval⟩
  have dp : Dep (fixed p true) 0 := ⟨row 0, true_dep_check p outside⟩
  have nonconstant : ∃ x y : Inputs,
      fixed p true (Function.update x 0 false) ≠ fixed p true (Function.update y 0 false) :=
    ⟨row 0, row 127, true_nc_check p outside⟩
  have reduced := one_gate_at 6 (fixed p true) 0 false 7 dp nonconstant cap
  have projected := project_size (proj5 p) _ _ 7 (true_zero_eq p outside) reduced
  have := VerifyCircuit97013Cofactor8Replay.lower 7 projected
  omega

/-- Only the six-input false cofactor's ten-gate lower bound remains a premise. -/
theorem lower13 (hfalse : ∀ s, HasCircuitSize 6 falseCofactor s → 10 ≤ s)
    (s : Nat) (h : HasCircuitSize 7 target s) : 13 ≤ s := by
  have dep : ∃ p, Dep target p := ⟨0, row 2, by decide +kernel⟩
  obtain ⟨p, outside, _, pays⟩ := fanout_away 6 target s dep nc no_funnel 0 keeps_first h
  have left (t : Nat) (hc : HasCircuitSize 7 (fixed p false) t) : 10 ≤ t :=
    hfalse t (project_size (proj6 p) _ _ t (false_eq p outside) hc)
  have right := true_floor p outside
  rcases pays with ⟨⟨a, ha, ca⟩, ⟨b, hb, cb⟩⟩ |
      ⟨⟨a, ha, ca⟩, ⟨b, hb, cb⟩⟩ | ⟨⟨a, ha, ca⟩, ⟨b, hb, cb⟩⟩
  · have := left a ca
    omega
  · have := left a ca
    omega
  · have := right b cb
    omega

#print axioms lower13

end VerifyCircuit97013Conditional13
