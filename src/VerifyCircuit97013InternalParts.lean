import VerifyCircuit97013PositiveLayout
import VerifyCircuit97013MarkedUnroll

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013InternalParts

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013Endpoint VerifyCircuit97013ReadLedger VerifyCircuit97013FormulaLedger
open VerifyCircuit97013Unroll VerifyCircuit97013MarkedUnroll VerifyCircuit97013PositiveLayout
open scoped BigOperators

private theorem extra_in_range (D : Layout) : D.extra < 6 + D.gates.length :=
  Finset.mem_range.1 (Finset.mem_erase.1 D.extraLive).2

private theorem output_in_range (D : Layout) : D.output < 6 + D.gates.length := by
  by_contra h
  obtain ⟨u,v,neq⟩ := dep_nc (positive_dep 0)
  apply neq
  rw [← D.least.hev, ← D.least.hev, vl_beyond D.gates u D.output (by omega),
    vl_beyond D.gates v D.output (by omega)]

def inner (D : Layout) : Formula 7 := (unroll 5 D.gates D.extra).reindex Fin.castSucc

def outer (D : Layout) : Formula 7 := cutWire D.gates D.extra D.output

private theorem reindex_positive {n m : Nat} (f : Formula n) (rename : Fin n → Fin m)
    (positive : f.Positive) : (f.reindex rename).Positive := by
  induction f with
  | lit i phase => exact positive
  | merge op l r il ir => exact ⟨il positive.1, ir positive.2⟩

theorem inner_positive (D : Layout) : (inner D).Positive :=
  reindex_positive _ _ (unroll_positive D.least.hcl D.positive D.extra (extra_in_range D))

theorem outer_positive (D : Layout) (internal : 6 ≤ D.extra) : (outer D).Positive := by
  have all (w : Nat) : w < 6+D.gates.length → (cutWire D.gates D.extra w).Positive := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
        intro within
        by_cases same : w = D.extra
        · have marker : mark D.extra w = some (.lit (Fin.last 6) false) := by simp [mark,same]
          rw [cutWire_here marker]
          rfl
        by_cases raw : w < 6
        · rw [cutWire_raw D.gates D.extra w internal raw]
          rfl
        obtain ⟨q,rfl⟩ : ∃ q, w = 6+q := ⟨w-6,by omega⟩
        have hq : q < D.gates.length := by omega
        let g := D.gates[q]
        have entry : D.gates[q]? = some g := List.getElem?_eq_getElem hq
        rw [cutWire_gate D.least.hcl entry same]
        rcases D.least.hcl q g entry with ⟨op,_,_,_⟩ | ⟨ops,a,b,ha,hb,source⟩
        · exact (D.positive g (List.mem_of_getElem? entry) op).elim
        · have left := ih a ha (by omega)
          have right := ih b hb (by omega)
          rcases ops with op | op <;> simpa [applyGate,op,source,Formula.Positive] using And.intro left right
  exact all D.output (output_in_range D)

/-- The shared wire is represented by a single additional input to the outer formula. -/
theorem evaluate_parts (D : Layout) (internal : 6 ≤ D.extra) (x : Fin 6 → Bool) :
    (outer D).eval (extend x ((inner D).eval (extend x false))) = positiveCofactor x := by
  have valuation : extend x false ∘ Fin.castSucc = x := by funext i; simp
  have inner_eval : (inner D).eval (extend x false) = vl D.gates x D.extra := by
    rw [inner, Formula.reindex_eval, valuation]
    exact unroll_evaluates D.least.hcl x D.extra (extra_in_range D)
  rw [outer, inner_eval, cut_eval D.least.hcl D.extra internal x D.output (output_in_range D)]
  exact D.least.hev x

/-- The inner and outer formulas use the six raw inputs, the two raw repeats, and two cut leaves. -/
theorem parts_mass (D : Layout) (internal : 6 ≤ D.extra) (a : Fin 7 → Nat) :
    (inner D).mass a + (outer D).mass a = (∑ i : Fin 6, a (Fin.castSucc i)) +
      a (Fin.castSucc D.first) + a (Fin.castSucc D.second) + 2 * a (Fin.last 6) := by
  let A := fun w => (cutWire D.gates D.extra w).mass a
  let cut := D.extra - 6
  have cutEq : D.extra = 6+cut := by dsimp [cut]; omega
  have within : cut < D.gates.length := by have h := extra_in_range D; omega
  have raw (w : Nat) (h : w < 6) : A w = a (Fin.castSucc ⟨w,h⟩) := by
    simp [A, cutWire_raw D.gates D.extra w internal h, Formula.mass]
  have inputSum : (∑ w ∈ Finset.range 6, A w) = ∑ i : Fin 6, a (Fin.castSucc i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro w member
    have h := Finset.mem_range.1 member
    simp [raw w h, h]
  have cut_mass_eq : A D.extra = a (Fin.last 6) := by
    have here : mark D.extra D.extra = some (.lit (Fin.last 6) false) := by simp [mark]
    simp [A, cutWire_here here, Formula.mass]
  have equations (j : Nat) (g : Gate) (entry : D.gates[j]? = some g) :
      A (6+j) + (if j = cut then (inner D).mass a else 0) =
        (g.inputs.map A).sum + (if j = cut then a (Fin.last 6) else 0) := by
    by_cases same : j = cut
    · subst j
      have earlier (w : Nat) (hw : w ∈ g.inputs) : w < D.extra := by
        have e := (D.least.hcl cut g entry).lt w hw
        omega
      have counted w (hw : w ∈ g.inputs) : A w = (unroll 5 D.gates w).mass (a ∘ Fin.castSucc) := by
        have small := earlier w hw
        have bound := extra_in_range D
        change (cutWire D.gates D.extra w).mass a = _
        rw [cut_before D.least.hcl D.extra internal w small (by omega), Formula.reindex_mass]
      have source_eq : (g.inputs.map A).sum = (inner D).mass a := by
        rw [List.map_congr_left counted, inner, Formula.reindex_mass, cutEq,
          wire_mass D.least.hcl (a ∘ Fin.castSucc) cut g entry]
      rw [← cutEq, cut_mass_eq, source_eq]
      simp [Nat.add_comm]
    · have notCut : 6+j ≠ D.extra := by omega
      have step := cut_mass D.least.hcl D.extra a j g entry notCut
      simpa only [same, ite_false, Nat.add_zero] using step
  have budget := weighted_output_cut D.least (dep_nc (positive_dep 0)) positive_restrict
    positive_dep A cut ((inner D).mass a) (a (Fin.last 6)) within equations
  have first : A D.first.val = a (Fin.castSucc D.first) := raw D.first.val D.first.isLt
  have second : A D.second.val = a (Fin.castSucc D.second) := raw D.second.val D.second.isLt
  rw [inputSum, D.excess A, first, second, cut_mass_eq] at budget
  change (inner D).mass a + A D.output = _
  omega

#print axioms evaluate_parts
#print axioms parts_mass

end VerifyCircuit97013InternalParts
