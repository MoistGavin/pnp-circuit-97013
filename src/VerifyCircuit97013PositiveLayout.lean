import VerifyCircuit97013Endpoint

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013PositiveLayout

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013ReadLedger
open VerifyCircuit97013Endpoint VerifyCircuit97013FirstSplits VerifyCircuit97013EightBinary
open VerifyCircuit97013Unroll VerifyCircuit97013FormulaLedger
open scoped BigOperators

structure Layout where
  gates : List Gate
  output : Nat
  least : Least 6 positiveCofactor gates output
  size : gates.length = 8
  positive : ∀ g ∈ gates, g.op ≠ .not
  first : Fin 6
  second : Fin 6
  distinct : first ≠ second
  extra : Nat
  extraLive : extra ∈ liveWires 6 gates output
  counts : ∀ w ∈ liveWires 6 gates output,
    readCount gates w = 1 + (if w ∈ ({first.val,second.val} : Finset Nat) then 1 else 0) +
      (if w = extra then 1 else 0)

private theorem twice_raw {gs : List Gate} (positive : ∀ g ∈ gs, g.op ≠ .not) {p : Fin 6}
    (split : Splits 6 gs p) : 2 ≤ readCount gs p := by
  obtain ⟨w, literal, a, b, different, ha, hb⟩ := split
  rcases literal with raw | ⟨r, g, _, entry, op, _⟩
  · rw [← raw]
    exact reads_twice different ha hb
  · exact (positive g (List.mem_of_getElem? entry) op).elim

theorem shape_at_cap8 (h : HasCircuitSize 6 positiveCofactor 8) : Nonempty Layout := by
  obtain ⟨gs,o,L,size,positive⟩ := positive_cap8_clean h
  obtain ⟨p,q,different,hp,hq⟩ := first_splits (n:=5) L positive_restrict positive_dep positive_keeps
  have ra := twice_raw positive hp
  have rb := twice_raw positive hq
  have distinct : p.val ≠ q.val := fun hq' => different (Fin.ext hq')
  have repeats (w : Nat) (hw : w ∈ ({p.val,q.val} : Finset Nat)) : 2 ≤ readCount gs w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hp' | hq'
    · simpa only [hp'] using ra
    · simpa only [hq'] using rb
  have eight := stable_requires_binary (n:=5) (by decide) L positive_restrict positive_dep positive_keeps
  have gate_count := gate_count_partition gs
  have exactBinary : binaryCount gs = 8 := by omega
  have amount : 6 + ({p.val,q.val} : Finset Nat).card + 1 = binaryCount gs + 1 := by
    rw [Finset.card_pair distinct, exactBinary]
  obtain ⟨extra, active, counts⟩ := one_read_left L (dep_nc (positive_dep 0)) positive_restrict
    positive_dep {p.val,q.val} repeats amount
  exact ⟨⟨gs,o,L,size,positive,p,q,different,extra,active,counts⟩⟩

theorem Layout.evaluates (D : Layout) (x : Fin 6 → Bool) :
    (unroll 5 D.gates D.output).eval x = positiveCofactor x := by
  have valid : D.output < 6 + D.gates.length := by
    by_contra h
    obtain ⟨u,v,neq⟩ := dep_nc (positive_dep 0)
    apply neq
    rw [← D.least.hev, ← D.least.hev, vl_beyond D.gates u D.output (by omega),
      vl_beyond D.gates v D.output (by omega)]
  exact (unroll_evaluates D.least.hcl x D.output valid).trans (D.least.hev x)

theorem Layout.repeat_live (D : Layout) :
    ({D.first.val,D.second.val} : Finset Nat) ⊆ liveWires 6 D.gates D.output := by
  intro w h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have inside : w < 6 := by rcases h with e | e <;> rw [e] <;> exact Fin.isLt _
  have different : D.output ≠ w := by
    intro e
    apply lit_contra positive_restrict (⟨w,inside⟩ : Fin 6) false
    intro x
    rw [← D.least.hev, e, vl_input D.gates x w inside]
    simp
  exact Finset.mem_erase.2 ⟨different.symm, Finset.mem_range.2 (by omega)⟩

theorem Layout.excess (D : Layout) (A : Nat → Nat) :
    (∑ w ∈ liveWires 6 D.gates D.output, (readCount D.gates w - 1) * A w) =
      A D.first.val + A D.second.val + A D.extra := by
  let live := liveWires 6 D.gates D.output
  let pair : Finset Nat := {D.first.val,D.second.val}
  have out : (∑ w ∈ live, (readCount D.gates w - 1) * A w) =
      (∑ w ∈ pair, A w) + A D.extra := by
    calc
      _ = ∑ w ∈ live, ((if w ∈ pair then A w else 0) + (if w = D.extra then A w else 0)) := by
        apply Finset.sum_congr rfl
        intro w mem
        have count := D.counts w mem
        change readCount D.gates w = 1 + (if w ∈ pair then 1 else 0) +
          (if w = D.extra then 1 else 0) at count
        rw [count]
        by_cases e : w = D.extra
        · subst w
          by_cases p : D.extra ∈ pair
          · simpa [p] using Nat.two_mul (A D.extra)
          · simp [p]
        · by_cases p : w ∈ pair <;> simp [p, e]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 D.repeat_live,
          Finset.sum_ite_eq']
        simp [show D.extra ∈ live from D.extraLive]
        rfl
  have different : D.first.val ≠ D.second.val := fun h => D.distinct (Fin.ext h)
  change (∑ w ∈ live, (readCount D.gates w - 1) * A w) = _
  rw [out, show (∑ w ∈ pair, A w) = A D.first.val + A D.second.val from Finset.sum_pair different]

/-- The single extra read contributes the measure of its wire in addition to the two raw reads. -/
theorem Layout.mass (D : Layout) (weight : Fin 6 → Nat) :
    (unroll 5 D.gates D.output).mass weight =
      (∑ i, weight i) + (weight D.first + weight D.second) +
        (unroll 5 D.gates D.extra).mass weight := by
  let A := fun w => (unroll 5 D.gates w).mass weight
  have raw : (∑ w ∈ Finset.range 6, A w) = ∑ i, weight i := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro w member
    have hw := Finset.mem_range.1 member
    simp [A, unroll_input 5 D.gates w hw, Formula.mass, hw]
  have weighted := weighted_output D.least (dep_nc (positive_dep 0)) positive_restrict
    positive_dep A (wire_mass D.least.hcl weight)
  have a : A D.first.val = weight D.first := by
    simp [A, unroll_input 5 D.gates D.first.val D.first.isLt, Formula.mass]
  have b : A D.second.val = weight D.second := by
    simp [A, unroll_input 5 D.gates D.second.val D.second.isLt, Formula.mass]
  change A D.output = (∑ i, weight i) + (weight D.first + weight D.second) + A D.extra
  rw [raw, D.excess A, a, b] at weighted
  omega

#print axioms shape_at_cap8
#print axioms Layout.mass

end VerifyCircuit97013PositiveLayout
