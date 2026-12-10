import VerifyCircuit97013Unroll
import VerifyCircuit97013FirstSplits

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013EightBinary

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013PaidEdge VerifyCircuit97013FirstSplits VerifyCircuit97013ReadLedger
open VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll
open scoped BigOperators

private theorem input_mass_sum (n : Nat) (gs : List Gate) (weight : Fin (n+1) → Nat) :
    (∑ w ∈ Finset.range (n+1), (unroll n gs w).mass weight) = ∑ i, weight i := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro w mem
  have hw := Finset.mem_range.1 mem
  simp [unroll_input n gs w hw, Formula.mass, hw]

private theorem literal_mass {n : Nat} {gs : List Gate} (clean : CleanL (n+1) gs)
    (p : Fin (n+1)) (w : Nat) (lit : LiteralOf (n+1) gs p w) (weight : Fin (n+1) → Nat) :
    (unroll n gs w).mass weight = weight p := by
  rcases lit with raw | ⟨r,g,idx,entry,_,sources⟩
  · rw [raw, unroll_input n gs p p.isLt]
    rfl
  · rw [idx, wire_mass clean weight r g entry, sources]
    simp [unroll_input n gs p p.isLt, Formula.mass]

private theorem two_literal_mass {n : Nat} {f : (Fin (n+1) → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least (n+1) f gs o) (nc : RestrNC f) (depends : ∀ i, Dep f i)
    (p q : Fin (n+1)) (a b : Nat) (different : a ≠ b)
    (la : LiteralOf (n+1) gs p a) (lb : LiteralOf (n+1) gs q b)
    (ra : 2 ≤ readCount gs a) (rb : 2 ≤ readCount gs b) (tight : binaryCount gs = n+2)
    (weight : Fin (n+1) → Nat) :
    (unroll n gs o).mass weight = (∑ i, weight i) + (weight p + weight q) := by
  let S : Finset Nat := {a,b}
  let A : Nat → Nat := fun w => (unroll n gs w).mass weight
  have repeated (w : Nat) (member : w ∈ S) : 2 ≤ readCount gs w := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with e | e
    · simpa only [e] using ra
    · simpa only [e] using rb
  have nconst := dep_nc (depends 0)
  have subset : S ⊆ liveWires (n+1) gs o := fun w hw =>
    readCount_mem_live L nconst nc (by have r := repeated w hw; omega)
  have amount : (n+1) + S.card = binaryCount gs + 1 := by
    rw [tight, show S.card = 2 from Finset.card_pair different]
  have readexact := tight_read_counts L nconst nc depends S repeated amount
  have weighted := weighted_output L nconst nc depends A (wire_mass L.hcl weight)
  have extras : (∑ w ∈ liveWires (n+1) gs o, (readCount gs w - 1) * A w) = ∑ w ∈ S, A w := by
    calc
      _ = ∑ w ∈ liveWires (n+1) gs o, if w ∈ S then A w else 0 := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [readexact w hw]
        by_cases mem : w ∈ S <;> simp [mem]
      _ = _ := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 subset]
  rw [extras, show (∑ w ∈ S, A w) = A a + A b from Finset.sum_pair different] at weighted
  change (unroll n gs o).mass weight = (∑ w ∈ Finset.range (n+1), (unroll n gs w).mass weight) +
    ((unroll n gs a).mass weight + (unroll n gs b).mass weight) at weighted
  rw [input_mass_sum, literal_mass L.hcl p a la weight, literal_mass L.hcl q b lb weight] at weighted
  exact weighted

/-- With at least five lossless inputs, a least circuit needs two more binary gates than inputs. -/
theorem stable_requires_binary {n : Nat} {f : (Fin (n+1) → Bool) → Bool} {gs : List Gate} {o : Nat}
    (atLeastFive : 4 ≤ n) (L : Least (n+1) f gs o) (nc : RestrNC f)
    (depends : ∀ i, Dep f i) (keep : ∀ p, Keeps f p) : n+3 ≤ binaryCount gs := by
  have weak := binary_floor_from_stable_inputs L nc depends keep
  by_contra below
  have tight : binaryCount gs = n+2 := by omega
  obtain ⟨p,q,different, ⟨a,la,i,j,ij,ri,rj⟩, ⟨b,lb,k,l,kl,rk,rl⟩⟩ := first_splits L nc depends keep
  have distinct : a ≠ b := by
    intro equal
    subst b
    exact different (literal_unique la lb)
  have mass := two_literal_mass L nc depends p q a b distinct la lb (reads_twice ij ri rj)
    (reads_twice kl rk rl) tight
  let F := unroll n gs o
  let S : Finset (Fin (n+1)) := (Finset.univ.erase p).erase q
  have omitp : p ∉ S := by simp [S]
  have omitq : q ∉ S := by simp [S]
  have card : S.card = n-1 := by
    have qinside : q ∈ (Finset.univ : Finset (Fin (n+1))).erase p := by simp [different.symm]
    change (((Finset.univ : Finset (Fin (n+1))).erase p).erase q).card = n-1
    rw [Finset.card_erase_of_mem qinside, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, Fintype.card_fin]
    omega
  have leaf_amount : F.leaves = n+3 := by
    have one := mass (fun _ => 1)
    change F.mass (fun _ => 1) = (∑ _ : Fin (n+1), (1 : Nat)) + (1 + 1) at one
    simp [Formula.mass_one] at one
    omega
  have singleton_amount : F.singletons S = S.card := by
    have sum : (∑ i : Fin (n+1), if i ∈ S then (1 : Nat) else 0) = S.card := by
      rw [Finset.sum_ite_mem]
      simp
    have item := mass (fun i => if i ∈ S then 1 else 0)
    change F.mass (fun i => if i ∈ S then 1 else 0) =
      (∑ i : Fin (n+1), if i ∈ S then (1 : Nat) else 0) +
        ((if p ∈ S then 1 else 0) + (if q ∈ S then 1 else 0)) at item
    simpa [Formula.mass_set, sum, omitp, omitq] using item
  have once (r : Fin (n+1)) (member : r ∈ S) : F.occurs r = 1 := by
    obtain ⟨neq, rest⟩ := Finset.mem_erase.1 member
    have nep := (Finset.mem_erase.1 rest).1
    have sum : (∑ i : Fin (n+1), if i = r then (1 : Nat) else 0) = 1 := by simp
    have item := mass (fun i => if i = r then 1 else 0)
    change F.mass (fun i => if i = r then 1 else 0) =
      (∑ i : Fin (n+1), if i = r then (1 : Nat) else 0) +
        ((if p = r then 1 else 0) + (if q = r then 1 else 0)) at item
    simpa [Formula.mass_indicator, sum, nep.symm, neq.symm] using item
  have output : o < n+1+gs.length := by
    by_contra ho
    obtain ⟨x,y,neq⟩ := dep_nc (depends 0)
    apply neq
    rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  have computes : (fun x => F.eval x) = f := by
    funext x
    exact (unroll_evaluates L.hcl x o output).trans (L.hev x)
  have stable : Stable (fun x => F.eval x) := by
    rw [computes]
    exact fun p q neq b => keep p q neq (depends q) b
  have notAnchor : ¬ F.anchor S := by
    intro anchor
    have one : F.leaves = 1 := by
      generalize eqF : F = G at anchor ⊢
      cases G with
      | lit i phase => rfl
      | merge op l r => exact (show False from anchor).elim
    omega
  have price := lossless_formula_budget S F stable once notAnchor
  omega

#print axioms stable_requires_binary

end VerifyCircuit97013EightBinary
