import VerifyCircuit97013PaidEdge
import VerifyCircuit97013ReadLedger

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013FirstSplits

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013PaidEdge VerifyCircuit97013ReadLedger

def LiteralOf (m : Nat) (gs : List Gate) (v : Fin m) (w : Nat) : Prop :=
  w = v ∨ ∃ r g, w = m + r ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
    g.inputs = [(v : Nat)]

def Splits (m : Nat) (gs : List Gate) (v : Fin m) : Prop :=
  ∃ w, LiteralOf m gs v w ∧ ∃ p q, p ≠ q ∧ Reads gs p w ∧ Reads gs q w

theorem literal_unique {m : Nat} {gs : List Gate} {p q : Fin m} {w : Nat}
    (pa : LiteralOf m gs p w) (qa : LiteralOf m gs q w) : p = q := by
  rcases pa with raw | ⟨a, ga, wa, ea, _, ia⟩ <;>
    rcases qa with raw' | ⟨b, gb, wb, eb, _, ib⟩
  · exact Fin.ext (raw.symm.trans raw')
  · have hp := p.isLt
    omega
  · have hq := q.isLt
    omega
  · have ab : a = b := by omega
    subst b
    have eq := Option.some.inj (ea.symm.trans eb)
    subst gb
    exact Fin.ext (List.cons.inj (ia.symm.trans ib)).1

theorem first_splits {n : ℕ} {f : (Fin (n+1) → Bool) → Bool}
    {gs : List Gate} {o : Nat}
    (L : Least (n+1) f gs o) (hnc : RestrNC f)
    (depends : ∀ i, Dep f i) (keep : ∀ z, Keeps f z) :
    ∃ p q : Fin (n+1), p ≠ q ∧ Splits (n+1) gs p ∧ Splits (n+1) gs q := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    exact dep_nc (depends 0)
  by_cases hex : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op ≠ GateOp.not
  swap
  · exfalso
    push Not at hex
    have ht : ∀ r < gs.length, ∀ g, gs[r]? = some g → g.op = GateOp.not :=
      fun r _ g hg => hex r g hg
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨v, c, hv, _⟩ := L.lit_wire hfnc gs.length ht o hol hol
      exact lit_contra hnc v c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, y, hxy⟩ := hfnc
      apply hxy
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  obtain ⟨g, hg, hgop⟩ := Nat.find_spec hex
  set t := Nat.find hex with htdef
  have ht : ∀ r < t, ∀ g', gs[r]? = some g' → g'.op = GateOp.not := by
    intro r hr g' hg'
    by_contra hne
    exact Nat.find_min hex hr ⟨g', hg', hne⟩
  have htl : t < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rcases L.hcl t g hg with ⟨hop, _⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact absurd hop hgop
  obtain ⟨vj, cj, hvj, hsj⟩ := L.lit_wire hfnc t ht j hj (by omega)
  obtain ⟨vk, ck, hvk, hsk⟩ := L.lit_wire hfnc t ht k hk (by omega)
  have hRj : Reads gs t j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs t k := ⟨g, hg, by rw [hin]; simp⟩
  have gateEval (u : Fin (n + 1) → Bool) :
      vl gs u (n + 1 + t) = g.op.eval [xor (u vj) cj, xor (u vk) ck] := by
    rw [vl_gate gs L.hcl _ t g hg, hin]
    simp only [List.map_cons, List.map_nil, hvj, hvk]
  have hvjk : vj ≠ vk := by
    intro e
    by_cases phase : cj = ck
    · exact L.no_alias hfnc t htl j hj (fun u => by
        rw [gateEval, hvj, e, phase]
        rcases hop with op | op <;> rw [op]
        all_goals cases u vk <;> cases ck <;> rfl)
    · rcases hop with op | op
      · exact L.no_const hfnc t htl false (fun u => by
          rw [gateEval, e, op]
          cases cj <;> cases ck <;> cases u vk <;> first | contradiction | rfl)
      · exact L.no_const hfnc t htl true (fun u => by
          rw [gateEval, e, op]
          cases cj <;> cases ck <;> cases u vk <;> first | contradiction | rfl)

  have agree_one (w : Nat) (v : Fin (n+1)) (c : Bool) (nosplit : ¬ Splits (n+1) gs v)
      (read : Reads gs t w)
      (shape : w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧
        g'.op = GateOp.not ∧ g'.inputs = [(v : ℕ)])
      (val : ∀ u, vl gs u w = xor (u v) c)
      (u u' : Fin (n+1) → Bool) (ag : ∀ i, i ≠ v → u i = u' i)
      (same : vl gs u (n+1+t) = vl gs u' (n+1+t)) : f u = f u' := by
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (v : ℕ) ∨ a = w) (o+1) ?_ ?_ o (by omega) ?_
    · intro a ha outsideB
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      exact ag ⟨a, ha⟩ (fun e => outsideB (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ outsideB hr _
      obtain ⟨a, ha, hBa⟩ := hr
      have hnotw : n + 1 + p' ≠ w := fun e => outsideB (Or.inr e)
      have use : Reads gs p' a := ⟨g', hp', ha⟩
      have atT : p' = t := by
        rcases shape with raw | ⟨r, g₀, _, negwire, entry, op, src⟩
        · have e : a = v := by rcases hBa with e | e <;> omega
          rw [e] at use
          have rawread : Reads gs t v := by rw [← raw]; exact read
          by_contra dif
          exact nosplit ⟨v, Or.inl rfl, p', t, dif, use, rawread⟩
        · rcases hBa with e | e
          · rw [e] at use
            have rawread : Reads gs r v := ⟨g₀, entry, by rw [src]; simp⟩
            have dif : p' ≠ r := fun eq => hnotw (by rw [eq, negwire])
            exact (nosplit ⟨v, Or.inl rfl, p', r, dif, use, rawread⟩).elim
          · rw [e] at use
            by_contra dif
            exact nosplit ⟨w, Or.inr ⟨r, g₀, negwire, entry, op, src⟩, p', t, dif, use, read⟩
      simpa only [atT] using same
    · intro ho
      rcases ho with ho | ho
      · exact lit_contra hnc v false (fun x => by rw [← L.hev, ho, vl_input gs x v v.isLt]; simp)
      · exact lit_contra hnc v c (fun x => by rw [← L.hev, ho, val])
  have forbidden (v z : Fin (n+1)) (different : v ≠ z)
      (b : Bool) (one : ∀ u u', (∀ i, i ≠ v → u i = u' i) →
        vl gs u (n+1+t) = vl gs u' (n+1+t) → f u = f u')
      (pin : ∀ u u' : Fin (n+1) → Bool, u z = b → u' z = b →
        vl gs u (n+1+t) = vl gs u' (n+1+t)) : False := by
    obtain ⟨x, hx⟩ := keep z v different (depends v) b
    apply hx
    apply one
    · intro i ne
      by_cases iz : i = z
      · simp [iz]
      · simp [Function.update_of_ne iz, Function.update_of_ne ne]
    · apply pin <;> simp only [Function.update_self]
  have split_j : Splits (n+1) gs vj := by
    by_contra one
    let b := if g.op = .and then ck else !ck
    apply forbidden vj vk hvjk b (agree_one j vj cj one hRj hsj hvj)
    intro u u' b1 b2
    rw [gateEval, gateEval, b1, b2]
    rcases hop with op | op
    · have hb : b = ck := ite_eq_left op
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vj <;> cases u' vj <;> rfl
    · have ne : g.op ≠ .and := fun eq => GateOp.noConfusion (op.symm.trans eq)
      have hb : b = !ck := ite_eq_right ne
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vj <;> cases u' vj <;> rfl
  have split_k : Splits (n+1) gs vk := by
    by_contra one
    let b := if g.op = .and then cj else !cj
    apply forbidden vk vj hvjk.symm b (agree_one k vk ck one hRk hsk hvk)
    intro u u' b1 b2
    rw [gateEval, gateEval, b1, b2]
    rcases hop with op | op
    · have hb : b = cj := ite_eq_left op
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vk <;> cases u' vk <;> rfl
    · have ne : g.op ≠ .and := fun eq => GateOp.noConfusion (op.symm.trans eq)
      have hb : b = !cj := ite_eq_right ne
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vk <;> cases u' vk <;> rfl
  exact ⟨vj, vk, hvjk, split_j, split_k⟩

theorem binary_floor_from_stable_inputs {n : ℕ} {f : (Fin (n+1) → Bool) → Bool}
    {gs : List Gate} {o : Nat}
    (L : Least (n+1) f gs o) (hnc : RestrNC f)
    (depends : ∀ i, Dep f i) (keep : ∀ z, Keeps f z) : n + 2 ≤ binaryCount gs := by
  obtain ⟨p, q, pq, ⟨a, la, i, j, difa, aq, ar⟩, ⟨b, lb, k, l, difb, bq, br⟩⟩ :=
    first_splits L hnc depends keep
  have dif : a ≠ b := fun e => pq (literal_unique la (e.symm ▸ lb))
  have ra := reads_twice difa aq ar
  have rb := reads_twice difb bq br
  have both : ∀ w ∈ ({a,b} : Finset Nat), 2 ≤ readCount gs w := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e
    · simpa only [e] using ra
    · simpa only [e] using rb
  have budget := binary_budget_for_repeated L (dep_nc (depends 0)) hnc depends {a,b} both
  rw [Finset.card_pair dif] at budget
  omega

#print axioms binary_floor_from_stable_inputs

end VerifyCircuit97013FirstSplits
