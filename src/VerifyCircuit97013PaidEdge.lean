import PEqualNP.MetaComplexity.Helpers.ReadersExport

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013PaidEdge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Readers

def Keeps {m : Nat} (f : (Fin m → Bool) → Bool) (z : Fin m) : Prop :=
  ∀ p, p ≠ z → Dep f p → ∀ b, Dep (fun x => f (Function.update x z b)) p

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

private theorem funnel_away (L : Least (n + 1) f gs o) (hdep : ∃ p, Dep f p) (hnc : RestrNC f)
    (z : Fin (n+1)) (preserves : Keeps f z)
    (h1 : ∀ (i : Fin (n + 1)), i ≠ z → ∀ (p q : ℕ), Reads gs p i → Reads gs q i → p = q)
    (h2 : ∀ (i : Fin (n + 1)), i ≠ z → ∀ (r : ℕ) (g : Gate), gs[r]? = some g → g.op = GateOp.not →
      (i : ℕ) ∈ g.inputs → ∀ p q : ℕ, Reads gs p (n + 1 + r) → Reads gs q (n + 1 + r) → p = q) :
    ∃ p q : Fin (n + 1), p ≠ q ∧ Dep f p ∧ Dep f q ∧ PairFunnel f p q := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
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
  -- a reader of the variable of an operand
  have hRv : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) → ∃ r, Reads gs r v := by
    intro w v hw hs
    rcases hs with e | ⟨r, g', _, _, hg', _, hin'⟩
    · exact ⟨t, by rw [← e]; exact hw⟩
    · exact ⟨r, g', hg', by rw [hin']; simp⟩
  -- the only reader outside the operand of the operand and its variable is `t`
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), v ≠ z → Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = t := by
    intro w v outside hw hs p' a ha hr hne
    rcases hs with e | ⟨r, g', _, er, hg', hop', hin'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact h1 v outside p' t hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨g', hg', by rw [hin']; simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := h1 v outside p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact h2 v outside r g' hg' hop' (by rw [hin']; simp) p' t hr hw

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
  obtain ⟨rj, hrj⟩ := hRv j vj hRj hsj
  obtain ⟨rk, hrk⟩ := hRv k vk hRk hsk
  have hdj := L.read_dep hfnc vj rj hrj
  have hdk := L.read_dep hfnc vk rk hrk
  have agree_one (w : Nat) (v : Fin (n+1)) (c : Bool) (outside : v ≠ z)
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
      have atT := hopnd w v outside read shape p' a hBa ⟨g',hp',ha⟩
        (fun e => outsideB (Or.inr e))
      simpa only [atT] using same
    · intro ho
      rcases ho with ho | ho
      · exact lit_contra hnc v false (fun x => by rw [← L.hev, ho, vl_input gs x v v.isLt]; simp)
      · exact lit_contra hnc v c (fun x => by rw [← L.hev, ho, val])
  have forbidden (v : Fin (n+1)) (outside : v ≠ z) (dep : Dep f v)
      (b : Bool) (one : ∀ u u', (∀ i, i ≠ v → u i = u' i) →
        vl gs u (n+1+t) = vl gs u' (n+1+t) → f u = f u')
      (pin : ∀ u u' : Fin (n+1) → Bool, u z = b → u' z = b →
        vl gs u (n+1+t) = vl gs u' (n+1+t)) : False := by
    obtain ⟨x, hx⟩ := preserves v outside dep b
    apply hx
    apply one
    · intro i ne
      by_cases iz : i = z
      · simp [iz]
      · simp [Function.update_of_ne iz, Function.update_of_ne ne]
    · apply pin <;> simp only [Function.update_self]
  have no_j : vj ≠ z := by
    intro e
    have outside : vk ≠ z := fun k0 => hvjk (e.trans k0.symm)
    let b := if g.op = .and then cj else !cj
    apply forbidden vk outside hdk b (agree_one k vk ck outside hRk hsk hvk)
    intro u u' b1 b2
    rw [gateEval, gateEval, e, b1, b2]
    rcases hop with op | op
    · have hb : b = cj := ite_eq_left op
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vk <;> cases u' vk <;> rfl
    · have ne : g.op ≠ .and := fun eq => GateOp.noConfusion (op.symm.trans eq)
      have hb : b = !cj := ite_eq_right ne
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vk <;> cases u' vk <;> rfl
  have no_k : vk ≠ z := by
    intro e
    have outside : vj ≠ z := fun j0 => hvjk (j0.trans e.symm)
    let b := if g.op = .and then ck else !ck
    apply forbidden vj outside hdj b (agree_one j vj cj outside hRj hsj hvj)
    intro u u' b1 b2
    rw [gateEval, gateEval, e, b1, b2]
    rcases hop with op | op
    · have hb : b = ck := ite_eq_left op
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vj <;> cases u' vj <;> rfl
    · have ne : g.op ≠ .and := fun eq => GateOp.noConfusion (op.symm.trans eq)
      have hb : b = !ck := ite_eq_right ne
      rw [op, hb]
      cases cj <;> cases ck <;> cases u vj <;> cases u' vj <;> rfl
  -- the function sees `x vj`, `x vk` only through gate `t`
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ vj → i ≠ vk → u i = u' i) →
      vl gs u (n + 1 + t) = vl gs u' (n + 1 + t) → f u = f u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (vj : ℕ) ∨ n + 1 + p' = (vk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = t := by
        rcases hBa' with e | e | e | e
        · exact hopnd j vj no_j hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk no_k hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j vj no_j hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk no_k hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (vj : ℕ) ∨ o = (vk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact lit_contra hnc vj false (fun x => by
          rw [← L.hev, e, vl_input gs x vj vj.isLt]; simp)
      · exact lit_contra hnc vk false (fun x => by
          rw [← L.hev, e, vl_input gs x vk vk.isLt]; simp)
      · exact lit_contra hnc vj cj (fun x => by rw [← L.hev, e, hvj])
      · exact lit_contra hnc vk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ vj → i ≠ vk →
      set2 x vj a vk b i = set2 x vj a' vk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x vj vk a b i e1 e2, set2_o x vj vk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x vj a vk b) (n + 1 + t) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ t g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  refine ⟨vj, vk, hvjk, hdj, hdk, ?_⟩
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl


theorem fanout_away (m : ℕ) (f : (Fin (m + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (z : Fin (m + 1)) (keeps : Keeps f z) (h : HasCircuitSize (m + 1) f s) :
    ∃ y : Fin (m + 1), y ≠ z ∧ Dep f y ∧ Pays f y s := by
  classical
  have hfnc : ∃ x y : Fin (m + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  obtain ⟨gs, o, L, hls⟩ := exists_least (m + 1) f s hfnc h
  have mono : ∀ y, Pays f y gs.length → Pays f y s := by
    intro y hp
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩
    · exact Or.inr (Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
    · exact Or.inr (Or.inr ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
  by_cases hA : ∃ (i : Fin (m + 1)) (p q : ℕ), i ≠ z ∧ p ≠ q ∧ Reads gs p i ∧ Reads gs q i
  · obtain ⟨i, p, q, iz, hpq, hp, hq⟩ := hA
    have hd := L.read_dep hfnc i p hp
    exact ⟨i, iz, hd, mono i (L.two_readers i (hnc i hd) p q hpq hp hq)⟩
  by_cases hB : ∃ (i : Fin (m + 1)) (r : ℕ) (g : Gate), i ≠ z ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
      (i : ℕ) ∈ g.inputs ∧ ∃ p q : ℕ, p ≠ q ∧ Reads gs p (m + 1 + r) ∧ Reads gs q (m + 1 + r)
  · obtain ⟨i, r, g, iz, hr, hop, hin, p, q, hpq, hp, hq⟩ := hB
    have hd := L.read_dep hfnc i r ⟨g, hr, hin⟩
    obtain ⟨d1, d2⟩ := L.not_two_readers i (hnc i hd) r g hr hop hin p q hpq hp hq
    exact ⟨i, iz, hd, mono i (Or.inl ⟨d1, d2⟩)⟩
  exfalso
  obtain ⟨p, q, hpq, hdp, hdq, hf⟩ := funnel_away L hdep hnc z keeps
    (fun i iz p q hp hq => by
      by_contra hne
      exact hA ⟨i, p, q, iz, hne, hp, hq⟩)
    (fun i iz r g hr hop hin p q hp hq => by
      by_contra hne
      exact hB ⟨i, r, g, iz, hr, hop, hin, p, q, hne, hp, hq⟩)
  exact hnf p q hpq hdp hdq hf

#print axioms fanout_away

end VerifyCircuit97013PaidEdge
