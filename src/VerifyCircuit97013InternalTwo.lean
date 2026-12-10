import VerifyCircuit97013WeightedTight

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013InternalTwo

open VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll VerifyCircuit97013WeightedTight
open VerifyCircuit97013InternalLossless VerifyCircuit97013InternalParts VerifyCircuit97013PositiveLayout

private theorem no_single_here {D : Layout} {i : Fin 7} (internal : 6 ≤ D.extra)
    (missing : i ∉ innerSingles D) (occurs : 0 < (inner D).occurs i) : i ∉ singles D := by
  intro actual
  have budget := needs_single D internal i actual
  exact missing (Finset.mem_filter.2 ⟨actual,by omega⟩)

private theorem raw_repeat {D : Layout} {i : Fin 7} (h : i ∈ raw) (missing : i ∉ singles D) :
    i = Fin.castSucc D.first ∨ i = Fin.castSucc D.second := by
  by_cases p : i = Fin.castSucc D.first
  · exact Or.inl p
  by_cases q : i = Fin.castSucc D.second
  · exact Or.inr q
  exact (missing (by simp [singles,p,q,h])).elim

private theorem two_pair (D : Layout) (internal : 6 ≤ D.extra) (join : Bool) (l r : Formula 7)
    (rootEval : ∀ x, (inner D).eval x = bitop join (l.eval x) (r.eval x))
    (rootCount : ∀ i, (inner D).occurs i = l.occurs i + r.occurs i)
    (L : Piece (innerSingles D) l) :
    ∃ pair, L.op = !pair ∧ L.other.occurs (Fin.castSucc D.second) = 1 ∧
      ∀ x : Fin 7 → Bool, l.eval x = bitop (!pair) (x L.anchor)
        (bitop pair (x (Fin.castSucc D.first)) (x (Fin.castSucc D.second))) := by
  have noCut : l.occurs cut = 0 := by
    have total := inner_no_cut D
    change (inner D).occurs cut = 0 at total
    rw [rootCount] at total
    omega
  obtain ⟨pair,p,q,hp,hq,rawPair⟩ := L.raw_pair noCut
  have otherCount (i : Fin 7) : L.other.occurs i =
      (if p = i then 1 else 0) + (if q = i then 1 else 0) := by
    rw [rawPair]
    rfl
  have outside (i : Fin 7) (count : 0 < L.other.occurs i) : i ∉ innerSingles D := by
    intro member
    have none := L.noSingles
    rw [rawPair] at none
    change (if p ∈ innerSingles D then 1 else 0) + (if q ∈ innerSingles D then 1 else 0) = 0 at none
    rw [otherCount] at count
    by_cases first : p = i
    · rw [first,ite_eq_left member] at none
      omega
    by_cases second : q = i
    · rw [second,ite_eq_left member] at none
      omega
    · simp only [first,second,ite_false] at count
      omega
  have nonzero (i : Fin 7) (count : 0 < L.other.occurs i) : 0 < (inner D).occurs i := by
    rw [rootCount,L.occurs]
    omega
  have pCount : 0 < L.other.occurs p := by rw [otherCount,ite_eq_left rfl]; omega
  have qCount : 0 < L.other.occurs q := by rw [otherCount,ite_eq_left rfl]; omega
  have pRepeat := raw_repeat hp (no_single_here internal (outside p pCount) (nonzero p pCount))
  have qRepeat := raw_repeat hq (no_single_here internal (outside q qCount) (nonzero q qCount))
  have rAbsent : r.occurs L.anchor = 0 := by
    have total := (Finset.mem_filter.1 L.selected).2
    change (inner D).occurs L.anchor = 1 at total
    rw [rootCount] at total
    have count := L.anchor_count
    omega
  have different : L.anchor ≠ p := fun eq => outside p pCount (eq ▸ L.selected)
  have impossible (b : Bool) (constant : ∀ x : Fin 7 → Bool,
      x p = b → L.other.eval x = L.op) : False := by
    obtain ⟨x,y,agree,hx,hy,diff⟩ := inner_partial D internal p hp L.anchor L.selected different b
    apply diff
    rw [rootEval,rootEval,L.eval,L.eval,constant x hx,constant y hy,
      bitop_absorb_right,bitop_absorb_right,agree_if_absent r L.anchor x y agree rAbsent]
  have pq : p ≠ q := by
    intro eq
    apply impossible L.op
    intro x hx
    rw [rawPair,eval_merge,eval_lit,eval_lit,← eq,hx]
    cases pair <;> cases L.op <;> rfl
  have ops : L.op = !pair := by
    by_contra h
    have eq : L.op = pair := by
      revert h
      cases pair <;> cases L.op <;> decide
    apply impossible pair
    intro x hx
    rw [rawPair,eval_merge,eval_lit,eval_lit,hx,bitop_absorb_left,eq]
  have order : (p = Fin.castSucc D.first ∧ q = Fin.castSucc D.second) ∨
      (q = Fin.castSucc D.first ∧ p = Fin.castSucc D.second) := by
    rcases pRepeat with hp' | hp' <;> rcases qRepeat with hq' | hq'
    · exact (pq (hp'.trans hq'.symm)).elim
    · exact Or.inl ⟨hp',hq'⟩
    · exact Or.inr ⟨hq',hp'⟩
    · exact (pq (hp'.trans hq'.symm)).elim
  have repeats : Fin.castSucc D.first ≠ Fin.castSucc D.second := by
    intro eq
    exact D.distinct (Fin.ext (congrArg (fun i : Fin 7 => i.val) eq))
  refine ⟨pair,ops,?_,?_⟩
  · rcases order with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [otherCount,h1,h2] <;> simp [repeats]
  · intro x
    rw [L.eval,ops,rawPair,eval_merge,eval_lit,eval_lit]
    rcases order with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2]
    · rw [h1,h2,bitop_comm pair]

theorem no_two_inner (D : Layout) (internal : 6 ≤ D.extra)
    (two : (innerSingles D).card = 2) : False := by
  obtain ⟨tight,count⟩ := inner_tight_shape D internal
  obtain ⟨join,l,r,lb,rb,root⟩ := tight_two tight (count.trans two)
  have pos := inner_positive D
  rw [root] at pos
  obtain ⟨L⟩ := piece lb pos.1
  obtain ⟨R⟩ := piece rb pos.2
  have eval (x : Fin 7 → Bool) : (inner D).eval x = bitop join (l.eval x) (r.eval x) := by
    rw [root,eval_merge]
  have counts (i : Fin 7) : (inner D).occurs i = l.occurs i + r.occurs i := by
    rw [root,Formula.occurs]
  have swapEval (x : Fin 7 → Bool) : (inner D).eval x = bitop join (r.eval x) (l.eval x) := by
    rw [root,eval_merge,bitop_comm]
  have swapCount (i : Fin 7) : (inner D).occurs i = r.occurs i + l.occurs i := by
    rw [root,Formula.occurs,Nat.add_comm]
  obtain ⟨left,_,lcount,leval⟩ := two_pair D internal join l r eval counts L
  obtain ⟨right,_,rcount,reval⟩ := two_pair D internal join r l swapEval swapCount R
  have different : L.anchor ≠ R.anchor := by
    intro eq
    have once := (Finset.mem_filter.1 L.selected).2
    change (inner D).occurs L.anchor = 1 at once
    rw [counts] at once
    have lc := L.anchor_count
    have rc := R.anchor_count
    rw [← eq] at rc
    omega
  have lraw := singles_raw D (Finset.mem_filter.1 L.selected).1
  have rraw := singles_raw D (Finset.mem_filter.1 R.selected).1
  have anchor_second (i : Fin 7) (member : i ∈ innerSingles D) : i ≠ Fin.castSucc D.second :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 member).1).1
  have secondAbsent : (outer D).occurs (Fin.castSucc D.second) = 0 := by
    have total := occurrences_raw D internal D.second
    simp only [D.distinct,ite_false,eq_self,ite_true] at total
    rw [counts,L.occurs _,R.occurs _,lcount,rcount] at total
    omega
  by_cases same : left = right
  · obtain ⟨x,y,agree,hx,hy,diff⟩ := inner_pinned D internal (Fin.castSucc D.first)
      (Fin.castSucc D.second) (raw_cast _) (raw_cast _) secondAbsent
      (fun eq => D.distinct.symm (Fin.ext (congrArg (fun i : Fin 7 => i.val) eq))) left
    apply diff
    rw [eval,eval,leval,leval,reval,reval,← same,hx,hy,bitop_absorb_left,bitop_absorb_left,
      agree L.anchor (anchor_second _ L.selected),agree R.anchor (anchor_second _ R.selected)]
  · have absorb_l (x : Fin 7 → Bool) (op : join = !left) (pin : x L.anchor = join) :
        (inner D).eval x = join := by
      rw [eval,leval,← op,pin,bitop_absorb_left,bitop_absorb_left]
    have absorb_r (x : Fin 7 → Bool) (op : join = !right) (pin : x R.anchor = join) :
        (inner D).eval x = join := by
      rw [eval,reval,← op,pin,bitop_absorb_left,bitop_absorb_right]
    by_cases op : join = !left
    · obtain ⟨x,y,_,hx,hy,diff⟩ := inner_partial D internal L.anchor lraw R.anchor R.selected
        different.symm join
      exact diff ((absorb_l x op hx).trans (absorb_l y op hy).symm)
    · have other : join = !right := by
        revert same op
        cases join <;> cases left <;> cases right <;> decide
      obtain ⟨x,y,_,hx,hy,diff⟩ := inner_partial D internal R.anchor rraw L.anchor L.selected
        different join
      exact diff ((absorb_r x other hx).trans (absorb_r y other hy).symm)

#print axioms no_two_inner

end VerifyCircuit97013InternalTwo
