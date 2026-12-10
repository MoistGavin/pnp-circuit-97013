import PEqualNP.MetaComplexity.Helpers.ReadersExport

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013ReadLedger

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open scoped BigOperators

def readCount (gs : List Gate) (w : Nat) : Nat := (gs.flatMap Gate.inputs).count w

private def isBinary (g : Gate) : Bool :=
  match g.op with
  | .not => false
  | _ => true

def binaryCount (gs : List Gate) : Nat := (gs.filter isBinary).length

def unaryCount (gs : List Gate) : Nat := (gs.filter fun g => !(isBinary g)).length

theorem gate_count_partition (gs : List Gate) : binaryCount gs + unaryCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      unfold binaryCount unaryCount at ih ⊢
      cases h : isBinary g <;> simp [h] <;> omega

private theorem filter_one_member {α : Type} (p : α → Bool) {xs : List α} {a : α}
    (member : a ∈ xs) (kept : p a = true) : 1 ≤ (xs.filter p).length :=
  Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.2 ⟨member, kept⟩))

private theorem filter_two_indices {α : Type} (p : α → Bool) {xs : List α} {i j : Nat} {a b : α}
    (ha : xs[i]? = some a) (hb : xs[j]? = some b) (pa : p a = true) (pb : p b = true)
    (different : i ≠ j) : 2 ≤ (xs.filter p).length := by
  induction xs generalizing i j with
  | nil => simp at ha
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (different rfl).elim
          | succ j =>
              have ax := Option.some.inj (List.getElem?_cons_zero.symm.trans ha)
              subst a
              have btail := List.getElem?_cons_succ.symm.trans hb
              have count := filter_one_member p (List.mem_of_getElem? btail) pb
              simp [pa]
              omega
      | succ i =>
          cases j with
          | zero =>
              have bx := Option.some.inj (List.getElem?_cons_zero.symm.trans hb)
              subst b
              have atail := List.getElem?_cons_succ.symm.trans ha
              have count := filter_one_member p (List.mem_of_getElem? atail) pa
              simp [pb]
              omega
          | succ j =>
              have atail := List.getElem?_cons_succ.symm.trans ha
              have btail := List.getElem?_cons_succ.symm.trans hb
              have count := ih atail btail (fun e => different (congrArg Nat.succ e))
              cases hx : p x <;> simp [hx] <;> omega

theorem unary_indices_equal {gs : List Gate} {i j : Nat} {a b : Gate}
    (atMostOne : unaryCount gs ≤ 1) (ha : gs[i]? = some a) (hb : gs[j]? = some b)
    (pa : a.op = .not) (pb : b.op = .not) : i = j := by
  by_contra different
  have akeep : !(isBinary a) = true := by simp [isBinary, pa]
  have bkeep : !(isBinary b) = true := by simp [isBinary, pb]
  have count : 2 ≤ unaryCount gs := filter_two_indices (fun g => !(isBinary g)) ha hb akeep bkeep different
  omega

theorem unary_zero_excludes_not {gs : List Gate} (zero : unaryCount gs = 0)
    {g : Gate} (member : g ∈ gs) : g.op ≠ .not := by
  intro op
  have accepted : !(isBinary g) = true := by simp [isBinary, op]
  have positive : 1 ≤ unaryCount gs := filter_one_member (fun g => !(isBinary g)) member accepted
  omega

def liveWires (m : Nat) (gs : List Gate) (o : Nat) : Finset Nat :=
  (Finset.range (m + gs.length)).erase o

private theorem reads_mem {gs : List Gate} {q w : Nat} (h : Reads gs q w) :
    w ∈ gs.flatMap Gate.inputs := by
  obtain ⟨g, entry, member⟩ := h
  exact List.mem_flatMap.2 ⟨g, List.mem_iff_getElem?.2 ⟨q, entry⟩, member⟩

theorem reads_positive {gs : List Gate} {q w : Nat} (h : Reads gs q w) : 1 ≤ readCount gs w :=
  List.one_le_count_iff.2 (reads_mem h)

theorem reads_twice {gs : List Gate} {i j w : Nat} (different : i ≠ j)
    (hi : Reads gs i w) (hj : Reads gs j w) : 2 ≤ readCount gs w := by
  induction gs generalizing i j with
  | nil =>
      obtain ⟨g, entry, _⟩ := hi
      simp at entry
  | cons g rest ih =>
      change 2 ≤ (g.inputs ++ rest.flatMap Gate.inputs).count w
      rw [List.count_append]
      cases i with
      | zero =>
          cases j with
          | zero => exact (different rfl).elim
          | succ j =>
              obtain ⟨g', entry, member⟩ := hi
              have equal := Option.some.inj (List.getElem?_cons_zero.symm.trans entry)
              subst g'
              obtain ⟨g', entry, member'⟩ := hj
              have tail : Reads rest j w := ⟨g', List.getElem?_cons_succ.symm.trans entry, member'⟩
              have a := List.one_le_count_iff.2 member
              have b := reads_positive tail
              change 1 ≤ (rest.flatMap Gate.inputs).count w at b
              omega
      | succ i =>
          cases j with
          | zero =>
              obtain ⟨g', entry, member⟩ := hj
              have equal := Option.some.inj (List.getElem?_cons_zero.symm.trans entry)
              subst g'
              obtain ⟨g', entry, member'⟩ := hi
              have tail : Reads rest i w := ⟨g', List.getElem?_cons_succ.symm.trans entry, member'⟩
              have a := List.one_le_count_iff.2 member
              have b := reads_positive tail
              change 1 ≤ (rest.flatMap Gate.inputs).count w at b
              omega
          | succ j =>
              obtain ⟨ga, ea, ma⟩ := hi
              obtain ⟨gb, eb, mb⟩ := hj
              have ra : Reads rest i w := ⟨ga, List.getElem?_cons_succ.symm.trans ea, ma⟩
              have rb : Reads rest j w := ⟨gb, List.getElem?_cons_succ.symm.trans eb, mb⟩
              have lower := ih (fun eq => different (congrArg Nat.succ eq)) ra rb
              change 2 ≤ (rest.flatMap Gate.inputs).count w at lower
              omega

private theorem count_sum (m : Nat) (xs : List Nat) (inside : ∀ x ∈ xs, x < m) :
    (∑ w ∈ Finset.range m, xs.count w) = xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx : x ∈ Finset.range m := Finset.mem_range.2 (inside x List.mem_cons_self)
      have tail : ∀ y ∈ rest, y < m := fun y hy => inside y (List.mem_cons_of_mem x hy)
      simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons, ih tail]
      have one : (∑ w ∈ Finset.range m, if (x == w) = true then (1 : Nat) else 0) = 1 := by
        simp only [beq_iff_eq, Finset.sum_ite_eq, hx, ite_true]
      rw [one]

private theorem arities {m : Nat} {gs : List Gate} (clean : CleanL m gs) :
    ∀ g ∈ gs, g.inputs.length = 1 + (if isBinary g then 1 else 0) := by
  intro g member
  obtain ⟨i, entry⟩ := List.mem_iff_getElem?.1 member
  rcases clean i g entry with ⟨op, j, _, src⟩ | ⟨ops, j, k, _, _, src⟩
  · simp [isBinary, op, src]
  · rcases ops with op | op <;> simp [isBinary, op, src]

private theorem input_total (gs : List Gate)
    (arity : ∀ g ∈ gs, g.inputs.length = 1 + (if isBinary g then 1 else 0)) :
    (gs.flatMap Gate.inputs).length = gs.length + binaryCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      have tail : ∀ h ∈ rest, h.inputs.length = 1 + (if isBinary h then 1 else 0) :=
        fun h hh => arity h (List.mem_cons_of_mem g hh)
      simp only [List.flatMap_cons, List.length_append, arity g List.mem_cons_self,
        ih tail, List.length_cons, binaryCount, List.filter_cons]
      cases isBinary g <;> simp <;> omega

private theorem read_in_range {m : Nat} {gs : List Gate} (clean : CleanL m gs)
    {w : Nat} (h : w ∈ gs.flatMap Gate.inputs) : w < m + gs.length := by
  obtain ⟨g, member, read⟩ := List.mem_flatMap.1 h
  obtain ⟨q, entry⟩ := List.mem_iff_getElem?.1 member
  have l := reads_lt clean (show Reads gs q w from ⟨g, entry, read⟩)
  have i := (List.getElem?_eq_some_iff.1 entry).1
  omega

private theorem output_last {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f) :
    0 < gs.length ∧ o = m + (gs.length - 1) := by
  have input : m ≤ o := by
    by_contra h
    have small : o < m := by omega
    exact lit_contra restrict ⟨o, small⟩ false (fun x => by
      rw [← L.hev, vl_input gs x o small]
      simp)
  have output : o < m + gs.length := by
    by_contra h
    obtain ⟨x, y, diff⟩ := nonconstant
    apply diff
    rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  have positive : 0 < gs.length := by omega
  refine ⟨positive, ?_⟩
  by_contra different
  obtain ⟨q, later, reads⟩ := L.live nonconstant (gs.length - 1) (by omega) different
  have within := reads_len reads
  omega

private theorem output_unused {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f) :
    readCount gs o = 0 := by
  obtain ⟨_, last⟩ := output_last L nonconstant restrict
  apply List.count_eq_zero.2
  intro h
  obtain ⟨g, member, read⟩ := List.mem_flatMap.1 h
  obtain ⟨q, entry⟩ := List.mem_iff_getElem?.1 member
  have l := reads_lt L.hcl (show Reads gs q o from ⟨g, entry, read⟩)
  have k := (List.getElem?_eq_some_iff.1 entry).1
  omega

private theorem live_positive {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) : ∀ w ∈ liveWires m gs o, 1 ≤ readCount gs w := by
  intro w member
  obtain ⟨different, within⟩ := Finset.mem_erase.1 member
  by_cases hi : w < m
  · let i : Fin m := ⟨w, hi⟩
    obtain ⟨_, rd⟩ := L.dep_read i (depends i) (restrict i (depends i))
    exact reads_positive rd
  · have m' : w < m + gs.length := Finset.mem_range.1 within
    have e : w = m + (w - m) := by omega
    obtain ⟨_, _, rd⟩ := L.live nonconstant (w - m) (by omega) (fun z => different (e.trans z.symm))
    rw [e]
    exact reads_positive rd

theorem exact_read_budget {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) :
    (∑ w ∈ liveWires m gs o, (readCount gs w - 1)) + m = binaryCount gs + 1 := by
  obtain ⟨positive, last⟩ := output_last L nonconstant restrict
  have inside : o ∈ Finset.range (m + gs.length) := Finset.mem_range.2 (by omega)
  have unused := output_unused L nonconstant restrict
  have live := live_positive L nonconstant restrict depends
  have all := count_sum (m + gs.length) (gs.flatMap Gate.inputs) (fun _ => read_in_range L.hcl)
  have removed := Finset.sum_erase_add (Finset.range (m + gs.length)) (readCount gs) inside
  rw [unused, Nat.add_zero] at removed
  have totals : (∑ w ∈ liveWires m gs o, readCount gs w) = gs.length + binaryCount gs := by
    rw [liveWires, removed]
    exact all.trans (input_total gs (arities L.hcl))
  have subtotal : (∑ w ∈ liveWires m gs o, readCount gs w) =
      (∑ w ∈ liveWires m gs o, (readCount gs w - 1)) + (liveWires m gs o).card := by
    calc
      _ = ∑ w ∈ liveWires m gs o, ((readCount gs w - 1) + 1) :=
        Finset.sum_congr rfl (fun w hw => by have h := live w hw; omega)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have card : (liveWires m gs o).card = m + gs.length - 1 := by
    rw [liveWires, Finset.card_erase_of_mem inside, Finset.card_range]
  omega

theorem readCount_mem_live {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o w : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (positive : 0 < readCount gs w) : w ∈ liveWires m gs o := by
  have member := List.count_pos_iff.1 positive
  have within := read_in_range L.hcl member
  obtain ⟨_, last⟩ := output_last L nonconstant restrict
  refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 within⟩
  intro same
  obtain ⟨g, seen, use⟩ := List.mem_flatMap.1 member
  obtain ⟨q, entry⟩ := List.mem_iff_getElem?.1 seen
  have qWithin := (List.getElem?_eq_some_iff.1 entry).1
  have wEarlier := reads_lt L.hcl (show Reads gs q w from ⟨g, entry, use⟩)
  omega

theorem binary_budget_for_repeated {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate}
    {o : Nat} (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) (S : Finset Nat) (repeated : ∀ w ∈ S, 2 ≤ readCount gs w) :
    m + S.card ≤ binaryCount gs + 1 := by
  have subset : S ⊆ liveWires m gs o := fun w hw =>
    readCount_mem_live L nonconstant restrict (by have h := repeated w hw; omega)
  have lower : S.card ≤ ∑ w ∈ S, (readCount gs w - 1) := by
    calc
      S.card = ∑ _ ∈ S, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun w hw => by have h := repeated w hw; omega)
  have transfer := Finset.sum_le_sum_of_subset (f := fun w => readCount gs w - 1) subset
  have exactBudget := exact_read_budget L nonconstant restrict depends
  omega

theorem tight_read_counts {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) (S : Finset Nat) (repeated : ∀ w ∈ S, 2 ≤ readCount gs w)
    (tight : m + S.card = binaryCount gs + 1) :
    ∀ w ∈ liveWires m gs o, readCount gs w = if w ∈ S then 2 else 1 := by
  have subset : S ⊆ liveWires m gs o := fun w hw =>
    readCount_mem_live L nonconstant restrict (by have h := repeated w hw; omega)
  have filter : (liveWires m gs o).filter (fun w => w ∈ S) = S := by
    ext w
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨subset h, h⟩⟩
  have weights : (∑ w ∈ liveWires m gs o, if w ∈ S then (1 : Nat) else 0) = S.card := by
    rw [Finset.sum_boole (fun w => w ∈ S), filter]
    rfl
  have ledger := exact_read_budget L nonconstant restrict depends
  have cmp (w : Nat) : (if w ∈ S then 1 else 0) ≤ readCount gs w - 1 := by
    by_cases mem : w ∈ S
    · have h := repeated w mem
      simp [mem]
      omega
    · simp [mem]
  intro w member
  have component : readCount gs w - 1 = if w ∈ S then 1 else 0 := by
    by_contra different
    have lt : (if w ∈ S then 1 else 0) < readCount gs w - 1 := by have h := cmp w; omega
    have total := Finset.sum_lt_sum (fun i _ => cmp i) ⟨w, member, lt⟩
    omega
  have pos := live_positive L nonconstant restrict depends w member
  by_cases mem : w ∈ S <;> simp [mem] at component ⊢ <;> omega

theorem one_read_left {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) (S : Finset Nat) (repeated : ∀ w ∈ S, 2 ≤ readCount gs w)
    (amount : m + S.card + 1 = binaryCount gs + 1) :
    ∃ extra ∈ liveWires m gs o, ∀ w ∈ liveWires m gs o,
      readCount gs w = 1 + (if w ∈ S then 1 else 0) + (if w = extra then 1 else 0) := by
  let live := liveWires m gs o
  let designated := fun w : Nat => if w ∈ S then (1 : Nat) else 0
  let residual := fun w => (readCount gs w - 1) - designated w
  have subset : S ⊆ live := fun w hw =>
    readCount_mem_live L nonconstant restrict (by have h := repeated w hw; omega)
  have designated_sum : (∑ w ∈ live, designated w) = S.card := by
    change (∑ w ∈ live, if w ∈ S then (1 : Nat) else 0) = S.card
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 subset]
    simp
  have split (w : Nat) : readCount gs w - 1 = residual w + designated w := by
    change readCount gs w - 1 = ((readCount gs w - 1) - designated w) + designated w
    apply (Nat.sub_add_cancel ?_).symm
    by_cases hw : w ∈ S
    · have h := repeated w hw
      simp [designated, hw]
      omega
    · simp [designated, hw]
  have counts : (∑ w ∈ live, (readCount gs w - 1)) = (∑ w ∈ live, residual w) + S.card := by
    calc
      _ = ∑ w ∈ live, (residual w + designated w) := Finset.sum_congr rfl (fun w _ => split w)
      _ = _ := by rw [Finset.sum_add_distrib, designated_sum]
  have budget := exact_read_budget L nonconstant restrict depends
  change (∑ w ∈ live, (readCount gs w - 1)) + m = binaryCount gs + 1 at budget
  have total : (∑ w ∈ live, residual w) = 1 := by omega
  have someExtra : ∃ extra ∈ live, 0 < residual extra := by
    by_contra none
    have zeros (w : Nat) (hw : w ∈ live) : residual w = 0 := by
      by_contra nz
      exact none ⟨w, hw, by omega⟩
    have sumzero : (∑ w ∈ live, residual w) = 0 := Finset.sum_eq_zero zeros
    omega
  obtain ⟨extra, active, positive⟩ := someExtra
  have rest := Finset.sum_erase_add live residual active
  have hit : residual extra = 1 := by omega
  have restzero : (∑ w ∈ live.erase extra, residual w) = 0 := by omega
  refine ⟨extra, active, ?_⟩
  intro w member
  have value : residual w = if w = extra then 1 else 0 := by
    by_cases same : w = extra
    · simp [same, hit]
    · have wmem : w ∈ live.erase extra := Finset.mem_erase.2 ⟨same, member⟩
      have upper := Finset.single_le_sum (f:=residual) (fun _ _ => Nat.zero_le _) wmem
      simp [same]
      omega
  have nonzero := live_positive L nonconstant restrict depends w member
  have eqn := split w
  change readCount gs w = 1 + designated w + (if w = extra then 1 else 0)
  omega

private theorem weighted_count_sum (m : Nat) (xs : List Nat) (a : Nat → Nat)
    (inside : ∀ x ∈ xs, x < m) :
    (∑ w ∈ Finset.range m, xs.count w * a w) = (xs.map a).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx : x ∈ Finset.range m := Finset.mem_range.2 (inside x List.mem_cons_self)
      have tail : ∀ w ∈ rest, w < m := fun w hm => inside w (List.mem_cons_of_mem x hm)
      simp only [List.count_cons, Nat.add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih tail]
      have one : (∑ w ∈ Finset.range m, (if (x == w) = true then 1 else 0) * a w) = a x := by
        have changeTerm (w : Nat) : (if (x == w) = true then 1 else 0) * a w =
            if x = w then a w else 0 := by by_cases e : x = w <;> simp [e]
        simp only [changeTerm, Finset.sum_ite_eq, hx, ite_true]
      rw [one, Nat.add_comm]

private theorem input_weight_sum (m : Nat) (gs : List Gate) (a b : Nat → Nat)
    (equation : ∀ (q : Nat) (g : Gate), gs[q]? = some g → b (m + q) = (g.inputs.map a).sum) :
    ((gs.flatMap Gate.inputs).map a).sum = ∑ j ∈ Finset.range gs.length, b (m + j) := by
  induction gs generalizing m with
  | nil => simp
  | cons g gs ih =>
      have first := equation 0 g List.getElem?_cons_zero
      have tail (j : Nat) (h : Gate) (hg : gs[j]? = some h) :
          b (m + 1 + j) = (h.inputs.map a).sum := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
          equation (j + 1) h (List.getElem?_cons_succ.trans hg)
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih (m+1) tail]
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero] at first ⊢
      rw [← first, Nat.add_comm]
      apply congrArg (fun v : Nat => v + b m)
      exact Finset.sum_congr rfl (fun j _ => by rw [show m + 1 + j = m + (j + 1) by omega])

/-- An additive wire measure telescopes to its input measures and excess-read measures. -/
theorem weighted_output {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) (a : Nat → Nat)
    (equation : ∀ (q : Nat) (g : Gate), gs[q]? = some g → a (m + q) = (g.inputs.map a).sum) :
    a o = (∑ w ∈ Finset.range m, a w) +
      ∑ w ∈ liveWires m gs o, (readCount gs w - 1) * a w := by
  obtain ⟨positive, last⟩ := output_last L nonconstant restrict
  have inside : o ∈ Finset.range (m + gs.length) := Finset.mem_range.2 (by omega)
  have weighted := weighted_count_sum (m + gs.length) (gs.flatMap Gate.inputs) a
    (fun _ => read_in_range L.hcl)
  have input_eq := input_weight_sum m gs a a equation
  have total_eq := Finset.sum_range_add a m gs.length
  have gate_eq : (∑ w ∈ Finset.range (m + gs.length), readCount gs w * a w) =
      ∑ j ∈ Finset.range gs.length, a (m + j) := weighted.trans input_eq
  have remove_count := Finset.sum_erase_add (Finset.range (m + gs.length))
    (fun w => readCount gs w * a w) inside
  simp only [output_unused L nonconstant restrict, Nat.zero_mul, Nat.add_zero] at remove_count
  have remove_val := Finset.sum_erase_add (Finset.range (m + gs.length)) a inside
  have expanded : (∑ w ∈ liveWires m gs o, readCount gs w * a w) =
      (∑ w ∈ liveWires m gs o, (readCount gs w - 1) * a w) + ∑ w ∈ liveWires m gs o, a w := by
    calc
      _ = ∑ w ∈ liveWires m gs o, ((readCount gs w - 1) * a w + a w) := by
        apply Finset.sum_congr rfl
        intro w hw
        calc
          readCount gs w * a w = ((readCount gs w - 1) + 1) * a w :=
            congrArg (fun r => r * a w) (Nat.sub_add_cancel (live_positive L nonconstant restrict depends w hw)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := Finset.sum_add_distrib
  unfold liveWires at expanded ⊢
  omega

/-- The telescoping identity when the gate at `cut` is replaced by a new leaf. -/
theorem weighted_output_cut {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (nonconstant : ∃ x y, f x ≠ f y) (restrict : RestrNC f)
    (depends : ∀ i, Dep f i) (a : Nat → Nat) (cut debt credit : Nat) (cutWithin : cut < gs.length)
    (equation : ∀ (q : Nat) (g : Gate), gs[q]? = some g →
      a (m+q) + (if q = cut then debt else 0) = (g.inputs.map a).sum + (if q = cut then credit else 0)) :
    a o + debt = (∑ w ∈ Finset.range m, a w) +
      (∑ w ∈ liveWires m gs o, (readCount gs w - 1) * a w) + credit := by
  obtain ⟨positive, last⟩ := output_last L nonconstant restrict
  have inside : o ∈ Finset.range (m + gs.length) := Finset.mem_range.2 (by omega)
  let b := fun w => match gs[w-m]? with | some g => (g.inputs.map a).sum | none => 0
  have bEq (q : Nat) (g : Gate) (entry : gs[q]? = some g) : b (m+q) = (g.inputs.map a).sum := by
    simp [b, entry]
  have weighted := weighted_count_sum (m + gs.length) (gs.flatMap Gate.inputs) a
    (fun _ => read_in_range L.hcl)
  have input_eq := input_weight_sum m gs a b bEq
  have total_eq := Finset.sum_range_add a m gs.length
  have gate_eq : (∑ w ∈ Finset.range (m + gs.length), readCount gs w * a w) =
      ∑ j ∈ Finset.range gs.length, b (m + j) := weighted.trans input_eq
  have delayed : (∑ j ∈ Finset.range gs.length, a (m+j)) + debt =
      (∑ j ∈ Finset.range gs.length, b (m+j)) + credit := by
    have sum : (∑ j ∈ Finset.range gs.length, (a (m+j) + if j = cut then debt else 0)) =
        ∑ j ∈ Finset.range gs.length, (b (m+j) + if j = cut then credit else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have idx := Finset.mem_range.1 hj
      let g := gs[j]
      have entry : gs[j]? = some g := List.getElem?_eq_getElem idx
      rw [bEq j g entry]
      exact equation j g entry
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at sum
    simpa only [Finset.mem_range, cutWithin, ite_true] using sum
  have remove_count := Finset.sum_erase_add (Finset.range (m + gs.length))
    (fun w => readCount gs w * a w) inside
  simp only [output_unused L nonconstant restrict, Nat.zero_mul, Nat.add_zero] at remove_count
  have remove_val := Finset.sum_erase_add (Finset.range (m + gs.length)) a inside
  have expanded : (∑ w ∈ liveWires m gs o, readCount gs w * a w) =
      (∑ w ∈ liveWires m gs o, (readCount gs w - 1) * a w) + ∑ w ∈ liveWires m gs o, a w := by
    calc
      _ = ∑ w ∈ liveWires m gs o, ((readCount gs w - 1) * a w + a w) := by
        apply Finset.sum_congr rfl
        intro w hw
        calc
          readCount gs w * a w = ((readCount gs w - 1) + 1) * a w :=
            congrArg (fun r => r * a w) (Nat.sub_add_cancel (live_positive L nonconstant restrict depends w hw)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := Finset.sum_add_distrib
  unfold liveWires at expanded ⊢
  omega

#print axioms exact_read_budget
#print axioms binary_budget_for_repeated
#print axioms weighted_output
#print axioms weighted_output_cut

end VerifyCircuit97013ReadLedger
