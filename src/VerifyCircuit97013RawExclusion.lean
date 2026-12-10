import VerifyCircuit97013RawTriangle
import VerifyCircuit97013Shapes
import VerifyCircuit97013CofactorFacts

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 12000

namespace VerifyCircuit97013RawExclusion

open VerifyCircuit97013FormulaLedger VerifyCircuit97013Shapes
open VerifyCircuit97013Endpoint
open VerifyCircuit97013RawTriangle VerifyCircuit97013TightFormula
open VerifyCircuit97013PositiveLayout VerifyCircuit97013Unroll
open PEqualNP.MetaComplexity.Helpers.Readers

private def gate (op a b : Bool) : Bool := if op then a || b else a && b

/-- The two outer gates and six inner gates of the three-block triangle shape. -/
def rawShape (ops : Fin 8 → Bool) (x : Fin 6 → Bool) : Bool :=
  gate (ops 0)
    (gate (ops 1)
      (gate (ops 2) (x 3) (gate (ops 3) (x 0) (x 1)))
      (gate (ops 4) (x 4) (gate (ops 5) (x 0) (x 2))))
    (gate (ops 6) (x 5) (gate (ops 7) (x 1) (x 2)))

private def pinned (ops : Fin 8 → Bool) : Fin 6 := if ops 7 then 1 else 0
private def erased (ops : Fin 8 → Bool) : Fin 6 := if ops 7 then 5 else 3

private def activeCount (x : Fin 6 → Bool) : Nat :=
  ((Finset.univ : Finset (Fin 6)).filter (fun i => x i = true)).card

private def truthSet (f : (Fin 6 → Bool) → Bool) : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun x => activeCount x = 2 ∧ f x = true)

def truthCount (f : (Fin 6 → Bool) → Bool) : Nat := (truthSet f).card

private theorem finite_shape : ∀ ops : Fin 8 → Bool, truthCount (rawShape ops) = 5 →
    ∀ x : Fin 6 → Bool,
      rawShape ops (Function.update (Function.update x (erased ops) (!(x (erased ops)))) (pinned ops) true) =
        rawShape ops (Function.update x (pinned ops) true) := by decide +kernel

theorem shape_excludes_stability (ops : Fin 8 → Bool)
    (count : truthCount (rawShape ops) = 5) :
    ¬ Stable (rawShape ops) := by
  intro stable
  have different : erased ops ≠ pinned ops := by
    cases h : ops 7 <;> simp [erased, pinned, h]
  obtain ⟨x, bad⟩ := stable (pinned ops) (erased ops) different true
  exact bad (finite_shape ops count x)

def relabel (e : Equiv.Perm (Fin 6)) (x : Fin 6 → Bool) : Fin 6 → Bool :=
  fun i => x (e.symm i)

private def inputEquiv (e : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6 → Bool) where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv x := by funext i; simp [relabel]
  right_inv x := by funext i; simp [relabel]

private theorem active_relabel (e : Equiv.Perm (Fin 6)) (x : Fin 6 → Bool) :
    activeCount (relabel e x) = activeCount x := by
  unfold activeCount
  have eq : ((Finset.univ : Finset (Fin 6)).filter (fun i => relabel e x i = true)).map
      e.symm.toEmbedding = Finset.univ.filter (fun i => x i = true) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, relabel]
    constructor
    · rintro ⟨j, h, eq⟩
      have value : x (e.symm j) = true := (Finset.mem_filter.mp h).2
      exact eq ▸ value
    · intro h
      refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply i⟩
      simpa using h
  rw [← eq, Finset.card_map]

theorem count_relabel (e : Equiv.Perm (Fin 6)) (f : (Fin 6 → Bool) → Bool) :
    truthCount (fun x => f (relabel e x)) = truthCount f := by
  have eq : (truthSet (fun x => f (relabel e x))).map (inputEquiv e).toEmbedding = truthSet f := by
    ext x
    simp only [truthSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨weight, value⟩, eq⟩
      change relabel e y = x at eq
      rw [← eq, active_relabel]
      exact ⟨weight, value⟩
    · intro facts
      refine ⟨relabel e.symm x, ⟨?_, ?_⟩, (inputEquiv e).apply_symm_apply x⟩
      · exact (active_relabel e.symm x).trans facts.1
      · change f ((inputEquiv e) ((inputEquiv e).symm x)) = true
        simpa using facts.2
  unfold truthCount
  rw [← eq, Finset.card_map]

theorem permuted_count (e : Equiv.Perm (Fin 6)) :
    truthCount (fun x => positiveCofactor (relabel e x)) = 5 := by
  rw [count_relabel]
  decide +kernel

private theorem relabel_update (e : Equiv.Perm (Fin 6)) (x : Fin 6 → Bool)
    (i : Fin 6) (b : Bool) :
    relabel e (Function.update x i b) = Function.update (relabel e x) (e i) b := by
  funext j
  by_cases h : j = e i
  · subst j
    simp [relabel]
  · have ne : e.symm j ≠ i := fun same => h (by simpa using congrArg e same)
    simp [relabel, Function.update_of_ne ne, Function.update_of_ne h]

theorem relabel_stable (e : Equiv.Perm (Fin 6)) {f : (Fin 6 → Bool) → Bool}
    (stable : Stable f) : Stable (fun x => f (relabel e x)) := by
  intro p q different b
  obtain ⟨y, bad⟩ := stable (e p) (e q) (fun same => different (e.injective same)) b
  let x : Fin 6 → Bool := fun i => y (e i)
  have original : relabel e x = y := by
    funext i
    simp [relabel, x]
  refine ⟨x, ?_⟩
  change f (relabel e (Function.update (Function.update x q (!x q)) p b)) ≠
    f (relabel e (Function.update x p b))
  rw [relabel_update, relabel_update, relabel_update, original]
  exact bad

private structure BlockInfo (S : Finset (Fin 6)) where
  op : Bool
  pairOp : Bool
  anchor : Fin 6
  left : Fin 6
  right : Fin 6
  anchor_mem : anchor ∈ S
  left_out : left ∉ S
  right_out : right ∉ S

private def BlockInfo.formula {S : Finset (Fin 6)} (d : BlockInfo S) : Formula 6 :=
  .merge d.op (.lit d.anchor false) (.merge d.pairOp (.lit d.left false) (.lit d.right false))

private theorem block_info {S : Finset (Fin 6)} {f : Formula 6}
    (block : Block S f) (positive : f.Positive) :
    ∃ d : BlockInfo S, (∀ x, f.eval x = d.formula.eval x) ∧
      (∀ i, f.occurs i = d.formula.occurs i) := by
  obtain ⟨op,pairOp,a,p,q,na,np,nq,ha,hp,hq,eq⟩ := block
  rcases eq with rfl | rfl
  · obtain ⟨rfl,rfl,rfl⟩ := positive
    exact ⟨⟨op,pairOp,a,p,q,ha,hp,hq⟩, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := positive
    refine ⟨⟨op,pairOp,a,p,q,ha,hp,hq⟩, ?_, ?_⟩
    · intro x
      cases op
      · exact Bool.and_comm _ _
      · exact Bool.or_comm _ _
    · intro i
      simp [BlockInfo.formula, Formula.occurs, Nat.add_comm]

private theorem pin_impossible (K : Context 6) (f : Formula 6) (p q : Fin 6) (b : Bool)
    (different : q ≠ p) (stable : Stable (fun x => (K.plug f).eval x))
    (absent : K.outside q = 0)
    (pin : ∀ x y : Fin 6 → Bool, x p = b → y p = b → f.eval x = f.eval y) : False := by
  obtain ⟨x, bad⟩ := stable p q different b
  apply bad
  refine K.eval_plug_agree f q _ _ ?_ absent ?_
  · intro i ne
    by_cases ip : i = p
    · simp [ip]
    · simp [Function.update_of_ne ip, Function.update_of_ne ne]
  · apply pin <;> simp only [Function.update_self]

private theorem distinct_pair {S : Finset (Fin 6)} (d : BlockInfo S) (K : Context 6)
    (stable : Stable (fun x => (K.plug d.formula).eval x))
    (count : (K.plug d.formula).occurs d.left = 2) : d.left ≠ d.right := by
  intro same
  have notAnchor : d.left ≠ d.anchor := fun eq => d.left_out (eq.symm ▸ d.anchor_mem)
  have amount : d.formula.occurs d.left = 2 := by
    simp [BlockInfo.formula, Formula.occurs, ← same, Ne.symm notAnchor]
  have outside : K.outside d.left = 0 := by
    rw [K.occurs_plug, amount] at count
    omega
  apply pin_impossible K d.formula d.anchor d.left d.op notAnchor stable outside
  intro x y hx hy
  have ex : d.formula.eval x = d.op :=
    pin_left d.op false d.anchor _ x (by simpa using hx)
  have ey : d.formula.eval y = d.op :=
    pin_left d.op false d.anchor _ y (by simpa using hy)
  exact ex.trans ey.symm

private def paired {n : Nat} (a b p q : Fin n) : Prop :=
  (a = p ∧ b = q) ∨ (a = q ∧ b = p)

private def degreeTwo (a b c d e f : Fin 3) : Prop :=
  ∀ i : Fin 3, (if a = i then 1 else 0) + (if b = i then 1 else 0) +
    (if c = i then 1 else 0) + (if d = i then 1 else 0) +
    (if e = i then 1 else 0) + (if f = i then 1 else 0) = (2 : Nat)

private theorem triangle_witness : ∀ a b c d e f : Fin 3,
    a ≠ b → c ≠ d → e ≠ f →
    degreeTwo a b c d e f →
    let p := if a = c ∨ a = d then a else b
    let q := if p = a then b else a
    let r := if p = c then d else c
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ paired a b p q ∧ paired c d p r ∧ paired e f q r := by
  unfold degreeTwo paired
  decide +kernel

private theorem triangle_edges (a b c d e f : Fin 3) (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f)
    (degree : degreeTwo a b c d e f) :
    ∃ p q r : Fin 3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      paired a b p q ∧ paired c d p r ∧ paired e f q r := by
  exact ⟨_, _, _, triangle_witness a b c d e f ab cd ef degree⟩

private theorem eval_relabel_block {S : Finset (Fin 6)} (d : BlockInfo S)
    (e : Equiv.Perm (Fin 6)) (x : Fin 6 → Bool) (i p q : Fin 6)
    (anchor : d.anchor = e i) (pair : paired d.left d.right (e p) (e q)) :
    d.formula.eval (relabel e x) = gate d.op (x i) (gate d.pairOp (x p) (x q)) := by
  change gate d.op (xor (relabel e x d.anchor) false)
    (gate d.pairOp (xor (relabel e x d.left) false) (xor (relabel e x d.right) false)) = _
  rcases pair with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · simp [relabel, anchor, hp, hq]
  · have commute : gate d.pairOp (x q) (x p) = gate d.pairOp (x p) (x q) := by
      cases h : d.pairOp
      · exact Bool.and_comm _ _
      · exact Bool.or_comm _ _
    simpa [relabel, anchor, hp, hq] using congrArg (gate d.op (x i)) commute

theorem no_raw_extra (D : Layout) (raw : D.extra < 6) : False := by
  let f := unroll 5 D.gates D.output
  let S := anchors D raw
  obtain ⟨positive, outer, inner, a, b, c, ha, hb, hc, shape⟩ := raw_triangle_shape D raw
  have pos : a.Positive ∧ b.Positive ∧ c.Positive := by
    rcases shape with eq | eq
    · rw [eq] at positive
      exact ⟨positive.1.1, positive.1.2, positive.2⟩
    · rw [eq] at positive
      exact ⟨positive.2.1, positive.2.2, positive.1⟩
  obtain ⟨A, evalA, countA⟩ := block_info ha pos.1
  obtain ⟨B, evalB, countB⟩ := block_info hb pos.2.1
  obtain ⟨C, evalC, countC⟩ := block_info hc pos.2.2
  let F := Formula.merge outer (.merge inner A.formula B.formula) C.formula
  have computes (x : Fin 6 → Bool) : F.eval x = positiveCofactor x := by
    have eq : f.eval x = F.eval x := by
      dsimp only [f]
      rcases shape with left | right
      · simp only [left, F, Formula.eval, evalA, evalB, evalC]
      · simp only [right, F, Formula.eval, evalA, evalB, evalC]
        cases outer
        · exact Bool.and_comm _ _
        · exact Bool.or_comm _ _
    exact eq.symm.trans (D.evaluates x)
  have targetStable : Stable positiveCofactor := by
    intro p q different value
    exact positive_keeps p q different (positive_dep q) value
  have stable : Stable (fun x => F.eval x) := by
    rw [funext computes]
    exact targetStable
  have count (i : Fin 6) : F.occurs i =
      1 + (if D.first = i then 1 else 0) + (if D.second = i then 1 else 0) +
        (if third D raw = i then 1 else 0) := by
    have eq : f.occurs i = F.occurs i := by
      dsimp only [f]
      rcases shape with left | right
      · simp only [left, F, Formula.occurs, countA, countB, countC]
      · simp only [right, F, Formula.occurs, countA, countB, countC]
        omega
    exact eq.symm.trans (occurrence_amount D raw i)
  have firstOutside : D.first ∉ S := by simp [S, anchors]
  have secondOutside : D.second ∉ S := by simp [S, anchors]
  have thirdOutside : third D raw ∉ S := by simp [S, anchors]
  have once (i : Fin 6) (mem : i ∈ S) : F.occurs i = 1 := by
    have e₀ : D.first ≠ i := fun eq => firstOutside (eq.symm ▸ mem)
    have e₁ : D.second ≠ i := fun eq => secondOutside (eq.symm ▸ mem)
    have e₂ : third D raw ≠ i := fun eq => thirdOutside (eq.symm ▸ mem)
    simp [count, e₀, e₁, e₂]
  have thirdNe := third_distinct D raw
  have repeated (i : Fin 6) (outside : i ∉ S) :
      i = D.first ∨ i = D.second ∨ i = third D raw := by
    by_contra no
    push Not at no
    exact outside (by simp [S, anchors, no.1, no.2.1, no.2.2])
  have twice (i : Fin 6) (outside : i ∉ S) : F.occurs i = 2 := by
    rcases repeated i outside with eq | eq | eq <;>
      simp [eq, count, D.distinct, D.distinct.symm, thirdNe.1, thirdNe.1.symm,
        thirdNe.2, thirdNe.2.symm]
  have anchorOccurs (d : BlockInfo S) : 1 ≤ d.formula.occurs d.anchor := by
    simp [BlockInfo.formula, Formula.occurs]
  have countSum (i : Fin 6) :
      F.occurs i = A.formula.occurs i + B.formula.occurs i + C.formula.occurs i := rfl
  have ab : A.anchor ≠ B.anchor := by
    intro same
    have ha := anchorOccurs A
    have hb := anchorOccurs B
    have h := once A.anchor A.anchor_mem
    rw [countSum, same] at h
    rw [same] at ha
    omega
  have ac : A.anchor ≠ C.anchor := by
    intro same
    have ha := anchorOccurs A
    have hc := anchorOccurs C
    have h := once A.anchor A.anchor_mem
    rw [countSum, same] at h
    rw [same] at ha
    omega
  have bc : B.anchor ≠ C.anchor := by
    intro same
    have hb := anchorOccurs B
    have hc := anchorOccurs C
    have h := once B.anchor B.anchor_mem
    rw [countSum, same] at h
    rw [same] at hb
    omega
  have distinctA : A.left ≠ A.right :=
    distinct_pair A (.left inner (.left outer .hole C.formula) B.formula)
      stable (twice _ A.left_out)
  have distinctB : B.left ≠ B.right :=
    distinct_pair B (.right inner A.formula (.left outer .hole C.formula))
      stable (twice _ B.left_out)
  have distinctC : C.left ≠ C.right :=
    distinct_pair C (.right outer (.merge inner A.formula B.formula) .hole)
      stable (twice _ C.left_out)
  let decode : Fin 3 → Fin 6 := ![D.first,D.second,third D raw]
  let encode (i : Fin 6) : Fin 3 := if i = D.first then 0 else if i = D.second then 1 else 2
  have injective_decode : Function.Injective decode := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [decode, D.distinct, D.distinct.symm, thirdNe.1, thirdNe.1.symm,
        thirdNe.2, thirdNe.2.symm]
  have decodeOutside (j : Fin 3) : decode j ∉ S := by
    fin_cases j
    · exact firstOutside
    · exact secondOutside
    · exact thirdOutside
  have roundtrip (i : Fin 6) (outside : i ∉ S) : decode (encode i) = i := by
    rcases repeated i outside with eq | eq | eq <;>
      simp [eq, encode, decode, D.distinct.symm, thirdNe.1, thirdNe.2]
  have codeEq (i : Fin 6) (outside : i ∉ S) (j : Fin 3) :
      encode i = j ↔ i = decode j := by
    constructor
    · intro eq
      exact (roundtrip i outside).symm.trans (congrArg decode eq)
    · intro eq
      exact injective_decode ((roundtrip i outside).trans eq)
  have encodedDistinct {i j : Fin 6} (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) :
      encode i ≠ encode j := by
    intro eq
    exact ne (((codeEq i hi _).mp eq).trans (roundtrip j hj))
  have degrees (i : Fin 3) :
      (if encode A.left = i then 1 else 0) + (if encode A.right = i then 1 else 0) +
      (if encode B.left = i then 1 else 0) + (if encode B.right = i then 1 else 0) +
      (if encode C.left = i then 1 else 0) + (if encode C.right = i then 1 else 0) = (2 : Nat) := by
    have ne (d : BlockInfo S) : d.anchor ≠ decode i := fun eq => decodeOutside i (eq ▸ d.anchor_mem)
    have h := twice (decode i) (decodeOutside i)
    rw [countSum] at h
    simp only [BlockInfo.formula, Formula.occurs, ne, ite_false, Nat.zero_add] at h
    simp only [codeEq _ A.left_out, codeEq _ A.right_out, codeEq _ B.left_out,
      codeEq _ B.right_out, codeEq _ C.left_out, codeEq _ C.right_out]
    omega
  obtain ⟨p,q,r,pq,pr,qr,edgesA,edgesB,edgesC⟩ :=
    triangle_edges _ _ _ _ _ _
      (encodedDistinct A.left_out A.right_out distinctA)
      (encodedDistinct B.left_out B.right_out distinctB)
      (encodedDistinct C.left_out C.right_out distinctC) degrees
  have pairA : paired A.left A.right (decode p) (decode q) := by
    simpa only [paired, codeEq _ A.left_out, codeEq _ A.right_out] using edgesA
  have pairB : paired B.left B.right (decode p) (decode r) := by
    simpa only [paired, codeEq _ B.left_out, codeEq _ B.right_out] using edgesB
  have pairC : paired C.left C.right (decode q) (decode r) := by
    simpa only [paired, codeEq _ C.left_out, codeEq _ C.right_out] using edgesC
  let labels : Fin 6 → Fin 6 := ![decode p, decode q, decode r, A.anchor, B.anchor, C.anchor]
  have across (i : Fin 3) (d : BlockInfo S) : decode i ≠ d.anchor :=
    fun eq => decodeOutside i (eq.symm ▸ d.anchor_mem)
  have label_injective : Function.Injective labels := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp_all [labels, injective_decode.eq_iff, pq.symm, pr.symm, qr.symm,
        ab.symm, ac.symm, bc.symm, Ne.symm (across p A),
        Ne.symm (across p B), Ne.symm (across p C), Ne.symm (across q A),
        Ne.symm (across q B), Ne.symm (across q C), Ne.symm (across r A),
        Ne.symm (across r B), Ne.symm (across r C)]
  let e : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective labels ⟨label_injective, Finite.surjective_of_injective label_injective⟩
  let ops : Fin 8 → Bool := ![outer, inner, A.op, A.pairOp, B.op, B.pairOp, C.op, C.pairOp]
  have normalized : rawShape ops = fun x => positiveCofactor (relabel e x) := by
    funext x
    have va := eval_relabel_block A e x 3 0 1 rfl pairA
    have vb := eval_relabel_block B e x 4 0 2 rfl pairB
    have vc := eval_relabel_block C e x 5 1 2 rfl pairC
    rw [← computes]
    change _ = gate outer
      (gate inner (A.formula.eval (relabel e x)) (B.formula.eval (relabel e x)))
      (C.formula.eval (relabel e x))
    rw [va, vb, vc]
    rfl
  have countFive : truthCount (rawShape ops) = 5 := by
    rw [normalized]
    exact permuted_count e
  apply shape_excludes_stability ops countFive
  rw [normalized]
  exact relabel_stable e targetStable

#print axioms shape_excludes_stability
#print axioms permuted_count
#print axioms no_raw_extra

end VerifyCircuit97013RawExclusion
