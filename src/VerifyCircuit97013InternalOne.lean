import VerifyCircuit97013InternalOneLayout

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace VerifyCircuit97013InternalOne

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll VerifyCircuit97013WeightedTight
open VerifyCircuit97013InternalLossless VerifyCircuit97013InternalParts VerifyCircuit97013PositiveLayout
open VerifyCircuit97013Endpoint VerifyCircuit97013MarkedUnroll VerifyCircuit97013InternalBudget
open VerifyCircuit97013PartialFormula VerifyCircuit97013InternalOneLayout

private theorem necessary_attachment (D : Layout) (internal : 6 ≤ D.extra)
    (H : Piece (innerSingles D) (inner D)) (f : Formula 7) (B : Piece (outerSingles D) f)
    (cutLeaf : B.other = .lit cut false) (K : Context 7) (context : outer D = K.plug f) :
    B.op = !H.op := by
  have h := (Finset.mem_filter.1 H.selected).1
  have different : B.anchor ≠ H.anchor := by
    intro eq
    have ic := (Finset.mem_filter.1 H.selected).2
    have oc := (Finset.mem_filter.1 B.selected).2
    change (inner D).occurs H.anchor = 1 at ic
    change (outer D).occurs B.anchor = 1 at oc
    rw [eq] at oc
    have total := needs_single D internal H.anchor h
    omega
  have force (x : Fin 7 → Bool) (pin : x H.anchor = H.op) : (inner D).eval x = H.op := by
    rw [H.eval,pin,bitop_absorb_left]
  by_contra bad
  have same : B.op = H.op := by
    revert bad
    generalize H.op = u
    generalize B.op = v
    cases u <;> cases v <;> decide
  obtain ⟨x,y,agree,hx,hy,diff⟩ :=
    outer_pinned D internal H.anchor B.anchor (singles_raw D h) B.selected different H.op force
  have eq (z : Fin 7 → Bool) (key : z cut = H.op) : f.eval z = H.op := by
    rw [B.eval,cutLeaf,eval_lit,key,same,bitop_absorb_right]
  have absent : K.outside B.anchor = 0 := by
    have oc := (Finset.mem_filter.1 B.selected).2
    change (outer D).occurs B.anchor = 1 at oc
    rw [context,Context.occurs_plug] at oc
    have anchor := B.anchor_count
    omega
  apply diff
  rw [context]
  exact K.eval_plug_agree f B.anchor x y agree absent ((eq x hx).trans (eq y hy).symm)

private def packed (siblings big small attach : Bool) (a b d h : Formula 7) : Formula 7 :=
  if (siblings || (big == small)) then .merge big (.merge attach (.merge small a b) h) d
  else if big == attach then .merge attach h (.merge attach b (.merge small a d))
  else .merge attach h (.merge big (.merge small a d) b)

private theorem packed_boolean : ∀ siblings big small attach a b d h : Bool,
    (if (siblings || (big == small)) then bitop big (bitop attach (bitop small a b) h) d
      else if big == attach then bitop attach h (bitop attach b (bitop small a d))
      else bitop attach h (bitop big (bitop small a d) b)) =
      (if siblings then bitop big (bitop small (bitop attach a h) (bitop attach b h)) d
      else bitop big (bitop small (bitop attach a h) d) (bitop attach b h)) := by
  decide +kernel

private theorem packed_eval (siblings big small attach : Bool) (a b d h : Formula 7)
    (x : Fin 7 → Bool) : (packed siblings big small attach a b d h).eval x =
      (if siblings then bitop big (bitop small (bitop attach (a.eval x) (h.eval x))
        (bitop attach (b.eval x) (h.eval x))) (d.eval x)
      else bitop big (bitop small (bitop attach (a.eval x) (h.eval x)) (d.eval x))
        (bitop attach (b.eval x) (h.eval x))) := by
  have t := packed_boolean siblings big small attach (a.eval x) (b.eval x) (d.eval x) (h.eval x)
  unfold packed
  split <;> rename_i key
  · rw [ite_eq_left key] at t
    simpa only [eval_merge] using t
  · rw [ite_eq_right key] at t
    split <;> rename_i second
    · rw [ite_eq_left second] at t
      simpa only [eval_merge] using t
    · rw [ite_eq_right second] at t
      simpa only [eval_merge] using t

private theorem packed_mass (siblings big small attach : Bool) (a b d h : Formula 7)
    (w : Fin 7 → Nat) : (packed siblings big small attach a b d h).mass w =
      a.mass w + b.mass w + d.mass w + h.mass w := by
  unfold packed
  split
  · simp only [Formula.mass]; omega
  · split <;> simp only [Formula.mass] <;> omega

private theorem ext_raw (i : Fin 7) (member : i ∈ raw) (x : Fin 6 → Bool) (u v : Bool) :
    extend x u i = extend x v i := by
  obtain ⟨j,rfl⟩ := raw_as_cast i member
  simp

private theorem lit_piece_mass {D : Layout} {f : Formula 7} (B : Piece (outerSingles D) f)
    (eq : B.other = .lit cut false) (w : Fin 7 → Nat) :
    f.mass w = w B.anchor + w cut := by
  rcases B.shape with shape | shape
  · simpa only [Formula.mass,eq] using congrArg (Formula.mass w) shape
  · rw [Nat.add_comm]
    simpa only [Formula.mass,eq] using congrArg (Formula.mass w) shape

private theorem compression (D : Layout) (internal : 6 ≤ D.extra)
    (H : Piece (innerSingles D) (inner D)) (O : Arranged D) :
    ∃ f : Formula 7,
      (∀ x : Fin 6 → Bool, f.eval (extend x false) = positiveCofactor x) ∧
      (∀ w : Fin 7 → Nat, f.mass w + 2 * w cut = (inner D).mass w + (outer D).mass w) := by
  obtain ⟨KA,cA⟩ := O.firstContext
  obtain ⟨KB,cB⟩ := O.secondContext
  have attachA := necessary_attachment D internal H O.a O.first O.firstCut KA cA
  have attachB := necessary_attachment D internal H O.b O.second O.secondCut KB cB
  refine ⟨packed O.siblings O.big O.small (!H.op) (.lit O.first.anchor false)
    (.lit O.second.anchor false) O.tail (inner D),?_,?_⟩
  · intro x
    let h := (inner D).eval (extend x false)
    have same (i : Fin 7) (neq : i ≠ cut) : extend x h i = extend x false i :=
      ext_raw i (Finset.mem_erase.2 ⟨neq,Finset.mem_univ _⟩) x h false
    have tail := agree_if_absent O.tail cut _ _ same O.tailClear
    have aRaw := singles_raw D (Finset.mem_filter.1 O.first.selected).1
    have bRaw := singles_raw D (Finset.mem_filter.1 O.second.selected).1
    have aEq := ext_raw O.first.anchor aRaw x h false
    have bEq := ext_raw O.second.anchor bRaw x h false
    have outerEval : (outer D).eval (extend x h) = positiveCofactor x := evaluate_parts D internal x
    rw [← outerEval, packed_eval,O.eval]
    simp only [O.first.eval,O.second.eval,O.firstCut,O.secondCut,eval_lit,
      extend_last,attachA,attachB,aEq,bEq,tail]
    rfl
  · intro w
    simp only [packed_mass,O.mass,lit_piece_mass O.first O.firstCut,
      lit_piece_mass O.second O.secondCut,Formula.mass]
    omega

private theorem partial_of_positive (D : Layout) (f : Formula 7)
    (h : ∀ x : Fin 6 → Bool, f.eval (extend x false) = positiveCofactor x) :
    PartialStable raw (singles D) f := by
  intro p hp q hq different b
  obtain ⟨p,rfl⟩ := raw_as_cast p hp
  obtain ⟨q,rfl⟩ := raw_as_cast q (singles_raw D hq)
  have different' : q ≠ p := fun eq => different (congrArg Fin.castSucc eq)
  obtain ⟨x,hx⟩ := positive_keeps p q different' (positive_dep q) b
  let a := Function.update (Function.update x q (!x q)) p b
  let c := Function.update x p b
  refine ⟨extend a false,extend c false,?_,by simp [a],by simp [c],?_⟩
  · intro i ni
    by_cases rawI : i ∈ raw
    · obtain ⟨j,rfl⟩ := raw_as_cast i rawI
      have ne : j ≠ q := fun eq => ni (congrArg Fin.castSucc eq)
      by_cases pEq : j = p
      · simp [a,c,pEq]
      · simp [a,c,Function.update_of_ne pEq,Function.update_of_ne ne]
    · have eq : i = cut := by
        simpa only [raw,Finset.mem_erase,Finset.mem_univ,and_true,not_not] using rawI
      rw [eq,extend_last,extend_last]
  · rwa [h,h]

theorem no_one_inner (D : Layout) (internal : 6 ≤ D.extra)
    (one : (innerSingles D).card = 1) : False := by
  obtain ⟨tight,count⟩ := inner_tight_shape D internal
  obtain ⟨H⟩ := piece (tight_one tight (count.trans one)) (inner_positive D)
  obtain ⟨O⟩ := arrange D internal one
  obtain ⟨f,eval,mass⟩ := compression D internal H O
  have counts (i : Fin 7) : f.occurs i + 2 * (if i = cut then 1 else 0) =
      (inner D).occurs i + (outer D).occurs i := by
    let w := fun j : Fin 7 => if j = i then (1 : Nat) else 0
    have eq := mass w
    simp only [w,Formula.mass_indicator] at eq
    by_cases same : i = cut
    · subst i
      simpa only [eq_self,ite_true] using eq
    · simpa only [same,Ne.symm same,ite_false] using eq
  have once (i : Fin 7) (member : i ∈ singles D) : f.occurs i = 1 := by
    have neq := (Finset.mem_erase.1 (singles_raw D member)).1
    have base := needs_single D internal i member
    have c := counts i
    rw [ite_eq_right neq] at c
    omega
  have zero : f.occurs cut = 0 := by
    have c := counts cut
    rw [ite_eq_left rfl,inner_no_cut D,outer_cut_twice D internal] at c
    omega
  have eight : f.leaves = 8 := by
    have c := mass (fun _ => 1)
    simp only [Formula.mass_one] at c
    have total := leaf_total D internal
    omega
  have noAnchor : ¬ f.anchor (singles D) := by
    cases f with
    | lit i neg => simp [Formula.leaves] at eight
    | merge op l r => intro bad; exact (show False from bad)
  have wOne (i : Fin 7) (mem : i ∈ singles D) : cutWeight i = 1 := weight_raw i (singles_raw D mem)
  have adm := admissible_from_partial raw (singles D) cutWeight (singles_raw D)
    weight_nonzero weight_outside f (partial_of_positive D f eval) once
  have bound := weighted_budget (singles D) cutWeight f wOne adm noAnchor
  rw [singles_eq_card f (singles D) once,singles_count D,mass_cut,zero,eight] at bound
  omega

#print axioms no_one_inner

end VerifyCircuit97013InternalOne
