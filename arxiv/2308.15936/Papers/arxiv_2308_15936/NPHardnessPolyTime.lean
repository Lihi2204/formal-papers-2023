module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2308_15936.NPHardnessGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Proposition 1 (`prop:np2`): Polynomial-Time Computability of `threeDM2ToJWDS`

This module proves `computableInPolyTime_threeDM2ToJWDS`: the many-one reduction
`threeDM2ToJWDS : ThreeDM2Instance → JWDSInstance` constructed in
`Papers.arxiv_2308_15936.NPHardnessGadgets` is computable in polynomial time with respect to
`encThreeDM2Instance` and `encJWDSInstance`.
-/

public section

namespace Papers.arxiv_2308_15936

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem decide_eq_beq (a b : ℕ) : decide (a = b) = (a == b) := by
  by_cases h : a = b <;> simp [h]

private theorem decide_ne_not_beq (a b : ℕ) : decide (a ≠ b) = !(a == b) := by
  by_cases h : a = b <;> simp [h]

private theorem computableInPolyTime_tripleMemBool :
    ComputableInPolyTime (fun p : ℕ × ItemTriple => tripleMemBool p.1 p.2)
      (encPair encNat (encPair encNat (encPair encNat encNat))) encBool := by
  let encT := encPair encNat (encPair encNat encNat)
  let encP := encPair encNat encT
  have hu : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.1) encP encNat :=
    fst encNat encT
  have ht : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2) encP encT :=
    snd encNat encT
  have ht1 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.1) encP encNat := ht.fst'
  have ht2 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.2.1) encP encNat := ht.snd'.fst'
  have ht3 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.2.2) encP encNat := ht.snd'.snd'
  have he1 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.1 == p.2.1) encP encBool :=
    hu.beq ht1
  have he2 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.1 == p.2.2.1) encP encBool :=
    hu.beq ht2
  have he3 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.1 == p.2.2.2) encP encBool :=
    hu.beq ht3
  have hor1 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple => (p.1 == p.2.1) || (p.1 == p.2.2.1)) encP encBool := by
    have h := bool_or.comp' (he1.prod he2); dsimp only at h; exact h
  have hor : ComputableInPolyTime
      (fun p : ℕ × ItemTriple => (p.1 == p.2.1) || (p.1 == p.2.2.1) || (p.1 == p.2.2.2))
      encP encBool := by
    have h := bool_or.comp' (hor1.prod he3); dsimp only at h; exact h
  have heq : (fun p : ℕ × ItemTriple => tripleMemBool p.1 p.2) =
      (fun p : ℕ × ItemTriple => (p.1 == p.2.1) || (p.1 == p.2.2.1) || (p.1 == p.2.2.2)) := by
    funext p; rw [tripleMemBool_eq_or]; simp only [decide_eq_beq]
  rw [heq]
  exact hor

private theorem computableInPolyTime_validTripleBool :
    ComputableInPolyTime (fun p : ℕ × ItemTriple => validTripleBool p.1 p.2)
      (encPair encUnary (encPair encNat (encPair encNat encNat))) encBool := by
  let encT := encPair encNat (encPair encNat encNat)
  let encP := encPair encUnary encT
  have hr : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.1) encP encNat :=
    unary_to_binary.comp' (fst encUnary encT)
  have ht : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2) encP encT :=
    snd encUnary encT
  have ht1 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.1) encP encNat := ht.fst'
  have ht2 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.2.1) encP encNat := ht.snd'.fst'
  have ht3 : ComputableInPolyTime (fun p : ℕ × ItemTriple => p.2.2.2) encP encNat := ht.snd'.snd'
  have c1 : ComputableInPolyTime (fun p : ℕ × ItemTriple => decide (p.2.1 < p.1)) encP encBool :=
    binary_lt' ht1 hr
  have c2 : ComputableInPolyTime (fun p : ℕ × ItemTriple => decide (p.2.2.1 < p.1)) encP encBool :=
    binary_lt' ht2 hr
  have c3 : ComputableInPolyTime (fun p : ℕ × ItemTriple => decide (p.2.2.2 < p.1)) encP encBool :=
    binary_lt' ht3 hr
  have c4 : ComputableInPolyTime (fun p : ℕ × ItemTriple => !(p.2.1 == p.2.2.1)) encP encBool :=
    bool_not.comp' (ht1.beq ht2)
  have c5 : ComputableInPolyTime (fun p : ℕ × ItemTriple => !(p.2.1 == p.2.2.2)) encP encBool :=
    bool_not.comp' (ht1.beq ht3)
  have c6 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple => !(p.2.2.1 == p.2.2.2)) encP encBool :=
    bool_not.comp' (ht2.beq ht3)
  have a1 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple => decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1)) encP encBool := by
    have h := bool_and.comp' (c1.prod c2); dsimp only at h; exact h
  have a2 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1)) encP encBool := by
    have h := bool_and.comp' (a1.prod c3); dsimp only at h; exact h
  have a3 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1) &&
          !(p.2.1 == p.2.2.1)) encP encBool := by
    have h := bool_and.comp' (a2.prod c4); dsimp only at h; exact h
  have a4 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1) &&
          !(p.2.1 == p.2.2.1) && !(p.2.1 == p.2.2.2)) encP encBool := by
    have h := bool_and.comp' (a3.prod c5); dsimp only at h; exact h
  have a5 : ComputableInPolyTime
      (fun p : ℕ × ItemTriple =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1) &&
          !(p.2.1 == p.2.2.1) && !(p.2.1 == p.2.2.2) && !(p.2.2.1 == p.2.2.2)) encP encBool := by
    have h := bool_and.comp' (a4.prod c6); dsimp only at h; exact h
  have heq : (fun p : ℕ × ItemTriple => validTripleBool p.1 p.2) =
      (fun p : ℕ × ItemTriple =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1) &&
          !(p.2.1 == p.2.2.1) && !(p.2.1 == p.2.2.2) && !(p.2.2.1 == p.2.2.2)) := by
    funext p; rw [validTripleBool_eq_and]; simp only [decide_ne_not_beq]
  rw [heq]
  exact a5

private theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime ThreeDM2Instance.wellFormedBool encThreeDM2Instance encBool := by
  let encT := encPair encNat (encPair encNat encNat)
  have hr := computableInPolyTime_threeDM2_numItems
  have hs := computableInPolyTime_threeDM2_sets
  have hall1 : ComputableInPolyTime
      (fun inst : ThreeDM2Instance => inst.sets.all (validTripleBool inst.numItems))
      encThreeDM2Instance encBool :=
    allWith computableInPolyTime_validTripleBool hr hs
  have hcnt : ComputableInPolyTime
      (fun p : List ItemTriple × ℕ => p.1.countP (tripleMemBool p.2))
      (encPair (encList encT) encUnary) encUnary := by
    let encQ := encPair (encPair (encList encT) encUnary) encT
    have hu : ComputableInPolyTime (fun q : (List ItemTriple × ℕ) × ItemTriple => q.1.2)
        encQ encNat :=
      unary_to_binary.comp'
        ((snd (encList encT) encUnary).comp' (fst (encPair (encList encT) encUnary) encT))
    have ht : ComputableInPolyTime (fun q : (List ItemTriple × ℕ) × ItemTriple => q.2)
        encQ encT := snd (encPair (encList encT) encUnary) encT
    have htest : ComputableInPolyTime
        (fun q : (List ItemTriple × ℕ) × ItemTriple => tripleMemBool q.1.2 q.2) encQ encBool := by
      have h := computableInPolyTime_tripleMemBool.comp' (hu.prod ht); dsimp only at h; exact h
    exact countPWithInput (fst (encList encT) encUnary) htest
  have htwo : ComputableInPolyTime (fun _ : List ItemTriple × ℕ => 2)
      (encPair (encList encT) encUnary) encUnary := const 2
  have hdeg2 : ComputableInPolyTime
      (fun p : List ItemTriple × ℕ => decide (p.1.countP (tripleMemBool p.2) = 2))
      (encPair (encList encT) encUnary) encBool := by
    have hb := hcnt.beq htwo
    have heq : (fun p : List ItemTriple × ℕ => decide (p.1.countP (tripleMemBool p.2) = 2)) =
        (fun p : List ItemTriple × ℕ => p.1.countP (tripleMemBool p.2) == 2) := by
      funext p; exact decide_eq_beq _ _
    rw [heq]; exact hb
  have hrange : ComputableInPolyTime (fun inst : ThreeDM2Instance => List.range inst.numItems)
      encThreeDM2Instance (encList encUnary) :=
    range.comp' hr
  have hall2 : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        (List.range inst.numItems).all fun u => decide (inst.sets.countP (tripleMemBool u) = 2))
      encThreeDM2Instance encBool :=
    allWith hdeg2 hs hrange
  have hout : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        inst.sets.all (validTripleBool inst.numItems) &&
          (List.range inst.numItems).all fun u => decide (inst.sets.countP (tripleMemBool u) = 2))
      encThreeDM2Instance encBool := by
    have h := bool_and.comp' (hall1.prod hall2); dsimp only at h; exact h
  have heq : ThreeDM2Instance.wellFormedBool = fun inst : ThreeDM2Instance =>
      inst.sets.all (validTripleBool inst.numItems) &&
        (List.range inst.numItems).all fun u =>
          decide (inst.sets.countP (tripleMemBool u) = 2) := by
    funext inst; rfl
  rw [heq]
  exact hout

private theorem computableInPolyTime_itemSetIndices :
    ComputableInPolyTime (fun p : List ItemTriple × ℕ => itemSetIndices p.1 p.2)
      (encPair (encList (encPair encNat (encPair encNat encNat))) encUnary) (encList encUnary) := by
  let encT := encPair encNat (encPair encNat encNat)
  let encP := encPair (encList encT) encUnary
  let encZ := encPair encT encUnary
  have hzip : ComputableInPolyTime (fun p : List ItemTriple × ℕ => p.1.zipIdx)
      encP (encList encZ) :=
    (zipIdx encT).comp' (fst (encList encT) encUnary)
  let encQ := encPair encP encZ
  have hi : ComputableInPolyTime (fun q : (List ItemTriple × ℕ) × (ItemTriple × ℕ) => q.1.2)
      encQ encNat :=
    unary_to_binary.comp' ((snd (encList encT) encUnary).comp' (fst encP encZ))
  have ht : ComputableInPolyTime (fun q : (List ItemTriple × ℕ) × (ItemTriple × ℕ) => q.2.1)
      encQ encT :=
    (fst encT encUnary).comp' (snd encP encZ)
  have htest : ComputableInPolyTime
      (fun q : (List ItemTriple × ℕ) × (ItemTriple × ℕ) => tripleMemBool q.1.2 q.2.1)
      encQ encBool := by
    have h := computableInPolyTime_tripleMemBool.comp' (hi.prod ht); dsimp only at h; exact h
  have hfilt : ComputableInPolyTime
      (fun p : List ItemTriple × ℕ => p.1.zipIdx.filter fun q => tripleMemBool p.2 q.1)
      encP (encList encZ) :=
    filterWithInput hzip htest
  have hout : ComputableInPolyTime
      (fun p : List ItemTriple × ℕ =>
        (p.1.zipIdx.filter fun q => tripleMemBool p.2 q.1).map Prod.snd)
      encP (encList encUnary) :=
    (map (snd encT encUnary)).comp' hfilt
  have heq : (fun p : List ItemTriple × ℕ => itemSetIndices p.1 p.2) =
      (fun p : List ItemTriple × ℕ =>
        (p.1.zipIdx.filter fun q => tripleMemBool p.2 q.1).map Prod.snd) := by
    funext p; rfl
  rw [heq]
  exact hout

/-- `threeDM2ToJWDS` is computable in polynomial time. -/
theorem computableInPolyTime_threeDM2ToJWDS :
    ComputableInPolyTime threeDM2ToJWDS encThreeDM2Instance encJWDSInstance := by
  let encT := encPair encNat (encPair encNat encNat)
  let encE := encList (encPair encNat encNat)
  have hr := computableInPolyTime_threeDM2_numItems
  have hs := computableInPolyTime_threeDM2_sets
  have hp := computableInPolyTime_threeDM2_target
  have hℓ : ComputableInPolyTime (fun inst : ThreeDM2Instance => inst.sets.length)
      encThreeDM2Instance encUnary :=
    (ComputableInPolyTime.length (enc := encT)).comp' hs
  have h2U : ComputableInPolyTime (fun _ : ThreeDM2Instance => 2)
      encThreeDM2Instance encUnary := const 2
  have h4U : ComputableInPolyTime (fun _ : ThreeDM2Instance => 4)
      encThreeDM2Instance encUnary := const 4
  have hnv : ComputableInPolyTime jwdsReductionNumVerts encThreeDM2Instance encUnary := by
    have h := unary_add' (unary_add' (unary_mul' h2U hℓ) hr) h4U
    have heq : jwdsReductionNumVerts = fun inst => 2 * inst.sets.length + inst.numItems + 4 := by
      funext inst; rfl
    rw [heq]; exact h
  have hnv4 : ComputableInPolyTime
      (fun inst : ThreeDM2Instance => jwdsReductionNumVerts inst ^ 4)
      encThreeDM2Instance encUnary :=
    (unary_pow 4).comp' hnv
  have hq : ComputableInPolyTime jwdsReductionNumF encThreeDM2Instance encUnary := by
    have h := unary_mul' (unary_mul' h2U hr) hnv4
    have heq : jwdsReductionNumF =
        fun inst => 2 * inst.numItems * jwdsReductionNumVerts inst ^ 4 := by
      funext inst; rfl
    rw [heq]; exact h
  have hq_rat : ComputableInPolyTime (fun inst : ThreeDM2Instance => (jwdsReductionNumF inst : ℚ))
      encThreeDM2Instance encRat :=
    rat_natCast.comp' (unary_to_binary.comp' hq)
  have hr_rat : ComputableInPolyTime (fun inst : ThreeDM2Instance => (inst.numItems : ℚ))
      encThreeDM2Instance encRat :=
    rat_natCast.comp' (unary_to_binary.comp' hr)
  have hp_rat : ComputableInPolyTime (fun inst : ThreeDM2Instance => (inst.target : ℚ))
      encThreeDM2Instance encRat :=
    rat_natCast.comp' hp
  have hlam : ComputableInPolyTime jwdsReductionLam encThreeDM2Instance encRat := by
    have h := rat_div' (const (11 : ℚ)) (rat_mul' (const (20 : ℚ)) hq_rat)
    have heq : jwdsReductionLam = fun inst => (11 : ℚ) / (20 * (jwdsReductionNumF inst : ℚ)) := by
      funext inst; rfl
    rw [heq]; exact h
  have hT1 : ComputableInPolyTime jwdsReductionT1 encThreeDM2Instance encRat := by
    have hq_sub : ComputableInPolyTime
        (fun inst : ThreeDM2Instance => (jwdsReductionNumF inst : ℚ) - 1)
        encThreeDM2Instance encRat := rat_sub' hq_rat (const (1 : ℚ))
    have hch : ComputableInPolyTime
        (fun inst : ThreeDM2Instance =>
          (jwdsReductionNumF inst : ℚ) * ((jwdsReductionNumF inst : ℚ) - 1) / 2)
        encThreeDM2Instance encRat :=
      rat_div' (rat_mul' hq_rat hq_sub) (const (2 : ℚ))
    have h := rat_add' (rat_mul' hq_rat (const (3 / 4 : ℚ))) (rat_mul' hlam hch)
    have heq : jwdsReductionT1 = fun inst =>
        (jwdsReductionNumF inst : ℚ) * (3 / 4) +
          jwdsReductionLam inst * ((jwdsReductionNumF inst : ℚ) *
            ((jwdsReductionNumF inst : ℚ) - 1) / 2) := by
      funext inst; rfl
    rw [heq]; exact h
  have hT2 : ComputableInPolyTime jwdsReductionT2 encThreeDM2Instance encRat := by
    have h := rat_mul' (rat_mul' (const (2 : ℚ)) hr_rat) (const (27 / 25 : ℚ))
    have heq : jwdsReductionT2 = fun inst => (2 * (inst.numItems : ℚ)) * (27 / 25) := by
      funext inst; rfl
    rw [heq]; exact h
  have hT3 : ComputableInPolyTime jwdsReductionT3 encThreeDM2Instance encRat := by
    have h2r := rat_mul' (const (2 : ℚ)) hr_rat
    have hch := rat_div' (rat_mul' h2r (rat_sub' h2r (const (1 : ℚ)))) (const (2 : ℚ))
    have t1 := rat_mul' (rat_mul' (const (3 / 5 : ℚ)) hlam) hch
    have t2 := rat_mul' (rat_mul' (const (6 / 5 : ℚ)) hlam) hp_rat
    have t3 := rat_mul' (rat_mul' (const (2 / 5 : ℚ)) hlam) hr_rat
    have h := rat_add' (rat_add' t1 t2) t3
    have heq : jwdsReductionT3 = fun inst =>
        (3 / 5) * jwdsReductionLam inst *
            ((2 * (inst.numItems : ℚ)) * (2 * (inst.numItems : ℚ) - 1) / 2) +
          (6 / 5) * jwdsReductionLam inst * (inst.target : ℚ) +
          (2 / 5) * jwdsReductionLam inst * (inst.numItems : ℚ) := by
      funext inst; rfl
    rw [heq]; exact h
  have hthresh : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        jwdsReductionT1 inst + jwdsReductionT2 inst + jwdsReductionT3 inst)
      encThreeDM2Instance encRat :=
    rat_add' (rat_add' hT1 hT2) hT3
  let encP := encPair encThreeDM2Instance encUnary
  have hP_inst : ComputableInPolyTime (fun p : ThreeDM2Instance × ℕ => p.1)
      encP encThreeDM2Instance := fst encThreeDM2Instance encUnary
  have hP_i : ComputableInPolyTime (fun p : ThreeDM2Instance × ℕ => p.2)
      encP encUnary := snd encThreeDM2Instance encUnary
  have hP_r : ComputableInPolyTime (fun p : ThreeDM2Instance × ℕ => p.1.numItems)
      encP encUnary :=
    hr.comp' hP_inst
  have hP_ℓ : ComputableInPolyTime (fun p : ThreeDM2Instance × ℕ => p.1.sets.length)
      encP encUnary :=
    hℓ.comp' hP_inst
  have hP_hits : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ => itemSetIndices p.1.sets p.2)
      encP (encList encUnary) := by
    have h := computableInPolyTime_itemSetIndices.comp' ((hs.comp' hP_inst).prod hP_i)
    dsimp only at h; exact h
  have hP_a : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ => (itemSetIndices p.1.sets p.2).getD 0 0)
      encP encUnary :=
    listGetDWithInput hP_hits (const 0) 0
  have hP_b : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ => (itemSetIndices p.1.sets p.2).getD 1 0)
      encP encUnary :=
    listGetDWithInput hP_hits (const 1) 0
  have hP_4 : ComputableInPolyTime (fun _ : ThreeDM2Instance × ℕ => 4) encP encUnary := const 4
  have hP_0N : ComputableInPolyTime (fun _ : ThreeDM2Instance × ℕ => 0) encP encNat := const 0
  have hP_1N : ComputableInPolyTime (fun _ : ThreeDM2Instance × ℕ => 1) encP encNat := const 1
  have hP_2N : ComputableInPolyTime (fun _ : ThreeDM2Instance × ℕ => 2) encP encNat := const 2
  have hP_nil : ComputableInPolyTime (fun _ : ThreeDM2Instance × ℕ => ([] : List (ℕ × ℕ)))
      encP encE := const []
  have hP_wi : ComputableInPolyTime (fun p : ThreeDM2Instance × ℕ => 4 + p.2) encP encNat :=
    unary_to_binary.comp' (unary_add' hP_4 hP_i)
  have hP_va : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ => 4 + p.1.numItems + (itemSetIndices p.1.sets p.2).getD 0 0)
      encP encNat :=
    unary_to_binary.comp' (unary_add' (unary_add' hP_4 hP_r) hP_a)
  have hP_vb : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ => 4 + p.1.numItems + (itemSetIndices p.1.sets p.2).getD 1 0)
      encP encNat :=
    unary_to_binary.comp' (unary_add' (unary_add' hP_4 hP_r) hP_b)
  have hP_v'a : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ =>
        4 + p.1.numItems + p.1.sets.length + (itemSetIndices p.1.sets p.2).getD 0 0)
      encP encNat :=
    unary_to_binary.comp' (unary_add' (unary_add' (unary_add' hP_4 hP_r) hP_ℓ) hP_a)
  have hP_v'b : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ =>
        4 + p.1.numItems + p.1.sets.length + (itemSetIndices p.1.sets p.2).getD 1 0)
      encP encNat :=
    unary_to_binary.comp' (unary_add' (unary_add' (unary_add' hP_4 hP_r) hP_ℓ) hP_b)
  have hG_cell : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ =>
        starSnapshotG p.1.numItems p.2 ((itemSetIndices p.1.sets p.2).getD 0 0)
          ((itemSetIndices p.1.sets p.2).getD 1 0)) encP encE := by
    have c5 := cons' (hP_vb.prod hP_0N) hP_nil
    have c4 := cons' (hP_va.prod hP_0N) c5
    have c3 := cons' (hP_wi.prod hP_0N) c4
    have c2 := cons' (hP_0N.prod hP_2N) c3
    have c1 := cons' (hP_0N.prod hP_1N) c2
    have heq : (fun p : ThreeDM2Instance × ℕ =>
        starSnapshotG p.1.numItems p.2 ((itemSetIndices p.1.sets p.2).getD 0 0)
          ((itemSetIndices p.1.sets p.2).getD 1 0)) =
        (fun p : ThreeDM2Instance × ℕ =>
          [(0, 1), (0, 2), (4 + p.2, 0),
           (4 + p.1.numItems + (itemSetIndices p.1.sets p.2).getD 0 0, 0),
           (4 + p.1.numItems + (itemSetIndices p.1.sets p.2).getD 1 0, 0)]) := by
      funext p; rfl
    rw [heq]; exact c1
  have hG'_cell : ComputableInPolyTime
      (fun p : ThreeDM2Instance × ℕ =>
        starSnapshotG' p.1.numItems p.1.sets.length p.2 ((itemSetIndices p.1.sets p.2).getD 0 0)
          ((itemSetIndices p.1.sets p.2).getD 1 0)) encP encE := by
    have c5 := cons' (hP_v'b.prod hP_0N) hP_nil
    have c4 := cons' (hP_v'a.prod hP_0N) c5
    have c3 := cons' (hP_wi.prod hP_0N) c4
    have c2 := cons' (hP_0N.prod hP_2N) c3
    have c1 := cons' (hP_0N.prod hP_1N) c2
    have heq : (fun p : ThreeDM2Instance × ℕ =>
        starSnapshotG' p.1.numItems p.1.sets.length p.2 ((itemSetIndices p.1.sets p.2).getD 0 0)
          ((itemSetIndices p.1.sets p.2).getD 1 0)) =
        (fun p : ThreeDM2Instance × ℕ =>
          [(0, 1), (0, 2), (4 + p.2, 0),
           (4 + p.1.numItems + p.1.sets.length + (itemSetIndices p.1.sets p.2).getD 0 0, 0),
           (4 + p.1.numItems + p.1.sets.length + (itemSetIndices p.1.sets p.2).getD 1 0, 0)]) := by
      funext p; rfl
    rw [heq]; exact c1
  have hrange : ComputableInPolyTime (fun inst : ThreeDM2Instance => List.range inst.numItems)
      encThreeDM2Instance (encList encUnary) :=
    range.comp' hr
  have hgList : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        (List.range inst.numItems).map fun i =>
          starSnapshotG inst.numItems i ((itemSetIndices inst.sets i).getD 0 0)
            ((itemSetIndices inst.sets i).getD 1 0))
      encThreeDM2Instance (encList encE) :=
    mapWithInput hrange hG_cell
  have hg'List : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        (List.range inst.numItems).map fun i =>
          starSnapshotG' inst.numItems inst.sets.length i ((itemSetIndices inst.sets i).getD 0 0)
            ((itemSetIndices inst.sets i).getD 1 0))
      encThreeDM2Instance (encList encE) :=
    mapWithInput hrange hG'_cell
  have hFconst : ComputableInPolyTime (fun _ : ThreeDM2Instance => starSnapshotF)
      encThreeDM2Instance encE := const starSnapshotF
  have hfList : ComputableInPolyTime
      (fun inst : ThreeDM2Instance => List.replicate (jwdsReductionNumF inst) starSnapshotF)
      encThreeDM2Instance (encList encE) :=
    replicate hq hFconst
  have hsnaps : ComputableInPolyTime jwdsReductionSnapshots encThreeDM2Instance (encList encE) := by
    have h1 := (listAppend encE).comp' (hgList.prod hg'List); dsimp only at h1
    have h2 := (listAppend encE).comp' (h1.prod hfList); dsimp only at h2
    have heq : jwdsReductionSnapshots = fun inst =>
        (((List.range inst.numItems).map fun i =>
            starSnapshotG inst.numItems i ((itemSetIndices inst.sets i).getD 0 0)
              ((itemSetIndices inst.sets i).getD 1 0)) ++
          ((List.range inst.numItems).map fun i =>
            starSnapshotG' inst.numItems inst.sets.length i ((itemSetIndices inst.sets i).getD 0 0)
              ((itemSetIndices inst.sets i).getD 1 0))) ++
          List.replicate (jwdsReductionNumF inst) starSnapshotF := by
      funext inst; rfl
    rw [heq]; exact h2
  have hnonempty : ComputableInPolyTime threeDM2ToJWDSNonempty
      encThreeDM2Instance encJWDSInstance := by
    have heq : threeDM2ToJWDSNonempty = fun inst =>
        JWDSInstance.mk (jwdsReductionNumVerts inst) (jwdsReductionSnapshots inst)
          (jwdsReductionLam inst)
          (jwdsReductionT1 inst + jwdsReductionT2 inst + jwdsReductionT3 inst) := by
      funext inst; rfl
    rw [heq]
    exact computableInPolyTime_mk_JWDSInstance hnv hsnaps hlam hthresh
  have hzeroU : ComputableInPolyTime (fun _ : ThreeDM2Instance => 0)
      encThreeDM2Instance encUnary := const 0
  have hzeroN : ComputableInPolyTime (fun _ : ThreeDM2Instance => 0)
      encThreeDM2Instance encNat := const 0
  have hyes : ComputableInPolyTime (fun _ : ThreeDM2Instance => trivialYesJWDS)
      encThreeDM2Instance encJWDSInstance := const trivialYesJWDS
  have hno : ComputableInPolyTime (fun _ : ThreeDM2Instance => trivialNoJWDS)
      encThreeDM2Instance encJWDSInstance := const trivialNoJWDS
  have hbranch0 : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        if inst.target == 0 then trivialYesJWDS else trivialNoJWDS)
      encThreeDM2Instance encJWDSInstance :=
    ite' (hp.beq hzeroN) hyes hno
  have hbranchWF : ComputableInPolyTime
      (fun inst : ThreeDM2Instance =>
        if inst.numItems == 0 then
          if inst.target == 0 then trivialYesJWDS else trivialNoJWDS
        else threeDM2ToJWDSNonempty inst)
      encThreeDM2Instance encJWDSInstance :=
    ite' (hr.beq hzeroU) hbranch0 hnonempty
  have hfinal := ite' computableInPolyTime_wellFormedBool hbranchWF hno
  have heq_all : threeDM2ToJWDS = fun inst =>
      if inst.wellFormedBool then
        if inst.numItems == 0 then
          if inst.target == 0 then trivialYesJWDS else trivialNoJWDS
        else threeDM2ToJWDSNonempty inst
      else trivialNoJWDS := by
    funext inst; rfl
  rw [heq_all]
  exact hfinal

end Papers.arxiv_2308_15936
