module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_18749.ConeCalculus
public import Papers.arxiv_2305_18749.ConsistencyAndOptimality
public import Papers.arxiv_2305_18749.Counterexample
public import Papers.arxiv_2305_18749.EpigraphCalculus
public import Papers.arxiv_2305_18749.HiddenAssumption
public import Papers.arxiv_2305_18749.KKTCharacterization
public import Papers.arxiv_2305_18749.RecessionCharacterization
public import Papers.arxiv_2305_18749.ReverseFarkas

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Remark 2 Link and Intended-Domain Non-Vacuity Witnesses (arXiv:2305.18749v1)

Links `Example \ref{Example1}` and `Remark \ref{rem2}` to all five equivalent conditions of
`Theorem \ref{thm3}`, and verifies joint intended-domain non-vacuity of the standing and local
hypotheses across the main theorems on an infinite-index non-polyhedral convex system on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2305_18749.example1_remark2_thm3`: links `Example \ref{Example1}` with `thm3`
  and `thm3_iv_iff_v` at `x^* = 0` via `d = (1, 1)`.
* `Papers.arxiv_2305_18749.intended_domain_nonvacuity`: joint verification of `thm1`, `lemma4`,
  `prop2`, and `prop4` on a non-polyhedral `ℕ`-indexed convex system on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

`main.tex`:
* Section 4, `Remark \ref{rem2}` (lines 2087–2091):
  `Papers.arxiv_2305_18749.example1_remark2_thm3`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-- Verification of `Remark \ref{rem2}` linked directly to all five equivalent conditions
`(i)–(v)` of `Theorem \ref{thm3}` (`thm3` and `thm3_iv_iff_v`) at `x^* = 0` via `d = (1, 1)`
in `Example 1`. -/
theorem example1_remark2_thm3 :
    let xStar : WeakDual ℝ (ℝ × ℝ) := 0
    (({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
          fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
            (example1F + erealIndicator (solutionSet univ example1F_)) p.1 ≤
              (p.2 : EReal)} ∩
          ({xStar} ×ˢ (univ : Set ℝ))) ≠
        (closure ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
            fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)} +
          charCone univ example1F_) ∩ ({xStar} ×ˢ (univ : Set ℝ)))) ∧
      (¬ (({xStar} ×ˢ (univ : Set ℝ)) ⊆
        closure ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
            fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)} +
          charCone univ example1F_))) ∧
      (xStar ∉ closure ({φ : WeakDual ℝ (ℝ × ℝ) |
          fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F φ ≠ ⊤} +
        (PointedCone.hull ℝ (domUnion example1F_) : Set (WeakDual ℝ (ℝ × ℝ))) +
          barrierCone (weakDualPairing ℝ (ℝ × ℝ)).flip univ)) ∧
      (∃ d ∈ (⋂ i : Unit, {x : ℝ × ℝ | recessionFun (example1F_ i) x ≤ 0}) ∩
          (Set.recessionCone ℝ (univ : Set (ℝ × ℝ)) : Set (ℝ × ℝ)),
        recessionFun example1F d < (xStar d : EReal)) ∧
      (∃ d ∈ (Set.recessionCone ℝ (solutionSet univ example1F_) : Set (ℝ × ℝ)),
        recessionFun example1F d < (xStar d : EReal)) := by
  dsimp only
  have hv : ∃ d ∈ (Set.recessionCone ℝ (solutionSet univ example1F_) : Set (ℝ × ℝ)),
      recessionFun example1F d < (((0 : WeakDual ℝ (ℝ × ℝ)) d : ℝ) : EReal) :=
    ⟨(1, 1), example1_remark2.1, example1_remark2.2⟩
  have hAne : (solutionSet univ example1F_).Nonempty :=
    (isFarkasMinkowski_iff.1 example1_isFarkasMinkowski).1
  have hiv : ∃ d ∈ (⋂ i : Unit, {x : ℝ × ℝ | recessionFun (example1F_ i) x ≤ 0}) ∩
      (Set.recessionCone ℝ (univ : Set (ℝ × ℝ)) : Set (ℝ × ℝ)),
      recessionFun example1F d < (((0 : WeakDual ℝ (ℝ × ℝ)) d : ℝ) : EReal) :=
    (thm3_iv_iff_v example1F isClosed_univ convex_univ
      example1F_family_isLscConvexProper hAne 0).2 hv
  have ht := thm3 univ_nonempty isClosed_univ convex_univ
    example1F_family_isLscConvexProper example1F_isLscConvexProper
    example1_solutionSet_inter_dom_empty 0
  have hiii := (ht.out 3 4).2 hiv
  have hii := (ht.out 2 4).2 hiv
  have hi := (ht.out 1 4).2 hiv
  exact ⟨hi, hii, hiii, hiv, hv⟩

/-- Joint non-vacuity check on a non-degenerate infinite-index non-polyhedral convex system on
`EuclideanSpace ℝ (Fin 2)` (`I = ℕ`, `C = closedBall 0 2`,
`f_ n x = ((n + 1)⁻¹ * (‖x‖ - 1) : EReal)`, `f x = (‖x‖ ^ 2 : EReal)`, `xBar = 0`, `xStar = 0`),
verifying all hypotheses and invoking `thm1`, `lemma4`, `prop2`, and `prop4`. -/
theorem intended_domain_nonvacuity :
    let X := EuclideanSpace ℝ (Fin 2)
    let C : Set X := Metric.closedBall (0 : X) 2
    let f_ : ℕ → X → EReal := fun n x ↦ ((((n + 1 : ℝ)⁻¹ * (‖x‖ - 1) : ℝ) : EReal))
    let f : X → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
    let xBar : X := 0
    let xStar : WeakDual ℝ X := 0
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ n : ℕ, IsLscConvexProper (f_ n)) ∧
      IsLscConvexProper f ∧ IsFarkasMinkowski C f_ ∧
      IsClosed ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) ∧
      IsOptimalPerturbed C f_ f xStar xBar ∧
      ((xStar, -(0 : ℝ)) ∈ closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_)) ∧
      ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_ =
        {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip
            (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)}) ∧
      ((xStar, xStar xBar - (f xBar).toReal) ∈
        closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_)) ∧
      (∃ (J : Finset ℕ) (lam : ℕ → ℝ),
        (∀ j ∈ J, 0 < lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ X).flip f xBar + normalCone C xBar +
          ∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 2)
  let C : Set X := Metric.closedBall (0 : X) 2
  let f_ : ℕ → X → EReal := fun n x ↦ ((((n + 1 : ℝ)⁻¹ * (‖x‖ - 1) : ℝ) : EReal))
  let f : X → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
  let xBar : X := 0
  let xStar : WeakDual ℝ X := 0
  have hCne : C.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hCcl : IsClosed C := Metric.isClosed_closedBall
  have hCc : Convex ℝ C := convex_closedBall (0 : X) 2
  have hf_ : ∀ n : ℕ, IsLscConvexProper (f_ n) := fun n ↦ by
    refine isLscConvexProper_iff.2 ⟨isProper_coe _, ?_, ?_⟩
    · have hconv : ConvexOn ℝ univ (fun x : X ↦ (n + 1 : ℝ)⁻¹ * (‖x‖ - 1)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb])
        have hpos : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        calc
          (n + 1 : ℝ)⁻¹ * (‖a • x + b • y‖ - 1)
              ≤ (n + 1 : ℝ)⁻¹ * (a * ‖x‖ + b * ‖y‖ - (a + b)) := by
                gcongr
                linarith
          _ = a * ((n + 1 : ℝ)⁻¹ * (‖x‖ - 1)) + b * ((n + 1 : ℝ)⁻¹ * (‖y‖ - 1)) := by ring
      have heq : {p : X × ℝ | f_ n p.1 ≤ (p.2 : EReal)} =
          {p : X × ℝ | (if p.1 ∈ (univ : Set X)
            then (((n + 1 : ℝ)⁻¹ * (‖p.1‖ - 1) : ℝ) : EReal) else ⊤) ≤ (p.2 : EReal)} := by
        ext p
        simp [f_]
      rw [heq]
      exact convexOn_iff_convex_epigraph_ite.1 hconv
    · exact (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.sub continuous_const))).lowerSemicontinuous
  have hf : IsLscConvexProper f := by
    refine isLscConvexProper_iff.2 ⟨isProper_coe _, ?_, ?_⟩
    · have hconv : ConvexOn ℝ univ (fun x : X ↦ ‖x‖ ^ 2) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb])
        have hnn : 0 ≤ a * ‖x‖ + b * ‖y‖ :=
          add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))
        have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
          have hdiff := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))
          nlinarith
        exact hsq1.trans hsq2
      have heq : {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} =
          {p : X × ℝ | (if p.1 ∈ (univ : Set X) then ((‖p.1‖ ^ 2 : ℝ) : EReal) else ⊤) ≤
            (p.2 : EReal)} := by
        ext p
        simp [f]
      rw [heq]
      exact convexOn_iff_convex_epigraph_ite.1 hconv
    · exact (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous
  have hA_eq : solutionSet C f_ = Metric.closedBall (0 : X) 1 := by
    ext x
    simp only [mem_solutionSet_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro ⟨_, hB⟩
      have h0 := hB 0
      simp only [f_, Nat.cast_zero, zero_add, inv_one, one_mul, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h0
      linarith
    · intro hx1
      refine ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith), fun n ↦ ?_⟩
      change ((((n + 1 : ℝ)⁻¹ * (‖x‖ - 1) : ℝ) : EReal)) ≤ 0
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hxBar_mem : xBar ∈ solutionSet C f_ := by
    rw [hA_eq]
    exact Metric.mem_closedBall_self zero_le_one
  have hK_eq : charCone C f_ = {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
    refine Subset.antisymm (charCone_subset_epigraph_erealIndicator_solutionSet C f_) ?_
    rintro ⟨φ, r⟩ hmem
    rw [mem_ofPred_eq, hA_eq] at hmem
    dsimp only at hmem
    have hr_nn : 0 ≤ r := by
      have h0 := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (Metric.closedBall (0 : X) 1)) 0 φ).trans hmem
      simpa [erealIndicator_of_mem (Metric.mem_closedBall_self zero_le_one)] using h0
    rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
    · have hφ0 : φ = 0 := by
        refine DFunLike.ext φ 0 fun y ↦ ?_
        by_cases hy : y = 0
        · subst hy
          simp
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
          have hball_pos : ‖y‖⁻¹ • y ∈ Metric.closedBall (0 : X) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hy_pos.ne']
          have hball_neg : -(‖y‖⁻¹ • y) ∈ Metric.closedBall (0 : X) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hy_pos.ne']
          have h1 := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
            (erealIndicator (Metric.closedBall (0 : X) 1)) (‖y‖⁻¹ • y) φ).trans hmem
          have h2 := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
            (erealIndicator (Metric.closedBall (0 : X) 1)) (-(‖y‖⁻¹ • y)) φ).trans hmem
          rw [erealIndicator_of_mem hball_pos, sub_zero, weakDualPairing_flip_apply,
            EReal.coe_le_coe_iff, map_smul, smul_eq_mul] at h1
          rw [erealIndicator_of_mem hball_neg, sub_zero, weakDualPairing_flip_apply,
            EReal.coe_le_coe_iff, map_neg, map_smul, smul_eq_mul] at h2
          have hzero : ‖y‖⁻¹ * φ y = 0 := by linarith
          rcases mul_eq_zero.1 hzero with hinv | hφy
          · exact absurd hinv (inv_ne_zero hy_pos.ne')
          · exact hφy
      subst hφ0
      exact zero_mem_charCone C f_
    · have hconj : fenchelConjugate (weakDualPairing ℝ X).flip (f_ 0) (r⁻¹ • φ) ≤ (1 : EReal) := by
        refine fenchelConjugate_le _ fun x ↦ ?_
        rw [weakDualPairing_flip_apply]
        dsimp only [f_]
        have hsmul_eval : (r⁻¹ • φ) x = r⁻¹ * φ x := by
          rw [WeakDual.real_smul_apply]
          simp
        rw [hsmul_eval, Nat.cast_zero, zero_add, inv_one, one_mul,
          ← EReal.coe_sub, ← EReal.coe_one, EReal.coe_le_coe_iff]
        by_cases hx : x = 0
        · subst hx
          simp
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
          have hball : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hx_pos.ne']
          have hle := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
            (erealIndicator (Metric.closedBall (0 : X) 1)) (‖x‖⁻¹ • x) φ).trans hmem
          rw [erealIndicator_of_mem hball, sub_zero, weakDualPairing_flip_apply,
            EReal.coe_le_coe_iff, map_smul, smul_eq_mul] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (inv_pos.2 hr_pos).le hx_pos.le)
          have hlhs : r⁻¹ * ‖x‖ * (‖x‖⁻¹ * φ x) = r⁻¹ * φ x := by
            field_simp [hr_pos.ne', hx_pos.ne']
          have hrhs : r⁻¹ * ‖x‖ * r = ‖x‖ := by field_simp [hr_pos.ne']
          linarith
      have hmem_epi : (r⁻¹ • φ, (1 : ℝ)) ∈ charCone C f_ := by
        rw [charCone_def]
        exact PointedCone.subset_hull (subset_union_right (mem_epiUnion_iff.2 ⟨0, hconj⟩))
      have hsmul := smul_mem_charCone hr_pos.le hmem_epi
      simpa [Prod.smul_mk, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, smul_eq_mul,
        mul_one] using hsmul
  have hFM : IsFarkasMinkowski C f_ := by
    rw [isFarkasMinkowski_iff, hK_eq]
    exact ⟨⟨xBar, hxBar_mem⟩, isClosed_epigraph_fenchelConjugate_weakDual _⟩
  have hfcont : ContinuousAt f xBar :=
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).continuousAt
  have hxBar_dom : f xBar ≠ ⊤ := EReal.coe_ne_top _
  have hlem4 := lemma4 hFM hCcl hCc hf_ hf ⟨xBar, hxBar_mem, hxBar_dom, hfcont⟩
  have hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) :=
    hlem4.2
  have hopt : IsOptimalPerturbed C f_ f xStar xBar := by
    refine isOptimalPerturbed_iff.2 ⟨hxBar_mem, fun x _ ↦ ?_⟩
    have h0x : (xStar x : ℝ) = 0 := rfl
    have h0bar : (xStar xBar : ℝ) = 0 := rfl
    change ((‖xBar‖ ^ 2 : ℝ) : EReal) - (xStar xBar : EReal) ≤
      ((‖x‖ ^ 2 : ℝ) : EReal) - (xStar x : EReal)
    simp only [xBar, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      h0x, h0bar, EReal.coe_zero, sub_zero, EReal.coe_nonneg]
    exact sq_nonneg _
  have hthm1 := (thm1 hCcl hCc hf_ hf ⟨xBar, hxBar_mem, hxBar_dom⟩ xStar 0).1 fun x _ ↦ by
    have h0x : (xStar x : ℝ) = 0 := rfl
    change ((0 : ℝ) : EReal) ≤ ((‖x‖ ^ 2 : ℝ) : EReal) - (xStar x : EReal)
    rw [h0x, EReal.coe_zero, sub_zero, EReal.coe_nonneg]
    exact sq_nonneg _
  have hprop2 := (prop2 hCcl hCc hf_ hf hxBar_mem hxBar_dom xStar).1 hopt
  have hkkt := ((prop4 hCcl hCc hf_ hf hcl hxBar_mem hxBar_dom xStar).out 1 2).1 hopt
  exact ⟨hCne, hCcl, hCc, hf_, hf, hFM, hcl, hopt, hthm1, hlem4.1, hprop2, hkkt⟩

end Papers.arxiv_2305_18749

end
end
