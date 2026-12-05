module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Papers.arxiv_2306_05005.MainTheorem
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shared Shift Alphabet, Metric Rescaling, and Scale-Entropy Setup

This module provides the global metric rescaling API, the finite-times-compact two-sided shift
alphabet `ShiftAlph K`, maximal `(n, 7 / 20)`-separated set cardinality bounds, the upper bound on
`scaleEntropySep` at scale `1 / 20`, and the numerical parameter and schedule inequalities used in
`ShiftExplicitShadow.lean` and `ShiftCounterexamples.lean`. Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_05005.scaledMetricSpace`: positive scalar rescaling of a metric space
  preserving the underlying topology, specification, and metric mean dimension.
- `Papers.arxiv_2306_05005.AlphFin`, `Papers.arxiv_2306_05005.ShiftAlph`: discrete alphabet of
  cardinality `2 ^ 800` paired with a rescaled unit-box-dimension compact factor using canonical
  `Metric.ScaledMetric`.
- `Papers.arxiv_2306_05005.exists_maximal_isMetricSeparated_alph`,
  `Papers.arxiv_2306_05005.scaleEntropySep_shiftAlph_le`: maximal `(n, 7 / 20)`-separated
  sets of cardinality between `(2 ^ 800) ^ n` and `(2 ^ 800) ^ (n + 6)`, and upper bound
  `scaleEntropySep (twoSidedShift (ShiftAlph K)) Set.univ (1 / 20) ≤ ENNReal.ofReal (800 * log 2)`.
- `Papers.arxiv_2306_05005.shiftLam`, `Papers.arxiv_2306_05005.shiftEps₀`,
  `Papers.arxiv_2306_05005.shiftEps`, `Papers.arxiv_2306_05005.shiftParamC`,
  `Papers.arxiv_2306_05005.shiftParamGamma`: rescaled radii and entropy parameters satisfying all
  Section 3.1 inequalities `(3.3)`–`(3.6)`.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

section GlobalMetricScaling

/-- Rescale the metric on `Y` by a positive factor `lam : ℝ≥0` while preserving the exact
underlying `TopologicalSpace Y`. -/
@[expose, instance_reducible]
noncomputable def scaledMetricSpace (Y : Type*) [MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) : MetricSpace Y :=
  have hlam' : (0 : ℝ) < (lam : ℝ) := hlam
  MetricSpace.ofDistTopology (fun x y : Y ↦ (lam : ℝ) * dist x y)
    (fun _ ↦ by simp) (fun _ _ ↦ by rw [dist_comm])
    (fun x y z ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle x y z) lam.coe_nonneg)
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
      · obtain ⟨δ, hδ, hball⟩ := hs x hx
        refine ⟨(lam : ℝ) * δ, mul_pos hlam' hδ, fun y hy ↦ ?_⟩
        rw [dist_comm] at hy
        exact hball (Metric.mem_ball.mpr ((mul_lt_mul_iff_right₀ hlam').mp hy))
      · obtain ⟨r, hr, hsub⟩ := hs x hx
        refine ⟨r / (lam : ℝ), div_pos hr hlam', fun y hy ↦ ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        exact hsub y ((lt_div_iff₀' hlam').mp hy))
    (fun x y h ↦ eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hlam'.ne'))

lemma scaledMetricSpace_dist {Y : Type*} [mY : MetricSpace Y] (lam : ℝ≥0) (hlam : 0 < lam)
    (x y : Y) :
    @dist Y (scaledMetricSpace Y lam hlam).toDist x y = (lam : ℝ) * dist x y := rfl

lemma scaledMetricSpace_biLipschitzWith {Y : Type*} [mY : MetricSpace Y] (lam : ℝ≥0)
    (hlam : 0 < lam) :
    @BiLipschitzWith Y Y mY.toPseudoEMetricSpace
      (scaledMetricSpace Y lam hlam).toPseudoEMetricSpace lam⁻¹ lam (Equiv.refl Y) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Equiv.refl_apply, @edist_dist Y mY.toPseudoMetricSpace,
      @edist_dist Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace, scaledMetricSpace_dist]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hlam.ne', ENNReal.coe_one, one_mul]
  · simp only [Equiv.refl_apply, @edist_dist Y mY.toPseudoMetricSpace,
      @edist_dist Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace, scaledMetricSpace_dist]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

lemma upperMetricMeanDim_scaledMetricSpace {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) (f : Y → Y) (Z : Set Y) :
    @upperMetricMeanDim Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace f Z =
      upperMetricMeanDim f Z := by
  have h := @upperMetricMeanDim_biLipschitz_eq Y Y mY.toPseudoMetricSpace
    (scaledMetricSpace Y lam hlam).toPseudoMetricSpace f f (Equiv.refl Y) lam⁻¹ lam
    (scaledMetricSpace_biLipschitzWith lam hlam) (fun _ ↦ rfl) Z
  simpa using h

lemma hasGapShadowing_scaledMetricSpace {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) {f : Y → Y} {r : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f r L) :
    @HasGapShadowing Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace
      f ((lam : ℝ) * r) L := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := hlam
  intro k hk x a b hab hgap
  obtain ⟨y, hy⟩ := h k hk x a b hab hgap
  refine ⟨y, fun j t ht1 ht2 ↦ ?_⟩
  rw [scaledMetricSpace_dist]
  exact (mul_lt_mul_iff_right₀ hlam').mpr (hy j t ht1 ht2)

lemma hasSpecification_scaledMetricSpace {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) {f : Y → Y} (h : HasSpecification f) :
    @HasSpecification Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace f := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := hlam
  intro δ hδ
  obtain ⟨M, hM⟩ := h (δ / (lam : ℝ)) (div_pos hδ hlam')
  refine ⟨M, ?_⟩
  have hs := hasGapShadowing_scaledMetricSpace lam hlam hM
  rwa [mul_div_cancel₀ _ hlam'.ne'] at hs

lemma isMetricSeparated_scaledMetricSpace_iff {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) (f : Y → Y) (F : Set Y) (n : ℕ) (r : ℝ) (s : Set Y) :
    @IsMetricSeparated Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace
      f F n ((lam : ℝ) * r) s ↔ IsMetricSeparated f F n r s := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := hlam
  refine ⟨fun h ↦ ⟨h.1, fun x hx y hy hne ↦ ?_⟩, fun h ↦ ⟨h.1, fun x hx y hy hne ↦ ?_⟩⟩
  · obtain ⟨t, ht, hd⟩ := h.2 hx hy hne
    rw [scaledMetricSpace_dist] at hd; exact ⟨t, ht, (mul_le_mul_iff_right₀ hlam').mp hd⟩
  · obtain ⟨t, ht, hd⟩ := h.2 hx hy hne
    refine ⟨t, ht, ?_⟩; rw [scaledMetricSpace_dist]; exact (mul_le_mul_iff_right₀ hlam').mpr hd

lemma isStrictBowenSeparated_scaledMetricSpace_iff {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) (f : Y → Y) (F : Set Y) (n : ℕ) (r : ℝ) (s : Set Y) :
    @IsStrictBowenSeparated Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace
      f F n ((lam : ℝ) * r) s ↔ IsStrictBowenSeparated f F n r s := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := hlam
  have hbow : ∀ x y : Y,
      @bowenDist Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace f n x y =
        (lam : ℝ) * bowenDist f n x y := fun x y ↦ by
    cases n with
    | zero => simp [@bowenDist_zero Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace]
    | succ m =>
      rw [@bowenDist_succ Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace, bowenDist_succ]
      change (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (m + 1) ↦ (lam : ℝ) * dist (f^[(k : ℕ)] x) (f^[(k : ℕ)] y)) = _
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun k _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin (m + 1) ↦ dist (f^[(j : ℕ)] x) (f^[(j : ℕ)] y))
              (Finset.mem_univ k)) lam.coe_nonneg
      · rw [← le_div_iff₀' hlam']
        refine Finset.sup'_le _ _ fun k _ ↦ (le_div_iff₀' hlam').mpr
          (Finset.le_sup' (fun j : Fin (m + 1) ↦ (lam : ℝ) * dist (f^[(j : ℕ)] x) (f^[(j : ℕ)] y))
            (Finset.mem_univ k))
  refine ⟨fun h ↦ ⟨h.1, fun x hx y hy hne ↦ ?_⟩, fun h ↦ ⟨h.1, fun x hx y hy hne ↦ ?_⟩⟩
  · have hd := h.2 hx hy hne
    dsimp only at hd ⊢
    rw [hbow] at hd; exact (mul_lt_mul_iff_right₀ hlam').mp hd
  · dsimp only
    rw [hbow]; exact (mul_lt_mul_iff_right₀ hlam').mpr (h.2 hx hy hne)

lemma metricSepMaxcard_scaledMetricSpace {Y : Type*} [mY : MetricSpace Y]
    (lam : ℝ≥0) (hlam : 0 < lam) (f : Y → Y) (F : Set Y) (n : ℕ) (r : ℝ) :
    @metricSepMaxcard Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace
      f F n ((lam : ℝ) * r) = metricSepMaxcard f F n r := by
  rw [@metricSepMaxcard_def Y (scaledMetricSpace Y lam hlam).toPseudoMetricSpace,
    metricSepMaxcard_def]
  simp_rw [isMetricSeparated_scaledMetricSpace_iff lam hlam]

end GlobalMetricScaling

section RescaledAlphabet

/-- Finite discrete alphabet `Fin 800 → Fin 2` of cardinality `2 ^ 800`. -/
abbrev AlphFin : Type := Fin 800 → Fin 2

lemma card_alphFin : Fintype.card AlphFin = 2 ^ 800 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma alphFin_zero_ne_one : (0 : AlphFin) ≠ 1 := by
  intro h; exact absurd (congrFun h ⟨0, by omega⟩) (by decide)

/-- Discrete `0–1` metric space on `AlphFin`. -/
@[expose, instance_reducible]
noncomputable def alphFinDiscreteMetricSpace : MetricSpace AlphFin :=
  MetricSpace.ofDistTopology (fun a b : AlphFin ↦ if a = b then (0 : ℝ) else 1)
    (fun _ ↦ by simp) (fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm])
    (fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all; split_ifs <;> norm_num)
    (fun s ↦ ⟨fun _ x _ ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases hxy : x = y
        · rwa [← hxy]
        · exfalso; have hd : (if x = y then (0 : ℝ) else 1) < 1 / 2 := hy
          rw [ite_eq_right hxy] at hd; norm_num at hd⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; exact one_ne_zero h)

lemma alphFin_dist (a b : AlphFin) :
    @dist AlphFin alphFinDiscreteMetricSpace.toDist a b = if a = b then 0 else 1 := rfl

/-- Rescaling coefficient `(200 * (diam K + 1))⁻¹` shrinking `K` to diameter `≤ 1 / 200`. -/
noncomputable def alphScaleCoeff (K : Type*) [MetricSpace K] : ℝ≥0 :=
  ⟨((200 * (Metric.diam (Set.univ : Set K) + 1))⁻¹ : ℝ), by positivity⟩

lemma alphScaleCoeff_pos (K : Type*) [MetricSpace K] : (0 : ℝ) < alphScaleCoeff K := by
  change (0 : ℝ) < (200 * (Metric.diam (Set.univ : Set K) + 1))⁻¹; positivity

instance instNeZeroAlphScaleCoeff (K : Type*) [MetricSpace K] : NeZero (alphScaleCoeff K) :=
  ⟨NNReal.coe_ne_zero.mp (alphScaleCoeff_pos K).ne'⟩

private lemma compactSpace_scaledMetric {r : ℝ≥0} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] : CompactSpace (Metric.ScaledMetric r X) :=
  ⟨by
    have hr : Set.range (Metric.ScaledMetric.ofVal r : X → Metric.ScaledMetric r X) = Set.univ :=
      Set.range_eq_univ.mpr fun ⟨y⟩ ↦ ⟨y, rfl⟩
    rw [← hr, ← Set.image_univ]
    exact isCompact_univ.image (Metric.ScaledMetric.continuous_ofVal r)⟩

private lemma upperBoxDim_scaledMetric {r : ℝ≥0} {X : Type*} [PseudoMetricSpace X]
    (hr : r ≠ 0) :
    Metric.upperBoxDim (Set.univ : Set (Metric.ScaledMetric r X)) =
      Metric.upperBoxDim (Set.univ : Set X) := by
  have hbi : BiLipschitzOnWith r⁻¹ r
      (Metric.ScaledMetric.ofVal r : X → Metric.ScaledMetric r X) Set.univ := by
    refine ⟨fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · simp only [Metric.ScaledMetric.edist_eq, Metric.ScaledMetric.ofVal_val,
        ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hr, ENNReal.coe_one, one_mul, le_rfl]
    · simp only [Metric.ScaledMetric.edist_eq, Metric.ScaledMetric.ofVal_val, le_rfl]
  have himg : (Metric.ScaledMetric.ofVal r : X → Metric.ScaledMetric r X) '' Set.univ = Set.univ :=
    Set.image_univ.trans (Set.range_eq_univ.mpr fun ⟨y⟩ ↦ ⟨y, rfl⟩)
  simpa [himg] using hbi.upperBoxDim_image

private lemma rescaled_dist_le {K : Type*} [MetricSpace K] [CompactSpace K]
    (x y : Metric.ScaledMetric (alphScaleCoeff K) K) : dist x y ≤ 1 / 200 := by
  rw [Metric.ScaledMetric.dist_eq]
  have hd : dist x.val y.val ≤ Metric.diam (Set.univ : Set K) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hpos : 0 < Metric.diam (Set.univ : Set K) + 1 := by
    linarith [Metric.diam_nonneg (s := (Set.univ : Set K))]
  have hmul : (alphScaleCoeff K : ℝ) * dist x.val y.val ≤
      Metric.diam (Set.univ : Set K) / (200 * (Metric.diam (Set.univ : Set K) + 1)) := by
    calc (alphScaleCoeff K : ℝ) * dist x.val y.val
        ≤ (200 * (Metric.diam (Set.univ : Set K) + 1))⁻¹ * Metric.diam (Set.univ : Set K) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = Metric.diam (Set.univ : Set K) / (200 * (Metric.diam (Set.univ : Set K) + 1)) := by ring
  refine hmul.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 200)]; linarith

/-- Product alphabet `(Fin 800 → Fin 2) × Metric.ScaledMetric (alphScaleCoeff K) K` of diameter
`≤ 1` and box dimension `1`. -/
abbrev ShiftAlph (K : Type*) [MetricSpace K] : Type _ :=
  AlphFin × Metric.ScaledMetric (alphScaleCoeff K) K

/-- Embedded `0` symbol in `ShiftAlph K`. -/
@[expose] noncomputable def shiftAlphZero {K : Type*} [MetricSpace K] (k₀ : K) : ShiftAlph K :=
  (0, Metric.ScaledMetric.ofVal (alphScaleCoeff K) k₀)

/-- Embedded `1` symbol in `ShiftAlph K`. -/
@[expose] noncomputable def shiftAlphOne {K : Type*} [MetricSpace K] (k₀ : K) : ShiftAlph K :=
  (1, Metric.ScaledMetric.ofVal (alphScaleCoeff K) k₀)

/-- Projection onto the discrete `AlphFin` coordinate. -/
@[expose] def shiftAlphFst {K : Type*} [MetricSpace K] (x : ShiftAlph K) : AlphFin := x.1

@[simp] lemma shiftAlphFst_def {K : Type*} [MetricSpace K] (x : ShiftAlph K) :
    shiftAlphFst x = x.1 := rfl

lemma shiftAlphFst_zero {K : Type*} [MetricSpace K] (k₀ : K) :
    shiftAlphFst (shiftAlphZero k₀) = 0 := rfl

lemma shiftAlphFst_one {K : Type*} [MetricSpace K] (k₀ : K) :
    shiftAlphFst (shiftAlphOne k₀) = 1 := rfl

lemma continuous_shiftAlphFst {K : Type*} [MetricSpace K] :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    Continuous (shiftAlphFst : ShiftAlph K → AlphFin) := by intro _; exact continuous_fst

lemma dist_shiftAlphOne_shiftAlphZero {K : Type*} [MetricSpace K] (k₀ : K) :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    dist (shiftAlphOne k₀) (shiftAlphZero k₀) = 1 := by
  intro _; dsimp only [shiftAlphOne, shiftAlphZero]; rw [Prod.dist_eq, dist_self]
  have hb : dist (1 : AlphFin) 0 = 1 := by
    rw [alphFin_dist, ite_eq_right alphFin_zero_ne_one.symm]
  rw [hb]; norm_num

lemma shiftAlph_dist_le_of_fst_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    {x y : ShiftAlph K} (h : shiftAlphFst x = shiftAlphFst y) :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    dist x y ≤ 1 / 200 := by
  intro _; dsimp only [shiftAlphFst] at h; rw [Prod.dist_eq]
  have hb : dist x.1 y.1 = 0 := by rw [alphFin_dist, ite_eq_left h]
  rw [hb]; exact max_le (by norm_num) (rescaled_dist_le x.2 y.2)

lemma alph_diam_le_one {K : Type*} [MetricSpace K] [CompactSpace K] :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    Metric.diam (Set.univ : Set (ShiftAlph K)) ≤ 1 := by
  intro _
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun p _ q _ ↦ ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ((rescaled_dist_le p.2 q.2).trans (by norm_num))
  rw [alphFin_dist]; split_ifs <;> norm_num

lemma alph_upperBoxDim_eq_one {K : Type*} [MetricSpace K]
    (hK : Metric.upperBoxDim (Set.univ : Set K) = 1) :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    Metric.upperBoxDim (Set.univ : Set (ShiftAlph K)) = 1 := by
  intro _
  have hs : Metric.upperBoxDim (Set.univ : Set (Metric.ScaledMetric (alphScaleCoeff K) K)) = 1 :=
    (upperBoxDim_scaledMetric (NeZero.ne (alphScaleCoeff K))).trans hK
  have hb : Metric.upperBoxDim (Set.univ : Set AlphFin) = 0 := Set.finite_univ.upperBoxDim_eq_zero
  rw [← Set.univ_prod_univ]
  refine le_antisymm ?_ (hs.symm.trans_le (Metric.upperBoxDim_prod_ge_right Set.univ_nonempty))
  refine (Metric.upperBoxDim_prod_le Set.univ Set.univ).trans_eq ?_
  rw [hb, hs, zero_add]

lemma exists_shiftAlph_dim_one :
    let _ : MetricSpace AlphFin := alphFinDiscreteMetricSpace
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Nonempty K),
      @upperMetricMeanDim (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
        (twoSidedShift (ShiftAlph K)) Set.univ = 1 := by
  intro _
  obtain ⟨K, _, _, hk, hdim⟩ := exists_compactSpace_upperMetricMeanDim_twoSidedShift_eq_one
  rw [upperMetricMeanDim_twoSidedShift_weighted K] at hdim
  have _ : CompactSpace (Metric.ScaledMetric (alphScaleCoeff K) K) := compactSpace_scaledMetric
  refine ⟨K, inferInstance, inferInstance, hk, ?_⟩
  exact (upperMetricMeanDim_twoSidedShift_weighted (ShiftAlph K)).trans
    (alph_upperBoxDim_eq_one hdim)

end RescaledAlphabet

section ShiftSeparationAndEntropy

attribute [local instance] alphFinDiscreteMetricSpace
attribute [local instance] shiftWeightedMetricSpace

private lemma sum_Icc_three_inv_two_pow_le :
    (∑ j ∈ Finset.Icc (-(3 : ℤ)) 3, (1 : ℝ) / (2 : ℝ) ^ j.natAbs) ≤ 3 := by
  have hset : Finset.Icc (-(3 : ℤ)) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  rw [hset]; norm_num

private lemma sum_Icc_six_inv_two_pow_le :
    (∑ j ∈ Finset.Icc (-(6 : ℤ)) 6, (1 : ℝ) / (2 : ℝ) ^ j.natAbs) ≤ 3 := by
  have hset : Finset.Icc (-(6 : ℤ)) 6 = {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hset]; norm_num

private lemma dist_lt_seven_div_twenty_of_fst_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    {n : ℕ} {x y : ℤ → ShiftAlph K}
    (heq : ∀ i : ℤ, -(3 : ℤ) ≤ i → i ≤ (n : ℤ) - 1 + 3 → shiftAlphFst (x i) = shiftAlphFst (y i))
    {t : ℕ} (ht : t < n) :
    dist ((twoSidedShift (ShiftAlph K))^[t] x) ((twoSidedShift (ShiftAlph K))^[t] y) < 7 / 20 := by
  change shiftWeightedDist ((twoSidedShift _)^[t] x) ((twoSidedShift _)^[t] y) < 7 / 20
  have hsplit := shiftWeightedDist_le_sum_Icc_add_tail
    ((twoSidedShift _)^[t] x) ((twoSidedShift _)^[t] y) 3
  have hsum : (∑ j ∈ Finset.Icc (-(3 : ℤ)) (3 : ℤ),
      dist (((twoSidedShift _)^[t] x) j) (((twoSidedShift _)^[t] y) j) / (2 : ℝ) ^ j.natAbs) ≤
      (1 / 200) * 3 := by
    calc ∑ j ∈ Finset.Icc (-(3 : ℤ)) (3 : ℤ),
          dist (((twoSidedShift _)^[t] x) j) (((twoSidedShift _)^[t] y) j) / (2 : ℝ) ^ j.natAbs
        ≤ ∑ j ∈ Finset.Icc (-(3 : ℤ)) (3 : ℤ), (1 / 200 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j.natAbs) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, mul_one_div]
          exact div_le_div_of_nonneg_right
            (shiftAlph_dist_le_of_fst_eq (heq (j + (t : ℤ)) (by omega) (by omega))) (by positivity)
      _ = (1 / 200 : ℝ) * ∑ j ∈ Finset.Icc (-(3 : ℤ)) (3 : ℤ),
          (1 : ℝ) / (2 : ℝ) ^ j.natAbs := by rw [Finset.mul_sum]
      _ ≤ (1 / 200 : ℝ) * 3 :=
          mul_le_mul_of_nonneg_left sum_Icc_three_inv_two_pow_le (by positivity)
  have hdiam : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ 3) ≤
      1 * (2 / (2 : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)
  linarith

private lemma dist_lt_one_div_twenty_of_fst_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    {n : ℕ} {x y : ℤ → ShiftAlph K}
    (heq : ∀ i : ℤ, -(6 : ℤ) ≤ i → i ≤ (n : ℤ) - 1 + 6 → shiftAlphFst (x i) = shiftAlphFst (y i))
    {t : ℕ} (ht : t < n) :
    dist ((twoSidedShift (ShiftAlph K))^[t] x) ((twoSidedShift (ShiftAlph K))^[t] y) < 1 / 20 := by
  change shiftWeightedDist ((twoSidedShift _)^[t] x) ((twoSidedShift _)^[t] y) < 1 / 20
  have hsplit := shiftWeightedDist_le_sum_Icc_add_tail
    ((twoSidedShift _)^[t] x) ((twoSidedShift _)^[t] y) 6
  have hsum : (∑ j ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ),
      dist (((twoSidedShift _)^[t] x) j) (((twoSidedShift _)^[t] y) j) / (2 : ℝ) ^ j.natAbs) ≤
      (1 / 200) * 3 := by
    calc ∑ j ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ),
          dist (((twoSidedShift _)^[t] x) j) (((twoSidedShift _)^[t] y) j) / (2 : ℝ) ^ j.natAbs
        ≤ ∑ j ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ), (1 / 200 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j.natAbs) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, mul_one_div]
          exact div_le_div_of_nonneg_right
            (shiftAlph_dist_le_of_fst_eq (heq (j + (t : ℤ)) (by omega) (by omega))) (by positivity)
      _ = (1 / 200 : ℝ) * ∑ j ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ),
          (1 : ℝ) / (2 : ℝ) ^ j.natAbs := by rw [Finset.mul_sum]
      _ ≤ (1 / 200 : ℝ) * 3 :=
          mul_le_mul_of_nonneg_left sum_Icc_six_inv_two_pow_le (by positivity)
  have hdiam : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ 6) ≤
      1 * (2 / (2 : ℝ) ^ 6) :=
    mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)
  linarith

private lemma card_le_of_isMetricSeparated_seven_div_twenty {K : Type*} [MetricSpace K]
    [CompactSpace K] (n : ℕ) (S : Finset (ℤ → ShiftAlph K))
    (hS : IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20) S) :
    S.card ≤ (2 ^ 800) ^ (n + 6) := by
  let proj : (ℤ → ShiftAlph K) → (Fin (n + 6) → AlphFin) :=
    fun x i ↦ shiftAlphFst (x ((i.1 : ℤ) - 3))
  have hinj : Set.InjOn proj (S : Set (ℤ → ShiftAlph K)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨t, ht, hdist⟩ := hS.2 hx hy hne
    have hlt := dist_lt_seven_div_twenty_of_fst_eq (n := n) (x := x) (y := y) (fun i hi1 hi2 ↦ by
      let idx : Fin (n + 6) := ⟨(i + 3).toNat, by omega⟩
      have hidx : (idx.1 : ℤ) - 3 = i := by dsimp only [idx]; omega
      simpa only [proj, hidx] using congr_fun hxy idx) ht
    exact not_lt_of_ge hdist hlt
  have hle := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fun, card_alphFin, Fintype.card_fin] at hle
  exact hle

/-- Existence of a maximal `(n, 7 / 20)`-separated finite set in `ℤ → ShiftAlph K` of
cardinality between `(2 ^ 800) ^ n` and `(2 ^ 800) ^ (n + 6)`. -/
lemma exists_maximal_isMetricSeparated_alph {K : Type*} [MetricSpace K] [CompactSpace K]
    (k₀ : K) (n : ℕ) :
    ∃ S : Finset (ℤ → ShiftAlph K),
      IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20) S ∧
      (2 ^ 800) ^ n ≤ S.card ∧ S.card ≤ (2 ^ 800) ^ (n + 6) ∧
      ∀ x, IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20)
        (insert x (S : Set (ℤ → ShiftAlph K))) → x ∈ S := by
  classical
  let k₀' := Metric.ScaledMetric.ofVal (alphScaleCoeff K) k₀
  let embed : (Fin n → AlphFin) → ℤ → ShiftAlph K := fun w i ↦
    if hi : 0 ≤ i ∧ i < (n : ℤ) then (w ⟨i.toNat, by omega⟩, k₀') else shiftAlphZero k₀
  have hinj : Function.Injective embed := fun w₁ w₂ heq ↦ by
    funext j
    have h := congrFun heq (j.1 : ℤ)
    have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
    simp only [embed, dite_eq_left hcond] at h
    exact congrArg Prod.fst h
  let S₀ : Finset (ℤ → ShiftAlph K) := (Finset.univ : Finset (Fin n → AlphFin)).image embed
  have hS₀_card : S₀.card = (2 ^ 800) ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      card_alphFin, Fintype.card_fin]
  have hS₀_sep : IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20)
      (S₀ : Set (ℤ → ShiftAlph K)) := by
    refine ⟨subset_univ _, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
    refine ⟨j.1, j.2, ?_⟩
    have hcoord := div_two_pow_le_shiftWeightedDist
      ((twoSidedShift (ShiftAlph K))^[j.1] (embed w₁))
      ((twoSidedShift (ShiftAlph K))^[j.1] (embed w₂)) 0
    have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
    have he1 : ((twoSidedShift (ShiftAlph K))^[j.1] (embed w₁)) 0 = (w₁ j, k₀') := by
      rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
    have he2 : ((twoSidedShift (ShiftAlph K))^[j.1] (embed w₂)) 0 = (w₂ j, k₀') := by
      rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
    rw [he1, he2, Int.natAbs_zero, pow_zero, div_one] at hcoord
    have hb : dist (w₁ j) (w₂ j) = 1 := by rw [alphFin_dist, ite_eq_right hj]
    have hdist1 : dist ((w₁ j, k₀') : ShiftAlph K) (w₂ j, k₀') = 1 := by
      rw [Prod.dist_eq, dist_self, hb]; norm_num
    change (7 / 20 : ℝ) ≤ shiftWeightedDist ((twoSidedShift _)^[j.1] (embed w₁))
      ((twoSidedShift _)^[j.1] (embed w₂))
    linarith
  have hub_fn : ∀ S : Finset (ℤ → ShiftAlph K),
      IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20) S →
      S.card ≤ (2 ^ 800) ^ (n + 6) :=
    card_le_of_isMetricSeparated_seven_div_twenty n
  generalize hB : (2 ^ 800) ^ (n + 6) = B at hub_fn
  have hext : ∀ k : ℕ, ∀ S : Finset (ℤ → ShiftAlph K),
      IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20) S →
      B - S.card ≤ k →
      ∃ S' : Finset (ℤ → ShiftAlph K), S ⊆ S' ∧
        IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20) S' ∧
        ∀ x, IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20)
          (insert x (S' : Set (ℤ → ShiftAlph K))) → x ∈ S' := by
    intro k
    induction k with
    | zero =>
      intro S hS hle
      refine ⟨S, Subset.rfl, hS, fun x hx ↦ ?_⟩
      by_contra hxS
      have hub := hub_fn (insert x S) (by simpa using hx)
      have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
      omega
    | succ k ih =>
      intro S hS hle
      by_cases hmax : ∀ x, IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (7 / 20)
          (insert x (S : Set (ℤ → ShiftAlph K))) → x ∈ S
      · exact ⟨S, Subset.rfl, hS, hmax⟩
      · push Not at hmax
        obtain ⟨x, hx, hxS⟩ := hmax
        have hub := hub_fn (insert x S) (by simpa using hx)
        have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
        obtain ⟨S', hsub', hS', hmax'⟩ := ih (insert x S) (by simpa using hx) (by omega)
        exact ⟨S', (Finset.subset_insert x S).trans hsub', hS', hmax'⟩
  obtain ⟨S, hsub, hsep, hmax⟩ := hext (B - S₀.card) S₀ hS₀_sep le_rfl
  exact ⟨S, hsep, hS₀_card ▸ Finset.card_le_card hsub, hub_fn S hsep, hmax⟩

/-- Upper bound on separated scale entropy at scale `1 / 20` on `ℤ → ShiftAlph K`. -/
lemma scaleEntropySep_shiftAlph_le (K : Type*) [MetricSpace K] [CompactSpace K] :
    scaleEntropySep (twoSidedShift (ShiftAlph K)) Set.univ (1 / 20) ≤
      ENNReal.ofReal (800 * Real.log 2) := by
  rw [scaleEntropySep_def]
  have hcard_ub : ∀ (n : ℕ) (S : Finset (ℤ → ShiftAlph K)),
      IsMetricSeparated (twoSidedShift (ShiftAlph K)) Set.univ n (1 / 20) S →
      S.card ≤ (2 ^ 800) ^ (n + 12) := by
    intro n S hS
    let proj : (ℤ → ShiftAlph K) → (Fin (n + 12) → AlphFin) :=
      fun x i ↦ shiftAlphFst (x ((i.1 : ℤ) - 6))
    have hinj : Set.InjOn proj (S : Set (ℤ → ShiftAlph K)) := by
      intro x hx y hy hxy
      by_contra hne
      obtain ⟨t, ht, hdist⟩ := hS.2 hx hy hne
      have hlt := dist_lt_one_div_twenty_of_fst_eq (n := n) (x := x) (y := y) (fun i hi1 hi2 ↦ by
        let idx : Fin (n + 12) := ⟨(i + 6).toNat, by omega⟩
        have hidx : (idx.1 : ℤ) - 6 = i := by dsimp only [idx]; omega
        simpa only [proj, hidx] using congr_fun hxy idx) ht
      exact not_lt_of_ge hdist hlt
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_fun, card_alphFin, Fintype.card_fin] at hle
    exact hle
  have hexp_le : ExpGrowth.expGrowthSup (fun n ↦
      (metricSepMaxcard (twoSidedShift (ShiftAlph K)) Set.univ n (1 / 20) : ℝ≥0∞)) ≤
      ((800 * Real.log 2 : ℝ) : EReal) := by
    rw [ExpGrowth.expGrowthSup_le_iff]
    intro b hb
    induction b using EReal.rec with
    | bot => exact absurd hb (not_lt_of_gt (EReal.bot_lt_coe _))
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : (0 : EReal) < (n : EReal) := by exact_mod_cast (by omega : 0 < n)
      rw [EReal.top_mul_of_pos hpos, EReal.exp_top]; exact le_top
    | coe r =>
      have hr : 800 * Real.log 2 < r := EReal.coe_lt_coe_iff.mp hb
      let c : ℝ := 800 * Real.log 2
      have hc_pos : 0 < c := by dsimp [c]; positivity
      let N₀ : ℕ := Nat.ceil (12 * c / (r - c))
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hmax_enat : metricSepMaxcard (twoSidedShift (ShiftAlph K)) Set.univ n (1 / 20) ≤
          (((2 ^ 800) ^ (n + 12) : ℕ) : ℕ∞) := by
        rw [metricSepMaxcard_def]
        refine iSup₂_le fun S hS ↦ Nat.cast_le.mpr (hcard_ub n S hS)
      have hmax_le : (metricSepMaxcard (twoSidedShift (ShiftAlph K)) Set.univ n (1 / 20) : ℝ≥0∞) ≤
          (((2 ^ 800) ^ (n + 12) : ℕ) : ℝ≥0∞) :=
        ENat.toENNReal_le.mpr hmax_enat
      have hpow_eq : ((((2 ^ 800) ^ (n + 12) : ℕ) : ℝ≥0∞)) =
          ENNReal.ofReal (Real.exp (((n + 12 : ℕ) : ℝ) * c)) := by
        have hcast : (((2 ^ 800) ^ (n + 12) : ℕ) : ℝ) =
            Real.exp (((n + 12 : ℕ) : ℝ) * c) := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm 800 (n + 12),
            show ((n + 12 : ℕ) : ℝ) * c = (((n + 12) * 800 : ℕ) : ℝ) * Real.log 2 by
              rw [Nat.cast_mul, show ((800 : ℕ) : ℝ) = 800 by norm_num]; dsimp only [c]; ring,
            Real.exp_nat_mul, Real.exp_log two_pos]
        rw [← ENNReal.ofReal_natCast, hcast]
      have hlin : ((n + 12 : ℕ) : ℝ) * c ≤ r * (n : ℝ) := by
        have hceil : 12 * c / (r - c) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have hmul := (div_le_iff₀ (sub_pos.mpr hr)).mp hceil
        push_cast; nlinarith
      have hprod_eq : (r : EReal) * (n : EReal) = ((r * (n : ℝ) : ℝ) : EReal) :=
        (EReal.coe_mul r (n : ℝ)).symm
      rw [hprod_eq, EReal.exp_coe]; refine hmax_le.trans ?_
      rw [hpow_eq]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlin)
  have hto := EReal.toENNReal_le_toENNReal hexp_le
  let c_nn : ℝ≥0 := ⟨800 * Real.log 2, by positivity⟩
  have hcoe : ((800 * Real.log 2 : ℝ) : EReal) = ((c_nn : ℝ≥0∞) : EReal) := rfl
  rw [hcoe, EReal.toENNReal_coe, ← ENNReal.ofReal_coe_nnreal] at hto; exact hto

end ShiftSeparationAndEntropy

section NumericalParams

/-- Power of two `(2 : ℝ) ^ n` represented via `Real.exp (n * Real.log 2)` to avoid kernel
numeral expansion of large exponents during typechecking and pretty-printing. -/
@[expose] noncomputable def twoPow (n : ℕ) : ℝ := Real.exp ((n : ℝ) * Real.log 2)

lemma twoPow_pos (n : ℕ) : 0 < twoPow n := Real.exp_pos _

lemma one_le_twoPow (n : ℕ) : 1 ≤ twoPow n :=
  Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))

lemma log_twoPow (n : ℕ) : Real.log (twoPow n) = (n : ℝ) * Real.log 2 :=
  Real.log_exp _

/-- Global metric rescaling factor `2 ^ (-2000)`. -/
@[expose] noncomputable def shiftLam : ℝ≥0 :=
  ⟨(twoPow 2000)⁻¹, inv_nonneg.mpr (twoPow_pos 2000).le⟩

lemma shiftLam_def : shiftLam = ⟨(twoPow 2000)⁻¹, inv_nonneg.mpr (twoPow_pos 2000).le⟩ := rfl
lemma shiftLam_coe : (shiftLam : ℝ) = (twoPow 2000)⁻¹ := rfl
lemma shiftLam_pos : 0 < shiftLam := inv_pos.mpr (twoPow_pos 2000)
lemma shiftLam_le_one : (shiftLam : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (one_le_twoPow 2000)

/-- Rescaled separation threshold `ε₀ = 2 ^ (-2000) * (1 / 4)`. -/
@[expose] noncomputable def shiftEps₀ : ℝ := (shiftLam : ℝ) * (1 / 4)

lemma shiftEps₀_def : shiftEps₀ = (shiftLam : ℝ) * (1 / 4) := rfl

/-- Rescaled shadowing scale `ε = 2 ^ (-2000) * (1 / 20)`. -/
@[expose] noncomputable def shiftEps : ℝ := (shiftLam : ℝ) * (1 / 20)

lemma shiftEps_def : shiftEps = (shiftLam : ℝ) * (1 / 20) := rfl

lemma neg_log_seven_div_twenty_gt : (31 : ℝ) / 30 < -Real.log (7 / 20) := by
  have heq : -Real.log (7 / 20 : ℝ) = Real.log (20 / 7) := by rw [← Real.log_inv, inv_div]
  rw [heq, Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (29 : ℝ) / 30 ≤ (Real.exp (1 / 30 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 30 : ℝ))]
  have h2 : Real.exp (1 / 30 : ℝ) ≤ 30 / 29 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 29 / 30) h1; rw [inv_inv] at hinv; linarith
  have hexp : Real.exp (31 / 30 : ℝ) = Real.exp 1 * Real.exp (1 / 30 : ℝ) := by
    rw [← Real.exp_add, show (1 : ℝ) + 1 / 30 = 31 / 30 by ring]
  have hexp1 := Real.exp_one_lt_d9; have hpos := Real.exp_pos (1 / 30 : ℝ); nlinarith

lemma neg_log_seven_mul_shiftEps_eq :
    -Real.log (7 * shiftEps) = 2000 * Real.log 2 + (-Real.log (7 / 20)) := by
  have h7 : 7 * shiftEps = (twoPow 2000)⁻¹ * (7 / 20) := by
    rw [shiftEps_def, shiftLam_coe]; ring
  rw [h7, Real.log_mul (inv_ne_zero (twoPow_pos 2000).ne') (by norm_num),
    Real.log_inv, log_twoPow 2000, show ((2000 : ℕ) : ℝ) = 2000 by norm_num]; ring

lemma neg_log_shiftEps_eq :
    -Real.log shiftEps = 2000 * Real.log 2 + (-Real.log (1 / 20)) := by
  have h1 : shiftEps = (twoPow 2000)⁻¹ * (1 / 20) := by
    rw [shiftEps_def, shiftLam_coe]
  rw [h1, Real.log_mul (inv_ne_zero (twoPow_pos 2000).ne') (by norm_num),
    Real.log_inv, log_twoPow 2000, show ((2000 : ℕ) : ℝ) = 2000 by norm_num]; ring

lemma neg_log_seven_mul_shiftEps_bounds :
    2000 * Real.log 2 < -Real.log (7 * shiftEps) ∧
      -Real.log (7 * shiftEps) < 2003 * Real.log 2 := by
  rw [neg_log_seven_mul_shiftEps_eq]; have hgt := neg_log_seven_div_twenty_gt
  have hle : -Real.log (7 / 20 : ℝ) ≤ 13 / 7 := by
    have heq : -Real.log (7 / 20 : ℝ) = Real.log (20 / 7) := by rw [← Real.log_inv, inv_div]
    exact heq ▸ (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact ⟨by linarith, by linarith⟩

/-- Entropy-density parameter `C < 1` matched to `800 * log 2 / (-log (7 * shiftEps))`. -/
@[expose] noncomputable def shiftParamC : ℝ :=
  (2500 / 2483) * (800 * Real.log 2 / (-Real.log (7 * shiftEps)))

lemma shiftParamC_def :
    shiftParamC = (2500 / 2483) * (800 * Real.log 2 / (-Real.log (7 * shiftEps))) := rfl

/-- Slack parameter `γ = (17 / 2500) * C`. -/
@[expose] noncomputable def shiftParamGamma : ℝ := (17 / 2500) * shiftParamC

lemma shiftParamGamma_def : shiftParamGamma = (17 / 2500) * shiftParamC := rfl

lemma shiftParam_props :
    0 < shiftParamGamma ∧ 2 * shiftParamGamma < shiftParamC ∧ shiftParamC < 1 ∧
      2 * (17 : ℝ) * shiftParamC / (5000 + 2 * 17) < shiftParamGamma ∧
      (shiftParamC - shiftParamGamma) * (-Real.log (7 * shiftEps)) = 800 * Real.log 2 ∧
      (shiftParamC - 2 * shiftParamGamma) * (-Real.log (7 * shiftEps)) =
        (2466 / 2483) * (800 * Real.log 2) ∧
      (1 + shiftParamGamma) * ((-Real.log shiftEps) / (-Real.log (7 * shiftEps))) ≤
        1 + 2 * shiftParamGamma := by
  obtain ⟨hd_gt, hd_lt⟩ := neg_log_seven_mul_shiftEps_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : 0 < -Real.log (7 * shiftEps) := by linarith
  have hlog_ne : Real.log (7 * shiftEps) ≠ 0 := by linarith
  have hC_pos : 0 < shiftParamC := by rw [shiftParamC_def]; positivity
  have hC_lt_half : shiftParamC < 1 / 2 := by
    rw [shiftParamC_def]
    have hdiv : 800 * Real.log 2 / (-Real.log (7 * shiftEps)) < 2 / 5 := by
      rw [div_lt_iff₀ hd_pos]; linarith
    linarith
  have hγ_pos : 0 < shiftParamGamma := by rw [shiftParamGamma_def]; positivity
  have hCsub1 : (shiftParamC - shiftParamGamma) * (-Real.log (7 * shiftEps)) =
    800 * Real.log 2 := by
    have h1 : shiftParamC - shiftParamGamma = 800 * Real.log 2 / (-Real.log (7 * shiftEps)) := by
      rw [shiftParamGamma_def, shiftParamC_def]; ring
    rw [h1]; field_simp [hlog_ne]
  have hCsub2 : (shiftParamC - 2 * shiftParamGamma) * (-Real.log (7 * shiftEps)) =
      (2466 / 2483) * (800 * Real.log 2) := by
    have h1 : shiftParamC - 2 * shiftParamGamma =
        (2466 / 2483) * (800 * Real.log 2 / (-Real.log (7 * shiftEps))) := by
      rw [shiftParamGamma_def, shiftParamC_def]; ring
    rw [h1]; field_simp [hlog_ne]
  refine ⟨hγ_pos, by rw [shiftParamGamma_def]; linarith, by linarith,
    by rw [shiftParamGamma_def]; rw [div_lt_iff₀ (by norm_num)]; nlinarith, hCsub1, hCsub2, ?_⟩
  have h7_pos : 0 < 7 * shiftEps := by
    rw [shiftEps_def]; have : (0 : ℝ) < shiftLam := shiftLam_pos; positivity
  have heps_eq : shiftEps = (1 / 7 : ℝ) * (7 * shiftEps) := by ring
  have hlog_ratio : (-Real.log shiftEps) / (-Real.log (7 * shiftEps)) =
      1 + Real.log 7 / (-Real.log (7 * shiftEps)) := by
    rw [heps_eq, Real.log_mul (by norm_num) h7_pos.ne', Real.log_div one_ne_zero (by norm_num),
      Real.log_one]; field_simp [hlog_ne]; ring
  have hlog7_lt : Real.log 7 < 3 * Real.log 2 := by
    have hl : Real.log (7 : ℝ) < Real.log ((2 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hl
  have hγd : shiftParamGamma * (-Real.log (7 * shiftEps)) = (13600 / 2483) * Real.log 2 := by
    have h1 : shiftParamGamma = (13600 / 2483) * (Real.log 2 / (-Real.log (7 * shiftEps))) := by
      rw [shiftParamGamma_def, shiftParamC_def]; ring
    rw [h1]; field_simp [hlog_ne]
  rw [hlog_ratio, mul_add, mul_one, show 1 + 2 * shiftParamGamma =
    1 + (shiftParamGamma + shiftParamGamma) by ring, add_assoc]
  gcongr; rw [← mul_div_assoc, div_le_iff₀ hd_pos]; nlinarith

lemma exp_rho_mul_d_lt_two_pow_800 {n : ℕ} (hn : 50000001 ≤ n) :
    Real.exp ((n : ℝ) * (shiftParamC - shiftParamGamma)) * (-Real.log (7 * shiftEps)) ≤
      ((2 ^ 800 : ℕ) : ℝ) ^ n := by
  let d : ℝ := -Real.log (7 * shiftEps)
  let rho : ℝ := 800 * Real.log 2 / d
  obtain ⟨hd_gt, hd_lt⟩ := neg_log_seven_mul_shiftEps_bounds
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hrho_eq : shiftParamC - shiftParamGamma = rho := by
    rw [shiftParamGamma_def, shiftParamC_def]; dsimp only [rho, d]; ring
  rw [hrho_eq]
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlogd : Real.log d < 2003 :=
    (Real.log_le_sub_one_of_pos hd_pos).trans_lt (by dsimp only [d]; nlinarith)
  have hd_gt_two : (2 : ℝ) < d := by dsimp only [d]; nlinarith
  have hgap : (n : ℝ) * rho + Real.log d < (n : ℝ) * (800 * Real.log 2) := by
    have hn_real : (50000001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) * (800 * Real.log 2) - (n : ℝ) * rho =
        (n : ℝ) * (800 * Real.log 2) * (1 - 1 / d) := by
      dsimp only [rho]; field_simp [hd_pos.ne']
    have hhalf : (1 / 2 : ℝ) < 1 - 1 / d := by
      rw [show 1 - 1 / d = (d - 1) / d by field_simp [hd_pos.ne'], lt_div_iff₀ hd_pos]; linarith
    have ha : (50000001 : ℝ) * (800 * (69 / 100)) < (n : ℝ) * (800 * Real.log 2) := by nlinarith
    have h2 : (50000001 : ℝ) * (800 * (69 / 100)) * (1 / 2) <
        (n : ℝ) * (800 * Real.log 2) * (1 - 1 / d) := by nlinarith
    linarith
  calc Real.exp ((n : ℝ) * rho) * d
      = Real.exp ((n : ℝ) * rho + Real.log d) := by rw [Real.exp_add, Real.exp_log hd_pos]
    _ ≤ Real.exp ((n : ℝ) * (800 * Real.log 2)) := (Real.exp_lt_exp.mpr hgap).le
    _ = ((2 ^ 800 : ℕ) : ℝ) ^ n := by
        rw [show (n : ℝ) * (800 * Real.log 2) = ((n * 800 : ℕ) : ℝ) * Real.log 2 by
              rw [Nat.cast_mul, show ((800 : ℕ) : ℝ) = 800 by norm_num]; ring,
          Real.exp_nat_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat,
          ← pow_mul, mul_comm n 800]

lemma schedule_slack_ineq (k : ℕ) (hk : 1 ≤ k) :
    let nFn : ℕ → ℕ := fun i ↦ (10000 + i) * 5000 + 1
    let N_Fn : ℕ → ℕ := fun i ↦ i + 1
    let hatLenFn : ℕ → ℕ := fun i ↦ nFn i + ((nFn i - 1) / 5000) * 35
    let lvlTimeFn : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, N_Fn i * (hatLenFn i + 17)
    (∑ i ∈ Finset.range k, N_Fn i * (nFn i + 6)) * 2483 + 2466 * 17 <
      lvlTimeFn k * 2466 := by
  intro nFn N_Fn hatLenFn lvlTimeFn
  have hstep : ∀ i : ℕ,
      N_Fn i * (nFn i + 6) * 2483 + 13100000 ≤ N_Fn i * (hatLenFn i + 17) * 2466 := fun i ↦ by
    have hdiv : (nFn i - 1) / 5000 = 10000 + i := by
      dsimp only [nFn]; rw [Nat.add_sub_cancel, Nat.mul_div_left _ (by norm_num)]
    have hhat : hatLenFn i + 17 = (10000 + i) * 5035 + 18 := by
      dsimp only [hatLenFn]; rw [hdiv]; dsimp only [nFn]; omega
    have hni : nFn i + 6 = (10000 + i) * 5000 + 7 := rfl
    rw [hhat, hni]
    have hlin : ((10000 + i) * 5000 + 7) * 2483 + 13100000 ≤
        ((10000 + i) * 5035 + 18) * 2466 := by omega
    have hmul := Nat.mul_le_mul_left (i + 1) hlin
    have h13 : 13100000 ≤ (i + 1) * 13100000 := Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
    dsimp only [N_Fn]
    calc (i + 1) * ((10000 + i) * 5000 + 7) * 2483 + 13100000
        ≤ (i + 1) * ((10000 + i) * 5000 + 7) * 2483 + (i + 1) * 13100000 :=
          Nat.add_le_add_left h13 _
      _ = (i + 1) * (((10000 + i) * 5000 + 7) * 2483 + 13100000) := by
          rw [Nat.mul_assoc, ← Nat.mul_add]
      _ ≤ (i + 1) * (((10000 + i) * 5035 + 18) * 2466) := hmul
      _ = (i + 1) * ((10000 + i) * 5035 + 18) * 2466 := (Nat.mul_assoc _ _ _).symm
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hm_eq]; simp only [Nat.succ_eq_add_one]
  have hsum : (∑ i ∈ Finset.range (m + 1), N_Fn i * (nFn i + 6)) * 2483 + 13100000 ≤
      lvlTimeFn (m + 1) * 2466 := by
    have htail : ∑ i ∈ Finset.range m, N_Fn (i + 1) * (nFn (i + 1) + 6) * 2483 ≤
        ∑ i ∈ Finset.range m, N_Fn (i + 1) * (hatLenFn (i + 1) + 17) * 2466 :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_trans (Nat.le_add_right _ _) (hstep (i + 1))
    calc (∑ i ∈ Finset.range (m + 1), N_Fn i * (nFn i + 6)) * 2483 + 13100000
        = (N_Fn 0 * (nFn 0 + 6) * 2483 + 13100000) +
            ∑ i ∈ Finset.range m, N_Fn (i + 1) * (nFn (i + 1) + 6) * 2483 := by
          rw [Finset.sum_mul, Finset.sum_range_succ']; ring
      _ ≤ N_Fn 0 * (hatLenFn 0 + 17) * 2466 +
            ∑ i ∈ Finset.range m, N_Fn (i + 1) * (hatLenFn (i + 1) + 17) * 2466 :=
          Nat.add_le_add (hstep 0) htail
      _ = lvlTimeFn (m + 1) * 2466 := by
          dsimp only [lvlTimeFn]; rw [Finset.sum_mul, Finset.sum_range_succ', add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num) _) hsum

end NumericalParams

end Papers.arxiv_2306_05005
