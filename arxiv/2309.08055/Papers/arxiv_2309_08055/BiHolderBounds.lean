module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08055.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2309_08055.SphereCircleCover

/-!
# Asymptotic Measure Bounds for General Bi-Hölder Curves

This module establishes two-sided asymptotic bounds as `r → 0+` for the Maximum Distance Problem
infimum `Λ(B(γ([0, 1]), r), r)` (`mdpInfimum`), its parameterized curve-length counterpart
`Λ̂(B(γ([0, 1]), r), r)` (`paramMdpInfimum`), and the un-thickened curve variants `Λ(γ([0, 1]), r)`
and `Λ̂(γ([0, 1]), r)` for general `(α, β)`-bi-Hölder curves `γ : [0, 1] → ℝⁿ`.

## Main declarations

- `Papers.arxiv_2309_08055.biHolderSubintervalRescale`,
  `Papers.arxiv_2309_08055.IsBiHolderCurveWith.biHolderSubintervalRescale`,
  `Papers.arxiv_2309_08055.IsBiHolderCurveWith.inv_le_diam_biHolderSubintervalRescale`:
  affine subinterval rescaling `s ↦ (b - a) ^ (-β) • γ(a + (b - a)s)` on `[a, b] ⊆ [0, 1]` and its
  bi-Hölder and diameter lower bounds.
- `Papers.arxiv_2309_08055.exists_mdpInfimum_ge_uniform`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_ge_uniform`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_ge_of_isBiHolderCurveWith`:
  the small-radius lower bound `C * r ^ ((β - 1) / β) ≤ Λ(B(γ([0, 1]), r), r)` with `C, r₀ > 0`
  depending only on `(β, Cγ)`.
- `Papers.arxiv_2309_08055.exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_le_of_isHolderCurveWith`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_le_of_isBiHolderCurveWith`:
  explicit Lipschitz circle-and-segment chain covering `B(γ([0, 1]), r)` on `0 < r < 1` and the
  resulting upper bounds `Λ(B(γ([0, 1]), r), r) ≤ Λ̂(B(γ([0, 1]), r), r) ≤ C * r ^ ((α - 1) / α)`
  with `C > 0` depending only on `(n, α, Cγ)`.
- `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_bounds_uniform`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`:
  two-sided `r`-neighborhood MDP bounds for `(α, β)`-bi-Hölder curves.
- `Papers.arxiv_2309_08055.exists_paramMdpInfimum_cthickening_bounds_uniform`,
  `Papers.arxiv_2309_08055.exists_paramMdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`:
  two-sided parameterized MDP bounds for `Λ̂(B(γ([0, 1]), r), r)`.
- `Papers.arxiv_2309_08055.exists_mdpInfimum_bounds_of_isBiHolderCurveWith`,
  `Papers.arxiv_2309_08055.exists_paramMdpInfimum_bounds_of_isBiHolderCurveWith`:
  analogous un-thickened two-sided bounds for `Λ(γ([0, 1]), r)` and `Λ̂(γ([0, 1]), r)`.
- `Papers.arxiv_2309_08055.planarSqrtArc`,
  `Papers.arxiv_2309_08055.isBiHolderCurveWith_planarSqrtArc`: concrete non-degenerate planar
  `(1 / 2, 1)`-bi-Hölder curve in `ℝ²` instantiating the main bounds under standard Lean axioms.

## Source correspondence

Formalizes Section 3.3 from `arXiv:2309.08055`
(`AsymptoticsPaper.tex`):
- Theorem `\label{thm: general case}` (lines 373–380 and 704–711):
  `exists_mdpInfimum_cthickening_bounds_uniform`,
  `exists_mdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`.
- Corollary `\label{cor: general case}` (lines 721–728):
  `exists_paramMdpInfimum_cthickening_bounds_uniform`,
  `exists_paramMdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`.
- Lemma `\label{lem: lower bound}` (lines 747–788):
  `biHolderSubintervalRescale`, `IsBiHolderCurveWith.biHolderSubintervalRescale`,
  `IsBiHolderCurveWith.inv_le_diam_biHolderSubintervalRescale`,
  `exists_mdpInfimum_cthickening_ge_uniform`,
  `exists_mdpInfimum_cthickening_ge_of_isBiHolderCurveWith`.
- Lemma `\label{lem: upper bound}` (lines 791–814):
  `exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith`,
  `exists_mdpInfimum_cthickening_le_of_isHolderCurveWith`,
  `exists_mdpInfimum_cthickening_le_of_isBiHolderCurveWith`.
- Remark `\label{rem:general case B(E,r) to E}` (lines 820–823):
  `exists_mdpInfimum_ge_uniform`, `exists_mdpInfimum_bounds_of_isBiHolderCurveWith`,
  `exists_paramMdpInfimum_bounds_of_isBiHolderCurveWith`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08055

open Set Metric MeasureTheory MeasureTheory.Measure Bornology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Affine subinterval rescaling of `(α, β)`-bi-Hölder curves -/

/-- Affine rescaling `s ↦ (b - a) ^ (-β) • γ(a + (b - a) * s)` of a curve `γ : ℝ → ℝⁿ` from a
subinterval `[a, b]` onto `[0, 1]` normalized at scale `(b - a) ^ β`. -/
noncomputable def biHolderSubintervalRescale {n : ℕ} (β a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (b - a) ^ (-β) • γ (a + (b - a) * s)

/-- Definitional unfolding of `biHolderSubintervalRescale`. -/
theorem biHolderSubintervalRescale_def {n : ℕ} (β a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    biHolderSubintervalRescale β a b γ =
      fun s ↦ (b - a) ^ (-β) • γ (a + (b - a) * s) := by
  rfl

@[simp, grind =]
theorem biHolderSubintervalRescale_apply {n : ℕ} (β a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    biHolderSubintervalRescale β a b γ s = (b - a) ^ (-β) • γ (a + (b - a) * s) := by
  rfl

namespace IsBiHolderCurveWith

/-- Rescaling an `(α, β)`-bi-Hölder curve `γ` on `[a, b] ⊆ [0, 1]` (`a < b`) by `(b - a) ^ (-β)`
preserves the lower `β`-Hölder constant `Cγ⁻¹` on `[0, 1]`. -/
theorem le_dist_biHolderSubintervalRescale {n : ℕ} {α β Cγ a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Cγ⁻¹ * |s - t| ^ β ≤
      dist (biHolderSubintervalRescale β a b γ s) (biHolderSubintervalRescale β a b γ t) := by
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hs' : a + (b - a) * s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have ht' : a + (b - a) * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hlow := hγ.le_dist hs' ht'
  have hdiff : |(a + (b - a) * s) - (a + (b - a) * t)| = (b - a) * |s - t| := by
    rw [show (a + (b - a) * s) - (a + (b - a) * t) = (b - a) * (s - t) by ring,
      abs_mul, abs_of_pos hδ]
  rw [hdiff, Real.mul_rpow hδ.le (abs_nonneg _)] at hlow
  have hscale_pos : 0 < (b - a) ^ (-β) := Real.rpow_pos_of_pos hδ (-β)
  have hdist_scale :
      dist (biHolderSubintervalRescale β a b γ s) (biHolderSubintervalRescale β a b γ t) =
        (b - a) ^ (-β) * dist (γ (a + (b - a) * s)) (γ (a + (b - a) * t)) := by
    rw [biHolderSubintervalRescale_apply, biHolderSubintervalRescale_apply, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hscale_pos.le, ← dist_eq_norm]
  have hcancel : (b - a) ^ (-β) * (b - a) ^ β = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  rw [hdist_scale]
  calc
    Cγ⁻¹ * |s - t| ^ β = (b - a) ^ (-β) * (Cγ⁻¹ * ((b - a) ^ β * |s - t| ^ β)) := by
      rw [← mul_assoc, ← mul_assoc, mul_comm ((b - a) ^ (-β)) Cγ⁻¹, mul_assoc Cγ⁻¹, hcancel,
        mul_one]
    _ ≤ (b - a) ^ (-β) * dist (γ (a + (b - a) * s)) (γ (a + (b - a) * t)) :=
      mul_le_mul_of_nonneg_left hlow hscale_pos.le

/-- Rescaling an `(α, β)`-bi-Hölder curve `γ` on `[a, b] ⊆ [0, 1]` (`a < b`) yields an
`(α, β)`-bi-Hölder curve on `[0, 1]` with constant `Cγ * (b - a) ^ (α - β)`. -/
theorem biHolderSubintervalRescale {n : ℕ} {α β Cγ a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsBiHolderCurveWith α β (Cγ * (b - a) ^ (α - β))
      (Papers.arxiv_2309_08055.biHolderSubintervalRescale β a b γ) := by
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hδ1 : b - a ≤ 1 := by linarith
  have hpow_ge : 1 ≤ (b - a) ^ (α - β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (sub_nonpos.mpr hγ.alpha_le_beta)
  have hC' : 1 ≤ Cγ * (b - a) ^ (α - β) :=
    one_le_mul_of_one_le_of_one_le hγ.one_le_const hpow_ge
  rw [isBiHolderCurveWith_iff]
  refine ⟨hγ.alpha_pos, hγ.alpha_le_beta, hC', fun s hs t ht ↦ ⟨?_, ?_⟩⟩
  · have hinv_le : (Cγ * (b - a) ^ (α - β))⁻¹ ≤ Cγ⁻¹ :=
      inv_anti₀ hγ.const_pos (le_mul_of_one_le_right hγ.const_pos.le hpow_ge)
    exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans
      (hγ.le_dist_biHolderSubintervalRescale ha hab hb hs ht)
  · have hs' : a + (b - a) * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have ht' : a + (b - a) * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hup := hγ.dist_le hs' ht'
    have hdiff : |(a + (b - a) * s) - (a + (b - a) * t)| = (b - a) * |s - t| := by
      rw [show (a + (b - a) * s) - (a + (b - a) * t) = (b - a) * (s - t) by ring,
        abs_mul, abs_of_pos hδ]
    rw [hdiff, Real.mul_rpow hδ.le (abs_nonneg _)] at hup
    have hscale_pos : 0 < (b - a) ^ (-β) := Real.rpow_pos_of_pos hδ (-β)
    rw [biHolderSubintervalRescale_apply, biHolderSubintervalRescale_apply, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hscale_pos.le, ← dist_eq_norm]
    calc
      (b - a) ^ (-β) * dist (γ (a + (b - a) * s)) (γ (a + (b - a) * t))
        ≤ (b - a) ^ (-β) * (Cγ * ((b - a) ^ α * |s - t| ^ α)) :=
          mul_le_mul_of_nonneg_left hup hscale_pos.le
      _ = Cγ * ((b - a) ^ (-β) * (b - a) ^ α) * |s - t| ^ α := by ring
      _ = Cγ * (b - a) ^ (α - β) * |s - t| ^ α := by
          rw [← Real.rpow_add hδ, show -β + α = α - β by ring]

/-- For a homogeneous `α`-bi-Hölder curve (`β = α`), subinterval rescaling preserves the exact
bi-Hölder constant `Cγ`. -/
theorem biHolderSubintervalRescale_self {n : ℕ} {α Cγ a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α α Cγ γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsBiHolderCurveWith α α Cγ
      (Papers.arxiv_2309_08055.biHolderSubintervalRescale α a b γ) := by
  simpa [sub_self, Real.rpow_zero] using hγ.biHolderSubintervalRescale ha hab hb

/-- The rescaled subinterval curve `biHolderSubintervalRescale β a b γ` has image diameter at least
`Cγ⁻¹` on `[0, 1]`. -/
theorem inv_le_diam_biHolderSubintervalRescale {n : ℕ} {α β Cγ a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Cγ⁻¹ ≤ Metric.diam (Papers.arxiv_2309_08055.biHolderSubintervalRescale β a b γ ''
      Set.Icc 0 1) := by
  let γ₀ := Papers.arxiv_2309_08055.biHolderSubintervalRescale β a b γ
  have hcomp : IsCompact (γ₀ '' Set.Icc 0 1) :=
    (hγ.biHolderSubintervalRescale ha hab hb).isHolderCurveWith.isCompact_image
  have h01 := hγ.le_dist_biHolderSubintervalRescale ha hab hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : Cγ⁻¹ ≤ dist (γ₀ 0) (γ₀ 1) := by simpa [γ₀] using h01
  exact h1.trans (dist_le_diam_of_mem hcomp.isBounded
    (mem_image_of_mem γ₀ (left_mem_Icc.mpr zero_le_one))
    (mem_image_of_mem γ₀ (right_mem_Icc.mpr zero_le_one)))

/-- For any positive radius `0 < r'`, the neighborhood MDP infimum of the rescaled subinterval
curve `biHolderSubintervalRescale β a b γ` is bounded below by `Cγ⁻¹`. -/
theorem inv_le_mdpInfimum_cthickening_biHolderSubintervalRescale {n : ℕ} {α β Cγ a b r' : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hr' : 0 < r') :
    Cγ⁻¹ ≤ mdpInfimum
      (Metric.cthickening r'
        (Papers.arxiv_2309_08055.biHolderSubintervalRescale β a b γ '' Set.Icc 0 1)) r' := by
  have hcomp := (hγ.biHolderSubintervalRescale ha hab hb).isHolderCurveWith.isCompact_image
  exact (hγ.inv_le_diam_biHolderSubintervalRescale ha hab hb).trans
    (diam_le_mdpInfimum_cthickening hcomp hr')

end IsBiHolderCurveWith

/-! ### Small-radius lower bound for `(α, β)`-bi-Hölder curves -/

private theorem ofReal_half_le_hausdorffMeasure_inter_cthickening {n : ℕ}
    {Γ A : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ) (hA : A.Nonempty)
    {r : ℝ} (hr : 0 < r) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ Γ) (hx₁_inf : Metric.infDist x₁ A ≤ r)
    (hx₂ : x₂ ∈ Γ) (hx₂_not : x₂ ∉ Metric.cthickening (3 / 2 * r) A) :
    ENNReal.ofReal (r / 2) ≤ μH[1] (Γ ∩ Metric.cthickening (3 / 2 * r) A) := by
  have hx₂_inf : 3 / 2 * r < Metric.infDist x₂ A := by
    by_contra! hle
    apply hx₂_not
    rw [cthickening_eq_setOf_infDist_le hA (by positivity)]
    exact hle
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Metric.infDist z A
  have hf_lip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt A
  have hIcc_sub : Set.Icc (f x₁) (f x₂) ⊆ f '' Γ :=
    (hΓ.isPreconnected.image f hf_lip.continuous.continuousOn).Icc_subset
      (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂)
  have hIoo_sub : Set.Ioo r (3 / 2 * r) ⊆ f '' (Γ ∩ Metric.cthickening (3 / 2 * r) A) := by
    intro v hv
    have hv_mem : v ∈ Set.Icc (f x₁) (f x₂) := ⟨hx₁_inf.trans hv.1.le, hv.2.le.trans hx₂_inf.le⟩
    rcases hIcc_sub hv_mem with ⟨z, hzΓ, rfl⟩
    have hz_cth : z ∈ Metric.cthickening (3 / 2 * r) A := by
      rw [cthickening_eq_setOf_infDist_le hA (by positivity)]
      exact hv.2.le
    exact ⟨z, ⟨hzΓ, hz_cth⟩, rfl⟩
  calc
    ENNReal.ofReal (r / 2) = ENNReal.ofReal (3 / 2 * r - r) := by ring_nf
    _ = volume (Set.Ioo r (3 / 2 * r)) := Real.volume_Ioo.symm
    _ = μH[1] (Set.Ioo r (3 / 2 * r)) := hausdorffMeasure_real.symm ▸ rfl
    _ ≤ μH[1] (f '' (Γ ∩ Metric.cthickening (3 / 2 * r) A)) := measure_mono hIoo_sub
    _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Γ ∩ Metric.cthickening (3 / 2 * r) A) :=
        hf_lip.hausdorffMeasure_image_le zero_le_one _
    _ = μH[1] (Γ ∩ Metric.cthickening (3 / 2 * r) A) := by simp

/-- Uniform small-radius un-thickened lower bound: given `0 < α ≤ β` and `1 ≤ Cγ`, there exist
`C > 0` and `r₀ > 0` (depending only on `β` and `Cγ`) such that every `(α, β)`-bi-Hölder curve `γ`
with constant `Cγ` satisfies `C * r ^ ((β - 1) / β) ≤ mdpInfimum (γ '' Set.Icc 0 1) r` for all
`0 < r < r₀`. -/
theorem exists_mdpInfimum_ge_uniform {n : ℕ} {α β Cγ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsBiHolderCurveWith α β Cγ γ → ∀ r, 0 < r → r < r₀ →
        C * r ^ ((β - 1) / β) ≤ mdpInfimum (γ '' Set.Icc 0 1) r := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hCpos : 0 < Cγ := zero_lt_one.trans_le hC
  let K₀ : ℕ := max 1 ⌈(4 : ℝ) ^ (1 / β)⌉₊
  have hK₀_cast_pos : (0 : ℝ) < (K₀ : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left 1 _))
  have hK₀_pow : 4 ≤ (K₀ : ℝ) ^ β := by
    have hceil : (4 : ℝ) ^ (1 / β) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    calc
      (4 : ℝ) = ((4 : ℝ) ^ (1 / β)) ^ β := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ (K₀ : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hceil hβ.le
  let m : ℕ := 3 * K₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
  let C : ℝ := (4 * (m : ℝ))⁻¹ * Cγ ^ (-1 / β)
  let r₀ : ℝ := min 1 (Cγ⁻¹ * (2 * (m : ℝ)) ^ (-β))
  refine ⟨C, by positivity, r₀, lt_min zero_lt_one (by positivity), fun γ hγ r hr hrr₀ ↦ ?_⟩
  rw [le_mdpInfimum_iff_of_isBounded hγ.isHolderCurveWith.isCompact_image.isBounded hr]
  intro Γ hΓ hcov
  have hr_bound : r < Cγ⁻¹ * (2 * (m : ℝ)) ^ (-β) := hrr₀.trans_le (min_le_right _ _)
  have hCr_pos : 0 < Cγ * r := mul_pos hCpos hr
  let Δ : ℝ := (Cγ * r) ^ (1 / β)
  let S : ℝ := Δ⁻¹
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hCr_pos _
  have hS_pos : 0 < S := inv_pos.mpr hΔ_pos
  have hΔ_pow : Δ ^ β = Cγ * r := by
    dsimp [Δ]; rw [← Real.rpow_mul hCr_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hS_eq : S = Cγ ^ (-1 / β) * r ^ (-1 / β) := by
    dsimp [S, Δ]
    rw [← Real.rpow_neg hCr_pos.le, show -(1 / β) = -1 / β by ring,
      Real.mul_rpow hCpos.le hr.le]
  have h2_lt_div : 2 < S / (m : ℝ) := by
    have hCr_lt : Cγ * r < (2 * (m : ℝ)) ^ (-β) :=
      (mul_lt_mul_of_pos_left hr_bound hCpos).trans_eq (mul_inv_cancel_left₀ hCpos.ne' _)
    have hΔ_lt : Δ < (2 * (m : ℝ))⁻¹ := by
      calc
        Δ < ((2 * (m : ℝ)) ^ (-β)) ^ (1 / β) :=
          Real.rpow_lt_rpow hCr_pos.le hCr_lt (one_div_pos.mpr hβ)
        _ = (2 * (m : ℝ))⁻¹ := by
          rw [← Real.rpow_mul (by positivity), neg_mul, mul_one_div_cancel hβ.ne',
            Real.rpow_neg_one]
    exact (lt_div_iff₀ hm_pos).mpr ((lt_inv_comm₀ hΔ_pos (by positivity)).mp hΔ_lt)
  let M : ℕ := ⌊S / (m : ℝ)⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor (by norm_num; exact h2_lt_div.le)
  have hMm_le_S : (M : ℝ) * (m : ℝ) ≤ S :=
    (le_div_iff₀ hm_pos).mp (Nat.floor_le (div_nonneg hS_pos.le hm_pos.le))
  have hS_le_M : (S / (m : ℝ)) / 2 ≤ (M : ℝ) := by
    have hfl : S / (m : ℝ) - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith
  let c : Fin M → ℝ := fun l ↦ (((3 * l.1 + 1) * K₀ : ℕ) : ℝ) * Δ
  let d : Fin M → ℝ := fun l ↦ (((3 * l.1 + 2) * K₀ : ℕ) : ℝ) * Δ
  have hcd : ∀ l : Fin M, c l ≤ d l := fun l ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right K₀ (by omega))) hΔ_pos.le
  have hd_le_one : ∀ l : Fin M, d l ≤ 1 := fun l ↦ by
    have hnat : (3 * l.1 + 2) * K₀ ≤ M * m := by
      have hl1 : 3 * l.1 + 2 ≤ 3 * M := by omega
      dsimp [m]
      exact (Nat.mul_le_mul_right K₀ hl1).trans_eq (by ring)
    have hreal : (((3 * l.1 + 2) * K₀ : ℕ) : ℝ) ≤ S :=
      ((Nat.cast_le.mpr hnat).trans_eq (by push_cast; rfl)).trans hMm_le_S
    exact (mul_le_mul_of_nonneg_right hreal hΔ_pos.le).trans_eq (inv_mul_cancel₀ hΔ_pos.ne')
  have hJ_sub : ∀ l : Fin M, Set.Icc (c l) (d l) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun l x hx ↦ ⟨le_trans (by positivity) hx.1, hx.2.trans (hd_le_one l)⟩
  let core : Fin M → Set (EuclideanSpace ℝ (Fin n)) := fun l ↦ γ '' Set.Icc (c l) (d l)
  have hcore_ne : ∀ l : Fin M, (core l).Nonempty :=
    fun l ↦ ⟨γ (c l), mem_image_of_mem γ ⟨le_rfl, hcd l⟩⟩
  have hcore_comp : ∀ l : Fin M, IsCompact (core l) :=
    fun l ↦ isCompact_Icc.image_of_continuousOn
      (hγ.isHolderCurveWith.continuousOn.mono (hJ_sub l))
  have hsep : ∀ {l₁ l₂ : Fin M}, l₁ ≠ l₂ → ∀ y₁ ∈ core l₁, ∀ y₂ ∈ core l₂,
      4 * r ≤ dist y₁ y₂ := by
    have hlt_sep : ∀ {l₁ l₂ : Fin M}, l₁.1 < l₂.1 → ∀ y₁ ∈ core l₁, ∀ y₂ ∈ core l₂,
        4 * r ≤ dist y₁ y₂ := by
      rintro l₁ l₂ hlt _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have hgap_nat : (3 * l₁.1 + 2) * K₀ + K₀ ≤ (3 * l₂.1 + 1) * K₀ := by
        have hidx : 3 * l₁.1 + 3 ≤ 3 * l₂.1 + 1 := by omega
        nlinarith
      have hgap : (K₀ : ℝ) * Δ ≤ c l₂ - d l₁ := by
        have hcast : (((3 * l₁.1 + 2) * K₀ : ℕ) : ℝ) + (K₀ : ℝ) ≤
            (((3 * l₂.1 + 1) * K₀ : ℕ) : ℝ) := by exact_mod_cast hgap_nat
        dsimp [c, d]; nlinarith
      have hdiff_ge : (K₀ : ℝ) * Δ ≤ |s₁ - s₂| := by
        have h1 : (K₀ : ℝ) * Δ ≤ s₂ - s₁ := by linarith [hs₁.2, hs₂.1]
        rwa [abs_sub_comm, abs_of_nonneg (le_trans (by positivity) h1)]
      calc
        4 * r ≤ (K₀ : ℝ) ^ β * r := mul_le_mul_of_nonneg_right hK₀_pow hr.le
        _ = Cγ⁻¹ * ((K₀ : ℝ) * Δ) ^ β := by
            rw [Real.mul_rpow hK₀_cast_pos.le hΔ_pos.le, hΔ_pow]; field_simp [hCpos.ne']
        _ ≤ Cγ⁻¹ * |s₁ - s₂| ^ β := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hdiff_ge hβ.le) (inv_nonneg.mpr hCpos.le)
        _ ≤ dist (γ s₁) (γ s₂) := hγ.le_dist (hJ_sub l₁ hs₁) (hJ_sub l₂ hs₂)
    intro l₁ l₂ hne y₁ hy₁ y₂ hy₂
    rcases lt_trichotomy l₁.1 l₂.1 with hlt | heq | hgt
    · exact hlt_sep hlt y₁ hy₁ y₂ hy₂
    · exact (hne (Fin.ext heq)).elim
    · exact dist_comm y₁ y₂ ▸ hlt_sep hgt y₂ hy₂ y₁ hy₁
  let B : Fin M → Set (EuclideanSpace ℝ (Fin n)) :=
    fun l ↦ Γ ∩ Metric.cthickening (3 / 2 * r) (core l)
  have hB_meas : ∀ l : Fin M, MeasurableSet (B l) :=
    fun l ↦ (hΓ.isClosed.inter isClosed_cthickening).measurableSet
  have hB_disj : ∀ ⦃l₁ l₂ : Fin M⦄, l₁ ≠ l₂ → Disjoint (B l₁) (B l₂) := by
    intro l₁ l₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hz₁' : z ∈ {w | ∃ y ∈ core l₁, dist w y ≤ 3 / 2 * r} :=
      cthickening_eq_setOf_exists_dist_le (hcore_comp l₁) (r := 3 / 2 * r) (by positivity) ▸ hz₁.2
    have hz₂' : z ∈ {w | ∃ y ∈ core l₂, dist w y ≤ 3 / 2 * r} :=
      cthickening_eq_setOf_exists_dist_le (hcore_comp l₂) (r := 3 / 2 * r) (by positivity) ▸ hz₂.2
    rcases hz₁' with ⟨y₁, hy₁, hzy₁⟩
    rcases hz₂' with ⟨y₂, hy₂, hzy₂⟩
    linarith [hsep hne y₁ hy₁ y₂ hy₂, dist_triangle y₁ z y₂, dist_comm y₁ z]
  have hx_near : ∀ l : Fin M, ∃ x ∈ B l, Metric.infDist x (core l) ≤ r := fun l ↦ by
    have hmem_cth : γ (c l) ∈ {w | ∃ x ∈ Γ, dist w x ≤ r} :=
      cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr.le ▸
        hcov (mem_image_of_mem γ (hJ_sub l ⟨le_rfl, hcd l⟩))
    rcases hmem_cth with ⟨x, hxΓ, hdist⟩
    have hc_core : γ (c l) ∈ core l := mem_image_of_mem γ ⟨le_rfl, hcd l⟩
    have hinf : Metric.infDist x (core l) ≤ r :=
      (infDist_le_dist_of_mem hc_core).trans (dist_comm x (γ (c l)) ▸ hdist)
    have hx_cth : x ∈ Metric.cthickening (3 / 2 * r) (core l) := by
      rw [cthickening_eq_setOf_infDist_le (hcore_ne l) (by positivity)]
      exact hinf.trans (by linarith)
    exact ⟨x, ⟨hxΓ, hx_cth⟩, hinf⟩
  have hB_lower : ∀ l : Fin M, ENNReal.ofReal (r / 2) ≤ μH[1] (B l) := fun l ↦ by
    let l' : Fin M := if l.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hl_ne : l' ≠ l := by
      by_cases h0 : l.1 = 0
      · intro heq; have hval := congrArg Fin.val heq; simp [l', h0] at hval
      · intro heq; have hval := congrArg Fin.val heq; simp [l', h0] at hval; exact h0 hval.symm
    obtain ⟨x₁, hx₁B, hx₁_inf⟩ := hx_near l
    obtain ⟨x₂, hx₂B, -⟩ := hx_near l'
    have hx₂_not : x₂ ∉ Metric.cthickening (3 / 2 * r) (core l) :=
      fun hmem ↦ Disjoint.notMem_of_mem_left (hB_disj hl_ne) hx₂B ⟨hx₂B.1, hmem⟩
    exact ofReal_half_le_hausdorffMeasure_inter_cthickening hΓ (hcore_ne l) hr hx₁B.1 hx₁_inf
      hx₂B.1 hx₂_not
  have hsum_meas : ENNReal.ofReal ((M : ℝ) * (r / 2)) ≤ μH[1] Γ := by
    have hdisj_fin : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint B :=
      fun i _ j _ hij ↦ hB_disj hij
    calc
      ENNReal.ofReal ((M : ℝ) * (r / 2))
        = (M : ℝ≥0∞) * ENNReal.ofReal (r / 2) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin M)), ENNReal.ofReal (r / 2) := by simp
      _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin M)), μH[1] (B l) :=
          Finset.sum_le_sum fun l _ ↦ hB_lower l
      _ = μH[1] (⋃ l ∈ (Finset.univ : Finset (Fin M)), B l) :=
          (measure_biUnion_finset hdisj_fin fun l _ ↦ hB_meas l).symm
      _ ≤ μH[1] Γ := measure_mono (iUnion₂_subset fun l _ ↦ inter_subset_left)
  have hMr_le : (M : ℝ) * (r / 2) ≤ (μH[1] Γ).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hΓ.hausdorffMeasure_ne_top]
    exact hsum_meas
  have hr_exp : r ^ (-1 / β) * r = r ^ ((β - 1) / β) := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    field_simp [hβ.ne']
    ring
  calc
    C * r ^ ((β - 1) / β)
      = (4 * (m : ℝ))⁻¹ * Cγ ^ (-1 / β) * (r ^ (-1 / β) * r) := by rw [hr_exp]
    _ = ((S / (m : ℝ)) / 2) * (r / 2) := by
        rw [hS_eq]
        ring
    _ ≤ (M : ℝ) * (r / 2) := mul_le_mul_of_nonneg_right hS_le_M (by positivity)
    _ ≤ (μH[1] Γ).toReal := hMr_le

/-- Uniform small-radius neighborhood-MDP lower bound: given `0 < α ≤ β` and `1 ≤ Cγ`, there exist
`C > 0` and `r₀ > 0` (depending only on `β` and `Cγ`) such that every `(α, β)`-bi-Hölder curve `γ`
with constant `Cγ` satisfies
`C * r ^ ((β - 1) / β) ≤ mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r`
for `0 < r < r₀`. -/
theorem exists_mdpInfimum_cthickening_ge_uniform {n : ℕ} {α β Cγ : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsBiHolderCurveWith α β Cγ γ → ∀ r, 0 < r → r < r₀ →
        C * r ^ ((β - 1) / β) ≤ mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r := by
  obtain ⟨C, hCpos, r₀, hr₀, hlow⟩ := exists_mdpInfimum_ge_uniform (n := n) hα hαβ hC
  refine ⟨C, hCpos, r₀, hr₀, fun γ hγ r hr hrr₀ ↦ ?_⟩
  exact (hlow γ hγ r hr hrr₀).trans
    (mdpInfimum_mono_set (self_subset_cthickening _)
      hγ.isHolderCurveWith.isCompact_image.isBounded.cthickening hr)

/-- Small-radius lower bound for `Λ(B(γ([0, 1]), r), r)` on an `(α, β)`-bi-Hölder curve `γ`. -/
theorem exists_mdpInfimum_cthickening_ge_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C * r ^ ((β - 1) / β) ≤ mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r := by
  obtain ⟨C, hCpos, r₀, hr₀, hlow⟩ :=
    exists_mdpInfimum_cthickening_ge_uniform (n := n) hγ.alpha_pos hγ.alpha_le_beta hγ.one_le_const
  exact ⟨C, hCpos, r₀, hr₀, hlow γ hγ⟩

/-! ### Explicit Lipschitz circle-and-segment chain and upper bounds -/

private theorem eq_smul_single_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp

private theorem dist_fin_one_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  have he₀ : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  conv_lhs => rw [eq_smul_single_fin_one x, eq_smul_single_fin_one y]
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one]

private theorem exists_lipschitzCurve_cthickening_cover_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {α Cγ : ℝ} (hα : 0 < α) (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), IsHolderCurveWith α Cγ γ →
      ∀ r, 0 < r → r < 1 →
        ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsLipschitzCurve φ ∧
          Metric.cthickening r (γ '' Set.Icc 0 1) ⊆ Metric.cthickening r (φ '' Set.Icc 0 1) ∧
          curveLength φ ≤ C * r ^ ((α - 1) / α) := by
  have hCpos : 0 < Cγ := zero_lt_one.trans_le hC
  let N : ℕ := orthogonalSphereNetSize n hn
  have hN1 : 1 ≤ N := one_le_orthogonalSphereNetSize n hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let C : ℝ := 5 * (10 * Cγ) ^ (1 / α) * (N : ℝ) * Real.pi
  refine ⟨C, by positivity, fun γ hγ r hr hr1 ↦ ?_⟩
  let X : ℝ := (10 * Cγ) ^ (1 / α) * (2 : ℝ) ^ appropriateScale α r
  have hX_ge_one : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by positivity))
      (Real.one_lt_rpow one_lt_two (appropriateScale_pos hα hr hr1)).le
  have hX_pos : 0 < X := zero_lt_one.trans_le hX_ge_one
  have hX_pow : X ^ α = 10 * Cγ * r⁻¹ := by
    have hX_eq : X = (10 * Cγ * r⁻¹) ^ (1 / α) := by
      dsimp [X]
      rw [rpow_two_appropriateScale hα hr, show -1 / α = -(1 / α) by ring,
        Real.rpow_neg hr.le, ← Real.inv_rpow hr.le,
        ← Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le)]
    rw [hX_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  let M : ℕ := ⌈X⌉₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hX_pos)
  have hX_le_M : X ≤ (M : ℝ) := Nat.le_ceil X
  have hM_le_2X : (M : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX_pos.le]
  let t : ℕ → ℝ := fun i ↦ (i : ℝ) / (M : ℝ)
  have ht_mem : ∀ {i : ℕ}, i ≤ M → t i ∈ Set.Icc (0 : ℝ) 1 := fun {i} hi ↦
    ⟨div_nonneg (Nat.cast_nonneg i) hM_pos.le, (div_le_one hM_pos).mpr (Nat.cast_le.mpr hi)⟩
  have hstep_holder : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |u - v| ≤ (M : ℝ)⁻¹ → dist (γ u) (γ v) ≤ r / 10 := by
    intro u v hu hv huv
    have hpow_le : |u - v| ^ α ≤ (X⁻¹) ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) (huv.trans (inv_anti₀ hX_pos hX_le_M)) hα.le
    calc
      dist (γ u) (γ v) ≤ Cγ * |u - v| ^ α := hγ.dist_le hu hv
      _ ≤ Cγ * (X⁻¹) ^ α := mul_le_mul_of_nonneg_left hpow_le hCpos.le
      _ = r / 10 := by rw [Real.inv_rpow hX_pos.le, hX_pow]; field_simp [hCpos.ne', hr.ne']
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ γ (t i) + (r / 2) • e₀
  have hp_dist : ∀ {i : ℕ}, i < M → dist (p i) (p (i + 1)) ≤ r / 10 := fun {i} hi ↦ by
    have hdiff_t : |t i - t (i + 1)| = (M : ℝ)⁻¹ := by
      have h1 : t i - t (i + 1) = -((M : ℝ)⁻¹) := by dsimp [t]; push_cast; ring
      rw [h1, abs_neg, abs_of_pos (inv_pos.mpr hM_pos)]
    have hp_eq : dist (p i) (p (i + 1)) = dist (γ (t i)) (γ (t (i + 1))) := by
      simp [p, dist_eq_norm]
    exact hp_eq ▸ hstep_holder (ht_mem hi.le) (ht_mem (Nat.succ_le_of_lt hi)) hdiff_t.le
  let Kpiece : ℝ≥0 := ((N : ℝ) * Real.pi * r).toNNReal
  let piece : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k s ↦
    if k % 2 = 0 then sphereCircleClusterParam n hn (γ (t (k / 2))) r s
    else p (k / 2) + s • (p (k / 2 + 1) - p (k / 2))
  have hpiece_lip : ∀ k ≤ 2 * M, LipschitzOnWith Kpiece (piece k) (Set.Icc 0 1) := by
    intro k hk
    by_cases hpar : k % 2 = 0
    · have hcongr : piece k = sphereCircleClusterParam n hn (γ (t (k / 2))) r := by
        ext s; simp [piece, hpar]
      exact hcongr ▸ lipschitzOnWith_sphereCircleClusterParam n hn (γ (t (k / 2))) hr.le
    · have hk_div : k / 2 < M := by omega
      refine LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_
      have h1 : piece k s₁ = p (k / 2) + s₁ • (p (k / 2 + 1) - p (k / 2)) := by simp [piece, hpar]
      have h2 : piece k s₂ = p (k / 2) + s₂ • (p (k / 2 + 1) - p (k / 2)) := by simp [piece, hpar]
      rw [h1, h2]
      have hdiff : (p (k / 2) + s₁ • (p (k / 2 + 1) - p (k / 2))) -
          (p (k / 2) + s₂ • (p (k / 2 + 1) - p (k / 2))) =
            (s₁ - s₂) • (p (k / 2 + 1) - p (k / 2)) := by rw [sub_smul]; abel
      have hNpi : r / 10 ≤ (N : ℝ) * Real.pi * r := by
        have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
        have hprod : (1 / 10 : ℝ) ≤ (N : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
        simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right hprod hr.le
      calc
        dist (p (k / 2) + s₁ • (p (k / 2 + 1) - p (k / 2)))
            (p (k / 2) + s₂ • (p (k / 2 + 1) - p (k / 2)))
          = |s₁ - s₂| * dist (p (k / 2)) (p (k / 2 + 1)) := by
              rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
        _ ≤ |s₁ - s₂| * ((N : ℝ) * Real.pi * r) :=
            mul_le_mul_of_nonneg_left ((hp_dist hk_div).trans hNpi) (abs_nonneg _)
        _ = (Kpiece : ℝ) * dist s₁ s₂ := by
            rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, mul_comm]
  have hpiece_join : ∀ k < 2 * M, piece k 1 = piece (k + 1) 0 := by
    intro k _
    by_cases hpar : k % 2 = 0
    · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp [piece, hpar, hpar1, hdiv, p, e₀]
    · have hpar1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [piece, hpar, hpar1, hdiv, ↓reduceIte, one_smul,
        sphereCircleClusterParam_zero, p, e₀]
      abel
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := concatUnitChain piece (2 * M)
  have hφ_lip := lipschitzOnWith_concatUnitChain hpiece_lip hpiece_join
  have hφ_img := image_concatUnitChain_Icc hpiece_join
  have hcov :
      Metric.cthickening r (γ '' Set.Icc 0 1) ⊆ Metric.cthickening r (φ '' Set.Icc 0 1) := by
    intro z hz
    have hz' : z ∈ {w | ∃ y ∈ γ '' Set.Icc 0 1, dist w y ≤ r} :=
      cthickening_eq_setOf_exists_dist_le hγ.isCompact_image hr.le ▸ hz
    rcases hz' with ⟨_, ⟨yt, hyt, rfl⟩, hzy⟩
    let i₀ : ℕ := ⌊yt * (M : ℝ)⌋₊
    have hi₀_le : i₀ ≤ M :=
      Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hyt.2 hM_pos.le).trans_eq (one_mul _))
    have hyt_diff : |yt - t i₀| ≤ (M : ℝ)⁻¹ := by
      have hge : t i₀ ≤ yt := (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg hyt.1 hM_pos.le))
      have hle : yt - t i₀ ≤ (M : ℝ)⁻¹ := by
        rw [show (M : ℝ)⁻¹ = 1 / (M : ℝ) by ring]; dsimp [t]
        rw [le_div_iff₀ hM_pos, sub_mul, div_mul_cancel₀ _ hM_pos.ne']
        linarith [Nat.lt_floor_add_one (yt * (M : ℝ))]
      rwa [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hz_ball : z ∈ Metric.closedBall (γ (t i₀)) (11 / 10 * r) := by
      rw [mem_closedBall]
      linarith [dist_triangle z (γ yt) (γ (t i₀)), hstep_holder hyt (ht_mem hi₀_le) hyt_diff]
    rcases mem_iUnion.mp
        (closedBall_subset_iUnion_cthickening_planarCircleFamily hn (γ (t i₀)) hr hz_ball) with
      ⟨j, hj⟩
    have hcircle_sub : planarCircleFamily n hn (γ (t i₀)) r j ⊆ φ '' Set.Icc (0 : ℝ) 1 := by
      have heven : (2 * i₀) % 2 = 0 := by omega
      have hdiv : (2 * i₀) / 2 = i₀ := by omega
      have hpiece_eq : piece (2 * i₀) = sphereCircleClusterParam n hn (γ (t i₀)) r := by
        ext s; simp [piece, heven, hdiv]
      intro w hw
      have hw_cl : w ∈ piece (2 * i₀) '' Set.Icc (0 : ℝ) 1 := by
        rw [hpiece_eq, image_sphereCircleClusterParam_Icc]
        exact mem_iUnion.mpr ⟨j, hw⟩
      change w ∈ concatUnitChain piece (2 * M) '' Set.Icc (0 : ℝ) 1
      rw [hφ_img]
      exact mem_iUnion₂.mpr ⟨2 * i₀, by omega, hw_cl⟩
    exact cthickening_subset_of_subset r hcircle_sub hj
  have hlen : curveLength φ ≤ C * r ^ ((α - 1) / α) := by
    have h5X : ((2 * M : ℕ) : ℝ) + 1 ≤ 5 * X := by push_cast; linarith
    have hXr : X * r = (10 * Cγ) ^ (1 / α) * r ^ ((α - 1) / α) := by
      dsimp [X]
      rw [rpow_two_appropriateScale hα hr, mul_assoc, ← Real.rpow_add_one hr.ne']
      congr 2; field_simp [hα.ne']; ring
    calc
      curveLength φ ≤ ((((2 * M : ℕ) : ℝ≥0) + 1) * Kpiece : ℝ≥0) :=
        curveLength_le_of_lipschitzOnWith hφ_lip
      _ = (((2 * M : ℕ) : ℝ) + 1) * ((N : ℝ) * Real.pi * r) := by
          rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
            Real.coe_toNNReal _ (by positivity)]
      _ ≤ (5 * X) * ((N : ℝ) * Real.pi * r) := mul_le_mul_of_nonneg_right h5X (by positivity)
      _ = C * r ^ ((α - 1) / α) := by
          rw [show (5 * X) * ((N : ℝ) * Real.pi * r) = 5 * (X * r) * (N : ℝ) * Real.pi by ring,
            hXr]
          dsimp [C]; ring
  exact ⟨φ, isLipschitzCurve_iff.mpr ⟨_, hφ_lip⟩, hcov, hlen⟩

/-- Uniform parameterized upper-bound construction for `α`-Hölder curves: given `n : ℕ`,
`0 < α ≤ 1`, and `1 ≤ Cγ`, there exists `C > 0` (depending only on `n`, `α`, and `Cγ`) such that
for every `α`-Hölder curve `γ : [0, 1] → ℝⁿ` with constant `Cγ` and every `0 < r < 1`, there
exists a Lipschitz curve `φ` on `[0, 1]` covering `Metric.cthickening r (γ '' Set.Icc 0 1)` within
radius `r` with `curveLength φ ≤ C * r ^ ((α - 1) / α)`. -/
theorem exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith (n : ℕ) {α Cγ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), IsHolderCurveWith α Cγ γ →
      ∀ r, 0 < r → r < 1 →
        ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsLipschitzCurve φ ∧
          Metric.cthickening r (γ '' Set.Icc 0 1) ⊆ Metric.cthickening r (φ '' Set.Icc 0 1) ∧
          curveLength φ ≤ C * r ^ ((α - 1) / α) := by
  have hCpos : 0 < Cγ := zero_lt_one.trans_le hC
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    refine ⟨1, zero_lt_one, fun γ _ r hr _ ↦ ?_⟩
    refine ⟨fun _ ↦ 0, isLipschitzCurve_const 0, ?_, ?_⟩
    · intro z _
      have hz0 : z = 0 := Subsingleton.elim z 0
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 0)) ∈
          (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 0))) '' Set.Icc 0 1 :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact mem_cthickening_of_dist_le z 0 r _ h0_mem (by simp [hz0, hr.le])
    · rw [curveLength_const]
      positivity
  · refine ⟨Cγ, hCpos, fun γ hγ r hr hr1 ↦ ?_⟩
    let I : Set (EuclideanSpace ℝ (Fin 1)) := γ '' Set.Icc 0 1
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    have hf₀_lip : LipschitzWith 1 f₀ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← dist_fin_one_eq_abs]
    have hS₀_comp : IsCompact (f₀ '' I) := hγ.isCompact_image.image hf₀_lip.continuous
    have hS₀_ne : (f₀ '' I).Nonempty :=
      ⟨f₀ (γ 0), mem_image_of_mem f₀ (mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩)⟩
    let a : ℝ := sInf (f₀ '' I)
    let b : ℝ := sSup (f₀ '' I)
    have ha_mem : a ∈ f₀ '' I := hS₀_comp.sInf_mem hS₀_ne
    have hb_mem : b ∈ f₀ '' I := hS₀_comp.sSup_mem hS₀_ne
    have hab : a ≤ b := csInf_le hS₀_comp.bddBelow hb_mem
    have hba_le : b - a ≤ Cγ := by
      rcases ha_mem with ⟨_, ⟨ta, ⟨hta0, hta1⟩, rfl⟩, hta_eq⟩
      rcases hb_mem with ⟨_, ⟨tb, ⟨htb0, htb1⟩, rfl⟩, htb_eq⟩
      have hd := hγ.dist_le ⟨htb0, htb1⟩ ⟨hta0, hta1⟩
      rw [dist_fin_one_eq_abs] at hd
      have hdiff_le : |tb - ta| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hrpow_le : |tb - ta| ^ α ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hdiff_le hα.le
      calc
        b - a = f₀ (γ tb) - f₀ (γ ta) := by rw [htb_eq, hta_eq]
        _ ≤ |f₀ (γ tb) - f₀ (γ ta)| := le_abs_self _
        _ ≤ Cγ * |tb - ta| ^ α := hd
        _ ≤ Cγ * 1 := mul_le_mul_of_nonneg_left hrpow_le hCpos.le
        _ = Cγ := mul_one Cγ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ (a + s * (b - a)) • e₀
    have hφ_lip : LipschitzOnWith (b - a).toNNReal φ (Set.Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_
      have hdiff : φ s₁ - φ s₂ = ((b - a) * (s₁ - s₂)) • e₀ := by
        dsimp [φ]
        rw [← sub_smul]
        congr 1
        ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hab), Real.coe_toNNReal _ (sub_nonneg.mpr hab), Real.dist_eq]
    have hI_sub : I ⊆ φ '' Set.Icc (0 : ℝ) 1 := by
      intro y hy
      have hya : a ≤ y 0 := csInf_le hS₀_comp.bddBelow (mem_image_of_mem f₀ hy)
      have hyb : y 0 ≤ b := le_csSup hS₀_comp.bddAbove (mem_image_of_mem f₀ hy)
      rcases hab.eq_or_lt with hab_eq | hab_lt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have hy_eq : y 0 = a := le_antisymm (hyb.trans_eq hab_eq.symm) hya
        simpa [φ, hy_eq] using (eq_smul_single_fin_one y).symm
      · have hpos : 0 < b - a := sub_pos.mpr hab_lt
        refine ⟨(y 0 - a) / (b - a),
          ⟨div_nonneg (sub_nonneg.mpr hya) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        have hval : a + (y 0 - a) / (b - a) * (b - a) = y 0 := by
          rw [div_mul_cancel₀ _ hpos.ne']
          ring
        simpa [φ, hval] using (eq_smul_single_fin_one y).symm
    have hexp_nonpos : (α - 1) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα1) hα.le
    have hrpow_ge_one : 1 ≤ r ^ ((α - 1) / α) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le hexp_nonpos
    refine ⟨φ, isLipschitzCurve_iff.mpr ⟨_, hφ_lip⟩, cthickening_subset_of_subset r hI_sub, ?_⟩
    calc
      curveLength φ ≤ ((b - a).toNNReal : ℝ) := curveLength_le_of_lipschitzOnWith hφ_lip
      _ = b - a := Real.coe_toNNReal _ (sub_nonneg.mpr hab)
      _ ≤ Cγ := hba_le
      _ ≤ Cγ * r ^ ((α - 1) / α) := le_mul_of_one_le_right hCpos.le hrpow_ge_one
  · exact exists_lipschitzCurve_cthickening_cover_of_two_le hn2 hα hC

/-- Uniform parameterized upper bound on `0 < r < 1` for `α`-Hölder curves. -/
theorem exists_paramMdpInfimum_cthickening_le_of_isHolderCurveWith (n : ℕ) {α Cγ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), IsHolderCurveWith α Cγ γ →
      ∀ r, 0 < r → r < 1 →
        paramMdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C, hCpos, hcov⟩ :=
    exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith n hα hα1 hC
  refine ⟨C, hCpos, fun γ hγ r hr hr1 ↦ ?_⟩
  obtain ⟨φ, hφ, hsub, hlen⟩ := hcov γ hγ r hr hr1
  exact (paramMdpInfimum_le_of_mem hφ hsub).trans hlen

/-- Uniform neighborhood-MDP upper bound on `0 < r < 1` for `α`-Hölder curves. -/
theorem exists_mdpInfimum_cthickening_le_of_isHolderCurveWith (n : ℕ) {α Cγ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 1 ≤ Cγ) :
    ∃ C > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), IsHolderCurveWith α Cγ γ →
      ∀ r, 0 < r → r < 1 →
        mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C, hCpos, hcov⟩ :=
    exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith n hα hα1 hC
  refine ⟨C, hCpos, fun γ hγ r hr hr1 ↦ ?_⟩
  obtain ⟨φ, hφ, hsub, hlen⟩ := hcov γ hγ r hr hr1
  exact (mdpInfimum_le_paramMdpInfimum ⟨φ, hφ, hsub⟩).trans
    ((paramMdpInfimum_le_of_mem hφ hsub).trans hlen)

/-- Upper bound `Λ(B(γ([0, 1]), r), r) ≤ C * r ^ ((α - 1) / α)` for `0 < r < 1` on any
`(α, β)`-bi-Hölder curve `γ`. -/
theorem exists_mdpInfimum_cthickening_le_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 0, ∀ r, 0 < r → r < 1 →
      mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C, hCpos, hup⟩ := exists_mdpInfimum_cthickening_le_of_isHolderCurveWith n
    hγ.alpha_pos hγ.alpha_le_one hγ.one_le_const
  exact ⟨C, hCpos, hup γ hγ.isHolderCurveWith⟩

/-! ### Main two-sided asymptotic bounds: neighborhood, parameterized, and un-thickened MDP -/

private theorem combine_two_sided_bounds {ι : Type*} {C₁ C₂ r₁ e₁ e₂ : ℝ} (hC₁ : 0 < C₁)
    (hr₁ : 0 < r₁) {P : ι → Prop} {F : ι → ℝ → ℝ}
    (h : ∀ i, P i → ∀ r, 0 < r → r < min r₁ 1 →
      C₁ * r ^ e₁ ≤ F i r ∧ F i r ≤ C₂ * r ^ e₂) :
    ∃ C > 1, ∃ r₀ > 0, ∀ i, P i → ∀ r, 0 < r → r < r₀ →
      C⁻¹ * r ^ e₁ ≤ F i r ∧ F i r ≤ C * r ^ e₂ := by
  let C : ℝ := max 2 (max C₁⁻¹ C₂)
  have hC_gt_one : 1 < C := by linarith [le_max_left (2 : ℝ) (max C₁⁻¹ C₂)]
  have hCinv_le : C⁻¹ ≤ C₁ :=
    (inv_le_comm₀ (zero_lt_one.trans hC_gt_one) hC₁).mpr
      ((le_max_left _ _).trans (le_max_right _ _))
  have hC₂_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_gt_one, min r₁ 1, lt_min hr₁ zero_lt_one, fun i hi r hr hrr₀ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h i hi r hr hrr₀
  exact ⟨(mul_le_mul_of_nonneg_right hCinv_le (by positivity)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hC₂_le (by positivity))⟩

/-- Uniform two-sided asymptotic bounds for `Λ(B(γ([0, 1]), r), r)` across `(α, β)`-bi-Hölder
curves in `ℝⁿ`: `C` depends only on `(n, α, β, Cγ)` and the radius threshold `r₀` depends only on
`(β, Cγ)`. -/
theorem exists_mdpInfimum_cthickening_bounds_uniform (n : ℕ) {α β Cγ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hC : 1 ≤ Cγ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsBiHolderCurveWith α β Cγ γ → ∀ r, 0 < r → r < r₀ →
        C⁻¹ * r ^ ((β - 1) / β) ≤ mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ∧
          mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hlow⟩ :=
    exists_mdpInfimum_cthickening_ge_uniform (n := n) hα hαβ hC
  by_cases hα1 : α ≤ 1
  · obtain ⟨C₂, -, hup⟩ := exists_mdpInfimum_cthickening_le_of_isHolderCurveWith n hα hα1 hC
    exact combine_two_sided_bounds hC₁ hr₁ fun γ hγ r hr hrr₀ ↦
      ⟨hlow γ hγ r hr (hrr₀.trans_le (min_le_left _ _)),
        hup γ hγ.isHolderCurveWith r hr (hrr₀.trans_le (min_le_right _ _))⟩
  · exact ⟨2, one_lt_two, r₁, hr₁, fun _ hγ ↦ (hα1 hγ.alpha_le_one).elim⟩

/-- Two-sided asymptotic bounds for the neighborhood Maximum Distance Problem infimum
`Λ(B(γ([0, 1]), r), r)` of an `(α, β)`-bi-Hölder curve `γ : [0, 1] → ℝⁿ`. -/
theorem exists_mdpInfimum_cthickening_bounds_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C⁻¹ * r ^ ((β - 1) / β) ≤ mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ∧
        mdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C, hC, r₀, hr₀, hbounds⟩ :=
    exists_mdpInfimum_cthickening_bounds_uniform n hγ.alpha_pos hγ.alpha_le_beta hγ.one_le_const
  exact ⟨C, hC, r₀, hr₀, hbounds γ hγ⟩

/-- Uniform two-sided asymptotic bounds for the parameterized Maximum Distance Problem infimum
`Λ̂(B(γ([0, 1]), r), r)` across `(α, β)`-bi-Hölder curves in `ℝⁿ`: `C` depends only on
`(n, α, β, Cγ)` and `r₀` depends only on `(β, Cγ)`. -/
theorem exists_paramMdpInfimum_cthickening_bounds_uniform (n : ℕ) {α β Cγ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hC : 1 ≤ Cγ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsBiHolderCurveWith α β Cγ γ → ∀ r, 0 < r → r < r₀ →
        C⁻¹ * r ^ ((β - 1) / β) ≤ paramMdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ∧
          paramMdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hlow⟩ :=
    exists_mdpInfimum_cthickening_ge_uniform (n := n) hα hαβ hC
  by_cases hα1 : α ≤ 1
  · obtain ⟨C₂, -, hcov⟩ :=
      exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith n hα hα1 hC
    refine combine_two_sided_bounds (C₂ := C₂) hC₁ hr₁ fun γ hγ r hr hrr₀ ↦ ?_
    obtain ⟨φ, hφ, hsub, hlen⟩ :=
      hcov γ hγ.isHolderCurveWith r hr (hrr₀.trans_le (min_le_right _ _))
    exact ⟨(hlow γ hγ r hr (hrr₀.trans_le (min_le_left _ _))).trans
        (mdpInfimum_le_paramMdpInfimum ⟨φ, hφ, hsub⟩),
      (paramMdpInfimum_le_of_mem hφ hsub).trans hlen⟩
  · exact ⟨2, one_lt_two, r₁, hr₁, fun _ hγ ↦ (hα1 hγ.alpha_le_one).elim⟩

/-- Two-sided asymptotic bounds for the parameterized Maximum Distance Problem infimum
`Λ̂(B(γ([0, 1]), r), r)` of an `(α, β)`-bi-Hölder curve `γ : [0, 1] → ℝⁿ`. -/
theorem exists_paramMdpInfimum_cthickening_bounds_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C⁻¹ * r ^ ((β - 1) / β) ≤ paramMdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ∧
        paramMdpInfimum (Metric.cthickening r (γ '' Set.Icc 0 1)) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C, hC, r₀, hr₀, hbounds⟩ :=
    exists_paramMdpInfimum_cthickening_bounds_uniform n hγ.alpha_pos hγ.alpha_le_beta
      hγ.one_le_const
  exact ⟨C, hC, r₀, hr₀, hbounds γ hγ⟩

/-- Un-thickened two-sided asymptotic bounds for `Λ(γ([0, 1]), r)` on an `(α, β)`-bi-Hölder curve
`γ : [0, 1] → ℝⁿ`. -/
theorem exists_mdpInfimum_bounds_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C⁻¹ * r ^ ((β - 1) / β) ≤ mdpInfimum (γ '' Set.Icc 0 1) r ∧
        mdpInfimum (γ '' Set.Icc 0 1) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hlow⟩ :=
    exists_mdpInfimum_ge_uniform (n := n) hγ.alpha_pos hγ.alpha_le_beta hγ.one_le_const
  obtain ⟨C₂, -, hup⟩ := exists_mdpInfimum_cthickening_le_of_isBiHolderCurveWith hγ
  obtain ⟨C, hC, r₀, hr₀, hb⟩ := combine_two_sided_bounds (ι := Unit) (C₂ := C₂)
    (P := fun _ ↦ True) (F := fun _ r ↦ mdpInfimum (γ '' Set.Icc 0 1) r) hC₁ hr₁
    fun _ _ r hr hrr₀ ↦
      ⟨hlow γ hγ r hr (hrr₀.trans_le (min_le_left _ _)),
        (mdpInfimum_mono_set (self_subset_cthickening (δ := r) (γ '' Set.Icc 0 1))
          hγ.isHolderCurveWith.isCompact_image.isBounded.cthickening hr).trans
          (hup r hr (hrr₀.trans_le (min_le_right _ _)))⟩
  exact ⟨C, hC, r₀, hr₀, hb () trivial⟩

/-- Un-thickened two-sided asymptotic bounds for the parameterized MDP infimum `Λ̂(γ([0, 1]), r)` on
an `(α, β)`-bi-Hölder curve `γ : [0, 1] → ℝⁿ`. -/
theorem exists_paramMdpInfimum_bounds_of_isBiHolderCurveWith {n : ℕ} {α β Cγ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsBiHolderCurveWith α β Cγ γ) :
    ∃ C > 1, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C⁻¹ * r ^ ((β - 1) / β) ≤ paramMdpInfimum (γ '' Set.Icc 0 1) r ∧
        paramMdpInfimum (γ '' Set.Icc 0 1) r ≤ C * r ^ ((α - 1) / α) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hlow⟩ :=
    exists_mdpInfimum_ge_uniform (n := n) hγ.alpha_pos hγ.alpha_le_beta hγ.one_le_const
  obtain ⟨C₂, -, hcov⟩ := exists_lipschitzCurve_cthickening_cover_of_isHolderCurveWith n
    hγ.alpha_pos hγ.alpha_le_one hγ.one_le_const
  obtain ⟨C, hC, r₀, hr₀, hb⟩ := combine_two_sided_bounds (ι := Unit) (C₂ := C₂)
    (P := fun _ ↦ True) (F := fun _ r ↦ paramMdpInfimum (γ '' Set.Icc 0 1) r) hC₁ hr₁
    fun _ _ r hr hrr₀ ↦ by
      obtain ⟨φ, hφ, hsub, hlen⟩ :=
        hcov γ hγ.isHolderCurveWith r hr (hrr₀.trans_le (min_le_right _ _))
      have hsub_raw : γ '' Set.Icc 0 1 ⊆ Metric.cthickening r (φ '' Set.Icc 0 1) :=
        (self_subset_cthickening _).trans hsub
      exact ⟨(hlow γ hγ r hr (hrr₀.trans_le (min_le_left _ _))).trans
          (mdpInfimum_le_paramMdpInfimum ⟨φ, hφ, hsub_raw⟩),
        (paramMdpInfimum_le_of_mem hφ hsub_raw).trans hlen⟩
  exact ⟨C, hC, r₀, hr₀, hb () trivial⟩

/-! ### Concrete planar `(1 / 2, 1)`-bi-Hölder curve witness in `ℝ²` -/

/-- Non-degenerate planar parabolic arc `t ↦ (√t, t)` in `ℝ²`, exhibiting strictly distinct
bi-Hölder exponents `(α, β) = (1 / 2, 1)` on `[0, 1]`. -/
noncomputable def planarSqrtArc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt t • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional unfolding of `planarSqrtArc`. -/
theorem planarSqrtArc_def :
    planarSqrtArc =
      fun t ↦ Real.sqrt t • EuclideanSpace.single 0 (1 : ℝ) +
        t • EuclideanSpace.single 1 (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem planarSqrtArc_apply (t : ℝ) :
    planarSqrtArc t =
      Real.sqrt t • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) := by
  rfl

private theorem sq_sqrt_sub_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  rcases le_total y x with hyx | hxy
  · have hge : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
    have hprod : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    nlinarith [Real.sqrt_nonneg y]
  · have hge : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    have hprod : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    nlinarith [Real.sqrt_nonneg x]

/-- The planar arc `planarSqrtArc` in `ℝ²` is a `(1 / 2, 1)`-bi-Hölder curve on `[0, 1]` with
constant `2`. -/
theorem isBiHolderCurveWith_planarSqrtArc :
    IsBiHolderCurveWith (1 / 2) 1 2 planarSqrtArc := by
  rw [isBiHolderCurveWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun x hx y hy ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := horth.2 (by decide)
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, he₀₁]
  have hdiff : planarSqrtArc x - planarSqrtArc y =
      (Real.sqrt x - Real.sqrt y) • e₀ + (x - y) • e₁ := by
    simp only [planarSqrtArc_apply, sub_smul]
    abel
  have hdist_sq : dist (planarSqrtArc x) (planarSqrtArc y) ^ 2 =
      (Real.sqrt x - Real.sqrt y) ^ 2 + (x - y) ^ 2 := by
    rw [dist_eq_norm, hdiff, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, he₀₁, he₁₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he₀, he₁]
    ring
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_one]
    have hlow_sq : (2⁻¹ * |x - y|) ^ 2 ≤ dist (planarSqrtArc x) (planarSqrtArc y) ^ 2 := by
      rw [hdist_sq, mul_pow, sq_abs]
      nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), sq_nonneg (x - y)]
    exact le_of_sq_le_sq hlow_sq dist_nonneg
  · have hsqrt_le := sq_sqrt_sub_le_abs hx.1 hy.1
    have habs_le_one : |x - y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hsq_le_abs : (x - y) ^ 2 ≤ |x - y| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (x - y)]
    have hrpow_sq : (|x - y| ^ (1 / 2 : ℝ)) ^ 2 = |x - y| := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hup_sq : dist (planarSqrtArc x) (planarSqrtArc y) ^ 2 ≤
        (2 * |x - y| ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hdist_sq, mul_pow, hrpow_sq]
      linarith [abs_nonneg (x - y)]
    exact le_of_sq_le_sq hup_sq (by positivity)

/-- Concrete specialization of the two-sided neighborhood and parameterized MDP bounds to
`planarSqrtArc` in `ℝ²` (`(β - 1) / β = 0` and `(α - 1) / α = -1`). -/
theorem exists_mdp_and_paramMdp_bounds_planarSqrtArc :
    ∃ C > 1, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      C⁻¹ ≤ mdpInfimum (Metric.cthickening r (planarSqrtArc '' Set.Icc 0 1)) r ∧
      mdpInfimum (Metric.cthickening r (planarSqrtArc '' Set.Icc 0 1)) r ≤ C * r⁻¹ ∧
      C⁻¹ ≤ paramMdpInfimum (Metric.cthickening r (planarSqrtArc '' Set.Icc 0 1)) r ∧
      paramMdpInfimum (Metric.cthickening r (planarSqrtArc '' Set.Icc 0 1)) r ≤ C * r⁻¹ := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hb₁⟩ :=
    exists_mdpInfimum_cthickening_bounds_of_isBiHolderCurveWith isBiHolderCurveWith_planarSqrtArc
  obtain ⟨C₂, hC₂, r₂, hr₂, hb₂⟩ :=
    exists_paramMdpInfimum_cthickening_bounds_of_isBiHolderCurveWith
      isBiHolderCurveWith_planarSqrtArc
  let C : ℝ := max C₁ C₂
  let r₀ : ℝ := min r₁ r₂
  have hC : 1 < C := hC₁.trans_le (le_max_left _ _)
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  refine ⟨C, hC, r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  obtain ⟨hm_lo, hm_hi⟩ := hb₁ r hr (hrr₀.trans_le (min_le_left _ _))
  obtain ⟨hp_lo, hp_hi⟩ := hb₂ r hr (hrr₀.trans_le (min_le_right _ _))
  have hexp0 : ((1 : ℝ) - 1) / 1 = 0 := by norm_num
  have hexp1 : ((1 / 2 : ℝ) - 1) / (1 / 2) = -1 := by norm_num
  rw [hexp0, Real.rpow_zero, mul_one] at hm_lo hp_lo
  rw [hexp1, Real.rpow_neg_one] at hm_hi hp_hi
  have hinv₁ : C⁻¹ ≤ C₁⁻¹ := inv_anti₀ (zero_lt_one.trans hC₁) (le_max_left _ _)
  have hinv₂ : C⁻¹ ≤ C₂⁻¹ := inv_anti₀ (zero_lt_one.trans hC₂) (le_max_right _ _)
  refine ⟨hinv₁.trans hm_lo,
    hm_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hr.le)),
    hinv₂.trans hp_lo,
    hp_hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hr.le))⟩

end Papers.arxiv_2309_08055
