module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Papers.arxiv_2304_07888.ExteriorDensity
public import Papers.arxiv_2304_07888.OneDimReduction

import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Remark 1.5 Half-Space Counterexample `(x_n)_+^s`

This module formalizes the Remark 1.5 unbounded counterexample `u(x, t) = (x_n)_+^s` from
`arXiv:2304.07888`, demonstrating that the bounded-above hypothesis in Theorem 1.4
(`maximum_principle_unbounded_domain`) cannot be dropped on the upper half-space `ℝ^n_+`, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».halfSpacePower`:
  upper half-space power profile `u(x) = (x_n)_+^s` on `ℝ^n`.
* `Papers.«arxiv-2304.07888».memWeightedLs_rpow_max_zero`,
  `Papers.«arxiv-2304.07888».memSlowlyIncreasing_halfSpacePower`,
  `Papers.«arxiv-2304.07888».isLocalParabolicHolder_halfSpacePower`:
  slow-growth and parabolic Hölder regularity for `halfSpacePower s`.
* `Papers.«arxiv-2304.07888».masterOperator_halfSpacePower_eq_zero`:
  exact fractional heat vanishing `(∂_t - Δ)^s (x_n)_+^s = 0` in `ℝ^n_+ × ℝ` for `0 < s < 1`.
* `Papers.«arxiv-2304.07888».remark_1_5_counterexample`:
  combined Remark 1.5 counterexample showing `(x_n)_+^s` satisfies parabolic regularity, slow
  growth, `(∂_t - Δ)^s u = 0` on `ℝ^n_+ × ℝ`, `u = 0` outside `ℝ^n_+`, and `u > 0` in `ℝ^n_+`,
  while violating `BddAbove`.

## Source correspondence

* Remark 1.5 counterexample `(x_n)_+^s`: `main.tex:575-586`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

private def lastCoordCLM (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (lastIdx n)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

private theorem lastCoordCLM_apply (n : ℕ) [NeZero n]
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    lastCoordCLM n p = lastCoord p.1 := by
  rw [lastCoord_apply]
  rfl

/-- The Remark 1.5 upper half-space power profile `u(x) = (x_n)_+^s` on `ℝ^n`. -/
def halfSpacePower {n : ℕ} [NeZero n] (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (max (lastCoord x) 0) ^ s

theorem halfSpacePower_def (n : ℕ) [NeZero n] (s : ℝ) :
    (halfSpacePower (n := n) s) = fun x ↦ (max (lastCoord x) 0) ^ s := by rfl

@[simp]
theorem halfSpacePower_apply {n : ℕ} [NeZero n] (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpacePower s x = (max (lastCoord x) 0) ^ s := by rfl

/-- Strict positivity of `halfSpacePower s` inside `upperHalfSpace n`. -/
theorem halfSpacePower_pos {n : ℕ} [NeZero n] {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ upperHalfSpace n) :
    0 < halfSpacePower s x := by
  rw [mem_upperHalfSpace] at hx
  rw [halfSpacePower_apply, max_eq_left hx.le]
  exact Real.rpow_pos_of_pos hx s

/-- Vanishing of `halfSpacePower s` outside `upperHalfSpace n` for `s > 0`. -/
theorem halfSpacePower_eq_zero {n : ℕ} [NeZero n] {s : ℝ} (hs₀ : 0 < s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (upperHalfSpace n)ᶜ) :
    halfSpacePower s x = 0 := by
  rw [mem_compl_iff, mem_upperHalfSpace, not_lt] at hx
  rw [halfSpacePower_apply, max_eq_right hx, Real.zero_rpow hs₀.ne']

/-- Global continuity of `halfSpacePower s` on `ℝ^n` for `s > 0`. -/
theorem continuous_halfSpacePower {n : ℕ} [NeZero n] {s : ℝ} (hs₀ : 0 < s) :
    Continuous (halfSpacePower (n := n) s) := by
  change Continuous (fun x ↦ (max (lastCoord x) 0) ^ s)
  exact ((continuous_lastCoord n).max continuous_const).rpow_const fun _ ↦ Or.inr hs₀.le

/-- `halfSpacePower s` is not bounded above on `upperHalfSpace n` for `s > 0`. -/
theorem not_bddAbove_halfSpacePower {n : ℕ} [NeZero n] {s : ℝ} (hs₀ : 0 < s) :
    ¬ BddAbove ((fun x ↦ halfSpacePower s x) '' upperHalfSpace n) := by
  rintro ⟨M, hM⟩
  set R : ℝ := (max M 1) ^ (1 / s) + 1
  have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hR_pos : 0 < R := by positivity
  let x : EuclideanSpace ℝ (Fin n) := splitCoords 0 R
  have hx_mem : x ∈ upperHalfSpace n := by
    rw [mem_upperHalfSpace, lastCoord_splitCoords]
    exact hR_pos
  have hle : halfSpacePower s x ≤ M := hM ⟨x, hx_mem, rfl⟩
  have hpow_gt : max M 1 < R ^ s := by
    have hlt : (max M 1) ^ (1 / s) < R := by simp only [R]; linarith
    calc max M 1
        = ((max M 1) ^ (1 / s)) ^ s := by
          rw [← Real.rpow_mul hM1.le, one_div_mul_cancel hs₀.ne', Real.rpow_one]
      _ < R ^ s := Real.rpow_lt_rpow (by positivity) hlt hs₀
  have hx_val : halfSpacePower s x = R ^ s := by
    simp only [x, halfSpacePower_apply, lastCoord_splitCoords, max_eq_left hR_pos.le]
  linarith [le_max_left M 1]

/-- Space-time unboundedness of `(x, t) ↦ halfSpacePower s x` on `upperHalfSpace n ×ˢ univ`. -/
theorem not_bddAbove_halfSpacePower_spacetime {n : ℕ} [NeZero n] {s : ℝ} (hs₀ : 0 < s) :
    ¬ BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfSpacePower s p.1) ''
      (upperHalfSpace n ×ˢ Set.univ)) := by
  intro ⟨M, hM⟩
  apply not_bddAbove_halfSpacePower (n := n) hs₀
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hM ⟨(x, 0), ⟨hx, mem_univ 0⟩, rfl⟩

/-- The 1D truncated power `y ↦ (max y 0) ^ s` belongs to `MemWeightedLs (E := ℝ) s` for
`0 < s < 1`. -/
theorem memWeightedLs_rpow_max_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s (fun y : ℝ ↦ (max y 0) ^ s) := by
  rw [TauCeti.RealFracSobolev.memWeightedLs_iff]
  have hg_cont : Continuous (fun y : ℝ ↦ (max y 0) ^ s) :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hs₀.le)
  refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
  have h1 : TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) (s / 2) (fun _ : ℝ ↦ (1 : ℝ)) :=
    TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (by positivity)
      continuous_const.aestronglyMeasurable (C := 1)
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  have hint1 := (h1.integrable_weighted).const_mul (2 : ℝ)
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (max y 0) ^ s / (1 + ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s))) volume := by
    have hden : Continuous (fun y : ℝ ↦ (1 + ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s))) :=
      continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity))
    exact (hg_cont.div hden fun y ↦ by positivity).aestronglyMeasurable
  refine hint1.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Module.finrank_self, Nat.cast_one] at hmeas ⊢
  simp only [Real.norm_eq_abs, abs_div]
  have hgy_nn : 0 ≤ (max y 0) ^ s := Real.rpow_nonneg (le_max_right y 0) s
  have hden_s_pos : 0 < 1 + |y| ^ ((1 : ℝ) + 2 * s) := by positivity
  rw [abs_of_nonneg hgy_nn, abs_of_pos hden_s_pos, show (1 : ℝ) + 2 * (s / 2) = 1 + s by ring]
  by_cases hy : |y| ≤ 1
  · have hmax_le : max y 0 ≤ 1 := max_le ((le_abs_self y).trans hy) zero_le_one
    have hg_le : (max y 0) ^ s ≤ 1 := Real.rpow_le_one (le_max_right y 0) hmax_le hs₀.le
    have hy1s : |y| ^ (1 + s) ≤ 1 := Real.rpow_le_one (abs_nonneg y) hy (by positivity)
    have hden1 : (1 : ℝ) ≤ 1 + |y| ^ (1 + 2 * s) := by
      linarith [Real.rpow_nonneg (abs_nonneg y) (1 + 2 * s)]
    calc (max y 0) ^ s / (1 + |y| ^ (1 + 2 * s))
        ≤ 1 / 1 := div_le_div₀ zero_le_one hg_le zero_lt_one hden1
      _ = 1 := by norm_num
      _ ≤ 2 * (1 / (1 + |y| ^ (1 + s))) := by
          rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
          linarith
  · push Not at hy
    have hmax_le : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
    have hg_le : (max y 0) ^ s ≤ |y| ^ s :=
      Real.rpow_le_rpow (le_max_right y 0) hmax_le hs₀.le
    have hpow_1s_pos : 0 < |y| ^ (1 + s) := Real.rpow_pos_of_pos (zero_lt_one.trans hy) _
    have hpow_12s_pos : 0 < |y| ^ (1 + 2 * s) := Real.rpow_pos_of_pos (zero_lt_one.trans hy) _
    have hpow_mul : |y| ^ (1 + 2 * s) = |y| ^ s * |y| ^ (1 + s) := by
      rw [← Real.rpow_add (zero_lt_one.trans hy)]
      congr 1; ring
    have h1_le : (1 : ℝ) ≤ |y| ^ (1 + s) := Real.one_le_rpow hy.le (by positivity)
    calc (max y 0) ^ s / (1 + |y| ^ (1 + 2 * s))
        ≤ |y| ^ s / |y| ^ (1 + 2 * s) := by
          refine div_le_div₀ (by positivity) hg_le hpow_12s_pos ?_
          linarith
      _ = 1 / |y| ^ (1 + s) := by
          rw [hpow_mul]
          field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans hy) s).ne', hpow_1s_pos.ne']
      _ ≤ 2 / (1 + |y| ^ (1 + s)) := by
          rw [div_le_div_iff₀ hpow_1s_pos (by positivity)]
          linarith
      _ = 2 * (1 / (1 + |y| ^ (1 + s))) := by ring

/-- `halfSpacePower s` is slowly increasing in the sense of `FractionalHeat.MemSlowlyIncreasing`
for `0 < s < 1`. -/
theorem memSlowlyIncreasing_halfSpacePower {n : ℕ} [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    FractionalHeat.MemSlowlyIncreasing s
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfSpacePower s p.1) := by
  simpa [halfSpacePower_apply] using
    memSlowlyIncreasing_lastCoord_of_memWeightedLs (n := n) hs₀
      (memWeightedLs_rpow_max_zero hs₀ hs₁)

/-- Local parabolic Hölder regularity of order `1` on `upperHalfSpace n ×ˢ Set.univ` for
`halfSpacePower s`. -/
theorem isLocalParabolicHolder_halfSpacePower {n : ℕ} [NeZero n] {s : ℝ} :
    ParabolicHolder.IsLocalParabolicHolder 1 (upperHalfSpace n ×ˢ Set.univ)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfSpacePower s p.1) := by
  refine ParabolicHolder.IsLocalParabolicHolder.of_contDiff_isOpen zero_lt_one
    ((isOpen_upperHalfSpace n).prod isOpen_univ) ?_
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (lastCoordCLM n p) ^ s) (upperHalfSpace n ×ˢ Set.univ) :=
    (lastCoordCLM n).contDiff.contDiffOn.rpow_const_of_ne fun p hp ↦ by
      rw [lastCoordCLM_apply]
      exact ((mem_upperHalfSpace p.1).mp hp.1).ne'
  refine hcd.congr fun p hp ↦ ?_
  rw [halfSpacePower_apply, lastCoordCLM_apply, max_eq_left ((mem_upperHalfSpace p.1).mp hp.1).le]

private theorem abs_rpow_symm_second_diff_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 2) :
    |(1 + z) ^ s + (1 - z) ^ s - 2| ≤ 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * z ^ 2 := by
  let u : ℝ → ℝ := fun w ↦ (1 + w) ^ s + (1 - w) ^ s - 2
  let u' : ℝ → ℝ := fun w ↦ s * ((1 + w) ^ (s - 1) - (1 - w) ^ (s - 1))
  have hderiv_u : ∀ t ∈ Set.Icc (0 : ℝ) z, HasDerivAt u (u' t) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2, hz₁]
    have d1 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ s) (s * (1 + t) ^ (s - 1)) t := by
      have ha : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      exact (ha.rpow_const (p := s) (Or.inl h1.ne')).congr_deriv (by ring)
    have d2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ s) (-(s * (1 - t) ^ (s - 1))) t := by
      have hb : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact (hb.rpow_const (p := s) (Or.inl h2.ne')).congr_deriv (by ring)
    exact ((d1.add d2).sub_const 2).congr_deriv (by simp only [u']; ring)
  have hbd_u' : ∀ t ∈ Set.Icc (0 : ℝ) z,
      ‖u' t‖ ≤ (2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * z) := fun t ht ↦ by
    have h1mt : 1 - t ≤ 1 + t := by linarith [ht.1]
    have hderiv_h : ∀ y ∈ Set.Icc (1 - t) (1 + t),
        HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) ((s - 1) * y ^ (s - 2)) y := fun y hy ↦ by
      have hy_pos : 0 < y := by linarith [hy.1, ht.2, hz₁]
      exact ((hasDerivAt_id y).rpow_const (p := s - 1) (Or.inl hy_pos.ne')).congr_deriv
        (by simp only [id_eq, one_mul]; rw [show s - 1 - 1 = s - 2 by ring])
    have hbd_h : ∀ y ∈ Set.Icc (1 - t) (1 + t),
        ‖(s - 1) * y ^ (s - 2)‖ ≤ (1 - s) * (1 / 2 : ℝ) ^ (s - 2) := fun y hy ↦ by
      have hy_ge : (1 / 2 : ℝ) ≤ y := by linarith [hy.1, ht.2, hz₁]
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg (sub_neg.mpr hs₁),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), neg_sub]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hy_ge (by linarith)
    have hmvt_h := (convex_Icc (1 - t) (1 + t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hderiv_h y hy).hasDerivWithinAt) hbd_h
      (left_mem_Icc.mpr h1mt) (right_mem_Icc.mpr h1mt)
    have hnorm_diff : ‖(1 + t) - (1 - t)‖ = 2 * t := by
      rw [Real.norm_eq_abs, show (1 + t) - (1 - t) = 2 * t by ring,
        abs_of_nonneg (by linarith [ht.1])]
    rw [hnorm_diff] at hmvt_h
    rw [Real.norm_eq_abs]
    simp only [u', abs_mul, abs_of_pos hs₀]
    rw [← Real.norm_eq_abs]
    calc s * ‖(1 + t) ^ (s - 1) - (1 - t) ^ (s - 1)‖
        ≤ s * ((1 - s) * (1 / 2 : ℝ) ^ (s - 2) * (2 * t)) :=
          mul_le_mul_of_nonneg_left hmvt_h hs₀.le
      _ ≤ s * ((1 - s) * (1 / 2 : ℝ) ^ (s - 2) * (2 * z)) := by
          gcongr; exact ht.2
      _ = 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * z := by ring
  have hmvt_u := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv_u t ht).hasDerivWithinAt) hbd_u'
    (left_mem_Icc.mpr hz₀) (right_mem_Icc.mpr hz₀)
  have hu0 : u 0 = 0 := by simp [u]; norm_num
  rw [hu0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz₀] at hmvt_u
  calc |(1 + z) ^ s + (1 - z) ^ s - 2|
      ≤ 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * z * z := hmvt_u
    _ = 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * z ^ 2 := by ring

private theorem integrableOn_halfSpacePower_oneD {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn
      (fun z : ℝ ↦ ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s))
      (Set.Ioi 0) volume := by
  let Φ : ℝ → ℝ := fun z ↦ ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s)
  have hcont_num : Continuous (fun z : ℝ ↦ (1 + z) ^ s + (max (1 - z) 0) ^ s - 2) := by
    refine ((Continuous.rpow_const (continuous_const.add continuous_id) ?_).add
      (Continuous.rpow_const ((continuous_const.sub continuous_id).max continuous_const) ?_)).sub
      continuous_const
    · intro z; exact Or.inr hs₀.le
    · intro z; exact Or.inr hs₀.le
  have hmeas : AEStronglyMeasurable Φ (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun z hz ↦ ?_) measurableSet_Ioi
    have hz_pos : 0 < z := mem_Ioi.mp hz
    exact (hcont_num.continuousOn.continuousWithinAt hz).div
      ((ContinuousAt.rpow_const continuousAt_id (Or.inl hz_pos.ne')).continuousWithinAt)
      (Real.rpow_pos_of_pos hz_pos _).ne'
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine IntegrableOn.union ?_ ?_
  · let C : ℝ := 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2)
    have hrpow_int :
        IntegrableOn (fun z : ℝ ↦ z ^ (1 - 2 * s)) (Set.Ioc 0 (1 / 2)) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine (hrpow_int.const_mul C).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    have h1mz : max (1 - z) 0 = 1 - z := max_eq_left (by linarith [hz.2])
    have hnum_bd := abs_rpow_symm_second_diff_le hs₀ hs₁ hz.1.le hz.2
    simp only [Real.norm_eq_abs]
    rw [h1mz, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz.1 _)]
    have hpow_eq : z ^ 2 / z ^ (1 + 2 * s) = z ^ (1 - 2 * s) := by
      rw [← Real.rpow_two z, ← Real.rpow_sub hz.1]
      congr 1; ring
    calc |(1 + z) ^ s + (1 - z) ^ s - 2| / z ^ (1 + 2 * s)
        ≤ (C * z ^ 2) / z ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hnum_bd (Real.rpow_pos_of_pos hz.1 _).le
      _ = C * z ^ (1 - 2 * s) := by rw [mul_div_assoc, hpow_eq]
  · rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
      refine hcont_num.continuousOn.div ?_ fun (z : ℝ) (hz : z ∈ Set.Icc (1 / 2) 1) ↦
        (Real.rpow_pos_of_pos (by linarith [hz.1]) _).ne'
      exact continuousOn_id.rpow_const fun (z : ℝ) (hz : z ∈ Set.Icc (1 / 2) 1) ↦
        Or.inl (by linarith [hz.1] : z ≠ 0)
    · have hint_rpow : IntegrableOn (fun z : ℝ ↦ z ^ (-1 - s)) (Set.Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine (hint_rpow.const_mul ((2 : ℝ) ^ s + 2)).mono'
        (hmeas.mono_set (Ioi_subset_Ioi (by norm_num)))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
      have hz1 : 1 < z := mem_Ioi.mp hz
      have hz0 : 0 < z := zero_lt_one.trans hz1
      have hmax0 : max (1 - z) 0 = 0 := max_eq_right (by linarith)
      have hnum_le : |(1 + z) ^ s - 2| ≤ ((2 : ℝ) ^ s + 2) * z ^ s := by
        have h1z : (1 + z) ^ s ≤ (2 : ℝ) ^ s * z ^ s := by
          rw [← Real.mul_rpow zero_le_two hz0.le]
          exact Real.rpow_le_rpow (by linarith) (by linarith) hs₀.le
        have h1_le_zs : (1 : ℝ) ≤ z ^ s := Real.one_le_rpow hz1.le hs₀.le
        have hzs_nn : 0 ≤ (1 + z) ^ s := Real.rpow_nonneg (by linarith) s
        exact abs_le.mpr ⟨by nlinarith [Real.rpow_pos_of_pos zero_lt_two s], by nlinarith⟩
      have hpow_eq : z ^ s / z ^ (1 + 2 * s) = z ^ (-1 - s) := by
        rw [← Real.rpow_sub hz0]; congr 1; ring
      simp only [Real.norm_eq_abs]
      rw [hmax0, Real.zero_rpow hs₀.ne', add_zero, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hz0 _)]
      calc |(1 + z) ^ s - 2| / z ^ (1 + 2 * s)
          ≤ (((2 : ℝ) ^ s + 2) * z ^ s) / z ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hnum_le (Real.rpow_pos_of_pos hz0 _).le
        _ = ((2 : ℝ) ^ s + 2) * z ^ (-1 - s) := by rw [mul_div_assoc, hpow_eq]

private theorem intervalIntegral_halfSpacePower_oneD_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {ε R : ℝ} (hε : 0 < ε) (hε_half : ε < 1 / 2) (hR : 1 < R) :
    (∫ z in ε..R, ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s)) =
      ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
        ((1 + ε) ^ s + (1 - ε) ^ s - 2) * (-ε ^ (-2 * s) / (2 * s)) +
        (1 / 2 : ℝ) * (∫ w in (ε / (1 + ε))..ε, w ^ (-2 * s) * (1 - w) ^ (s - 1)) -
        (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, w ^ (-2 * s) * (1 - w) ^ (s - 1)) := by
  let Φ : ℝ → ℝ := fun z ↦ ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s)
  let v : ℝ → ℝ := fun z ↦ -z ^ (-2 * s) / (2 * s)
  let v' : ℝ → ℝ := fun z ↦ z ^ (-1 - 2 * s)
  let u₁ : ℝ → ℝ := fun z ↦ (1 + z) ^ s + (1 - z) ^ s - 2
  let u₁' : ℝ → ℝ := fun z ↦ s * (1 + z) ^ (s - 1) - s * (1 - z) ^ (s - 1)
  let u₂ : ℝ → ℝ := fun z ↦ (1 + z) ^ s - 2
  let u₂' : ℝ → ℝ := fun z ↦ s * (1 + z) ^ (s - 1)
  let g : ℝ → ℝ := fun w ↦ w ^ (-2 * s) * (1 - w) ^ (s - 1)
  have hv_deriv : ∀ z : ℝ, 0 < z → HasDerivAt v (v' z) z := fun z hz ↦ by
    have hd := ((hasDerivAt_id z).rpow_const (p := -2 * s) (Or.inl hz.ne')).neg.div_const (2 * s)
    refine hd.congr_deriv ?_
    simp only [v', id_eq]
    rw [show -2 * s - 1 = -1 - 2 * s by ring]
    field_simp [hs₀.ne']
  have hv_cont_on : ∀ {a b : ℝ}, 0 < a → a ≤ b → ContinuousOn v (Set.uIcc a b) :=
    fun {a b} ha hab ↦ by
      rw [Set.uIcc_of_le hab]
      refine ((continuousOn_id.rpow_const
        fun (z : ℝ) (hz : z ∈ Set.Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hz.1).ne').neg).div_const
        (2 * s)
  have hv'_int_on : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntervalIntegrable v' volume a b :=
    fun {a b} ha hab ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.rpow_const
        fun (z : ℝ) (hz : z ∈ Set.Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hz.1).ne'
  have hε1 : ε ≤ 1 := by linarith
  have h1R : 1 ≤ R := hR.le
  have hεR : ε ≤ R := hε1.trans h1R
  have h1mz_int : IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ (s - 1)) volume ε 1 := by
    have hr := (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < s - 1) (a := 0) (b := 1 - ε)).comp_sub_left 1
    rw [sub_zero, sub_sub_cancel] at hr
    exact hr.symm
  have h1pz_cont : ContinuousOn (fun z : ℝ ↦ (1 + z) ^ (s - 1)) (Set.uIcc ε R) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun z hz ↦ by
      rw [Set.uIcc_of_le hεR] at hz
      exact Or.inl (by linarith [hz.1] : 1 + z ≠ 0)
  have h1pz_cont1 : ContinuousOn (fun z : ℝ ↦ (1 + z) ^ (s - 1)) (Set.uIcc ε 1) := by
    refine h1pz_cont.mono ?_
    rw [Set.uIcc_of_le hε1, Set.uIcc_of_le hεR]
    exact Set.Icc_subset_Icc_right h1R
  have h1pz_cont2 : ContinuousOn (fun z : ℝ ↦ (1 + z) ^ (s - 1)) (Set.uIcc 1 R) := by
    refine h1pz_cont.mono ?_
    rw [Set.uIcc_of_le h1R, Set.uIcc_of_le hεR]
    exact Set.Icc_subset_Icc_left hε1
  have hu₁'_int : IntervalIntegrable u₁' volume ε 1 :=
    (h1pz_cont1.const_mul s).intervalIntegrable.sub (h1mz_int.const_mul s)
  have hu₂'_int : IntervalIntegrable u₂' volume 1 R :=
    (h1pz_cont2.const_mul s).intervalIntegrable
  have hu₁_cont : ContinuousOn u₁ (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε1]
    exact (((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hs₀.le).add
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hs₀.le)).sub
      continuousOn_const
  have hu₂_cont : ContinuousOn u₂ (Set.uIcc 1 R) := by
    rw [Set.uIcc_of_le h1R]
    exact ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hs₀.le).sub
      continuousOn_const
  have hΦ_1 : (∫ z in ε..1, Φ z) = ∫ z in ε..1, u₁ z * v' z := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hε1] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le hε hz.1
    dsimp only [Φ, u₁, v']
    rw [max_eq_left (sub_nonneg.mpr hz.2), div_eq_mul_inv, ← Real.rpow_neg hz_pos.le,
      show -(1 + 2 * s) = -1 - 2 * s by ring]
  have hΦ_2 : (∫ z in 1..R, Φ z) = ∫ z in 1..R, u₂ z * v' z := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le h1R] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz.1
    dsimp only [Φ, u₂, v']
    rw [max_eq_right (sub_nonpos.mpr hz.1), Real.zero_rpow hs₀.ne', add_zero,
      div_eq_mul_inv, ← Real.rpow_neg hz_pos.le, show -(1 + 2 * s) = -1 - 2 * s by ring]
  have hIbp₁ : (∫ z in ε..1, u₁ z * v' z) =
      u₁ 1 * v 1 - u₁ ε * v ε - ∫ z in ε..1, u₁' z * v z := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu₁_cont
      (hv_cont_on hε hε1) (fun z hz ↦ ?_)
      (fun z hz ↦ hv_deriv z (hε.trans
        (by rw [min_eq_left hε1, max_eq_right hε1] at hz; exact hz.1)))
      hu₁'_int (hv'_int_on hε hε1)
    rw [min_eq_left hε1, max_eq_right hε1] at hz
    have d1 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ s) (s * (1 + z) ^ (s - 1)) z := by
      have ha : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
        simpa using (hasDerivAt_id z).const_add 1
      exact (ha.rpow_const (p := s) (Or.inl (by linarith [hz.1]))).congr_deriv (by ring)
    have d2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ s) (-(s * (1 - z) ^ (s - 1))) z := by
      have hb : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub 1
      exact (hb.rpow_const (p := s) (Or.inl (by linarith [hz.2]))).congr_deriv (by ring)
    exact ((d1.add d2).sub_const 2).congr_deriv (by simp only [u₁']; ring)
  have hIbp₂ : (∫ z in 1..R, u₂ z * v' z) =
      u₂ R * v R - u₂ 1 * v 1 - ∫ z in 1..R, u₂' z * v z := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu₂_cont
      (hv_cont_on zero_lt_one h1R) (fun z hz ↦ ?_)
      (fun z hz ↦ hv_deriv z (zero_lt_one.trans
        (by rw [min_eq_left h1R, max_eq_right h1R] at hz; exact hz.1)))
      hu₂'_int (hv'_int_on zero_lt_one h1R)
    rw [min_eq_left h1R, max_eq_right h1R] at hz
    have ha : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    exact ((ha.rpow_const (p := s) (Or.inl (by linarith [hz.1]))).sub_const 2).congr_deriv
      (by simp only [u₂']; ring)
  have hΦ_int1 : IntervalIntegrable Φ volume ε 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε1]
    exact (integrableOn_halfSpacePower_oneD hs₀ hs₁).mono_set (fun _ hz ↦ hε.trans hz.1)
  have hΦ_int2 : IntervalIntegrable Φ volume 1 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1R]
    exact (integrableOn_halfSpacePower_oneD hs₀ hs₁).mono_set (fun _ hz ↦ zero_lt_one.trans hz.1)
  have hsplit : (∫ z in ε..R, Φ z) = (∫ z in ε..1, Φ z) + (∫ z in 1..R, Φ z) :=
    (intervalIntegral.integral_add_adjacent_intervals hΦ_int1 hΦ_int2).symm
  have hbdy_cancel : u₁ 1 * v 1 = u₂ 1 * v 1 := by
    simp only [u₁, u₂, sub_self, Real.zero_rpow hs₀.ne', add_zero]
  have hint_pos_1 : (∫ z in ε..1, u₁' z * v z) =
      -(1 / 2 : ℝ) * (∫ z in ε..1, z ^ (-2 * s) * (1 + z) ^ (s - 1)) +
        (1 / 2 : ℝ) * (∫ z in ε..1, z ^ (-2 * s) * (1 - z) ^ (s - 1)) := by
    have hz_cont1 : ContinuousOn (fun z : ℝ ↦ z ^ (-2 * s)) (Set.uIcc ε 1) := by
      rw [Set.uIcc_of_le hε1]
      exact continuousOn_id.rpow_const
        fun (z : ℝ) (hz : z ∈ Set.Icc ε 1) ↦ Or.inl (lt_of_lt_of_le hε hz.1).ne'
    have hA : IntervalIntegrable (fun z : ℝ ↦ -(1 / 2 : ℝ) * (z ^ (-2 * s) * (1 + z) ^ (s - 1)))
        volume ε 1 :=
      ((h1pz_cont1.intervalIntegrable).continuousOn_mul hz_cont1).const_mul _
    have hB : IntervalIntegrable (fun z : ℝ ↦ (1 / 2 : ℝ) * (z ^ (-2 * s) * (1 - z) ^ (s - 1)))
        volume ε 1 :=
      (h1mz_int.continuousOn_mul hz_cont1).const_mul _
    have heq : (fun z : ℝ ↦ u₁' z * v z) = fun z : ℝ ↦
        -(1 / 2 : ℝ) * (z ^ (-2 * s) * (1 + z) ^ (s - 1)) +
          (1 / 2 : ℝ) * (z ^ (-2 * s) * (1 - z) ^ (s - 1)) := by
      ext z; simp only [u₁', v]; field_simp [hs₀.ne']; ring
    rw [heq, intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hint_pos_2 : (∫ z in 1..R, u₂' z * v z) =
      -(1 / 2 : ℝ) * (∫ z in 1..R, z ^ (-2 * s) * (1 + z) ^ (s - 1)) := by
    have heq : (fun z : ℝ ↦ u₂' z * v z) = fun z : ℝ ↦
        -(1 / 2 : ℝ) * (z ^ (-2 * s) * (1 + z) ^ (s - 1)) := by
      ext z; simp only [u₂', v]; field_simp [hs₀.ne']
    rw [heq, intervalIntegral.integral_const_mul]
  have hcomb_plus : (∫ z in ε..1, z ^ (-2 * s) * (1 + z) ^ (s - 1)) +
      (∫ z in 1..R, z ^ (-2 * s) * (1 + z) ^ (s - 1)) =
      ∫ z in ε..R, z ^ (-2 * s) * (1 + z) ^ (s - 1) := by
    have hz_cont : ContinuousOn (fun z : ℝ ↦ z ^ (-2 * s)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      exact continuousOn_id.rpow_const
        fun (z : ℝ) (hz : z ∈ Set.Icc ε R) ↦ Or.inl (lt_of_lt_of_le hε hz.1).ne'
    have hbig : ContinuousOn (fun z : ℝ ↦ z ^ (-2 * s) * (1 + z) ^ (s - 1)) (Set.uIcc ε R) :=
      hz_cont.mul h1pz_cont
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hbig.mono (by
        rw [Set.uIcc_of_le hε1, Set.uIcc_of_le hεR]
        exact Set.Icc_subset_Icc_right h1R)).intervalIntegrable)
      ((hbig.mono (by
        rw [Set.uIcc_of_le h1R, Set.uIcc_of_le hεR]
        exact Set.Icc_subset_Icc_left hε1)).intervalIntegrable)
  have hsubst : (∫ z in ε..R, z ^ (-2 * s) * (1 + z) ^ (s - 1)) =
      ∫ w in (ε / (1 + ε))..(R / (1 + R)), g w := by
    let f : ℝ → ℝ := fun z ↦ z / (1 + z)
    let f' : ℝ → ℝ := fun z ↦ 1 / (1 + z) ^ 2
    have hf_deriv : ∀ z ∈ Set.uIcc ε R, HasDerivAt f (f' z) z := fun z hz ↦ by
      rw [Set.uIcc_of_le hεR] at hz
      have h1z : 1 + z ≠ 0 := by linarith [hz.1]
      exact ((hasDerivAt_id z).div ((hasDerivAt_id z).const_add 1) h1z).congr_deriv (by
        simp only [f', id_eq]; field_simp [h1z]; ring)
    have hf'_cont : ContinuousOn f' (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun z hz ↦
        pow_ne_zero 2 (by linarith [hz.1])
    have hg_cont : ContinuousOn g (f '' Set.uIcc ε R) := by
      refine ContinuousOn.mul
        (continuousOn_id.rpow_const fun y hy ↦ ?_)
        ((continuousOn_const.sub continuousOn_id).rpow_const fun y hy ↦ ?_)
      · rcases hy with ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le hεR] at hz
        exact Or.inl (div_pos (lt_of_lt_of_le hε hz.1) (by linarith [hz.1])).ne'
      · rcases hy with ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le hεR] at hz
        have h1mz : 1 - z / (1 + z) = 1 / (1 + z) := by
          have h1z : 1 + z ≠ 0 := by linarith [hz.1]
          field_simp [h1z]; ring
        change (1 - z / (1 + z) ≠ 0) ∨ _
        rw [h1mz]
        exact Or.inl (one_div_pos.mpr (by linarith [hz.1])).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hεR] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le hε hz.1
    have h1z : 0 < 1 + z := by linarith
    have h1mz : 1 - z / (1 + z) = 1 / (1 + z) := by field_simp [h1z.ne']; ring
    have hinv2 : (1 : ℝ) / (1 + z) ^ 2 = (1 + z) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_two (1 + z), one_div, Real.rpow_neg h1z.le]
    have hrpow_s1 : (1 / (1 + z)) ^ (s - 1) = (1 + z) ^ (-(s - 1)) := by
      rw [one_div, Real.inv_rpow h1z.le, Real.rpow_neg h1z.le]
    simp only [Function.comp_def, g, f, f']
    rw [h1mz, Real.div_rpow hz_pos.le h1z.le, hrpow_s1, hinv2]
    refine Eq.symm ?_
    calc (z ^ (-2 * s) / (1 + z) ^ (-2 * s)) * (1 + z) ^ (-(s - 1)) * (1 + z) ^ (-(2 : ℝ))
        = z ^ (-2 * s) * ((1 + z) ^ (2 * s) * (1 + z) ^ (-(s - 1)) *
            (1 + z) ^ (-(2 : ℝ))) := by
          rw [div_eq_mul_inv, show (-2 * s : ℝ) = -(2 * s) by ring,
            Real.rpow_neg h1z.le, inv_inv]; ring
      _ = z ^ (-2 * s) * (1 + z) ^ (s - 1) := by
          congr 1
          rw [← Real.rpow_add h1z, ← Real.rpow_add h1z]
          congr 1; ring
  have hg_big : IntervalIntegrable g volume (ε / (1 + ε)) 1 := by
    have ha_pos : 0 < ε / (1 + ε) := div_pos hε (by linarith)
    have ha_le : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hw_cont : ContinuousOn (fun w : ℝ ↦ w ^ (-2 * s)) (Set.uIcc (ε / (1 + ε)) 1) := by
      rw [Set.uIcc_of_le ha_le]
      exact continuousOn_id.rpow_const
        fun (w : ℝ) (hw : w ∈ Set.Icc (ε / (1 + ε)) 1) ↦ Or.inl (lt_of_lt_of_le ha_pos hw.1).ne'
    have h1mw_int : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (s - 1)) volume
        (ε / (1 + ε)) 1 := by
      have hr := (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < s - 1) (a := 0) (b := 1 - ε / (1 + ε))).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at hr
      exact hr.symm
    exact h1mw_int.continuousOn_mul hw_cont
  have hε_frac_le : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
  have hε_le_R_frac : ε ≤ R / (1 + R) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hR_frac_le : R / (1 + R) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ha_le_R : ε / (1 + ε) ≤ R / (1 + R) := hε_frac_le.trans hε_le_R_frac
  have hg_1 : IntervalIntegrable g volume (ε / (1 + ε)) ε := by
    refine hg_big.mono_set ?_
    rw [Set.uIcc_of_le hε_frac_le,
      Set.uIcc_of_le (hε_frac_le.trans (hε_le_R_frac.trans hR_frac_le))]
    exact Set.Icc_subset_Icc le_rfl (hε_le_R_frac.trans hR_frac_le)
  have hg_2 : IntervalIntegrable g volume ε (R / (1 + R)) := by
    refine hg_big.mono_set ?_
    rw [Set.uIcc_of_le hε_le_R_frac,
      Set.uIcc_of_le (hε_frac_le.trans (hε_le_R_frac.trans hR_frac_le))]
    exact Set.Icc_subset_Icc hε_frac_le hR_frac_le
  have hg_3 : IntervalIntegrable g volume (R / (1 + R)) 1 := by
    refine hg_big.mono_set ?_
    rw [Set.uIcc_of_le hR_frac_le,
      Set.uIcc_of_le (hε_frac_le.trans (hε_le_R_frac.trans hR_frac_le))]
    exact Set.Icc_subset_Icc (hε_frac_le.trans hε_le_R_frac) le_rfl
  have hdiff_g : (∫ w in (ε / (1 + ε))..(R / (1 + R)), g w) - (∫ w in ε..1, g w) =
      (∫ w in (ε / (1 + ε))..ε, g w) - (∫ w in (R / (1 + R))..1, g w) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals hg_1 hg_2
    have hb := intervalIntegral.integral_add_adjacent_intervals hg_2 hg_3
    linarith
  rw [hsplit, hΦ_1, hΦ_2, hIbp₁, hIbp₂, hbdy_cancel, hint_pos_1, hint_pos_2]
  have h1 : (u₂ 1 * v 1 - u₁ ε * v ε -
        (-(1 / 2 : ℝ) * (∫ z in ε..1, z ^ (-2 * s) * (1 + z) ^ (s - 1)) +
          (1 / 2 : ℝ) * (∫ z in ε..1, z ^ (-2 * s) * (1 - z) ^ (s - 1)))) +
      (u₂ R * v R - u₂ 1 * v 1 -
        -(1 / 2 : ℝ) * (∫ z in 1..R, z ^ (-2 * s) * (1 + z) ^ (s - 1))) =
      u₂ R * v R - u₁ ε * v ε +
        (1 / 2 : ℝ) * (((∫ z in ε..1, z ^ (-2 * s) * (1 + z) ^ (s - 1)) +
          (∫ z in 1..R, z ^ (-2 * s) * (1 + z) ^ (s - 1))) -
          (∫ z in ε..1, z ^ (-2 * s) * (1 - z) ^ (s - 1))) := by ring
  rw [h1, hcomb_plus, hsubst]
  have hcongr_g : (∫ z in ε..1, z ^ (-2 * s) * (1 - z) ^ (s - 1)) = ∫ w in ε..1, g w := by
    rfl
  rw [hcongr_g, hdiff_g]
  dsimp only [u₁, u₂, v, g]
  ring

private theorem integral_Ioi_halfSpacePower_oneD {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∫ z in Set.Ioi (0 : ℝ),
      ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s) = 0 := by
  let Φ : ℝ → ℝ := fun z ↦ ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s)
  let g : ℝ → ℝ := fun w ↦ w ^ (-2 * s) * (1 - w) ^ (s - 1)
  have hint_Ioi : IntegrableOn Φ (Set.Ioi 0) volume :=
    integrableOn_halfSpacePower_oneD hs₀ hs₁
  have hzero_R : ∀ R : ℝ, 1 < R →
      ∫ z in (0 : ℝ)..R, Φ z =
        ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
          (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, g w) := fun R hR ↦ by
    have hint_Icc : IntegrableOn Φ (Set.uIcc 0 R) volume := by
      rw [Set.uIcc_of_le (by linarith), IntegrableOn,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hcont : ContinuousOn (fun ε ↦ ∫ z in ε..R, Φ z) (Set.uIcc 0 R) :=
      intervalIntegral.continuousOn_primitive_interval_left hint_Icc
    let eps : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) / ((k : ℝ) + 1)
    have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ div_pos (by norm_num) (by positivity)
    have heps_half : ∀ k : ℕ, eps k < 1 / 2 := fun k ↦ by
      have : (1 / 4 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 4 := div_le_self (by norm_num) (by linarith)
      linarith
    have heps_le : ∀ k : ℕ, eps k ≤ R := fun k ↦ (heps_half k).le.trans (by linarith)
    have heps_tend : Tendsto eps atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_lhs : Tendsto (fun k ↦ ∫ z in eps k..R, Φ z) atTop
        (𝓝 (∫ z in (0 : ℝ)..R, Φ z)) :=
      (hcont.continuousWithinAt Set.left_mem_uIcc).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨heps_tend, Filter.Eventually.of_forall fun k ↦
          Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ R) ▸ ⟨(heps_pos k).le, heps_le k⟩⟩)
    have htend_bdy : Tendsto (fun k ↦
        ((1 + eps k) ^ s + (1 - eps k) ^ s - 2) * (-(eps k) ^ (-2 * s) / (2 * s)))
        atTop (𝓝 0) := by
      let C₁ : ℝ := 2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) / (2 * s)
      have htend_pow : Tendsto (fun k : ℕ ↦ C₁ * (eps k) ^ (2 - 2 * s)) atTop (𝓝 (C₁ * 0)) := by
        have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (2 - 2 * s)) 0 :=
          (Real.continuous_rpow_const (by linarith)).continuousAt
        have hp : Tendsto (fun k : ℕ ↦ (eps k) ^ (2 - 2 * s)) atTop
            (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) := hcont0.tendsto.comp heps_tend
        rw [Real.zero_rpow (by linarith)] at hp
        exact hp.const_mul C₁
      rw [mul_zero] at htend_pow
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_pow)
      refine Filter.Eventually.of_forall fun k ↦ ?_
      have hnum := abs_rpow_symm_second_diff_le hs₀ hs₁ (heps_pos k).le (heps_half k).le
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos (heps_pos k) _), abs_of_pos (by positivity : 0 < 2 * s)]
      calc |(1 + eps k) ^ s + (1 - eps k) ^ s - 2| * ((eps k) ^ (-2 * s) / (2 * s))
          ≤ (2 * s * (1 - s) * (1 / 2 : ℝ) ^ (s - 2) * (eps k) ^ 2) *
              ((eps k) ^ (-2 * s) / (2 * s)) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = C₁ * ((eps k) ^ (2 : ℝ) * (eps k) ^ (-2 * s)) := by
            simp only [C₁, Real.rpow_two]; ring
        _ = C₁ * (eps k) ^ (2 - 2 * s) := by
            rw [← Real.rpow_add (heps_pos k)]; ring_nf
    have htend_res : Tendsto (fun k : ℕ ↦
        ∫ w in (eps k / (1 + eps k))..(eps k), g w) atTop (𝓝 0) := by
      let C₂ : ℝ := (2 : ℝ) ^ (2 * s) * (1 / 2 : ℝ) ^ (s - 1)
      have htend_pow : Tendsto (fun k : ℕ ↦ C₂ * (eps k) ^ (2 - 2 * s)) atTop (𝓝 (C₂ * 0)) := by
        have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (2 - 2 * s)) 0 :=
          (Real.continuous_rpow_const (by linarith)).continuousAt
        have hp : Tendsto (fun k : ℕ ↦ (eps k) ^ (2 - 2 * s)) atTop
            (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) := hcont0.tendsto.comp heps_tend
        rw [Real.zero_rpow (by linarith)] at hp
        exact hp.const_mul C₂
      rw [mul_zero] at htend_pow
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_pow)
      refine Filter.Eventually.of_forall fun k ↦ ?_
      have hεk := heps_pos k
      have hεkh := heps_half k
      have ha_le : eps k / (1 + eps k) ≤ eps k := div_le_self hεk.le (by linarith)
      have hbd : ∀ w ∈ Set.Ioc (eps k / (1 + eps k)) (eps k),
          ‖g w‖ ≤ C₂ * (eps k) ^ (-2 * s) := fun w hw ↦ by
        have hw_ge : eps k / 2 ≤ w := by
          have : eps k / 2 ≤ eps k / (1 + eps k) :=
            div_le_div_of_nonneg_left hεk.le (by linarith) (by linarith)
          exact this.trans hw.1.le
        have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_ge
        have h1mw_ge : (1 / 2 : ℝ) ≤ 1 - w := by linarith [hw.2]
        have hw_pow : w ^ (-2 * s) ≤ (2 : ℝ) ^ (2 * s) * (eps k) ^ (-2 * s) := by
          calc w ^ (-2 * s)
              ≤ (eps k / 2) ^ (-2 * s) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by linarith)
            _ = (eps k) ^ (-2 * s) / (2 : ℝ) ^ (-2 * s) :=
                Real.div_rpow hεk.le zero_le_two (-2 * s)
            _ = (2 : ℝ) ^ (2 * s) * (eps k) ^ (-2 * s) := by
                rw [div_eq_mul_inv, show (-2 * s : ℝ) = -(2 * s) by ring,
                  Real.rpow_neg zero_le_two, inv_inv, mul_comm]
        have h1mw_pow : (1 - w) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1mw_ge (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw_pos.le _)
          (Real.rpow_nonneg (by linarith) _))]
        calc w ^ (-2 * s) * (1 - w) ^ (s - 1)
            ≤ ((2 : ℝ) ^ (2 * s) * (eps k) ^ (-2 * s)) * (1 / 2 : ℝ) ^ (s - 1) :=
              mul_le_mul hw_pow h1mw_pow (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = C₂ * (eps k) ^ (-2 * s) := by simp only [C₂]; ring
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (fun w hw ↦
        hbd w (Set.uIoc_of_le ha_le ▸ hw))
      have hlen : |eps k - eps k / (1 + eps k)| ≤ (eps k) ^ 2 := by
        have hdiff : eps k - eps k / (1 + eps k) = (eps k) ^ 2 / (1 + eps k) := by
          field_simp [(by linarith : 1 + eps k ≠ 0)]; ring
        rw [hdiff, abs_of_nonneg (by positivity)]
        exact div_le_self (sq_nonneg _) (by linarith)
      calc ‖∫ w in (eps k / (1 + eps k))..(eps k), g w‖
          ≤ (C₂ * (eps k) ^ (-2 * s)) * |eps k - eps k / (1 + eps k)| := hint_bd
        _ ≤ (C₂ * (eps k) ^ (-2 * s)) * (eps k) ^ 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = C₂ * ((eps k) ^ (-2 * s) * (eps k) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = C₂ * (eps k) ^ (2 - 2 * s) := by
            rw [← Real.rpow_add hεk]; ring_nf
    have heq_seq : (fun k ↦ ∫ z in eps k..R, Φ z) = fun k ↦
        ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
          ((1 + eps k) ^ s + (1 - eps k) ^ s - 2) * (-(eps k) ^ (-2 * s) / (2 * s)) +
          (1 / 2 : ℝ) * (∫ w in (eps k / (1 + eps k))..(eps k), g w) -
          (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, g w) :=
      funext fun k ↦ intervalIntegral_halfSpacePower_oneD_eq hs₀ hs₁ (heps_pos k) (heps_half k) hR
    have htend_rhs : Tendsto (fun k ↦
        ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
          ((1 + eps k) ^ s + (1 - eps k) ^ s - 2) * (-(eps k) ^ (-2 * s) / (2 * s)) +
          (1 / 2 : ℝ) * (∫ w in (eps k / (1 + eps k))..(eps k), g w) -
          (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, g w)) atTop
        (𝓝 (((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
          (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, g w))) := by
      have ht := (((tendsto_const_nhds (x := ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)))).sub
        htend_bdy).add (htend_res.const_mul (1 / 2 : ℝ))).sub
        (tendsto_const_nhds (x := (1 / 2 : ℝ) * ∫ w in (R / (1 + R))..1, g w))
      simpa only [sub_zero, add_zero, mul_zero] using ht
    rw [heq_seq] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, Φ z) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), Φ z)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have htend_bdyR : Tendsto (fun R : ℝ ↦ ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)))
      atTop (𝓝 0) := by
    let C₃ : ℝ := ((2 : ℝ) ^ s + 2) / (2 * s)
    have htend_neg : Tendsto (fun R : ℝ ↦ C₃ * R ^ (-s)) atTop (𝓝 (C₃ * 0)) :=
      (tendsto_rpow_neg_atTop hs₀).const_mul C₃
    rw [mul_zero] at htend_neg
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_neg)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans hR
    have h1R : (1 + R) ^ s ≤ (2 : ℝ) ^ s * R ^ s := by
      rw [← Real.mul_rpow zero_le_two hR0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hs₀.le
    have h1_le : (1 : ℝ) ≤ R ^ s := Real.one_le_rpow hR.le hs₀.le
    have h2_le : 2 ≤ ((2 : ℝ) ^ s + 2) * R ^ s := by
      have : 0 ≤ (2 : ℝ) ^ s := by positivity
      nlinarith
    have h1R_nn : 0 ≤ (1 + R) ^ s := Real.rpow_nonneg (by linarith) s
    have hnum_le : |(1 + R) ^ s - 2| ≤ ((2 : ℝ) ^ s + 2) * R ^ s :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hR0 _), abs_of_pos (by positivity : 0 < 2 * s)]
    calc |(1 + R) ^ s - 2| * (R ^ (-2 * s) / (2 * s))
        ≤ (((2 : ℝ) ^ s + 2) * R ^ s) * (R ^ (-2 * s) / (2 * s)) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = C₃ * (R ^ s * R ^ (-2 * s)) := by simp only [C₃]; ring
      _ = C₃ * R ^ (-s) := by rw [← Real.rpow_add hR0]; ring_nf
  have htend_resR : Tendsto (fun R : ℝ ↦ ∫ w in (R / (1 + R))..1, g w) atTop (𝓝 0) := by
    let C₄ : ℝ := (2 : ℝ) ^ (2 * s) / s
    have htend_0 : Tendsto (fun R : ℝ ↦ C₄ * (1 / (1 + R)) ^ s) atTop (𝓝 (C₄ * 0)) := by
      have hinv : Tendsto (fun R : ℝ ↦ 1 / (1 + R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
      have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ s) 0 :=
        (Real.continuous_rpow_const hs₀.le).continuousAt
      have hp : Tendsto (fun R : ℝ ↦ (1 / (1 + R)) ^ s) atTop (𝓝 ((0 : ℝ) ^ s)) :=
        hcont0.tendsto.comp hinv
      rw [Real.zero_rpow hs₀.ne'] at hp
      exact hp.const_mul C₄
    rw [mul_zero] at htend_0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_0)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hR_frac_le : R / (1 + R) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hR_frac_ge : (1 / 2 : ℝ) ≤ R / (1 + R) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hw_cont : ContinuousOn (fun w : ℝ ↦ w ^ (-2 * s)) (Set.uIcc (R / (1 + R)) 1) := by
      rw [Set.uIcc_of_le hR_frac_le]
      exact continuousOn_id.rpow_const
        fun (w : ℝ) (hw : w ∈ Set.Icc (R / (1 + R)) 1) ↦ Or.inl (by linarith [hw.1] : w ≠ 0)
    have h1mw_int : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (s - 1)) volume
        (R / (1 + R)) 1 := by
      have hr := (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < s - 1) (a := 0) (b := 1 - R / (1 + R))).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at hr
      exact hr.symm
    have hg_int : IntervalIntegrable g volume (R / (1 + R)) 1 :=
      h1mw_int.continuousOn_mul hw_cont
    have hnonneg : 0 ≤ ∫ w in (R / (1 + R))..1, g w := by
      refine intervalIntegral.integral_nonneg hR_frac_le fun w hw ↦ ?_
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hw.1]) _)
        (Real.rpow_nonneg (by linarith [hw.2]) _)
    have hmono : (∫ w in (R / (1 + R))..1, g w) ≤
        ∫ w in (R / (1 + R))..1, (2 : ℝ) ^ (2 * s) * (1 - w) ^ (s - 1) := by
      refine intervalIntegral.integral_mono_on hR_frac_le hg_int (h1mw_int.const_mul _)
        fun w hw ↦ ?_
      have hw_ge : (1 / 2 : ℝ) ≤ w := hR_frac_ge.trans hw.1
      have hw_pow : w ^ (-2 * s) ≤ (2 : ℝ) ^ (2 * s) := by
        calc w ^ (-2 * s)
            ≤ (1 / 2 : ℝ) ^ (-2 * s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hw_ge (by linarith)
          _ = (2 : ℝ) ^ (2 * s) := by
              rw [one_div, Real.inv_rpow zero_le_two, show (-2 * s : ℝ) = -(2 * s) by ring,
                Real.rpow_neg zero_le_two, inv_inv]
      exact mul_le_mul_of_nonneg_right hw_pow (Real.rpow_nonneg (by linarith [hw.2]) _)
    have heval : (∫ w in (R / (1 + R))..1, (2 : ℝ) ^ (2 * s) * (1 - w) ^ (s - 1)) =
        C₄ * (1 / (1 + R)) ^ s := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (s - 1)) 1, sub_self,
        show 1 - R / (1 + R) = 1 / (1 + R) by field_simp [(by linarith : 1 + R ≠ 0)]; ring,
        integral_rpow (Or.inl (by linarith : -1 < s - 1)), show s - 1 + 1 = s by ring,
        Real.zero_rpow hs₀.ne', sub_zero]
      simp only [C₄]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← heval]
    exact hmono
  have hrhs_tend : Tendsto (fun R : ℝ ↦
      ((1 + R) ^ s - 2) * (-R ^ (-2 * s) / (2 * s)) -
        (1 / 2 : ℝ) * (∫ w in (R / (1 + R))..1, g w)) atTop (𝓝 0) := by
    have h0 := htend_bdyR.sub (htend_resR.const_mul (1 / 2 : ℝ))
    simpa only [sub_zero, mul_zero] using h0
  exact tendsto_nhds_unique htend_int (hrhs_tend.congr' (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact (hzero_R R hR).symm))

/-- Exact PDE vanishing `(∂_t - Δ)^s (x_n)_+^s = 0` in `ℝ^n_+ × ℝ` for `0 < s < 1`. -/
theorem masterOperator_halfSpacePower_eq_zero {n : ℕ} [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
      FractionalHeat.masterOperator s
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfSpacePower s p.1) (x, t) = 0 := by
  intro x hx t
  let g : ℝ → ℝ := fun y ↦ (max y 0) ^ s
  have hg_tail := memWeightedLs_rpow_max_zero hs₀ hs₁
  have h1_loc : ParabolicHolder.IsLocalParabolicHolder 1 (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun q : ℝ × ℝ ↦ g q.1) := by
    refine ParabolicHolder.IsLocalParabolicHolder.of_contDiff_isOpen zero_lt_one
      (isOpen_Ioi.prod isOpen_univ) ?_
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.1 ^ s)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      contDiff_fst.contDiffOn.rpow_const_of_ne fun q hq ↦ (mem_Ioi.mp hq.1).ne'
    refine hcd.congr fun q hq ↦ ?_
    simp only [g, max_eq_left (mem_Ioi.mp hq.1).le]
  have hx₀ : 0 < lastCoord x := (mem_upperHalfSpace x).mp hx
  have hred : FractionalHeat.masterOperator s
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfSpacePower s p.1) (x, t) =
      FractionalHeat.masterOperator (E := ℝ) s (fun q : ℝ × ℝ ↦ g q.1) (lastCoord x, t) := by
    simpa only [halfSpacePower_apply] using
      masterOperator_lastCoord_eq_oneD hs₀ hs₁ hs₁ hg_tail
        isLocalParabolicHolder_halfSpacePower h1_loc ⟨hx, mem_univ t⟩ ⟨mem_Ioi.mpr hx₀, mem_univ t⟩
  rw [hred, FractionalHeat.masterOperator_timeIndependent_eq_fracLaplacianPointwise
      (E := ℝ) hs₀ hs₁ hs₁ h1_loc hg_tail ⟨mem_Ioi.mpr hx₀, mem_univ t⟩,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
  set x₀ : ℝ := lastCoord x
  let h : ℝ → ℝ := fun z ↦ (g (x₀ + z) + g (x₀ - z) - 2 * g x₀) / ‖z‖ ^ ((1 : ℝ) + 2 * s)
  let Φ : ℝ → ℝ := fun z ↦ ((1 + z) ^ s + (max (1 - z) 0) ^ s - 2) / z ^ (1 + 2 * s)
  have h_eq : ∀ z : ℝ, 0 < z → h z = x₀ ^ (-1 - s) * Φ (x₀⁻¹ * z) := fun z hz ↦ by
    have hx₀_nn : 0 ≤ x₀ := hx₀.le
    have hw_pos : 0 < x₀⁻¹ * z := mul_pos (inv_pos.mpr hx₀) hz
    have hxpz : max (x₀ + z) 0 = x₀ * (1 + x₀⁻¹ * z) := by
      have : x₀ + z = x₀ * (1 + x₀⁻¹ * z) := by field_simp [hx₀.ne']
      rw [this, max_eq_left (mul_nonneg hx₀_nn (by positivity))]
    have hxmz : max (x₀ - z) 0 = x₀ * max (1 - x₀⁻¹ * z) 0 := by
      have : x₀ - z = x₀ * (1 - x₀⁻¹ * z) := by field_simp [hx₀.ne']
      rw [this, mul_max_of_nonneg _ _ hx₀_nn, mul_zero]
    have hx₀_max : max x₀ 0 = x₀ := max_eq_left hx₀_nn
    have hnorm : ‖z‖ ^ ((1 : ℝ) + 2 * s) = (x₀ * (x₀⁻¹ * z)) ^ (1 + 2 * s) := by
      rw [Real.norm_eq_abs, abs_of_pos hz, ← mul_assoc, mul_inv_cancel₀ hx₀.ne', one_mul]
    have hr1 : (x₀ * (1 + x₀⁻¹ * z)) ^ s = x₀ ^ s * (1 + x₀⁻¹ * z) ^ s :=
      Real.mul_rpow hx₀_nn (by positivity)
    have hr2 : (x₀ * max (1 - x₀⁻¹ * z) 0) ^ s = x₀ ^ s * max (1 - x₀⁻¹ * z) 0 ^ s :=
      Real.mul_rpow hx₀_nn (le_max_right _ _)
    have hr3 : (x₀ * (x₀⁻¹ * z)) ^ (1 + 2 * s) = x₀ ^ (1 + 2 * s) * (x₀⁻¹ * z) ^ (1 + 2 * s) :=
      Real.mul_rpow hx₀_nn hw_pos.le
    simp only [h, Φ, g, hxpz, hxmz, hx₀_max, hnorm, hr1, hr2, hr3]
    have hnum_eq :
        x₀ ^ s * (1 + x₀⁻¹ * z) ^ s + x₀ ^ s * max (1 - x₀⁻¹ * z) 0 ^ s - 2 * x₀ ^ s =
          x₀ ^ s * ((1 + x₀⁻¹ * z) ^ s + max (1 - x₀⁻¹ * z) 0 ^ s - 2) := by ring
    have hp1 : x₀ ^ s / x₀ ^ (1 + 2 * s) = x₀ ^ (-1 - s) := by
      rw [← Real.rpow_sub hx₀]
      congr 1; ring
    rw [hnum_eq, ← div_mul_div_comm, hp1]
  have hint_scale : IntegrableOn (fun z : ℝ ↦ Φ (x₀⁻¹ * z)) (Set.Ioi 0) volume := by
    rw [integrableOn_Ioi_comp_mul_left_iff Φ 0 (inv_pos.mpr hx₀), mul_zero]
    exact integrableOn_halfSpacePower_oneD hs₀ hs₁
  have hint_h : IntegrableOn h (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun (Integrable.const_mul hint_scale (x₀ ^ (-1 - s)))
      (fun z hz ↦ (h_eq z (mem_Ioi.mp hz)).symm) measurableSet_Ioi
  have hint_scale_val : (∫ z in Set.Ioi (0 : ℝ), Φ (x₀⁻¹ * z)) = 0 := by
    rw [integral_comp_mul_left_Ioi Φ 0 (inv_pos.mpr hx₀), mul_zero,
      integral_Ioi_halfSpacePower_oneD hs₀ hs₁, smul_zero]
  have hint_h_val : (∫ z in Set.Ioi (0 : ℝ), h z) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ h_eq z (mem_Ioi.mp hz),
      integral_const_mul, hint_scale_val, mul_zero]
  have heven : ∀ z : ℝ, h (-z) = h z := fun z ↦ by
    simp only [h, norm_neg]
    ring_nf
  change -(MeasureTheory.fractionalKernelConst 1 (2 * s) / 2) * ∫ z : ℝ, h z = 0
  rw [integral_univ_even_eq_two_mul_Ioi heven hint_h, hint_h_val, mul_zero, mul_zero]

/-- **Remark 1.5 (Necessity of the upper bound in Theorem 1.4)**: in every nonzero dimension `n`
and for every `0 < s < 1`, `u(x, t) = (x_n)_+^s` satisfies parabolic regularity, slow growth,
`(∂_t - Δ)^s u = 0` on `ℝ^n_+ × ℝ`, `u = 0` outside `ℝ^n_+`, and `u > 0` in `ℝ^n_+`, while
violating `BddAbove`. -/
theorem remark_1_5_counterexample (n : ℕ) [NeZero n] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ halfSpacePower s p.1
    ParabolicHolder.IsLocalParabolicHolder 1 (upperHalfSpace n ×ˢ Set.univ) u ∧
      Continuous u ∧
      FractionalHeat.MemSlowlyIncreasing s u ∧
      (∀ x ∈ upperHalfSpace n, ∀ t : ℝ, FractionalHeat.masterOperator s u (x, t) = 0) ∧
      (∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, u (x, t) = 0) ∧
      (∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < u (x, t)) ∧
      ¬ BddAbove (u '' (upperHalfSpace n ×ˢ Set.univ)) := by
  refine ⟨isLocalParabolicHolder_halfSpacePower,
    (continuous_halfSpacePower hs₀).comp continuous_fst,
    memSlowlyIncreasing_halfSpacePower hs₀ hs₁, masterOperator_halfSpacePower_eq_zero hs₀ hs₁,
    fun x hx _ ↦ halfSpacePower_eq_zero hs₀ hx, fun x hx _ ↦ halfSpacePower_pos hx,
    not_bddAbove_halfSpacePower_spacetime hs₀⟩

end

end Papers.arxiv_2304_07888
