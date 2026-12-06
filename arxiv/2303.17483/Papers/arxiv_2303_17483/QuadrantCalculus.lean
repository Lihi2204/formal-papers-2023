/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Interior Quadrant Calculus and Moving-Endpoint Interval Integrals

This module provides interior Fréchet-derivative identifications, Schwarz–Clairaut symmetry of mixed
second partial derivatives on `openQuadrant`, and differentiation and continuity lemmas for
parameter-dependent interval integrals with moving endpoints `t ↦ ∫ x in b t..c t, K (t, x)`.

## Main declarations

* `Papers.arxiv_2303_17483.partialT_eq_fderiv_open`,
  `Papers.arxiv_2303_17483.partialX_eq_fderiv_open`: agreement of `partialT` and `partialX` with
  interior Fréchet derivatives on `openQuadrant`.
* `Papers.arxiv_2303_17483.hasDerivAt_t_of_contDiffOn`,
  `Papers.arxiv_2303_17483.hasDerivAt_x_of_contDiffOn`,
  `Papers.arxiv_2303_17483.hasDerivAt_partialT_t`,
  `Papers.arxiv_2303_17483.hasDerivAt_partialX_x`,
  `Papers.arxiv_2303_17483.hasDerivAt_partialX_t_eq_partialT_x`: slice differentiability and
  Schwarz–Clairaut symmetry of mixed derivatives on `openQuadrant`.
* `Papers.arxiv_2303_17483.hasDerivAt_intervalIntegral_moving`,
  `Papers.arxiv_2303_17483.continuousOn_intervalIntegral_moving`: differentiation and
  continuity of interval integrals with moving endpoints.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  analytic calculus prerequisites for the characteristic-cone energy identity and energy
  conservation.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section Helpers

/-- On `openQuadrant`, `partialT u` agrees with `fderiv ℝ u p (1, 0)`. -/
theorem partialT_eq_fderiv_open {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ openQuadrant) :
    partialT u p = fderiv ℝ u p (1, 0) := by
  have h1 : ContDiffOn ℝ 1 u closedQuadrant := hu.of_le (by norm_num)
  rw [partialT_eq_fderivWithin h1 (openQuadrant_subset_closedQuadrant hp)]
  have hmem : closedQuadrant ∈ 𝓝 p :=
    mem_of_superset (isOpen_openQuadrant.mem_nhds hp) openQuadrant_subset_closedQuadrant
  rw [fderivWithin_of_mem_nhds hmem]

/-- On `openQuadrant`, `partialX u` agrees with `fderiv ℝ u p (0, 1)`. -/
theorem partialX_eq_fderiv_open {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ openQuadrant) :
    partialX u p = fderiv ℝ u p (0, 1) := by
  have h1 : ContDiffOn ℝ 1 u closedQuadrant := hu.of_le (by norm_num)
  rw [partialX_eq_fderivWithin h1 (openQuadrant_subset_closedQuadrant hp)]
  have hmem : closedQuadrant ∈ 𝓝 p :=
    mem_of_superset (isOpen_openQuadrant.mem_nhds hp) openQuadrant_subset_closedQuadrant
  rw [fderivWithin_of_mem_nhds hmem]

/-- For `u ∈ C²(Q̄)` and `(t, x) ∈ Q`, `s ↦ u (s, x)` has derivative `partialT u (t, x)` at `t`. -/
theorem hasDerivAt_t_of_contDiffOn {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s ↦ u (s, x)) (partialT u (t, x)) t := by
  have h1 : ContDiffOn ℝ 1 u closedQuadrant := hu.of_le (by norm_num)
  have hp : (t, x) ∈ closedQuadrant := mem_closedQuadrant.mpr ⟨ht.le, hx.le⟩
  have hd := hasDerivWithinAt_partialT h1 hp
  rw [← partialT_eq_fderivWithin h1 hp] at hd
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- For `u ∈ C²(Q̄)` and `(t, x) ∈ Q`, `y ↦ u (t, y)` has derivative `partialX u (t, x)` at `x`. -/
theorem hasDerivAt_x_of_contDiffOn {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun y ↦ u (t, y)) (partialX u (t, x)) x := by
  have h1 : ContDiffOn ℝ 1 u closedQuadrant := hu.of_le (by norm_num)
  have hp : (t, x) ∈ closedQuadrant := mem_closedQuadrant.mpr ⟨ht.le, hx.le⟩
  have hd := hasDerivWithinAt_partialX h1 hp
  rw [← partialX_eq_fderivWithin h1 hp] at hd
  exact hd.hasDerivAt (Ici_mem_nhds hx)

/-- For `u ∈ C²(Q̄)` and `(t, x) ∈ Q`, `s ↦ partialT u (s, x)` has derivative
`partialTT u (t, x)`. -/
theorem hasDerivAt_partialT_t {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s ↦ partialT u (s, x)) (partialTT u (t, x)) t := by
  have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu
  have hpt : ContDiffOn ℝ 1 (partialT u) closedQuadrant := contDiffOn_partialT h2
  have hp : (t, x) ∈ closedQuadrant := mem_closedQuadrant.mpr ⟨ht.le, hx.le⟩
  have hd : HasDerivWithinAt (fun s ↦ partialT u (s, x))
      (fderivWithin ℝ (partialT u) closedQuadrant (t, x) (1, 0)) (Set.Ici 0) t := by
    have hfd := (hpt.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, 0) (Set.Ici 0) t :=
      (hasDerivWithinAt_id t (Set.Ici 0)).prodMk (hasDerivWithinAt_const t (Set.Ici 0) x)
    exact hfd.comp_hasDerivWithinAt t hline (fun s hs ↦ mem_closedQuadrant.mpr ⟨hs, hx.le⟩)
  have heq : partialTT u (t, x) = fderivWithin ℝ (partialT u) closedQuadrant (t, x) (1, 0) := by
    rw [partialTT_def]
    exact hd.derivWithin ((uniqueDiffOn_Ici 0) t ht.le)
  rw [← heq] at hd
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- For `u ∈ C²(Q̄)` and `(t, x) ∈ Q`, `y ↦ partialX u (t, y)` has derivative
`partialXX u (t, x)`. -/
theorem hasDerivAt_partialX_x {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun y ↦ partialX u (t, y)) (partialXX u (t, x)) x := by
  have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu
  have hpx : ContDiffOn ℝ 1 (partialX u) closedQuadrant := contDiffOn_partialX h2
  have hp : (t, x) ∈ closedQuadrant := mem_closedQuadrant.mpr ⟨ht.le, hx.le⟩
  have hd : HasDerivWithinAt (fun y ↦ partialX u (t, y))
      (fderivWithin ℝ (partialX u) closedQuadrant (t, x) (0, 1)) (Set.Ici 0) x := by
    have hfd := (hpx.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) (Set.Ici 0) x :=
      (hasDerivAt_const x t).hasDerivWithinAt.prodMk (hasDerivWithinAt_id x (Set.Ici 0))
    exact hfd.comp_hasDerivWithinAt x hline (fun y hy ↦ mem_closedQuadrant.mpr ⟨ht.le, hy⟩)
  have heq : partialXX u (t, x) = fderivWithin ℝ (partialX u) closedQuadrant (t, x) (0, 1) := by
    rw [partialXX_def]
    exact hd.derivWithin ((uniqueDiffOn_Ici 0) x hx.le)
  rw [← heq] at hd
  exact hd.hasDerivAt (Ici_mem_nhds hx)

/-- Mixed derivative symmetry on `openQuadrant`: `∂_t (∂_x u) (t, x) = ∂_x (∂_t u) (t, x)`. -/
theorem hasDerivAt_partialX_t_eq_partialT_x {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u closedQuadrant) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∃ m : ℝ,
      HasDerivAt (fun s ↦ partialX u (s, x)) m t ∧
      HasDerivAt (fun y ↦ partialT u (t, y)) m x := by
  have huOpen : ContDiffOn ℝ 2 u openQuadrant := hu.mono openQuadrant_subset_closedQuadrant
  have hca : ContDiffAt ℝ 2 u (t, x) :=
    huOpen.contDiffAt (isOpen_openQuadrant.mem_nhds (mem_openQuadrant.mpr ⟨ht, hx⟩))
  have hsymm : IsSymmSndFDerivAt ℝ u (t, x) := hca.isSymmSndFDerivAt (by simp)
  have hfd_f : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (t, x)) (t, x) :=
    ((hca.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hdt_x : HasDerivAt (fun s ↦ partialX u (s, x))
      (fderiv ℝ (fderiv ℝ u) (t, x) (1, 0) (0, 1)) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hclm : HasFDerivAt (fun p ↦ fderiv ℝ u p (0, 1))
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) ∘L fderiv ℝ (fderiv ℝ u) (t, x))
        (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, x) hfd_f
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ u (s, x) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (t, x) (1, 0) (0, 1)) t := by
      simpa [Function.comp_def] using hclm.comp_hasDerivAt t hline
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact partialX_eq_fderiv_open hu (mem_openQuadrant.mpr ⟨hs, hx⟩)
  have hdx_t : HasDerivAt (fun y ↦ partialT u (t, y))
      (fderiv ℝ (fderiv ℝ u) (t, x) (0, 1) (1, 0)) x := by
    have hline : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have hclm : HasFDerivAt (fun p ↦ fderiv ℝ u p (1, 0))
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) ∘L fderiv ℝ (fderiv ℝ u) (t, x))
        (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, x) hfd_f
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ u (t, y) (1, 0))
        (fderiv ℝ (fderiv ℝ u) (t, x) (0, 1) (1, 0)) x := by
      simpa [Function.comp_def] using hclm.comp_hasDerivAt x hline
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact partialT_eq_fderiv_open hu (mem_openQuadrant.mpr ⟨ht, hy⟩)
  refine ⟨fderiv ℝ (fderiv ℝ u) (t, x) (1, 0) (0, 1), hdt_x, ?_⟩
  rw [hsymm.eq (1, 0) (0, 1)]
  exact hdx_t

/-- Differentiating `t ↦ ∫ x in c t₀..c t, K (t, x)` at `t₀`. -/
private lemma hasDerivAt_integral_at_endpoint {K : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ContinuousOn K U) {c : ℝ → ℝ} {c' t₀ : ℝ}
    (hc : HasDerivAt c c' t₀) (hmem : (t₀, c t₀) ∈ U) :
    HasDerivAt (fun t ↦ ∫ x in c t₀..c t, K (t, x)) (c' * K (t₀, c t₀)) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [intervalIntegral.integral_same]
  simp only [sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hUball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hmem)
  set η : ℝ := ε / (2 * (|c'| + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hK_at : ContinuousAt K (t₀, c t₀) := hK.continuousAt (hU.mem_nhds hmem)
  obtain ⟨δ₁, hδ₁, hKball⟩ := Metric.continuousAt_iff.mp hK_at η hη
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hcc := hasDerivAt_iff_isLittleO_nhds_zero.mp hc
  set η₂ : ℝ := ε / (2 * (|K (t₀, c t₀)| + 1))
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  have hc_o2 := (Asymptotics.isLittleO_iff.mp hcc) hη₂
  have hc_o1 := (Asymptotics.isLittleO_iff.mp hcc) zero_lt_one
  have hadd_cont : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
    have h1 : ContinuousAt (fun h : ℝ ↦ t₀ + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa using h1.tendsto
  have hc_ball : ∀ᶠ h in 𝓝 (0 : ℝ), dist (c (t₀ + h)) (c t₀) < δ :=
    (hc.continuousAt.tendsto.comp hadd_cont).eventually (Metric.ball_mem_nhds (c t₀) hδ)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, hc_ball, hc_o1, hc_o2] with
      h hh hcb ho1 ho2
  have hhδ : |h| < δ := by simpa [Real.dist_eq] using hh
  have hcδ : |c (t₀ + h) - c t₀| < δ := by simpa [Real.dist_eq] using hcb
  have h_in_ball : ∀ x ∈ Set.uIcc (c t₀) (c (t₀ + h)),
      dist (t₀ + h, x) (t₀, c t₀) < δ := by
    intro x hx
    have hx_le : |x - c t₀| ≤ |c (t₀ + h) - c t₀| := by
      rcases le_total (c t₀) (c (t₀ + h)) with hle | hle
      · rw [Set.uIcc_of_le hle] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hx.2]
      · rw [Set.uIcc_of_ge hle] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hx.1]
    exact max_lt (by simpa [Real.dist_eq] using hhδ)
      ((Real.dist_eq x (c t₀) ▸ hx_le).trans_lt hcδ)
  have hK_uIcc : ContinuousOn (fun x ↦ K (t₀ + h, x)) (Set.uIcc (c t₀) (c (t₀ + h))) :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hUball ((h_in_ball x hx).trans_le (min_le_left _ _))
  have hint : IntervalIntegrable (fun x ↦ K (t₀ + h, x)) volume (c t₀) (c (t₀ + h)) :=
    hK_uIcc.intervalIntegrable
  have hdiff_bound :
      ‖(∫ x in c t₀..c (t₀ + h), K (t₀ + h, x)) -
          (c (t₀ + h) - c t₀) * K (t₀, c t₀)‖ ≤
        η * |c (t₀ + h) - c t₀| := by
    have hconst : (c (t₀ + h) - c t₀) * K (t₀, c t₀) =
        ∫ _ in c t₀..c (t₀ + h), K (t₀, c t₀) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c t₀) (b := c (t₀ + h)) (C := η)
      (f := fun x ↦ K (t₀ + h, x) - K (t₀, c t₀)) fun x hx ↦ by
      have hx' : x ∈ Set.uIcc (c t₀) (c (t₀ + h)) := Set.uIoc_subset_uIcc hx
      have hdist := hKball ((h_in_ball x hx').trans_le (min_le_right _ _))
      simpa [Real.dist_eq] using hdist.le
    simpa [Real.norm_eq_abs] using hle
  have ho1' : |c (t₀ + h) - c t₀ - c' * h| ≤ 1 * |h| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using ho1
  have ho2' : |c (t₀ + h) - c t₀ - c' * h| ≤ η₂ * |h| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using ho2
  have h_c_abs : |c (t₀ + h) - c t₀| ≤ (|c'| + 1) * |h| := by
    calc
      |c (t₀ + h) - c t₀| = |(c (t₀ + h) - c t₀ - c' * h) + c' * h| := by ring_nf
      _ ≤ |c (t₀ + h) - c t₀ - c' * h| + |c' * h| := abs_add_le _ _
      _ ≤ 1 * |h| + |c'| * |h| := by
        rw [abs_mul]
        exact add_le_add ho1' le_rfl
      _ = (|c'| + 1) * |h| := by ring
  have h_err2 : |((c (t₀ + h) - c t₀) * K (t₀, c t₀)) - (c' * K (t₀, c t₀)) * h| ≤
      (ε / 2) * |h| := by
    have heq : (c (t₀ + h) - c t₀) * K (t₀, c t₀) - (c' * K (t₀, c t₀)) * h =
        (c (t₀ + h) - c t₀ - c' * h) * K (t₀, c t₀) := by ring
    rw [heq, abs_mul]
    calc
      |c (t₀ + h) - c t₀ - c' * h| * |K (t₀, c t₀)|
          ≤ (η₂ * |h|) * |K (t₀, c t₀)| := mul_le_mul_of_nonneg_right ho2' (abs_nonneg _)
      _ = (ε / 2) * (|K (t₀, c t₀)| / (|K (t₀, c t₀)| + 1)) * |h| := by
        dsimp [η₂]
        have hpos : |K (t₀, c t₀)| + 1 ≠ 0 := by positivity
        field_simp [hpos]
      _ ≤ (ε / 2) * 1 * |h| := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg (K (t₀, c t₀))])
      _ = (ε / 2) * |h| := by ring
  have h_err1 : η * |c (t₀ + h) - c t₀| ≤ (ε / 2) * |h| := by
    calc
      η * |c (t₀ + h) - c t₀| ≤ η * ((|c'| + 1) * |h|) := mul_le_mul_of_nonneg_left h_c_abs hη.le
      _ = (ε / 2) * |h| := by
        dsimp [η]
        have hpos : |c'| + 1 ≠ 0 := by positivity
        field_simp [hpos]
  simp only [Real.norm_eq_abs, smul_eq_mul] at hdiff_bound ⊢
  calc
    |(∫ x in c t₀..c (t₀ + h), K (t₀ + h, x)) - h * (c' * K (t₀, c t₀))|
        = |((∫ x in c t₀..c (t₀ + h), K (t₀ + h, x)) - (c (t₀ + h) - c t₀) * K (t₀, c t₀)) +
            ((c (t₀ + h) - c t₀) * K (t₀, c t₀) - (c' * K (t₀, c t₀)) * h)| := by ring_nf
    _ ≤ |(∫ x in c t₀..c (t₀ + h), K (t₀ + h, x)) - (c (t₀ + h) - c t₀) * K (t₀, c t₀)| +
          |(c (t₀ + h) - c t₀) * K (t₀, c t₀) - (c' * K (t₀, c t₀)) * h| := abs_add_le _ _
    _ ≤ η * |c (t₀ + h) - c t₀| + (ε / 2) * |h| := add_le_add hdiff_bound h_err2
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add h_err1 le_rfl
    _ = ε * |h| := by ring

/-- Differentiation of `t ↦ ∫ x in b t..c t, K (t, x)` where `K` is `C¹` on an open set containing
`{t₀} × [b t₀, c t₀]` and `b, c` are differentiable at `t₀`. -/
theorem hasDerivAt_intervalIntegral_moving {K : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ContDiffOn ℝ 1 K U) {b c : ℝ → ℝ} {b' c' t₀ : ℝ}
    (hb : HasDerivAt b b' t₀) (hc : HasDerivAt c c' t₀)
    (hsub : ∀ x ∈ Set.uIcc (b t₀) (c t₀), (t₀, x) ∈ U) :
    HasDerivAt (fun t ↦ ∫ x in b t..c t, K (t, x))
      ((∫ x in b t₀..c t₀, fderiv ℝ K (t₀, x) (1, 0)) +
        c' * K (t₀, c t₀) - b' * K (t₀, b t₀)) t₀ := by
  have hsub' : {t₀} ×ˢ Set.uIcc (b t₀) (c t₀) ⊆ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact hsub x hx
  have hfixed := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hK hsub').2
  have htop :=
    hasDerivAt_integral_at_endpoint hU hK.continuousOn hc (hsub (c t₀) Set.right_mem_uIcc)
  have hbot :=
    hasDerivAt_integral_at_endpoint hU hK.continuousOn hb (hsub (b t₀) Set.left_mem_uIcc)
  have hcomb := (hfixed.add htop).sub hbot
  obtain ⟨u, v, huo, _, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU hsub'
  have htu : u ∈ 𝓝 t₀ := huo.mem_nhds (hu (Set.mem_singleton t₀))
  obtain ⟨δb, hδb, hball_b⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (b t₀) Set.left_mem_uIcc))
  obtain ⟨δc, hδc, hball_c⟩ :=
    Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (c t₀) Set.right_mem_uIcc))
  have hb_near : ∀ᶠ t in 𝓝 t₀, dist t t₀ < δb ∧ dist (b t) (b t₀) < δb :=
    Filter.Eventually.and (Metric.ball_mem_nhds t₀ hδb)
      (hb.continuousAt.eventually (Metric.ball_mem_nhds (b t₀) hδb))
  have hc_near : ∀ᶠ t in 𝓝 t₀, dist t t₀ < δc ∧ dist (c t) (c t₀) < δc :=
    Filter.Eventually.and (Metric.ball_mem_nhds t₀ hδc)
      (hc.continuousAt.eventually (Metric.ball_mem_nhds (c t₀) hδc))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [htu, hb_near, hc_near] with t ht ⟨htb, hbb⟩ ⟨htc, hcc⟩
  have hK_mid : IntervalIntegrable (fun x ↦ K (t, x)) volume (b t₀) (c t₀) :=
    (hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ huv ⟨ht, hv hx⟩).intervalIntegrable
  have hK_bot : IntervalIntegrable (fun x ↦ K (t, x)) volume (b t₀) (b t) := by
    refine (hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hball_b ?_).intervalIntegrable
    have hxb : dist x (b t₀) < δb := by
      have hle : |x - b t₀| ≤ |b t - b t₀| := by
        rcases le_total (b t₀) (b t) with hle | hle
        · rw [Set.uIcc_of_le hle] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hx.2]
        · rw [Set.uIcc_of_ge hle] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hx.1]
      exact (Real.dist_eq x (b t₀) ▸ hle).trans_lt (by simpa [Real.dist_eq] using hbb)
    exact max_lt htb hxb
  have hK_top : IntervalIntegrable (fun x ↦ K (t, x)) volume (c t₀) (c t) := by
    refine (hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hball_c ?_).intervalIntegrable
    have hxc : dist x (c t₀) < δc := by
      have hle : |x - c t₀| ≤ |c t - c t₀| := by
        rcases le_total (c t₀) (c t) with hle | hle
        · rw [Set.uIcc_of_le hle] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hx.2]
        · rw [Set.uIcc_of_ge hle] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hx.1]
      exact (Real.dist_eq x (c t₀) ▸ hle).trans_lt (by simpa [Real.dist_eq] using hcc)
    exact max_lt htc hxc
  have h1 := intervalIntegral.integral_add_adjacent_intervals hK_mid hK_top
  have h2 := intervalIntegral.integral_add_adjacent_intervals hK_bot.symm (hK_mid.trans hK_top)
  have hrev := intervalIntegral.integral_symm (f := fun x ↦ K (t, x)) (μ := volume) (a := b t₀)
    (b := b t)
  dsimp only [Function.comp_def, Pi.add_apply, Pi.sub_apply]
  rw [← h2, hrev, ← h1]
  ring

/-- Continuity of `t ↦ ∫ x in b t..c t, K (t, x)` on `[0, T]` when `b, c : ℝ → ℝ` are continuous
and map `[0, T]` into `[0, X]` and `K` is continuous on `[0, T] × [0, X]`. -/
theorem continuousOn_intervalIntegral_moving {K : ℝ × ℝ → ℝ} {T X : ℝ}
    (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hK : ContinuousOn K (Set.Icc 0 T ×ˢ Set.Icc 0 X))
    {b c : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T)) (hc : ContinuousOn c (Set.Icc 0 T))
    (hb_mem : ∀ t ∈ Set.Icc 0 T, b t ∈ Set.Icc 0 X)
    (hc_mem : ∀ t ∈ Set.Icc 0 T, c t ∈ Set.Icc 0 X) :
    ContinuousOn (fun t ↦ ∫ x in b t..c t, K (t, x)) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hT⟩, ⟨le_rfl, hX⟩⟩)
  have huc : UniformContinuousOn K (Set.Icc 0 T ×ˢ Set.Icc 0 X) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK
  obtain ⟨δ₁, hδ₁, hKuc⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (4 * (X + 1))) (div_pos hε (by positivity))
  have hb_at := Metric.continuousOn_iff.mp hb t₀ ht₀ (min δ₁ (ε / (4 * (M + 1))))
    (lt_min hδ₁ (div_pos hε (by positivity)))
  have hc_at := Metric.continuousOn_iff.mp hc t₀ ht₀ (min δ₁ (ε / (4 * (M + 1))))
    (lt_min hδ₁ (div_pos hε (by positivity)))
  obtain ⟨δb, hδb, hbd⟩ := hb_at
  obtain ⟨δc, hδc, hcd⟩ := hc_at
  refine ⟨min δ₁ (min δb δc), lt_min hδ₁ (lt_min hδb hδc), fun t ht hdist ↦ ?_⟩
  have hdt1 : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdt_b : dist t t₀ < δb := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdt_c : dist t t₀ < δc := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbb := hbd t ht hdt_b
  have hcc := hcd t ht hdt_c
  have hI_mid : IntervalIntegrable (fun x ↦ K (t, x)) volume (b t₀) (c t₀) :=
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨ht, (convex_Icc 0 X).ordConnected.uIcc_subset (hb_mem t₀ ht₀) (hc_mem t₀ ht₀)
        hx⟩).intervalIntegrable
  have hI_mid0 : IntervalIntegrable (fun x ↦ K (t₀, x)) volume (b t₀) (c t₀) :=
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨ht₀, (convex_Icc 0 X).ordConnected.uIcc_subset (hb_mem t₀ ht₀) (hc_mem t₀ ht₀)
        hx⟩).intervalIntegrable
  have hI_bot : IntervalIntegrable (fun x ↦ K (t, x)) volume (b t₀) (b t) :=
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨ht, (convex_Icc 0 X).ordConnected.uIcc_subset (hb_mem t₀ ht₀) (hb_mem t ht)
        hx⟩).intervalIntegrable
  have hI_top : IntervalIntegrable (fun x ↦ K (t, x)) volume (c t₀) (c t) :=
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨ht, (convex_Icc 0 X).ordConnected.uIcc_subset (hc_mem t₀ ht₀) (hc_mem t ht)
        hx⟩).intervalIntegrable
  have hsplit : (∫ x in b t..c t, K (t, x)) - (∫ x in b t₀..c t₀, K (t₀, x)) =
      ((∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)) +
        (∫ x in c t₀..c t, K (t, x))) - (∫ x in b t₀..b t, K (t, x)) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals hI_mid hI_top
    have ha2 := intervalIntegral.integral_add_adjacent_intervals hI_bot.symm (hI_mid.trans hI_top)
    have hsub := intervalIntegral.integral_sub hI_mid hI_mid0
    have hrev := intervalIntegral.integral_symm (f := fun x ↦ K (t, x)) (μ := volume) (a := b t₀)
      (b := b t)
    linarith [ha1, ha2, hsub, hrev]
  have hterm1 : |∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)| ≤ ε / 4 := by
    have hbd_uc := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b t₀) (b := c t₀) (C := ε / (4 * (X + 1)))
      (f := fun x ↦ K (t, x) - K (t₀, x)) fun x hx ↦ by
      have hx' := (convex_Icc 0 X).ordConnected.uIcc_subset (hb_mem t₀ ht₀) (hc_mem t₀ ht₀)
        (Set.uIoc_subset_uIcc hx)
      have hdist_pt : dist (t, x) (t₀, x) < δ₁ := by
        simpa [Prod.dist_eq, dist_self] using hdt1
      have := hKuc (t, x) ⟨ht, hx'⟩ (t₀, x) ⟨ht₀, hx'⟩ hdist_pt
      simpa [Real.dist_eq] using this.le
    have hlen : |c t₀ - b t₀| ≤ X := by
      have h1 := hb_mem t₀ ht₀
      have h2 := hc_mem t₀ ht₀
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc
      |∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)|
          ≤ (ε / (4 * (X + 1))) * |c t₀ - b t₀| := by simpa [Real.norm_eq_abs] using hbd_uc
      _ ≤ (ε / (4 * (X + 1))) * X :=
        mul_le_mul_of_nonneg_left hlen (div_nonneg hε.le (by positivity))
      _ = (ε / 4) * (X / (X + 1)) := by
        have hxpos : X + 1 ≠ 0 := by positivity
        field_simp [hxpos]
      _ ≤ (ε / 4) * 1 := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith)
      _ = ε / 4 := mul_one _
  have hterm2 : |∫ x in c t₀..c t, K (t, x)| ≤ ε / 4 := by
    have hbd_top := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c t₀) (b := c t) (C := M) (f := fun x ↦ K (t, x)) fun x hx ↦ by
      have hx' := (convex_Icc 0 X).ordConnected.uIcc_subset (hc_mem t₀ ht₀) (hc_mem t ht)
        (Set.uIoc_subset_uIcc hx)
      exact hM (t, x) ⟨ht, hx'⟩
    have hc_le : |c t - c t₀| ≤ ε / (4 * (M + 1)) := by
      simpa [Real.dist_eq] using (hcc.trans_le (min_le_right _ _)).le
    calc
      |∫ x in c t₀..c t, K (t, x)| ≤ M * |c t - c t₀| := by
        simpa [Real.norm_eq_abs] using hbd_top
      _ ≤ M * (ε / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hc_le hM0
      _ = (ε / 4) * (M / (M + 1)) := by
        have hmpos : M + 1 ≠ 0 := by positivity
        field_simp [hmpos]
      _ ≤ (ε / 4) * 1 := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith)
      _ = ε / 4 := mul_one _
  have hterm3 : |∫ x in b t₀..b t, K (t, x)| ≤ ε / 4 := by
    have hbd_bot := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b t₀) (b := b t) (C := M) (f := fun x ↦ K (t, x)) fun x hx ↦ by
      have hx' := (convex_Icc 0 X).ordConnected.uIcc_subset (hb_mem t₀ ht₀) (hb_mem t ht)
        (Set.uIoc_subset_uIcc hx)
      exact hM (t, x) ⟨ht, hx'⟩
    have hb_le : |b t - b t₀| ≤ ε / (4 * (M + 1)) := by
      simpa [Real.dist_eq] using (hbb.trans_le (min_le_right _ _)).le
    calc
      |∫ x in b t₀..b t, K (t, x)| ≤ M * |b t - b t₀| := by
        simpa [Real.norm_eq_abs] using hbd_bot
      _ ≤ M * (ε / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hb_le hM0
      _ = (ε / 4) * (M / (M + 1)) := by
        have hmpos : M + 1 ≠ 0 := by positivity
        field_simp [hmpos]
      _ ≤ (ε / 4) * 1 := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith)
      _ = ε / 4 := mul_one _
  rw [Real.dist_eq, hsplit]
  have htri :
      |((∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)) + (∫ x in c t₀..c t, K (t, x))) -
          (∫ x in b t₀..b t, K (t, x))| ≤
        |∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)| +
          |∫ x in c t₀..c t, K (t, x)| + |∫ x in b t₀..b t, K (t, x)| := by
    calc
      |((∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)) + (∫ x in c t₀..c t, K (t, x))) -
          (∫ x in b t₀..b t, K (t, x))|
          ≤ |(∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)) + (∫ x in c t₀..c t, K (t, x))| +
              |∫ x in b t₀..b t, K (t, x)| := abs_sub _ _
      _ ≤ |∫ x in b t₀..c t₀, K (t, x) - K (t₀, x)| + |∫ x in c t₀..c t, K (t, x)| +
            |∫ x in b t₀..b t, K (t, x)| := add_le_add (abs_add_le _ _) le_rfl
  linarith [htri, hterm1, hterm2, hterm3, hε]

end Helpers

end Papers.arxiv_2303_17483
