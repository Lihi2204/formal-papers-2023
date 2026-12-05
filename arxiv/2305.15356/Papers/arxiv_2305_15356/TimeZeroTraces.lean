module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.TimeZeroPrincipalValue
public import Papers.arxiv_2305_15356.TimeZeroPoissonLimit
public import Papers.arxiv_2305_15356.TimeZeroCircleL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hilbert Principal-Value Limits, Slit Continuity, and Vortex-Sheet Traces of $v_\alpha$

Formalization under standard Lean axioms of the anharmonic Hilbert-kernel principal-value limits
(`\eqref{anharm}`), off-slit coordinate integral representations, two-sided boundary continuity up
to $\Sigma \setminus \{0\}$, and steady slit vortex-sheet verification from Section 3
(`\label{trzy}`, Proposition 3.1 `\label{wlasnosci}`) of Bieganowski–Cieślak–Siemianowski
(`arXiv:2305.15356`):

* Joint and vertical two-sided anharmonic Hilbert-kernel principal-value limits
  (`tendsto_timeZero_anharm_joint`, `tendsto_timeZero_anharm`, `\eqref{anharm}`).
* Off-slit Cartesian coordinate integral formulas
  (`timeZeroVelocity_coord_zero_of_snd_ne_zero`, `timeZeroVelocity_coord_one_of_snd_ne_zero`).
* Two-sided slit boundary continuity (`timeZeroVelocity_continuousOn_upper`,
  `timeZeroVelocity_continuousOn_lower`) and steady vortex-sheet structure
  (`timeZeroVelocity_slitVortexSheet`, Proposition 3.1).

## Source correspondence

* Section 3, Proposition 3.1, `\eqref{anharm}`:
  `tendsto_timeZero_anharm_joint`, `tendsto_timeZero_anharm`,
  `timeZeroVelocity_continuousOn_upper`, `timeZeroVelocity_continuousOn_lower`,
  `timeZeroVelocity_slitVortexSheet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Interval Real

/-! ### Anharmonic Hilbert-kernel principal-value limits (`\eqref{anharm}`) -/

private lemma anharm_mid_integral_bound {α s₀ ε x₁ x₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs₀ : 0 < s₀) (hε0 : 0 < ε) (hε_lt : ε < s₀ / 4)
    (hx₁ : |x₁ - s₀| < ε / 2) (hx₂ : x₂ ≠ 0) :
    |∫ s in Ioc (x₁ - ε) (x₁ + ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)| ≤
      (2 * (1 - α) * (s₀ / 2) ^ (α - 2)) * ε := by
  have hx₁_bounds := abs_lt.mp hx₁
  have hlow_s₀ : s₀ / 2 < x₁ - ε := by linarith
  have hhigh_s₀ : x₁ + ε < 2 * s₀ := by linarith
  have hsplit : Ioc (x₁ - ε) (x₁ + ε) = Ioc (x₁ - ε) x₁ ∪ Ioc x₁ (x₁ + ε) :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hint_all := integrableOn_timeZero_anharm_Ioi (x₁ := x₁) hα0 hα1 hx₂
  have hsub_all : Ioc (x₁ - ε) (x₁ + ε) ⊆ Ioi (0 : ℝ) := fun _ hs ↦ lt_trans (by linarith) hs.1
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_all.mono_set ((hsplit ▸ subset_union_left).trans hsub_all))
    (hint_all.mono_set ((hsplit ▸ subset_union_right).trans hsub_all))]
  have hrefl :
      (∫ s in Ioc x₁ (x₁ + ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)) =
      -∫ s in Ioo (x₁ - ε) x₁, (x₁ - s) * (2 * x₁ - s) ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2) := by
    have himg : (fun s : ℝ ↦ 2 * x₁ - s) '' Ioo (x₁ - ε) x₁ = Ioo x₁ (x₁ + ε) := by
      ext t; simp only [mem_image, mem_Ioo]
      exact ⟨by rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ht ↦ ⟨2 * x₁ - t, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hderiv : ∀ s ∈ Ioo (x₁ - ε) x₁,
        HasDerivWithinAt (fun u : ℝ ↦ 2 * x₁ - u) (-1) (Ioo (x₁ - ε) x₁) s := fun s _ ↦ by
      simpa using ((hasDerivAt_id s).const_sub (2 * x₁)).hasDerivWithinAt
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
        (fun _ _ _ _ h ↦ by linarith), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have h1 : x₁ - (2 * x₁ - s) = -(x₁ - s) := by ring
    have h2 : (-(x₁ - s)) ^ 2 + x₂ ^ 2 = (x₁ - s) ^ 2 + x₂ ^ 2 := by ring
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, h1, h2]; ring
  have hint_refl : IntegrableOn
      (fun s : ℝ ↦ (x₁ - s) * (2 * x₁ - s) ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
      (Ioo (x₁ - ε) x₁) :=
    (ContinuousOn.div
      ((continuousOn_const.sub continuousOn_id).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s (hs : s ∈ Icc (x₁ - ε) x₁) ↦
            Or.inl (by change 2 * x₁ - s ≠ 0; linarith [hs.1, hs.2])))
      (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const)
      (fun _ _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero hx₂)).ne')).integrableOn_Icc.mono_set
        (Ioo_subset_Ioc_self.trans Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, hrefl, ← sub_eq_add_neg,
    ← integral_sub
      (hint_all.mono_set (Ioo_subset_Ioc_self.trans ((hsplit ▸ subset_union_left).trans hsub_all)))
      hint_refl]
  let K₀ : ℝ := (1 - α) * (s₀ / 2) ^ (α - 2)
  have hderiv : ∀ t ∈ Icc (s₀ / 2) (2 * s₀),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * t ^ (α - 2))
        (Icc (s₀ / 2) (2 * s₀)) t := by
    intro t ht
    have hd := Real.hasDerivAt_rpow_const (p := α - 1)
      (Or.inl (lt_of_lt_of_le (half_pos hs₀) ht.1).ne')
    rw [show α - 1 - 1 = α - 2 by ring] at hd; exact hd.hasDerivWithinAt
  have hbound_g' : ∀ t ∈ Icc (s₀ / 2) (2 * s₀), ‖(α - 1) * t ^ (α - 2)‖ ≤ K₀ := by
    intro t ht; have ht0 : 0 < t := lt_of_lt_of_le (half_pos hs₀) ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith : α - 1 < 0),
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), neg_sub]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hs₀) ht.1 (by linarith : α - 2 ≤ 0)) (by linarith)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((hint_all.mono_set
      (Ioo_subset_Ioc_self.trans ((hsplit ▸ subset_union_left).trans hsub_all))).sub hint_refl).norm
    (integrableOn_const (μ := volume) (hs := measure_Ioo_lt_top.ne) (C := 2 * K₀))
    measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_)
  · have hsub_pos : 0 < x₁ - s := by linarith [hs.2]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound_g'
      (convex_Icc _ _) (x := 2 * x₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (y := s) ⟨(lt_trans hlow_s₀ hs.1).le, by linarith [hs.2]⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show |s - (2 * x₁ - s)| = 2 * (x₁ - s) by rw [abs_of_neg (by linarith [hs.2])]; ring] at hlip
    have hfact : (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2) -
        (x₁ - s) * (2 * x₁ - s) ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2) =
        ((x₁ - s) / ((x₁ - s) ^ 2 + x₂ ^ 2)) *
          (s ^ (α - 1) - (2 * x₁ - s) ^ (α - 1)) := by ring
    have hden_pos : 0 < (x₁ - s) ^ 2 + x₂ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx₂)
    rw [Real.norm_eq_abs, Pi.sub_apply, hfact, abs_mul, abs_of_pos (div_pos hsub_pos hden_pos)]
    have hquot_le : (x₁ - s) / ((x₁ - s) ^ 2 + x₂ ^ 2) ≤ (x₁ - s)⁻¹ := by
      rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hsub_pos]; nlinarith [sq_nonneg x₂]
    calc ((x₁ - s) / ((x₁ - s) ^ 2 + x₂ ^ 2)) * |s ^ (α - 1) - (2 * x₁ - s) ^ (α - 1)|
        ≤ (x₁ - s)⁻¹ * (K₀ * (2 * (x₁ - s))) :=
          mul_le_mul hquot_le hlip (abs_nonneg _) (inv_nonneg.mpr hsub_pos.le)
      _ = 2 * K₀ := by field_simp [hsub_pos.ne']
  · rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ x₁ - (x₁ - ε)), smul_eq_mul]
    dsimp [K₀]; ring

private lemma abs_integral_Ioc_sub_Ioc_le {f : ℝ → ℝ} {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hint : IntegrableOn f (Ioc 0 (max a b)))
    (hbound : ∀ s ∈ Ioc (min a b) (max a b), ‖f s‖ ≤ C) :
    |(∫ s in Ioc 0 a, f s) - ∫ s in Ioc 0 b, f s| ≤ C * |a - b| := by
  have hdiff : |(∫ s in Ioc 0 a, f s) - ∫ s in Ioc 0 b, f s| =
      |∫ s in Ioc (min a b) (max a b), f s| := by
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; rw [max_eq_right hle] at hint
      have hunion : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hle).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right)), sub_add_cancel_left, abs_neg]
    · rw [min_eq_right hle, max_eq_left hle]; rw [max_eq_left hle] at hint
      have hunion : Ioc 0 a = Ioc 0 b ∪ Ioc b a := (Ioc_union_Ioc_eq_Ioc hb hle).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right)), add_sub_cancel_left]
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (hint.mono_set (Ioc_subset_Ioc_left (le_min ha hb))).norm
    (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne) (C := C))
    measurableSet_Ioc hbound).trans_eq ?_)
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), smul_eq_mul, max_sub_min_eq_abs,
    abs_sub_comm, mul_comm]

private lemma abs_integral_Ioi_sub_Ioi_le {f : ℝ → ℝ} {a b C : ℝ}
    (hint : IntegrableOn f (Ioi (min a b)))
    (hbound : ∀ s ∈ Ioc (min a b) (max a b), ‖f s‖ ≤ C) :
    |(∫ s in Ioi a, f s) - ∫ s in Ioi b, f s| ≤ C * |a - b| := by
  have hdiff : |(∫ s in Ioi a, f s) - ∫ s in Ioi b, f s| =
      |∫ s in Ioc (min a b) (max a b), f s| := by
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; rw [min_eq_left hle] at hint
      have hunion : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hle).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right)), add_sub_cancel_right]
    · rw [min_eq_right hle, max_eq_left hle]; rw [min_eq_right hle] at hint
      have hunion : Ioi b = Ioc b a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi hle).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right)), sub_add_cancel_right, abs_neg]
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (hint.mono_set Ioc_subset_Ioi_self).norm
    (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne) (C := C))
    measurableSet_Ioc hbound).trans_eq ?_)
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), smul_eq_mul, max_sub_min_eq_abs,
    abs_sub_comm, mul_comm]

private lemma tendsto_sub_of_abs_le_mul_dist {f g : ℝ × ℝ → ℝ} {s₀ L C : ℝ}
    (hg : Tendsto g (𝓝 (s₀, (0 : ℝ))) (𝓝 L))
    (hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)), |f p - g p| ≤ C * |p.1 - s₀|) :
    Tendsto f (𝓝 (s₀, (0 : ℝ))) (𝓝 L) := by
  have hlin : Tendsto (fun p : ℝ × ℝ ↦ C * |p.1 - s₀|) (𝓝 (s₀, (0 : ℝ))) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ C * |p.1 - s₀|) :=
      continuous_const.mul (continuous_fst.sub continuous_const).abs
    simpa using hc.tendsto (s₀, (0 : ℝ))
  have hdiff : Tendsto (fun p : ℝ × ℝ ↦ f p - g p) (𝓝 (s₀, (0 : ℝ))) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlin.neg) hlin
      (hbound.mono fun _ hp ↦ neg_le_of_abs_le hp) (hbound.mono fun _ hp ↦ le_of_abs_le hp)
  simpa using (hdiff.add hg).congr fun p ↦ sub_add_cancel _ _

/-- Joint non-tangential limit of the anharmonic Hilbert integral as $(x_1, x_2) \to (s_0, 0)$
with $x_2 \ne 0$. -/
theorem tendsto_timeZero_anharm_joint {α s₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs₀ : 0 < s₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (𝓝[{p : ℝ × ℝ | p.2 ≠ 0}] (s₀, 0))
      (𝓝 ((1 / (2 * Real.pi)) * cauchyPVPos (fun s : ℝ ↦ s ^ (α - 1) / (s₀ - s)) s₀)) := by
  obtain ⟨L, hL⟩ := hasCauchyPVPos_timeZero_vertical hα0 hα1 hs₀
  rw [hL.cauchyPVPos_eq, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hη' : 0 < 2 * Real.pi * η := by positivity
  have hLt := hL.tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at hLt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hLt (2 * Real.pi * η / 4) (by positivity)
  let M₀ : ℝ := 2 * (1 - α) * (s₀ / 2) ^ (α - 2)
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let ε : ℝ := min (s₀ / 8) (min (δ₁ / 2) (2 * Real.pi * η / (4 * M₀)))
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (half_pos hδ₁_pos) (by positivity))
  have hε_lt : ε < s₀ / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_pv :
      |(∫ s in (0 : ℝ)..(s₀ - ε), s ^ (α - 1) / (s₀ - s)) +
        (∫ s in Ioi (s₀ + ε), s ^ (α - 1) / (s₀ - s)) - L| < 2 * Real.pi * η / 4 := by
    have hdist_ε : dist ε (0 : ℝ) < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    simpa [Real.dist_eq] using hδ₁ hε0 hdist_ε
  have hM₀ε_le : M₀ * ε ≤ 2 * Real.pi * η / 4 := by
    have hle : ε ≤ 2 * Real.pi * η / (4 * M₀) := (min_le_right _ _).trans (min_le_right _ _)
    calc M₀ * ε ≤ M₀ * (2 * Real.pi * η / (4 * M₀)) := mul_le_mul_of_nonneg_left hle hM₀_pos.le
      _ = 2 * Real.pi * η / 4 := by field_simp [hM₀_pos.ne']
  have hev_nhds : {p : ℝ × ℝ | |p.1 - s₀| < ε / 2} ∈ 𝓝 (s₀, (0 : ℝ)) :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).mem_nhds
      (by simp [half_pos hε0])
  have hker_cont : ∀ (p : ℝ × ℝ) {S : Set ℝ}, S ⊆ Ioi 0 → (∀ s ∈ S, p.1 - s ≠ 0) →
      ContinuousOn (fun s : ℝ ↦ (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2)) S :=
    fun p _ hS hne ↦ ContinuousOn.div
      ((continuousOn_const.sub continuousOn_id).mul
        (ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (hS hs).ne'))
      (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const)
      (fun s hs ↦ ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hne s hs)) (sq_nonneg _)))
  have hker_bound : ∀ (p : ℝ × ℝ) {s : ℝ}, 0 < s → ε / 2 ≤ |p.1 - s| →
      |(p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2)| ≤ (2 / ε) * s ^ (α - 1) := by
    intro p s hs0 hgap
    have habs_pos : 0 < |p.1 - s| := lt_of_lt_of_le (half_pos hε0) hgap
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs0.le _
    have hden : |p.1 - s| * (ε / 2) ≤ (p.1 - s) ^ 2 + p.2 ^ 2 := by
      rw [← sq_abs] at *; nlinarith [sq_nonneg p.2]
    have hden_pos : 0 < (p.1 - s) ^ 2 + p.2 ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp habs_pos)) (sq_nonneg _)
    rw [abs_div, abs_mul, abs_of_nonneg hsp, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |p.1 - s| * s ^ (α - 1)
        = (2 / ε) * s ^ (α - 1) * (|p.1 - s| * (ε / 2)) := by field_simp [hε0.ne']
      _ ≤ (2 / ε) * s ^ (α - 1) * ((p.1 - s) ^ 2 + p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hker_far : ∀ (p : ℝ × ℝ) {s : ℝ}, 0 < s → p.1 < s → s ≤ 3 * (s - p.1) →
      |(p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2)| ≤ 3 * s ^ (α - 2) := by
    intro p s hs0 hlt hs_le
    have hden_pos : 0 < (p.1 - s) ^ 2 + p.2 ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)
    rw [abs_div, abs_mul, abs_of_neg (by linarith : p.1 - s < 0),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _), abs_of_pos hden_pos,
      show -(p.1 - s) = s - p.1 by ring, div_le_iff₀ hden_pos]
    have hden : (s - p.1) * (s / 3) ≤ (p.1 - s) ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    calc (s - p.1) * s ^ (α - 1)
        = 3 * (s ^ (α - 1) * s⁻¹) * ((s - p.1) * (s / 3)) := by field_simp [hs0.ne']
      _ = 3 * s ^ (α - 2) * ((s - p.1) * (s / 3)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; ring_nf
      _ ≤ 3 * s ^ (α - 2) * ((p.1 - s) ^ 2 + p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hker_tendsto : ∀ {s : ℝ}, s₀ - s ≠ 0 →
      Tendsto (fun p : ℝ × ℝ ↦ (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
        (𝓝 (s₀, (0 : ℝ))) (𝓝 (s ^ (α - 1) / (s₀ - s))) := by
    intro s hs0_s
    have hcont : ContinuousAt
        (fun p : ℝ × ℝ ↦ (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
        (s₀, (0 : ℝ)) :=
      ((continuous_fst.sub continuous_const).mul continuous_const).continuousAt.div
        (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).continuousAt
        (by simp [hs0_s])
    have heq : (s₀ - s) * s ^ (α - 1) / ((s₀ - s) ^ 2 + (0 : ℝ) ^ 2) =
        s ^ (α - 1) / (s₀ - s) := by
      have : (s₀ - s) ^ 2 + (0 : ℝ) ^ 2 = (s₀ - s) ^ 2 := by ring
      rw [this, sq, mul_div_mul_left _ _ hs0_s]
    exact heq ▸ hcont.tendsto
  have hleft_tendsto : Tendsto (fun p : ℝ × ℝ ↦
      ∫ s in Ioc (0 : ℝ) (p.1 - ε), (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (𝓝 (s₀, (0 : ℝ))) (𝓝 (∫ s in (0 : ℝ)..(s₀ - ε), s ^ (α - 1) / (s₀ - s))) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine tendsto_sub_of_abs_le_mul_dist
      (g := fun p : ℝ × ℝ ↦
        ∫ s in Ioc (0 : ℝ) (s₀ - ε), (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (C := (2 / ε) * (s₀ / 2) ^ (α - 1)) ?_ ?_
    · have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s₀ - ε) (r := α - 1)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi
      refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ (2 / ε) * s ^ (α - 1))
        ?_ ?_ (hi.const_mul (2 / ε)) ?_
      · filter_upwards [hev_nhds] with p hp
        refine (hker_cont p (fun _ (h : _ ∈ Ioc 0 (s₀ - ε)) ↦ h.1)
          fun s hs ↦ ?_).aestronglyMeasurable measurableSet_Ioc
        have : ε / 2 ≤ p.1 - s := by linarith [(abs_lt.mp hp).1, hs.2]
        linarith
      · filter_upwards [hev_nhds] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs]
        exact hker_bound p hs.1 (le_trans (by linarith [(abs_lt.mp hp).1, hs.2]) (le_abs_self _))
      · rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun _ hs ↦ hker_tendsto (by linarith [hs.2])
    · filter_upwards [hev_nhds] with p hp
      have hp_b := abs_lt.mp hp
      have hlow_a : s₀ / 2 < min (p.1 - ε) (s₀ - ε) := lt_min (by linarith) (by linarith)
      have hmax_pos : 0 < max (p.1 - ε) (s₀ - ε) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max (p.1 - ε) (s₀ - ε))
        (r := α - 1) (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hmax_pos.le] at hi
      have hint_max : IntegrableOn
          (fun s : ℝ ↦ (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
          (Ioc 0 (max (p.1 - ε) (s₀ - ε))) := by
        refine (hi.const_mul (2 / ε)).mono'
          ((hker_cont p (fun _ (h : _ ∈ Ioc 0 (max (p.1 - ε) (s₀ - ε))) ↦ h.1)
            fun s hs ↦ ?_).aestronglyMeasurable measurableSet_Ioc) ?_
        · have : ε / 2 ≤ p.1 - s := by
            rcases le_max_iff.mp hs.2 with hle | hle <;> linarith
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs]
          have : ε / 2 ≤ p.1 - s := by
            rcases le_max_iff.mp hs.2 with hle | hle <;> linarith
          exact hker_bound p hs.1 (le_trans this (le_abs_self _))
      have hseg := abs_integral_Ioc_sub_Ioc_le (by linarith) (by linarith) hint_max fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have : ε / 2 ≤ p.1 - s := by
          rcases le_max_iff.mp hs.2 with hle | hle <;> linarith
        exact (hker_bound p (lt_trans (half_pos hs₀) (lt_trans hlow_a hs.1))
          (le_trans this (le_abs_self _))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hs₀)
            (lt_trans hlow_a hs.1).le (by linarith)) (by positivity))
      rwa [show (p.1 - ε) - (s₀ - ε) = p.1 - s₀ by ring] at hseg
  have hright_tendsto : Tendsto (fun p : ℝ × ℝ ↦
      ∫ s in Ioi (p.1 + ε), (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (𝓝 (s₀, (0 : ℝ))) (𝓝 (∫ s in Ioi (s₀ + ε), s ^ (α - 1) / (s₀ - s))) := by
    let domR : ℝ → ℝ := fun s : ℝ ↦
      (Ioc (s₀ + ε) (2 * s₀)).indicator (fun _ : ℝ ↦ (2 / ε) * s₀ ^ (α - 1)) s + 3 * s ^ (α - 2)
    have hdomR_int : IntegrableOn domR (Ioi (s₀ + ε)) :=
      ((integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)
        (C := (2 / ε) * s₀ ^ (α - 1))).integrable_indicator measurableSet_Ioc).integrableOn.add
        ((integrableOn_Ioi_rpow_of_lt (a := α - 2) (by linarith) (by linarith)).const_mul 3)
    refine tendsto_sub_of_abs_le_mul_dist
      (g := fun p : ℝ × ℝ ↦
        ∫ s in Ioi (s₀ + ε), (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (C := (2 / ε) * s₀ ^ (α - 1)) ?_ ?_
    · refine tendsto_integral_filter_of_dominated_convergence domR ?_ ?_ hdomR_int ?_
      · filter_upwards [hev_nhds] with p hp
        refine (hker_cont p (fun _ (h : _ ∈ Ioi (s₀ + ε)) ↦ lt_trans (by linarith) (mem_Ioi.mp h))
          fun s hs ↦ ?_).aestronglyMeasurable measurableSet_Ioi
        have : ε / 2 ≤ s - p.1 := by linarith [(abs_lt.mp hp).2, mem_Ioi.mp hs]
        linarith
      · filter_upwards [hev_nhds] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hp_b := abs_lt.mp hp
        have hs0 : 0 < s := lt_trans (by linarith) (mem_Ioi.mp hs)
        have hgap : ε / 2 < s - p.1 := by linarith [mem_Ioi.mp hs]
        dsimp only [domR]
        rcases le_or_gt s (2 * s₀) with hle | hgt
        · rw [indicator_of_mem (⟨hs, hle⟩ : s ∈ Ioc (s₀ + ε) (2 * s₀)), Real.norm_eq_abs]
          have hb := (hker_bound p hs0
            (by rw [abs_sub_comm]; exact (le_abs_self _).trans' hgap.le)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs₀
              (by linarith [mem_Ioi.mp hs]) (by linarith)) (by positivity))
          linarith [show 0 ≤ 3 * s ^ (α - 2) by positivity]
        · rw [indicator_of_notMem (fun (hmem : s ∈ Ioc (s₀ + ε) (2 * s₀)) ↦
              not_lt_of_ge hmem.2 hgt), zero_add, Real.norm_eq_abs]
          exact hker_far p hs0 (by linarith) (by linarith)
      · rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall fun _ hs ↦ hker_tendsto (by linarith [mem_Ioi.mp hs])
    · filter_upwards [hev_nhds] with p hp
      have hp_b := abs_lt.mp hp
      have hmin_ge : p.1 + ε / 2 ≤ min (p.1 + ε) (s₀ + ε) := le_min (by linarith) (by linarith)
      have hmin_pos : 0 < min (p.1 + ε) (s₀ + ε) := lt_of_lt_of_le (by linarith) hmin_ge
      have hs₀_le_min : s₀ ≤ min (p.1 + ε) (s₀ + ε) := le_min (by linarith) (by linarith)
      let domM : ℝ → ℝ := fun s : ℝ ↦
        (Ioc (min (p.1 + ε) (s₀ + ε)) (2 * s₀)).indicator
          (fun _ : ℝ ↦ (2 / ε) * s₀ ^ (α - 1)) s + 3 * s ^ (α - 2)
      have hdomM_int : IntegrableOn domM (Ioi (min (p.1 + ε) (s₀ + ε))) :=
        ((integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)
          (C := (2 / ε) * s₀ ^ (α - 1))).integrable_indicator measurableSet_Ioc).integrableOn.add
          ((integrableOn_Ioi_rpow_of_lt (a := α - 2) (by linarith) hmin_pos).const_mul 3)
      have hint_min : IntegrableOn
          (fun s : ℝ ↦ (p.1 - s) * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
          (Ioi (min (p.1 + ε) (s₀ + ε))) := by
        refine hdomM_int.mono'
          ((hker_cont p (fun _ (h : _ ∈ Ioi (min (p.1 + ε) (s₀ + ε))) ↦
            lt_trans hmin_pos (mem_Ioi.mp h)) fun s hs ↦ ?_).aestronglyMeasurable
            measurableSet_Ioi) ?_
        · have : ε / 2 ≤ s - p.1 := by linarith [mem_Ioi.mp hs]
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs_gt : min (p.1 + ε) (s₀ + ε) < s := mem_Ioi.mp hs
          have hs0 : 0 < s := lt_trans hmin_pos hs_gt
          dsimp only [domM]
          rcases le_or_gt s (2 * s₀) with hle | hgt
          · rw [indicator_of_mem (⟨hs, hle⟩ : s ∈ Ioc (min (p.1 + ε) (s₀ + ε)) (2 * s₀)),
              Real.norm_eq_abs]
            have hgap : ε / 2 ≤ s - p.1 := by linarith
            have hb := (hker_bound p hs0
              (by rw [abs_sub_comm]; exact (le_abs_self _).trans' hgap)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs₀
                (by linarith) (by linarith)) (by positivity))
            linarith [show 0 ≤ 3 * s ^ (α - 2) by positivity]
          · rw [indicator_of_notMem (fun (hmem : s ∈ Ioc (min (p.1 + ε) (s₀ + ε)) (2 * s₀)) ↦
                not_lt_of_ge hmem.2 hgt), zero_add, Real.norm_eq_abs]
            exact hker_far p hs0 (by linarith) (by linarith)
      have hseg := abs_integral_Ioi_sub_Ioi_le hint_min fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hgap : ε / 2 ≤ s - p.1 := by linarith [hs.1]
        exact (hker_bound p (lt_trans hmin_pos hs.1)
          (by rw [abs_sub_comm]; exact (le_abs_self _).trans' hgap)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs₀
            (hs₀_le_min.trans hs.1.le) (by linarith)) (by positivity))
      rwa [show (p.1 + ε) - (s₀ + ε) = p.1 - s₀ by ring] at hseg
  rw [Metric.tendsto_nhds] at hleft_tendsto hright_tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hev_nhds (Filter.inter_mem
      (hleft_tendsto (2 * Real.pi * η / 4) (by positivity))
      (hright_tendsto (2 * Real.pi * η / 4) (by positivity))))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨x₁, x₂⟩ (hx₂ : x₂ ≠ 0) hdist
  obtain ⟨hx₁_lt, hleft_d, hright_d⟩ := hδ hdist
  change |x₁ - s₀| < ε / 2 at hx₁_lt
  change dist (∫ s in Ioc 0 (x₁ - ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
    (∫ s in (0 : ℝ)..(s₀ - ε), s ^ (α - 1) / (s₀ - s)) < 2 * Real.pi * η / 4 at hleft_d
  change dist (∫ s in Ioi (x₁ + ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
    (∫ s in Ioi (s₀ + ε), s ^ (α - 1) / (s₀ - s)) < 2 * Real.pi * η / 4 at hright_d
  rw [Real.dist_eq] at hleft_d hright_d
  have hx₁_b := abs_lt.mp hx₁_lt
  have hint_all := integrableOn_timeZero_anharm_Ioi (x₁ := x₁) hα0 hα1 hx₂
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 (x₁ - ε) ∪ Ioi (x₁ - ε) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hsplit2 : Ioi (x₁ - ε) = Ioc (x₁ - ε) (x₁ + ε) ∪ Ioi (x₁ + ε) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hint_tail1 := hint_all.mono_set (hsplit1 ▸ subset_union_right)
  let A := ∫ s in Ioc 0 (x₁ - ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)
  let B := ∫ s in Ioc (x₁ - ε) (x₁ + ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)
  let C := ∫ s in Ioi (x₁ + ε), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)
  let A₀ := ∫ s in (0 : ℝ)..(s₀ - ε), s ^ (α - 1) / (s₀ - s)
  let C₀ := ∫ s in Ioi (s₀ + ε), s ^ (α - 1) / (s₀ - s)
  have hmid := (anharm_mid_integral_bound hα0 hα1 hs₀ hε0 hε_lt hx₁_lt hx₂).trans hM₀ε_le
  have htri1 := abs_add_le ((A - A₀) + B + (C - C₀)) (A₀ + C₀ - L)
  have htri2 := abs_add_le ((A - A₀) + B) (C - C₀)
  have htri3 := abs_add_le (A - A₀) B
  dsimp only
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
    hsplit1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set (hsplit1 ▸ subset_union_left)) hint_tail1,
    hsplit2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_tail1.mono_set (hsplit2 ▸ subset_union_left))
      (hint_tail1.mono_set (hsplit2 ▸ subset_union_right))]
  have hsum_lt : |A + (B + C) - L| < 2 * Real.pi * η := by
    have heq : A + (B + C) - L = ((A - A₀) + B + (C - C₀)) + (A₀ + C₀ - L) := by
      dsimp [A, B, C, A₀, C₀]; ring
    rw [heq]; linarith
  calc (1 / (2 * Real.pi)) * |A + (B + C) - L| < (1 / (2 * Real.pi)) * (2 * Real.pi * η) :=
        mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = η := by field_simp [Real.pi_ne_zero]

/-- Two-sided Hilbert-kernel principal-value limit
$\lim_{x_2 \to 0} \frac{1}{2\pi} \int_0^\infty
\frac{(x_1 - s) s^{\alpha - 1}}{(x_1 - s)^2 + x_2^2}\,ds
= \frac{1}{2\pi} \mathrm{PV}\int_0^\infty \frac{s^{\alpha - 1}}{x_1 - s}\,ds$
for $0 < \alpha < 1$ and $x_1 > 0$. -/
theorem tendsto_timeZero_anharm {α x₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx₁ : 0 < x₁) :
    Tendsto (fun x₂ : ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
      (𝓝[≠] 0) (𝓝 ((1 / (2 * Real.pi)) * cauchyPVPos (fun s : ℝ ↦ s ^ (α - 1) / (x₁ - s)) x₁)) :=
  (tendsto_timeZero_anharm_joint hα0 hα1 hx₁).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x₂ (hx₂ : x₂ ≠ 0); exact hx₂⟩)

/-! ### Off-slit coordinate integrals and two-sided slit continuity -/

/-- Horizontal velocity component $v_\alpha(x)_1$ for $x_2 \ne 0$ as a Poisson-type radial
integral. -/
theorem timeZeroVelocity_coord_zero_of_snd_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    timeZeroVelocity α x 0 =
      -α * ((1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), x 1 * s ^ (α - 1) / ((x 0 - s) ^ 2 + x 1 ^ 2)) := by
  have hx_compl : x ∈ halfLineSlitᶜ := mem_halfLineSlit_compl_of_snd_ne_zero hx
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (integrableOn_timeZero_kernel hα0 hα1 hx_compl)
  rw [PiLp.proj_apply] at hproj
  rw [timeZeroVelocity_eq_integral hα0 hα1 hx_compl, PiLp.smul_apply, smul_eq_mul, ← hproj]
  have hcongr :
      (∫ s in Ioi (0 : ℝ),
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))) =
      -∫ s in Ioi (0 : ℝ), x 1 * s ^ (α - 1) / ((x 0 - s) ^ 2 + x 1 ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hnorm : ‖x - !₂[s, 0]‖ ^ 2 = (x 0 - s) ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hs1 : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    change ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul, perp_apply_zero, PiLp.sub_apply, hs1, sub_zero, hnorm]
    ring
  rw [hcongr]; ring

/-- Vertical velocity component $v_\alpha(x)_2$ for $x_2 \ne 0$ as an anharmonic radial integral. -/
theorem timeZeroVelocity_coord_one_of_snd_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    timeZeroVelocity α x 1 =
      α * ((1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), (x 0 - s) * s ^ (α - 1) / ((x 0 - s) ^ 2 + x 1 ^ 2)) := by
  have hx_compl : x ∈ halfLineSlitᶜ := mem_halfLineSlit_compl_of_snd_ne_zero hx
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (integrableOn_timeZero_kernel hα0 hα1 hx_compl)
  rw [PiLp.proj_apply] at hproj
  rw [timeZeroVelocity_eq_integral hα0 hα1 hx_compl, PiLp.smul_apply, smul_eq_mul, ← hproj]
  have hcongr :
      (∫ s in Ioi (0 : ℝ),
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))) =
      ∫ s in Ioi (0 : ℝ), (x 0 - s) * s ^ (α - 1) / ((x 0 - s) ^ 2 + x 1 ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hnorm : ‖x - !₂[s, 0]‖ ^ 2 = (x 0 - s) ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hs0 : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) 0 = s := rfl
    change ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) 1 = _
    rw [PiLp.smul_apply, smul_eq_mul, perp_apply_one, PiLp.sub_apply, hs0, hnorm]
    ring
  rw [hcongr]; ring

private lemma continuousOn_cauchyPVPos_timeZero_vertical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (fun s : ℝ ↦ cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s) (Ioi 0) :=
  ((ContinuousOn.rpow_const continuousOn_id fun _ (hs : _ ∈ Ioi 0) ↦ Or.inl hs.ne').mul
    continuousOn_const).congr fun _ hs ↦ cauchyPVPos_timeZero_vertical_scale hα0 hα1 hs

private lemma continuousOn_timeZeroTrace {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {tr : ℝ → EuclideanSpace ℝ (Fin 2)} (htr0 : ∀ s, tr s 0 = c * s ^ (α - 1))
    (htr1 : ∀ s, tr s 1 =
      (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s) :
    ContinuousOn tr (Ioi 0) := by
  intro s hs
  refine tendsto_euclideanFinTwo ?_ ?_
  · simp_rw [htr0]; exact (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ (ht : _ ∈ Ioi 0) ↦ Or.inl ht.ne')) s hs
  · simp_rw [htr1]; exact (continuousOn_const.mul
      (continuousOn_cauchyPVPos_timeZero_vertical hα0 hα1)) s hs

private lemma continuousOn_slitSide {α c_harm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P Q : ℝ → Prop} (hPQ : ∀ y : ℝ, P y ↔ y = 0 ∨ Q y) (hQ_ne : ∀ y : ℝ, Q y → y ≠ 0)
    {extFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {tr : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hzero : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 1 = 0 → extFn x = tr (x 0))
    (hne : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 1 ≠ 0 → extFn x = timeZeroVelocity α x)
    (htr_cont : ContinuousOn tr (Ioi 0))
    (htr0 : ∀ s, tr s 0 = -α * (c_harm * s ^ (α - 1)))
    (htr1 : ∀ s, tr s 1 =
      α * ((1 / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s))
    (hharm_lim : ∀ {s₀ : ℝ}, 0 < s₀ →
      Tendsto (fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
          ∫ s in Ioi (0 : ℝ), p.2 * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
        (𝓝[{p : ℝ × ℝ | Q p.2}] (s₀, 0)) (𝓝 (c_harm * s₀ ^ (α - 1)))) :
    ContinuousOn extFn {x | 0 < x 0 ∧ P (x 1)} := by
  intro x₀ hx₀
  by_cases hx₀1 : x₀ 1 = 0
  · have hunion : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ P (x 1)} =
        {x | 0 < x 0 ∧ x 1 = 0} ∪ {x | 0 < x 0 ∧ Q (x 1)} := by
      ext x; simp only [mem_ofPred_eq, mem_union, hPQ]; tauto
    rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup, hzero hx₀1]
    refine ⟨?_, ?_⟩
    · have hcomp := (htr_cont (x₀ 0) hx₀.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto x₀).mono_left
          nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x
              (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 = 0}); exact hx.1⟩)
      exact hcomp.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x
          (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 = 0})
        exact (hzero hx.2).symm)
    · have hpair : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1))
          (𝓝[{x | 0 < x 0 ∧ Q (x 1)}] x₀) (𝓝[{p : ℝ × ℝ | Q p.2}] (x₀ 0, 0)) := by
        have ht0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1))
            (𝓝 x₀) (𝓝 (x₀ 0, (0 : ℝ))) := by
          simpa [hx₀1] using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).tendsto x₀
        exact tendsto_nhdsWithin_iff.mpr ⟨ht0.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x
              (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ Q (x 1)}); exact hx.2⟩
      refine tendsto_euclideanFinTwo ?_ ?_
      · rw [htr0]
        refine (((hharm_lim hx₀.1).comp hpair).const_mul (-α)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x
          (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ Q (x 1)})
        rw [hne (hQ_ne _ hx.2), timeZeroVelocity_coord_zero_of_snd_ne_zero hα0 hα1 (hQ_ne _ hx.2)]
        rfl
      · rw [htr1]
        have hlim := (((tendsto_timeZero_anharm_joint hα0 hα1 hx₀.1).mono_left
          (nhdsWithin_mono _ fun _ (hp : _ ∈ {p : ℝ × ℝ | Q p.2}) ↦ hQ_ne _ hp)).comp
          hpair).const_mul α
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x
          (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ Q (x 1)})
        rw [hne (hQ_ne _ hx.2), timeZeroVelocity_coord_one_of_snd_ne_zero hα0 hα1 (hQ_ne _ hx.2)]
        rfl
  · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 1 ≠ 0} :=
      isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((timeZeroVelocity_contDiffOn hα0 hα1).continuousOn.continuousAt
      (isOpen_halfLineSlit_compl.mem_nhds
        (mem_halfLineSlit_compl_of_snd_ne_zero hx₀1))).congr_of_eventuallyEq
      (by filter_upwards [hopen.mem_nhds hx₀1] with x hx; exact hne hx)).continuousWithinAt

/-- Upper two-sided continuity of $v_\alpha$ up to the open positive slit
$(0, \infty) \times \{0\}$ with trace $v_\alpha^+$. -/
theorem timeZeroVelocity_continuousOn_upper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (upperSlitExt (timeZeroVelocity α) (timeZeroVPlus α))
      {x | 0 < x 0 ∧ 0 ≤ x 1} :=
  continuousOn_slitSide hα0 hα1 (fun y ↦ ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun e ↦ e.ge) le_of_lt⟩) (fun _ h ↦ h.ne')
    upperSlitExt_of_zero upperSlitExt_of_ne
    (continuousOn_timeZeroTrace hα0 hα1 (timeZeroVPlus_apply_zero α) (timeZeroVPlus_apply_one α))
    (fun s ↦ by rw [timeZeroVPlus_apply_zero]; ring)
    (fun s ↦ by rw [timeZeroVPlus_apply_one]; ring)
    (tendsto_timeZero_harm_joint_upper hα0 hα1)

/-- Lower two-sided continuity of $v_\alpha$ up to the open positive slit
$(0, \infty) \times \{0\}$ with trace $v_\alpha^-$. -/
theorem timeZeroVelocity_continuousOn_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (lowerSlitExt (timeZeroVelocity α) (timeZeroVMinus α))
      {x | 0 < x 0 ∧ x 1 ≤ 0} :=
  continuousOn_slitSide hα0 hα1 (fun y ↦ le_iff_eq_or_lt) (fun _ h ↦ h.ne)
    lowerSlitExt_of_zero lowerSlitExt_of_ne
    (continuousOn_timeZeroTrace hα0 hα1 (timeZeroVMinus_apply_zero α) (timeZeroVMinus_apply_one α))
    (fun s ↦ by rw [timeZeroVMinus_apply_zero]; ring)
    (fun s ↦ by rw [timeZeroVMinus_apply_one]; ring)
    (tendsto_timeZero_harm_joint_lower hα0 hα1)

/-- Steady vortex-sheet regularity and matching normal traces along $\Sigma \setminus \{0\}$
for $v_\alpha$ with boundary traces $v_\alpha^\pm$ when $0 < \alpha < 1$. -/
theorem timeZeroVelocity_slitVortexSheet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SlitVortexSheet (timeZeroVelocity α) (timeZeroVPlus α) (timeZeroVMinus α) := by
  rw [slitVortexSheet_iff]
  exact ⟨timeZeroVelocity_contDiffOn hα0 hα1,
    fun x hx ↦ ⟨timeZeroVelocity_pointwiseDiv_eq_zero hα0 hα1 hx,
      timeZeroVelocity_planarCurl2D_eq_zero hα0 hα1 hx⟩,
    timeZeroVelocity_continuousOn_upper hα0 hα1,
    timeZeroVelocity_continuousOn_lower hα0 hα1,
    fun s _ ↦ by rw [timeZeroVPlus_apply_one, timeZeroVMinus_apply_one],
    timeZeroVelocity_locallyIntegrable_sq hα0 hα1,
    timeZeroVelocity_ball_l2_tendsto_zero hα0 hα1⟩

end Papers.arxiv_2305_15356
