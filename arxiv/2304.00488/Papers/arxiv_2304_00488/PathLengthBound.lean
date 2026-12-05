module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.CriticalPoints
public import Papers.arxiv_2304_00488.GradientFlowMirror
public import Papers.arxiv_2304_00488.MirrorFlowBounds
public import PaperLib.Optimization.SparseSphere.Basic

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Uniform Path-Length Bounds via the Real-Analytic Kurdyka–Łojasiewicz Inequality

This module establishes Proposition 5 (`app:prop:bounded_path_length`) from Scott Pesme and
Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`)
under standard Lean axioms:

1. **Uniform weight bounds (`norm_dlnFlow_sq_le`, `norm_dlnFlow_le`)**: for
   `0 < α < alphaBound X y` and `s ≥ 0`, `‖w_s^α‖` is uniformly bounded independently of `α, s`.
2. **Uniform finite-length theorem for bounded real-analytic gradient flows**
   (`analytic_gradientFlow_uniform_length_bound`): proved via the compact uniform real-analytic
   two-sided Kurdyka–Łojasiewicz theorem
   (`VariationalAnalysis.exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact`) and
   `TauCeti.antitoneOn_ae_diff_and_lintegral`.
3. **Proposition 5 (`app:prop:bounded_path_length`)**: uniform `L¹([0, ∞))` path-length bounds
   independent of `α ∈ (0, alphaBound X y)` for `dlnFlow`, `dlnBeta`, and `accelBeta`.

## Source correspondence

- `Appendix/appendix.tex` §C, Proposition 5 (`app:prop:bounded_path_length`, lines 269–283).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2304_00488

/-! ### 1. Uniform Euclidean Bound on Gradient-Flow Weights -/

/-- Uniform squared Euclidean norm bound on `dlnFlow X y α s` for `0 < α < alphaBound X y` and
`s ≥ 0`. -/
theorem norm_dlnFlow_sq_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α s : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (hs : 0 ≤ s) :
    ‖dlnFlow X y α s‖ ^ 2 ≤ 2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d := by
  have hα_lt1 : α < 1 := hα_lt.trans_le (alphaBound_le_one X y)
  have hcoord : ∀ i : Fin d,
      WithLp.fst (dlnFlow X y α s) i ^ 2 + WithLp.snd (dlnFlow X y α s) i ^ 2 ≤
        2 * (|dlnBeta X y α s i| + α ^ 2) := fun i ↦ by
    set u := WithLp.fst (dlnFlow X y α s) i
    set v := WithLp.snd (dlnFlow X y α s) i
    have hcons : u ^ 2 - v ^ 2 = 2 * α ^ 2 := dlnFlow_sq_sub_sq X y α hs i
    have hβ : dlnBeta X y α s i = u * v := by rw [dlnBeta_def, betaOfWeight_def]; rfl
    have hsq : (u ^ 2 + v ^ 2) ^ 2 ≤ (2 * (|dlnBeta X y α s i| + α ^ 2)) ^ 2 := by
      rw [hβ, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc (u ^ 2 + v ^ 2) ^ 2
          = (u ^ 2 - v ^ 2) ^ 2 + 4 * (u * v) ^ 2 := by ring
        _ = 4 * α ^ 4 + 4 * |u * v| ^ 2 := by rw [hcons, sq_abs]; ring
        _ ≤ 4 * (|u * v| + α ^ 2) ^ 2 := by nlinarith [abs_nonneg (u * v), sq_nonneg α]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  have hsum_sq : ‖dlnFlow X y α s‖ ^ 2 =
      ∑ i : Fin d, (WithLp.fst (dlnFlow X y α s) i ^ 2 + WithLp.snd (dlnFlow X y α s) i ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  rw [hsum_sq]
  calc ∑ i : Fin d, (WithLp.fst (dlnFlow X y α s) i ^ 2 + WithLp.snd (dlnFlow X y α s) i ^ 2)
      ≤ ∑ i : Fin d, 2 * (|dlnBeta X y α s i| + α ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * EuclideanSpace.l1Norm (dlnBeta X y α s) + 2 * d * α ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← EuclideanSpace.l1Norm_def]
        ring
    _ ≤ 2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d * 1 := by
        have hα2_le : α ^ 2 ≤ 1 := by nlinarith [hα_pos, hα_lt1]
        have hl1 := l1Norm_dlnBeta_le hgp y hα_pos hα_lt hs
        nlinarith [show (0 : ℝ) ≤ 2 * d by positivity]
    _ = 2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d := by ring

/-- Uniform Euclidean norm bound on `dlnFlow X y α s` for `0 < α < alphaBound X y` and `s ≥ 0`. -/
theorem norm_dlnFlow_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α s : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (hs : 0 ≤ s) :
    ‖dlnFlow X y α s‖ ≤ √(2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d) :=
  Real.le_sqrt_of_sq_le (norm_dlnFlow_sq_le hgp y hα_pos hα_lt hs)

/-! ### 2. Uniform Finite-Length Bound for Real-Analytic Gradient Flows -/

private def signedProfile (c θ r : ℝ) : ℝ :=
  if 0 ≤ r then TauCeti.lojasiewiczProfile c θ r else -TauCeti.lojasiewiczProfile c θ (-r)

private lemma signedProfile_zero (c θ : ℝ) : signedProfile c θ 0 = 0 := by
  simp [signedProfile]

private lemma abs_signedProfile_le {c θ M r : ℝ} (hc : 0 ≤ c) (hθ : θ < 1)
    (hr : |r| ≤ M) : |signedProfile c θ r| ≤ c / (1 - θ) * M ^ (1 - θ) := by
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ
  have hM_nn : 0 ≤ M := (abs_nonneg r).trans hr
  have hval : |signedProfile c θ r| = c / (1 - θ) * |r| ^ (1 - θ) := by
    dsimp [signedProfile]
    split_ifs with h
    · rw [abs_of_nonneg (by
        rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ h]
        exact mul_nonneg (div_nonneg hc hp_pos.le) (Real.rpow_nonneg h _)),
        TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ h, abs_of_nonneg h]
    · have hpos : 0 < -r := neg_pos.2 (lt_of_not_ge h)
      rw [abs_neg, TauCeti.lojasiewiczProfile_of_pos hpos,
        abs_of_nonneg (mul_nonneg (div_nonneg hc hp_pos.le) (Real.rpow_nonneg hpos.le _)),
        abs_of_neg (lt_of_not_ge h)]
  rw [hval]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg r) hr hp_pos.le)
    (div_nonneg hc hp_pos.le)

private lemma monotone_signedProfile {c θ : ℝ} (hc : 0 ≤ c) (hθ : θ < 1) :
    Monotone (signedProfile c θ) := by
  intro a b hab
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ
  have hscale : 0 ≤ c / (1 - θ) := div_nonneg hc hp_pos.le
  dsimp [signedProfile]
  split_ifs with ha hb hb
  · rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ ha,
      TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ hb]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hp_pos.le) hscale
  · exfalso; exact hb (ha.trans hab)
  · have h1 : 0 ≤ TauCeti.lojasiewiczProfile c θ (-a) := by
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith)]
      exact mul_nonneg hscale (Real.rpow_nonneg (by linarith) _)
    have h2 : 0 ≤ TauCeti.lojasiewiczProfile c θ b := by
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ hb]
      exact mul_nonneg hscale (Real.rpow_nonneg hb _)
    linarith
  · rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith),
      TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (neg_le_neg hab) hp_pos.le) hscale)

private lemma hasDerivAt_signedProfile {c θ r : ℝ} (hθ : θ < 1) (hr : r ≠ 0) :
    HasDerivAt (signedProfile c θ) (c * |r| ^ (-θ)) r := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hpos : 0 < -r := neg_pos.2 hr_neg
    have hderiv := ((TauCeti.hasDerivAt_lojasiewiczProfile (c := c) hθ hpos).comp r
      (hasDerivAt_id r).neg).neg
    have hrew : -(c * (-r) ^ (-θ) * -1) = c * |r| ^ (-θ) := by
      rw [abs_of_neg hr_neg]; ring
    rw [hrew] at hderiv
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr_neg] with u hu
    change signedProfile c θ u = -TauCeti.lojasiewiczProfile c θ (-u)
    rw [signedProfile, ite_eq_right (not_le.2 hu)]
  · have hderiv : HasDerivAt (TauCeti.lojasiewiczProfile c θ) (c * |r| ^ (-θ)) r := by
      rw [abs_of_pos hr_pos]
      exact TauCeti.hasDerivAt_lojasiewiczProfile (c := c) hθ hr_pos
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with u hu
    rw [signedProfile, ite_eq_left (le_of_lt hu)]

/-- **Uniform Finite-Length Theorem for Bounded Real-Analytic Gradient Flows**: for a globally
real-analytic function `f : E → ℝ` on a finite-dimensional real inner product space `E`, any closed
ball `B = closedBall 0 R` (`0 ≤ R`) whose critical values in `B` are contained in a finite set
`V : Finset ℝ`, there exists `C > 0` bounding `∫ t in 0..T, ‖gradient f (w t)‖ ≤ C` uniformly over
every continuous trajectory `w : ℝ → E` in `B` solving `w' = -gradient f (w)` on `(0, T)`. -/
theorem analytic_gradientFlow_uniform_length_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) {R : ℝ} (hR : 0 ≤ R) (V : Finset ℝ)
    (hV : ∀ w ∈ Metric.closedBall (0 : E) R, gradient f w = 0 → f w ∈ V) :
    ∃ C > (0 : ℝ), ∀ (w : ℝ → E) (T : ℝ), 0 ≤ T → ContinuousOn w (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, w t ∈ Metric.closedBall (0 : E) R) →
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (-gradient f (w t)) t) →
      ∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖ ≤ C := by
  classical
  let B : Set E := Metric.closedBall (0 : E) R
  have hB_comp : IsCompact B := isCompact_closedBall 0 R
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  have hf_cont : Continuous f := (hf.contDiff (n := ∞)).continuous
  have hg_cont : Continuous (gradient f) :=
    (hf.contDiff (n := ∞)).continuous_gradient (by simp)
  let K : ℝ → Set E := fun v ↦ {w ∈ B | gradient f w = 0 ∧ f w = v}
  have hK_comp : ∀ v, IsCompact (K v) := fun v ↦ by
    refine hB_comp.of_isClosed_subset ?_ (fun _ hw ↦ hw.1)
    exact isClosed_closedBall.inter
      ((isClosed_eq hg_cont continuous_const).inter (isClosed_eq hf_cont continuous_const))
  let V₀ : Finset ℝ := V.filter fun v ↦ (K v).Nonempty
  have hkl : ∀ v ∈ V₀, ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      VariationalAnalysis.SatisfiesTwoSidedKLOn (fun x ↦ (f x : EReal))
        {x | Metric.infDist x (K v) < ε} v η (TauCeti.lojasiewiczProfile c θ) := fun v hv ↦ by
    have hv_ne : (K v).Nonempty := (Finset.mem_filter.1 hv).2
    exact VariationalAnalysis.exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact
      (hK_comp v) hv_ne (fun _ hw ↦ hw.2.2) (fun x _ ↦ hf x (mem_univ x))
  choose ε hε η hη c hc θ hθ hsat using fun v : {v : ℝ // v ∈ V₀} ↦ hkl v.1 v.2
  let W : {v : ℝ // v ∈ V₀} → Set E := fun v ↦
    {x | Metric.infDist x (K v.1) < ε v ∧ |f x - v.1| < η v}
  have hW_open : ∀ v, IsOpen (W v) := fun v ↦
    (isOpen_lt (Metric.continuous_infDist_pt (K v.1)) continuous_const).inter
      (isOpen_lt (hf_cont.sub continuous_const).abs continuous_const)
  let R_rem : Set E := B \ ⋃ v : {v : ℝ // v ∈ V₀}, W v
  have hR_comp : IsCompact R_rem :=
    hB_comp.of_isClosed_subset (isClosed_closedBall.sdiff (isOpen_iUnion hW_open)) Set.sdiff_subset
  have hgrad_nz : ∀ w ∈ R_rem, gradient f w ≠ 0 := by
    intro w hw hgrad0
    have hwB : w ∈ B := hw.1
    have hwV : f w ∈ V := hV w hwB hgrad0
    have hwK : w ∈ K (f w) := ⟨hwB, hgrad0, rfl⟩
    have hwV₀ : f w ∈ V₀ := Finset.mem_filter.2 ⟨hwV, ⟨w, hwK⟩⟩
    let v : {v : ℝ // v ∈ V₀} := ⟨f w, hwV₀⟩
    have hwW : w ∈ W v := ⟨by rw [Metric.infDist_zero_of_mem hwK]; exact hε v,
      by rw [sub_self, abs_zero]; exact hη v⟩
    exact hw.2 (mem_iUnion.2 ⟨v, hwW⟩)
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ : ∃ m₀ > (0 : ℝ), ∀ w ∈ R_rem, m₀ ≤ ‖gradient f w‖ := by
    by_cases hne : R_rem.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hR_comp.exists_isMinOn hne hg_cont.norm.continuousOn
      exact ⟨‖gradient f w₀‖, norm_pos_iff.2 (hgrad_nz w₀ hw₀), fun w hw ↦ hmin hw⟩
    · exact ⟨1, one_pos, fun w hw ↦ False.elim (hne ⟨w, hw⟩)⟩
  obtain ⟨M_f, hMf_le⟩ := hB_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  have hMf_nn : 0 ≤ M_f := by
    obtain ⟨w₀, hw₀⟩ := hB_ne
    exact (norm_nonneg (f w₀)).trans (hMf_le w₀ hw₀)
  let C : ℝ := m₀⁻¹ * (2 * M_f) +
    ∑ v : {v : ℝ // v ∈ V₀}, 2 * (c v / (1 - θ v) * (M_f + |v.1|) ^ (1 - θ v)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ m₀⁻¹ * (2 * M_f) := by positivity
    have h2 : 0 ≤ ∑ v : {v : ℝ // v ∈ V₀},
        2 * (c v / (1 - θ v) * (M_f + |v.1|) ^ (1 - θ v)) := by
      refine Finset.sum_nonneg fun v _ ↦ ?_
      have h1θ : 0 < 1 - θ v := sub_pos.2 (hθ v).2
      have hc_nn : 0 ≤ c v := (hc v).le
      positivity
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun w T hT hw_cont hwB hw_deriv ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [hC_pos.le]
  let E_fn : ℝ → ℝ := fun t ↦ f (w t)
  have hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E_fn (-‖gradient f (w t)‖ ^ 2) t := by
    intro t ht
    have hgrad_at : HasGradientAt f (gradient f (w t)) (w t) :=
      (hf (w t) (mem_univ _)).differentiableAt.hasGradientAt
    have hcomp := (hasGradientAt_iff_hasFDerivAt.1 hgrad_at).comp_hasDerivAt t (hw_deriv t ht)
    refine hcomp.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hE_cont : ContinuousOn E_fn (Set.Icc 0 T) :=
    hf_cont.comp_continuousOn hw_cont
  have hE_anti : AntitoneOn E_fn (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont
      (f' := fun t ↦ -‖gradient f (w t)‖ ^ 2) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hE_deriv t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t _ ↦ neg_nonpos.2 (sq_nonneg _)
  let H : ℝ → ℝ := fun t ↦
    m₀⁻¹ * E_fn t + ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn t - v.1)
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := fun a ha b hb hab ↦ by
    have hEa_ge : E_fn b ≤ E_fn a := hE_anti ha hb hab
    have hlin : m₀⁻¹ * E_fn b ≤ m₀⁻¹ * E_fn a :=
      mul_le_mul_of_nonneg_left hEa_ge (inv_nonneg.2 hm₀_pos.le)
    have hsum : ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn b - v.1) ≤
        ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn a - v.1) :=
      Finset.sum_le_sum fun v _ ↦
        monotone_signedProfile (hc v).le (hθ v).2 (sub_le_sub_right hEa_ge v.1)
    exact add_le_add hlin hsum
  obtain ⟨hH_ae_diff, hH_lint⟩ := TauCeti.antitoneOn_ae_diff_and_lintegral hT hH_anti
  let S_set : {v : ℝ // v ∈ V₀} → Set ℝ := fun v ↦ {t ∈ Set.Icc 0 T | E_fn t = v.1}
  let F : Finset ℝ :=
    (Finset.univ.image fun v : {v : ℝ // v ∈ V₀} ↦ sInf (S_set v)) ∪
    (Finset.univ.image fun v : {v : ℝ // v ∈ V₀} ↦ sSup (S_set v))
  have hF_null : volume (F : Set ℝ) = 0 := (Finset.finite_toSet F).measure_zero volume
  have hF_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), t ∉ (F : Set ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hcompl : ∀ᵐ t : ℝ, t ∉ (F : Set ℝ) := by
      rw [ae_iff]; simp [hF_null]
    exact hcompl.mono fun _ ht _ ↦ ht
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      ‖gradient f (w t)‖ ≤ -deriv H t := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hH_ae_diff, hF_ae] with
      t ht_oo hHt_diff ht_notF
    by_cases heq_v : ∃ v : {v : ℝ // v ∈ V₀}, E_fn t = v.1
    · obtain ⟨v, hv_eq⟩ := heq_v
      have ht_mem : t ∈ S_set v := ⟨Ioo_subset_Icc_self ht_oo, hv_eq⟩
      have hbddB : BddBelow (S_set v) := ⟨0, fun _ hs ↦ hs.1.1⟩
      have hbddA : BddAbove (S_set v) := ⟨T, fun _ hs ↦ hs.1.2⟩
      have hinf_lt : sInf (S_set v) < t := lt_of_le_of_ne (csInf_le hbddB ht_mem)
        (fun h ↦ ht_notF (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨v, Finset.mem_univ v, h⟩)))
      have hlt_sup : t < sSup (S_set v) := lt_of_le_of_ne (le_csSup hbddA ht_mem)
        (fun h ↦ ht_notF (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨v, Finset.mem_univ v, h.symm⟩)))
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbddB ⟨t, ht_mem⟩).1 hinf_lt
      obtain ⟨t₂, ht₂_mem, ht_lt₂⟩ := (lt_csSup_iff hbddA ⟨t, ht_mem⟩).1 hlt_sup
      have hconst_nhds : E_fn =ᶠ[𝓝 t] fun _ ↦ v.1 := by
        filter_upwards [Ioo_mem_nhds ht₁_lt ht_lt₂] with s hs
        have hsIcc : s ∈ Set.Icc 0 T :=
          ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩
        exact le_antisymm (ht₁_mem.2 ▸ hE_anti ht₁_mem.1 hsIcc hs.1.le)
          (ht₂_mem.2 ▸ hE_anti hsIcc ht₂_mem.1 hs.2.le)
      have hd0 : HasDerivAt E_fn 0 t :=
        (hasDerivAt_const t v.1).congr_of_eventuallyEq hconst_nhds
      have hsq0 : -‖gradient f (w t)‖ ^ 2 = 0 := (hE_deriv t ht_oo).unique hd0
      have hnorm0 : ‖gradient f (w t)‖ = 0 := by
        have hsq : ‖gradient f (w t)‖ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.1 hsq
      have hH_deriv_nonpos : deriv H t ≤ 0 := by
        have hslope := hH_anti.derivWithin_nonpos
          (x := t) (s := Set.Icc 0 T)
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)] at hslope
        exact hslope
      linarith
    · push Not at heq_v
      have hEd : HasDerivAt E_fn (-‖gradient f (w t)‖ ^ 2) t := hE_deriv t ht_oo
      have hlin_d : HasDerivAt (fun s ↦ m₀⁻¹ * E_fn s)
          (m₀⁻¹ * (-‖gradient f (w t)‖ ^ 2)) t := hEd.const_mul m₀⁻¹
      have hsum_d : HasDerivAt
          (fun s ↦ ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn s - v.1))
          (∑ v : {v : ℝ // v ∈ V₀},
            (c v * |E_fn t - v.1| ^ (-θ v)) * (-‖gradient f (w t)‖ ^ 2)) t := by
        have hterm : ∀ v : {v : ℝ // v ∈ V₀},
            HasDerivAt (fun s ↦ signedProfile (c v) (θ v) (E_fn s - v.1))
              ((c v * |E_fn t - v.1| ^ (-θ v)) * (-‖gradient f (w t)‖ ^ 2)) t := fun v ↦ by
          have hd1 := hasDerivAt_signedProfile (c := c v) (r := E_fn t - v.1) (hθ v).2
            (sub_ne_zero.2 (heq_v v))
          simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
            hd1.comp t (hEd.sub_const v.1)
        exact HasDerivAt.fun_sum fun v _ ↦ hterm v
      have hH_d : HasDerivAt H
          (m₀⁻¹ * (-‖gradient f (w t)‖ ^ 2) +
            ∑ v : {v : ℝ // v ∈ V₀},
              (c v * |E_fn t - v.1| ^ (-θ v)) * (-‖gradient f (w t)‖ ^ 2)) t :=
        hlin_d.fun_add hsum_d
      have hH_eq : -deriv H t =
          (m₀⁻¹ + ∑ v : {v : ℝ // v ∈ V₀}, c v * |E_fn t - v.1| ^ (-θ v)) *
            ‖gradient f (w t)‖ ^ 2 := by
        rw [hH_d.deriv, ← Finset.sum_mul]
        ring
      rw [hH_eq]
      have hcoeff_nn : ∀ v : {v : ℝ // v ∈ V₀}, 0 ≤ c v * |E_fn t - v.1| ^ (-θ v) := fun v ↦
        mul_nonneg (hc v).le (Real.rpow_nonneg (abs_nonneg _) _)
      have hm₀_inv_le : m₀⁻¹ ≤ m₀⁻¹ +
          ∑ v : {v : ℝ // v ∈ V₀}, c v * |E_fn t - v.1| ^ (-θ v) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ hcoeff_nn v)
      by_cases hwW : ∃ v : {v : ℝ // v ∈ V₀}, w t ∈ W v
      · obtain ⟨v, hvW⟩ := hwW
        have hpos_r : 0 < |(f (w t) : EReal).toReal - v.1| := by
          simpa only [EReal.toReal_coe] using abs_pos.2 (sub_ne_zero.2 (heq_v v))
        have hlt_r : |(f (w t) : EReal).toReal - v.1| < η v := by
          simpa only [EReal.toReal_coe] using hvW.2
        have hsubdiff : fderiv ℝ f (w t) ∈
            VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) (w t) := by
          rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
            ((hf (w t) (mem_univ _)).contDiffAt (n := 1))]
          exact mem_singleton _
        have hkl_v := (hsat v).2 (w t) hvW.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          hpos_r hlt_r (fderiv ℝ f (w t)) hsubdiff
        have hderiv_psi :
            deriv (TauCeti.lojasiewiczProfile (c v) (θ v)) |(f (w t) : EReal).toReal - v.1| =
              c v * |E_fn t - v.1| ^ (-θ v) := by
          rw [TauCeti.deriv_lojasiewiczProfile (hθ v).2 hpos_r, EReal.toReal_coe]
        have hnorm_fd : ‖fderiv ℝ f (w t)‖ = ‖gradient f (w t)‖ := by
          have hfd_eq := (hasGradientAt_iff_hasFDerivAt.1
            (hf (w t) (mem_univ _)).differentiableAt.hasGradientAt).fderiv
          rw [hfd_eq]
          exact LinearIsometryEquiv.norm_map _ _
        rw [hderiv_psi, hnorm_fd] at hkl_v
        have hcv_le : c v * |E_fn t - v.1| ^ (-θ v) ≤
            m₀⁻¹ + ∑ u : {u : ℝ // u ∈ V₀}, c u * |E_fn t - u.1| ^ (-θ u) :=
          le_add_of_nonneg_of_le (inv_nonneg.2 hm₀_pos.le)
            (Finset.single_le_sum (fun u _ ↦ hcoeff_nn u) (Finset.mem_univ v))
        calc ‖gradient f (w t)‖ = ‖gradient f (w t)‖ * 1 := (mul_one _).symm
          _ ≤ ‖gradient f (w t)‖ * (c v * |E_fn t - v.1| ^ (-θ v) * ‖gradient f (w t)‖) :=
              mul_le_mul_of_nonneg_left hkl_v (norm_nonneg _)
          _ = (c v * |E_fn t - v.1| ^ (-θ v)) * ‖gradient f (w t)‖ ^ 2 := by ring
          _ ≤ (m₀⁻¹ + ∑ u : {u : ℝ // u ∈ V₀}, c u * |E_fn t - u.1| ^ (-θ u)) *
              ‖gradient f (w t)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcv_le (sq_nonneg _)
      · have hw_rem : w t ∈ R_rem := ⟨hwB t (Set.Ioo_subset_Icc_self ht_oo), fun h ↦ by
          obtain ⟨v, hv⟩ := mem_iUnion.1 h; exact hwW ⟨v, hv⟩⟩
        have hm_le := hm₀_le (w t) hw_rem
        have h1_le : 1 ≤ m₀⁻¹ * ‖gradient f (w t)‖ := by
          rw [← inv_mul_cancel₀ hm₀_pos.ne']
          exact mul_le_mul_of_nonneg_left hm_le (inv_nonneg.2 hm₀_pos.le)
        calc ‖gradient f (w t)‖ = ‖gradient f (w t)‖ * 1 := (mul_one _).symm
          _ ≤ ‖gradient f (w t)‖ * (m₀⁻¹ * ‖gradient f (w t)‖) :=
              mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
          _ = m₀⁻¹ * ‖gradient f (w t)‖ ^ 2 := by ring
          _ ≤ (m₀⁻¹ + ∑ u : {u : ℝ // u ∈ V₀}, c u * |E_fn t - u.1| ^ (-θ u)) *
              ‖gradient f (w t)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hm₀_inv_le (sq_nonneg _)
  have hint_norm : IntegrableOn (fun t ↦ ‖gradient f (w t)‖) (Set.Ioc 0 T) volume :=
    (hg_cont.norm.comp_continuousOn hw_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hH_drop_le : H 0 - H T ≤ C := by
    have h0B : w 0 ∈ B := hwB 0 (left_mem_Icc.2 hT)
    have hTB : w T ∈ B := hwB T (right_mem_Icc.2 hT)
    have hE_diff : |E_fn 0 - E_fn T| ≤ 2 * M_f := by
      have h1 : |f (w 0)| ≤ M_f := by simpa only [Real.norm_eq_abs] using hMf_le (w 0) h0B
      have h2 : |f (w T)| ≤ M_f := by simpa only [Real.norm_eq_abs] using hMf_le (w T) hTB
      change |f (w 0) - f (w T)| ≤ 2 * M_f
      linarith [abs_sub (f (w 0)) (f (w T))]
    have hm_diff : m₀⁻¹ * E_fn 0 - m₀⁻¹ * E_fn T ≤ m₀⁻¹ * (2 * M_f) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hE_diff) (inv_nonneg.2 hm₀_pos.le)
    have hsum_diff :
        ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn 0 - v.1) -
          ∑ v : {v : ℝ // v ∈ V₀}, signedProfile (c v) (θ v) (E_fn T - v.1) ≤
        ∑ v : {v : ℝ // v ∈ V₀}, 2 * (c v / (1 - θ v) * (M_f + |v.1|) ^ (1 - θ v)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hb0 : |E_fn 0 - v.1| ≤ M_f + |v.1| := by
        have h1 : |E_fn 0| ≤ M_f := by simpa only [Real.norm_eq_abs] using hMf_le (w 0) h0B
        linarith [abs_sub (E_fn 0) v.1]
      have hbT : |E_fn T - v.1| ≤ M_f + |v.1| := by
        have h2 : |E_fn T| ≤ M_f := by simpa only [Real.norm_eq_abs] using hMf_le (w T) hTB
        linarith [abs_sub (E_fn T) v.1]
      have ha0 := abs_signedProfile_le (hc v).le (hθ v).2 hb0
      have haT := abs_signedProfile_le (hc v).le (hθ v).2 hbT
      linarith [le_abs_self (signedProfile (c v) (θ v) (E_fn 0 - v.1)),
        neg_le_abs (signedProfile (c v) (θ v) (E_fn T - v.1))]
    dsimp only [H, C]
    linarith
  have hofReal_le : ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖) ≤ ENNReal.ofReal C :=
    calc ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖)
        = ENNReal.ofReal (∫ t in Set.Ioc 0 T, ‖gradient f (w t)‖) := by
            rw [intervalIntegral.integral_of_le hT]
      _ = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ‖gradient f (w t)‖ :=
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (-deriv H t) :=
            lintegral_mono_ae (hae_le.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
      _ ≤ ENNReal.ofReal (H 0 - H T) := hH_lint
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hH_drop_le
  exact (ENNReal.ofReal_le_ofReal_iff hC_pos.le).1 hofReal_le

/-! ### 3. Proposition 5 (`app:prop:bounded_path_length`) -/

private lemma continuous_quadGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Continuous (quadGrad X y) := by
  have hg : Continuous (gradient (quadLoss X y)) :=
    ((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)
  exact hg.congr fun β ↦ gradient_quadLoss X y β

private lemma norm_deriv_dlnBeta_le_norm_mul {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖deriv (dlnBeta X y α) s‖ ≤ ‖dlnFlow X y α s‖ * ‖deriv (dlnFlow X y α) s‖ := by
  set w := dlnFlow X y α s
  set Lmap : WeightSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        ((WithLp.equiv 2 _ w).2 i • coordFstCLM d i) +
        ((WithLp.equiv 2 _ w).1 i • coordSndCLM d i))
  have hd_flow : HasDerivAt (dlnFlow X y α) (-dlnGrad X y w) s :=
    hasDerivAt_dlnFlow X y α hs
  have hd_beta : HasDerivAt (dlnBeta X y α) (Lmap (-dlnGrad X y w)) s :=
    (hasFDerivAt_betaOfWeight w).comp_hasDerivAt s hd_flow
  rw [hd_flow.deriv, hd_beta.deriv, norm_neg]
  set u := WithLp.fst w
  set v := WithLp.snd w
  set du := WithLp.fst (dlnGrad X y w)
  set dv := WithLp.snd (dlnGrad X y w)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hcoord : ∀ i : Fin d,
      (Lmap (-dlnGrad X y w) i) ^ 2 ≤ (u i ^ 2 + v i ^ 2) * (du i ^ 2 + dv i ^ 2) := fun i ↦ by
    change (v i * (-du i) + u i * (-dv i)) ^ 2 ≤ _
    nlinarith [sq_nonneg (v i * dv i - u i * du i)]
  have hsum_prod : ∑ i : Fin d, (u i ^ 2 + v i ^ 2) * (du i ^ 2 + dv i ^ 2) ≤
      (∑ i : Fin d, (u i ^ 2 + v i ^ 2)) * (∑ j : Fin d, (du j ^ 2 + dv j ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans hsum_prod

private lemma integral_norm_deriv_dlnBeta_eq_mul_accelBeta {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {α T : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖deriv (accelBeta X y α) t‖ =
      ∫ s in (0 : ℝ)..(Real.log (1 / α) * T), ‖deriv (dlnBeta X y α) s‖ := by
  set L : ℝ := Real.log (1 / α)
  have hL : 0 < L := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have h_ae : EqOn (fun t ↦ ‖deriv (accelBeta X y α) t‖)
      (fun t ↦ L * ‖deriv (dlnBeta X y α) (L * t)‖) (Set.Ioc 0 T) := by
    intro t ht
    dsimp only
    have ht_pos : 0 < t := ht.1
    have h1 := (hasDerivAt_accelBeta X y hα ht_pos).deriv
    have h2 := (hasDerivAt_dlnBeta X y α (mul_pos hL ht_pos)).deriv
    rw [h1, h2]
    change ‖(-2 * L) • hadamard (WithLp.toLp 2 fun i ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
        (quadGrad X y (accelBeta X y α t))‖ =
      L * ‖(-2 : ℝ) • hadamard (WithLp.toLp 2 fun i ↦ √(dlnBeta X y α (L * t) i ^ 2 + α ^ 4))
        (quadGrad X y (dlnBeta X y α (L * t)))‖
    rw [← accelBeta_def, norm_smul, norm_smul,
      Real.norm_of_nonpos (by linarith), Real.norm_of_nonpos (by norm_num)]
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ h_ae (by
    rwa [Set.uIoc_of_le hT] at ht))]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s ↦ ‖deriv (dlnBeta X y α) s‖) hL.ne']
  simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne']

/-- **Proposition 5 (`app:prop:bounded_path_length`, weight flow)**: for `0 < α < alphaBound X y`,
the Euclidean path length of `dlnFlow X y α` over `[0, ∞)` is finite and bounded independently of
`α`. -/
theorem exists_bound_integral_norm_deriv_dlnFlow {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ α ∈ Set.Ioo 0 (alphaBound X y),
      IntegrableOn (fun s ↦ ‖deriv (dlnFlow X y α) s‖) (Set.Ici 0) ∧
        (∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (dlnFlow X y α) s‖ ≤ C) ∧
        ∫ s in Set.Ici 0, ‖deriv (dlnFlow X y α) s‖ ≤ C := by
  let R : ℝ := √(2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hfin_crit := (criticalPoint_dlnLoss_saddle_and_constrained_min X y).2.2.1
  let V : Finset ℝ := hfin_crit.toFinset
  have hV : ∀ w ∈ Metric.closedBall (0 : WeightSpace d) R,
      gradient (dlnLoss X y) w = 0 → dlnLoss X y w ∈ V := fun w _ hg ↦
    hfin_crit.mem_toFinset.2 ⟨w, hg, rfl⟩
  obtain ⟨C, hC_pos, hbound⟩ := analytic_gradientFlow_uniform_length_bound
    (analyticOnNhd_dlnLoss X y) hR V hV
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  have hIcc_bd : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (dlnFlow X y α) s‖ ≤ C := by
    intro T hT
    have h_ae : EqOn (fun s ↦ ‖deriv (dlnFlow X y α) s‖)
        (fun s ↦ ‖gradient (dlnLoss X y) (dlnFlow X y α s)‖) (Set.Ioo 0 T) := by
      intro s hs
      dsimp only
      have hd := hasDerivAt_dlnFlow X y α hs.1
      rw [hd.deriv, norm_neg, gradient_dlnLoss]
    have hcongr : ∫ s in (0 : ℝ)..T, ‖deriv (dlnFlow X y α) s‖ =
        ∫ s in (0 : ℝ)..T, ‖gradient (dlnLoss X y) (dlnFlow X y α s)‖ := by
      rcases eq_or_lt_of_le hT with rfl | hT_pos
      · simp
      · rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
          setIntegral_congr_fun measurableSet_Ioo h_ae]
    rw [hcongr]
    exact hbound (dlnFlow X y α) T hT
      ((continuousOn_dlnFlow X y α).mono Set.Icc_subset_Ici_self)
      (fun t ht ↦ mem_closedBall_zero_iff.2 (norm_dlnFlow_le hgp y hα.1 hα.2 ht.1))
      (fun t ht ↦ by
        rw [gradient_dlnLoss]
        exact hasDerivAt_dlnFlow X y α ht.1)
  have hg_dln : Continuous (gradient (dlnLoss X y)) :=
    ((analyticOnNhd_dlnLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)
  have hcont_deriv : ContinuousOn (fun s ↦ ‖gradient (dlnLoss X y) (dlnFlow X y α s)‖)
      (Set.Ici 0) :=
    hg_dln.norm.comp_continuousOn (continuousOn_dlnFlow X y α)
  have hint_Ioc : ∀ N : ℕ,
      IntegrableOn (fun s ↦ ‖deriv (dlnFlow X y α) s‖) (Set.Ioc 0 (N : ℝ)) volume := by
    intro N
    have hcontN : IntegrableOn
        (fun s ↦ ‖gradient (dlnLoss X y) (dlnFlow X y α s)‖) (Set.Ioc 0 (N : ℝ)) volume :=
      ((hcont_deriv.mono (Set.Icc_subset_Ici_self : Set.Icc 0 (N : ℝ) ⊆ Set.Ici 0)).integrableOn_Icc
        (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at hcontN ⊢
    refine hcontN.congr (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ ?_)
    dsimp only
    rw [(hasDerivAt_dlnFlow X y α hs.1).deriv, norm_neg, gradient_dlnLoss]
  have hint_Ioi : IntegrableOn (fun s ↦ ‖deriv (dlnFlow X y α) s‖) (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0 hint_Ioc
      tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun N ↦ by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hIcc_bd N (Nat.cast_nonneg N))
  have hint_Ici : IntegrableOn (fun s ↦ ‖deriv (dlnFlow X y α) s‖) (Set.Ici 0) volume := by
    rwa [IntegrableOn, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  have hIci_le : ∫ s in Set.Ici 0, ‖deriv (dlnFlow X y α) s‖ ≤ C := by
    have hlim : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..(N : ℝ), ‖deriv (dlnFlow X y α) s‖)
        atTop (𝓝 (∫ s in Set.Ioi 0, ‖deriv (dlnFlow X y α) s‖)) := by
      simpa only [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using
        intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_natCast_atTop_atTop
    rw [integral_Ici_eq_integral_Ioi]
    exact le_of_tendsto hlim (Eventually.of_forall fun N ↦ hIcc_bd N (Nat.cast_nonneg N))
  exact ⟨hint_Ici, hIcc_bd, hIci_le⟩

private lemma continuousOn_hadamard_sqrt_quadGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (Set.Ici 0)) :
    ContinuousOn
      (fun t ↦ ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(β t i ^ 2 + α ^ 4))
        (quadGrad X y (β t))‖) (Set.Ici 0) := by
  have hgrad := continuous_quadGrad X y
  have hcoord : ∀ i : Fin d, ContinuousOn (fun t ↦ √(β t i ^ 2 + α ^ 4) * quadGrad X y (β t) i)
      (Set.Ici 0) := fun i ↦ by
    have hβi : ContinuousOn (fun t ↦ β t i) (Set.Ici 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hβ
    have hsqrt : ContinuousOn (fun t ↦ √(β t i ^ 2 + α ^ 4)) (Set.Ici 0) :=
      ((hβi.pow 2).add continuousOn_const).sqrt
    have hgi : ContinuousOn (fun t ↦ quadGrad X y (β t) i) (Set.Ici 0) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hgrad).comp_continuousOn hβ
    exact hsqrt.mul hgi
  have hvec : ContinuousOn
      (fun t ↦ hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(β t i ^ 2 + α ^ 4))
        (quadGrad X y (β t))) (Set.Ici 0) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.2 hcoord)
  exact hvec.norm

/-- **Proposition 5 (`app:prop:bounded_path_length`, unrescaled predictions)**: for
`0 < α < alphaBound X y`, `∫₀^∞ ‖β̇_s^α‖ ds ≤ C` for a constant `C > 0` independent of `α`. -/
theorem exists_bound_integral_norm_deriv_dlnBeta {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ α ∈ Set.Ioo 0 (alphaBound X y),
      IntegrableOn (fun s ↦ ‖deriv (dlnBeta X y α) s‖) (Set.Ici 0) ∧
        (∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (dlnBeta X y α) s‖ ≤ C) ∧
        ∫ s in Set.Ici 0, ‖deriv (dlnBeta X y α) s‖ ≤ C := by
  let R : ℝ := √(2 * (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) + 2 * d)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨Cw, hCw_pos, hw⟩ := exists_bound_integral_norm_deriv_dlnFlow hgp y
  let C : ℝ := (R + 1) * Cw
  have hC_pos : 0 < C := mul_pos (by linarith) hCw_pos
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  obtain ⟨hw_int, _, hw_Ici⟩ := hw α hα
  have h_ae_Ioi : ∀ s ∈ Set.Ioi (0 : ℝ),
      ‖deriv (dlnBeta X y α) s‖ =
        2 * ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(dlnBeta X y α s i ^ 2 + α ^ 4))
          (quadGrad X y (dlnBeta X y α s))‖ := fun s hs ↦ by
    rw [(hasDerivAt_dlnBeta X y α hs).deriv, norm_smul, Real.norm_of_nonpos (by norm_num)]
    ring
  have hcont_rhs : ContinuousOn
      (fun s ↦ 2 * ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(dlnBeta X y α s i ^ 2 + α ^ 4))
        (quadGrad X y (dlnBeta X y α s))‖) (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_hadamard_sqrt_quadGrad X y α (continuousOn_dlnBeta X y α))
  have hae_eq : (fun s ↦ ‖deriv (dlnBeta X y α) s‖) =ᵐ[volume.restrict (Set.Ici 0)]
      (fun s ↦ 2 * ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(dlnBeta X y α s i ^ 2 + α ^ 4))
        (quadGrad X y (dlnBeta X y α s))‖) := by
    rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
    exact (ae_restrict_mem measurableSet_Ioi).mono h_ae_Ioi
  have haes : AEStronglyMeasurable (fun s ↦ ‖deriv (dlnBeta X y α) s‖)
      (volume.restrict (Set.Ici 0)) :=
    (hcont_rhs.aestronglyMeasurable measurableSet_Ici).congr hae_eq.symm
  have hae_le : ∀ᵐ s ∂volume.restrict (Set.Ici 0),
      ‖(‖deriv (dlnBeta X y α) s‖)‖ ≤ (R + 1) * ‖deriv (dlnFlow X y α) s‖ := by
    rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := norm_deriv_dlnBeta_le_norm_mul X y α hs
    have h2 := norm_dlnFlow_le hgp y hα.1 hα.2 (le_of_lt hs)
    calc ‖deriv (dlnBeta X y α) s‖ ≤ ‖dlnFlow X y α s‖ * ‖deriv (dlnFlow X y α) s‖ := h1
      _ ≤ R * ‖deriv (dlnFlow X y α) s‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (R + 1) * ‖deriv (dlnFlow X y α) s‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hint : IntegrableOn (fun s ↦ ‖deriv (dlnBeta X y α) s‖) (Set.Ici 0) volume :=
    (hw_int.const_mul (R + 1)).mono' haes hae_le
  have hIci_le : ∫ s in Set.Ici 0, ‖deriv (dlnBeta X y α) s‖ ≤ C := by
    have hle1 : ∫ s in Set.Ici 0, ‖deriv (dlnBeta X y α) s‖ ≤
        ∫ s in Set.Ici 0, (R + 1) * ‖deriv (dlnFlow X y α) s‖ :=
      setIntegral_mono_ae_restrict hint (hw_int.const_mul (R + 1)) (by
        filter_upwards [hae_le] with s hs
        rwa [Real.norm_of_nonneg (norm_nonneg _)] at hs)
    rw [MeasureTheory.integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left hw_Ici (by linarith))
  have hIcc_bd : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (dlnBeta X y α) s‖ ≤ C := fun T hT ↦ by
    rw [intervalIntegral.integral_of_le hT]
    have hmono : ∫ s in Set.Ioc 0 T, ‖deriv (dlnBeta X y α) s‖ ≤
        ∫ s in Set.Ici 0, ‖deriv (dlnBeta X y α) s‖ :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hx ↦ le_of_lt hx.1)
    exact hmono.trans hIci_le
  exact ⟨hint, hIcc_bd, hIci_le⟩

/-- **Proposition 5 (`app:prop:bounded_path_length`, accelerated predictions)**: for
`0 < α < alphaBound X y`, `∫₀^∞ ‖d/dt β̃_t^α‖ dt ≤ C` for a constant `C > 0` independent of `α`. -/
theorem exists_bound_integral_norm_deriv_accelBeta {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ α ∈ Set.Ioo 0 (alphaBound X y),
      IntegrableOn (fun t ↦ ‖deriv (accelBeta X y α) t‖) (Set.Ici 0) ∧
        (∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, ‖deriv (accelBeta X y α) t‖ ≤ C) ∧
        ∫ t in Set.Ici 0, ‖deriv (accelBeta X y α) t‖ ≤ C := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_bound_integral_norm_deriv_dlnBeta hgp y
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  have hα_ioo : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans_le (alphaBound_le_one X y)⟩
  have hL_nn : 0 ≤ Real.log (1 / α) :=
    (Real.log_pos (one_lt_one_div hα_ioo.1 hα_ioo.2)).le
  obtain ⟨_, hd_bd, _⟩ := hbd α hα
  have hIcc_bd : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, ‖deriv (accelBeta X y α) t‖ ≤ C := fun T hT ↦ by
    rw [integral_norm_deriv_dlnBeta_eq_mul_accelBeta X y hα_ioo hT]
    exact hd_bd (Real.log (1 / α) * T) (mul_nonneg hL_nn hT)
  have h_ae_Ioi : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖deriv (accelBeta X y α) t‖ =
        (2 * Real.log (1 / α)) *
          ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
            (quadGrad X y (accelBeta X y α t))‖ := fun t ht ↦ by
    rw [(hasDerivAt_accelBeta X y hα_ioo ht).deriv, norm_smul,
      Real.norm_of_nonpos (by linarith)]
    ring
  have hcont_rhs : ContinuousOn
      (fun t ↦ (2 * Real.log (1 / α)) *
        ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
          (quadGrad X y (accelBeta X y α t))‖) (Set.Ici 0) :=
    continuousOn_const.mul
      (continuousOn_hadamard_sqrt_quadGrad X y α (continuousOn_accelBeta X y hα_ioo))
  have hint_Ioc : ∀ N : ℕ,
      IntegrableOn (fun t ↦ ‖deriv (accelBeta X y α) t‖) (Set.Ioc 0 (N : ℝ)) volume := fun N ↦ by
    have hcontN : IntegrableOn
        (fun t ↦ (2 * Real.log (1 / α)) *
          ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
            (quadGrad X y (accelBeta X y α t))‖) (Set.Ioc 0 (N : ℝ)) volume :=
      ((hcont_rhs.mono (Set.Icc_subset_Ici_self : Set.Icc 0 (N : ℝ) ⊆ Set.Ici 0)).integrableOn_Icc
        (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at hcontN ⊢
    exact hcontN.congr (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ (h_ae_Ioi t ht.1).symm)
  have hint_Ioi : IntegrableOn (fun t ↦ ‖deriv (accelBeta X y α) t‖) (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0 hint_Ioc
      tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun N ↦ by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hIcc_bd N (Nat.cast_nonneg N))
  have hint_Ici : IntegrableOn (fun t ↦ ‖deriv (accelBeta X y α) t‖) (Set.Ici 0) volume := by
    rwa [IntegrableOn, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  have hIci_le : ∫ t in Set.Ici 0, ‖deriv (accelBeta X y α) t‖ ≤ C := by
    have hlim : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(N : ℝ), ‖deriv (accelBeta X y α) t‖)
        atTop (𝓝 (∫ t in Set.Ioi 0, ‖deriv (accelBeta X y α) t‖)) := by
      simpa only [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using
        intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_natCast_atTop_atTop
    rw [integral_Ici_eq_integral_Ioi]
    exact le_of_tendsto hlim (Eventually.of_forall fun N ↦ hIcc_bd N (Nat.cast_nonneg N))
  exact ⟨hint_Ici, hIcc_bd, hIci_le⟩

end Papers.arxiv_2304_00488
