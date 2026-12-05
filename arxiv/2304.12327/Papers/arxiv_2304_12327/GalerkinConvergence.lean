module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12327.ParabolicGalerkin

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import all Papers.arxiv_2304_12327.DiscreteParabolic

/-!
# Céa Quasi-Optimality and Uniform-in-Parameter Galerkin Convergence

Proves Céa's quasi-optimality estimates for the zero-frequency and sectorial Lax–Milgram
subspace resolvents (`cea_subspaceZeroResolvent`, `cea_subspaceResolvent`) and establishes
strong uniform-in-parameter convergence of the Galerkin discrete-time operators
$\hat{\mathbf{A}}^N(\mathbf{q}) \pi^N v \to \hat{\mathbf{A}}(\mathbf{q}) v$ under
assumption **C1**.

## Main declarations

* `Papers.arxiv_2304_12327.ParabolicFormFamily.cea_subspaceZeroResolvent`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.tendstoUniformly_subspaceZeroResolvent`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.cea_subspaceResolvent`: Céa quasi-optimality and
  uniform-in-parameter convergence of the zero-frequency subspace resolvent.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.tendsto_galerkinDiscreteA_projInitial_apply`:
  pointwise convergence $\hat{\mathbf{A}}^N(\mathbf{q}) \pi^N v \to \hat{\mathbf{A}}(\mathbf{q}) v$
  in $V$ for $t > 0$ under **C1**.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6 (`\label{sec:6}`, lines 513–537): Trotter–Kato
  Galerkin trajectory convergence under **B1–B3** and **C1**.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2304_12327

section Helpers

private abbrev convArcPt (ρ φ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

private lemma convArcPt_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : convArcPt ρ φ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

private lemma norm_convArcPt {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) : ‖convArcPt ρ φ‖ = ρ := by
  simp [convArcPt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ]

private lemma continuous_convSectorRay (σ : ℝ) : Continuous (Complex.sectorRay σ) := by
  rw [show Complex.sectorRay σ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def σ)]
  fun_prop

private lemma conv_exp_add_two_pi_mul_I (φ : ℝ) :
    Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma notMem_closedSector_of_convArc {ω γ ρ φ : ℝ} (hω : 0 ≤ ω) (hωγ : ω < γ)
    (hγπ : γ < Real.pi) (hρ : 0 < ρ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) :
    convArcPt ρ φ ∉ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨convArcPt_ne_zero hρ φ, ?_⟩
  rw [Complex.arg_real_mul _ hρ]
  rcases le_or_gt φ Real.pi with hle | hgt
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, Real.pi_pos], hle⟩,
      abs_of_pos (lt_of_le_of_lt hω hωγ |>.trans_le hφ.1)]
    linarith [hφ.1]
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_add_cancel] using conv_exp_add_two_pi_mul_I (φ - 2 * Real.pi)
    rw [hexp, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hφ.2, hγπ, hω, hωγ]⟩,
      abs_of_neg (by linarith [hφ.2, hω, hωγ])]
    linarith [hφ.2, hωγ]

private lemma conv_re_ofReal_mul_sectorRay (t r γ σ : ℝ) (hσ : |σ| = γ) :
    ((t : ℂ) * Complex.sectorRay σ r).re = t * r * Real.cos γ := by
  have h1 : (t : ℂ) * Complex.sectorRay σ r =
      ((t * r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) := by
    rw [Complex.sectorRay_def]; push_cast; ring
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_abs σ, hσ]

private lemma conv_norm_exp_neg_ofReal_mul_sectorRay (t r γ σ : ℝ) (hσ : |σ| = γ) :
    ‖Complex.exp (-((t : ℂ) * Complex.sectorRay σ r))‖ = Real.exp (-(t * Real.cos γ) * r) := by
  rw [Complex.norm_exp, Complex.neg_re, conv_re_ofReal_mul_sectorRay t r γ σ hσ]; ring_nf

private abbrev convHankelRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ r : ℝ) : E :=
  Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r) -
    Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)

private abbrev convHankelArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (ρ φ : ℝ) : E :=
  (Complex.I * convArcPt ρ φ) • g (convArcPt ρ φ)

private def convHankelContour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ((∫ r in Set.Ioi ρ, convHankelRay g γ r) +
      ∫ φ in γ..(2 * Real.pi - γ), convHankelArc g ρ φ)

private lemma convHankelContour_eq_hankelContour {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) :
    hankelContour g γ ρ = convHankelContour g γ ρ := rfl

private lemma convHankelContour_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : ℂ → E} {γ ρ : ℝ}
    (hr₁ : IntegrableOn (convHankelRay g₁ γ) (Set.Ioi ρ) volume)
    (hr₂ : IntegrableOn (convHankelRay g₂ γ) (Set.Ioi ρ) volume)
    (ha₁ : IntervalIntegrable (convHankelArc g₁ ρ) volume γ (2 * Real.pi - γ))
    (ha₂ : IntervalIntegrable (convHankelArc g₂ ρ) volume γ (2 * Real.pi - γ)) :
    convHankelContour g₁ γ ρ - convHankelContour g₂ γ ρ =
      convHankelContour (fun w ↦ g₁ w - g₂ w) γ ρ := by
  dsimp only [convHankelContour]
  rw [← smul_sub, add_sub_add_comm, ← integral_sub hr₁ hr₂, ← intervalIntegral.integral_sub ha₁ ha₂]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [convHankelRay]; simp only [smul_sub]; abel
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [convHankelArc]; rw [smul_sub]

private lemma integrableOn_convHankelRay_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {γ t : ℝ} (B : ℝ) (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (ht : 0 < t)
    (hmc : ContinuousOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • g w) γ)
      (Set.Ioi 1))
    (hbound : ∀ r : ℝ, 1 < r → ∀ σ : ℝ, |σ| = γ → ‖g (Complex.sectorRay σ r)‖ ≤ B) :
    IntegrableOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • g w) γ)
      (Set.Ioi 1) volume := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  refine ((integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1).const_mul
    (2 * B)).mono' (hmc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
  have ht' : ∀ σ : ℝ, |σ| = γ →
      ‖Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) • g (Complex.sectorRay σ r))‖ ≤
        B * Real.exp (-(t * Real.cos γ) * r) := fun σ hσ ↦ by
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      conv_norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ]
    exact (mul_le_mul_of_nonneg_left (hbound r hr σ hσ) (Real.exp_nonneg _)).trans_eq
      (mul_comm _ _)
  have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)])

private lemma ae_norm_convHankelRay_le_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {γ t : ℝ} (B : ℝ) (hγ0 : 0 < γ)
    (hbound : ∀ r : ℝ, 1 < r → ∀ σ : ℝ, |σ| = γ → ‖g (Complex.sectorRay σ r)‖ ≤ B) :
    ∀ᵐ r ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ‖convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • g w) γ r‖ ≤
        (2 * B) * Real.exp (-(t * Real.cos γ) * r) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
  have ht' : ∀ σ : ℝ, |σ| = γ →
      ‖Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) • g (Complex.sectorRay σ r))‖ ≤
        B * Real.exp (-(t * Real.cos γ) * r) := fun σ hσ ↦ by
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      conv_norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ]
    exact (mul_le_mul_of_nonneg_left (hbound r hr σ hσ) (Real.exp_nonneg _)).trans_eq
      (mul_comm _ _)
  have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)])

private lemma dunfordSemigroupOp_apply_eq_convHankelContour {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {t : ℝ} (ht : 0 < t) (v : X) :
    A.dunfordSemigroupOp γ (t : ℂ) v =
      convHankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w v) γ 1 := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  have hmc : ContinuousOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      A.resolvent w) γ) (Set.Ioi 1) := fun r (hr : 1 < r) ↦ by
    have ht' : ∀ σ : ℝ, |σ| = γ → ContinuousWithinAt (fun u : ℝ ↦
        Complex.exp ((σ : ℂ) * Complex.I) •
          (Complex.exp (-((t : ℂ) * Complex.sectorRay σ u)) •
            A.resolvent (Complex.sectorRay σ u)))
        (Set.Ioi 1) r := fun σ hσ ↦ by
      have hres := hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector
        (lt_trans zero_lt_one hr) (by rw [hσ]; exact hωγ) (by rw [hσ]; linarith [Real.pi_pos]))
      have hres_cont : ContinuousAt (fun u : ℝ ↦ A.resolvent (Complex.sectorRay σ u)) r :=
        ((A.analyticOnNhd_resolvent _ hres).continuousAt).comp
          (continuous_convSectorRay σ).continuousAt
      have hexp_cont : ContinuousAt
          (fun u : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.sectorRay σ u))) r :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (continuous_convSectorRay σ).continuousAt).neg
      exact ((continuousAt_const (y := Complex.exp ((σ : ℂ) * Complex.I))).smul
        (hexp_cont.smul hres_cont)).continuousWithinAt
    have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
    simp only [Complex.ofReal_neg] at h1
    exact h1.sub (ht' γ (abs_of_pos hγ0))
  have hint_ray : IntegrableOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      A.resolvent w) γ) (Set.Ioi 1) volume :=
    integrableOn_convHankelRay_of_ae_bound K hγ0 hγπ ht hmc fun r hr σ hσ ↦ by
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hnot := Complex.sectorRay_notMem_closedSector (ω := (ω + γ) / 2) hr0
        (by rw [hσ]; linarith) (by rw [hσ]; linarith [Real.pi_pos])
      have hres := hbound _ hnot
      rw [norm_smul, Complex.norm_sectorRay σ hr0.le] at hres
      exact ((le_div_iff₀ hr0).mpr (by linarith)).trans (div_le_self hK.le hr.le)
  have hint_arc : IntervalIntegrable
      (convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w) 1)
      volume γ (2 * Real.pi - γ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)]
    intro φ hφ
    have hw : Continuous (convArcPt 1) := by fun_prop
    have hres := hA.mem_resolventSet
      (notMem_closedSector_of_convArc hA.nonneg hωγ (by linarith [Real.pi_pos]) zero_lt_one hφ)
    have hres_cont : ContinuousAt (fun ψ : ℝ ↦ A.resolvent (convArcPt 1 ψ)) φ :=
      ((A.analyticOnNhd_resolvent _ hres).continuousAt).comp hw.continuousAt
    exact ((continuousAt_const.mul hw.continuousAt).smul
      ((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hw.continuousAt).neg).smul hres_cont)).continuousWithinAt
  have hray_eq : (fun r : ℝ ↦ (Complex.exp (-((t : ℂ) * Complex.sectorRay (-γ) r)) *
        Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) r) -
      (Complex.exp (-((t : ℂ) * Complex.sectorRay γ r)) *
        Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ r)) =
      convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w) γ :=
    funext fun r ↦ by
      dsimp only [convHankelRay]
      rw [smul_smul, smul_smul, mul_comm (Complex.exp (-(γ : ℂ) * Complex.I)),
        mul_comm (Complex.exp ((γ : ℂ) * Complex.I))]
  have harc_eq : (fun φ : ℝ ↦ (Complex.exp (-((t : ℂ) * (((1 : ℝ) : ℂ) *
        Complex.exp ((φ : ℂ) * Complex.I)))) * (Complex.I * (((1 : ℝ) : ℂ) *
        Complex.exp ((φ : ℂ) * Complex.I)))) •
        A.resolvent (((1 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w) 1 :=
    funext fun φ ↦ by
      dsimp only [convHankelArc, convArcPt]
      rw [smul_smul, mul_comm (Complex.exp _)]
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X v
  change ev (A.dunfordSemigroupOp γ (t : ℂ)) = _
  rw [LinearPMap.dunfordSemigroupOp_def, LinearPMap.dunfordSemigroupOpAt_def, hray_eq, harc_eq,
    ev.map_smul, ev.map_add, ← ev.integral_comp_comm hint_ray,
    ← ev.intervalIntegral_comp_comm hint_arc]
  dsimp only [convHankelContour]
  refine congrArg _ (congrArg₂ _ ?_ ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [ev, convHankelRay, ContinuousLinearMap.apply_apply]
    simp only [sub_apply, smul_apply]
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [ev, convHankelArc, ContinuousLinearMap.apply_apply]
    simp only [smul_apply]

private lemma tendstoUniformly_of_equicontinuous {Q E : Type*} [MetricSpace Q] [CompactSpace Q]
    [NormedAddCommGroup E] {F : ℕ → Q → E} {F_lim : Q → E}
    (hpoint : ∀ q : Q, Tendsto (fun N ↦ F N q) atTop (nhds (F_lim q)))
    (hequi : ∀ q₀ : Q, ∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (q : Q), dist q q₀ < δ → ‖F N q - F N q₀‖ < ε)
    (hcont : Continuous F_lim) :
    TendstoUniformly F F_lim atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  choose δ hδ_pos hδ_equi using fun q₀ : Q ↦ hequi q₀ (ε / 3) hε3
  choose δ' hδ'_pos hδ'_cont using fun q₀ : Q ↦
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := q₀)) (ε / 3) hε3
  let r (q₀ : Q) : ℝ := min (δ q₀) (δ' q₀)
  have hr_pos (q₀ : Q) : 0 < r q₀ := lt_min (hδ_pos q₀) (hδ'_pos q₀)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun q₀ : Q ↦ Metric.ball q₀ (r q₀))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (hr_pos q)⟩)
  have hev : ∀ᶠ N in atTop, ∀ q₀ ∈ s, dist (F_lim q₀) (F N q₀) < ε / 3 := by
    rw [Filter.eventually_all_finset s]
    intro q₀ _
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hpoint q₀) (ε / 3) hε3
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ (dist_comm _ _).trans_lt (hN₀ N hN)⟩
  filter_upwards [hev] with N hN q
  obtain ⟨q₀, hq₀s, hq_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  have hdist : dist q q₀ < r q₀ := Metric.mem_ball.mp hq_ball
  have h1 : dist (F_lim q) (F_lim q₀) < ε / 3 :=
    hδ'_cont q₀ (hdist.trans_le (min_le_right _ _))
  have h2 : dist (F_lim q₀) (F N q₀) < ε / 3 := hN q₀ hq₀s
  have h3 : dist (F N q₀) (F N q) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hδ_equi q₀ N q (hdist.trans_le (min_le_left _ _))
  calc dist (F_lim q) (F N q)
      ≤ dist (F_lim q) (F_lim q₀) + dist (F_lim q₀) (F N q) := dist_triangle _ _ _
    _ ≤ dist (F_lim q) (F_lim q₀) + (dist (F_lim q₀) (F N q₀) + dist (F N q₀) (F N q)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end Helpers

/-! ### Céa's quasi-optimality and uniform-in-parameter Galerkin convergence -/

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

/-- **Céa's lemma** for the shifted zero-frequency resolvent:
$\|R_0(\mathbf{q}) f - R_{0, U}(\mathbf{q}) f\|_V \le (\alpha_\kappa / \mu_0)
\|R_0(\mathbf{q}) f - \psi\|_V$ for every $\psi \in U$. -/
theorem cea_subspaceZeroResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) (ψ : U) :
    ‖P.zeroResolvent q f - (P.subspaceZeroResolvent q U f : V)‖ ≤
      (P.shiftedBoundConst / P.μ₀) * ‖P.zeroResolvent q f - (ψ : V)‖ := by
  set u := P.zeroResolvent q f
  set u_U := P.subspaceZeroResolvent q U f
  let e_U : U := u_U - ψ
  have horth : P.shiftedForm q (u - (u_U : V)) (e_U : V) = 0 := by
    rw [map_sub, LinearMap.sub_apply]
    have h1 := P.zeroResolvent_spec q f (e_U : V)
    have h2 := P.subspaceZeroResolvent_spec q U f e_U
    linear_combination -h1 + h2
  have hgal : P.shiftedForm q (u - (u_U : V)) (u - (u_U : V)) =
      P.shiftedForm q (u - (u_U : V)) (u - (ψ : V)) := by
    have hdiff : u - (ψ : V) = (u - (u_U : V)) + (e_U : V) := by
      dsimp only [e_U]; rw [Submodule.coe_sub]; abel
    rw [hdiff, map_add, horth, add_zero]
  have h1 : P.μ₀ * ‖u - (u_U : V)‖ ^ 2 ≤
      P.shiftedBoundConst * ‖u - (u_U : V)‖ * ‖u - (ψ : V)‖ := by
    calc P.μ₀ * ‖u - (u_U : V)‖ ^ 2
        ≤ (P.shiftedForm q (u - (u_U : V)) (u - (u_U : V))).re := P.re_shiftedForm_ge q _
      _ = (P.shiftedForm q (u - (u_U : V)) (u - (ψ : V))).re := by rw [hgal]
      _ ≤ ‖P.shiftedForm q (u - (u_U : V)) (u - (ψ : V))‖ := Complex.re_le_norm _
      _ ≤ P.shiftedBoundConst * ‖u - (u_U : V)‖ * ‖u - (ψ : V)‖ := P.norm_shiftedForm_le q _ _
  have hα := P.shiftedBoundConst_pos
  have hμ := P.μ₀_pos
  rcases eq_or_lt_of_le (norm_nonneg (u - (u_U : V))) with h0 | hpos
  · rw [← h0]; positivity
  · have h2 : P.μ₀ * ‖u - (u_U : V)‖ ≤ P.shiftedBoundConst * ‖u - (ψ : V)‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith

/-- Uniform-in-$\mathbf{q}$ Galerkin convergence of the shifted zero-frequency resolvent under
**C1** when $Q$ is compact. -/
theorem tendstoUniformly_subspaceZeroResolvent (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] (A : ApproxSubspaces V) (f : Antidual V) :
    TendstoUniformly (fun N (q : Q) ↦ (P.subspaceZeroResolvent q (A.subspace N) f : V))
      (fun q : Q ↦ P.zeroResolvent q f) atTop := by
  refine tendstoUniformly_of_equicontinuous
    (fun q ↦ ?_) (fun q₀ ε hε ↦ ?_) (P.continuous_zeroResolvent_apply f)
  · obtain ⟨x_seq, hx_mem, hx_tend⟩ := A.approx (P.zeroResolvent q f)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N ↦ (P.shiftedBoundConst / P.μ₀) *
        ‖P.zeroResolvent q f - x_seq N‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact P.cea_subspaceZeroResolvent q (A.subspace N) f ⟨x_seq N, hx_mem N⟩
    · have hlim : Tendsto (fun N ↦ ‖P.zeroResolvent q f - x_seq N‖) atTop (nhds 0) := by
        simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hx_tend
      simpa using (tendsto_const_nhds (x := P.shiftedBoundConst / P.μ₀)).mul hlim
  · set L : ℝ := P.μ₀⁻¹ ^ 2 * ‖f‖ + 1
    have hL : 0 < L := by dsimp only [L]; positivity
    refine ⟨ε / L, div_pos hε hL, fun N q hq ↦ ?_⟩
    calc ‖(P.subspaceZeroResolvent q (A.subspace N) f : V) -
            (P.subspaceZeroResolvent q₀ (A.subspace N) f : V)‖
        ≤ P.μ₀⁻¹ ^ 2 * dist q q₀ * ‖f‖ :=
          P.subspaceZeroResolvent_sub_param q q₀ (A.subspace N) f
      _ ≤ L * dist q q₀ := by
          dsimp only [L]; nlinarith [dist_nonneg (x := q) (y := q₀)]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hq hL
      _ = ε := mul_div_cancel₀ ε hL.ne'

/-- **Céa's lemma** for the sectorial Lax–Milgram resolvent $R_{LM}(\mathbf{q}, z)$ outside
$\Sigma_\theta$ ($\omega < \theta < \pi$). -/
theorem cea_subspaceResolvent (P : ParabolicFormFamily Q V H G ν)
    {θ : ℝ} (hωθ : P.sectorAngle < θ) (hθπ : θ < Real.pi) :
    ∃ C_cea : ℂ → ℝ, (∀ z : ℂ, 0 < C_cea z) ∧
      ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {z : ℂ},
        z ∉ Complex.closedSector θ →
        ∀ (hz : z ∉ Complex.closedSector P.sectorAngle) (f : Antidual V) (ψ : U),
          ‖P.laxMilgramResolvent q hz f - (P.subspaceResolvent q hz U f : V)‖ ≤
            C_cea z * ‖P.laxMilgramResolvent q hz f - (ψ : V)‖ := by
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds hωθ hθπ
  have hα := P.shiftedBoundConst_pos
  refine ⟨fun z ↦ 1 + K_V * (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2),
    fun z ↦ by positivity, fun q U _ z hzθ hzω f ψ ↦ ?_⟩
  set u := P.laxMilgramResolvent q hzω f
  set u_U := P.subspaceResolvent q hzω U f
  let F : Antidual V := LinearMap.mkContinuous
    { toFun := fun φ ↦ z * ⟪G.embed φ, G.embed (u - (ψ : V))⟫_ℂ - P.shiftedForm q (u - (ψ : V)) φ
      map_add' := fun φ₁ φ₂ ↦ by rw [map_add, inner_add_left, map_add]; ring
      map_smul' := fun c φ ↦ by
        simp only [map_smul, inner_smul_left, smul_eq_mul, map_smulₛₗ]
        ring }
    (P.shiftedBoundConst * ‖u - (ψ : V)‖ + ‖z‖ * (‖G.embed‖ ^ 2 * ‖u - (ψ : V)‖))
    (fun φ ↦ by
      have hform := P.norm_shiftedForm_le q (u - (ψ : V)) φ
      have hinner : ‖z * ⟪G.embed φ, G.embed (u - (ψ : V))⟫_ℂ‖ ≤
          ‖z‖ * (‖G.embed‖ ^ 2 * ‖u - (ψ : V)‖) * ‖φ‖ := by
        rw [norm_mul]
        calc ‖z‖ * ‖⟪G.embed φ, G.embed (u - (ψ : V))⟫_ℂ‖
            ≤ ‖z‖ * (‖G.embed φ‖ * ‖G.embed (u - (ψ : V))‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg z)
          _ ≤ ‖z‖ * ((‖G.embed‖ * ‖φ‖) * (‖G.embed‖ * ‖u - (ψ : V)‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (G.embed.le_opNorm φ)
                (G.embed.le_opNorm (u - (ψ : V))) (norm_nonneg _) (by positivity))
                (norm_nonneg z)
          _ = ‖z‖ * (‖G.embed‖ ^ 2 * ‖u - (ψ : V)‖) * ‖φ‖ := by ring
      calc ‖z * ⟪G.embed φ, G.embed (u - (ψ : V))⟫_ℂ - P.shiftedForm q (u - (ψ : V)) φ‖
          ≤ ‖z * ⟪G.embed φ, G.embed (u - (ψ : V))⟫_ℂ‖ +
              ‖P.shiftedForm q (u - (ψ : V)) φ‖ := norm_sub_le _ _
        _ ≤ ‖z‖ * (‖G.embed‖ ^ 2 * ‖u - (ψ : V)‖) * ‖φ‖ +
              P.shiftedBoundConst * ‖u - (ψ : V)‖ * ‖φ‖ := add_le_add hinner hform
        _ = (P.shiftedBoundConst * ‖u - (ψ : V)‖ +
              ‖z‖ * (‖G.embed‖ ^ 2 * ‖u - (ψ : V)‖)) * ‖φ‖ := by ring)
  have hF_norm : ‖F‖ ≤ (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖u - (ψ : V)‖ :=
    (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans_eq (by ring)
  have huniq : u_U - ψ = P.subspaceResolvent q hzω U F := by
    refine P.subspaceResolvent_unique q hzω U F (u_U - ψ) fun φ ↦ ?_
    have h1 := P.subspaceResolvent_spec q hzω U f φ
    have h2 := P.laxMilgramResolvent_spec q hzω f (φ : V)
    change z * ⟪G.embed (φ : V), G.embed ((u_U : V) - (ψ : V))⟫_ℂ -
        P.shiftedForm q ((u_U : V) - (ψ : V)) (φ : V) =
      z * ⟪G.embed (φ : V), G.embed (u - (ψ : V))⟫_ℂ - P.shiftedForm q (u - (ψ : V)) (φ : V)
    simp only [map_sub, inner_sub_right, LinearMap.sub_apply]
    linear_combination h1 - h2
  have hbound_U : ‖(u_U : V) - (ψ : V)‖ ≤
      K_V * (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖u - (ψ : V)‖ := by
    have hcoe : ((u_U - ψ : U) : V) = (u_U : V) - (ψ : V) := Submodule.coe_sub U u_U ψ
    rw [← hcoe, huniq]
    calc ‖(P.subspaceResolvent q hzω U F : V)‖
        ≤ K_V * ‖F‖ := (hbounds q U hzθ hzω).1 F
      _ ≤ K_V * ((P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖u - (ψ : V)‖) :=
          mul_le_mul_of_nonneg_left hF_norm hKV.le
      _ = K_V * (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖u - (ψ : V)‖ := by ring
  calc ‖u - (u_U : V)‖
      = ‖(u - (ψ : V)) - ((u_U : V) - (ψ : V))‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖u - (ψ : V)‖ + ‖(u_U : V) - (ψ : V)‖ := norm_sub_le _ _
    _ ≤ ‖u - (ψ : V)‖ + K_V * (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖u - (ψ : V)‖ :=
        add_le_add le_rfl hbound_U
    _ = (1 + K_V * (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2)) * ‖u - (ψ : V)‖ := by ring

private lemma tendsto_subspaceResolvent_apply (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (f : Antidual V) :
    Tendsto (fun N : ℕ ↦ (P.subspaceResolvent q hz (A.subspace N) f : V))
      atTop (nhds (P.laxMilgramResolvent q hz f)) := by
  have hz' := hz
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz'
  set θ : ℝ := (P.sectorAngle + |z.arg|) / 2
  obtain ⟨C_cea, _, hcea⟩ := P.cea_subspaceResolvent (θ := θ)
    (by dsimp only [θ]; linarith)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_pi_div_two, Complex.abs_arg_le_pi z,
      Real.pi_pos])
  have hzθ : z ∉ Complex.closedSector θ := by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨hz'.1, by dsimp only [θ]; linarith⟩
  obtain ⟨x_seq, hx_mem, hx_tend⟩ := A.approx (P.laxMilgramResolvent q hz f)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N ↦ C_cea z * ‖P.laxMilgramResolvent q hz f - x_seq N‖)
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
  · rw [norm_sub_rev]
    exact hcea q (A.subspace N) hzθ hz f ⟨x_seq N, hx_mem N⟩
  · have hlim : Tendsto (fun N ↦ ‖P.laxMilgramResolvent q hz f - x_seq N‖) atTop (nhds 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hx_tend
    simpa using (tendsto_const_nhds (x := C_cea z)).mul hlim

private lemma integrableOn_laxMilgramResTot_ray' (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    IntegrableOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f)
      P.rayAngle) (Set.Ioi 1) volume := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q (θ := θ)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  have hray_cont : ∀ {σ : ℝ}, |σ| = γ →
      ContinuousOn (fun r : ℝ ↦ P.laxMilgramResTot q (Complex.sectorRay σ r) f) (Set.Ioi 1) := by
    intro σ hσ
    rw [Metric.continuousOn_iff]
    intro r₀ (hr₀ : 1 < r₀) ε hε
    have hr₀_pos : 0 < r₀ := lt_trans zero_lt_one hr₀
    have hz₀_ω : Complex.sectorRay σ r₀ ∉ Complex.closedSector P.sectorAngle :=
      Complex.sectorRay_notMem_closedSector hr₀_pos
        (by rw [hσ]; exact P.sectorAngle_lt_rayAngle) (by rw [hσ]; linarith [Real.pi_pos])
    set M : ℝ := C_z * ‖G.embed (P.laxMilgramResolvent q hz₀_ω f)‖ + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    refine ⟨min (r₀ - 1) (ε / M), lt_min (sub_pos.mpr hr₀) (div_pos hε hM),
      fun r (hr : 1 < r) hdist ↦ ?_⟩
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    have hz_ω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
      Complex.sectorRay_notMem_closedSector hr_pos
        (by rw [hσ]; exact P.sectorAngle_lt_rayAngle) (by rw [hσ]; linarith [Real.pi_pos])
    have hz_θ : Complex.sectorRay σ r ∉ Complex.closedSector θ :=
      Complex.sectorRay_notMem_closedSector hr_pos
        (by rw [hσ]; dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
        (by rw [hσ]; linarith [Real.pi_pos])
    rw [dist_eq_norm, P.laxMilgramResTot_of_notMem q hz_ω, P.laxMilgramResTot_of_notMem q hz₀_ω,
      P.laxMilgramResolvent_apply, P.laxMilgramResolvent_apply]
    have hnorm_sub : ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ = dist r r₀ := by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, ← sub_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, Real.dist_eq]
    calc ‖(P.subspaceResolvent q hz_ω ⊤ f : V) - (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖
        ≤ C_z * ‖G.embed (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖ *
            ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ := hCz ⊤ f hz_θ hz_ω hz₀_ω
      _ ≤ M * dist r r₀ := by
          rw [hnorm_sub, ← P.laxMilgramResolvent_apply]
          dsimp only [M]; nlinarith [dist_nonneg (x := r) (y := r₀)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hmc : ContinuousOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      P.laxMilgramResTot q w f) γ) (Set.Ioi 1) := fun r hr ↦ by
    have ht' : ∀ σ : ℝ, |σ| = γ → ContinuousWithinAt (fun u : ℝ ↦
        Complex.exp ((σ : ℂ) * Complex.I) •
          (Complex.exp (-((t : ℂ) * Complex.sectorRay σ u)) •
            P.laxMilgramResTot q (Complex.sectorRay σ u) f)) (Set.Ioi 1) r := fun σ hσ ↦
      continuousWithinAt_const.smul ((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul
          (continuous_convSectorRay σ).continuousAt).neg).continuousWithinAt.smul
        (hray_cont hσ r hr))
    have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
    simp only [Complex.ofReal_neg] at h1
    exact h1.sub (ht' γ (abs_of_pos hγ0))
  refine integrableOn_convHankelRay_of_ae_bound (K_V * ‖f‖) hγ0 hγπ ht hmc fun r hr σ hσ ↦ ?_
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hwω := Complex.sectorRay_notMem_closedSector hr0
    (by rw [hσ]; exact P.sectorAngle_lt_rayAngle) (by rw [hσ]; linarith [Real.pi_pos])
  have hwθ := Complex.sectorRay_notMem_closedSector (ω := (P.sectorAngle + γ) / 2) hr0
    (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle]) (by rw [hσ]; linarith [Real.pi_pos])
  rw [P.laxMilgramResTot_of_notMem q hwω, P.laxMilgramResolvent_apply]
  exact (hbounds q ⊤ hwθ hwω).1 f

private lemma intervalIntegrable_laxMilgramResTot_arc' (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (t : ℝ) (f : Antidual V) :
    IntervalIntegrable (convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      P.laxMilgramResTot q w f) 1) volume P.rayAngle (2 * Real.pi - P.rayAngle) := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q (θ := θ)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, P.rayAngle_lt_pi_div_two,
      Real.pi_pos])
  have harc_cont : ContinuousOn (fun φ : ℝ ↦ P.laxMilgramResTot q (convArcPt 1 φ) f)
      (Set.Icc γ (2 * Real.pi - γ)) := by
    rw [Metric.continuousOn_iff]
    intro φ₀ hφ₀ ε hε
    have hz₀_ω : convArcPt 1 φ₀ ∉ Complex.closedSector P.sectorAngle :=
      notMem_closedSector_of_convArc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
        (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) zero_lt_one hφ₀
    set M : ℝ := C_z * ‖G.embed (P.laxMilgramResolvent q hz₀_ω f)‖ + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    have hcont_arc : Continuous (convArcPt 1) := by fun_prop
    obtain ⟨δ, hδ, hδ_arc⟩ := Metric.continuousAt_iff.mp (hcont_arc.continuousAt (x := φ₀))
      (ε / M) (div_pos hε hM)
    refine ⟨δ, hδ, fun φ hφ hdist ↦ ?_⟩
    have hz_ω : convArcPt 1 φ ∉ Complex.closedSector P.sectorAngle :=
      notMem_closedSector_of_convArc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
        (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) zero_lt_one hφ
    have hz_θ : convArcPt 1 φ ∉ Complex.closedSector θ :=
      notMem_closedSector_of_convArc
        (by dsimp only [θ]; linarith [P.sectorAngle_pos, P.rayAngle_pos])
        (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
        (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) zero_lt_one hφ
    rw [dist_eq_norm, P.laxMilgramResTot_of_notMem q hz_ω, P.laxMilgramResTot_of_notMem q hz₀_ω,
      P.laxMilgramResolvent_apply, P.laxMilgramResolvent_apply]
    calc ‖(P.subspaceResolvent q hz_ω ⊤ f : V) - (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖
        ≤ C_z * ‖G.embed (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖ *
            ‖convArcPt 1 φ - convArcPt 1 φ₀‖ := hCz ⊤ f hz_θ hz_ω hz₀_ω
      _ ≤ M * dist (convArcPt 1 φ) (convArcPt 1 φ₀) := by
          rw [dist_eq_norm, ← P.laxMilgramResolvent_apply]
          dsimp only [M]; nlinarith [norm_nonneg (convArcPt 1 φ - convArcPt 1 φ₀)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hδ_arc hdist) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  refine ContinuousOn.intervalIntegrable ?_
  rw [ContinuousOn, Set.uIcc_of_le (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos] :
    γ ≤ 2 * Real.pi - γ)]
  intro φ hφ
  have hw : Continuous (convArcPt 1) := by fun_prop
  exact (continuousAt_const.mul hw.continuousAt).continuousWithinAt.smul
    ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul hw.continuousAt).neg).continuousWithinAt.smul (harc_cont φ hφ))

private lemma subspacePartOp_resolvent_coe_eq (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {w : ℂ} (hw : w ∉ Complex.closedSector P.sectorAngle)
    (x : U) :
    ((P.subspacePartOp q U).resolvent w x : V) =
      (P.subspaceResolvent q hw U (G.pivot (G.embed (x : V))) : V) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (P.subspacePartOp_isResolventAt q hw U),
    P.subspaceHResolvent_apply]

private def galerkinDiffRes (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) (v : V) (N : ℕ) (w : ℂ) : V :=
  by classical
  exact if hw : w ∉ Complex.closedSector P.sectorAngle then
    have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    (P.subspaceResolvent q hw (A.subspace N)
      (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V) -
    P.laxMilgramResolvent q hw (G.pivot (G.embed v))
  else 0

private lemma galerkinDiffRes_of_notMem (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) (v : V) (N : ℕ) {w : ℂ}
    (hw : w ∉ Complex.closedSector P.sectorAngle) :
    have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    P.galerkinDiffRes A q v N w =
      (P.subspaceResolvent q hw (A.subspace N)
        (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V) -
      P.laxMilgramResolvent q hw (G.pivot (G.embed v)) := by
  classical dsimp only [galerkinDiffRes]; exact dite_eq_left hw

private lemma tendsto_galerkinDiffRes (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) (v : V) {w : ℂ}
    (hwω : w ∉ Complex.closedSector P.sectorAngle) :
    Tendsto (fun N : ℕ ↦ P.galerkinDiffRes A q v N w) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set θ : ℝ := (P.sectorAngle + |w.arg|) / 2
  have hw' := hwω
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hw'
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := θ) (by dsimp only [θ]; linarith)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_pi_div_two, Complex.abs_arg_le_pi w,
      Real.pi_pos])
  have hwθ : w ∉ Complex.closedSector θ := by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨hw'.1, by dsimp only [θ]; linarith⟩
  have hproj_tend := tendsto_embed_projInitial G A v
  have hres_tend := P.tendsto_subspaceResolvent_apply A q hwω (G.pivot (G.embed v))
  refine squeeze_zero (g := fun N ↦ K_V * ‖G.embed‖ *
      ‖G.embed (projInitial G (A.subspace N) v : V) - G.embed v‖ +
      ‖(P.subspaceResolvent q hwω (A.subspace N) (G.pivot (G.embed v)) : V) -
        P.laxMilgramResolvent q hwω (G.pivot (G.embed v))‖)
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
  · have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    rw [P.galerkinDiffRes_of_notMem A q v N hwω]
    have hpiv : G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v) =
        G.pivot (G.embed (projInitial G (A.subspace N) v : V)) - G.pivot (G.embed v) := by
      ext ψ; simp [inner_sub_right]
    have hsplit :
        (P.subspaceResolvent q hwω (A.subspace N)
          (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V) -
        P.laxMilgramResolvent q hwω (G.pivot (G.embed v)) =
        (P.subspaceResolvent q hwω (A.subspace N)
          (G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v)) : V) +
        ((P.subspaceResolvent q hwω (A.subspace N) (G.pivot (G.embed v)) : V) -
          P.laxMilgramResolvent q hwω (G.pivot (G.embed v))) := by
      rw [hpiv, map_sub, Submodule.coe_sub]; abel
    rw [hsplit]
    calc ‖(P.subspaceResolvent q hwω (A.subspace N)
            (G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v)) : V) +
          ((P.subspaceResolvent q hwω (A.subspace N) (G.pivot (G.embed v)) : V) -
            P.laxMilgramResolvent q hwω (G.pivot (G.embed v)))‖
        ≤ ‖(P.subspaceResolvent q hwω (A.subspace N)
              (G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v)) : V)‖ +
          ‖(P.subspaceResolvent q hwω (A.subspace N) (G.pivot (G.embed v)) : V) -
            P.laxMilgramResolvent q hwω (G.pivot (G.embed v))‖ := norm_add_le _ _
      _ ≤ K_V * ‖G.embed‖ * ‖G.embed (projInitial G (A.subspace N) v : V) - G.embed v‖ +
          ‖(P.subspaceResolvent q hwω (A.subspace N) (G.pivot (G.embed v)) : V) -
            P.laxMilgramResolvent q hwω (G.pivot (G.embed v))‖ := by
          refine add_le_add ?_ le_rfl
          calc ‖(P.subspaceResolvent q hwω (A.subspace N)
                  (G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v)) : V)‖
              ≤ K_V * ‖G.pivot (G.embed (projInitial G (A.subspace N) v : V) - G.embed v)‖ :=
                (hbounds q (A.subspace N) hwθ hwω).1 _
            _ ≤ K_V * (‖G.embed‖ *
                  ‖G.embed (projInitial G (A.subspace N) v : V) - G.embed v‖) :=
                mul_le_mul_of_nonneg_left (G.norm_pivot_le _) hKV.le
            _ = K_V * ‖G.embed‖ *
                  ‖G.embed (projInitial G (A.subspace N) v : V) - G.embed v‖ := by ring
  · have h1 := ((tendsto_const_nhds (x := K_V * ‖G.embed‖)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp hproj_tend)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hres_tend)
    simpa using h1

/-- Pointwise convergence of the Galerkin discrete semigroup operator
$\hat{\mathbf{A}}^N(\mathbf{q}) \pi^N v \to \hat{\mathbf{A}}(\mathbf{q}) v$ in $V$ for
$t > 0$ under **C1**. -/
theorem tendsto_galerkinDiscreteA_projInitial_apply (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) {t : ℝ} (ht : 0 < t) (v : V) :
    Tendsto (fun N : ℕ ↦
        (P.galerkinDiscreteA q t (A.subspace N) (projInitial G (A.subspace N) v) : V))
      atTop (nhds (P.discreteA q t v)) := by
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  have hdiffRes_bound : ∀ (N : ℕ) {w : ℂ} (hwθ : w ∉ Complex.closedSector ((P.sectorAngle + γ) / 2))
      (hwω : w ∉ Complex.closedSector P.sectorAngle),
      ‖P.galerkinDiffRes A q v N w‖ ≤ 2 * K_V * ‖G.embed‖ * ‖G.embed v‖ := fun N w hwθ hwω ↦ by
    have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    rw [P.galerkinDiffRes_of_notMem A q v N hwω, P.laxMilgramResolvent_apply]
    have htop := completeSpace_top (V := V)
    have h1 : ‖(P.subspaceResolvent q hwω (A.subspace N)
        (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V)‖ ≤
        K_V * ‖G.embed‖ * ‖G.embed v‖ := by
      calc ‖(P.subspaceResolvent q hwω (A.subspace N)
              (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V)‖
          ≤ K_V * ‖G.pivot (G.embed (projInitial G (A.subspace N) v : V))‖ :=
            (hbounds q (A.subspace N) hwθ hwω).1 _
        _ ≤ K_V * (‖G.embed‖ * ‖G.embed (projInitial G (A.subspace N) v : V)‖) :=
            mul_le_mul_of_nonneg_left (G.norm_pivot_le _) hKV.le
        _ ≤ K_V * (‖G.embed‖ * ‖G.embed v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_embed_projH_le G _ _) (norm_nonneg _)) hKV.le
        _ = K_V * ‖G.embed‖ * ‖G.embed v‖ := by ring
    have h2 : ‖(P.subspaceResolvent q hwω ⊤ (G.pivot (G.embed v)) : V)‖ ≤
        K_V * ‖G.embed‖ * ‖G.embed v‖ := by
      calc ‖(P.subspaceResolvent q hwω ⊤ (G.pivot (G.embed v)) : V)‖
          ≤ K_V * ‖G.pivot (G.embed v)‖ := (hbounds q ⊤ hwθ hwω).1 _
        _ ≤ K_V * (‖G.embed‖ * ‖G.embed v‖) :=
            mul_le_mul_of_nonneg_left (G.norm_pivot_le _) hKV.le
        _ = K_V * ‖G.embed‖ * ‖G.embed v‖ := by ring
    calc ‖(P.subspaceResolvent q hwω (A.subspace N)
            (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V) -
          (P.subspaceResolvent q hwω ⊤ (G.pivot (G.embed v)) : V)‖
        ≤ ‖(P.subspaceResolvent q hwω (A.subspace N)
              (G.pivot (G.embed (projInitial G (A.subspace N) v : V))) : V)‖ +
          ‖(P.subspaceResolvent q hwω ⊤ (G.pivot (G.embed v)) : V)‖ := norm_sub_le _ _
      _ ≤ 2 * K_V * ‖G.embed‖ * ‖G.embed v‖ := by linarith
  have hresN_ray_sub : ∀ (N : ℕ),
    IntegrableOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      (P.subspacePartOp q (A.subspace N)).resolvent w
        (projInitial G (A.subspace N) v)) γ) (Set.Ioi 1) volume := fun N ↦ by
    have hA := P.isSectorialOfAngle_subspacePartOp q (A.subspace N)
    obtain ⟨K, hK, hbd⟩ := hA.exists_resolvent_bound (θ := (P.sectorAngle + γ) / 2)
      (by linarith [P.sectorAngle_lt_rayAngle])
      (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
    have hmc : ContinuousOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        (P.subspacePartOp q (A.subspace N)).resolvent w
          (projInitial G (A.subspace N) v)) γ) (Set.Ioi 1) := fun r (hr : 1 < r) ↦ by
      have ht' : ∀ σ : ℝ, |σ| = γ → ContinuousWithinAt (fun u : ℝ ↦
          Complex.exp ((σ : ℂ) * Complex.I) •
            (Complex.exp (-((t : ℂ) * Complex.sectorRay σ u)) •
              ((P.subspacePartOp q (A.subspace N)).resolvent (Complex.sectorRay σ u)
                (projInitial G (A.subspace N) v)))) (Set.Ioi 1) r := fun σ hσ ↦ by
        have hres := hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector
          (lt_trans zero_lt_one hr) (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
          (by rw [hσ]; linarith [Real.pi_pos]))
        have hres_cont : ContinuousAt
            (fun u : ℝ ↦ (P.subspacePartOp q (A.subspace N)).resolvent (Complex.sectorRay σ u)
              (projInitial G (A.subspace N) v)) r :=
          (((ContinuousLinearMap.apply ℂ _ _).continuous.continuousAt).comp
            (((LinearPMap.analyticOnNhd_resolvent _ _ hres).continuousAt).comp
              (continuous_convSectorRay σ).continuousAt))
        have hexp_cont : ContinuousAt
            (fun u : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.sectorRay σ u))) r :=
          Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (continuous_convSectorRay σ).continuousAt).neg
        exact ((continuousAt_const (y := Complex.exp ((σ : ℂ) * Complex.I))).smul
          (hexp_cont.smul hres_cont)).continuousWithinAt
      have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
      simp only [Complex.ofReal_neg] at h1
      exact h1.sub (ht' γ (abs_of_pos hγ0))
    refine integrableOn_convHankelRay_of_ae_bound (K * ‖projInitial G (A.subspace N) v‖)
      hγ0 hγπ ht hmc fun r hr σ hσ ↦ ?_
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hnot := Complex.sectorRay_notMem_closedSector (ω := (P.sectorAngle + γ) / 2) hr0
      (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle]) (by rw [hσ]; linarith [Real.pi_pos])
    have hres := hbd _ hnot
    rw [norm_smul, Complex.norm_sectorRay σ hr0.le] at hres
    have hb : ‖(P.subspacePartOp q (A.subspace N)).resolvent (Complex.sectorRay σ r)‖ ≤ K :=
      ((le_div_iff₀ hr0).mpr (by linarith)).trans (div_le_self hK.le hr.le)
    exact ((P.subspacePartOp q (A.subspace N)).resolvent _).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hresN_ray : ∀ (N : ℕ), IntegrableOn (convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      ((P.subspacePartOp q (A.subspace N)).resolvent w
        (projInitial G (A.subspace N) v) : V)) γ) (Set.Ioi 1) volume := fun N ↦ by
    let embN : A.subspace N →L[ℂ] V := (A.subspace N).subtypeL
    exact (IntegrableOn.congr_fun (embN.integrable_comp (hresN_ray_sub N)) (fun r _ ↦ by
      dsimp only [convHankelRay]
      rw [embN.map_sub, embN.map_smul, embN.map_smul, embN.map_smul, embN.map_smul]
      rfl) measurableSet_Ioi)
  have hresN_arc_sub : ∀ (N : ℕ),
    IntervalIntegrable (convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      (P.subspacePartOp q (A.subspace N)).resolvent w
        (projInitial G (A.subspace N) v)) 1) volume γ (2 * Real.pi - γ) := fun N ↦ by
    have hA := P.isSectorialOfAngle_subspacePartOp q (A.subspace N)
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)]
    intro φ hφ
    have hw : Continuous (convArcPt 1) := by fun_prop
    have hres := hA.mem_resolventSet (notMem_closedSector_of_convArc hA.nonneg
      P.sectorAngle_lt_rayAngle (by linarith [Real.pi_pos]) zero_lt_one hφ)
    have hres_cont : ContinuousAt
        (fun ψ : ℝ ↦ (P.subspacePartOp q (A.subspace N)).resolvent (convArcPt 1 ψ)
          (projInitial G (A.subspace N) v)) φ :=
      (((ContinuousLinearMap.apply ℂ _ _).continuous.continuousAt).comp
        (((LinearPMap.analyticOnNhd_resolvent _ _ hres).continuousAt).comp hw.continuousAt))
    exact ((continuousAt_const.mul hw.continuousAt).smul
      ((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hw.continuousAt).neg).smul hres_cont)).continuousWithinAt
  have hresN_arc : ∀ (N : ℕ),
    IntervalIntegrable (convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      ((P.subspacePartOp q (A.subspace N)).resolvent w
        (projInitial G (A.subspace N) v) : V)) 1) volume γ (2 * Real.pi - γ) := fun N ↦ by
    let embN : A.subspace N →L[ℂ] V := (A.subspace N).subtypeL
    exact ⟨IntegrableOn.congr_fun (embN.integrable_comp (hresN_arc_sub N).1) (fun φ _ ↦ by
        dsimp only [convHankelArc]; rw [embN.map_smul, embN.map_smul]; rfl) measurableSet_Ioc,
      IntegrableOn.congr_fun (embN.integrable_comp (hresN_arc_sub N).2) (fun φ _ ↦ by
        dsimp only [convHankelArc]; rw [embN.map_smul, embN.map_smul]; rfl) measurableSet_Ioc⟩
  have hresV_ray := P.integrableOn_laxMilgramResTot_ray' q ht (G.pivot (G.embed v))
  have hresV_arc := P.intervalIntegrable_laxMilgramResTot_arc' q t (G.pivot (G.embed v))
  have hres_pt : ∀ (N : ℕ) {w : ℂ} (hw : w ∉ Complex.closedSector P.sectorAngle),
      ((P.subspacePartOp q (A.subspace N)).resolvent w (projInitial G (A.subspace N) v) : V) -
        P.laxMilgramResTot q w (G.pivot (G.embed v)) = P.galerkinDiffRes A q v N w := by
    intro N w hw
    have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    rw [P.subspacePartOp_resolvent_coe_eq q (A.subspace N) hw, P.laxMilgramResTot_of_notMem q hw,
      P.galerkinDiffRes_of_notMem A q v N hw]
  have hpt_ray : ∀ (N : ℕ) {r : ℝ}, 1 < r →
      convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        ((P.subspacePartOp q (A.subspace N)).resolvent w
          (projInitial G (A.subspace N) v) : V) -
        Complex.exp (-((t : ℂ) * w)) •
          P.laxMilgramResTot q w (G.pivot (G.embed v))) γ r =
      convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.galerkinDiffRes A q v N w) γ r := by
    intro N r (hr : 1 < r)
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have h1 := hres_pt N (Complex.sectorRay_notMem_closedSector hr0
      (by rw [abs_neg, abs_of_pos hγ0]; exact P.sectorAngle_lt_rayAngle)
      (by rw [abs_neg, abs_of_pos hγ0]; linarith [Real.pi_pos]))
    have h2 := hres_pt N (Complex.sectorRay_notMem_closedSector hr0
      (by rw [abs_of_pos hγ0]; exact P.sectorAngle_lt_rayAngle)
      (by rw [abs_of_pos hγ0]; linarith [Real.pi_pos]))
    dsimp only [convHankelRay]
    rw [← smul_sub, ← smul_sub, h1, h2]
  have hpt_arc : ∀ (N : ℕ) {φ : ℝ}, φ ∈ Set.Icc γ (2 * Real.pi - γ) →
      convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        ((P.subspacePartOp q (A.subspace N)).resolvent w
          (projInitial G (A.subspace N) v) : V) -
        Complex.exp (-((t : ℂ) * w)) •
          P.laxMilgramResTot q w (G.pivot (G.embed v))) 1 φ =
      convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.galerkinDiffRes A q v N w) 1 φ := by
    intro N φ hφ
    have hwω := notMem_closedSector_of_convArc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
      (by linarith [Real.pi_pos]) zero_lt_one hφ
    dsimp only [convHankelArc]
    rw [← smul_sub, hres_pt N hwω]
  have hdiff_eq : ∀ (N : ℕ),
      (P.galerkinDiscreteA q t (A.subspace N) (projInitial G (A.subspace N) v) : V) -
        P.discreteA q t v =
      Real.exp (P.shiftConst * t) •
        convHankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.galerkinDiffRes A q v N w) γ 1 := by
    intro N
    have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
    have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
    let embN : A.subspace N →L[ℂ] V := (A.subspace N).subtypeL
    have hgal : (P.galerkinDiscreteA q t (A.subspace N) (projInitial G (A.subspace N) v) : V) =
        Real.exp (P.shiftConst * t) •
          convHankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            ((P.subspacePartOp q (A.subspace N)).resolvent w
              (projInitial G (A.subspace N) v) : V)) γ 1 := by
      rw [P.galerkinDiscreteA_apply, P.galerkinSemigroupVOp_of_pos q (A.subspace N) ht,
        P.subspaceSemigroup_eq_dunfordOp q (A.subspace N) ht,
        dunfordSemigroupOp_apply_eq_convHankelContour (P.isSectorialOfAngle_subspacePartOp q
          (A.subspace N)) P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two ht,
        Submodule.coe_smul_of_tower]
      congr 1
      change embN (convHankelContour _ γ 1) = convHankelContour _ γ 1
      dsimp only [convHankelContour]
      rw [embN.map_smul, embN.map_add, ← embN.integral_comp_comm (hresN_ray_sub N),
        ← embN.intervalIntegral_comp_comm (hresN_arc_sub N)]
      refine congrArg _ (congrArg₂ _ ?_ ?_)
      · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        dsimp only [convHankelRay]; rw [embN.map_sub, embN.map_smul, embN.map_smul,
          embN.map_smul, embN.map_smul]; rfl
      · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        dsimp only [convHankelArc]; rw [embN.map_smul, embN.map_smul]; rfl
    have hdisc : P.discreteA q t v =
        Real.exp (P.shiftConst * t) •
          convHankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            P.laxMilgramResTot q w (G.pivot (G.embed v))) γ 1 := by
      rw [P.discreteA_apply, P.dunfordSemigroupVOp_of_pos q ht,
        P.dunfordSemigroupV_apply_of_pos q ht, convHankelContour_eq_hankelContour]
    rw [hgal, hdisc, ← smul_sub,
      convHankelContour_sub (hresN_ray N) hresV_ray (hresN_arc N) hresV_arc]
    congr 1
    dsimp only [convHankelContour]
    congr 1
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hpt_ray N hr
    · refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
      exact hpt_arc N hφ
  have hray_tend : Tendsto (fun N : ℕ ↦
      ∫ r in Set.Ioi (1 : ℝ),
        convHankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.galerkinDiffRes A q v N w) γ r) atTop (nhds 0) := by
    rw [← MeasureTheory.integral_zero (G := V) (μ := volume.restrict (Set.Ioi (1 : ℝ)))]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ ↦ (4 * K_V * ‖G.embed‖ * ‖G.embed v‖) * Real.exp (-(t * Real.cos γ) * r))
      ?_ ?_ ((integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1).const_mul _) ?_
    · filter_upwards with N
      refine ((hresN_ray N).sub hresV_ray).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      rw [← hpt_ray N hr, Pi.sub_apply]
      dsimp only [convHankelRay, γ]
      simp only [smul_sub]
      abel
    · filter_upwards with N
      have hae := ae_norm_convHankelRay_le_of_bound (g := P.galerkinDiffRes A q v N)
        (t := t) (2 * K_V * ‖G.embed‖ * ‖G.embed v‖) hγ0 fun r hr σ hσ ↦ by
        have hr0 : 0 < r := lt_trans zero_lt_one hr
        have hwω := Complex.sectorRay_notMem_closedSector hr0
          (by rw [hσ]; exact P.sectorAngle_lt_rayAngle) (by rw [hσ]; linarith [Real.pi_pos])
        have hwθ := Complex.sectorRay_notMem_closedSector (ω := (P.sectorAngle + γ) / 2) hr0
          (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle]) (by rw [hσ]; linarith [Real.pi_pos])
        exact hdiffRes_bound N hwθ hwω
      filter_upwards [hae] with r hr_le
      simpa only [show 2 * (2 * K_V * ‖G.embed‖ * ‖G.embed v‖) =
        4 * K_V * ‖G.embed‖ * ‖G.embed v‖ by ring] using hr_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have ht' : ∀ σ : ℝ, |σ| = γ → Tendsto (fun N : ℕ ↦
          Complex.exp ((σ : ℂ) * Complex.I) •
            (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) •
              P.galerkinDiffRes A q v N (Complex.sectorRay σ r))) atTop (nhds 0) := fun σ hσ ↦ by
        have hwω := Complex.sectorRay_notMem_closedSector hr0
          (by rw [hσ]; exact P.sectorAngle_lt_rayAngle) (by rw [hσ]; linarith [Real.pi_pos])
        have hsmul := (tendsto_const_nhds (x := Complex.exp ((σ : ℂ) * Complex.I))).smul
          ((tendsto_const_nhds (x := Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)))).smul
            (P.tendsto_galerkinDiffRes A q v hwω))
        simpa only [smul_zero] using hsmul
      have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
      simp only [Complex.ofReal_neg] at h1
      simpa only [sub_zero] using h1.sub (ht' γ (abs_of_pos hγ0))
  have harc_tend : Tendsto (fun N : ℕ ↦
      ∫ φ in γ..(2 * Real.pi - γ),
        convHankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.galerkinDiffRes A q v N w) 1 φ) atTop (nhds 0) := by
    rw [← intervalIntegral.integral_zero (E := V) (a := γ) (b := 2 * Real.pi - γ) (μ := volume)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (2 * K_V * ‖G.embed‖ * ‖G.embed v‖) * Real.exp t)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards with N
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)]
      exact ((hresN_arc N).sub hresV_arc).1.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun φ hφ ↦ by
          rw [← hpt_arc N ⟨hφ.1.le, hφ.2⟩]; dsimp only [convHankelArc]; rw [smul_sub])
    · filter_upwards with N
      refine Eventually.of_forall fun φ hφ ↦ ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
      have hφ' : φ ∈ Set.Icc γ (2 * Real.pi - γ) := ⟨hφ.1.le, hφ.2⟩
      have hwω := notMem_closedSector_of_convArc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
        (by linarith [Real.pi_pos]) zero_lt_one hφ'
      have hwθ : convArcPt 1 φ ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
        notMem_closedSector_of_convArc (by linarith [P.sectorAngle_pos, hγ0])
          (by linarith [P.sectorAngle_lt_rayAngle]) (by linarith [Real.pi_pos]) zero_lt_one hφ'
      dsimp only [convHankelArc]
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_convArcPt zero_le_one φ,
        one_mul, Complex.norm_exp]
      have hre : (-((t : ℂ) * convArcPt 1 φ)).re ≤ t := by
        have h1 : (-((t : ℂ) * convArcPt 1 φ)).re = -t * Real.cos φ := by
          dsimp only [convArcPt]
          rw [Complex.ofReal_one, one_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
          ring
        rw [h1]
        nlinarith [Real.neg_one_le_cos φ]
      calc Real.exp (-((t : ℂ) * convArcPt 1 φ)).re * ‖P.galerkinDiffRes A q v N (convArcPt 1 φ)‖
          ≤ Real.exp t * (2 * K_V * ‖G.embed‖ * ‖G.embed v‖) :=
            mul_le_mul (Real.exp_le_exp.mpr hre) (hdiffRes_bound N hwθ hwω) (norm_nonneg _)
              (Real.exp_nonneg _)
        _ = (2 * K_V * ‖G.embed‖ * ‖G.embed v‖) * Real.exp t := mul_comm _ _
    · refine Eventually.of_forall fun φ hφ ↦ ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
      have hφ' : φ ∈ Set.Icc γ (2 * Real.pi - γ) := ⟨hφ.1.le, hφ.2⟩
      have hwω := notMem_closedSector_of_convArc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
        (by linarith [Real.pi_pos]) zero_lt_one hφ'
      dsimp only [convHankelArc]
      have hsmul := (tendsto_const_nhds (x := Complex.I * convArcPt 1 φ)).smul
        ((tendsto_const_nhds (x := Complex.exp (-((t : ℂ) * convArcPt 1 φ)))).smul
          (P.tendsto_galerkinDiffRes A q v hwω))
      simpa only [smul_zero] using hsmul
  have hcont_tend : Tendsto (fun N : ℕ ↦
      convHankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.galerkinDiffRes A q v N w) γ 1) atTop (nhds 0) := by
    have hsum := hray_tend.add harc_tend
    rw [add_zero] at hsum
    simpa only [convHankelContour, smul_zero] using
      (tendsto_const_nhds (x := (2 * Real.pi * Complex.I : ℂ)⁻¹)).smul hsum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hdiff_eq]
  have hfinal := (tendsto_const_nhds (x := Real.exp (P.shiftConst * t))).smul hcont_tend
  rw [smul_zero] at hfinal
  simpa only [sub_zero, norm_zero] using hfinal.norm

end ParabolicFormFamily

end Papers.arxiv_2304_12327
