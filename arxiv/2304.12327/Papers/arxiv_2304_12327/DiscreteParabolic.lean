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

public import Papers.arxiv_2304_12327.ParabolicSemigroup

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Sampled-Time Discrete Parabolic Systems

Constructs the $V$-level Dunford–Hankel analytic semigroup $e^{t \mathbf{A}(\mathbf{q})}$ and
the sampled-time discrete operators $(\hat{\mathbf{A}}, \hat{\mathbf{B}}, \hat{\mathbf{C}})$ and
discrete state/output trajectories $(x_k, y_k)$ for an abstract parabolic system, and proves
strong parameter continuity and uniform-in-$\mathbf{q}$ operator-norm bounds.

## Main declarations

* `Papers.arxiv_2304_12327.ParabolicFormFamily.dunfordSemigroupV`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.dunfordSemigroupV_apply_of_pos`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.dunfordSemigroupVOp`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.exists_dunfordSemigroupV_bounds`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.exists_dunfordSemigroupV_param_lip`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.exists_norm_dunfordSemigroupVOp_le`: $V$-level
  Dunford–Hankel semigroup, parabolic smoothing bounds, and parameter Lipschitz continuity.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.discreteA`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.discreteB`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.discreteC`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.discreteState`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.discreteOutput`: sampled-time operators and
  discrete state/output trajectories (Eqs. (19)–(20)) with strong parameter
  continuity.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6 (lines 491–496): sampled-time
  operators $\hat{\mathbf{A}}(\mathbf{q})$, $\hat{\mathbf{B}}(\mathbf{q})$,
  $\hat{\mathbf{C}}(\mathbf{q})$ and discrete-time model (Eqs. (19)–(20)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Private inner-product and Hankel-contour helpers -/

section Helpers

/-- The pivot map $H \toL[\mathbb{R}] V^*$ of a Gelfand triple as a real continuous linear map. -/
def pivotCLM {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : GelfandTriple V H) : H →L[ℝ] Antidual V :=
  LinearMap.mkContinuous
    { toFun := G.pivot
      map_add' := fun g₁ g₂ ↦ by ext ψ; simp [inner_add_right]
      map_smul' := fun r g ↦ by
        ext ψ
        rw [RingHom.id_apply]
        change ⟪G.embed ψ, r • g⟫_ℂ = r * ⟪G.embed ψ, g⟫_ℂ
        rw [← Complex.coe_smul, inner_smul_right] }
    ‖G.embed‖
    (fun g ↦ G.norm_pivot_le g)

private abbrev arcPt (ρ φ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

private lemma arcPt_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : arcPt ρ φ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

private lemma norm_arcPt {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : ‖arcPt ρ φ‖ = ρ := by
  simp [arcPt, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ]

private lemma continuous_sectorRay (σ : ℝ) : Continuous (Complex.sectorRay σ) := by
  rw [show Complex.sectorRay σ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def σ)]
  fun_prop

private lemma exp_add_two_pi_mul_I (φ : ℝ) :
    Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma notMem_closedSector_of_arc {ω γ ρ φ : ℝ} (hω : 0 ≤ ω) (hωγ : ω < γ)
    (hγπ : γ < Real.pi) (hρ : 0 < ρ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) :
    arcPt ρ φ ∉ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨arcPt_ne_zero hρ φ, ?_⟩
  rw [Complex.arg_real_mul _ hρ]
  rcases le_or_gt φ Real.pi with hle | hgt
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, Real.pi_pos], hle⟩,
      abs_of_pos (lt_of_le_of_lt hω hωγ |>.trans_le hφ.1)]
    linarith [hφ.1]
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_add_cancel] using exp_add_two_pi_mul_I (φ - 2 * Real.pi)
    rw [hexp, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hφ.2, hγπ, hω, hωγ]⟩,
      abs_of_neg (by linarith [hφ.2, hω, hωγ])]
    linarith [hφ.2, hωγ]

private lemma re_ofReal_mul_sectorRay (t r γ σ : ℝ) (hσ : |σ| = γ) :
    ((t : ℂ) * Complex.sectorRay σ r).re = t * r * Real.cos γ := by
  have h1 : (t : ℂ) * Complex.sectorRay σ r =
      ((t * r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) := by
    rw [Complex.sectorRay_def]; push_cast; ring
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_abs σ, hσ]

private lemma norm_exp_neg_ofReal_mul_sectorRay (t r γ σ : ℝ) (hσ : |σ| = γ) :
    ‖Complex.exp (-((t : ℂ) * Complex.sectorRay σ r))‖ = Real.exp (-(t * Real.cos γ) * r) := by
  rw [Complex.norm_exp, Complex.neg_re, re_ofReal_mul_sectorRay t r γ σ hσ]; ring_nf

private lemma norm_exp_neg_ofReal_mul_arcPt {t ρ φ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ‖Complex.exp (-((t : ℂ) * arcPt ρ φ))‖ ≤ Real.exp (t * ρ) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_arcPt hρ]

private abbrev hankelRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ r : ℝ) : E :=
  Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r) -
    Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)

private abbrev hankelArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (ρ φ : ℝ) : E :=
  (Complex.I * arcPt ρ φ) • g (arcPt ρ φ)

/-- Hankel contour integral $(2\pi i)^{-1}\int_{\Gamma_{\gamma,\rho}} g(w)\,\mathrm{d}w$ along
two rays at angle $\pm\gamma$ and a circular arc of radius $\rho$. -/
def hankelContour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ((∫ r in Set.Ioi ρ, hankelRay g γ r) + ∫ φ in γ..(2 * Real.pi - γ), hankelArc g ρ φ)

/-- Explicit formula for `hankelContour` exposing the ray and arc integrands. -/
theorem hankelContour_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) :
    hankelContour g γ ρ =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ((∫ r in Set.Ioi ρ,
            Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r) -
              Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)) +
          ∫ φ in γ..(2 * Real.pi - γ),
            (Complex.I * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) •
              g ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
  unfold hankelContour
  rfl

private lemma hankelContour_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : ℂ → E} {γ ρ : ℝ}
    (hr₁ : IntegrableOn (hankelRay g₁ γ) (Set.Ioi ρ) volume)
    (hr₂ : IntegrableOn (hankelRay g₂ γ) (Set.Ioi ρ) volume)
    (ha₁ : IntervalIntegrable (hankelArc g₁ ρ) volume γ (2 * Real.pi - γ))
    (ha₂ : IntervalIntegrable (hankelArc g₂ ρ) volume γ (2 * Real.pi - γ)) :
    hankelContour g₁ γ ρ + hankelContour g₂ γ ρ = hankelContour (fun w ↦ g₁ w + g₂ w) γ ρ := by
  dsimp only [hankelContour]
  rw [← smul_add, add_add_add_comm, ← integral_add hr₁ hr₂,
    ← intervalIntegral.integral_add ha₁ ha₂]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [hankelRay]; simp only [smul_add]; abel
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [hankelArc]; rw [smul_add]

private lemma hankelContour_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {g : ℂ → E} {γ ρ : ℝ} :
    c • hankelContour g γ ρ = hankelContour (fun w ↦ c • g w) γ ρ := by
  dsimp only [hankelContour]
  rw [smul_comm, smul_add, ← integral_smul, ← intervalIntegral.integral_smul]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [hankelRay]; rw [smul_sub, smul_comm c, smul_comm c]
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [hankelArc]; rw [smul_comm c]

private lemma hankelContour_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : ℂ → E} {γ ρ : ℝ}
    (hr₁ : IntegrableOn (hankelRay g₁ γ) (Set.Ioi ρ) volume)
    (hr₂ : IntegrableOn (hankelRay g₂ γ) (Set.Ioi ρ) volume)
    (ha₁ : IntervalIntegrable (hankelArc g₁ ρ) volume γ (2 * Real.pi - γ))
    (ha₂ : IntervalIntegrable (hankelArc g₂ ρ) volume γ (2 * Real.pi - γ)) :
    hankelContour g₁ γ ρ - hankelContour g₂ γ ρ = hankelContour (fun w ↦ g₁ w - g₂ w) γ ρ := by
  dsimp only [hankelContour]
  rw [← smul_sub, add_sub_add_comm, ← integral_sub hr₁ hr₂,
    ← intervalIntegral.integral_sub ha₁ ha₂]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [hankelRay]; simp only [smul_sub]; abel
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [hankelArc]; rw [smul_sub]

private lemma norm_hankelContour_one_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ t M_ray M_arc : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (ht : 0 < t) (hM_ray : 0 ≤ M_ray)
    (hray : ∀ r : ℝ, 1 < r → ∀ σ : ℝ, |σ| = γ →
      ‖g (Complex.sectorRay σ r)‖ ≤ M_ray * Real.exp (-(t * Real.cos γ) * r))
    (harc : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ), ‖g (arcPt 1 φ)‖ ≤ M_arc) :
    ‖hankelContour g γ 1‖ ≤
      (2 * Real.pi)⁻¹ * (2 * M_ray / (t * Real.cos γ) +
        (2 * Real.pi - 2 * γ) * M_arc) := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  have hray_norm : ‖∫ r in Set.Ioi (1 : ℝ), hankelRay g γ r‖ ≤ 2 * M_ray / (t * Real.cos γ) := by
    calc ‖∫ r in Set.Ioi (1 : ℝ), hankelRay g γ r‖
        ≤ ∫ r in Set.Ioi (1 : ℝ), (2 * M_ray) * Real.exp (-(t * Real.cos γ) * r) :=
          norm_integral_le_of_norm_le
            ((integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1).const_mul _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
                have ht' : ∀ σ : ℝ, |σ| = γ →
                    ‖Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r)‖ ≤
                      M_ray * Real.exp (-(t * Real.cos γ) * r) := fun σ hσ ↦ by
                  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hray r hr σ hσ
                have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
                simp only [Complex.ofReal_neg] at h1
                exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)]))
      _ = 2 * M_ray * Real.exp (-(t * Real.cos γ) * 1) / (t * Real.cos γ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1,
            neg_div_neg_eq, mul_div_assoc]
      _ ≤ 2 * M_ray / (t * Real.cos γ) := by
          have hexp : Real.exp (-(t * Real.cos γ) * 1) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ht hcos])
          simpa only [mul_one] using div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) (mul_pos ht hcos).le
  have harc_norm : ‖∫ φ in γ..(2 * Real.pi - γ), hankelArc g 1 φ‖ ≤
      (2 * Real.pi - 2 * γ) * M_arc := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_arc)
      fun φ hφ ↦ ?_).trans_eq (by
        rw [show 2 * Real.pi - γ - γ = 2 * Real.pi - 2 * γ by ring,
          abs_of_nonneg (by linarith [Real.pi_pos])]; ring)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    dsimp only [hankelArc]
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_arcPt zero_lt_one, one_mul]
    exact harc φ ⟨hφ.1.le, hφ.2⟩
  dsimp only [hankelContour]
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hray_norm harc_norm))
    (by positivity)

private lemma integral_Ioi_rpow_half_exp_le {a : ℝ} (ha : 0 < a) :
    ∫ r in Set.Ioi (1 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r) ≤ 3 * a ^ (-(1 / 2 : ℝ)) := by
  have hint_exp : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r)) (Set.Ioi 1) volume :=
    integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 1
  have hint_all : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r))
      (Set.Ioi 1) volume := by
    refine hint_exp.mono'
      ((ContinuousOn.mul
        (show ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) from fun r (hr : 1 < r) ↦
          (Real.continuousAt_rpow_const r (-(1 / 2 : ℝ))
            (Or.inl (lt_trans zero_lt_one hr).ne')).continuousWithinAt)
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    rw [Real.norm_of_nonneg (by positivity [lt_trans zero_lt_one hr])]
    have hrpow : r ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hr.le (by norm_num)).trans_eq (Real.one_rpow _)
    exact mul_le_of_le_one_left (Real.exp_nonneg _) hrpow
  rcases le_or_gt 1 a with ha1 | ha1
  · calc ∫ r in Set.Ioi (1 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)
        ≤ ∫ r in Set.Ioi (1 : ℝ), Real.exp (-a * r) := by
          refine setIntegral_mono_on hint_all hint_exp measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_
          have hrpow : r ^ (-(1 / 2 : ℝ)) ≤ 1 :=
            (Real.rpow_le_rpow_of_nonpos zero_lt_one hr.le (by norm_num)).trans_eq (Real.one_rpow _)
          exact mul_le_of_le_one_left (Real.exp_nonneg _) hrpow
      _ = Real.exp (-a * 1) / a := by
          rw [integral_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 1, neg_div_neg_eq]
      _ ≤ 1 / a := div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) ha.le
      _ ≤ 3 * a ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one a]
          have h1 : a ^ (-1 : ℝ) ≤ a ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
          linarith [Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ))]
  · have hainv_gt : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha1
    have hsplit : (∫ r in Set.Ioi (1 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)) =
        (∫ r in Set.Ioc 1 a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)) +
        ∫ r in Set.Ioi a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_all.mono_set (Set.Ioi_subset_Ioi hainv_gt.le)), Set.Ioc_union_Ioi_eq_Ioi hainv_gt.le]
    have hpart1 : (∫ r in Set.Ioc 1 a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)) ≤
        2 * a ^ (-(1 / 2 : ℝ)) := by
      have hint_rpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) volume 0 a⁻¹ :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      calc ∫ r in Set.Ioc 1 a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)
          ≤ ∫ r in Set.Ioc 1 a⁻¹, r ^ (-(1 / 2 : ℝ)) := by
            refine setIntegral_mono_on (hint_all.mono_set Set.Ioc_subset_Ioi_self)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr ha.le)).mp
                hint_rpow |>.mono_set (Set.Ioc_subset_Ioc_left zero_le_one))
              measurableSet_Ioc fun r hr ↦ ?_
            exact mul_le_of_le_one_right (Real.rpow_nonneg (lt_trans zero_lt_one hr.1).le _)
              (Real.exp_le_one_iff.mpr (by nlinarith [lt_trans zero_lt_one hr.1]))
        _ ≤ ∫ r in Set.Ioc 0 a⁻¹, r ^ (-(1 / 2 : ℝ)) :=
            setIntegral_mono_set
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr ha.le)).mp hint_rpow)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                Real.rpow_nonneg hr.1.le _)
              (Eventually.of_forall (Set.Ioc_subset_Ioc_left zero_le_one))
        _ = ∫ r in (0 : ℝ)..a⁻¹, r ^ (-(1 / 2 : ℝ)) :=
            (intervalIntegral.integral_of_le (inv_nonneg.mpr ha.le)).symm
        _ = 2 * a ^ (-(1 / 2 : ℝ)) := by
            rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
              Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero]
            have hnum : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
            rw [hnum, Real.inv_rpow ha.le, Real.rpow_neg ha.le]; ring
    have hpart2 : (∫ r in Set.Ioi a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)) ≤
        a ^ (-(1 / 2 : ℝ)) := by
      have hint_exp2 : IntegrableOn (fun r : ℝ ↦ a ^ (1 / 2 : ℝ) * Real.exp (-a * r))
          (Set.Ioi a⁻¹) volume :=
        (integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) a⁻¹).const_mul _
      calc ∫ r in Set.Ioi a⁻¹, r ^ (-(1 / 2 : ℝ)) * Real.exp (-a * r)
          ≤ ∫ r in Set.Ioi a⁻¹, a ^ (1 / 2 : ℝ) * Real.exp (-a * r) := by
            refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hainv_gt.le))
              hint_exp2 measurableSet_Ioi fun r (hr : a⁻¹ < r) ↦ ?_
            have hrpow : r ^ (-(1 / 2 : ℝ)) ≤ a ^ (1 / 2 : ℝ) := by
              have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha) hr.le
                (by norm_num : -(1 / 2 : ℝ) ≤ 0)
              rwa [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv] at h1
            exact mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
        _ = a ^ (1 / 2 : ℝ) * (Real.exp (-a * a⁻¹) / a) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) a⁻¹,
              neg_div_neg_eq]
        _ ≤ a ^ (1 / 2 : ℝ) * (1 / a) := by
            gcongr
            exact Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr ha])
        _ = a ^ (-(1 / 2 : ℝ)) := by
            rw [one_div a, ← Real.rpow_neg_one a, ← Real.rpow_add ha]; norm_num
    linarith

end Helpers

/-! ### $V$-level Dunford–Hankel semigroup and sampled-time discrete operators -/

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

/-- Totalized $V$-level Lax–Milgram resolvent $w \mapsto R_w(\mathbf{q}) : V^* \toL[\mathbb{R}] V$,
equal to `laxMilgramResolvent` outside the closed sector and `0` inside it. -/
@[expose] def laxMilgramResTot (P : ParabolicFormFamily Q V H G ν) (q : Q) (w : ℂ) :
    Antidual V →L[ℝ] V :=
  by classical
  exact if hw : w ∉ Complex.closedSector P.sectorAngle then P.laxMilgramResolvent q hw else 0

theorem laxMilgramResTot_of_notMem (P : ParabolicFormFamily Q V H G ν) (q : Q) {w : ℂ}
    (hw : w ∉ Complex.closedSector P.sectorAngle) :
    P.laxMilgramResTot q w = P.laxMilgramResolvent q hw := by
  classical
  have h : P.laxMilgramResTot q w = P.laxMilgramResolvent q hw := by
    dsimp only [laxMilgramResTot]
    exact dite_eq_left hw
  exact h

private lemma cos_rayAngle_pos (P : ParabolicFormFamily Q V H G ν) :
    0 < Real.cos P.rayAngle :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, P.rayAngle_pos], P.rayAngle_lt_pi_div_two⟩

private lemma rayAngle_props (P : ParabolicFormFamily Q V H G ν) :
    0 < P.rayAngle ∧ P.rayAngle < Real.pi / 2 ∧ 0 < Real.cos P.rayAngle :=
  ⟨P.rayAngle_pos, P.rayAngle_lt_pi_div_two, P.cos_rayAngle_pos⟩

private lemma continuousOn_laxMilgramResTot_apply_ray (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hωσ : P.sectorAngle < |σ|) (hσπ : |σ| < Real.pi) (f : Antidual V) :
    ContinuousOn (fun r : ℝ ↦ P.laxMilgramResTot q (Complex.sectorRay σ r) f) (Set.Ioi ρ) := by
  have htop := completeSpace_top (V := V)
  set θ : ℝ := (P.sectorAngle + |σ|) / 2
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q (θ := θ)
    (by dsimp only [θ]; linarith) (by dsimp only [θ]; linarith)
  rw [Metric.continuousOn_iff]
  intro r₀ (hr₀ : ρ < r₀) ε hε
  have hr₀_pos : 0 < r₀ := lt_trans hρ hr₀
  have hz₀_ω : Complex.sectorRay σ r₀ ∉ Complex.closedSector P.sectorAngle :=
    Complex.sectorRay_notMem_closedSector hr₀_pos hωσ hσπ.le
  set M : ℝ := C_z * ‖G.embed (P.laxMilgramResolvent q hz₀_ω f)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨min (r₀ - ρ) (ε / M), lt_min (sub_pos.mpr hr₀) (div_pos hε hM),
    fun r (hr : ρ < r) hdist ↦ ?_⟩
  have hr_pos : 0 < r := lt_trans hρ hr
  have hz_ω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
    Complex.sectorRay_notMem_closedSector hr_pos hωσ hσπ.le
  have hz_θ : Complex.sectorRay σ r ∉ Complex.closedSector θ :=
    Complex.sectorRay_notMem_closedSector hr_pos (by dsimp only [θ]; linarith)
      (by linarith)
  rw [dist_eq_norm, laxMilgramResTot_of_notMem P q hz_ω, laxMilgramResTot_of_notMem P q hz₀_ω,
    P.laxMilgramResolvent_apply, P.laxMilgramResolvent_apply]
  have hnorm_sub : ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ = dist r r₀ := by
    rw [Complex.sectorRay_def, Complex.sectorRay_def, ← sub_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.dist_eq]
  calc ‖(P.subspaceResolvent q hz_ω ⊤ f : V) - (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖
      ≤ C_z * ‖G.embed (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖ *
          ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ :=
        hCz ⊤ f hz_θ hz_ω hz₀_ω
    _ ≤ M * dist r r₀ := by
        rw [hnorm_sub, ← P.laxMilgramResolvent_apply]
        nlinarith [dist_nonneg (x := r) (y := r₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuousOn_laxMilgramResTot_apply_arc (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {ρ γ : ℝ} (hρ : 0 < ρ) (hωγ : P.sectorAngle < γ) (hγπ : γ < Real.pi / 2) (f : Antidual V) :
    ContinuousOn (fun φ : ℝ ↦ P.laxMilgramResTot q (arcPt ρ φ) f) (Set.Icc γ (2 * Real.pi -
      γ)) := by
  have htop := completeSpace_top (V := V)
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q (θ := θ)
    (by dsimp only [θ]; linarith) (by dsimp only [θ]; linarith [Real.pi_pos])
  rw [Metric.continuousOn_iff]
  intro φ₀ hφ₀ ε hε
  have hz₀_ω : arcPt ρ φ₀ ∉ Complex.closedSector P.sectorAngle :=
    notMem_closedSector_of_arc P.sectorAngle_pos.le hωγ (by linarith [Real.pi_pos]) hρ hφ₀
  set M : ℝ := C_z * ‖G.embed (P.laxMilgramResolvent q hz₀_ω f)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have harc_cont : Continuous (arcPt ρ) := by fun_prop
  obtain ⟨δ, hδ, hδ_arc⟩ := Metric.continuousAt_iff.mp (harc_cont.continuousAt (x := φ₀))
    (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun φ hφ hdist ↦ ?_⟩
  have hz_ω : arcPt ρ φ ∉ Complex.closedSector P.sectorAngle :=
    notMem_closedSector_of_arc P.sectorAngle_pos.le hωγ (by linarith [Real.pi_pos]) hρ hφ
  have hz_θ : arcPt ρ φ ∉ Complex.closedSector θ :=
    notMem_closedSector_of_arc (by dsimp only [θ]; linarith [P.sectorAngle_pos])
      (by dsimp only [θ]; linarith) (by linarith [Real.pi_pos]) hρ hφ
  rw [dist_eq_norm, laxMilgramResTot_of_notMem P q hz_ω, laxMilgramResTot_of_notMem P q hz₀_ω,
    P.laxMilgramResolvent_apply, P.laxMilgramResolvent_apply]
  calc ‖(P.subspaceResolvent q hz_ω ⊤ f : V) - (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖
      ≤ C_z * ‖G.embed (P.subspaceResolvent q hz₀_ω ⊤ f : V)‖ *
          ‖arcPt ρ φ - arcPt ρ φ₀‖ := hCz ⊤ f hz_θ hz_ω hz₀_ω
    _ ≤ M * dist (arcPt ρ φ) (arcPt ρ φ₀) := by
        rw [dist_eq_norm, ← P.laxMilgramResolvent_apply]
        dsimp only [M]; nlinarith [norm_nonneg (arcPt ρ φ - arcPt ρ φ₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hδ_arc hdist) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuousOn_hankelRay_laxMilgramResTot (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (t : ℝ) (f : Antidual V) :
    ContinuousOn (hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f)
      P.rayAngle) (Set.Ioi 1) := by
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  intro r (hr : 1 < r)
  have ht' : ∀ σ : ℝ, |σ| = γ → ContinuousWithinAt (fun u : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((t : ℂ) * Complex.sectorRay σ u)) •
          P.laxMilgramResTot q (Complex.sectorRay σ u) f)) (Set.Ioi 1) r := fun σ hσ ↦
    continuousWithinAt_const.smul ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuous_sectorRay σ).continuousAt).neg).continuousWithinAt.smul
      (P.continuousOn_laxMilgramResTot_apply_ray q zero_lt_one
        (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
        (by rw [hσ]; linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) f r hr))
  have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact h1.sub (ht' γ (abs_of_pos hγ0))

private lemma integrableOn_laxMilgramResTot_ray (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    IntegrableOn (hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f)
      P.rayAngle) (Set.Ioi 1) volume := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hcos : 0 < Real.cos γ := P.cos_rayAngle_pos
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, P.rayAngle_lt_pi_div_two, Real.pi_pos])
  refine ((integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1).const_mul
    (2 * (K_V * ‖f‖))).mono'
    ((P.continuousOn_hankelRay_laxMilgramResTot q t f).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have ht' : ∀ σ : ℝ, |σ| = γ →
      ‖Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) •
          P.laxMilgramResTot q (Complex.sectorRay σ r) f)‖ ≤
        (K_V * ‖f‖) * Real.exp (-(t * Real.cos γ) * r) := fun σ hσ ↦ by
    have hω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
      Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
        (by rw [hσ]; linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos])
    have hθ : Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
      Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle])
        (by rw [hσ]; linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos])
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ, laxMilgramResTot_of_notMem P q hω,
      P.laxMilgramResolvent_apply, mul_comm (K_V * ‖f‖)]
    exact mul_le_mul_of_nonneg_left ((hbounds q ⊤ hθ hω).1 f) (Real.exp_nonneg _)
  have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)])

private lemma intervalIntegrable_laxMilgramResTot_arc (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (t : ℝ) (f : Antidual V) :
    IntervalIntegrable
      (hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f) 1)
      volume P.rayAngle (2 * Real.pi - P.rayAngle) := by
  refine ContinuousOn.intervalIntegrable fun φ hφ ↦ ?_
  have hφ' : φ ∈ Set.Icc P.rayAngle (2 * Real.pi - P.rayAngle) := by
    rwa [Set.uIcc_of_le (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos] :
      P.rayAngle ≤ 2 * Real.pi - P.rayAngle)] at hφ
  have hw : Continuous (arcPt 1) := by fun_prop
  exact (continuousAt_const.mul hw.continuousAt).continuousWithinAt.smul
    ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul hw.continuousAt).neg).continuousWithinAt.smul
      ((P.continuousOn_laxMilgramResTot_apply_arc q zero_lt_one P.sectorAngle_lt_rayAngle
        P.rayAngle_lt_pi_div_two f).mono
        (by rw [Set.uIcc_of_le (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos])]) φ hφ))

private lemma exists_dunfordSemigroupV_bounds_aux (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_V C_HV : ℝ, 0 < C_V ∧ 0 < C_HV ∧
      ∀ (q : Q) {t : ℝ}, 0 < t →
        (∀ f : Antidual V,
          ‖hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f)
            P.rayAngle 1‖ ≤ C_V * (t⁻¹ + Real.exp t) * ‖f‖) ∧
        (∀ g : H,
          ‖hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            P.laxMilgramResTot q w (G.pivot g)) P.rayAngle 1‖ ≤
            C_HV * (t ^ (-(1 / 2 : ℝ)) + Real.exp t) * ‖g‖) := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  obtain ⟨hγ0, hγπ, hcos⟩ : 0 < γ ∧ γ < Real.pi / 2 ∧ 0 < Real.cos γ := P.rayAngle_props
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨K_V, _, K_HV, hKV, _, hKHV, hbounds⟩ :=
    P.exists_uniform_subspaceResolvent_bounds (θ := θ)
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  have hnot_ray : ∀ {r : ℝ} {σ : ℝ}, 0 < r → |σ| = γ →
      Complex.sectorRay σ r ∉ Complex.closedSector θ ∧
        Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle := fun hr hσ ↦
    ⟨Complex.sectorRay_notMem_closedSector hr
      (by rw [hσ]; dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by rw [hσ]; linarith [Real.pi_pos]),
     Complex.sectorRay_notMem_closedSector hr (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos])⟩
  have hnot_arc : ∀ {φ : ℝ}, φ ∈ Set.Icc γ (2 * Real.pi - γ) →
      arcPt 1 φ ∉ Complex.closedSector θ ∧
        arcPt 1 φ ∉ Complex.closedSector P.sectorAngle := fun hφ ↦
    ⟨notMem_closedSector_of_arc (by dsimp only [θ]; linarith [P.sectorAngle_pos])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by linarith [Real.pi_pos]) zero_lt_one hφ,
     notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
      (by linarith [Real.pi_pos]) zero_lt_one hφ⟩
  let C_V : ℝ := (2 * Real.pi)⁻¹ * (2 * K_V / Real.cos γ + (2 * Real.pi - 2 * γ) * K_V)
  let C_HV : ℝ := (2 * Real.pi)⁻¹ *
    (6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) + (2 * Real.pi - 2 * γ) * K_HV)
  have h2pi : 0 < 2 * Real.pi - 2 * γ := by linarith
  refine ⟨C_V, C_HV, by dsimp only [C_V]; positivity, by dsimp only [C_HV]; positivity,
    fun q t ht ↦ ⟨fun f ↦ ?_, fun g ↦ ?_⟩⟩
  · have hb := norm_hankelContour_one_of_bound (E := V)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w f)
      (M_ray := K_V * ‖f‖) (M_arc := Real.exp t * (K_V * ‖f‖)) hγ0 hγπ ht (by positivity)
      (fun r hr σ hσ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_ray (lt_trans zero_lt_one hr) hσ
        rw [norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          laxMilgramResTot_of_notMem P q hω, P.laxMilgramResolvent_apply, mul_comm (K_V * ‖f‖)]
        exact mul_le_mul_of_nonneg_left ((hbounds q ⊤ hθ hω).1 f) (Real.exp_nonneg _))
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [norm_smul, laxMilgramResTot_of_notMem P q hω, P.laxMilgramResolvent_apply]
        have hexp := norm_exp_neg_ofReal_mul_arcPt (φ := φ) ht zero_lt_one
        rw [mul_one] at hexp
        exact mul_le_mul hexp ((hbounds q ⊤ hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg t))
    refine hb.trans ?_
    dsimp only [C_V]
    have hexp_nn : 0 ≤ Real.exp t := Real.exp_nonneg t
    have htinv_nn : 0 ≤ t⁻¹ := by positivity
    have h1 : 2 * (K_V * ‖f‖) / (t * Real.cos γ) = (2 * K_V / Real.cos γ) * t⁻¹ * ‖f‖ := by
      field_simp [ht.ne', hcos.ne']
    rw [h1, mul_assoc (2 * Real.pi)⁻¹, mul_assoc (2 * Real.pi)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hA : 0 ≤ (2 * K_V / Real.cos γ * ‖f‖) * Real.exp t :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hKV.le) hcos.le)
        (norm_nonneg f)) hexp_nn
    have hB : 0 ≤ ((2 * Real.pi - 2 * γ) * K_V * ‖f‖) * t⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg h2pi.le hKV.le) (norm_nonneg f)) htinv_nn
    linarith [show (2 * K_V / Real.cos γ + (2 * Real.pi - 2 * γ) * K_V) * (t⁻¹ + Real.exp t) * ‖f‖ =
      2 * K_V / Real.cos γ * t⁻¹ * ‖f‖ + (2 * Real.pi - 2 * γ) * (Real.exp t * (K_V * ‖f‖)) +
      ((2 * K_V / Real.cos γ * ‖f‖) * Real.exp t +
        ((2 * Real.pi - 2 * γ) * K_V * ‖f‖) * t⁻¹) by ring]
  · have hray_norm : ‖∫ r in Set.Ioi (1 : ℝ), hankelRay (fun w ↦
        Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w (G.pivot g)) γ r‖ ≤
        6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
      have ha : 0 < t * Real.cos γ := mul_pos ht hcos
      calc ‖∫ r in Set.Ioi (1 : ℝ), hankelRay (fun w ↦
              Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w (G.pivot g)) γ r‖
          ≤ ∫ r in Set.Ioi (1 : ℝ),
              (2 * K_HV * ‖g‖) * (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r)) := by
            refine norm_integral_le_of_norm_le ?_ ?_
            · have hint_exp : IntegrableOn (fun r : ℝ ↦ Real.exp (-(t * Real.cos γ) * r))
                  (Set.Ioi 1) volume :=
                integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) 1
              refine (hint_exp.const_mul (2 * K_HV * ‖g‖)).mono'
                (((ContinuousOn.mul
                  (show ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
                    (Set.Ioi 1) from fun r (hr : 1 < r) ↦
                    (Real.continuousAt_rpow_const r (-(1 / 2 : ℝ))
                      (Or.inl (lt_trans zero_lt_one hr).ne')).continuousWithinAt)
                  (by fun_prop)).const_smul (2 * K_HV * ‖g‖)).aestronglyMeasurable
                  measurableSet_Ioi) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
              rw [Real.norm_of_nonneg (by positivity [lt_trans zero_lt_one hr])]
              have hrpow : r ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                (Real.rpow_le_rpow_of_nonpos zero_lt_one hr.le (by norm_num)).trans_eq
                  (Real.one_rpow _)
              calc (2 * K_HV * ‖g‖) * (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r))
                  ≤ (2 * K_HV * ‖g‖) * (1 * Real.exp (-(t * Real.cos γ) * r)) := by gcongr
                _ = (2 * K_HV * ‖g‖) * Real.exp (-(t * Real.cos γ) * r) := by ring
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
              have hr0 : 0 < r := lt_trans zero_lt_one hr
              have ht' : ∀ σ : ℝ, |σ| = γ →
                  ‖Complex.exp ((σ : ℂ) * Complex.I) •
                    (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) •
                      P.laxMilgramResTot q (Complex.sectorRay σ r) (G.pivot g))‖ ≤
                    (K_HV * ‖g‖) * (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r)) :=
                fun σ hσ ↦ by
                  obtain ⟨hθ, hω⟩ := hnot_ray hr0 hσ
                  rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
                    norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
                    laxMilgramResTot_of_notMem P q hω, P.laxMilgramResolvent_apply]
                  have hhv := (hbounds q ⊤ hθ hω).2.2 g
                  rw [Complex.norm_sectorRay σ hr0.le] at hhv
                  calc Real.exp (-(t * Real.cos γ) * r) *
                        ‖(P.subspaceResolvent q hω ⊤ (G.pivot g) : V)‖
                      ≤ Real.exp (-(t * Real.cos γ) * r) *
                          (K_HV * r ^ (-(1 / 2 : ℝ)) * ‖g‖) :=
                        mul_le_mul_of_nonneg_left hhv (Real.exp_nonneg _)
                    _ = (K_HV * ‖g‖) *
                          (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r)) := by ring
              have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
              simp only [Complex.ofReal_neg] at h1
              exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)])
        _ = (2 * K_HV * ‖g‖) *
              ∫ r in Set.Ioi (1 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r) :=
            integral_const_mul _ _
        _ ≤ (2 * K_HV * ‖g‖) * (3 * (t * Real.cos γ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (integral_Ioi_rpow_half_exp_le ha) (by positivity)
        _ = 6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
            rw [Real.mul_rpow ht.le hcos.le]; ring_nf
    have harc_norm : ‖∫ φ in γ..(2 * Real.pi - γ), hankelArc (fun w ↦
        Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q w (G.pivot g)) 1 φ‖ ≤
        (2 * Real.pi - 2 * γ) * (Real.exp t * K_HV * ‖g‖) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp t * K_HV * ‖g‖)
        fun φ hφ ↦ ?_).trans_eq (by
          rw [show 2 * Real.pi - γ - γ = 2 * Real.pi - 2 * γ by ring,
            abs_of_nonneg h2pi.le]; ring)
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
      obtain ⟨hθ, hω⟩ := hnot_arc ⟨hφ.1.le, hφ.2⟩
      dsimp only [hankelArc]
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_arcPt zero_lt_one,
        one_mul, laxMilgramResTot_of_notMem P q hω, P.laxMilgramResolvent_apply]
      have hexp := norm_exp_neg_ofReal_mul_arcPt (φ := φ) ht zero_lt_one
      rw [mul_one] at hexp
      have hhv := (hbounds q ⊤ hθ hω).2.2 g
      rw [norm_arcPt zero_lt_one, Real.one_rpow, mul_one] at hhv
      exact (mul_le_mul hexp hhv (norm_nonneg _) (Real.exp_nonneg t)).trans_eq (by ring)
    dsimp only [hankelContour]
    rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add hray_norm harc_norm)) (by positivity)).trans ?_
    dsimp only [C_HV]
    have hexp_nn : 0 ≤ Real.exp t := Real.exp_nonneg t
    have hrpow_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    rw [mul_assoc (2 * Real.pi)⁻¹, mul_assoc (2 * Real.pi)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hA : 0 ≤ (6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) * ‖g‖) * Real.exp t :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKHV.le)
        (Real.rpow_nonneg hcos.le (-(1 / 2 : ℝ)))) (norm_nonneg g)) hexp_nn
    have hB : 0 ≤ ((2 * Real.pi - 2 * γ) * K_HV * ‖g‖) * t ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg h2pi.le hKHV.le) (norm_nonneg g)) hrpow_nn
    linarith [show (6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) + (2 * Real.pi - 2 * γ) * K_HV) *
        (t ^ (-(1 / 2 : ℝ)) + Real.exp t) * ‖g‖ =
      6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * ‖g‖ +
        (2 * Real.pi - 2 * γ) * (Real.exp t * K_HV * ‖g‖) +
      ((6 * K_HV * (Real.cos γ) ^ (-(1 / 2 : ℝ)) * ‖g‖) * Real.exp t +
        ((2 * Real.pi - 2 * γ) * K_HV * ‖g‖) * t ^ (-(1 / 2 : ℝ))) by ring]

/-- Shifted Dunford–Hankel semigroup $e^{-t L(\mathbf{q})} : V^* \to V$ constructed directly via
the indented Hankel contour integral of the Lax–Milgram resolvent $R_{LM}(\mathbf{q}, w)$ at
arc radius $\rho = 1$ for $t > 0$ (and $0$ for $t \le 0$). -/
def dunfordSemigroupV (P : ParabolicFormFamily Q V H G ν) (q : Q) (t : ℝ) :
    Antidual V →L[ℝ] V :=
  by classical
  exact if ht : 0 < t then
    let C : ℝ := P.exists_dunfordSemigroupV_bounds_aux.choose * (t⁻¹ + Real.exp t)
    LinearMap.mkContinuous
      { toFun := fun f ↦ hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.laxMilgramResTot q w f) P.rayAngle 1
        map_add' := fun f₁ f₂ ↦ by
          rw [hankelContour_add (P.integrableOn_laxMilgramResTot_ray q ht f₁)
            (P.integrableOn_laxMilgramResTot_ray q ht f₂)
            (P.intervalIntegrable_laxMilgramResTot_arc q t f₁)
            (P.intervalIntegrable_laxMilgramResTot_arc q t f₂)]
          dsimp only [hankelContour]
          congr 2
          · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
            dsimp only [hankelRay]; simp only [map_add, smul_add]
          · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [hankelArc]; simp only [map_add, smul_add]
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]
          symm
          rw [← Complex.coe_smul, hankelContour_smul]
          dsimp only [hankelContour]
          congr 2
          · refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            dsimp only [hankelRay]; simp only [map_smul, Complex.coe_smul, smul_comm (r : ℂ)]
          · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [hankelArc]; simp only [map_smul, Complex.coe_smul, smul_comm (r : ℂ)] }
      C
      (fun f ↦ by
        obtain ⟨_, _, _, hbounds⟩ := P.exists_dunfordSemigroupV_bounds_aux.choose_spec
        exact (hbounds q ht).1 f)
  else 0

theorem dunfordSemigroupV_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    P.dunfordSemigroupV q t f =
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.laxMilgramResTot q w f) P.rayAngle 1 := by
  classical
  have h : P.dunfordSemigroupV q t f =
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.laxMilgramResTot q w f) P.rayAngle 1 := by
    dsimp only [dunfordSemigroupV]
    rw [dite_eq_left ht]
    rfl
  exact h

theorem exists_dunfordSemigroupV_bounds (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_V C_HV : ℝ, 0 < C_V ∧ 0 < C_HV ∧
      ∀ (q : Q) {t : ℝ}, 0 < t →
        (∀ f : Antidual V, ‖P.dunfordSemigroupV q t f‖ ≤ C_V * (t⁻¹ + Real.exp t) * ‖f‖) ∧
        (∀ g : H, ‖P.dunfordSemigroupV q t (G.pivot g)‖ ≤
          C_HV * (t ^ (-(1 / 2 : ℝ)) + Real.exp t) * ‖g‖) := by
  obtain ⟨C_V, C_HV, hCV, hCHV, hbounds⟩ := P.exists_dunfordSemigroupV_bounds_aux
  refine ⟨C_V, C_HV, hCV, hCHV, fun q t ht ↦ ⟨fun f ↦ ?_, fun g ↦ ?_⟩⟩
  · rw [P.dunfordSemigroupV_apply_of_pos q ht]; exact (hbounds q ht).1 f
  · rw [P.dunfordSemigroupV_apply_of_pos q ht]; exact (hbounds q ht).2 g

theorem exists_dunfordSemigroupV_param_lip (P : ParabolicFormFamily Q V H G ν) :
    ∃ L_V : ℝ, 0 < L_V ∧
      ∀ (q₁ q₂ : Q) {t : ℝ}, 0 < t → ∀ f : Antidual V,
        ‖P.dunfordSemigroupV q₁ t f - P.dunfordSemigroupV q₂ t f‖ ≤
          L_V * (t⁻¹ + Real.exp t) * dist q₁ q₂ * ‖f‖ := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  obtain ⟨hγ0, hγπ, hcos⟩ : 0 < γ ∧ γ < Real.pi / 2 ∧ 0 < Real.cos γ := P.rayAngle_props
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨L_V, _, hLV, _, hlip⟩ := P.subspaceResolvent_sub_param_of_angle (θ := θ)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  let C : ℝ := (2 * Real.pi)⁻¹ * (2 * L_V / Real.cos γ + (2 * Real.pi - 2 * γ) * L_V)
  have h2pi : 0 < 2 * Real.pi - 2 * γ := by linarith
  refine ⟨C, by dsimp only [C]; positivity, fun q₁ q₂ t ht f ↦ ?_⟩
  have hnot_ray : ∀ {r : ℝ} {σ : ℝ}, 0 < r → |σ| = γ →
      Complex.sectorRay σ r ∉ Complex.closedSector θ ∧
        Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle := fun hr hσ ↦
    ⟨Complex.sectorRay_notMem_closedSector hr
      (by rw [hσ]; dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by rw [hσ]; linarith [Real.pi_pos]),
     Complex.sectorRay_notMem_closedSector hr (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos])⟩
  have hnot_arc : ∀ {φ : ℝ}, φ ∈ Set.Icc γ (2 * Real.pi - γ) →
      arcPt 1 φ ∉ Complex.closedSector θ ∧
        arcPt 1 φ ∉ Complex.closedSector P.sectorAngle := fun hφ ↦
    ⟨notMem_closedSector_of_arc (by dsimp only [θ]; linarith [P.sectorAngle_pos])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by linarith [Real.pi_pos]) zero_lt_one hφ,
     notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
      (by linarith [Real.pi_pos]) zero_lt_one hφ⟩
  rw [P.dunfordSemigroupV_apply_of_pos q₁ ht, P.dunfordSemigroupV_apply_of_pos q₂ ht,
    hankelContour_sub (P.integrableOn_laxMilgramResTot_ray q₁ ht f)
      (P.integrableOn_laxMilgramResTot_ray q₂ ht f)
      (P.intervalIntegrable_laxMilgramResTot_arc q₁ t f)
      (P.intervalIntegrable_laxMilgramResTot_arc q₂ t f)]
  have hb := norm_hankelContour_one_of_bound (E := V)
    (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q₁ w f -
      Complex.exp (-((t : ℂ) * w)) • P.laxMilgramResTot q₂ w f)
    (M_ray := L_V * dist q₁ q₂ * ‖f‖)
    (M_arc := Real.exp t * (L_V * dist q₁ q₂ * ‖f‖)) hγ0 hγπ ht (by positivity)
    (fun r hr σ hσ ↦ by
      obtain ⟨hθ, hω⟩ := hnot_ray (lt_trans zero_lt_one hr) hσ
      rw [← smul_sub, norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
        laxMilgramResTot_of_notMem P q₁ hω, laxMilgramResTot_of_notMem P q₂ hω,
        P.laxMilgramResolvent_apply, P.laxMilgramResolvent_apply,
        mul_comm (L_V * dist q₁ q₂ * ‖f‖)]
      exact mul_le_mul_of_nonneg_left ((hlip q₁ q₂ ⊤ hθ hω).1 f) (Real.exp_nonneg _))
    (fun φ hφ ↦ by
      obtain ⟨hθ, hω⟩ := hnot_arc hφ
      rw [← smul_sub, norm_smul, laxMilgramResTot_of_notMem P q₁ hω,
        laxMilgramResTot_of_notMem P q₂ hω, P.laxMilgramResolvent_apply,
        P.laxMilgramResolvent_apply]
      have hexp := norm_exp_neg_ofReal_mul_arcPt (φ := φ) ht zero_lt_one
      rw [mul_one] at hexp
      exact mul_le_mul hexp ((hlip q₁ q₂ ⊤ hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg t))
  refine hb.trans ?_
  dsimp only [C]
  have hexp_nn : 0 ≤ Real.exp t := Real.exp_nonneg t
  have htinv_nn : 0 ≤ t⁻¹ := by positivity
  have h1 : 2 * (L_V * dist q₁ q₂ * ‖f‖) / (t * Real.cos γ) =
      (2 * L_V / Real.cos γ) * t⁻¹ * (dist q₁ q₂ * ‖f‖) := by
    field_simp [ht.ne', hcos.ne']
  rw [h1, mul_assoc (2 * Real.pi)⁻¹, mul_assoc (2 * Real.pi)⁻¹, mul_assoc (2 * Real.pi)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have hdn : 0 ≤ dist q₁ q₂ * ‖f‖ := mul_nonneg dist_nonneg (norm_nonneg f)
  have hA : 0 ≤ (2 * L_V / Real.cos γ * (dist q₁ q₂ * ‖f‖)) * Real.exp t :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hLV.le) hcos.le) hdn)
      (Real.exp_nonneg t)
  have hB : 0 ≤ ((2 * Real.pi - 2 * γ) * L_V * (dist q₁ q₂ * ‖f‖)) * t⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg h2pi.le hLV.le) hdn) htinv_nn
  linarith [show (2 * L_V / Real.cos γ + (2 * Real.pi - 2 * γ) * L_V) * (t⁻¹ + Real.exp t) *
      dist q₁ q₂ * ‖f‖ =
    2 * L_V / Real.cos γ * t⁻¹ * (dist q₁ q₂ * ‖f‖) +
      (2 * Real.pi - 2 * γ) * (Real.exp t * (L_V * dist q₁ q₂ * ‖f‖)) +
    ((2 * L_V / Real.cos γ * (dist q₁ q₂ * ‖f‖)) * Real.exp t +
      ((2 * Real.pi - 2 * γ) * L_V * (dist q₁ q₂ * ‖f‖)) * t⁻¹) by ring]

private lemma continuousOn_dunfordSemigroupV_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (f : Antidual V) :
    ContinuousOn (fun t : ℝ ↦ P.dunfordSemigroupV q t f) (Set.Ioi 0) := by
  have htop := completeSpace_top (V := V)
  set γ : ℝ := P.rayAngle
  obtain ⟨hγ0, hγπ, hcos⟩ : 0 < γ ∧ γ < Real.pi / 2 ∧ 0 < Real.cos γ := P.rayAngle_props
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  intro t₀ (ht₀ : 0 < t₀)
  have hnhds : Set.Ioo (t₀ / 2) (2 * t₀) ∈ nhdsWithin t₀ (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have heq : ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀),
      P.dunfordSemigroupV q t f =
        hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.laxMilgramResTot q w f) γ 1 := fun t ht ↦
    P.dunfordSemigroupV_apply_of_pos q (lt_trans (by positivity) ht.1) f
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (eventually_of_mem hnhds heq)
    (heq t₀ ⟨by linarith, by linarith⟩)
  have hray_cont : ContinuousOn (fun t : ℝ ↦
      ∫ r in Set.Ioi (1 : ℝ), hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.laxMilgramResTot q w f) γ r) (Set.Ioo (t₀ / 2) (2 * t₀)) := by
    refine continuousOn_of_dominated (bound := fun r : ℝ ↦
        (2 * K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r))
      (fun t _ ↦ (P.continuousOn_hankelRay_laxMilgramResTot q t f).aestronglyMeasurable
        measurableSet_Ioi)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
        have hr0 : 0 < r := lt_trans zero_lt_one hr
        have ht_term : ∀ σ : ℝ, |σ| = γ →
            ‖Complex.exp ((σ : ℂ) * Complex.I) •
              (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) •
                P.laxMilgramResTot q (Complex.sectorRay σ r) f)‖ ≤
              (K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r) := fun σ hσ ↦ by
          have hω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
            Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
              (by rw [hσ]; linarith [Real.pi_pos])
          have hθ : Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
            Complex.sectorRay_notMem_closedSector hr0
              (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle])
              (by rw [hσ]; linarith [Real.pi_pos])
          rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
            norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ, laxMilgramResTot_of_notMem P q hω,
            P.laxMilgramResolvent_apply]
          calc Real.exp (-(t * Real.cos γ) * r) * ‖P.subspaceResolvent q hω ⊤ f‖
              ≤ Real.exp (-((t₀ / 2) * Real.cos γ) * r) * (K_V * ‖f‖) :=
                mul_le_mul (Real.exp_le_exp.mpr (by
                  have hcr : 0 < Real.cos γ * r := mul_pos hcos hr0
                  nlinarith [ht.1, hcr]))
                  ((hbounds q ⊤ hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg _)
            _ = (K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r) := mul_comm _ _
        have h1 := ht_term (-γ) (by rw [abs_neg, abs_of_pos hγ0])
        simp only [Complex.ofReal_neg] at h1
        exact (norm_sub_le _ _).trans (by linarith [ht_term γ (abs_of_pos hγ0)]))
      ((integrableOn_exp_mul_Ioi (a := -((t₀ / 2) * Real.cos γ)) (by nlinarith) 1).const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
          dsimp only [hankelRay]; fun_prop)
  have harc_cont : ContinuousOn (fun t : ℝ ↦
      ∫ φ in γ..(2 * Real.pi - γ), hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.laxMilgramResTot q w f) 1 φ) (Set.Ioo (t₀ / 2) (2 * t₀)) := by
    have hγ_le : γ ≤ 2 * Real.pi - γ := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hγ_le]
    refine continuousOn_of_dominated
      (bound := fun _ : ℝ ↦ Real.exp (2 * t₀) * (K_V * ‖f‖))
      (fun t _ ↦ by
        have hw : Continuous (arcPt 1) := by fun_prop
        have h1_cont : Continuous (fun φ : ℝ ↦ Complex.I * arcPt 1 φ) := continuous_const.mul hw
        have hexp_cont : Continuous (fun φ : ℝ ↦ Complex.exp (-((t : ℂ) * arcPt 1 φ))) :=
          Complex.continuous_exp.comp (continuous_const.mul hw).neg
        have hcont_arc : ContinuousOn (fun φ : ℝ ↦
            hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
              P.laxMilgramResTot q w f) 1 φ) (Set.Ioc γ (2 * Real.pi - γ)) :=
          h1_cont.continuousOn.smul
            (hexp_cont.continuousOn.smul
              ((P.continuousOn_laxMilgramResTot_apply_arc q zero_lt_one P.sectorAngle_lt_rayAngle
                (by linarith [Real.pi_pos]) f).mono Set.Ioc_subset_Icc_self))
        exact hcont_arc.aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        have hφ' : φ ∈ Set.Icc γ (2 * Real.pi - γ) := ⟨hφ.1.le, hφ.2⟩
        have hω : arcPt 1 φ ∉ Complex.closedSector P.sectorAngle :=
          notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
            (by linarith [Real.pi_pos]) zero_lt_one hφ'
        have hθ : arcPt 1 φ ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
          notMem_closedSector_of_arc (by linarith [P.sectorAngle_pos])
            (by linarith [P.sectorAngle_lt_rayAngle]) (by linarith [Real.pi_pos]) zero_lt_one hφ'
        dsimp only [hankelArc]
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_arcPt zero_lt_one,
          one_mul, laxMilgramResTot_of_notMem P q hω, P.laxMilgramResolvent_apply]
        have ht_pos : 0 < t := lt_trans (by positivity) ht.1
        have hexp := norm_exp_neg_ofReal_mul_arcPt (φ := φ) ht_pos zero_lt_one
        rw [mul_one] at hexp
        calc ‖Complex.exp (-((t : ℂ) * arcPt 1 φ))‖ * ‖P.subspaceResolvent q hω ⊤ f‖
            ≤ Real.exp t * (K_V * ‖f‖) :=
              mul_le_mul hexp ((hbounds q ⊤ hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg _)
          _ ≤ Real.exp (2 * t₀) * (K_V * ‖f‖) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2])) (by positivity))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
          dsimp only [hankelArc]; fun_prop)
  exact (((hray_cont.add harc_cont).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).continuousWithinAt

/-- Unshifted Dunford–Hankel semigroup $e^{t \mathbf{A}(\mathbf{q})} : V \to V$ for $t \ge 0$,
equal to $\mathrm{id}_V$ at $t = 0$ and $e^{\kappa t} S_\kappa(\mathbf{q}, t) \iota^* \iota$
for $t > 0$. -/
def dunfordSemigroupVOp (P : ParabolicFormFamily Q V H G ν) (q : Q) (t : ℝ) : V →L[ℝ] V :=
  by classical
  exact if 0 < t then
    Real.exp (P.shiftConst * t) •
      (P.dunfordSemigroupV q t).comp ((pivotCLM G).comp (G.embed.restrictScalars ℝ))
  else ContinuousLinearMap.id ℝ V

theorem dunfordSemigroupVOp_zero (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    P.dunfordSemigroupVOp q 0 = ContinuousLinearMap.id ℝ V := by
  classical
  have h : P.dunfordSemigroupVOp q 0 = ContinuousLinearMap.id ℝ V := by
    dsimp only [dunfordSemigroupVOp]
    exact ite_eq_right (lt_irrefl 0)
  exact h

theorem dunfordSemigroupVOp_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {t : ℝ} (ht : 0 < t) (v : V) :
    P.dunfordSemigroupVOp q t v =
      Real.exp (P.shiftConst * t) • P.dunfordSemigroupV q t (G.pivot (G.embed v)) := by
  classical
  have h : P.dunfordSemigroupVOp q t v =
      Real.exp (P.shiftConst * t) • P.dunfordSemigroupV q t (G.pivot (G.embed v)) := by
    dsimp only [dunfordSemigroupVOp]
    rw [ite_eq_left ht]
    rfl
  exact h

theorem continuous_dunfordSemigroupVOp_apply_of_pos (P : ParabolicFormFamily Q V H G ν)
    {t : ℝ} (ht : 0 < t) (v : V) :
    Continuous (fun q : Q ↦ P.dunfordSemigroupVOp q t v) := by
  obtain ⟨L_V, hLV, hlip⟩ := P.exists_dunfordSemigroupV_param_lip
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  set M : ℝ := Real.exp (P.shiftConst * t) * L_V * (t⁻¹ + Real.exp t) *
    ‖G.pivot (G.embed v)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨ε / M, div_pos hε hM, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, P.dunfordSemigroupVOp_of_pos q ht, P.dunfordSemigroupVOp_of_pos q₀ ht,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (P.shiftConst * t) *
        ‖P.dunfordSemigroupV q t (G.pivot (G.embed v)) -
          P.dunfordSemigroupV q₀ t (G.pivot (G.embed v))‖
      ≤ Real.exp (P.shiftConst * t) *
          (L_V * (t⁻¹ + Real.exp t) * dist q q₀ * ‖G.pivot (G.embed v)‖) :=
        mul_le_mul_of_nonneg_left (hlip q q₀ ht _) (Real.exp_nonneg _)
    _ ≤ M * dist q q₀ := by dsimp only [M]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hq hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Sampled-time state transition operator $\hat{\mathbf{A}}(\mathbf{q}) =
e^{\mathbf{A}(\mathbf{q})\tau} : V \to V$. -/
@[expose] def discreteA (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ) : V →L[ℝ] V :=
  P.dunfordSemigroupVOp q τ

theorem discreteA_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ) :
    P.discreteA q τ = P.dunfordSemigroupVOp q τ := rfl

@[simp, grind =]
theorem discreteA_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ) (v : V) :
    P.discreteA q τ v = P.dunfordSemigroupVOp q τ v := rfl

/-- Strong continuity of $\mathbf{q} \mapsto \hat{\mathbf{A}}(\mathbf{q}) v$ for $\tau > 0$. -/
theorem continuous_discreteA_apply (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) (v : V) :
    Continuous (fun q : Q ↦ P.discreteA q τ v) :=
  P.continuous_dunfordSemigroupVOp_apply_of_pos hτ v

/-- Uniform-in-$\mathbf{q}$ operator-norm bound for $e^{s\mathbf{A}(\mathbf{q})}$ on $V$ for
$s > 0$. -/
theorem exists_norm_dunfordSemigroupVOp_le (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_sem > 0, ∀ (q : Q) {s : ℝ}, 0 < s →
      ‖P.dunfordSemigroupVOp q s‖ ≤
        C_sem * Real.exp (P.shiftConst * s) * (s ^ (-(1 / 2 : ℝ)) + Real.exp s) := by
  obtain ⟨_, C_HV, _, hCHV, hbounds⟩ := P.exists_dunfordSemigroupV_bounds
  refine ⟨C_HV * (‖G.embed‖ + 1), by positivity, fun q s hs ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [P.dunfordSemigroupVOp_of_pos q hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (P.shiftConst * s) * ‖P.dunfordSemigroupV q s (G.pivot (G.embed v))‖
      ≤ Real.exp (P.shiftConst * s) *
          (C_HV * (s ^ (-(1 / 2 : ℝ)) + Real.exp s) * ‖G.embed v‖) :=
        mul_le_mul_of_nonneg_left ((hbounds q hs).2 _) (Real.exp_nonneg _)
    _ ≤ Real.exp (P.shiftConst * s) *
          (C_HV * (s ^ (-(1 / 2 : ℝ)) + Real.exp s) * (‖G.embed‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.embed.le_opNorm v) (by positivity))
          (Real.exp_nonneg _)
    _ ≤ C_HV * (‖G.embed‖ + 1) * Real.exp (P.shiftConst * s) *
          (s ^ (-(1 / 2 : ℝ)) + Real.exp s) * ‖v‖ := by
        have hpos : 0 ≤ Real.exp (P.shiftConst * s) * C_HV *
            (s ^ (-(1 / 2 : ℝ)) + Real.exp s) * ‖v‖ := by positivity
        nlinarith

/-- Uniform-in-$\mathbf{q}$ operator-norm bound for $\hat{\mathbf{A}}(\mathbf{q})$ at fixed
$\tau > 0$. -/
theorem exists_norm_discreteA_le (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ M_A > 0, ∀ q : Q, ‖P.discreteA q τ‖ ≤ M_A := by
  obtain ⟨C_sem, hC, hbound⟩ := P.exists_norm_dunfordSemigroupVOp_le
  refine ⟨C_sem * Real.exp (P.shiftConst * τ) * (τ ^ (-(1 / 2 : ℝ)) + Real.exp τ),
    by positivity, fun q ↦ hbound q hτ⟩

private lemma intervalIntegrable_dunfordSemigroupVOp_apply (P : ParabolicFormFamily Q V H G ν)
    (q : Q) {τ : ℝ} (hτ : 0 < τ) (v : V) :
    IntervalIntegrable (fun s : ℝ ↦ P.dunfordSemigroupVOp q s v) volume 0 τ := by
  obtain ⟨C_sem, hC_sem, hbound⟩ := P.exists_norm_dunfordSemigroupVOp_le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_dom : IntegrableOn (fun s : ℝ ↦
      (C_sem * Real.exp (P.shiftConst * τ) * ‖v‖) * (s ^ (-(1 / 2 : ℝ)) + Real.exp τ))
      (Set.Ioo 0 τ) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).add intervalIntegrable_const).const_mul _
  have hcont : ContinuousOn (fun s : ℝ ↦ P.dunfordSemigroupVOp q s v) (Set.Ioo 0 τ) := by
    refine ContinuousOn.congr ?_ fun s hs ↦ P.dunfordSemigroupVOp_of_pos q hs.1 v
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
      ((P.continuousOn_dunfordSemigroupV_apply q (G.pivot (G.embed v))).mono
        Set.Ioo_subset_Ioi_self)
  refine hint_dom.mono' (hcont.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with s (hs : s ∈ Set.Ioo 0 τ)
  calc ‖P.dunfordSemigroupVOp q s v‖ ≤ ‖P.dunfordSemigroupVOp q s‖ * ‖v‖ :=
        (P.dunfordSemigroupVOp q s).le_opNorm v
    _ ≤ (C_sem * Real.exp (P.shiftConst * s) * (s ^ (-(1 / 2 : ℝ)) + Real.exp s)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hbound q hs.1) (norm_nonneg v)
    _ ≤ (C_sem * Real.exp (P.shiftConst * τ) * (s ^ (-(1 / 2 : ℝ)) + Real.exp τ)) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le P.shiftConst_pos.le))
            hC_sem.le)
          (add_le_add le_rfl (Real.exp_le_exp.mpr hs.2.le))
          (add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg s))
          (mul_nonneg hC_sem.le (Real.exp_nonneg _))) (norm_nonneg v)
    _ = (C_sem * Real.exp (P.shiftConst * τ) * ‖v‖) * (s ^ (-(1 / 2 : ℝ)) + Real.exp τ) := by ring

/-- Bounded linear Bochner integral operator
$v \mapsto \int_0^\tau e^{s \mathbf{A}(\mathbf{q})} v \, \mathrm{d}s$ on $V$. -/
def integralSemigroupVOp (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
  : V →L[ℝ] V :=
  by classical
  exact if hτ : 0 < τ then
    let C : ℝ := P.exists_norm_dunfordSemigroupVOp_le.choose * Real.exp (P.shiftConst * τ) *
      (2 * τ ^ (1 / 2 : ℝ) + Real.exp τ * τ)
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s v
        map_add' := fun v₁ v₂ ↦ by
          simp_rw [map_add]
          exact intervalIntegral.integral_add
            (P.intervalIntegrable_dunfordSemigroupVOp_apply q hτ v₁)
            (P.intervalIntegrable_dunfordSemigroupVOp_apply q hτ v₂)
        map_smul' := fun r v ↦ by
          simp_rw [map_smul, RingHom.id_apply]
          exact intervalIntegral.integral_smul r _ }
      C
      (fun v ↦ by
        obtain ⟨hC, hbound⟩ := P.exists_norm_dunfordSemigroupVOp_le.choose_spec
        set C_sem := P.exists_norm_dunfordSemigroupVOp_le.choose
        have hint_rpow : IntervalIntegrable (fun s : ℝ ↦
            (C_sem * Real.exp (P.shiftConst * τ) * ‖v‖) *
              (s ^ (-(1 / 2 : ℝ)) + Real.exp τ)) volume 0 τ :=
          ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).add intervalIntegrable_const).const_mul _
        have hle : ‖∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s v‖ ≤
            ∫ s in (0 : ℝ)..τ,
              (C_sem * Real.exp (P.shiftConst * τ) * ‖v‖) *
                (s ^ (-(1 / 2 : ℝ)) + Real.exp τ) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hτ.le ?_ hint_rpow
          refine Eventually.of_forall fun s (hs : s ∈ Set.Ioc 0 τ) ↦ ?_
          calc ‖P.dunfordSemigroupVOp q s v‖ ≤ ‖P.dunfordSemigroupVOp q s‖ * ‖v‖ :=
                (P.dunfordSemigroupVOp q s).le_opNorm v
            _ ≤ (C_sem * Real.exp (P.shiftConst * s) *
                  (s ^ (-(1 / 2 : ℝ)) + Real.exp s)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hbound q hs.1) (norm_nonneg v)
            _ ≤ (C_sem * Real.exp (P.shiftConst * τ) *
                  (s ^ (-(1 / 2 : ℝ)) + Real.exp τ)) * ‖v‖ := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 P.shiftConst_pos.le))
                    hC.le)
                  (add_le_add le_rfl (Real.exp_le_exp.mpr hs.2))
                  (add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg s))
                  (mul_nonneg hC.le (Real.exp_nonneg _))) (norm_nonneg v)
            _ = (C_sem * Real.exp (P.shiftConst * τ) * ‖v‖) *
                  (s ^ (-(1 / 2 : ℝ)) + Real.exp τ) := by ring
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
            intervalIntegrable_const,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        rw [Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero] at hle
        have hnum : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
        rw [hnum] at hle
        refine hle.trans_eq ?_
        dsimp only [C]; ring)
  else 0

theorem integralSemigroupVOp_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {τ : ℝ} (hτ : 0 < τ) (v : V) :
    P.integralSemigroupVOp q τ v = ∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s v := by
  classical
  have h : P.integralSemigroupVOp q τ v = ∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s v := by
    dsimp only [integralSemigroupVOp]
    rw [dite_eq_left hτ]
    rfl
  exact h

/-- Sampled-time input operator $\hat{\mathbf{B}}(\mathbf{q}) : \mathbb{R}^\nu \to V$ defined via
Duhamel integration by parts on $w = R_0(\mathbf{q})(\mathbf{B}(\mathbf{q}) u)$:
$\hat{\mathbf{B}}(\mathbf{q}) u = e^{\tau \mathbf{A}(\mathbf{q})} w - w -
\kappa \int_0^\tau e^{s \mathbf{A}(\mathbf{q})} w \, \mathrm{d}s$. -/
@[expose] def discreteB (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ) : (Fin ν → ℝ) →L[ℝ] V :=
  ((P.dunfordSemigroupVOp q τ - ContinuousLinearMap.id ℝ V) -
    P.shiftConst • P.integralSemigroupVOp q τ).comp
      ((P.zeroResolvent q).comp (P.inputOp q))

theorem discreteB_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ) :
    P.discreteB q τ =
      ((P.dunfordSemigroupVOp q τ - ContinuousLinearMap.id ℝ V) -
        P.shiftConst • P.integralSemigroupVOp q τ).comp
          ((P.zeroResolvent q).comp (P.inputOp q)) := rfl

theorem discreteB_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {τ : ℝ} (hτ : 0 < τ) (u : Fin ν → ℝ) :
    P.discreteB q τ u =
      let w := P.zeroResolvent q (P.inputOp q u)
      P.dunfordSemigroupVOp q τ w - w -
        P.shiftConst • ∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s w := by
  simp only [discreteB, ContinuousLinearMap.comp_apply, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.id_apply,
    P.integralSemigroupVOp_apply_of_pos q hτ]

private lemma continuous_zeroResolvent_inputOp (P : ParabolicFormFamily Q V H G ν)
    (u : Fin ν → ℝ) :
    Continuous (fun q : Q ↦ P.zeroResolvent q (P.inputOp q u)) := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  have hB_cont : Continuous (fun q : Q ↦ P.inputOp q u) :=
    P.continuous_inputOp.clm_apply continuous_const
  obtain ⟨δ₁, hδ₁, hB_ball⟩ := Metric.continuousAt_iff.mp (hB_cont.continuousAt (x := q₀))
    (ε / (2 * (P.μ₀⁻¹ + 1))) (by positivity [P.μ₀_pos])
  obtain ⟨δ₂, hδ₂, hR_ball⟩ := Metric.continuousAt_iff.mp
    ((P.continuous_zeroResolvent_apply (P.inputOp q₀ u)).continuousAt (x := q₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : P.zeroResolvent q (P.inputOp q u) - P.zeroResolvent q₀ (P.inputOp q₀ u) =
      P.zeroResolvent q (P.inputOp q u - P.inputOp q₀ u) +
        (P.zeroResolvent q (P.inputOp q₀ u) - P.zeroResolvent q₀ (P.inputOp q₀ u)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖P.zeroResolvent q (P.inputOp q u - P.inputOp q₀ u)‖ < ε / 2 := by
    calc ‖P.zeroResolvent q (P.inputOp q u - P.inputOp q₀ u)‖
        ≤ P.μ₀⁻¹ * ‖P.inputOp q u - P.inputOp q₀ u‖ := P.norm_zeroResolvent_le q _
      _ ≤ (P.μ₀⁻¹ + 1) * dist (P.inputOp q u) (P.inputOp q₀ u) := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (P.inputOp q u - P.inputOp q₀ u)]
      _ < (P.μ₀⁻¹ + 1) * (ε / (2 * (P.μ₀⁻¹ + 1))) :=
          mul_lt_mul_of_pos_left (hB_ball (hq.trans_le (min_le_left _ _)))
            (by positivity [P.μ₀_pos])
      _ = ε / 2 := by
          have hne : P.μ₀⁻¹ + 1 ≠ 0 := by positivity [P.μ₀_pos]
          field_simp [hne]
  have h2 : ‖P.zeroResolvent q (P.inputOp q₀ u) - P.zeroResolvent q₀ (P.inputOp q₀ u)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hR_ball (hq.trans_le (min_le_right _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma continuous_dunfordSemigroupVOp_compose (P : ParabolicFormFamily Q V H G ν)
    {s : ℝ} (hs : 0 < s) {w : Q → V} (hw : Continuous w) :
    Continuous (fun q : Q ↦ P.dunfordSemigroupVOp q s (w q)) := by
  obtain ⟨M_A, hMA, hbound⟩ := P.exists_norm_discreteA_le hs
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  obtain ⟨δ₁, hδ₁, hw_ball⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := q₀))
    (ε / (2 * M_A)) (by positivity)
  obtain ⟨δ₂, hδ₂, hS_ball⟩ := Metric.continuousAt_iff.mp
    ((P.continuous_dunfordSemigroupVOp_apply_of_pos hs (w q₀)).continuousAt (x := q₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : P.dunfordSemigroupVOp q s (w q) - P.dunfordSemigroupVOp q₀ s (w q₀) =
      P.dunfordSemigroupVOp q s (w q - w q₀) +
        (P.dunfordSemigroupVOp q s (w q₀) - P.dunfordSemigroupVOp q₀ s (w q₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖P.dunfordSemigroupVOp q s (w q - w q₀)‖ < ε / 2 := by
    calc ‖P.dunfordSemigroupVOp q s (w q - w q₀)‖
        ≤ ‖P.dunfordSemigroupVOp q s‖ * ‖w q - w q₀‖ := (P.dunfordSemigroupVOp q s).le_opNorm _
      _ ≤ M_A * dist (w q) (w q₀) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg _)
      _ < M_A * (ε / (2 * M_A)) :=
          mul_lt_mul_of_pos_left (hw_ball (hq.trans_le (min_le_left _ _))) hMA
      _ = ε / 2 := by field_simp [hMA.ne']
  have h2 : ‖P.dunfordSemigroupVOp q s (w q₀) - P.dunfordSemigroupVOp q₀ s (w q₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hS_ball (hq.trans_le (min_le_right _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Strong continuity of $\mathbf{q} \mapsto \hat{\mathbf{B}}(\mathbf{q}) u$ for $\tau > 0$. -/
theorem continuous_discreteB_apply (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) (u : Fin ν → ℝ) :
    Continuous (fun q : Q ↦ P.discreteB q τ u) := by
  let w : Q → V := fun q ↦ P.zeroResolvent q (P.inputOp q u)
  have hw : Continuous w := P.continuous_zeroResolvent_inputOp u
  have heq : (fun q : Q ↦ P.discreteB q τ u) =
      fun q ↦ P.dunfordSemigroupVOp q τ (w q) - w q -
        P.shiftConst • ∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s (w q) :=
    funext fun q ↦ P.discreteB_apply_of_pos q hτ u
  rw [heq]
  refine ((P.continuous_dunfordSemigroupVOp_compose hτ hw).sub hw).sub
    (continuous_const.smul ?_)
  rw [continuous_iff_seqContinuous]
  intro q_seq q₀ hq_tend
  obtain ⟨C_sem, hC_sem, hbound⟩ := P.exists_norm_dunfordSemigroupVOp_le
  obtain ⟨δ, hδ, hw_cont⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := q₀)) 1 zero_lt_one
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_tend δ hδ
  let M_w : ℝ := max (‖w q₀‖ + 1)
    ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖w (q_seq n)‖))
  have hMw_pos : 0 < M_w := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hw_le : ∀ n : ℕ, ‖w (q_seq n)‖ ≤ M_w := fun n ↦ by
    by_cases hn : n ≤ K
    · exact (Finset.le_sup' (fun m ↦ ‖w (q_seq m)‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have h1 : ‖w (q_seq n) - w q₀‖ < 1 := by
        rw [← dist_eq_norm]; exact hw_cont (hK n (by omega))
      have h2 : ‖w (q_seq n)‖ ≤ ‖w q₀‖ + 1 := by
        calc ‖w (q_seq n)‖ = ‖(w (q_seq n) - w q₀) + w q₀‖ := by simp
          _ ≤ ‖w (q_seq n) - w q₀‖ + ‖w q₀‖ := norm_add_le _ _
          _ ≤ ‖w q₀‖ + 1 := by linarith
      exact h2.trans (le_max_left _ _)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ (C_sem * Real.exp (P.shiftConst * τ) * M_w) *
      (s ^ (-(1 / 2 : ℝ)) + Real.exp τ))
    (Eventually.of_forall fun n ↦ by
      rw [Set.uIoc_of_le hτ.le]
      exact (P.intervalIntegrable_dunfordSemigroupVOp_apply (q_seq n) hτ
        (w (q_seq n))).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
    (((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).add intervalIntegrable_const).const_mul _)
    (Eventually.of_forall fun s hs ↦ ?_)
  · rw [Set.uIoc_of_le hτ.le] at hs
    calc ‖P.dunfordSemigroupVOp (q_seq n) s (w (q_seq n))‖
        ≤ ‖P.dunfordSemigroupVOp (q_seq n) s‖ * ‖w (q_seq n)‖ :=
          (P.dunfordSemigroupVOp _ _).le_opNorm _
      _ ≤ (C_sem * Real.exp (P.shiftConst * s) * (s ^ (-(1 / 2 : ℝ)) + Real.exp s)) * M_w :=
          mul_le_mul (hbound (q_seq n) hs.1) (hw_le n) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC_sem.le (Real.exp_nonneg _))
              (add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg s)))
      _ ≤ (C_sem * Real.exp (P.shiftConst * τ) * (s ^ (-(1 / 2 : ℝ)) + Real.exp τ)) * M_w := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 P.shiftConst_pos.le)) hC_sem.le)
            (add_le_add le_rfl (Real.exp_le_exp.mpr hs.2))
            (add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg s))
            (mul_nonneg hC_sem.le (Real.exp_nonneg _))) hMw_pos.le
      _ = (C_sem * Real.exp (P.shiftConst * τ) * M_w) * (s ^ (-(1 / 2 : ℝ)) + Real.exp τ) := by ring
  · rw [Set.uIoc_of_le hτ.le] at hs
    exact (P.continuous_dunfordSemigroupVOp_compose hs.1 hw).continuousAt.tendsto.comp hq_tend

/-- Sampled-time output operator $\hat{\mathbf{C}}(\mathbf{q}) = \mathbf{C}(\mathbf{q}) :
V \to \mathbb{R}$. -/
@[expose] def discreteC (P : ParabolicFormFamily Q V H G ν) (q : Q) : V →L[ℝ] ℝ :=
  P.outputOp q

theorem discreteC_def (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    P.discreteC q = P.outputOp q := rfl

@[simp, grind =]
theorem discreteC_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (v : V) :
    P.discreteC q v = P.outputOp q v := rfl

/-- Sampled-time discrete state trajectory $x_k(\mathbf{q}) \in V$ (Eq. (19)):
$x_0(\mathbf{q}) = x_0$ and
$x_{k+1}(\mathbf{q}) =
  \hat{\mathbf{A}}(\mathbf{q}) x_k(\mathbf{q}) + \hat{\mathbf{B}}(\mathbf{q}) u_k$. -/
@[expose] def discreteState (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) : ℕ → V
  | 0 => x₀
  | k + 1 => P.discreteA q τ (P.discreteState q τ x₀ u k) + P.discreteB q τ (u k)

@[simp, grind =]
theorem discreteState_zero (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) :
    P.discreteState q τ x₀ u 0 = x₀ := rfl

@[simp, grind =]
theorem discreteState_succ (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    P.discreteState q τ x₀ u (k + 1) =
      P.discreteA q τ (P.discreteState q τ x₀ u k) + P.discreteB q τ (u k) := rfl

/-- Continuity of $\mathbf{q} \mapsto x_k(\mathbf{q})$ for every step $k \in \mathbb{N}$ when
$\tau > 0$. -/
theorem continuous_discreteState (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (fun q : Q ↦ P.discreteState q τ x₀ u k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [discreteState_succ, discreteA_apply]
    exact (P.continuous_dunfordSemigroupVOp_compose hτ ih).add
      (P.continuous_discreteB_apply hτ (u k))

/-- Sampled-time discrete output $y_k(\mathbf{q}) = \hat{\mathbf{C}}(\mathbf{q}) x_k(\mathbf{q})
\in \mathbb{R}$ (Eq. (20)). -/
@[expose] def discreteOutput (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) : ℝ :=
  P.discreteC q (P.discreteState q τ x₀ u k)

theorem discreteOutput_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    P.discreteOutput q τ x₀ u k = P.discreteC q (P.discreteState q τ x₀ u k) := rfl

/-- Continuity of $\mathbf{q} \mapsto y_k(\mathbf{q})$ for every step $k \in \mathbb{N}$ when
$\tau > 0$. -/
theorem continuous_discreteOutput (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (fun q : Q ↦ P.discreteOutput q τ x₀ u k) :=
  P.continuous_outputOp.clm_apply (P.continuous_discreteState hτ x₀ u k)

end ParabolicFormFamily

end Papers.arxiv_2304_12327
