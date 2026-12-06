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

public import PaperLib.Analysis.SectorialCalculus.DunfordSemigroup
public import Papers.arxiv_2304_12327.ParabolicForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Analytic Semigroups for Abstract Parabolic Systems

Constructs the indented Dunford–Hankel analytic semigroup on closed subspaces $U \le V$ and on
the full space $V$ for a `ParabolicFormFamily`, establishes uniform $V^* \to V$, $H \to H$,
and $H \to V$ parabolic smoothing bounds and Lipschitz parameter continuity, proves contour
radius independence and $L^1(0, \tau)$ Bochner integrability of the $H \to V$ semigroup, and
defines the unshifted semigroup $e^{t \mathbf{A}(\mathbf{q})}$ on $V$.

## Main declarations

* `Papers.arxiv_2304_12327.ParabolicFormFamily.subspaceSemigroup`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.exists_uniform_subspaceSemigroup_bounds`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.exists_uniform_subspaceSemigroup_param_lip`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.subspaceSemigroup_eq_dunford`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.subspaceSemigroup_eq_dunfordOp`: shifted
  Dunford–Hankel semigroup on subspaces $U \le V$, uniform smoothing and parameter-Lipschitz
  estimates, and identification with `LinearPMap.dunfordSemigroupOp`.
* `ParabolicFormFamily.intervalIntegrable_exp_smul_subspaceSemigroup_pivot`: Bochner
  integrability of $s \mapsto e^{\kappa s} S_\kappa(\mathbf{q}, s) \iota^* g$ on $[0, \tau]$.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.semigroupV`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.semigroupVOp`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.continuous_semigroupVOp_apply_of_pos`:
  unshifted analytic semigroup $e^{t \mathbf{A}(\mathbf{q})}$ on $V^*$ (for $t > 0$) and on
  $V$ (for $t \ge 0$) with strong parameter continuity on $Q$.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6: regularly dissipative
  generator and analytic semigroup (Eqs. (17)–(18)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Private Dunford–Hankel contour helpers -/

section Helpers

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

private lemma exp_two_pi_sub_mul_I (γ : ℝ) :
    Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(γ : ℂ) * Complex.I) := by
  simpa [sub_eq_neg_add] using exp_add_two_pi_mul_I (-γ)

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

private def hankelContour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ((∫ r in Set.Ioi ρ, hankelRay g γ r) + ∫ φ in γ..(2 * Real.pi - γ), hankelArc g ρ φ)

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

private lemma hankelContour_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {g : ℂ → E} {γ ρ : ℝ}
    (hr : IntegrableOn (hankelRay g γ) (Set.Ioi ρ) volume)
    (ha : IntervalIntegrable (hankelArc g ρ) volume γ (2 * Real.pi - γ)) :
    L (hankelContour g γ ρ) = hankelContour (fun w ↦ L (g w)) γ ρ := by
  dsimp only [hankelContour]
  rw [L.map_smul, L.map_add, ← L.integral_comp_comm hr, ← L.intervalIntegral_comp_comm ha]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [hankelRay]; rw [L.map_sub, L.map_smul, L.map_smul]
  · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [hankelArc]; rw [L.map_smul]

private lemma continuousOn_hankelRay_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {γ ρ s : ℝ} (hγ0 : 0 < γ)
    (hcont : ∀ σ : ℝ, |σ| = γ → ContinuousOn (fun r : ℝ ↦ g (Complex.sectorRay σ r)) (Set.Ioi ρ)) :
    ContinuousOn (hankelRay (fun w ↦ Complex.exp (-((s : ℂ) * w)) • g w) γ) (Set.Ioi ρ) := by
  intro r (hr : ρ < r)
  have ht : ∀ σ : ℝ, |σ| = γ → ContinuousWithinAt (fun u : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((s : ℂ) * Complex.sectorRay σ u)) • g (Complex.sectorRay σ u)))
      (Set.Ioi ρ) r := fun σ hσ ↦
    continuousWithinAt_const.smul ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuous_sectorRay σ).continuousAt).neg).continuousWithinAt.smul
      (hcont σ hσ r hr))
  have h1 := ht (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact h1.sub (ht γ (abs_of_pos hγ0))

private lemma integrableOn_hankelRay_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {γ ρ s B : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (hs : 0 < s)
    (hcont : ∀ σ : ℝ, |σ| = γ → ContinuousOn (fun r : ℝ ↦ g (Complex.sectorRay σ r)) (Set.Ioi ρ))
    (hbound : ∀ σ : ℝ, |σ| = γ → ∀ r : ℝ, ρ < r → ‖g (Complex.sectorRay σ r)‖ ≤ B) :
    IntegrableOn (hankelRay (fun w ↦ Complex.exp (-((s : ℂ) * w)) • g w) γ)
      (Set.Ioi ρ) volume := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  refine ((integrableOn_exp_mul_Ioi (a := -(s * Real.cos γ)) (by nlinarith) ρ).const_mul
    (2 * B)).mono'
    ((continuousOn_hankelRay_of_continuousOn hγ0 hcont).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : ρ < r)
  have ht : ∀ σ : ℝ, |σ| = γ →
      ‖Complex.exp ((σ : ℂ) * Complex.I) •
        (Complex.exp (-((s : ℂ) * Complex.sectorRay σ r)) • g (Complex.sectorRay σ r))‖ ≤
        B * Real.exp (-(s * Real.cos γ) * r) := fun σ hσ ↦ by
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_exp_neg_ofReal_mul_sectorRay s r γ σ hσ]
    exact (mul_le_mul_of_nonneg_left (hbound σ hσ r hr) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have h1 := ht (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by linarith [ht γ (abs_of_pos hγ0)])

private lemma dunfordSemigroupOpAt_apply_eq_hankelContour {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ)
    {t : ℝ} (ht : 0 < t) (v : X) :
    A.dunfordSemigroupOpAt γ ρ (t : ℂ) v =
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w v) γ ρ := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  have hint_ray : IntegrableOn (hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      A.resolvent w) γ) (Set.Ioi ρ) volume :=
    integrableOn_hankelRay_of_bound (g := A.resolvent) (B := K / ρ) hγ0 hγπ ht
      (fun σ hσ r (hr : ρ < r) ↦ ((A.analyticOnNhd_resolvent _ (hA.mem_resolventSet
        (Complex.sectorRay_notMem_closedSector (lt_trans hρ hr) (by rw [hσ]; exact hωγ)
          (by rw [hσ]; linarith [Real.pi_pos])))).continuousAt.comp
        (continuous_sectorRay σ).continuousAt).continuousWithinAt)
      (fun σ hσ r (hr : ρ < r) ↦ by
        have hr0 : 0 < r := lt_trans hρ hr
        have hres := hbound _ (Complex.sectorRay_notMem_closedSector (ω := (ω + γ) / 2) hr0
          (by rw [hσ]; linarith) (by rw [hσ]; linarith [Real.pi_pos]))
        rw [norm_smul, Complex.norm_sectorRay σ hr0.le] at hres
        exact ((le_div_iff₀ hr0).mpr (by linarith)).trans
          (div_le_div_of_nonneg_left hK.le hρ hr.le))
  have hint_arc : IntervalIntegrable (hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      A.resolvent w) ρ) volume γ (2 * Real.pi - γ) := by
    refine ContinuousOn.intervalIntegrable fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    have hw : Continuous (arcPt ρ) := by fun_prop
    exact ((continuousAt_const.mul hw.continuousAt).smul
      ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hw.continuousAt).neg).smul
        ((A.analyticOnNhd_resolvent _ (hA.mem_resolventSet (notMem_closedSector_of_arc
          hA.nonneg hωγ (by linarith [Real.pi_pos]) hρ hφ))).continuousAt.comp
          (f := arcPt ρ) hw.continuousAt))).continuousWithinAt
  have hray_eq : (fun r : ℝ ↦ (Complex.exp (-((t : ℂ) * Complex.sectorRay (-γ) r)) *
        Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) r) -
      (Complex.exp (-((t : ℂ) * Complex.sectorRay γ r)) *
        Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ r)) =
      hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w) γ :=
    funext fun r ↦ by dsimp only [hankelRay]; rw [smul_smul, smul_smul,
      mul_comm (Complex.exp (-(γ : ℂ) * Complex.I)), mul_comm (Complex.exp ((γ : ℂ) * Complex.I))]
  have harc_eq : (fun φ : ℝ ↦ (Complex.exp (-((t : ℂ) * arcPt ρ φ)) * (Complex.I * arcPt ρ φ)) •
      A.resolvent (arcPt ρ φ)) =
      hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) • A.resolvent w) ρ :=
    funext fun φ ↦ by dsimp only [hankelArc]; rw [smul_smul, mul_comm (Complex.I * arcPt ρ φ)]
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X v
  change ev (A.dunfordSemigroupOpAt γ ρ (t : ℂ)) = _
  rw [LinearPMap.dunfordSemigroupOpAt_def, hray_eq, harc_eq, ev.map_smul, ev.map_add,
    ← ev.integral_comp_comm hint_ray, ← ev.intervalIntegral_comp_comm hint_arc]
  dsimp only [hankelContour]
  refine congrArg _ (congrArg₂ _ (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_) rfl)
  dsimp only [ev, hankelRay, ContinuousLinearMap.apply_apply]; simp only [sub_apply, smul_apply]

private lemma norm_hankelContour_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ ρ t M_ray M_arc : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (hρ : 0 < ρ) (ht : 0 < t) (hM_ray : 0 ≤ M_ray)
    (hray : ∀ r : ℝ, ρ < r → ∀ σ : ℝ, |σ| = γ →
      ‖g (Complex.sectorRay σ r)‖ ≤ M_ray * Real.exp (-(t * Real.cos γ) * r))
    (harc : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ), ‖g (arcPt ρ φ)‖ ≤ M_arc) :
    ‖hankelContour g γ ρ‖ ≤
      (2 * Real.pi)⁻¹ * (2 * M_ray / (t * Real.cos γ) +
        (2 * Real.pi - 2 * γ) * (ρ * M_arc)) := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  have hray_norm : ‖∫ r in Set.Ioi ρ, hankelRay g γ r‖ ≤ 2 * M_ray / (t * Real.cos γ) := by
    calc ‖∫ r in Set.Ioi ρ, hankelRay g γ r‖
        ≤ ∫ r in Set.Ioi ρ, (2 * M_ray) * Real.exp (-(t * Real.cos γ) * r) :=
          norm_integral_le_of_norm_le
            ((integrableOn_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) ρ).const_mul _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : ρ < r)
                have ht' : ∀ σ : ℝ, |σ| = γ →
                    ‖Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r)‖ ≤
                      M_ray * Real.exp (-(t * Real.cos γ) * r) := fun σ hσ ↦ by
                  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hray r hr σ hσ
                have h1 := ht' (-γ) (by rw [abs_neg, abs_of_pos hγ0])
                simp only [Complex.ofReal_neg] at h1
                exact (norm_sub_le _ _).trans (by linarith [ht' γ (abs_of_pos hγ0)]))
      _ = 2 * M_ray * Real.exp (-(t * Real.cos γ) * ρ) / (t * Real.cos γ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -(t * Real.cos γ)) (by nlinarith) ρ,
            neg_div_neg_eq, mul_div_assoc]
      _ ≤ 2 * M_ray / (t * Real.cos γ) := by
          have hexp : Real.exp (-(t * Real.cos γ) * ρ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [mul_pos (mul_pos ht hcos) hρ])
          simpa only [mul_one] using div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) (mul_pos ht hcos).le
  have harc_norm : ‖∫ φ in γ..(2 * Real.pi - γ), hankelArc g ρ φ‖ ≤
      (2 * Real.pi - 2 * γ) * (ρ * M_arc) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ρ * M_arc)
      fun φ hφ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    dsimp only [hankelArc]
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_arcPt hρ]
    exact mul_le_mul_of_nonneg_left (harc φ ⟨hφ.1.le, hφ.2⟩) hρ.le
  dsimp only [hankelContour]
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hray_norm harc_norm))
    (by positivity)

private lemma norm_hankelContour_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ D t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2) (hD : 0 ≤ D) (ht : 0 < t)
    (hray : ∀ r : ℝ, t⁻¹ < r → ∀ σ : ℝ, |σ| = γ →
      ‖g (Complex.sectorRay σ r)‖ ≤ D * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * Real.cos γ) * r))
    (harc : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ),
      ‖g (arcPt t⁻¹ φ)‖ ≤ D * (t⁻¹) ^ (-(1 / 2 : ℝ)) * Real.exp 1) :
    ‖hankelContour g γ t⁻¹‖ ≤
      (2 * Real.pi)⁻¹ * (2 * D / Real.cos γ + (2 * Real.pi - 2 * γ) * (Real.exp 1 * D)) *
        t ^ (-(1 / 2 : ℝ)) := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  have hρ : 0 < t⁻¹ := inv_pos.mpr ht
  have hrpow_eq : (t⁻¹) ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  have hmul_rpow : t ^ (1 / 2 : ℝ) * t⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; norm_num
  refine (norm_hankelContour_of_bound (M_ray := D * t ^ (1 / 2 : ℝ))
    (M_arc := D * (t⁻¹) ^ (-(1 / 2 : ℝ)) * Real.exp 1) hγ0 hγπ hρ ht (by positivity)
    (fun r hr σ hσ ↦ (hray r hr σ hσ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (hrpow_eq ▸ Real.rpow_le_rpow_of_nonpos hρ hr.le (by norm_num)) hD)
      (Real.exp_nonneg _))) harc).trans_eq ?_
  rw [hrpow_eq, ← hmul_rpow]; field_simp [ht.ne', hcos.ne']

private lemma integrableOn_r_mul_exp_Ioi {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-c * r)) (Set.Ioi ρ) volume := by
  refine ((integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) ρ).const_mul (2 / c)).mono'
    (by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-c * r)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : ρ < r)
  have hr0 : 0 < r := lt_of_le_of_lt hρ hr
  have h1 : (c / 2) * r ≤ Real.exp ((c / 2) * r) := by linarith [Real.add_one_le_exp ((c / 2) * r)]
  have h2 : r ≤ (2 / c) * Real.exp ((c / 2) * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  calc ‖r * Real.exp (-c * r)‖ = r * Real.exp (-c * r) :=
        Real.norm_of_nonneg (mul_nonneg hr0.le (Real.exp_nonneg _))
    _ ≤ ((2 / c) * Real.exp ((c / 2) * r)) * Real.exp (-c * r) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (2 / c) * Real.exp (-(c / 2) * r) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Helpers

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

/-! ### Subspace Dunford–Hankel semigroup and smoothing estimates -/

private noncomputable def subspaceResTot (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (w : ℂ) : Antidual V →L[ℝ] U := by
  classical
  exact if hw : w ∈ Complex.closedSector P.sectorAngle then 0 else P.subspaceResolvent q hw U

private lemma subspaceResTot_of_notMem (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {w : ℂ} (hw : w ∉ Complex.closedSector P.sectorAngle) :
    P.subspaceResTot q U w = P.subspaceResolvent q hw U := by
  classical exact dite_eq_right hw

private lemma continuousOn_subspaceResTot_apply_ray (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {ρ σ : ℝ} (hρ : 0 < ρ)
    (hωσ : P.sectorAngle < |σ|) (hσπ : |σ| < Real.pi) (f : Antidual V) :
    ContinuousOn (fun r : ℝ ↦ P.subspaceResTot q U (Complex.sectorRay σ r) f) (Set.Ioi ρ) := by
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q
    (θ := (P.sectorAngle + |σ|) / 2) (by linarith) (by linarith)
  rw [Metric.continuousOn_iff]
  intro r₀ (hr₀ : ρ < r₀) ε hε
  have hr₀_pos : 0 < r₀ := lt_trans hρ hr₀
  have hnot : ∀ r : ℝ, 0 < r → Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
    fun r hr ↦ Complex.sectorRay_notMem_closedSector hr hωσ hσπ.le
  have hnot_mid : ∀ r : ℝ, 0 < r →
      Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + |σ|) / 2) :=
    fun r hr ↦ Complex.sectorRay_notMem_closedSector hr (by linarith) (by linarith)
  set M : ℝ := C_z * ‖G.embed (P.subspaceResolvent q (hnot r₀ hr₀_pos) U f : V)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨min (r₀ - ρ) (ε / M), lt_min (sub_pos.mpr hr₀) (div_pos hε hM), fun r hr_mem hdist ↦ ?_⟩
  have hr_pos : 0 < r := lt_trans hρ hr_mem
  rw [subspaceResTot_of_notMem P q U (hnot r hr_pos),
    subspaceResTot_of_notMem P q U (hnot r₀ hr₀_pos), dist_eq_norm]
  have hray_sub : ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ = dist r r₀ := by
    rw [Complex.sectorRay_def, Complex.sectorRay_def, ← sub_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.dist_eq]
  calc ‖P.subspaceResolvent q (hnot r hr_pos) U f - P.subspaceResolvent q (hnot r₀ hr₀_pos) U f‖
      = ‖(P.subspaceResolvent q (hnot r hr_pos) U f : V) -
          (P.subspaceResolvent q (hnot r₀ hr₀_pos) U f : V)‖ := rfl
    _ ≤ C_z * ‖G.embed (P.subspaceResolvent q (hnot r₀ hr₀_pos) U f : V)‖ *
          ‖Complex.sectorRay σ r - Complex.sectorRay σ r₀‖ :=
        hCz U f (hnot_mid r hr_pos) (hnot r hr_pos) (hnot r₀ hr₀_pos)
    _ ≤ M * dist r r₀ := by
        rw [hray_sub]; dsimp only [M]
        nlinarith [dist_nonneg (x := r) (y := r₀)]
    _ < M * (ε / M) :=
        mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuousOn_subspaceResTot_apply_arc (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {ρ γ : ℝ} (hρ : 0 < ρ)
    (hωγ : P.sectorAngle < γ) (hγπ : γ < Real.pi) (f : Antidual V) :
    ContinuousOn (fun φ : ℝ ↦ P.subspaceResTot q U (arcPt ρ φ) f)
      (Set.Icc γ (2 * Real.pi - γ)) := by
  obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q
    (θ := (P.sectorAngle + γ) / 2) (by linarith) (by linarith)
  rw [Metric.continuousOn_iff]
  intro φ₀ hφ₀ ε hε
  have hnot : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ), arcPt ρ φ ∉ Complex.closedSector P.sectorAngle :=
    fun φ hφ ↦ notMem_closedSector_of_arc P.sectorAngle_pos.le hωγ hγπ hρ hφ
  have hnot_mid : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ),
      arcPt ρ φ ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
    fun φ hφ ↦ notMem_closedSector_of_arc (by linarith [P.sectorAngle_pos])
      (by linarith) (by linarith) hρ hφ
  have harc_cont : Continuous (arcPt ρ) := by fun_prop
  set M : ℝ := C_z * ‖G.embed (P.subspaceResolvent q (hnot φ₀ hφ₀) U f : V)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (harc_cont.continuousAt (x := φ₀)) (ε / M)
    (div_pos hε hM)
  refine ⟨δ, hδ0, fun φ hφ hdist ↦ ?_⟩
  rw [subspaceResTot_of_notMem P q U (hnot φ hφ),
    subspaceResTot_of_notMem P q U (hnot φ₀ hφ₀), dist_eq_norm]
  calc ‖P.subspaceResolvent q (hnot φ hφ) U f - P.subspaceResolvent q (hnot φ₀ hφ₀) U f‖
      = ‖(P.subspaceResolvent q (hnot φ hφ) U f : V) -
          (P.subspaceResolvent q (hnot φ₀ hφ₀) U f : V)‖ := rfl
    _ ≤ C_z * ‖G.embed (P.subspaceResolvent q (hnot φ₀ hφ₀) U f : V)‖ *
          ‖arcPt ρ φ - arcPt ρ φ₀‖ :=
        hCz U f (hnot_mid φ hφ) (hnot φ hφ) (hnot φ₀ hφ₀)
    _ ≤ M * dist (arcPt ρ φ) (arcPt ρ φ₀) := by
        rw [dist_eq_norm]; dsimp only [M]
        nlinarith [norm_nonneg (arcPt ρ φ - arcPt ρ φ₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hδ hdist) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma integrableOn_subspaceResTot_ray (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    IntegrableOn (hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      P.subspaceResTot q U w f) P.rayAngle) (Set.Ioi t⁻¹) volume := by
  have hγ0 : 0 < P.rayAngle := P.rayAngle_pos
  have hγπ : P.rayAngle < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + P.rayAngle) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  refine integrableOn_hankelRay_of_bound (g := fun w ↦ P.subspaceResTot q U w f)
    (B := K_V * ‖f‖) hγ0 hγπ ht
    (fun σ hσ ↦ P.continuousOn_subspaceResTot_apply_ray q U (inv_pos.mpr ht)
      (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos]) f)
    (fun σ hσ r (hr : t⁻¹ < r) ↦ ?_)
  have hr0 : 0 < r := lt_trans (inv_pos.mpr ht) hr
  have hω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
    Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos])
  have hθ : Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + P.rayAngle) / 2) :=
    Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle])
      (by rw [hσ]; linarith [Real.pi_pos])
  rw [subspaceResTot_of_notMem P q U hω]
  exact (hbounds q U hθ hω).1 f

private lemma intervalIntegrable_subspaceResTot_arc (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    IntervalIntegrable (hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
      P.subspaceResTot q U w f) t⁻¹) volume P.rayAngle (2 * Real.pi - P.rayAngle) := by
  have hw : Continuous (arcPt t⁻¹) := by fun_prop
  have hexp_cont : Continuous (fun φ : ℝ ↦ Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))) :=
    Complex.continuous_exp.comp (continuous_const.mul hw).neg
  have hγ_le : P.rayAngle ≤ 2 * Real.pi - P.rayAngle := by
    linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]
  refine ((continuousOn_const.mul hw.continuousOn).smul
    (hexp_cont.continuousOn.smul
      ((P.continuousOn_subspaceResTot_apply_arc q U (inv_pos.mpr ht)
        P.sectorAngle_lt_rayAngle (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) f).mono
        (by rw [Set.uIcc_of_le hγ_le])))).intervalIntegrable

private lemma exists_uniform_subspaceSemigroup_bounds_aux (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_V C_H C_HV : ℝ, 0 < C_V ∧ 0 < C_H ∧ 0 < C_HV ∧
      ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ}, 0 < t →
        (∀ f : Antidual V,
          ‖((hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            P.subspaceResTot q U w f) P.rayAngle t⁻¹ : U) : V)‖ ≤ C_V * t⁻¹ * ‖f‖) ∧
        (∀ g : H,
          ‖G.embed ((hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            P.subspaceResTot q U w (G.pivot g)) P.rayAngle t⁻¹ : U) : V)‖ ≤ C_H * ‖g‖) ∧
        (∀ g : H,
          ‖((hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
            P.subspaceResTot q U w (G.pivot g)) P.rayAngle t⁻¹ : U) : V)‖ ≤
            C_HV * t ^ (-(1 / 2 : ℝ)) * ‖g‖) := by
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨K_V, K_H, K_HV, hKV, hKH, hKHV, hbounds⟩ :=
    P.exists_uniform_subspaceResolvent_bounds (θ := θ)
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  set c_geom : ℝ := (2 * Real.pi)⁻¹ * (2 / Real.cos γ + (2 * Real.pi - 2 * γ) * Real.exp 1)
  have hc_geom : 0 < c_geom := by
    dsimp only [c_geom]; have : 0 < 2 * Real.pi - 2 * γ := by linarith
    positivity
  refine ⟨c_geom * K_V, c_geom * K_H,
    (2 * Real.pi)⁻¹ * (2 * K_HV / Real.cos γ + (2 * Real.pi - 2 * γ) * (Real.exp 1 * K_HV)),
    mul_pos hc_geom hKV, mul_pos hc_geom hKH, by
      have : 0 < 2 * Real.pi - 2 * γ := by linarith
      positivity,
    fun q U _ t ht ↦ ?_⟩
  have hρ : 0 < t⁻¹ := inv_pos.mpr ht
  have hnot_ray : ∀ {r : ℝ} {σ : ℝ}, 0 < r → |σ| = γ →
      Complex.sectorRay σ r ∉ Complex.closedSector θ ∧
        Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle := fun hr hσ ↦
    ⟨Complex.sectorRay_notMem_closedSector hr
      (by rw [hσ]; dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by rw [hσ]; linarith [Real.pi_pos]),
     Complex.sectorRay_notMem_closedSector hr (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos])⟩
  have hnot_arc : ∀ {φ : ℝ}, φ ∈ Set.Icc γ (2 * Real.pi - γ) →
      arcPt t⁻¹ φ ∉ Complex.closedSector θ ∧
        arcPt t⁻¹ φ ∉ Complex.closedSector P.sectorAngle := fun hφ ↦
    ⟨notMem_closedSector_of_arc (by dsimp only [θ]; linarith [P.sectorAngle_pos])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by linarith [Real.pi_pos]) hρ hφ,
     notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
      (by linarith [Real.pi_pos]) hρ hφ⟩
  refine ⟨fun f ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [Submodule.norm_coe]
    have hb := norm_hankelContour_of_bound (E := U)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w f)
      (M_ray := K_V * ‖f‖) (M_arc := Real.exp 1 * (K_V * ‖f‖)) hγ0 hγπ hρ ht (by positivity)
      (fun r hr σ hσ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_ray (lt_trans hρ hr) hσ
        rw [norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          subspaceResTot_of_notMem P q U hω, mul_comm (K_V * ‖f‖)]
        exact mul_le_mul_of_nonneg_left ((hbounds q U hθ hω).1 f) (Real.exp_nonneg _))
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [norm_smul, subspaceResTot_of_notMem P q U hω]
        calc ‖Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))‖ * ‖P.subspaceResolvent q hω U f‖
            ≤ Real.exp (t * t⁻¹) * (K_V * ‖f‖) :=
              mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht hρ) ((hbounds q U hθ hω).1 f)
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp 1 * (K_V * ‖f‖) := by rw [mul_inv_cancel₀ ht.ne'])
    refine hb.trans_eq ?_
    dsimp only [c_geom]; field_simp [ht.ne', hcos.ne']
  · have hemb : G.embed ((hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.subspaceResTot q U w (G.pivot g)) γ t⁻¹ : U) : V) =
        hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          G.embed (P.subspaceResTot q U w (G.pivot g) : V)) γ t⁻¹ := by
      let L : U →L[ℂ] H := G.embed.comp U.subtypeL
      change L (hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q U w (G.pivot g)) γ t⁻¹) = _
      rw [hankelContour_comp_clm L (P.integrableOn_subspaceResTot_ray q U ht (G.pivot g))
        (P.intervalIntegrable_subspaceResTot_arc q U ht (G.pivot g))]
      dsimp only [hankelContour]
      congr 2
      · refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro r _
        dsimp only [hankelRay, L]; rw [map_smul, map_smul]; rfl
      · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        dsimp only [hankelArc, L]; rw [map_smul]; rfl
    rw [hemb]
    have hb := norm_hankelContour_of_bound (E := H)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        G.embed (P.subspaceResTot q U w (G.pivot g) : V))
      (M_ray := K_H * t * ‖g‖) (M_arc := Real.exp 1 * (K_H * t * ‖g‖)) hγ0 hγπ hρ ht
      (by positivity)
      (fun r hr σ hσ ↦ by
        have hr0 : 0 < r := lt_trans hρ hr
        obtain ⟨hθ, hω⟩ := hnot_ray hr0 hσ
        rw [norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          subspaceResTot_of_notMem P q U hω, mul_comm (K_H * t * ‖g‖)]
        refine mul_le_mul_of_nonneg_left ((hbounds q U hθ hω).2.1 g |>.trans ?_)
          (Real.exp_nonneg _)
        rw [Complex.norm_sectorRay σ hr0.le]
        have hrinv : r⁻¹ ≤ t := by
          rw [← inv_inv t]; exact inv_anti₀ hρ hr.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrinv hKH.le) (norm_nonneg g))
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [norm_smul, subspaceResTot_of_notMem P q U hω]
        have harc_b := (hbounds q U hθ hω).2.1 g
        rw [norm_arcPt hρ, inv_inv] at harc_b
        calc ‖Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))‖ *
              ‖G.embed (P.subspaceResolvent q hω U (G.pivot g) : V)‖
            ≤ Real.exp (t * t⁻¹) * (K_H * t * ‖g‖) :=
              mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht hρ) harc_b
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp 1 * (K_H * t * ‖g‖) := by rw [mul_inv_cancel₀ ht.ne'])
    refine hb.trans_eq ?_
    dsimp only [c_geom]; field_simp [ht.ne', hcos.ne']
  · rw [Submodule.norm_coe]
    have hb := norm_hankelContour_rpow_le (E := U)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w (G.pivot g))
      (D := K_HV * ‖g‖) hγ0 hγπ (by positivity) ht
      (fun r hr σ hσ ↦ by
        have hr0 : 0 < r := lt_trans hρ hr
        obtain ⟨hθ, hω⟩ := hnot_ray hr0 hσ
        rw [norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          subspaceResTot_of_notMem P q U hω, mul_comm (Real.exp _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        have hhv := (hbounds q U hθ hω).2.2 g
        rw [Complex.norm_sectorRay σ hr0.le] at hhv
        exact hhv.trans_eq (by ring))
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [norm_smul, subspaceResTot_of_notMem P q U hω]
        have hhv := (hbounds q U hθ hω).2.2 g
        rw [norm_arcPt hρ] at hhv
        calc ‖Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))‖ *
              ‖P.subspaceResolvent q hω U (G.pivot g)‖
            ≤ Real.exp (t * t⁻¹) * (K_HV * (t⁻¹) ^ (-(1 / 2 : ℝ)) * ‖g‖) :=
              mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht hρ) hhv
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = K_HV * ‖g‖ * (t⁻¹) ^ (-(1 / 2 : ℝ)) * Real.exp 1 := by
              rw [mul_inv_cancel₀ ht.ne']; ring)
    refine hb.trans_eq ?_
    field_simp [hcos.ne']

/-- Shifted Dunford–Hankel semigroup $e^{-t L_U(\mathbf{q})} : V^* \to U$ on a complete
subspace $U \le V$ for $t > 0$ (and $0$ for $t \le 0$). -/
def subspaceSemigroup (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (t : ℝ) : Antidual V →L[ℝ] U :=
  by classical
  exact if ht : 0 < t then
    let C : ℝ := P.exists_uniform_subspaceSemigroup_bounds_aux.choose * t⁻¹
    LinearMap.mkContinuous
      { toFun := fun f ↦ hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.subspaceResTot q U w f) P.rayAngle t⁻¹
        map_add' := fun f₁ f₂ ↦ by
          rw [hankelContour_add (P.integrableOn_subspaceResTot_ray q U ht f₁)
            (P.integrableOn_subspaceResTot_ray q U ht f₂)
            (P.intervalIntegrable_subspaceResTot_arc q U ht f₁)
            (P.intervalIntegrable_subspaceResTot_arc q U ht f₂)]
          dsimp only [hankelContour]
          congr 2
          · refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro r _
            dsimp only [hankelRay]; simp only [map_add, smul_add]
          · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [hankelArc]; simp only [map_add, smul_add]
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]
          symm
          rw [← Complex.coe_smul, hankelContour_smul]
          dsimp only [hankelContour]
          congr 2
          · refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro s _
            dsimp only [hankelRay]
            simp only [map_smul, Complex.coe_smul, smul_comm (r : ℂ)]
          · refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [hankelArc]
            simp only [map_smul, Complex.coe_smul, smul_comm (r : ℂ)] }
      C
      (fun f ↦ by
        obtain ⟨C_H, C_HV, _, _, _, hbounds⟩ :=
          P.exists_uniform_subspaceSemigroup_bounds_aux.choose_spec
        change ‖hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
          P.subspaceResTot q U w f) P.rayAngle t⁻¹‖ ≤
          (P.exists_uniform_subspaceSemigroup_bounds_aux.choose * t⁻¹) * ‖f‖
        rw [← Submodule.norm_coe]
        exact (hbounds q U ht).1 f)
  else 0

private lemma subspaceSemigroup_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ} (ht : 0 < t) (f : Antidual V) :
    P.subspaceSemigroup q U t f =
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q U w f) P.rayAngle t⁻¹ := by
  classical
  dsimp only [subspaceSemigroup]
  rw [dite_eq_left ht]
  rfl

theorem exists_uniform_subspaceSemigroup_bounds (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_V C_H C_HV : ℝ, 0 < C_V ∧ 0 < C_H ∧ 0 < C_HV ∧
      ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ}, 0 < t →
        (∀ f : Antidual V,
          ‖(P.subspaceSemigroup q U t f : V)‖ ≤ C_V * t⁻¹ * ‖f‖) ∧
        (∀ g : H,
          ‖G.embed (P.subspaceSemigroup q U t (G.pivot g) : V)‖ ≤ C_H * ‖g‖) ∧
        (∀ g : H,
          ‖(P.subspaceSemigroup q U t (G.pivot g) : V)‖ ≤ C_HV * t ^ (-(1 / 2 : ℝ)) * ‖g‖) := by
  obtain ⟨C_V, C_H, C_HV, hCV, hCH, hCHV, hbounds⟩ := P.exists_uniform_subspaceSemigroup_bounds_aux
  refine ⟨C_V, C_H, C_HV, hCV, hCH, hCHV, fun q U _ t ht ↦ ?_⟩
  have hq := hbounds q U ht
  refine ⟨fun f ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [P.subspaceSemigroup_apply_of_pos q U ht]; exact hq.1 f
  · rw [P.subspaceSemigroup_apply_of_pos q U ht]; exact hq.2.1 g
  · rw [P.subspaceSemigroup_apply_of_pos q U ht]; exact hq.2.2 g

theorem subspaceSemigroup_eq_dunford (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] {t : ℝ} (ht : 0 < t) (g : U) :
    have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
    P.subspaceSemigroup q U t (G.pivot (G.embed (g : V))) =
      (P.subspacePartOp q U).dunfordSemigroupOpAt P.rayAngle t⁻¹ (t : ℂ) g := by
  dsimp only
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  rw [P.subspaceSemigroup_apply_of_pos q U ht,
    dunfordSemigroupOpAt_apply_eq_hankelContour (P.isSectorialOfAngle_subspacePartOp q U)
      P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two (inv_pos.mpr ht) ht g]
  have hres_eq : ∀ {w : ℂ}, w ∉ Complex.closedSector P.sectorAngle →
      (P.subspacePartOp q U).resolvent w g = P.subspaceResTot q U w (G.pivot (G.embed (g : V))) :=
    fun hw ↦ by
      rw [subspaceResTot_of_notMem P q U hw, ← P.subspaceHResolvent_apply q hw U g]
      exact congrFun (congrArg DFunLike.coe
        ((LinearPMap.isResolventAt_resolvent
          (P.subspacePartOp_isResolventAt q hw U).mem_resolventSet).unique
          (P.subspacePartOp_isResolventAt q hw U))) g
  dsimp only [hankelContour]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : t⁻¹ < r) ↦ ?_
    have hr0 : 0 < r := lt_trans (inv_pos.mpr ht) hr
    have h1 : Complex.sectorRay (-P.rayAngle) r ∉ Complex.closedSector P.sectorAngle :=
      Complex.sectorRay_notMem_closedSector hr0
        (by rw [abs_neg, abs_of_pos P.rayAngle_pos]; exact P.sectorAngle_lt_rayAngle)
        (by rw [abs_neg, abs_of_pos P.rayAngle_pos]
            linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos])
    have h2 : Complex.sectorRay P.rayAngle r ∉ Complex.closedSector P.sectorAngle :=
      Complex.sectorRay_notMem_closedSector hr0
        (by rw [abs_of_pos P.rayAngle_pos]; exact P.sectorAngle_lt_rayAngle)
        (by rw [abs_of_pos P.rayAngle_pos]; linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos])
    dsimp only [hankelRay]
    rw [hres_eq h1, hres_eq h2]
  · refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos] :
      P.rayAngle ≤ 2 * Real.pi - P.rayAngle)] at hφ
    have hw : arcPt t⁻¹ φ ∉ Complex.closedSector P.sectorAngle :=
      notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
        (by linarith [P.rayAngle_lt_pi_div_two, Real.pi_pos]) (inv_pos.mpr ht) hφ
    dsimp only [hankelArc]
    rw [hres_eq hw]

theorem exists_uniform_subspaceSemigroup_param_lip (P : ParabolicFormFamily Q V H G ν) :
    ∃ L_V L_HV : ℝ, 0 < L_V ∧ 0 < L_HV ∧
      ∀ (q₁ q₂ : Q) (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ}, 0 < t →
        (∀ f : Antidual V,
          ‖(P.subspaceSemigroup q₁ U t f : V) - (P.subspaceSemigroup q₂ U t f : V)‖ ≤
            L_V * t⁻¹ * dist q₁ q₂ * ‖f‖) ∧
        (∀ g : H,
          ‖(P.subspaceSemigroup q₁ U t (G.pivot g) : V) -
            (P.subspaceSemigroup q₂ U t (G.pivot g) : V)‖ ≤
            L_HV * t ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ * ‖g‖) := by
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  set θ : ℝ := (P.sectorAngle + γ) / 2
  obtain ⟨L_V, L_HV, hLV, hLHV, hlip⟩ := P.subspaceResolvent_sub_param_of_angle (θ := θ)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  set c_geom : ℝ := (2 * Real.pi)⁻¹ * (2 / Real.cos γ + (2 * Real.pi - 2 * γ) * Real.exp 1)
  have hc_geom : 0 < c_geom := by
    dsimp only [c_geom]; have : 0 < 2 * Real.pi - 2 * γ := by linarith
    positivity
  refine ⟨c_geom * L_V,
    (2 * Real.pi)⁻¹ * (2 * L_HV / Real.cos γ + (2 * Real.pi - 2 * γ) * (Real.exp 1 * L_HV)),
    mul_pos hc_geom hLV, by
      have : 0 < 2 * Real.pi - 2 * γ := by linarith
      positivity,
    fun q₁ q₂ U _ t ht ↦ ?_⟩
  have hρ : 0 < t⁻¹ := inv_pos.mpr ht
  have hnot_ray : ∀ {r : ℝ} {σ : ℝ}, 0 < r → |σ| = γ →
      Complex.sectorRay σ r ∉ Complex.closedSector θ ∧
        Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle := fun hr hσ ↦
    ⟨Complex.sectorRay_notMem_closedSector hr
      (by rw [hσ]; dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by rw [hσ]; linarith [Real.pi_pos]),
     Complex.sectorRay_notMem_closedSector hr (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
      (by rw [hσ]; linarith [Real.pi_pos])⟩
  have hnot_arc : ∀ {φ : ℝ}, φ ∈ Set.Icc γ (2 * Real.pi - γ) →
      arcPt t⁻¹ φ ∉ Complex.closedSector θ ∧
        arcPt t⁻¹ φ ∉ Complex.closedSector P.sectorAngle := fun hφ ↦
    ⟨notMem_closedSector_of_arc (by dsimp only [θ]; linarith [P.sectorAngle_pos])
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_rayAngle])
      (by linarith [Real.pi_pos]) hρ hφ,
     notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
      (by linarith [Real.pi_pos]) hρ hφ⟩
  refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
  · rw [P.subspaceSemigroup_apply_of_pos q₁ U ht, P.subspaceSemigroup_apply_of_pos q₂ U ht]
    change ‖hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₁ U w f) γ t⁻¹ -
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₂ U w f) γ t⁻¹‖ ≤ _
    rw [hankelContour_sub (P.integrableOn_subspaceResTot_ray q₁ U ht f)
      (P.integrableOn_subspaceResTot_ray q₂ U ht f)
      (P.intervalIntegrable_subspaceResTot_arc q₁ U ht f)
      (P.intervalIntegrable_subspaceResTot_arc q₂ U ht f)]
    have hb := norm_hankelContour_of_bound (E := U)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₁ U w f -
        Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₂ U w f)
      (M_ray := L_V * dist q₁ q₂ * ‖f‖)
      (M_arc := Real.exp 1 * (L_V * dist q₁ q₂ * ‖f‖)) hγ0 hγπ hρ ht (by positivity)
      (fun r hr σ hσ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_ray (lt_trans hρ hr) hσ
        rw [← smul_sub, norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          subspaceResTot_of_notMem P q₁ U hω, subspaceResTot_of_notMem P q₂ U hω,
          mul_comm (L_V * dist q₁ q₂ * ‖f‖)]
        exact mul_le_mul_of_nonneg_left ((hlip q₁ q₂ U hθ hω).1 f) (Real.exp_nonneg _))
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [← smul_sub, norm_smul, subspaceResTot_of_notMem P q₁ U hω,
          subspaceResTot_of_notMem P q₂ U hω]
        calc ‖Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))‖ *
              ‖P.subspaceResolvent q₁ hω U f - P.subspaceResolvent q₂ hω U f‖
            ≤ Real.exp (t * t⁻¹) * (L_V * dist q₁ q₂ * ‖f‖) :=
              mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht hρ) ((hlip q₁ q₂ U hθ hω).1 f)
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp 1 * (L_V * dist q₁ q₂ * ‖f‖) := by rw [mul_inv_cancel₀ ht.ne'])
    refine hb.trans_eq ?_
    dsimp only [c_geom]; field_simp [ht.ne', hcos.ne']
  · rw [P.subspaceSemigroup_apply_of_pos q₁ U ht, P.subspaceSemigroup_apply_of_pos q₂ U ht]
    change ‖hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q₁ U w (G.pivot g)) γ t⁻¹ -
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q₂ U w (G.pivot g)) γ t⁻¹‖ ≤ _
    rw [hankelContour_sub (P.integrableOn_subspaceResTot_ray q₁ U ht (G.pivot g))
      (P.integrableOn_subspaceResTot_ray q₂ U ht (G.pivot g))
      (P.intervalIntegrable_subspaceResTot_arc q₁ U ht (G.pivot g))
      (P.intervalIntegrable_subspaceResTot_arc q₂ U ht (G.pivot g))]
    have hb := norm_hankelContour_rpow_le (E := U)
      (g := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₁ U w (G.pivot g) -
        Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q₂ U w (G.pivot g))
      (D := L_HV * dist q₁ q₂ * ‖g‖) hγ0 hγπ (by positivity) ht
      (fun r hr σ hσ ↦ by
        have hr0 : 0 < r := lt_trans hρ hr
        obtain ⟨hθ, hω⟩ := hnot_ray hr0 hσ
        rw [← smul_sub, norm_smul, norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ,
          subspaceResTot_of_notMem P q₁ U hω, subspaceResTot_of_notMem P q₂ U hω]
        have hhv := (hlip q₁ q₂ U hθ hω).2 g
        rw [Complex.norm_sectorRay σ hr0.le] at hhv
        calc Real.exp (-(t * Real.cos γ) * r) *
              ‖(P.subspaceResolvent q₁ hω U (G.pivot g) : V) -
                (P.subspaceResolvent q₂ hω U (G.pivot g) : V)‖
            ≤ Real.exp (-(t * Real.cos γ) * r) *
              (L_HV * r ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ * ‖g‖) :=
              mul_le_mul_of_nonneg_left hhv (Real.exp_nonneg _)
          _ = L_HV * dist q₁ q₂ * ‖g‖ * r ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(t * Real.cos γ) * r) := by ring)
      (fun φ hφ ↦ by
        obtain ⟨hθ, hω⟩ := hnot_arc hφ
        rw [← smul_sub, norm_smul, subspaceResTot_of_notMem P q₁ U hω,
          subspaceResTot_of_notMem P q₂ U hω]
        have hhv := (hlip q₁ q₂ U hθ hω).2 g
        rw [norm_arcPt hρ] at hhv
        calc ‖Complex.exp (-((t : ℂ) * arcPt t⁻¹ φ))‖ *
              ‖(P.subspaceResolvent q₁ hω U (G.pivot g) : V) -
                (P.subspaceResolvent q₂ hω U (G.pivot g) : V)‖
            ≤ Real.exp (t * t⁻¹) * (L_HV * (t⁻¹) ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ * ‖g‖) :=
              mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht hρ) hhv
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = L_HV * dist q₁ q₂ * ‖g‖ * (t⁻¹) ^ (-(1 / 2 : ℝ)) * Real.exp 1 := by
              rw [mul_inv_cancel₀ ht.ne']; ring)
    refine hb.trans_eq ?_
    field_simp [hcos.ne']

private lemma hasDerivAt_subspaceResTot_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.closedSector P.sectorAngle) :
    HasDerivAt (fun z : ℂ ↦ P.subspaceResTot q U z f)
      (-P.subspaceResolvent q hz₀ U (G.pivot (G.embed (P.subspaceResolvent q hz₀ U f : V))))
      z₀ := by
  have hopen : IsOpen ((Complex.closedSector P.sectorAngle)ᶜ) :=
    (Complex.isClosed_closedSector P.sectorAngle).isOpen_compl
  have hnhds : (Complex.closedSector P.sectorAngle)ᶜ ∈ 𝓝 z₀ := hopen.mem_nhds hz₀
  set u₀ := P.subspaceResolvent q hz₀ U f
  let g₀ : Antidual V := G.pivot (G.embed (u₀ : V))
  have hcont : ContinuousAt (fun z : ℂ ↦ -P.subspaceResTot q U z g₀) z₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hz₀' := hz₀
    rw [Complex.mem_closedSector_iff, not_or, not_le] at hz₀'
    set θ : ℝ := (P.sectorAngle + |z₀.arg|) / 2
    obtain ⟨C_z, _, hCz⟩ := P.subspaceResolvent_sub_z_of_angle q (θ := θ)
      (by dsimp only [θ]; linarith)
      (by dsimp only [θ]; linarith [P.sectorAngle_lt_pi_div_two, Complex.abs_arg_le_pi z₀,
        Real.pi_pos])
    have hz₀θ : z₀ ∉ Complex.closedSector θ := by
      rw [Complex.mem_closedSector_iff, not_or, not_le]
      exact ⟨hz₀'.1, by dsimp only [θ]; linarith⟩
    have hopenθ : IsOpen ((Complex.closedSector θ)ᶜ) :=
      (Complex.isClosed_closedSector θ).isOpen_compl
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.mem_nhds_iff.mp (hopenθ.mem_nhds hz₀θ)
    set M : ℝ := C_z * ‖G.embed (P.subspaceResolvent q hz₀ U g₀ : V)‖ + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨min (min δ₁ δ₂) (ε / M), lt_min (lt_min hδ₁0 hδ₂0) (div_pos hε hM),
      fun z hz_dist ↦ ?_⟩
    have hz : z ∉ Complex.closedSector P.sectorAngle :=
      hδ₁ (hz_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hzθ : z ∉ Complex.closedSector θ :=
      hδ₂ (hz_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [dist_eq_norm, neg_sub_neg,
      subspaceResTot_of_notMem P q U hz, subspaceResTot_of_notMem P q U hz₀, norm_sub_rev]
    calc ‖P.subspaceResolvent q hz U g₀ - P.subspaceResolvent q hz₀ U g₀‖
        = ‖(P.subspaceResolvent q hz U g₀ : V) - (P.subspaceResolvent q hz₀ U g₀ : V)‖ := rfl
      _ ≤ C_z * ‖G.embed (P.subspaceResolvent q hz₀ U g₀ : V)‖ * ‖z - z₀‖ :=
          hCz U g₀ hzθ hz hz₀
      _ ≤ M * dist z z₀ := by
          rw [← dist_eq_norm]; dsimp only [M]
          nlinarith [dist_nonneg (x := z) (y := z₀)]
      _ < M * (ε / M) :=
          mul_lt_mul_of_pos_left (hz_dist.trans_le (min_le_right _ _)) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  rw [hasDerivAt_iff_tendsto_slope, ← subspaceResTot_of_notMem P q U hz₀]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z (hz : z ∉ _) (hne : z ≠ z₀)
  have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_module, subspaceResTot_of_notMem P q U hz, subspaceResTot_of_notMem P q U hz₀]
  have hid : P.subspaceResolvent q hz U f - u₀ = -(z - z₀) • P.subspaceResolvent q hz U g₀ := by
    have hneg : -(P.subspaceResolvent q hz U f - u₀) =
        P.subspaceResolvent q hz U (G.pivot ((z - z₀) • G.embed (u₀ : V))) := by
      apply P.subspaceResolvent_unique q hz U
      intro ψ
      simp only [Submodule.coe_neg, Submodule.coe_sub, map_neg, map_sub, LinearMap.neg_apply,
        LinearMap.sub_apply, inner_neg_right, inner_sub_right,
        GelfandTriple.pivot_apply, inner_smul_right]
      have e1 := P.subspaceResolvent_spec q hz U f ψ
      have e0 := P.subspaceResolvent_spec q hz₀ U f ψ
      linear_combination e0 - e1
    calc P.subspaceResolvent q hz U f - u₀
        = -(-(P.subspaceResolvent q hz U f - u₀)) := (neg_neg _).symm
      _ = -P.subspaceResolvent q hz U (G.pivot ((z - z₀) • G.embed (u₀ : V))) := by rw [hneg]
      _ = -(z - z₀) • P.subspaceResolvent q hz U g₀ := by
          rw [P.subspaceResolvent_smul_complex, neg_smul]
  rw [hid, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hsub_ne, one_smul]

private lemma hankelContour_subspaceResTot_radius_indep (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {t r₁ r₂ : ℝ} (ht : 0 < t) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (f : Antidual V) :
    hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w f)
      P.rayAngle r₁ =
      hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w f)
        P.rayAngle r₂ := by
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  have hγ_le : γ ≤ 2 * Real.pi - γ := by linarith [Real.pi_pos]
  let g : ℂ → U := fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w f
  let h : ℂ → U := fun ζ ↦ Complex.exp ζ • g (Complex.exp ζ)
  have hh_diff : DifferentiableOn ℂ h ([[Real.log r₁, Real.log r₂]] ×ℂ [[γ, 2 * Real.pi - γ]]) :=
    fun ζ hζ ↦ by
      have hre : Real.exp ζ.re ∈ Set.Icc r₁ r₂ := by
        rw [Set.uIcc_of_le (Real.log_le_log hr₁ hr₁₂)] at hζ
        exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_le_exp.mpr hζ.1.1,
          by simpa [Real.exp_log (lt_of_lt_of_le hr₁ hr₁₂)] using Real.exp_le_exp.mpr hζ.1.2⟩
      have hexp : Complex.exp ζ = arcPt (Real.exp ζ.re) ζ.im := by
        conv_lhs => rw [← Complex.re_add_im ζ]
        rw [Complex.exp_add, ← Complex.ofReal_exp]
      have hnot : Complex.exp ζ ∉ Complex.closedSector P.sectorAngle := by
        rw [hexp]
        exact notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
          (by linarith [Real.pi_pos]) (lt_of_lt_of_le hr₁ hre.1) (Set.uIcc_of_le hγ_le ▸ hζ.2)
      have hg_diff : DifferentiableAt ℂ g (Complex.exp ζ) :=
        ((Complex.differentiableAt_exp.comp _
          ((differentiableAt_const _).mul differentiableAt_id).neg).smul
          (P.hasDerivAt_subspaceResTot_apply q U f hnot).differentiableAt)
      exact (Complex.differentiableAt_exp.smul
        (hg_diff.comp ζ Complex.differentiableAt_exp)).differentiableWithinAt
  have hside : ∀ σ : ℝ,
      (∫ s in Real.log r₁..Real.log r₂, h ((s : ℂ) + (σ : ℂ) * Complex.I)) =
        ∫ r in r₁..r₂, Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r) := fun σ ↦ by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp) (a := Real.log r₁) (b := Real.log r₂)
      (g := fun r : ℝ ↦ Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r))
      Real.continuous_exp.continuousOn (fun s _ ↦ Real.hasDerivAt_exp s)
      (fun s _ ↦ (Real.exp_pos s).le)
    rw [Real.exp_log hr₁, Real.exp_log (lt_of_lt_of_le hr₁ hr₁₂)] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [h, Function.comp_apply]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.sectorRay_def,
        ← Complex.real_smul, smul_assoc]
  have harc : ∀ {r : ℝ}, 0 < r →
      Complex.I • (∫ φ in γ..(2 * Real.pi - γ), h ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)) =
        ∫ φ in γ..(2 * Real.pi - γ), hankelArc g r φ := fun {r} hr ↦ by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [h, hankelArc, arcPt]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, smul_smul]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (⟨Real.log r₁, γ⟩ : ℂ) (⟨Real.log r₂, 2 * Real.pi - γ⟩ : ℂ) hh_diff
  simp only [hside γ, hside (2 * Real.pi - γ), harc (lt_of_lt_of_le hr₁ hr₁₂), harc hr₁] at hrect
  have h2pi : (∫ r in r₁..r₂, Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) •
      g (Complex.sectorRay (2 * Real.pi - γ) r)) =
      ∫ r in r₁..r₂, Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hray_2pi : Complex.sectorRay (2 * Real.pi - γ) r = Complex.sectorRay (-γ) r := by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, exp_two_pi_sub_mul_I, Complex.ofReal_neg]
    rw [exp_two_pi_sub_mul_I, hray_2pi]
  rw [h2pi] at hrect
  have hint_ray : ∀ σ : ℝ, |σ| = γ → IntervalIntegrable (fun r : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r)) volume r₁ r₂ :=
    fun σ hσ ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr₁₂]
      have hexp_cont : Continuous (fun r : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.sectorRay σ r))) :=
        Complex.continuous_exp.comp (continuous_const.mul (continuous_sectorRay σ)).neg
      have hsub_Icc : Set.Icc r₁ r₂ ⊆ Set.Ioi (r₁ / 2) :=
        fun r hr ↦ lt_of_lt_of_le (half_lt_self hr₁) hr.1
      have hray_cont_r : ContinuousOn (fun r : ℝ ↦
          Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ r)) (Set.Icc r₁ r₂) :=
        (continuousOn_const (c := Complex.exp ((σ : ℂ) * Complex.I))).smul
          (hexp_cont.continuousOn.smul
            ((P.continuousOn_subspaceResTot_apply_ray q U (half_pos hr₁)
              (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
              (by rw [hσ]; linarith [Real.pi_pos]) f).mono hsub_Icc))
      exact hray_cont_r
  have hray_sub : (∫ r in r₁..r₂, hankelRay g γ r) =
      (∫ r in r₁..r₂, Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r)) -
      (∫ r in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)) := by
    have h1 := hint_ray (-γ) (by rw [abs_neg, abs_of_pos hγ0])
    simp only [Complex.ofReal_neg] at h1
    exact intervalIntegral.integral_sub h1 (hint_ray γ (abs_of_pos hγ0))
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  have hint_Ioi : IntegrableOn (hankelRay g γ) (Set.Ioi r₁) volume :=
    integrableOn_hankelRay_of_bound (g := fun w ↦ P.subspaceResTot q U w f)
      (B := K_V * ‖f‖) hγ0 hγπ ht
      (fun σ hσ ↦ P.continuousOn_subspaceResTot_apply_ray q U hr₁
        (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
        (by rw [hσ]; linarith [Real.pi_pos]) f)
      (fun σ hσ r (hr : r₁ < r) ↦ by
        have hr0 : 0 < r := lt_trans hr₁ hr
        have hω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
          Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
            (by rw [hσ]; linarith [Real.pi_pos])
        have hθ : Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
          Complex.sectorRay_notMem_closedSector hr0
            (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle])
            (by rw [hσ]; linarith [Real.pi_pos])
        rw [subspaceResTot_of_notMem P q U hω]
        exact (hbounds q U hθ hω).1 f)
  have hsplit : (∫ r in Set.Ioi r₁, hankelRay g γ r) =
      (∫ r in r₁..r₂, hankelRay g γ r) + ∫ r in Set.Ioi r₂, hankelRay g γ r := by
    rw [intervalIntegral.integral_of_le hr₁₂, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hr₁₂)), Set.Ioc_union_Ioi_eq_Ioi hr₁₂]
  dsimp only [hankelContour]
  congr 1
  change (∫ r in Set.Ioi r₁, hankelRay g γ r) + (∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₁ φ) =
    (∫ r in Set.Ioi r₂, hankelRay g γ r) + (∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₂ φ)
  rw [hsplit, hray_sub]
  have hbal : (∫ r in r₁..r₂, Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r)) -
      (∫ r in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)) +
      (∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₁ φ) =
      ∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₂ φ := by
    have hrect' : (∫ r in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ r)) -
        (∫ r in r₁..r₂, Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) r)) +
        (∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₂ φ) -
        (∫ φ in γ..(2 * Real.pi - γ), hankelArc g r₁ φ) = 0 := by
      simpa only [Complex.ofReal_neg] using hrect
    rw [← sub_eq_zero, ← neg_eq_zero, ← hrect']
    abel
  rw [add_assoc, add_comm (∫ r in Set.Ioi r₂, hankelRay g γ r), ← add_assoc, hbal, add_comm]

private lemma continuousOn_subspaceSemigroup_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ContinuousOn (fun t : ℝ ↦ P.subspaceSemigroup q U t f) (Set.Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  set ρ₀ : ℝ := (t₀ / 2)⁻¹
  have hρ₀ : 0 < ρ₀ := inv_pos.mpr (by positivity)
  have hnhds : Set.Ioo (t₀ / 2) (2 * t₀) ∈ nhdsWithin t₀ (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have heq : ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀),
      P.subspaceSemigroup q U t f =
        hankelContour (fun w ↦ Complex.exp (-((t : ℂ) * w)) • P.subspaceResTot q U w f)
          P.rayAngle ρ₀ := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    rw [P.subspaceSemigroup_apply_of_pos q U ht_pos]
    exact P.hankelContour_subspaceResTot_radius_indep q U ht_pos (inv_pos.mpr ht_pos)
      (inv_anti₀ (by positivity) ht.1.le) f
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (eventually_of_mem hnhds heq)
    (heq t₀ ⟨by linarith, by linarith⟩)
  set γ : ℝ := P.rayAngle
  have hγ0 : 0 < γ := P.rayAngle_pos
  have hγπ : γ < Real.pi / 2 := P.rayAngle_lt_pi_div_two
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  obtain ⟨K_V, _, _, hKV, _, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds
    (θ := (P.sectorAngle + γ) / 2)
    (by linarith [P.sectorAngle_lt_rayAngle])
    (by linarith [P.sectorAngle_lt_rayAngle, hγπ, Real.pi_pos])
  have hray_cont : ContinuousOn (fun t : ℝ ↦
      ∫ r in Set.Ioi ρ₀, hankelRay (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q U w f) γ r) (Set.Ioo (t₀ / 2) (2 * t₀)) := by
    refine continuousOn_of_dominated (bound := fun r : ℝ ↦
        (2 * K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r))
      (fun t _ ↦ (continuousOn_hankelRay_of_continuousOn
        (g := fun w : ℂ ↦ P.subspaceResTot q U w f) (s := t) hγ0
        (fun σ hσ ↦ P.continuousOn_subspaceResTot_apply_ray q U hρ₀
          (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
          (by rw [hσ]; linarith [Real.pi_pos]) f)).aestronglyMeasurable measurableSet_Ioi)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : ρ₀ < r)
        have hr0 : 0 < r := lt_trans hρ₀ hr
        have ht_term : ∀ σ : ℝ, |σ| = γ →
            ‖Complex.exp ((σ : ℂ) * Complex.I) •
              (Complex.exp (-((t : ℂ) * Complex.sectorRay σ r)) •
                P.subspaceResTot q U (Complex.sectorRay σ r) f)‖ ≤
              (K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r) := fun σ hσ ↦ by
          have hω : Complex.sectorRay σ r ∉ Complex.closedSector P.sectorAngle :=
            Complex.sectorRay_notMem_closedSector hr0 (by rw [hσ]; exact P.sectorAngle_lt_rayAngle)
              (by rw [hσ]; linarith [Real.pi_pos])
          have hθ : Complex.sectorRay σ r ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
            Complex.sectorRay_notMem_closedSector hr0
              (by rw [hσ]; linarith [P.sectorAngle_lt_rayAngle])
              (by rw [hσ]; linarith [Real.pi_pos])
          rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
            norm_exp_neg_ofReal_mul_sectorRay t r γ σ hσ, subspaceResTot_of_notMem P q U hω]
          calc Real.exp (-(t * Real.cos γ) * r) * ‖P.subspaceResolvent q hω U f‖
              ≤ Real.exp (-((t₀ / 2) * Real.cos γ) * r) * (K_V * ‖f‖) :=
                mul_le_mul (Real.exp_le_exp.mpr (by
                  have hcr : 0 < Real.cos γ * r := mul_pos hcos hr0
                  nlinarith [ht.1, hcr]))
                  ((hbounds q U hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg _)
            _ = (K_V * ‖f‖) * Real.exp (-((t₀ / 2) * Real.cos γ) * r) := mul_comm _ _
        have h1 := ht_term (-γ) (by rw [abs_neg, abs_of_pos hγ0])
        simp only [Complex.ofReal_neg] at h1
        exact (norm_sub_le _ _).trans (by linarith [ht_term γ (abs_of_pos hγ0)]))
      ((integrableOn_exp_mul_Ioi (a := -((t₀ / 2) * Real.cos γ)) (by nlinarith) ρ₀).const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
          dsimp only [hankelRay]; fun_prop)
  have harc_cont : ContinuousOn (fun t : ℝ ↦
      ∫ φ in γ..(2 * Real.pi - γ), hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
        P.subspaceResTot q U w f) ρ₀ φ) (Set.Ioo (t₀ / 2) (2 * t₀)) := by
    have hγ_le : γ ≤ 2 * Real.pi - γ := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hγ_le]
    refine continuousOn_of_dominated
      (bound := fun _ : ℝ ↦ ρ₀ * Real.exp ((2 * t₀) * ρ₀) * (K_V * ‖f‖))
      (fun t _ ↦ by
        have hw : Continuous (arcPt ρ₀) := by fun_prop
        have h1_cont : Continuous (fun φ : ℝ ↦ Complex.I * arcPt ρ₀ φ) :=
          continuous_const.mul hw
        have hexp_cont : Continuous (fun φ : ℝ ↦ Complex.exp (-((t : ℂ) * arcPt ρ₀ φ))) :=
          Complex.continuous_exp.comp (continuous_const.mul hw).neg
        have hcont_arc : ContinuousOn (fun φ : ℝ ↦
            hankelArc (fun w ↦ Complex.exp (-((t : ℂ) * w)) •
              P.subspaceResTot q U w f) ρ₀ φ) (Set.Ioc γ (2 * Real.pi - γ)) :=
          h1_cont.continuousOn.smul
            (hexp_cont.continuousOn.smul
              ((P.continuousOn_subspaceResTot_apply_arc q U hρ₀ P.sectorAngle_lt_rayAngle
                (by linarith [Real.pi_pos]) f).mono Set.Ioc_subset_Icc_self))
        exact hcont_arc.aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        have hφ' : φ ∈ Set.Icc γ (2 * Real.pi - γ) := ⟨hφ.1.le, hφ.2⟩
        have hω : arcPt ρ₀ φ ∉ Complex.closedSector P.sectorAngle :=
          notMem_closedSector_of_arc P.sectorAngle_pos.le P.sectorAngle_lt_rayAngle
            (by linarith [Real.pi_pos]) hρ₀ hφ'
        have hθ : arcPt ρ₀ φ ∉ Complex.closedSector ((P.sectorAngle + γ) / 2) :=
          notMem_closedSector_of_arc (by linarith [P.sectorAngle_pos])
            (by linarith [P.sectorAngle_lt_rayAngle]) (by linarith [Real.pi_pos]) hρ₀ hφ'
        dsimp only [hankelArc]
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_arcPt hρ₀,
          subspaceResTot_of_notMem P q U hω]
        have ht_pos : 0 < t := lt_trans (by positivity) ht.1
        calc ρ₀ * (‖Complex.exp (-((t : ℂ) * arcPt ρ₀ φ))‖ * ‖P.subspaceResolvent q hω U f‖)
            ≤ ρ₀ * (Real.exp (t * ρ₀) * (K_V * ‖f‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (norm_exp_neg_ofReal_mul_arcPt ht_pos hρ₀)
                ((hbounds q U hθ hω).1 f) (norm_nonneg _) (Real.exp_nonneg _)) hρ₀.le
          _ ≤ ρ₀ * (Real.exp ((2 * t₀) * ρ₀) * (K_V * ‖f‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith [ht.2, hρ₀])) (by positivity)) hρ₀.le
          _ = ρ₀ * Real.exp ((2 * t₀) * ρ₀) * (K_V * ‖f‖) := by ring)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
          dsimp only [hankelArc]; fun_prop)
  exact (((hray_cont.add harc_cont).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).continuousWithinAt

theorem intervalIntegrable_exp_smul_subspaceSemigroup_pivot
    (P : ParabolicFormFamily Q V H G ν) (q : Q) (U : Submodule ℂ V) [CompleteSpace U]
    {τ : ℝ} (hτ : 0 < τ) (g : H) :
    IntervalIntegrable (fun s : ℝ ↦
      Real.exp (P.shiftConst * s) • P.subspaceSemigroup q U s (G.pivot g))
      volume 0 τ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  obtain ⟨_, _, C_HV, _, _, hCHV, hbounds⟩ := P.exists_uniform_subspaceSemigroup_bounds
  have hint_rpow : IntegrableOn (fun s : ℝ ↦
      (Real.exp (P.shiftConst * τ) * C_HV * ‖g‖) * s ^ (-(1 / 2 : ℝ)))
      (Set.Ioo 0 τ) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  refine hint_rpow.mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((P.continuousOn_subspaceSemigroup_apply q U (G.pivot g)).mono
        Set.Ioo_subset_Ioi_self)).aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with s (hs : s ∈ Set.Ioo 0 τ)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (P.shiftConst * s) * ‖P.subspaceSemigroup q U s (G.pivot g)‖
      ≤ Real.exp (P.shiftConst * τ) * (C_HV * s ^ (-(1 / 2 : ℝ)) * ‖g‖) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le P.shiftConst_pos.le))
          ((hbounds q U hs.1).2.2 g) (norm_nonneg _) (Real.exp_nonneg _)
    _ = (Real.exp (P.shiftConst * τ) * C_HV * ‖g‖) * s ^ (-(1 / 2 : ℝ)) := by ring

theorem subspaceSemigroup_eq_dunfordOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] {t : ℝ} (ht : 0 < t) (g : U) :
    have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
    P.subspaceSemigroup q U t (G.pivot (G.embed (g : V))) =
      (P.subspacePartOp q U).dunfordSemigroupOp P.rayAngle (t : ℂ) g := by
  dsimp only
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  refine (P.subspaceSemigroup_eq_dunford q U ht g).trans ?_
  rw [LinearPMap.dunfordSemigroupOp_def]
  exact congrFun (congrArg DFunLike.coe
    (LinearPMap.dunfordSemigroupOpAt_eq_of_pos (P.isSectorialOfAngle_subspacePartOp q U)
      P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two (inv_pos.mpr ht) zero_lt_one
      (Complex.ofReal_mem_openSector ht (by linarith [P.rayAngle_lt_pi_div_two])))) g

/-! ### $V$-level analytic semigroup $e^{t \mathbf{A}(\mathbf{q})}$ -/

/-- Shifted Dunford–Hankel semigroup $e^{-t L(\mathbf{q})} : V^* \to V$ on $V$ for $t > 0$
(and $0$ for $t \le 0$). -/
def semigroupV (P : ParabolicFormFamily Q V H G ν) (q : Q) (t : ℝ) : Antidual V →L[ℝ] V :=
  have := completeSpace_top (V := V)
  ((topEquiv (V := V)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (P.subspaceSemigroup q ⊤ t)

theorem semigroupV_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (t : ℝ) (f : Antidual V) :
    P.semigroupV q t f =
      have := completeSpace_top (V := V)
      (P.subspaceSemigroup q ⊤ t f : V) := by
  have := completeSpace_top (V := V)
  dsimp only [semigroupV]
  exact topEquiv_apply _

theorem exists_semigroupV_bounds (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_V C_H C_HV : ℝ, 0 < C_V ∧ 0 < C_H ∧ 0 < C_HV ∧
      ∀ (q : Q) {t : ℝ}, 0 < t →
        (∀ f : Antidual V, ‖P.semigroupV q t f‖ ≤ C_V * t⁻¹ * ‖f‖) ∧
        (∀ g : H, ‖G.embed (P.semigroupV q t (G.pivot g))‖ ≤ C_H * ‖g‖) ∧
        (∀ g : H, ‖P.semigroupV q t (G.pivot g)‖ ≤ C_HV * t ^ (-(1 / 2 : ℝ)) * ‖g‖) := by
  have := completeSpace_top (V := V)
  obtain ⟨C_V, C_H, C_HV, hCV, hCH, hCHV, hbounds⟩ := P.exists_uniform_subspaceSemigroup_bounds
  refine ⟨C_V, C_H, C_HV, hCV, hCH, hCHV, fun q t ht ↦ ?_⟩
  have hq := hbounds q ⊤ ht
  refine ⟨fun f ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [P.semigroupV_apply]; exact hq.1 f
  · rw [P.semigroupV_apply]; exact hq.2.1 g
  · rw [P.semigroupV_apply]; exact hq.2.2 g

theorem exists_semigroupV_param_lip (P : ParabolicFormFamily Q V H G ν) :
    ∃ L_V L_HV : ℝ, 0 < L_V ∧ 0 < L_HV ∧
      ∀ (q₁ q₂ : Q) {t : ℝ}, 0 < t →
        (∀ f : Antidual V, ‖P.semigroupV q₁ t f - P.semigroupV q₂ t f‖ ≤
          L_V * t⁻¹ * dist q₁ q₂ * ‖f‖) ∧
        (∀ g : H, ‖P.semigroupV q₁ t (G.pivot g) - P.semigroupV q₂ t (G.pivot g)‖ ≤
          L_HV * t ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ * ‖g‖) := by
  have := completeSpace_top (V := V)
  obtain ⟨L_V, L_HV, hLV, hLHV, hlip⟩ := P.exists_uniform_subspaceSemigroup_param_lip
  refine ⟨L_V, L_HV, hLV, hLHV, fun q₁ q₂ t ht ↦ ?_⟩
  have hq := hlip q₁ q₂ ⊤ ht
  refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
  · rw [P.semigroupV_apply, P.semigroupV_apply]; exact hq.1 f
  · rw [P.semigroupV_apply, P.semigroupV_apply]; exact hq.2 g

private def pivotCLM (G : GelfandTriple V H) : H →L[ℝ] Antidual V :=
  LinearMap.mkContinuous
    { toFun := G.pivot
      map_add' := fun g₁ g₂ ↦ by ext ψ; simp [inner_add_right]
      map_smul' := fun r g ↦ by
        ext ψ
        rw [RingHom.id_apply, GelfandTriple.pivot_apply, ← Complex.coe_smul, inner_smul_right]
        exact Complex.real_smul }
    ‖G.embed‖
    (fun g ↦ G.norm_pivot_le g)

/-- Unshifted analytic semigroup $e^{t \mathbf{A}(\mathbf{q})} : V \to V$ for $t \ge 0$, equal
to $\mathrm{id}_V$ at $t = 0$ and $e^{\kappa t} S_\kappa(\mathbf{q}, t) \iota^* \iota$ for
$t > 0$. -/
def semigroupVOp (P : ParabolicFormFamily Q V H G ν) (q : Q) (t : ℝ) : V →L[ℝ] V :=
  by classical
  exact if 0 < t then
    Real.exp (P.shiftConst * t) •
      (P.semigroupV q t).comp ((pivotCLM G).comp (G.embed.restrictScalars ℝ))
  else ContinuousLinearMap.id ℝ V

theorem semigroupVOp_zero (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    P.semigroupVOp q 0 = ContinuousLinearMap.id ℝ V := by
  classical
  have h : P.semigroupVOp q 0 = ContinuousLinearMap.id ℝ V := by
    dsimp only [semigroupVOp]
    exact ite_eq_right (lt_irrefl 0)
  exact h

theorem semigroupVOp_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q) {t : ℝ} (ht : 0 < t)
    (v : V) :
    P.semigroupVOp q t v =
      Real.exp (P.shiftConst * t) • P.semigroupV q t (G.pivot (G.embed v)) := by
  classical
  have h : P.semigroupVOp q t v =
      Real.exp (P.shiftConst * t) • P.semigroupV q t (G.pivot (G.embed v)) := by
    dsimp only [semigroupVOp]
    rw [ite_eq_left ht]
    rfl
  exact h

theorem continuous_semigroupVOp_apply_of_pos (P : ParabolicFormFamily Q V H G ν)
    {t : ℝ} (ht : 0 < t) (v : V) :
    Continuous (fun q : Q ↦ P.semigroupVOp q t v) := by
  obtain ⟨L_V, _, hLV, _, hlip⟩ := P.exists_semigroupV_param_lip
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  set M : ℝ := Real.exp (P.shiftConst * t) * L_V * t⁻¹ * ‖G.pivot (G.embed v)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨ε / M, div_pos hε hM, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, P.semigroupVOp_of_pos q ht, P.semigroupVOp_of_pos q₀ ht, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (P.shiftConst * t) *
        ‖P.semigroupV q t (G.pivot (G.embed v)) - P.semigroupV q₀ t (G.pivot (G.embed v))‖
      ≤ Real.exp (P.shiftConst * t) * (L_V * t⁻¹ * dist q q₀ * ‖G.pivot (G.embed v)‖) :=
        mul_le_mul_of_nonneg_left ((hlip q q₀ ht).1 _) (Real.exp_nonneg _)
    _ ≤ M * dist q q₀ := by
        dsimp only [M]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hq hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end ParabolicFormFamily

end Papers.arxiv_2304_12327
