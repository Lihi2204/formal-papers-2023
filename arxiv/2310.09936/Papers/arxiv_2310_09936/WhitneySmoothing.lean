module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Whitney $C^\infty$ Diffeomorphism Approximation on $\mathbb{R}^n$

This module formalizes the Whitney smoothing theorem for $C^1$ diffeomorphisms on $\mathbb{R}^n$
used in Section 5 of Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological
equivalence involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using only
standard Lean axioms.

## Main results

* `Papers.arxiv_2310_09936.exists_smooth_diffeo_approx`: every $C^1$ diffeomorphism
  $F : \mathbb{R}^n \to \mathbb{R}^n$ (with $C^1$ global two-sided inverse $F^{-1}$) admits a
  $C^\infty$ diffeomorphism $g : \mathbb{R}^n \to \mathbb{R}^n$ with $C^\infty$ global inverse
  $g^{-1}$ such that $\|g(x) - F(x)\| \le \frac{1}{2}$ and $\|g^{-1}(y) - F^{-1}(y)\| \le
  \frac{1}{2}$ everywhere on $\mathbb{R}^n$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Coordinatewise Radial Mollification of $C^1$ Maps -/

private noncomputable def mollifyVec {n : ℕ} (δ : ℝ) (F : Vec n → Vec n) (x : Vec n) : Vec n :=
  ∑ i : Fin n,
    radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i) x •
      EuclideanSpace.basisFun (Fin n) ℝ i

private lemma vec_eq_sum_basis {n : ℕ} (v : Vec n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.basisFun (Fin n) ℝ i :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm

private lemma norm_basisFun_le_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ ≤ 1 := by
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i]

private lemma norm_proj_le_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.proj i : Vec n →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa only [one_mul, PiLp.proj_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma contDiff_mollifyVec {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec n}
    (hF : Continuous F) : ContDiff ℝ ∞ (mollifyVec δ F) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hcoord : Continuous (fun z : Vec n ↦ F z i) :=
    (EuclideanSpace.proj i).continuous.comp hF
  have hmol : ContDiff ℝ (⊤ : ℕ∞)
      (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i)) :=
    contDiff_radialMollification hδ
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      contDiff_normalizedRadialBump hcoord.locallyIntegrable
  exact hmol.smul contDiff_const

private lemma hasFDerivAt_radialMollification_of_contDiff {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Vec n → ℝ} (hu : ContDiff ℝ 1 u) (x₀ : Vec n) :
    HasFDerivAt (radialMollification (E := Vec n) normalizedRadialBump δ u)
      (∫ y : Vec n, rescaledMollifier normalizedRadialBump δ y • fderiv ℝ u (x₀ - y)) x₀ := by
  set ρδ : Vec n → ℝ := rescaledMollifier normalizedRadialBump δ
  have hρδ_cont : Continuous ρδ :=
    (contDiff_rescaledMollifier δ
      (contDiff_normalizedRadialBump (E := Vec n) (n := 0))).continuous
  have hρδ_int : Integrable ρδ volume :=
    integrable_rescaledMollifier hδ integrable_normalizedRadialBump
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall x₀ (1 + δ)).exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max M₀ 0
  let Φ : Vec n → Vec n → ℝ := fun x y ↦ u (x - y) * ρδ y
  let Φ' : Vec n → Vec n → Vec n →L[ℝ] ℝ := fun x y ↦ ρδ y • fderiv ℝ u (x - y)
  have hΦ_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (Φ x) volume :=
    Eventually.of_forall fun x ↦
      ((hu.continuous.comp (continuous_const.sub continuous_id)).mul hρδ_cont).aestronglyMeasurable
  have hΦ_int : Integrable (Φ x₀) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (contDiff_normalizedRadialBump (n := 0)).continuous
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hu.continuous.locallyIntegrable x₀
  have hΦ'_meas : AEStronglyMeasurable (Φ' x₀) volume :=
    (hρδ_cont.smul (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ x ∈ ball x₀ 1, ‖Φ' x y‖ ≤ ρδ y * M := by
    filter_upwards with y x hx
    have hρδ_nn : 0 ≤ ρδ y := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y
    rw [norm_smul, Real.norm_of_nonneg hρδ_nn, mul_comm]
    by_cases hy : δ ≤ ‖y‖
    · have h0 : ρδ y = 0 := rescaledMollifier_eq_zero_of_le_norm hδ
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy
      rw [h0, mul_zero, zero_mul]
    · push Not at hy
      refine (mul_le_mul_of_nonneg_right ((hM₀ (x - y) ?_).trans (le_max_left M₀ 0))
        hρδ_nn).trans_eq (mul_comm _ _)
      rw [mem_closedBall, dist_eq_norm, sub_right_comm x y x₀]
      have hx1 : ‖x - x₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx
      exact (norm_sub_le (x - x₀) y).trans (add_le_add hx1.le hy.le)
  have hderiv : ∀ᵐ y ∂volume, ∀ x ∈ ball x₀ 1, HasFDerivAt (fun x ↦ Φ x y) (Φ' x y) x := by
    filter_upwards with y x _
    have h1 : HasFDerivAt (fun z ↦ u (z - y)) (fderiv ℝ u (x - y)) x := by
      have hc := (hu.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
      rwa [ContinuousLinearMap.comp_id] at hc
    exact h1.mul_const (ρδ y)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    hΦ_meas hΦ_int hΦ'_meas hbound (hρδ_int.mul_const M) hderiv
  rw [radialMollification_def]
  exact hres

private lemma norm_fderiv_radialMollification_sub_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (_hε : 0 ≤ ε) {u : Vec n → ℝ} (hu : ContDiff ℝ 1 u) (x : Vec n)
    (hclose : ∀ z ∈ closedBall x δ, ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ ε) :
    ‖fderiv ℝ (radialMollification (E := Vec n) normalizedRadialBump δ u) x - fderiv ℝ u x‖ ≤
      ε := by
  set ρδ : Vec n → ℝ := rescaledMollifier normalizedRadialBump δ
  have hρδ_nn : ∀ y, 0 ≤ ρδ y := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg
  have hρδ_int : Integrable ρδ volume :=
    integrable_rescaledMollifier hδ integrable_normalizedRadialBump
  have hρδ_mass : ∫ y : Vec n, ρδ y = 1 :=
    (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump
  have hρδ_cont : Continuous ρδ :=
    (contDiff_rescaledMollifier δ
      (contDiff_normalizedRadialBump (E := Vec n) (n := 0))).continuous
  have h_int1 : Integrable (fun y : Vec n ↦ ρδ y • fderiv ℝ u (x - y)) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      (hρδ_cont.smul ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun y hy ↦ ?_)
    by_contra hy_out
    have hgt : δ ≤ ‖y‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hy_out
      exact hy_out.le
    have h0 : ρδ y = 0 := rescaledMollifier_eq_zero_of_le_norm hδ
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hgt
    exact hy (by dsimp only; rw [h0, zero_smul])
  rw [(hasFDerivAt_radialMollification_of_contDiff hδ hu x).fderiv,
    ← show ∫ y : Vec n, ρδ y • fderiv ℝ u x = fderiv ℝ u x by
      rw [integral_smul_const, hρδ_mass, one_smul],
    ← integral_sub h_int1 (hρδ_int.smul_const (fderiv ℝ u x)),
    show (∫ y : Vec n, (ρδ y • fderiv ℝ u (x - y) - ρδ y • fderiv ℝ u x)) =
      ∫ y : Vec n, ρδ y • (fderiv ℝ u (x - y) - fderiv ℝ u x) from
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; exact (smul_sub _ _ _).symm)]
  have h_le : ‖∫ y : Vec n, ρδ y • (fderiv ℝ u (x - y) - fderiv ℝ u x)‖ ≤
      ∫ y : Vec n, ρδ y * ε := by
    refine norm_integral_le_of_norm_le (hρδ_int.mul_const ε) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρδ_nn y)]
    by_cases hy : δ ≤ ‖y‖
    · have h0 : ρδ y = 0 := rescaledMollifier_eq_zero_of_le_norm hδ
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy
      rw [h0, zero_mul, zero_mul]
    · push Not at hy
      exact mul_le_mul_of_nonneg_left
        (hclose (x - y) (by simpa only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
          norm_neg] using hy.le))
        (hρδ_nn y)
  exact h_le.trans_eq (by rw [integral_mul_const, hρδ_mass, one_mul])

private lemma abs_radialMollification_sub_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (_hε : 0 ≤ ε)
    {u : Vec n → ℝ} (hu : Continuous u) (x : Vec n)
    (hclose : ∀ z ∈ closedBall x δ, |u z - u x| ≤ ε) :
    |radialMollification (E := Vec n) normalizedRadialBump δ u x - u x| ≤ ε := by
  set ρδ : Vec n → ℝ := rescaledMollifier normalizedRadialBump δ
  have hρδ_nn : ∀ y, 0 ≤ ρδ y := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg
  have hρδ_int : Integrable ρδ volume :=
    integrable_rescaledMollifier hδ integrable_normalizedRadialBump
  have hρδ_mass : ∫ y : Vec n, ρδ y = 1 :=
    (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump
  have h_int1 : Integrable (fun y : Vec n ↦ u (x - y) * ρδ y) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (contDiff_normalizedRadialBump (n := 0)).continuous
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hu.locallyIntegrable x
  rw [radialMollification_apply,
    ← show ∫ y : Vec n, u x * ρδ y = u x by rw [integral_const_mul, hρδ_mass, mul_one],
    ← integral_sub h_int1 (hρδ_int.const_mul (u x)),
    show (∫ y : Vec n, (u (x - y) * ρδ y - u x * ρδ y)) =
      ∫ y : Vec n, (u (x - y) - u x) * ρδ y from
      integral_congr_ae (Eventually.of_forall fun y ↦ (sub_mul _ _ _).symm),
    ← Real.norm_eq_abs]
  have h_le : ‖∫ y : Vec n, (u (x - y) - u x) * ρδ y‖ ≤ ∫ y : Vec n, ε * ρδ y := by
    refine norm_integral_le_of_norm_le (hρδ_int.const_mul ε) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hρδ_nn y)]
    by_cases hy : δ ≤ ‖y‖
    · have h0 : ρδ y = 0 := rescaledMollifier_eq_zero_of_le_norm hδ
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy
      rw [h0, mul_zero, mul_zero]
    · push Not at hy
      exact mul_le_mul_of_nonneg_right
        (hclose (x - y) (by simpa only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
          norm_neg] using hy.le))
        (hρδ_nn y)
  exact h_le.trans_eq (by rw [integral_const_mul, hρδ_mass, mul_one])

private lemma fderiv_mollifyVec_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec n}
    (hF : ContDiff ℝ 1 F) (x : Vec n) :
    fderiv ℝ (mollifyVec δ F) x = ∑ i : Fin n,
      (fderiv ℝ (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i))
        x).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff : ∀ i : Fin n, HasFDerivAt
      (fun y : Vec n ↦ radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i) y •
        b i)
      ((fderiv ℝ (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i))
        x).smulRight (b i)) x := fun i ↦ by
    have hcoord : ContDiff ℝ 1 (fun z : Vec n ↦ F z i) := by
      simpa only [Function.comp_def, PiLp.proj_apply] using (EuclideanSpace.proj i).contDiff.comp hF
    have hmol : ContDiff ℝ 1
        (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i)) :=
      (contDiff_radialMollification (n := (⊤ : ℕ∞)) hδ
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        contDiff_normalizedRadialBump hcoord.continuous.locallyIntegrable).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact (hmol.differentiable one_ne_zero x).hasFDerivAt.smul_const (b i)
  exact (HasFDerivAt.fun_sum fun i _ ↦ hdiff i).fderiv

private lemma fderiv_vec_eq_sum {n : ℕ} {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F) (x : Vec n) :
    fderiv ℝ F x = ∑ i : Fin n,
      (fderiv ℝ (fun z ↦ F z i) x).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hF_eq : F = fun y ↦ ∑ i : Fin n, F y i • b i := funext fun y ↦ vec_eq_sum_basis (F y)
  have hcoord : ∀ i : Fin n, ContDiff ℝ 1 (fun z : Vec n ↦ F z i) := fun i ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using (EuclideanSpace.proj i).contDiff.comp hF
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, F y i • b i)
      (∑ i : Fin n, (fderiv ℝ (fun z ↦ F z i) x).smulRight (b i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((hcoord i).differentiable one_ne_zero x).hasFDerivAt.smul_const (b i)
  rw [← hF_eq] at hsum
  exact hsum.fderiv

private lemma mollifyVec_norm_sub_le_of_coord {n : ℕ} {δ ε ε' : ℝ} (hε' : 0 ≤ ε')
    (hn_le : (n : ℝ) * ε' ≤ ε) {F : Vec n → Vec n} {x : Vec n}
    (hcoord : ∀ i : Fin n,
      |radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i) x - F x i| ≤ ε') :
    ‖mollifyVec δ F x - F x‖ ≤ ε := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff_eq : mollifyVec δ F x - F x = ∑ i : Fin n,
      (radialMollification (E :=
        Vec n) normalizedRadialBump δ (fun z ↦ F z i) x - F x i) • b i := by
    conv_lhs => rw [mollifyVec, vec_eq_sum_basis (F x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    exact (sub_smul _ _ _).symm
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε') fun i _ ↦ ?_).trans ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hcoord i) (norm_basisFun_le_one i) (norm_nonneg _) hε').trans_eq (mul_one _)
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hn_le

private lemma fderiv_mollifyVec_norm_sub_le_of_coord {n : ℕ} {δ ε ε' : ℝ} (hδ : 0 < δ)
    (hε' : 0 ≤ ε') (hn_le : (n : ℝ) * ε' ≤ ε) {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F)
    {x : Vec n}
    (hcoord : ∀ i : Fin n,
      ‖fderiv ℝ (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i)) x -
        fderiv ℝ (fun z ↦ F z i) x‖ ≤ ε') :
    ‖fderiv ℝ (mollifyVec δ F) x - fderiv ℝ F x‖ ≤ ε := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff_eq : fderiv ℝ (mollifyVec δ F) x - fderiv ℝ F x = ∑ i : Fin n,
      (fderiv ℝ (radialMollification (E := Vec n) normalizedRadialBump δ (fun z ↦ F z i)) x -
        fderiv ℝ (fun z ↦ F z i) x).smulRight (b i) := by
    rw [fderiv_mollifyVec_eq hδ hF x, fderiv_vec_eq_sum hF x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [b, sub_apply, ContinuousLinearMap.smulRight_apply, sub_smul]
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε') fun i _ ↦ ?_).trans ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul (hcoord i) (norm_basisFun_le_one i) (norm_nonneg _) hε').trans_eq (mul_one _)
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hn_le

private lemma exists_mollifyVec_approx_on_closedBall {n : ℕ} {F : Vec n → Vec n}
    (hF : ContDiff ℝ 1 F) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closedBall (0 : Vec n) R,
      ‖mollifyVec δ F x - F x‖ ≤ ε ∧ ‖fderiv ℝ (mollifyVec δ F) x - fderiv ℝ F x‖ ≤ ε := by
  let K : Set (Vec n) := closedBall 0 (max R 0 + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (max R 0 + 1)
  let ε' : ℝ := ε / (n + 1 : ℝ)
  have hn1 : (0 : ℝ) < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
  have hε' : 0 < ε' := div_pos hε hn1
  obtain ⟨δ₁, hδ₁, hmod₁⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hF.continuous.continuousOn) ε' hε'
  obtain ⟨δ₂, hδ₂, hmod₂⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (hF.continuous_fderiv one_ne_zero).continuousOn) ε' hε'
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ hδ₂)
  have hn_le : (n : ℝ) * ε' ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε'.le).trans_eq
      (mul_div_cancel₀ ε hn1.ne')
  have hmem_K : ∀ {x z : Vec n}, x ∈ closedBall (0 : Vec n) R → z ∈ closedBall x δ →
      x ∈ K ∧ z ∈ K := by
    intro x z hx hz
    rw [mem_closedBall, dist_zero_right] at hx
    have hzx : dist z x ≤ δ := by simpa only [mem_closedBall] using hz
    refine ⟨by rw [mem_closedBall, dist_zero_right]
               exact hx.trans ((le_max_left R 0).trans (le_add_of_nonneg_right zero_le_one)), ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hzx_tri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      have h := norm_add_le (z - x) x
      rwa [sub_add_cancel] at h
    calc ‖z‖ ≤ ‖z - x‖ + ‖x‖ := hzx_tri
      _ ≤ δ + R := add_le_add hzx hx
      _ ≤ 1 + max R 0 := add_le_add (min_le_left _ _) (le_max_left R 0)
      _ = max R 0 + 1 := add_comm _ _
  refine ⟨δ, hδ, fun x hx ↦ ⟨mollifyVec_norm_sub_le_of_coord hε'.le hn_le fun i ↦ ?_,
      fderiv_mollifyVec_norm_sub_le_of_coord hδ hε'.le hn_le hF fun i ↦ ?_⟩⟩
  · refine abs_radialMollification_sub_le hδ hε'.le
      (by
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj i).continuous.comp hF.continuous) x fun z hz ↦ ?_
    obtain ⟨hxK, hzK⟩ := hmem_K hx hz
    have hzx1 : dist z x ≤ δ₁ :=
      (by simpa only [mem_closedBall] using hz : dist z x ≤ δ).trans
        ((min_le_right _ _).trans (min_le_left _ _))
    have hsub : |F z i - F x i| = ‖(F z - F x) i‖ := by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
    rw [hsub]
    exact (PiLp.norm_apply_le (F z - F x) i).trans (hmod₁ z hzK x hxK hzx1)
  · refine norm_fderiv_radialMollification_sub_le hδ hε'.le
      (by
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj i).contDiff.comp hF) x fun z hz ↦ ?_
    obtain ⟨hxK, hzK⟩ := hmem_K hx hz
    have hzx2 : dist z x ≤ δ₂ :=
      (by simpa only [mem_closedBall] using hz : dist z x ≤ δ).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    have hfd_eq : ∀ y : Vec n,
        fderiv ℝ (fun w ↦ F w i) y = (EuclideanSpace.proj i).comp (fderiv ℝ F y) := fun y ↦ by
      have hc := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).hasFDerivAt.comp y
        (hF.differentiable one_ne_zero y).hasFDerivAt
      have hc' : HasFDerivAt (fun w ↦ F w i) ((EuclideanSpace.proj i).comp (fderiv ℝ F y)) y := by
        simpa only [Function.comp_def, PiLp.proj_apply] using hc
      exact hc'.fderiv
    rw [hfd_eq z, hfd_eq x, ← ContinuousLinearMap.comp_sub]
    have hfd_le : ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ ε' := by
      simpa only [dist_eq_norm] using hmod₂ z hzK x hxK hzx2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_proj_le_one i) hfd_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))

/-! ### 2. Elementary Smooth Radial Partition of Unity on $\mathbb{R}^n$ -/

private noncomputable def bump1D (t : ℝ) : ℝ :=
  expNegInvGlue ((3 / 4 : ℝ) ^ 2 - t ^ 2)

private lemma contDiff_bump1D : ContDiff ℝ ∞ bump1D :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  expNegInvGlue.nonneg _

private lemma bump1D_eq_zero_of_le_abs {t : ℝ} (ht : 3 / 4 ≤ |t|) : bump1D t = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact sq_le_sq' ((neg_nonpos.mpr (abs_nonneg t)).trans (by norm_num)) ht
  exact sub_nonpos.mpr hsq

private lemma bump1D_pos_of_abs_lt {t : ℝ} (ht : |t| < 3 / 4) : 0 < bump1D t := by
  refine expNegInvGlue.pos_of_pos ?_
  have hsq : t ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs t]
    exact sq_lt_sq' ((by norm_num : -(3 / 4 : ℝ) < 0).trans_le (abs_nonneg t)) ht
  exact sub_pos.mpr hsq

private noncomputable def bumpSum1D (s : ℝ) : ℝ :=
  ∑ᶠ k : ℤ, bump1D (s - k)

private noncomputable def radialWeight1D (k : ℤ) (s : ℝ) : ℝ :=
  bump1D (s - k) / bumpSum1D s

private noncomputable def shellCutoffIndex {n : ℕ} (x₀ : Vec n) : ℤ :=
  ⌈(‖x₀‖ + 1) ^ 2 + 1⌉

private noncomputable def shellCompactBall (n : ℕ) (k : ℤ) : Set (Vec n) :=
  closedBall (0 : Vec n) (Real.sqrt (max ((k : ℝ) + 1) 0) + 1)

private lemma mem_shellCompactBall_of_sq_mem_Ioo {n : ℕ} {k : ℤ} {x : Vec n}
    (hx : ‖x‖ ^ 2 ∈ Ioo ((k : ℝ) - 1) (k + 1)) : x ∈ shellCompactBall n k := by
  rw [shellCompactBall, mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ max ((k : ℝ) + 1) 0 := hx.2.le.trans (le_max_left _ _)
  have hnorm : ‖x‖ ≤ Real.sqrt (max ((k : ℝ) + 1) 0) :=
    (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact hnorm.trans (le_add_of_nonneg_right zero_le_one)

private lemma mem_Icc_of_bump1D_ne_zero {a b s : ℝ} {k : ℤ} (ha : a ≤ s) (hb : s ≤ b)
    (hk : bump1D (s - k) ≠ 0) : k ∈ Finset.Icc ⌊a - 1⌋ ⌈b + 1⌉ := by
  rw [Finset.mem_Icc]
  have habs : |s - k| < 3 / 4 := by
    by_contra hge
    exact hk (bump1D_eq_zero_of_le_abs (not_lt.mp hge))
  have hk1 : (⌊a - 1⌋ : ℝ) ≤ (k : ℝ) := by
    linarith [Int.floor_le (a - 1), (abs_lt.mp habs).2]
  have hk_lt : (k : ℝ) < s + 3 / 4 := by
    have h := neg_lt.mp (abs_lt.mp habs).1
    rw [neg_sub] at h
    exact sub_lt_iff_lt_add'.mp h
  have hk2 : (k : ℝ) ≤ (⌈b + 1⌉ : ℝ) :=
    (hk_lt.trans (add_lt_add_of_le_of_lt hb (by norm_num))).le.trans (Int.le_ceil (b + 1))
  exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩

private lemma bumpSum1D_eq_sum_on_Icc {a b s : ℝ} (hs : s ∈ Icc a b) :
    bumpSum1D s = ∑ k ∈ Finset.Icc ⌊a - 1⌋ ⌈b + 1⌉, bump1D (s - k) :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦ by
    rw [Finset.mem_coe]
    exact mem_Icc_of_bump1D_ne_zero hs.1 hs.2 (Function.mem_support.mp hk)

private lemma bumpSum1D_pos (s : ℝ) : 0 < bumpSum1D s := by
  let k₀ : ℤ := ⌊s + 1 / 2⌋
  have hk₀_abs : |s - k₀| < 3 / 4 := by
    rw [abs_lt]
    have hlow : -(1 / 2 : ℝ) ≤ s - k₀ := by
      rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add]
      exact Int.floor_le (s + 1 / 2)
    have hhigh : s - k₀ < 1 / 2 := by
      have hlt := Int.lt_floor_add_one (s + 1 / 2)
      dsimp [k₀]
      linarith
    exact ⟨(by norm_num : -(3 / 4 : ℝ) < -(1 / 2)).trans_le hlow, hhigh.trans (by norm_num)⟩
  have hpos : 0 < bump1D (s - k₀) := bump1D_pos_of_abs_lt hk₀_abs
  have hsum : bumpSum1D s = ∑ k ∈ Finset.Icc ⌊s - 1⌋ ⌈s + 1⌉, bump1D (s - k) :=
    bumpSum1D_eq_sum_on_Icc (left_mem_Icc.mpr le_rfl)
  have hk₀_mem : k₀ ∈ Finset.Icc ⌊s - 1⌋ ⌈s + 1⌉ :=
    mem_Icc_of_bump1D_ne_zero le_rfl le_rfl hpos.ne'
  rw [hsum]
  exact hpos.trans_le
    (Finset.single_le_sum (f := fun k : ℤ ↦ bump1D (s - k))
      (fun k _ ↦ bump1D_nonneg (s - k)) hk₀_mem)

private lemma contDiff_bumpSum1D : ContDiff ℝ ∞ bumpSum1D := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  have hev : bumpSum1D =ᶠ[𝓝 s₀]
      fun s ↦ ∑ k ∈ Finset.Icc ⌊s₀ - 2⌋ ⌈s₀ + 2⌉, bump1D (s - k) := by
    filter_upwards [Ioo_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs
    have h := bumpSum1D_eq_sum_on_Icc (a := s₀ - 1) (b := s₀ + 1) ⟨hs.1.le, hs.2.le⟩
    rwa [show s₀ - 1 - 1 = s₀ - 2 by ring, show s₀ + 1 + 1 = s₀ + 2 by ring] at h
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (ContDiff.sum (s := Finset.Icc ⌊s₀ - 2⌋ ⌈s₀ + 2⌉) fun k _ ↦
    (contDiff_bump1D.comp (contDiff_id.sub (contDiff_const (c := (k : ℝ)))) :
      ContDiff ℝ ∞ fun s : ℝ ↦ bump1D (s - k))).contDiffAt

private lemma contDiff_vec_norm_sq {n : ℕ} :
    ContDiff ℝ ∞ (fun x : Vec n ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : Vec n ↦ ‖x‖ ^ 2) = fun x : Vec n ↦ ∑ i : Fin n, (x i) ^ 2 :=
    funext fun x ↦ EuclideanSpace.real_norm_sq_eq x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.pow 2 :
        ContDiff ℝ ∞ fun x : Vec n ↦ (EuclideanSpace.proj i x) ^ 2)

private lemma contDiff_radialPOU {n : ℕ} (k : ℤ) :
    ContDiff ℝ ∞ (fun x : Vec n ↦ radialWeight1D k (‖x‖ ^ 2)) :=
  ((contDiff_bump1D.comp (contDiff_id.sub (contDiff_const (c := (k : ℝ))))).div
    contDiff_bumpSum1D fun s ↦ (bumpSum1D_pos s).ne').comp contDiff_vec_norm_sq

private lemma radialWeight1D_nonneg (k : ℤ) (s : ℝ) : 0 ≤ radialWeight1D k s :=
  div_nonneg (bump1D_nonneg _) (bumpSum1D_pos s).le

private lemma radialPOU_zero_of_not_mem_Ioo {n : ℕ} {k : ℤ} {x : Vec n}
    (hx : ‖x‖ ^ 2 ∉ Ioo ((k : ℝ) - 1) (k + 1)) :
    radialWeight1D k (‖x‖ ^ 2) = 0 ∧
      fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x = 0 := by
  have hdist : 1 ≤ |‖x‖ ^ 2 - k| := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr (hle.trans (sub_le_self _ zero_le_one)))]
      exact le_neg.mpr (sub_le_iff_le_add.mpr (hle.trans_eq (sub_eq_neg_add _ _)))
    · rw [abs_of_nonneg (sub_nonneg.mpr ((le_add_of_nonneg_right zero_le_one).trans hge))]
      exact le_sub_iff_add_le'.mpr hge
  have hzero : radialWeight1D k (‖x‖ ^ 2) = 0 := by
    rw [radialWeight1D, bump1D_eq_zero_of_le_abs ((by norm_num : (3 / 4 : ℝ) ≤ 1).trans hdist),
      zero_div]
  have hopen : IsOpen {y : Vec n | |‖y‖ ^ 2 - ‖x‖ ^ 2| < 1 / 4} :=
    isOpen_lt ((continuous_norm.pow 2).sub continuous_const).abs continuous_const
  have hev : (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds (by simp : |‖x‖ ^ 2 - ‖x‖ ^ 2| < 1 / 4)] with y hy
    have hyk : 3 / 4 ≤ |‖y‖ ^ 2 - k| := by
      have htri : |‖x‖ ^ 2 - (k : ℝ)| ≤ |‖x‖ ^ 2 - ‖y‖ ^ 2| + |‖y‖ ^ 2 - (k : ℝ)| :=
        sub_add_sub_cancel (‖x‖ ^ 2) (‖y‖ ^ 2) (k : ℝ) ▸
          abs_add_le (‖x‖ ^ 2 - ‖y‖ ^ 2) (‖y‖ ^ 2 - (k : ℝ))
      rw [abs_sub_comm (‖x‖ ^ 2) (‖y‖ ^ 2)] at htri
      have h1 : 1 - 1 / 4 ≤ |‖y‖ ^ 2 - (k : ℝ)| :=
        sub_le_iff_le_add'.mpr (hdist.trans (htri.trans (add_le_add hy.le le_rfl)))
      exact (by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).trans_le h1
    rw [Pi.zero_apply, radialWeight1D, bump1D_eq_zero_of_le_abs hyk, zero_div]
  refine ⟨hzero, ?_⟩
  rw [hev.fderiv_eq]
  exact fderiv_const_apply 0

private lemma mem_Icc_shellCutoff_of_sq_mem_Ioo {n : ℕ} {x₀ x : Vec n} (hx : x ∈ ball x₀ 1)
    {k : ℤ} (hk : ‖x‖ ^ 2 ∈ Ioo ((k : ℝ) - 1) (k + 1)) :
    k ∈ Finset.Icc 0 (shellCutoffIndex x₀) := by
  rw [Finset.mem_Icc]
  have hx1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have hd : ‖x - x₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx
    have hxx₀ : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      have h := norm_add_le (x - x₀) x₀
      rwa [sub_add_cancel] at h
    exact hxx₀.trans ((add_le_add hd.le le_rfl).trans_eq (add_comm _ _))
  have hsq_le : ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 :=
    sq_le_sq' ((neg_nonpos.mpr (add_nonneg (norm_nonneg x₀) zero_le_one)).trans (norm_nonneg x))
      hx1
  have hk_low : 0 ≤ k := by
    have hk1r : (-1 : ℝ) < (k : ℝ) :=
      neg_lt_iff_pos_add'.mpr (add_comm (1 : ℝ) k ▸ (sq_nonneg ‖x‖).trans_lt hk.2)
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk1r
    omega
  have hk_high : k ≤ shellCutoffIndex x₀ := by
    have hceil : (‖x₀‖ + 1) ^ 2 + 1 ≤ (shellCutoffIndex x₀ : ℝ) := Int.le_ceil _
    have hkr : (k : ℝ) < (shellCutoffIndex x₀ : ℝ) :=
      (sub_lt_iff_lt_add.mp hk.1).trans_le ((add_le_add hsq_le le_rfl).trans hceil)
    have hkz : k < shellCutoffIndex x₀ := by exact_mod_cast hkr
    exact hkz.le
  exact ⟨hk_low, hk_high⟩

private lemma finsum_radialPOU_smul_eq_sum_on_ball {n : ℕ} {F : Type*} [AddCommGroup F]
    [Module ℝ F] (v : ℤ → Vec n → F) {x₀ x : Vec n} (hx : x ∈ ball x₀ 1) :
    ∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • v k x =
      ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), radialWeight1D k (‖x‖ ^ 2) • v k x := by
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.mem_coe]
  by_contra hnot
  have h0 : radialWeight1D k (‖x‖ ^ 2) = 0 :=
    (radialPOU_zero_of_not_mem_Ioo fun hioo ↦
      hnot (mem_Icc_shellCutoff_of_sq_mem_Ioo hx hioo)).1
  rw [Function.mem_support, h0, zero_smul] at hk
  exact hk rfl

private lemma sum_radialPOU_eq_one_on_ball {n : ℕ} {x₀ x : Vec n} (hx : x ∈ ball x₀ 1) :
    ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), radialWeight1D k (‖x‖ ^ 2) = 1 := by
  have hsum_num : ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), bump1D (‖x‖ ^ 2 - k) =
      bumpSum1D (‖x‖ ^ 2) := by
    rw [bumpSum1D]
    symm
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.mem_coe]
    refine mem_Icc_shellCutoff_of_sq_mem_Ioo hx ?_
    have habs : |‖x‖ ^ 2 - k| < 3 / 4 := by
      by_contra hge
      exact Function.mem_support.mp hk (bump1D_eq_zero_of_le_abs (not_lt.mp hge))
    have hlo : (k : ℝ) - 1 < ‖x‖ ^ 2 := by
      have h := neg_lt.mp (abs_lt.mp habs).1
      rw [neg_sub] at h
      exact sub_lt_comm.mp (h.trans (by norm_num : (3 / 4 : ℝ) < 1))
    have hhi : ‖x‖ ^ 2 < (k : ℝ) + 1 :=
      sub_lt_iff_lt_add'.mp ((abs_lt.mp habs).2.trans (by norm_num))
    exact ⟨hlo, hhi⟩
  simp only [radialWeight1D, ← Finset.sum_div, hsum_num]
  exact div_self (bumpSum1D_pos (‖x‖ ^ 2)).ne'

private lemma sum_fderiv_radialPOU_eq_zero {n : ℕ} (x₀ : Vec n) :
    ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀),
      fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x₀ = 0 := by
  have hev : (fun y : Vec n ↦
      ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), radialWeight1D k (‖y‖ ^ 2)) =ᶠ[𝓝 x₀]
      fun _ ↦ 1 := by
    filter_upwards [ball_mem_nhds x₀ one_pos] with y hy
    exact sum_radialPOU_eq_one_on_ball hy
  have hfd0 : fderiv ℝ (fun y : Vec n ↦
      ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), radialWeight1D k (‖y‖ ^ 2)) x₀ = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply 1
  have hsum : fderiv ℝ (fun y : Vec n ↦
      ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀), radialWeight1D k (‖y‖ ^ 2)) x₀ =
      ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀),
        fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x₀ :=
    fderiv_fun_sum fun k _ ↦ ((contDiff_radialPOU k).differentiable infty_ne_zero x₀)
  rw [← hsum, hfd0]

private lemma exists_active_shell_index {n : ℕ} (x : Vec n) :
    ∃ k₀ : ℤ, ‖x‖ ^ 2 ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1) := by
  let k₀ : ℤ := ⌊‖x‖ ^ 2 + 1 / 2⌋
  refine ⟨k₀, ?_, ?_⟩
  · have h : (k₀ : ℝ) - 1 / 2 ≤ ‖x‖ ^ 2 :=
      sub_le_iff_le_add.mpr (Int.floor_le (‖x‖ ^ 2 + 1 / 2))
    exact (sub_lt_sub_left (by norm_num : (1 / 2 : ℝ) < 1) (k₀ : ℝ)).trans_le h
  · exact (lt_add_of_pos_right (‖x‖ ^ 2) (by norm_num : (0 : ℝ) < 1 / 2)).trans
      (Int.lt_floor_add_one (‖x‖ ^ 2 + 1 / 2))

private lemma index_mem_triple_of_sq_mem_Ioo {x : ℝ} {k₀ k : ℤ}
    (h0 : x ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1)) (hk : x ∈ Ioo ((k : ℝ) - 1) (k + 1)) :
    k₀ ∈ ({k - 1, k, k + 1} : Finset ℤ) ∧ k ∈ ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ) := by
  have h1r : (k : ℝ) < (k₀ : ℝ) + 2 :=
    (sub_lt_iff_lt_add.mp (hk.1.trans h0.2)).trans_eq (by ring)
  have h2r : (k₀ : ℝ) < (k : ℝ) + 2 :=
    (sub_lt_iff_lt_add.mp (h0.1.trans hk.2)).trans_eq (by ring)
  have h1 : k < k₀ + 2 := by exact_mod_cast h1r
  have h2 : k₀ < k + 2 := by exact_mod_cast h2r
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### 3. Global Gluing, Banach Contraction, and $C^\infty$ Inverse -/

private lemma le_triple_max {B : ℤ → ℝ} {k₀ k : ℤ}
    (hk : k₀ ∈ ({k - 1, k, k + 1} : Finset ℤ)) :
    B k₀ ≤ max (B (k - 1)) (max (B k) (B (k + 1))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma triple_min_le {η : ℤ → ℝ} {k₀ k : ℤ}
    (hk : k₀ ∈ ({k - 1, k, k + 1} : Finset ℤ)) :
    min (η (k - 1)) (min (η k) (η (k + 1))) ≤ η k₀ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma fderiv_glued_sub_eq {n : ℕ}
    (F : Vec n → Vec n)
    {g_piece : ℤ → Vec n → Vec n} (hg_piece_cd : ∀ k, ContDiff ℝ ∞ (g_piece k))
    (x : Vec n) :
    let I : Finset ℤ := Finset.Icc 0 (shellCutoffIndex x)
    fderiv ℝ (fun y ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖y‖ ^ 2) • g_piece k y) x - fderiv ℝ F x =
      (∑ k ∈ I,
        (fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight (g_piece k x - F x)) +
      (∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • (fderiv ℝ (g_piece k) x - fderiv ℝ F x)) := by
  let g : Vec n → Vec n := fun y ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖y‖ ^ 2) • g_piece k y
  let I : Finset ℤ := Finset.Icc 0 (shellCutoffIndex x)
  have hsum1 : ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) = 1 :=
    sum_radialPOU_eq_one_on_ball (mem_ball_self one_pos)
  have hsum_fd_zero : ∑ k ∈ I, fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x = 0 :=
    sum_fderiv_radialPOU_eq_zero x
  have hev_g : g =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ I, radialWeight1D k (‖y‖ ^ 2) • g_piece k y := by
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    exact finsum_radialPOU_smul_eq_sum_on_ball g_piece hy
  have hfd_g : fderiv ℝ g x = ∑ k ∈ I,
      ((fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight (g_piece k x) +
        radialWeight1D k (‖x‖ ^ 2) • fderiv ℝ (g_piece k) x) := by
    rw [hev_g.fderiv_eq]
    refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).fderiv
    have hsmul := (((contDiff_radialPOU k).differentiable infty_ne_zero x).hasFDerivAt).fun_smul
      (((hg_piece_cd k).differentiable infty_ne_zero x).hasFDerivAt)
    rwa [add_comm] at hsmul
  have hfd_F : fderiv ℝ F x = ∑ k ∈ I,
      ((fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight (F x) +
        radialWeight1D k (‖x‖ ^ 2) • fderiv ℝ F x) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum1, one_smul]
    have h0_sum : ∑ k ∈ I,
        (fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight (F x) = 0 := by
      ext v
      have hv : ∑ k ∈ I, fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x v = 0 := by
        simpa only [sum_apply, zero_apply] using
          congrArg (fun L : Vec n →L[ℝ] ℝ ↦ L v) hsum_fd_zero
      rw [sum_apply, zero_apply]
      simp_rw [ContinuousLinearMap.smulRight_apply]
      rw [← Finset.sum_smul, hv, zero_smul]
    rw [h0_sum, zero_add]
  intro I
  change fderiv ℝ g x - fderiv ℝ F x = _
  conv_lhs => rw [hfd_g, hfd_F]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_sub]
  abel

private lemma fderiv_glued_part1_le {n : ℕ}
    {F : Vec n → Vec n} {g_piece : ℤ → Vec n → Vec n}
    {C_χ B_max : ℤ → ℝ} (hC_nn : ∀ k, 0 ≤ C_χ k) (hB_nn : ∀ k, 0 ≤ B_max k)
    (hC_bd : ∀ k, ∀ x ∈ shellCompactBall n k,
      ‖fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x‖ ≤ C_χ k)
    (hpiece_bd : ∀ k, ∀ x ∈ shellCompactBall n k,
      let M_B := max (B_max (k - 1)) (max (B_max k) (B_max (k + 1)))
      ‖g_piece k x - F x‖ ≤ 1 / (24 * (M_B + 1) * (C_χ k + 1)))
    {x : Vec n} {k₀ : ℤ} (hk₀_ioo : ‖x‖ ^ 2 ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1)) :
    ‖∑ k ∈ Finset.Icc 0 (shellCutoffIndex x),
        (fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight
          (g_piece k x - F x)‖ ≤
      1 / (8 * (B_max k₀ + 1)) := by
  let I : Finset ℤ := Finset.Icc 0 (shellCutoffIndex x)
  let T : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
  let c₀ : ℝ := 1 / (24 * (B_max k₀ + 1))
  have hB1 : 0 < B_max k₀ + 1 := add_pos_of_nonneg_of_pos (hB_nn k₀) one_pos
  have hc₀_nn : 0 ≤ c₀ := div_nonneg zero_le_one (mul_pos (by norm_num) hB1).le
  have hterm : ∀ k ∈ I,
      ‖(fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight
        (g_piece k x - F x)‖ ≤ if k ∈ T then c₀ else 0 := by
    intro k _
    by_cases hk_ioo : ‖x‖ ^ 2 ∈ Ioo ((k : ℝ) - 1) (k + 1)
    · have htri := index_mem_triple_of_sq_mem_Ioo hk₀_ioo hk_ioo
      have hkT : k ∈ T := by simpa only [T] using htri.2
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hkT hnot),
        ContinuousLinearMap.norm_smulRight_apply]
      have hxK : x ∈ shellCompactBall n k := mem_shellCompactBall_of_sq_mem_Ioo hk_ioo
      have hBk0 := le_triple_max (B := B_max) htri.1
      have hC1 : 0 < C_χ k + 1 := add_pos_of_nonneg_of_pos (hC_nn k) one_pos
      have hpiece : ‖g_piece k x - F x‖ ≤ 1 / (24 * (B_max k₀ + 1) * (C_χ k + 1)) :=
        (hpiece_bd k x hxK).trans (one_div_le_one_div_of_le
          (mul_pos (mul_pos (by norm_num) hB1) hC1)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hBk0 le_rfl) (by norm_num)) hC1.le))
      calc ‖fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x‖ * ‖g_piece k x - F x‖
          ≤ C_χ k * (1 / (24 * (B_max k₀ + 1) * (C_χ k + 1))) :=
            mul_le_mul (hC_bd k x hxK) hpiece (norm_nonneg _) (hC_nn k)
        _ ≤ (C_χ k + 1) * (1 / (24 * (B_max k₀ + 1) * (C_χ k + 1))) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hB1.le) hC1.le))
        _ = c₀ := by
            dsimp only [c₀]
            rw [mul_one_div, div_mul_eq_div_div_swap, div_self hC1.ne']
    · rw [(radialPOU_zero_of_not_mem_Ioo hk_ioo).2,
        ContinuousLinearMap.zero_smulRight, norm_zero]
      split_ifs
      · exact hc₀_nn
      · exact le_rfl
  calc ‖∑ k ∈ I,
          (fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight
            (g_piece k x - F x)‖
      ≤ ∑ k ∈ I,
          ‖(fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x).smulRight
            (g_piece k x - F x)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ I, (if k ∈ T then c₀ else 0) := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ T, c₀ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).2)
          fun _ _ _ ↦ hc₀_nn
    _ = (T.card : ℝ) * c₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * c₀ := by
        have hcard : T.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc₀_nn
    _ = 1 / (8 * (B_max k₀ + 1)) := by
        dsimp only [c₀]
        rw [mul_one_div,
          show (24 : ℝ) * (B_max k₀ + 1) = (8 * (B_max k₀ + 1)) * 3 by ring,
          div_mul_eq_div_div_swap, div_self (by norm_num : (3 : ℝ) ≠ 0)]

private lemma fderiv_glued_part2_le {n : ℕ}
    {F : Vec n → Vec n} {g_piece : ℤ → Vec n → Vec n}
    {C_χ B_max : ℤ → ℝ} (hC_nn : ∀ k, 0 ≤ C_χ k) (hB_nn : ∀ k, 0 ≤ B_max k)
    (hpiece_bd : ∀ k, ∀ x ∈ shellCompactBall n k,
      let M_B := max (B_max (k - 1)) (max (B_max k) (B_max (k + 1)))
      ‖fderiv ℝ (g_piece k) x - fderiv ℝ F x‖ ≤ 1 / (24 * (M_B + 1) * (C_χ k + 1)))
    {x : Vec n} {k₀ : ℤ} (hk₀_ioo : ‖x‖ ^ 2 ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1)) :
    ‖∑ k ∈ Finset.Icc 0 (shellCutoffIndex x),
        radialWeight1D k (‖x‖ ^ 2) • (fderiv ℝ (g_piece k) x - fderiv ℝ F x)‖ ≤
      1 / (8 * (B_max k₀ + 1)) := by
  let I : Finset ℤ := Finset.Icc 0 (shellCutoffIndex x)
  have hB1 : 0 < B_max k₀ + 1 := add_pos_of_nonneg_of_pos (hB_nn k₀) one_pos
  have hsum1 : ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) = 1 :=
    sum_radialPOU_eq_one_on_ball (mem_ball_self one_pos)
  calc ‖∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • (fderiv ℝ (g_piece k) x - fderiv ℝ F x)‖
      ≤ ∑ k ∈ I, ‖radialWeight1D k (‖x‖ ^ 2) • (fderiv ℝ (g_piece k) x - fderiv ℝ F x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) * (1 / (8 * (B_max k₀ + 1))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnn : 0 ≤ radialWeight1D k (‖x‖ ^ 2) := radialWeight1D_nonneg k (‖x‖ ^ 2)
        rw [norm_smul, Real.norm_of_nonneg hnn]
        by_cases hk_ioo : ‖x‖ ^ 2 ∈ Ioo ((k : ℝ) - 1) (k + 1)
        · have htri := index_mem_triple_of_sq_mem_Ioo hk₀_ioo hk_ioo
          have hxK : x ∈ shellCompactBall n k := mem_shellCompactBall_of_sq_mem_Ioo hk_ioo
          have hBk0 := le_triple_max (B := B_max) htri.1
          have hC1 : 1 ≤ C_χ k + 1 := le_add_of_nonneg_left (hC_nn k)
          have hM1 : 0 ≤ max (B_max (k - 1)) (max (B_max k) (B_max (k + 1))) + 1 :=
            add_nonneg ((hB_nn (k - 1)).trans (le_max_left _ _)) zero_le_one
          have h8_le : (8 : ℝ) * (B_max k₀ + 1) ≤
              24 * (max (B_max (k - 1)) (max (B_max k) (B_max (k + 1))) + 1) :=
            calc (8 : ℝ) * (B_max k₀ + 1)
                ≤ 24 * (B_max k₀ + 1) := mul_le_mul_of_nonneg_right (by norm_num) hB1.le
              _ ≤ 24 * (max (B_max (k - 1)) (max (B_max k) (B_max (k + 1))) + 1) :=
                  mul_le_mul_of_nonneg_left (add_le_add hBk0 le_rfl) (by norm_num)
          have hpiece : ‖fderiv ℝ (g_piece k) x - fderiv ℝ F x‖ ≤ 1 / (8 * (B_max k₀ + 1)) :=
            (hpiece_bd k x hxK).trans (one_div_le_one_div_of_le (mul_pos (by norm_num) hB1)
              (h8_le.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hM1) hC1)))
          exact mul_le_mul_of_nonneg_left hpiece hnn
        · rw [(radialPOU_zero_of_not_mem_Ioo hk_ioo).1, zero_mul, zero_mul]
    _ = (∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2)) * (1 / (8 * (B_max k₀ + 1))) :=
        (Finset.sum_mul _ _ _).symm
    _ = 1 / (8 * (B_max k₀ + 1)) := by rw [hsum1, one_mul]

private lemma fderiv_glued_sub_le {n : ℕ}
    {F : Vec n → Vec n} (_hF : ContDiff ℝ 1 F)
    {g_piece : ℤ → Vec n → Vec n} (hg_piece_cd : ∀ k, ContDiff ℝ ∞ (g_piece k))
    {C_χ B_max : ℤ → ℝ} (hC_nn : ∀ k, 0 ≤ C_χ k) (hB_nn : ∀ k, 0 ≤ B_max k)
    (hC_bd : ∀ k, ∀ x ∈ shellCompactBall n k,
      ‖fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x‖ ≤ C_χ k)
    (hpiece_bd : ∀ k, ∀ x ∈ shellCompactBall n k,
      let M_B := max (B_max (k - 1)) (max (B_max k) (B_max (k + 1)))
      ‖g_piece k x - F x‖ ≤ 1 / (24 * (M_B + 1) * (C_χ k + 1)) ∧
      ‖fderiv ℝ (g_piece k) x - fderiv ℝ F x‖ ≤ 1 / (24 * (M_B + 1) * (C_χ k + 1)))
    {x : Vec n} {k₀ : ℤ} (hk₀_ioo : ‖x‖ ^ 2 ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1)) :
    ‖fderiv ℝ (fun y ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖y‖ ^ 2) • g_piece k y) x - fderiv ℝ F x‖ ≤
      1 / (4 * (B_max k₀ + 1)) := by
  have hpart1 := fderiv_glued_part1_le hC_nn hB_nn hC_bd
    (fun k z hz ↦ (hpiece_bd k z hz).1) hk₀_ioo
  have hpart2 := fderiv_glued_part2_le hC_nn hB_nn
    (fun k z hz ↦ (hpiece_bd k z hz).2) hk₀_ioo
  rw [fderiv_glued_sub_eq F hg_piece_cd x]
  refine (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq ?_)
  rw [← two_mul, mul_one_div,
    show (8 : ℝ) * (B_max k₀ + 1) = (4 * (B_max k₀ + 1)) * 2 by ring,
    div_mul_eq_div_div_swap, div_self (by norm_num : (2 : ℝ) ≠ 0)]

private lemma exists_contracting_inverse {n : ℕ} (h : Vec n → Vec n)
    (hh_c1 : ContDiff ℝ 1 h)
    (hh0 : ∀ x : Vec n, ‖h x - x‖ ≤ 1 / 2)
    (hh1 : ∀ x : Vec n, ‖fderiv ℝ h x - ContinuousLinearMap.id ℝ (Vec n)‖ ≤ 1 / 2) :
    ∃ H_inv : Vec n → Vec n,
      Function.LeftInverse H_inv h ∧
      Function.RightInverse H_inv h ∧
      ∀ w : Vec n, ‖H_inv w - w‖ ≤ 1 / 2 := by
  have hT_contr : ∀ w : Vec n, ContractingWith (1 / 2 : ℝ≥0) (fun x : Vec n ↦ w - (h x - x)) := by
    intro w
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    let r : Vec n → Vec n := fun x ↦ x - h x
    have hr_diff : Differentiable ℝ r := differentiable_id.sub (hh_c1.differentiable one_ne_zero)
    have hr_bound : ∀ x : Vec n, ‖fderiv ℝ r x‖ ≤ (1 / 2 : ℝ) := fun x ↦ by
      dsimp only [r]
      rw [fderiv_fun_sub differentiableAt_fun_id (hh_c1.differentiable one_ne_zero x),
        fderiv_fun_id, norm_sub_rev]
      exact hh1 x
    have hdiff_eq : (w - (h x₁ - x₁)) - (w - (h x₂ - x₂)) = r x₁ - r x₂ := by
      simp only [r]; abel
    rw [dist_eq_norm, dist_eq_norm, hdiff_eq]
    exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hr_diff x)
      (fun x _ ↦ hr_bound x) trivial trivial).trans_eq (by norm_num)
  let H_inv : Vec n → Vec n := fun w ↦ (hT_contr w).fixedPoint _
  have hh_Hinv : ∀ w : Vec n, h (H_inv w) = w := fun w ↦ by
    have hfix : w - (h (H_inv w) - H_inv w) = H_inv w := (hT_contr w).fixedPoint_isFixedPt
    calc h (H_inv w) = H_inv w + (h (H_inv w) - H_inv w) := (add_sub_cancel _ _).symm
      _ = (w - (h (H_inv w) - H_inv w)) + (h (H_inv w) - H_inv w) := by rw [hfix]
      _ = w := sub_add_cancel _ _
  refine ⟨H_inv, fun x ↦ ((hT_contr (h x)).fixedPoint_unique (by abel : h x - (h x - x) = x)).symm,
    hh_Hinv, fun w ↦ ?_⟩
  calc ‖H_inv w - w‖ = ‖H_inv w - h (H_inv w)‖ := by rw [hh_Hinv w]
    _ = ‖h (H_inv w) - H_inv w‖ := norm_sub_rev _ _
    _ ≤ 1 / 2 := hh0 (H_inv w)

private lemma contDiff_inv_of_diffeo_approx {n : ℕ}
    {F F_inv g g_inv : Vec n → Vec n}
    (hF : ContDiff ℝ 1 F) (hF_inv : ContDiff ℝ 1 F_inv)
    (hleft : Function.LeftInverse F_inv F) (hright : Function.RightInverse F_inv F)
    (hg_smooth : ContDiff ℝ ∞ g)
    (hg_left : Function.LeftInverse g_inv g) (hg_right : Function.RightInverse g_inv g)
    (hclose : ∀ x : Vec n, ‖fderiv ℝ (F_inv ∘ g) x - ContinuousLinearMap.id ℝ (Vec n)‖ ≤ 1 / 2) :
    ContDiff ℝ ∞ g_inv := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let a : Vec n := g_inv y
  have hga : g a = y := hg_right y
  have h_Finv_inv : (fderiv ℝ F_inv y).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := fderiv ℝ F (F_inv y)) ?_ ?_
    · have hid : F_inv ∘ F = id := funext hleft
      have hd := (hF_inv.differentiable one_ne_zero (F (F_inv y))).hasFDerivAt.comp (F_inv y)
        (hF.differentiable one_ne_zero (F_inv y)).hasFDerivAt
      change HasFDerivAt (F_inv ∘ F) _ (F_inv y) at hd
      rw [hid, hright y] at hd
      exact ((hasFDerivAt_id (F_inv y)).unique hd).symm
    · have hid : F ∘ F_inv = id := funext hright
      have hd := (hF.differentiable one_ne_zero (F_inv y)).hasFDerivAt.comp y
        (hF_inv.differentiable one_ne_zero y).hasFDerivAt
      change HasFDerivAt (F ∘ F_inv) _ y at hd
      rw [hid] at hd
      exact ((hasFDerivAt_id y).unique hd).symm
  have h_h_inv : (fderiv ℝ (F_inv ∘ g) a).IsInvertible := by
    have hnorm : ‖(1 : Vec n →L[ℝ] Vec n) - fderiv ℝ (F_inv ∘ g) a‖ < 1 := by
      rw [norm_sub_rev]
      exact (hclose a).trans_lt (by norm_num)
    refine ⟨ContinuousLinearEquiv.ofUnit
      (Units.oneSub ((1 : Vec n →L[ℝ] Vec n) - fderiv ℝ (F_inv ∘ g) a) hnorm), ?_⟩
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ((Units.oneSub ((1 : Vec n →L[ℝ] Vec n) - fderiv ℝ (F_inv ∘ g) a) hnorm :
      Vec n →L[ℝ] Vec n) v) = fderiv ℝ (F_inv ∘ g) a v
    rw [Units.val_oneSub, sub_sub_cancel]
  have h_g_inv : (fderiv ℝ g a).IsInvertible := by
    have hcomp : fderiv ℝ (F_inv ∘ g) a = (fderiv ℝ F_inv y).comp (fderiv ℝ g a) := by
      have hd := (hF_inv.differentiable one_ne_zero (g a)).hasFDerivAt.comp a
        ((hg_smooth.differentiable infty_ne_zero a).hasFDerivAt)
      simpa only [hga] using hd.fderiv
    have heq : fderiv ℝ g a = (fderiv ℝ F_inv y).inverse.comp (fderiv ℝ (F_inv ∘ g) a) := by
      rw [hcomp, ← ContinuousLinearMap.comp_assoc, h_Finv_inv.inverse_comp_self,
        ContinuousLinearMap.id_comp]
    rw [heq]
    exact h_Finv_inv.inverse.comp h_h_inv
  obtain ⟨f', hf'⟩ := h_g_inv
  have hfd_g : HasFDerivAt g (f' : Vec n →L[ℝ] Vec n) a := by
    rw [hf']
    exact (hg_smooth.differentiable infty_ne_zero a).hasFDerivAt
  have hcd_a : ContDiffAt ℝ ∞ g a := hg_smooth.contDiffAt
  have hcd_loc : ContDiffAt ℝ ∞ (hcd_a.localInverse hfd_g infty_ne_zero) (g a) :=
    hcd_a.to_localInverse hfd_g infty_ne_zero
  have hev_eq : g_inv =ᶠ[𝓝 (g a)] hcd_a.localInverse hfd_g infty_ne_zero :=
    (hcd_a.hasStrictFDerivAt hfd_g infty_ne_zero).localInverse_unique (Eventually.of_forall hg_left)
  rw [hga] at hcd_loc hev_eq
  exact hcd_loc.congr_of_eventuallyEq hev_eq

private lemma exists_nonneg_bound_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {φ : E → F} (hφ : Continuous φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖φ x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨max B₀ 0, le_max_right B₀ 0, fun x hx ↦ (hB₀ x hx).trans (le_max_left B₀ 0)⟩

private lemma exists_shell_moduli {n : ℕ}
    {F F_inv : Vec n → Vec n} (hF : ContDiff ℝ 1 F) (hF_inv : ContDiff ℝ 1 F_inv) :
    ∃ R A_max B_max η C_χ : ℤ → ℝ,
      (∀ k, 0 ≤ R k ∧ ∀ x ∈ shellCompactBall n k, ‖F x‖ ≤ R k) ∧
      (∀ k, 0 ≤ A_max k ∧ ∀ x ∈ shellCompactBall n k, ‖fderiv ℝ F x‖ ≤ A_max k) ∧
      (∀ k, 0 ≤ B_max k ∧
        ∀ w ∈ closedBall (0 : Vec n) (R k + 1), ‖fderiv ℝ F_inv w‖ ≤ B_max k) ∧
      (∀ k, 0 < η k ∧ η k ≤ 1 / 2 ∧
        ∀ w₁ ∈ closedBall (0 : Vec n) (R k + 1), ∀ w₂ ∈ closedBall (0 : Vec n) (R k + 1),
          ‖w₁ - w₂‖ ≤ η k →
            ‖F_inv w₁ - F_inv w₂‖ ≤ 1 / 2 ∧
            ‖fderiv ℝ F_inv w₁ - fderiv ℝ F_inv w₂‖ ≤ 1 / (4 * (A_max k + 1))) ∧
      (∀ k, 0 ≤ C_χ k ∧
        ∀ x ∈ shellCompactBall n k,
          ‖fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x‖ ≤ C_χ k) := by
  have hK_comp : ∀ k : ℤ, IsCompact (shellCompactBall n k) := fun k ↦ isCompact_closedBall 0 _
  choose R hR_nn hR_bd using fun k ↦ exists_nonneg_bound_on_compact (hK_comp k) hF.continuous
  choose A_max hA_nn hA_bd using
    fun k ↦ exists_nonneg_bound_on_compact (hK_comp k) (hF.continuous_fderiv one_ne_zero)
  choose B_max hB_nn hB_bd using fun k ↦
    exists_nonneg_bound_on_compact (isCompact_closedBall (0 : Vec n) (R k + 1))
      (hF_inv.continuous_fderiv one_ne_zero)
  have hη_ex : ∀ k : ℤ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ w₁ ∈ closedBall (0 : Vec n) (R k + 1), ∀ w₂ ∈ closedBall (0 : Vec n) (R k + 1),
        ‖w₁ - w₂‖ ≤ η →
          ‖F_inv w₁ - F_inv w₂‖ ≤ 1 / 2 ∧
          ‖fderiv ℝ F_inv w₁ - fderiv ℝ F_inv w₂‖ ≤ 1 / (4 * (A_max k + 1)) := by
    intro k
    have hKc : IsCompact (closedBall (0 : Vec n) (R k + 1)) := isCompact_closedBall _ _
    obtain ⟨η₁, hη₁, hmod₁⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKc.uniformContinuousOn_of_continuous hF_inv.continuous.continuousOn) (1 / 2) (by norm_num)
    have hε2 : 0 < 1 / (4 * (A_max k + 1)) :=
      div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hA_nn k) one_pos))
    obtain ⟨η₂, hη₂, hmod₂⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKc.uniformContinuousOn_of_continuous (hF_inv.continuous_fderiv one_ne_zero).continuousOn)
      _ hε2
    refine ⟨min (1 / 2) (min η₁ η₂), lt_min (by norm_num) (lt_min hη₁ hη₂), min_le_left _ _,
      fun w₁ hw₁ w₂ hw₂ hdist ↦ ⟨?_, ?_⟩⟩
    · rw [← dist_eq_norm] at hdist ⊢
      exact hmod₁ w₁ hw₁ w₂ hw₂ (hdist.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · rw [← dist_eq_norm] at hdist ⊢
      exact hmod₂ w₁ hw₁ w₂ hw₂ (hdist.trans ((min_le_right _ _).trans (min_le_right _ _)))
  choose η hη_pos hη_half hη_mod using hη_ex
  choose C_χ hC_nn hC_bd using fun k ↦
    exists_nonneg_bound_on_compact (hK_comp k) ((contDiff_radialPOU k).continuous_fderiv
      infty_ne_zero)
  exact ⟨R, A_max, B_max, η, C_χ, fun k ↦ ⟨hR_nn k, hR_bd k⟩, fun k ↦ ⟨hA_nn k, hA_bd k⟩,
    fun k ↦ ⟨hB_nn k, hB_bd k⟩, fun k ↦ ⟨hη_pos k, hη_half k, hη_mod k⟩,
    fun k ↦ ⟨hC_nn k, hC_bd k⟩⟩

private lemma glued_c0_eta_bound {n : ℕ}
    {F : Vec n → Vec n} {η : ℤ → ℝ} {g_piece : ℤ → Vec n → Vec n}
    (hg_k_bound : ∀ k, ∀ x ∈ shellCompactBall n k,
      ‖g_piece k x - F x‖ ≤ min (η (k - 1)) (min (η k) (η (k + 1))))
    {x : Vec n} {k₀ : ℤ} (hk₀_ioo : ‖x‖ ^ 2 ∈ Ioo ((k₀ : ℝ) - 1) (k₀ + 1)) :
    ‖(∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • g_piece k x) - F x‖ ≤ η k₀ := by
  let I : Finset ℤ := Finset.Icc 0 (shellCutoffIndex x)
  have hsum1 : ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) = 1 :=
    sum_radialPOU_eq_one_on_ball (mem_ball_self one_pos)
  have hg_eq : (∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • g_piece k x) =
      ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • g_piece k x :=
    finsum_radialPOU_smul_eq_sum_on_ball g_piece (mem_ball_self one_pos)
  have hsub : (∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • g_piece k x) - F x =
      ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • (g_piece k x - F x) := by
    rw [hg_eq]
    conv_lhs => rhs; rw [show F x = ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • F x by
      rw [← Finset.sum_smul, hsum1, one_smul]]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  calc ‖∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) • (g_piece k x - F x)‖
      ≤ ∑ k ∈ I, ‖radialWeight1D k (‖x‖ ^ 2) • (g_piece k x - F x)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2) * η k₀ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnn : 0 ≤ radialWeight1D k (‖x‖ ^ 2) := radialWeight1D_nonneg k (‖x‖ ^ 2)
        rw [norm_smul, Real.norm_of_nonneg hnn]
        by_cases hk_ioo : ‖x‖ ^ 2 ∈ Ioo ((k : ℝ) - 1) (k + 1)
        · have hxK : x ∈ shellCompactBall n k := mem_shellCompactBall_of_sq_mem_Ioo hk_ioo
          have hηk := triple_min_le (η := η) (index_mem_triple_of_sq_mem_Ioo hk₀_ioo hk_ioo).1
          exact mul_le_mul_of_nonneg_left ((hg_k_bound k x hxK).trans hηk) hnn
        · rw [(radialPOU_zero_of_not_mem_Ioo hk_ioo).1, zero_mul, zero_mul]
    _ = (∑ k ∈ I, radialWeight1D k (‖x‖ ^ 2)) * η k₀ := (Finset.sum_mul _ _ _).symm
    _ = η k₀ := by rw [hsum1, one_mul]

private lemma glued_c0_and_c1_bounds {n : ℕ}
    {F F_inv : Vec n → Vec n} (hF : ContDiff ℝ 1 F) (hF_inv : ContDiff ℝ 1 F_inv)
    (hleft : Function.LeftInverse F_inv F)
    {R A_max B_max η C_χ : ℤ → ℝ}
    (hR : ∀ k, ∀ x ∈ shellCompactBall n k, ‖F x‖ ≤ R k)
    (hA : ∀ k, 0 ≤ A_max k ∧ ∀ x ∈ shellCompactBall n k, ‖fderiv ℝ F x‖ ≤ A_max k)
    (hB : ∀ k, 0 ≤ B_max k ∧
      ∀ w ∈ closedBall (0 : Vec n) (R k + 1), ‖fderiv ℝ F_inv w‖ ≤ B_max k)
    (hη : ∀ k, η k ≤ 1 / 2 ∧
      ∀ w₁ ∈ closedBall (0 : Vec n) (R k + 1), ∀ w₂ ∈ closedBall (0 : Vec n) (R k + 1),
        ‖w₁ - w₂‖ ≤ η k →
          ‖F_inv w₁ - F_inv w₂‖ ≤ 1 / 2 ∧
          ‖fderiv ℝ F_inv w₁ - fderiv ℝ F_inv w₂‖ ≤ 1 / (4 * (A_max k + 1)))
    (hC : ∀ k, 0 ≤ C_χ k ∧
      ∀ x ∈ shellCompactBall n k,
        ‖fderiv ℝ (fun y : Vec n ↦ radialWeight1D k (‖y‖ ^ 2)) x‖ ≤ C_χ k)
    {g_piece : ℤ → Vec n → Vec n} (hg_piece_cd : ∀ k, ContDiff ℝ ∞ (g_piece k))
    (hg_k_bound : ∀ k, ∀ x ∈ shellCompactBall n k,
      let M_B := max (B_max (k - 1)) (max (B_max k) (B_max (k + 1)))
      let η_min := min (η (k - 1)) (min (η k) (η (k + 1)))
      ‖g_piece k x - F x‖ ≤ min η_min (1 / (24 * (M_B + 1) * (C_χ k + 1))) ∧
      ‖fderiv ℝ (g_piece k) x - fderiv ℝ F x‖ ≤ min η_min (1 / (24 * (M_B + 1) * (C_χ k + 1))))
    (hg_smooth : ContDiff ℝ ∞ (fun x ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • g_piece k x))
    (x : Vec n) :
    let g := fun y ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖y‖ ^ 2) • g_piece k y
    ‖g x - F x‖ ≤ 1 / 2 ∧
    ‖F_inv (g x) - x‖ ≤ 1 / 2 ∧
    ‖fderiv ℝ (F_inv ∘ g) x - ContinuousLinearMap.id ℝ (Vec n)‖ ≤ 1 / 2 := by
  let g : Vec n → Vec n := fun y ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖y‖ ^ 2) • g_piece k y
  obtain ⟨k₀, hk₀_ioo⟩ := exists_active_shell_index x
  have hx_K0 : x ∈ shellCompactBall n k₀ := mem_shellCompactBall_of_sq_mem_Ioo hk₀_ioo
  have hg_eta : ‖g x - F x‖ ≤ η k₀ :=
    glued_c0_eta_bound (fun k z hz ↦ (hg_k_bound k z hz).1.trans (min_le_left _ _)) hk₀_ioo
  have hFx_B : F x ∈ closedBall (0 : Vec n) (R k₀ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (hR k₀ x hx_K0).trans (le_add_of_nonneg_right zero_le_one)
  have hgx_B : g x ∈ closedBall (0 : Vec n) (R k₀ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : η k₀ ≤ 1 := (hη k₀).1.trans (by norm_num)
    have hgx_tri : ‖g x‖ ≤ ‖g x - F x‖ + ‖F x‖ := by
      have h := norm_add_le (g x - F x) (F x)
      rwa [sub_add_cancel] at h
    calc ‖g x‖ ≤ ‖g x - F x‖ + ‖F x‖ := hgx_tri
      _ ≤ η k₀ + R k₀ := add_le_add hg_eta (hR k₀ x hx_K0)
      _ ≤ 1 + R k₀ := add_le_add h1 le_rfl
      _ = R k₀ + 1 := add_comm _ _
  have hmod_res := (hη k₀).2 (g x) hgx_B (F x) hFx_B hg_eta
  have hh_half : ‖F_inv (g x) - x‖ ≤ 1 / 2 := by
    nth_rw 2 [← hleft x]; exact hmod_res.1
  have hfg_close : ‖fderiv ℝ g x - fderiv ℝ F x‖ ≤ 1 / (4 * (B_max k₀ + 1)) :=
    fderiv_glued_sub_le hF hg_piece_cd (fun k ↦ (hC k).1) (fun k ↦ (hB k).1)
      (fun k ↦ (hC k).2) (fun k z hz ↦
        ⟨(hg_k_bound k z hz).1.trans (min_le_right _ _),
          (hg_k_bound k z hz).2.trans (min_le_right _ _)⟩) hk₀_ioo
  have hfd_h : fderiv ℝ (F_inv ∘ g) x = (fderiv ℝ F_inv (g x)).comp (fderiv ℝ g x) :=
    ((hF_inv.differentiable one_ne_zero (g x)).hasFDerivAt.comp x
      ((hg_smooth.differentiable infty_ne_zero x).hasFDerivAt)).fderiv
  have hfd_id : ContinuousLinearMap.id ℝ (Vec n) =
      (fderiv ℝ F_inv (F x)).comp (fderiv ℝ F x) := by
    have hid : F_inv ∘ F = id := funext hleft
    have hd := (hF_inv.differentiable one_ne_zero (F x)).hasFDerivAt.comp x
      (hF.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (F_inv ∘ F) _ x at hd
    rw [hid] at hd
    exact (hasFDerivAt_id x).unique hd
  have hdecomp : fderiv ℝ (F_inv ∘ g) x - ContinuousLinearMap.id ℝ (Vec n) =
      (fderiv ℝ F_inv (g x) - fderiv ℝ F_inv (F x)).comp (fderiv ℝ F x) +
        (fderiv ℝ F_inv (g x)).comp (fderiv ℝ g x - fderiv ℝ F x) := by
    rw [hfd_h, hfd_id]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hterm1 : ‖(fderiv ℝ F_inv (g x) - fderiv ℝ F_inv (F x)).comp (fderiv ℝ F x)‖ ≤ 1 / 4 := by
    have hA1 : 0 < A_max k₀ + 1 := add_pos_of_nonneg_of_pos (hA k₀).1 one_pos
    calc ‖(fderiv ℝ F_inv (g x) - fderiv ℝ F_inv (F x)).comp (fderiv ℝ F x)‖
        ≤ ‖fderiv ℝ F_inv (g x) - fderiv ℝ F_inv (F x)‖ * ‖fderiv ℝ F x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / (4 * (A_max k₀ + 1))) * A_max k₀ :=
          mul_le_mul hmod_res.2 ((hA k₀).2 x hx_K0) (norm_nonneg _)
            (div_nonneg zero_le_one (mul_nonneg (by norm_num) hA1.le))
      _ ≤ (1 / (4 * (A_max k₀ + 1))) * (A_max k₀ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (div_nonneg zero_le_one (mul_nonneg (by norm_num) hA1.le))
      _ = 1 / 4 := by rw [one_div, inv_mul_eq_div, div_mul_eq_div_div_swap, div_self hA1.ne']
  have hterm2 : ‖(fderiv ℝ F_inv (g x)).comp (fderiv ℝ g x - fderiv ℝ F x)‖ ≤ 1 / 4 := by
    have hB1 : 0 < B_max k₀ + 1 := add_pos_of_nonneg_of_pos (hB k₀).1 one_pos
    calc ‖(fderiv ℝ F_inv (g x)).comp (fderiv ℝ g x - fderiv ℝ F x)‖
        ≤ ‖fderiv ℝ F_inv (g x)‖ * ‖fderiv ℝ g x - fderiv ℝ F x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B_max k₀ * (1 / (4 * (B_max k₀ + 1))) :=
          mul_le_mul ((hB k₀).2 (g x) hgx_B) hfg_close (norm_nonneg _) (hB k₀).1
      _ ≤ (B_max k₀ + 1) * (1 / (4 * (B_max k₀ + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg zero_le_one (mul_nonneg (by norm_num) hB1.le))
      _ = 1 / 4 := by rw [mul_one_div, div_mul_eq_div_div_swap, div_self hB1.ne']
  refine ⟨hg_eta.trans (hη k₀).1, hh_half, ?_⟩
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by norm_num))

/-- Whitney $C^\infty$ diffeomorphism approximation on $\mathbb{R}^n$: every $C^1$ map
$F : \mathbb{R}^n \to \mathbb{R}^n$ with $C^1$ global two-sided inverse $F^{-1}$ can be
approximated in $C^0$ within $1/2$ by a $C^\infty$ diffeomorphism $g$ whose global two-sided
inverse $g^{-1}$ is also $C^\infty$ and within $1/2$ of $F^{-1}$. -/
theorem exists_smooth_diffeo_approx {n : ℕ}
    (F F_inv : Vec n → Vec n)
    (hF : ContDiff ℝ 1 F) (hF_inv : ContDiff ℝ 1 F_inv)
    (hleft : Function.LeftInverse F_inv F)
    (hright : Function.RightInverse F_inv F) :
    ∃ g g_inv : Vec n → Vec n,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g_inv ∧
      Function.LeftInverse g_inv g ∧
      Function.RightInverse g_inv g ∧
      (∀ x : Vec n, ‖g x - F x‖ ≤ 1 / 2) ∧
      (∀ y : Vec n, ‖g_inv y - F_inv y‖ ≤ 1 / 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, contDiff_const, contDiff_const,
      fun x ↦ Subsingleton.elim _ _, fun y ↦ Subsingleton.elim _ _,
      fun x ↦ by simp [Subsingleton.elim (F x) 0],
      fun y ↦ by simp [Subsingleton.elim (F_inv y) 0]⟩
  obtain ⟨R, A_max, B_max, η, C_χ, hR, hA, hB, hη, hC⟩ :=
    exists_shell_moduli hF hF_inv
  have hg_piece : ∀ k : ℤ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ shellCompactBall n k,
        let M_B := max (B_max (k - 1)) (max (B_max k) (B_max (k + 1)))
        let η_min := min (η (k - 1)) (min (η k) (η (k + 1)))
        ‖mollifyVec δ F x - F x‖ ≤ min η_min (1 / (24 * (M_B + 1) * (C_χ k + 1))) ∧
        ‖fderiv ℝ (mollifyVec δ F) x - fderiv ℝ F x‖ ≤
          min η_min (1 / (24 * (M_B + 1) * (C_χ k + 1))) := by
    intro k
    have hηm_pos : 0 < min (η (k - 1)) (min (η k) (η (k + 1))) :=
      lt_min (hη _).1 (lt_min (hη _).1 (hη _).1)
    have hMB_pos : 0 < max (B_max (k - 1)) (max (B_max k) (B_max (k + 1))) + 1 :=
      add_pos_of_nonneg_of_pos ((hB _).1.trans (le_max_left _ _)) one_pos
    have hC1 : 0 < C_χ k + 1 := add_pos_of_nonneg_of_pos (hC k).1 one_pos
    have hεk : 0 < min (min (η (k - 1)) (min (η k) (η (k + 1))))
        (1 / (24 * (max (B_max (k - 1)) (max (B_max k) (B_max (k + 1))) + 1) * (C_χ k + 1))) :=
      lt_min hηm_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) hMB_pos) hC1))
    exact exists_mollifyVec_approx_on_closedBall hF _ _ hεk
  choose δ_k hδ_k_pos hg_k_bound using hg_piece
  let g_piece : ℤ → Vec n → Vec n := fun k ↦ mollifyVec (δ_k k) F
  let g : Vec n → Vec n := fun x ↦ ∑ᶠ k : ℤ, radialWeight1D k (‖x‖ ^ 2) • g_piece k x
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    have hev : g =ᶠ[𝓝 x₀]
        fun x ↦ ∑ k ∈ Finset.Icc 0 (shellCutoffIndex x₀),
          radialWeight1D k (‖x‖ ^ 2) • g_piece k x :=
      by
      filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
      exact finsum_radialPOU_smul_eq_sum_on_ball g_piece hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (ContDiff.sum (s := Finset.Icc 0 (shellCutoffIndex x₀)) fun k _ ↦
      ((contDiff_radialPOU k).smul (contDiff_mollifyVec (hδ_k_pos k) hF.continuous) :
        ContDiff ℝ ∞ fun x ↦ radialWeight1D k (‖x‖ ^ 2) • g_piece k x)).contDiffAt
  have hbounds : ∀ x : Vec n,
      ‖g x - F x‖ ≤ 1 / 2 ∧
      ‖F_inv (g x) - x‖ ≤ 1 / 2 ∧
      ‖fderiv ℝ (F_inv ∘ g) x - ContinuousLinearMap.id ℝ (Vec n)‖ ≤ 1 / 2 :=
    fun x ↦ glued_c0_and_c1_bounds hF hF_inv hleft (fun k ↦ (hR k).2) hA hB
      (fun k ↦ (hη k).2) hC (fun k ↦ contDiff_mollifyVec (hδ_k_pos k) hF.continuous)
      hg_k_bound hg_smooth x
  obtain ⟨H_inv, hHinv_left, hHinv_right, hHinv_close⟩ := exists_contracting_inverse (F_inv ∘ g)
    (hF_inv.comp (hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)))
    (fun x ↦ (hbounds x).2.1) (fun x ↦ (hbounds x).2.2)
  let g_inv : Vec n → Vec n := H_inv ∘ F_inv
  have hg_left : Function.LeftInverse g_inv g := fun x ↦ hHinv_left x
  have hg_right : Function.RightInverse g_inv g := fun y ↦ by
    have h2 : F (F_inv (g (g_inv y))) = F (F_inv y) :=
      congrArg F (hHinv_right (F_inv y))
    rwa [hright (g (g_inv y)), hright y] at h2
  have hg_inv_smooth : ContDiff ℝ ∞ g_inv :=
    contDiff_inv_of_diffeo_approx hF hF_inv hleft hright hg_smooth hg_left hg_right
      fun x ↦ (hbounds x).2.2
  exact ⟨g, g_inv, hg_smooth, hg_inv_smooth, hg_left, hg_right,
    fun x ↦ (hbounds x).1, fun y ↦ hHinv_close (F_inv y)⟩

end Papers.arxiv_2310_09936

end
