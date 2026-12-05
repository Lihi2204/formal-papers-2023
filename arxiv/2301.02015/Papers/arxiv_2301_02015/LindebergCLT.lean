module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.Covariance

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Lindeberg Central Limit Theorem (Proposition 1) for Linear Random Fields on $\mathbb{Z}^2$

Formalizes Proposition 1 (`\label{Rlim,LindX}`) and the uniform moving-average weight supremum
`\eqref{LindX}` in Donatas Surgailis, *Scaling transition for singular linear random fields on
$\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `LinearWeightsSup`, `linearWeightsSup_def`, `bddAbove_abs_sum_a`,
  `abs_sum_a_le_linearWeightsSup`, `linearWeightsSup_nonneg`: uniform supremum of rectangular
  moving-average weights (`\eqref{LindX}`).
- `abs_sum_rectIndexSet_a_le_cs`: Cauchy--Schwarz $\ell^2$ bound on rectangular weight sums.
- `tendstoFDD_partialSum_of_cov_lindeberg`, `tendstoFDD_partialSum_of_cov_lindeberg_eq`:
  Proposition 1 (`\label{Rlim,LindX}`), finite-dimensional Gaussian convergence from covariance
  convergence and `\eqref{LindX}`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\label{Rlim,LindX}`,
  `\eqref{Rlim}`, `\eqref{LindX}`.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

section LinearWeights

/-- Cauchy--Schwarz $\ell^2$ upper bound on moving-average rectangular weight sums. -/
theorem abs_sum_rectIndexSet_a_le_cs (a : ℤ × ℤ → ℝ) (ha : Summable fun t ↦ a t ^ 2)
    (b₁ b₂ : ℝ) (u : ℤ × ℤ) :
    |∑ t ∈ rectIndexSet b₁ b₂, a (t - u)| ≤
      Real.sqrt ((rectIndexSet b₁ b₂).card : ℝ) * Real.sqrt (∑' s : ℤ × ℤ, a s ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (rectIndexSet b₁ b₂) (fun _ ↦ (1 : ℝ))
    (fun t ↦ a (t - u))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_le : ∑ t ∈ rectIndexSet b₁ b₂, a (t - u) ^ 2 ≤ ∑' s : ℤ × ℤ, a s ^ 2 := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.subRight u
    rw [← e.tsum_eq (fun s ↦ a s ^ 2)]
    exact (e.summable_iff.mpr ha).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  have hsq : (∑ t ∈ rectIndexSet b₁ b₂, a (t - u)) ^ 2 ≤
      ((rectIndexSet b₁ b₂).card : ℝ) * ∑' s : ℤ × ℤ, a s ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Uniform upper bound on the moving-average weight sums over $\mathbf{u} \in \mathbb{Z}^2$. -/
theorem bddAbove_abs_sum_a {a : ℤ × ℤ → ℝ} (ha : Summable fun t ↦ a t ^ 2)
    (lam gamma : ℝ) (x : PosQuad) :
    BddAbove (Set.range fun u : ℤ × ℤ ↦
      |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), a (t - u)|) :=
  ⟨_, Set.forall_mem_range.mpr fun u ↦ abs_sum_rectIndexSet_a_le_cs a ha _ _ u⟩

/-- Uniform supremum of rectangular moving-average weights appearing in `\eqref{LindX}`. -/
noncomputable def LinearWeightsSup (a : ℤ × ℤ → ℝ) (lam gamma : ℝ) (x : PosQuad) : ℝ :=
  ⨆ u : ℤ × ℤ, |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), a (t - u)|

theorem linearWeightsSup_def (a : ℤ × ℤ → ℝ) (lam gamma : ℝ) (x : PosQuad) :
    LinearWeightsSup a lam gamma x =
      ⨆ u : ℤ × ℤ,
        |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), a (t - u)| := by
  unfold LinearWeightsSup
  rfl

theorem abs_sum_a_le_linearWeightsSup {a : ℤ × ℤ → ℝ} (ha : Summable fun t ↦ a t ^ 2)
    (lam gamma : ℝ) (x : PosQuad) (u : ℤ × ℤ) :
    |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), a (t - u)| ≤
      LinearWeightsSup a lam gamma x :=
  le_ciSup (bddAbove_abs_sum_a ha lam gamma x) u

theorem linearWeightsSup_nonneg {a : ℤ × ℤ → ℝ} (ha : Summable fun t ↦ a t ^ 2)
    (lam gamma : ℝ) (x : PosQuad) : 0 ≤ LinearWeightsSup a lam gamma x :=
  le_trans (abs_nonneg _) (abs_sum_a_le_linearWeightsSup ha lam gamma x (0, 0))

end LinearWeights

section Proposition1

private noncomputable def symBox2D (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ))

private lemma integral_eps_mul_eps_l {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (u v : ℤ × ℤ) :
    ∫ ω, X.eps u ω * X.eps v ω ∂P = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv; simp_rw [← sq]; simpa using X.integral_eps_sq u
  · simp only [huv, ↓reduceIte]
    rw [(X.indep_eps.indepFun huv).integral_fun_mul_eq_mul_integral
      (X.memLp_eps u).aestronglyMeasurable (X.memLp_eps v).aestronglyMeasurable,
      X.integral_eps u, X.integral_eps v, mul_zero]

private lemma eLpNorm_finsetSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) 2 P ≤ ∑ i ∈ s, eLpNorm (f i) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ih)

private lemma eLpNorm_two_toReal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 2 P) :
    (eLpNorm h 2 P).toReal = (∫ ω, ‖h ω‖ ^ 2 ∂P) ^ (2 : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable,
    ← ENNReal.toReal_rpow]
  have hlin : ∫⁻ ω, ‖h ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P = ENNReal.ofReal (∫ ω, ‖h ω‖ ^ 2 ∂P) := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [ofReal_integral_eq_lintegral_ofReal hh.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div, ENNReal.toReal_ofNat]

private lemma eLpNorm_two_toReal_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 2 P) : (eLpNorm h 2 P).toReal ^ 2 = ∫ ω, h ω ^ 2 ∂P := by
  rw [eLpNorm_two_toReal_eq hh, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  simp only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma integral_sum_mul_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    ∫ ω, (∑ i ∈ s, c i * f i ω) ^ 2 ∂P =
      ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * ∫ ω, f i ω * f j ω ∂P := by
  have hprod : (fun ω ↦ (∑ i ∈ s, c i * f i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (f i ω * f j ω) := by
    ext ω; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod, integral_finsetSum (f := fun i ω ↦ ∑ j ∈ s, (c i * c j) * (f i ω * f j ω)) _
    fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      ((hf i hi).integrable_mul (hf j hj)).const_mul _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum (f := fun j ω ↦ (c i * c j) * (f i ω * f j ω)) _ fun j hj ↦
    ((hf i hi).integrable_mul (hf j hj)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma norm_charFun_sub_le_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (t : ℝ) :
    ‖charFun (P.map f) t - charFun (P.map g) t‖ ≤ |t| * (eLpNorm (f - g) 2 P).toReal := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hf.aemeasurable (by fun_prop), integral_map hg.aemeasurable (by fun_prop)]
  have hint_exp : ∀ {h : Ω → ℝ}, MemLp h 2 P →
      Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (h ω : ℂ) * Complex.I)) P := fun hh ↦
    Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).comp_aestronglyMeasurable hh.aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by rw [Complex.norm_exp]; simp)
  rw [← integral_sub (hint_exp hf) (hint_exp hg)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω, ‖Complex.exp ((t : ℂ) * (f ω : ℂ) * Complex.I) -
      Complex.exp ((t : ℂ) * (g ω : ℂ) * Complex.I)‖ ≤ |t| * ‖f ω - g ω‖ := fun ω ↦ by
    have hfac : Complex.exp ((t : ℂ) * (f ω : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (g ω : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * (g ω : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * (f ω - g ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hnorm1 : ‖Complex.exp ((t : ℂ) * (g ω : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (g ω : ℂ) * Complex.I = ((t * g ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hfac, norm_mul, hnorm1, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
  refine (integral_mono ((hint_exp hf).sub (hint_exp hg)).norm
    (((hf.sub hg).integrable one_le_two).norm.const_mul |t|) hpt).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hmul := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) Real.HolderConjugate.two_two
    (h2 ▸ (hf.sub hg)) (h2 ▸ (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P))
  simp only [Real.rpow_two, one_div, norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
    probReal_univ, Real.one_rpow] at hmul
  rw [eLpNorm_two_toReal_eq (hf.sub hg)]
  exact le_trans (le_of_eq (integral_congr_ae (.of_forall fun _ ↦ rfl))) hmul

private lemma inner_e_restrict {I : Finset PosQuad} (f : PosQuad → ℝ) (θ : EuclideanSpace ℝ I) :
    ⟪(PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm (I.restrict f), θ⟫ =
      ∑ i : I, θ i * f i.1 := by
  simp only [PiLp.inner_apply, PiLp.continuousLinearEquiv_symm_apply, RCLike.inner_apply,
    conj_trivial, Finset.restrict_def]

/-- Proposition 1 (`\label{Rlim,LindX}`): if the normalized partial-sum covariances converge
pointwise to $R(\mathbf{x}, \mathbf{y})$ and the Lindeberg weight condition `\eqref{LindX}` holds,
then the normalized partial sums converge in finite-dimensional distributions to the centered
Gaussian random field with covariance kernel $R$. -/
theorem tendstoFDD_partialSum_of_cov_lindeberg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : LinearRandomField2D P)
    {gamma : ℝ} (hgamma : 0 < gamma) {d : ℝ → ℝ} (hd : ∀ᶠ lam in atTop, d lam ≠ 0)
    {R : PosQuad → PosQuad → ℝ}
    (hRlim : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ d l) lam gamma x y) atTop (𝓝 (R x y)))
    (hLind : ∀ x : PosQuad,
      Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0)) :
    ∃ hR : IsCovarianceKernel R,
      TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ ω x) (gaussianProcessLaw 0 R hR) := by
  have hK_ev : ∀ᶠ lam in atTop, IsCovarianceKernel (scaledCov X.f (fun l _ ↦ d l) lam gamma) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact isCovarianceKernel_scaledCov X (fun l _ ↦ d l) hlam hgamma
  have hR : IsCovarianceKernel R := isCovarianceKernel_tendsto hK_ev hRlim
  refine ⟨hR, fun I ↦ ?_⟩
  let P' : Measure (PosQuad → ℝ) := gaussianProcessLaw 0 R hR
  have hY_meas : ∀ lam : ℝ, AEMeasurable
      (fun ω ↦ I.restrict fun x ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω) P := fun lam ↦
    aemeasurable_pi_iff.mpr fun i ↦
      (memLp_finsetSum _ fun t _ ↦ X.memLp_X t).aemeasurable.const_mul _
  have hZ_meas : AEMeasurable (fun ω' : PosQuad → ℝ ↦ I.restrict fun x ↦ ω' x) P' :=
    (Finset.measurable_restrict I).aemeasurable
  rw [tendstoInDistribution_iff_forall_seq_tendsto hY_meas hZ_meas]
  intro lamSeq hlamSeq
  let e : (I → ℝ) ≃L[ℝ] EuclideanSpace ℝ I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  suffices hE : TendstoInDistribution
      (fun n ω ↦ e (I.restrict fun x ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma x ω))
      atTop (fun ω' : PosQuad → ℝ ↦ e (I.restrict fun x ↦ ω' x)) (fun _ ↦ P) P' by
    have hE' := hE.continuous_comp e.symm.continuous
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hE'
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner
    (X' := fun ω' : PosQuad → ℝ ↦ e (I.restrict fun x ↦ ω' x))
    (X := fun n ω ↦ e (I.restrict fun x ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma x ω))
    (e.continuous.measurable.comp_aemeasurable hZ_meas)
    fun n ↦ e.continuous.measurable.comp_aemeasurable (hY_meas (lamSeq n))).mpr fun θ ↦ ?_
  let ϑ : I → ℝ := fun i ↦ θ i
  let A : ℕ → Ω → ℝ := fun n ω ↦
    ∑ i : I, ϑ i * ((d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma i.1 ω)
  let Z' : (PosQuad → ℝ) → ℝ := fun ω' ↦ ∑ i : I, ϑ i * ω' i.1
  dsimp only [e]
  simp_rw [inner_e_restrict (I := I) _ θ]
  change TendstoInDistribution A atTop Z' (fun _ ↦ P) P'
  have hA_mem : ∀ n : ℕ, MemLp (A n) 2 P := fun n ↦ memLp_finsetSum _ fun i _ ↦
    ((memLp_finsetSum _ fun t _ ↦ X.memLp_X t).const_mul _).const_mul _
  have hZ'_meas : Measurable Z' :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i.1)
  have hGP : IsGaussianProcess (fun x (ω' : PosQuad → ℝ) ↦ ω' x) P' :=
    isGaussianProcess_eval_gaussianProcessLaw 0 R hR
  let cI : PosQuad → ℝ := fun x ↦ if hx : x ∈ I then ϑ ⟨x, hx⟩ else 0
  have hZ'_gp : HasGaussianLaw Z' P' := by
    have hZ'_eq : Z' = fun ω' ↦ ∑ x ∈ I, cI x * ω' x := by
      ext ω'; simp only [Z', cI]
      exact (Finset.sum_congr rfl fun i _ ↦ by simp [cI, i.2]).trans
        (Finset.sum_coe_sort I fun x ↦ cI x * ω' x)
    rw [hZ'_eq]; simpa [smul_eq_mul] using (hGP.smul cI).hasGaussianLaw_fun_sum (I := I)
  have hmean_eval : ∀ x : PosQuad, ∫ ω', ω' x ∂P' = 0 :=
    integral_eval_gaussianProcessLaw 0 R hR
  have hZ'_mean : ∫ ω', Z' ω' ∂P' = 0 := by
    dsimp only [Z']
    rw [integral_finsetSum _ fun i _ ↦
      ((hGP.hasGaussianLaw_eval i.1).memLp_two.integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, hmean_eval, mul_zero, Finset.sum_const_zero]
  let v_lim : ℝ := ∑ i : I, ∑ j : I, ϑ i * ϑ j * R i.1 j.1
  have hZ'_var : Var[Z'; P'] = v_lim := by
    rw [← covariance_self hZ'_meas.aemeasurable,
      covariance_eq_sub hZ'_gp.memLp_two hZ'_gp.memLp_two,
      hZ'_mean, mul_zero, sub_zero,
      show (∫ ω', (Z' * Z') ω' ∂P') = ∫ ω' : PosQuad → ℝ, (∑ i : I, ϑ i * ω' i.1) ^ 2 ∂P' from
        integral_congr_ae (.of_forall fun _ ↦ (sq _).symm),
      integral_sum_mul_sum Finset.univ ϑ (fun i (ω' : PosQuad → ℝ) ↦ ω' i.1)
        fun i _ ↦ (hGP.hasGaussianLaw_eval i.1).memLp_two]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hcov := covariance_eval_gaussianProcessLaw (0 : PosQuad → ℝ) R hR i.1 j.1
    rw [covariance_eq_sub (hGP.hasGaussianLaw_eval i.1).memLp_two
      (hGP.hasGaussianLaw_eval j.1).memLp_two,
      hmean_eval i.1, hmean_eval j.1, mul_zero, sub_zero] at hcov
    exact hcov
  have hv_nonneg : 0 ≤ v_lim := hZ'_var ▸ variance_nonneg Z' P'
  have hZ'_law : HasLaw Z' (gaussianReal 0 v_lim.toNNReal) P' :=
    ⟨hZ'_meas.aemeasurable, by rw [hZ'_gp.map_eq_gaussianReal, hZ'_mean, hZ'_var]⟩
  have hA_sq_lim : Tendsto (fun n ↦ ∫ ω, A n ω ^ 2 ∂P) atTop (𝓝 v_lim) := by
    have hsum_lim : Tendsto (fun n ↦
        ∑ i : I, ∑ j : I, ϑ i * ϑ j * scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma i.1 j.1)
        atTop (𝓝 v_lim) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        ((hRlim i.1 j.1).comp hlamSeq).const_mul _
    refine hsum_lim.congr' ?_
    filter_upwards [hlamSeq.eventually (eventually_gt_atTop (0 : ℝ)),
      hlamSeq.eventually hd] with n hlam hd_ne
    rw [integral_sum_mul_sum Finset.univ ϑ
      (fun i ω ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma i.1 ω)
      fun i _ ↦ (memLp_finsetSum _ fun t _ ↦ X.memLp_X t).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hmul_eq : (fun ω ↦ ((d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma i.1 ω) *
          ((d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma j.1 ω)) =
        fun ω ↦ (d (lamSeq n)) ^ (-2 : ℤ) * (partialSum X.X (lamSeq n) gamma i.1 ω *
          partialSum X.X (lamSeq n) gamma j.1 ω) := by
      ext ω; simp only [zpow_neg, zpow_two, mul_inv]; ring
    rw [hmul_eq, integral_const_mul]
    exact (scaledCov_eq_expectation X (fun l _ ↦ d l) hlam hgamma hd_ne i.1 j.1).symm
  let S_trunc : ℕ → ℕ → Ω → ℝ := fun n N ω ↦
    ∑ i : I, ϑ i * ((d (lamSeq n))⁻¹ *
      ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
        ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω)
  have hN_exists : ∀ n : ℕ, ∃ N : ℕ,
      eLpNorm (A n - S_trunc n N) 2 P ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hL2 : ∀ t : ℤ × ℤ, Tendsto (fun N : ℕ ↦
        eLpNorm (fun ω ↦ X.X t ω - ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) 2 P)
        atTop (𝓝 0) := fun t ↦ X.hasL2Expansion t
    have htend : Tendsto (fun N : ℕ ↦ ∑ i : I, ‖ϑ i * (d (lamSeq n))⁻¹‖ₑ *
        ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
          eLpNorm (fun ω ↦ X.X t ω -
            ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) 2 P) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ ∑ i : I, ‖ϑ i * (d (lamSeq n))⁻¹‖ₑ *
          ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
            eLpNorm (fun ω ↦ X.X t ω -
              ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) 2 P)
          atTop (𝓝 (∑ i : I, ‖ϑ i * (d (lamSeq n))⁻¹‖ₑ * (0 : ℝ≥0∞))) :=
        tendsto_finsetSum (Finset.univ : Finset I) fun i _ ↦
          let s := rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2)
          have hs : Tendsto (fun N : ℕ ↦ ∑ t ∈ s,
              eLpNorm (fun ω ↦ X.X t ω - ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) 2 P)
              atTop (𝓝 0) := by
            simpa only [Finset.sum_const_zero] using
              tendsto_finsetSum s (fun t _ ↦ hL2 t)
          ENNReal.Tendsto.const_mul hs (Or.inr ENNReal.coe_ne_top)
      simpa only [mul_zero, Finset.sum_const_zero] using h0
    obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2
      (ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity))).exists
    refine ⟨N, le_trans ?_ hN.le⟩
    have hdiff_eq : A n - S_trunc n N = fun ω ↦ ∑ i : I, (ϑ i * (d (lamSeq n))⁻¹) •
        ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
          (X.X t ω - ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) := by
      ext ω; simp only [Pi.sub_apply, A, S_trunc, partialSum_def, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← mul_sub, mul_assoc]
    rw [hdiff_eq]
    refine (eLpNorm_finsetSum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [show (fun ω ↦ (ϑ i * (d (lamSeq n))⁻¹) •
        ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
          (X.X t ω - ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω)) =
      (ϑ i * (d (lamSeq n))⁻¹) • fun ω ↦
        ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
          (X.X t ω - ∑ u ∈ symBox2D N, X.a (t - u) * X.eps u ω) from rfl, eLpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left (eLpNorm_finsetSum_le _ _) zero_le
  let N : ℕ → ℕ := fun n ↦ Classical.choose (hN_exists n)
  let B : ℕ → Ω → ℝ := fun n ↦ S_trunc n (N n)
  have hB_mem : ∀ n : ℕ, MemLp (B n) 2 P := fun n ↦ memLp_finsetSum _ fun i _ ↦
    ((memLp_finsetSum _ fun t _ ↦ memLp_finsetSum _ fun u _ ↦
      (X.memLp_eps u).const_mul _).const_mul _).const_mul _
  have hAB_real_tend : Tendsto (fun n ↦ (eLpNorm (A n - B n) 2 P).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (Classical.choose_spec (hN_exists n))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  have hB_sq_lim : Tendsto (fun n ↦ ∫ ω, B n ω ^ 2 ∂P) atTop (𝓝 v_lim) := by
    have hA_norm_lim : Tendsto (fun n ↦ (eLpNorm (A n) 2 P).toReal) atTop (𝓝 √v_lim) :=
      ((Real.continuous_sqrt.tendsto v_lim).comp hA_sq_lim).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [← eLpNorm_two_toReal_sq (hA_mem n), Real.sqrt_sq ENNReal.toReal_nonneg]
    have hdiff_norm : Tendsto (fun n ↦ (eLpNorm (B n) 2 P).toReal - (eLpNorm (A n) 2 P).toReal)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hAB_real_tend (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      have htri : ∀ (f g : Ω → ℝ), MemLp f 2 P → MemLp g 2 P →
          (eLpNorm f 2 P).toReal - (eLpNorm g 2 P).toReal ≤ (eLpNorm (f - g) 2 P).toReal :=
        fun f g hf hg ↦ by
          have h1 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨(hf.sub hg).eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
            (show eLpNorm f 2 P ≤ eLpNorm (f - g) 2 P + eLpNorm g 2 P by
              simpa using eLpNorm_add_le (f := f - g) (g := g) one_le_two)
          rw [ENNReal.toReal_add (hf.sub hg).eLpNorm_ne_top hg.eLpNorm_ne_top] at h1
          linarith
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      refine ⟨(htri (B n) (A n) (hB_mem n) (hA_mem n)).trans_eq (by rw [eLpNorm_sub_comm]),
        htri (A n) (B n) (hA_mem n) (hB_mem n)⟩
    exact ((hdiff_norm.add hA_norm_lim).pow 2).congr' (.of_forall fun n ↦ by
      simp [eLpNorm_two_toReal_sq (hB_mem n)]) |>.trans_eq (by simp [Real.sq_sqrt hv_nonneg])
  let w : ℕ → (ℤ × ℤ) → ℝ := fun n u ↦ (d (lamSeq n))⁻¹ * ∑ i : I, ϑ i *
    ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2), X.a (t - u)
  have hB_eq_w : ∀ n ω, B n ω = ∑ u ∈ symBox2D (N n), w n u * X.eps u ω := fun n ω ↦ by
    dsimp only [B, S_trunc, w]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun t _ ↦ by ring
  have hB_sq_eq : ∀ n, ∫ ω, B n ω ^ 2 ∂P = ∑ u ∈ symBox2D (N n), w n u ^ 2 := fun n ↦ by
    simp_rw [hB_eq_w, integral_sum_mul_sum (symBox2D (N n)) (w n) X.eps fun u _ ↦ X.memLp_eps u,
      integral_eps_mul_eps_l]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [hu, sq]
  let eℤ : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let k : ℕ → ℕ := fun n ↦ ((symBox2D (N n)).sup fun u ↦ eℤ.symm u) + 1
  let c : ℕ → ℕ → ℝ := fun n j ↦ if eℤ j ∈ symBox2D (N n) then w n (eℤ j) else 0
  have hsub : ∀ n, symBox2D (N n) ⊆ (Finset.range (k n)).image eℤ := fun n u hu ↦
    Finset.mem_image.mpr ⟨eℤ.symm u, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun v ↦ eℤ.symm v) hu)), eℤ.apply_symm_apply u⟩
  have hc_sum_eq : ∀ n ω, (∑ j ∈ Finset.range (k n), c n j * X.eps (eℤ j) ω) = B n ω :=
      fun n ω ↦ by
    rw [hB_eq_w]
    have himg : ∑ j ∈ Finset.range (k n), c n j * X.eps (eℤ j) ω =
        ∑ u ∈ (Finset.range (k n)).image eℤ,
          (if u ∈ symBox2D (N n) then w n u else 0) * X.eps u ω :=
      (Finset.sum_image (g := eℤ) (f := fun u ↦
        (if u ∈ symBox2D (N n) then w n u else 0) * X.eps u ω)
        fun a _ b _ hab ↦ eℤ.injective hab).symm
    rw [himg, ← Finset.sum_subset (hsub n) fun u _ hu ↦ by simp [hu]]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  have hc_sq_eq : ∀ n, ∑ j ∈ Finset.range (k n), c n j ^ 2 = ∫ ω, B n ω ^ 2 ∂P := fun n ↦ by
    rw [hB_sq_eq]
    have himg : ∑ j ∈ Finset.range (k n), c n j ^ 2 =
        ∑ u ∈ (Finset.range (k n)).image eℤ,
          (if u ∈ symBox2D (N n) then w n u else 0) ^ 2 :=
      (Finset.sum_image (g := eℤ) (f := fun u ↦
        (if u ∈ symBox2D (N n) then w n u else 0) ^ 2)
        fun a _ b _ hab ↦ eℤ.injective hab).symm
    rw [himg, ← Finset.sum_subset (hsub n) fun u _ hu ↦ by simp [hu]]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < k n, |c n j| ≤ ε := fun ε hε ↦ by
    have hM_lim : Tendsto (fun n ↦
        ∑ i : I, |ϑ i| * |(d (lamSeq n))⁻¹ * LinearWeightsSup X.a (lamSeq n) gamma i.1|)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset I) fun i _ ↦
        (((hLind i.1).comp hlamSeq).abs.congr fun _ ↦ by simp).const_mul |ϑ i|
    filter_upwards [(tendsto_order.mp hM_lim).2 ε hε] with n hn j _
    by_cases hj : eℤ j ∈ symBox2D (N n)
    · simp only [c, hj, ↓reduceIte]
      refine le_trans ?_ hn.le
      have hw_eq : w n (eℤ j) = ∑ i : I, ϑ i * ((d (lamSeq n))⁻¹ *
          ∑ t ∈ rectIndexSet (lamSeq n * i.1.1.1) (lamSeq n ^ gamma * i.1.1.2),
            X.a (t - eℤ j)) := by
        dsimp only [w]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hw_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (linearWeightsSup_nonneg X.summable_a_sq (lamSeq n) gamma i.1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (abs_sum_a_le_linearWeightsSup X.summable_a_sq (lamSeq n) gamma i.1 (eℤ j))
        (abs_nonneg _)) (abs_nonneg _)
    · simp [c, hj, hε.le]
  have hB_tend : TendstoInDistribution B atTop Z' (fun _ ↦ P) P' :=
    (ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
      (X.integral_eps (eℤ 0)) (X.integral_eps_sq (eℤ 0)) (X.indep_eps.precomp eℤ.injective)
      (fun j ↦ (X.ident_eps (eℤ j)).trans (X.ident_eps (eℤ 0)).symm)
      (by simpa only [Real.coe_toNNReal v_lim hv_nonneg] using
        hB_sq_lim.congr fun n ↦ (hc_sq_eq n).symm) hc_max hZ'_law).congr
      (fun n ↦ .of_forall fun ω ↦ hc_sum_eq n ω) (.of_forall fun _ ↦ rfl)
  rw [tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hA_mem n).aemeasurable)
    hZ'_meas.aemeasurable]
  intro t
  have hB_cf := (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hB_mem n).aemeasurable)
    hZ'_meas.aemeasurable).mp hB_tend t
  have hdiff0 : Tendsto (fun n ↦ charFun (P.map (A n)) t - charFun (P.map (B n)) t)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hAB_real_tend.const_mul |t|)
      (fun _ ↦ norm_nonneg _) fun n ↦ norm_charFun_sub_le_eLpNorm (hA_mem n) (hB_mem n) t)
  simpa using hdiff0.add hB_cf

/-- Corollary of Proposition 1 (`\label{Rlim,LindX}`): convergence to any centered Gaussian process
$(V, P')$ with measurable coordinates and covariance kernel $R$. -/
theorem tendstoFDD_partialSum_of_cov_lindeberg_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (X : LinearRandomField2D P)
    {gamma : ℝ} (hgamma : 0 < gamma) {d : ℝ → ℝ} (hd : ∀ᶠ lam in atTop, d lam ≠ 0)
    {R : PosQuad → PosQuad → ℝ}
    (hRlim : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ d l) lam gamma x y) atTop (𝓝 (R x y)))
    (hLind : ∀ x : PosQuad,
      Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0))
    {V : PosQuad → Ω' → ℝ} (hV_meas : ∀ x, Measurable (V x))
    (hV_gp : IsGaussianProcess V P') (hV_mean : ∀ x, ∫ ω', V x ω' ∂P' = 0)
    (hV_cov : ∀ x y, cov[V x, V y; P'] = R x y) :
    TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω) P V P' := by
  obtain ⟨hR, hT⟩ := tendstoFDD_partialSum_of_cov_lindeberg X hgamma hd hRlim hLind
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hV_meas hV_gp hV_mean hV_cov
  intro I
  have hTI := hT I
  have hmeas_V : Measurable (fun ω' : Ω' ↦ I.restrict (V · ω')) :=
    Measurable.of_eval fun i ↦ hV_meas i.1
  have hlaw_eq : P'.map (fun ω' ↦ I.restrict (V · ω')) =
      (gaussianProcessLaw 0 R hR).map (fun ω' : PosQuad → ℝ ↦ I.restrict fun x ↦ ω' x) := by
    change P'.map (I.restrict ∘ (fun ω' x ↦ V x ω')) = _
    rw [← Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hV_meas), hmap]
    rfl
  refine ⟨hTI.forall_aemeasurable, hmeas_V.aemeasurable, ?_⟩
  rw [show (⟨P'.map (fun ω' ↦ I.restrict (V · ω')), inferInstance⟩ : ProbabilityMeasure (I → ℝ)) =
    ⟨(gaussianProcessLaw 0 R hR).map (fun ω' : PosQuad → ℝ ↦ I.restrict fun x ↦ ω' x),
      inferInstance⟩ from Subtype.ext hlaw_eq]
  exact hTI.tendsto

end Proposition1

end Papers.arxiv_2301_02015
