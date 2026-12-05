module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.Moments.GaussianProductBivariate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2308_13740.GaussianRegularization
import Papers.arxiv_2308_13740.GaussianTilt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Mixed-Sign Upper Bound: Theorem 1.3 and Remark 1.4 (`arXiv:2308.13740`)

This module formalizes Theorem 1.3 (`th-1`, eq. `(1.11)`) and Remark 1.4 (eq. `(1.12)`) of
Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, and Renming Song,
*Some new results on Gaussian product inequalities* (`main.tex`,
`arXiv:2308.13740`):

* **Theorem 1.3 (`th-1`)**:
  - `Papers.arxiv_2308_13740.theorem_1_3_lintegral`: unconditional extended-nonnegative
    (`ℝ≥0∞`) form for any centered Gaussian random vector `X : Ω → EuclideanSpace ℝ (Fin (n + 1))`
    and any `αᵢ > 0`, `α_last > 0`.
  - `Papers.arxiv_2308_13740.theorem_1_3_of_integrable`: Bochner (`ℝ`) form under integrability
    of `∏ i, |Xᵢ| ^ (-αᵢ)`, also establishing integrability of the full mixed product.
  - `Papers.arxiv_2308_13740.theorem_1_3`: Bochner (`ℝ`) form when the leading `n × n`
    covariance block is positive definite (`αᵢ ∈ (0, 1)`, `α_last > 0`).
* **Remark 1.4**:
  - `Papers.arxiv_2308_13740.remark_1_4_i_lintegral` and `Papers.arxiv_2308_13740.remark_1_4_i`:
    bivariate specialization (`n = 2`, recovering Russell–Sun's opposite GPI `(3)` without
    variance restrictions).
  - `Papers.arxiv_2308_13740.remark_1_4_ii_repaired` and
    `Papers.arxiv_2308_13740.remark_1_4_ii_unit_var`: Cholesky-factorized mixed-sign upper
    bound combining Theorem 1.3 with Wei's bound, with the exponent `α_last` on `|X_last|` and
    standard-deviation scaling `(√Var[Xᵢ] / Mᵢᵢ) ^ αᵢ` (simplifying to `(1 / Mᵢᵢ) ^ αᵢ` in the
    unit-variance case).

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open scoped NNReal ENNReal Real RealInnerProductSpace Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace Papers.arxiv_2308_13740

/-! ### Part 1: Theorem 1.3 (`th-1`, eq. (1.11)) -/

private lemma theorem_1_3_fixed_d_posDef {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef)
    (hSlast : S (Fin.last n) (Fin.last n) = 1)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-∑ i : Fin n, d i * (x i.castSucc) ^ 2) * |x (Fin.last n)| ^ α_last
        ∂multivariateGaussian 0 S ≤
      (1 + (2 : ℝ) • (Matrix.diagonal d * S.submatrix Fin.castSucc Fin.castSucc)).det ^
          (-(1 : ℝ) / 2) *
        ∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1 := by
  let d' : Fin (n + 1) → ℝ := Fin.snoc d 0
  have hd' : ∀ i : Fin (n + 1), 0 ≤ d' i :=
    Fin.lastCases (by simp [d']) (fun i ↦ by simpa [d'] using (hd i).le)
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∑ i : Fin n, d i * (x i.castSucc) ^ 2 = ∑ i : Fin (n + 1), d' i * (x i) ^ 2 from
    fun x ↦ by simp [d', Fin.sum_univ_castSucc]]
  rw [integral_exp_neg_quad_mul_multivariateGaussian hS hd', det_one_add_two_smul_snoc_zero S d]
  let S_tilt := (S⁻¹ + (2 : ℝ) • Matrix.diagonal d')⁻¹
  have hS_tilt : S_tilt.PosDef := posDef_inv_add_two_smul_diagonal_inv hS hd'
  have hlast_law : HasGaussianLaw (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y (Fin.last n))
      (multivariateGaussian 0 S_tilt) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S_tilt)).map
      (EuclideanSpace.proj (Fin.last n))
  rw [hlast_law.integral_abs_rpow_eq_var_rpow_mul_of_pos
      (by simp [TauCeti.Probability.integral_eval_multivariateGaussian]) hα_last,
    variance_eval_multivariateGaussian hS_tilt.posSemidef]
  have hbd := tilt_cov_last_diag_le_one hS hSlast hd
  have hrpow_le : (S_tilt (Fin.last n) (Fin.last n)) ^ (α_last / 2) ≤ 1 := by
    simpa using Real.rpow_le_rpow hbd.1.le hbd.2 (by positivity : (0 : ℝ) ≤ α_last / 2)
  have hmul : (S_tilt (Fin.last n) (Fin.last n)) ^ (α_last / 2) *
      ∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1 ≤ ∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1 := by
    simpa using mul_le_mul_of_nonneg_right hrpow_le
      (integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _)
  exact mul_le_mul_of_nonneg_left hmul
    (Real.rpow_nonneg (det_one_add_two_smul_diagonal_mul_pos
      (hS.posSemidef.submatrix Fin.castSucc) (fun i ↦ (hd i).le)).le _)

private lemma theorem_1_3_fixed_d_posSemidef {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (hSlast : S (Fin.last n) (Fin.last n) = 1)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-∑ i : Fin n, d i * (x i.castSucc) ^ 2) * |x (Fin.last n)| ^ α_last
        ∂multivariateGaussian 0 S ≤
      (1 + (2 : ℝ) • (Matrix.diagonal d * S.submatrix Fin.castSucc Fin.castSucc)).det ^
          (-(1 : ℝ) / 2) *
        ∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1 := by
  let S₁ : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  let d' : Fin (n + 1) → ℝ := Fin.snoc d 0
  have hd' : ∀ i : Fin (n + 1), 0 ≤ d' i :=
    Fin.lastCases (by simp [d']) (fun i ↦ by simpa [d'] using (hd i).le)
  have hhom : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      |(t • x) (Fin.last n)| ^ α_last = t ^ α_last * |x (Fin.last n)| ^ α_last := fun {t} ht x ↦ by
    change |t * x (Fin.last n)| ^ α_last = _
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
  have hstep : ∀ m : ℕ,
      (1 + ε m) ^ (-α_last / 2) * ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
          Real.exp (-∑ i, d' i * (x i) ^ 2) * |x (Fin.last n)| ^ α_last
          ∂multivariateGaussian 0 (S + ε m • 1) ≤
        (1 + (2 : ℝ) • (Matrix.diagonal d * (S₁ + ε m • 1))).det ^ (-(1 : ℝ) / 2) *
          ∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1 := fun m ↦ by
    have hε : 0 < ε m := by positivity
    have hSm_eq : (1 + ε m)⁻¹ • (S + ε m • 1) = regCov S m := by
      rw [regCov_def, regScale_def]
    have hlast_m : ((1 + ε m)⁻¹ • (S + ε m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)))
        (Fin.last n) (Fin.last n) = 1 := by
      rw [hSm_eq]; exact regCov_diag hSlast m
    have hbd := theorem_1_3_fixed_d_posDef
      ((posDef_add_smul_one hS hε).smul (inv_pos.mpr (by linarith : 0 < 1 + ε m)))
      hlast_m (d := fun i ↦ (1 + ε m) * d i) (fun i ↦ mul_pos (by linarith) (hd i)) hα_last
    have hmat_eq : Matrix.diagonal (fun i ↦ (1 + ε m) * d i) *
        ((1 + ε m)⁻¹ • (S + ε m • 1)).submatrix Fin.castSucc Fin.castSucc =
        Matrix.diagonal d * (S₁ + ε m • 1) := by
      ext i j
      simp only [Matrix.diagonal_mul, S₁, Matrix.submatrix_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Fin.castSucc_inj]
      field_simp [(by linarith : (1 + ε m : ℝ) ≠ 0)]
    rw [hmat_eq] at hbd
    simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        ∑ i : Fin n, ((1 + ε m) * d i) * (x i.castSucc) ^ 2 =
          ∑ i : Fin (n + 1), ((1 + ε m) * d' i) * (x i) ^ 2 from fun x ↦ by
            simp [d', Fin.sum_univ_castSucc]] at hbd
    rwa [integral_exp_neg_quad_mul_reg_scale hS d'
      (measurable_abs_eval_rpow (Fin.last n) α_last) hhom hε] at hbd
  have hlhs_tend := tendsto_reg_scale_integral hS hd'
    (continuous_eval_abs_rpow (Fin.last n) hα_last.le)
    ⟨1, ⌈α_last⌉₊, fun x ↦ by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_rpow_le_one_add_norm_ceil x (Fin.last n) hα_last⟩ α_last
  have hdet_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (1 + (2 : ℝ) • (Matrix.diagonal d * A)).det) := continuous_id.matrix_det.comp
    (continuous_const.add ((continuous_const.matrix_mul continuous_id).const_smul (2 : ℝ)))
  have hdet_pos : 0 < (1 + (2 : ℝ) • (Matrix.diagonal d * S₁)).det :=
    det_one_add_two_smul_diagonal_mul_pos
      (hS.submatrix Fin.castSucc) (fun i ↦ (hd i).le)
  have hinv_tend : Tendsto (fun m : ℕ ↦ ε m) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdet_pow : Tendsto (fun m : ℕ ↦
      (1 + (2 : ℝ) • (Matrix.diagonal d * (S₁ + ε m • 1))).det ^ (-(1 : ℝ) / 2))
      atTop (𝓝 ((1 + (2 : ℝ) • (Matrix.diagonal d * S₁)).det ^ (-(1 : ℝ) / 2))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl hdet_pos.ne')).tendsto.comp
      ((hdet_cont.tendsto S₁).comp (by
        simpa using tendsto_const_nhds.add
          (hinv_tend.smul_const (1 : Matrix (Fin n) (Fin n) ℝ))))
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
    ∑ i : Fin n, d i * (x i.castSucc) ^ 2 = ∑ i : Fin (n + 1), d' i * (x i) ^ 2 from
      fun x ↦ by simp [d', Fin.sum_univ_castSucc]]
  exact le_of_tendsto_of_tendsto hlhs_tend (hdet_pow.mul_const _) (.of_forall hstep)

private lemma theorem_1_3_unit_lintegral {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (hSlast : S (Fin.last n) (Fin.last n) = 1)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i) {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (n + 1)),
        (∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) *
          (ENNReal.ofReal |x (Fin.last n)|) ^ α_last ∂multivariateGaussian 0 S ≤
      (∫⁻ x : EuclideanSpace ℝ (Fin (n + 1)),
          ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i) ∂multivariateGaussian 0 S) *
        (∫⁻ x : EuclideanSpace ℝ (Fin (n + 1)),
          (ENNReal.ofReal |x (Fin.last n)|) ^ α_last ∂multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  let S₁ : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  have hS₁ : S₁.PosSemidef := hS.submatrix Fin.castSucc
  have hprod_G : ∏ i : Fin n, ENNReal.ofReal ((Real.Gamma (1 + α i / 2))⁻¹) =
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hα i])).le), Finset.prod_inv_distrib]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      (∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) *
          (ENNReal.ofReal |x (Fin.last n)|) ^ α_last =
        ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
          ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2) *
              |x (Fin.last n)| ^ α_last) ∂(Measure.pi fun _ : Fin n ↦ volume) := fun x ↦ by
    have hneg : ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i) =
        ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
          ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ volume) := by
      calc ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)
          = ∏ i : Fin n, (ENNReal.ofReal ((Real.Gamma (1 + α i / 2))⁻¹) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-(t ^ (2 / α i) * (x i.castSucc) ^ 2)))) :=
            Finset.prod_congr rfl fun i _ ↦
              ennreal_rpow_neg_eq_lintegral_exp_neg_rpow (hα i) (x i.castSucc)
        _ = ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
              ∫⁻ t : Fin n → ℝ,
                ∏ i : Fin n, ENNReal.ofReal (Real.exp (-(t i ^ (2 / α i) * (x i.castSucc) ^ 2)))
                ∂Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
            rw [Finset.prod_mul_distrib, hprod_G,
              ← TauCeti.lintegral_fintype_prod_eq_prod _ (fun i ↦ by fun_prop)]
        _ = _ := by
            rw [Measure.restrict_pi_pi]
            exact congrArg _ (lintegral_congr fun t ↦ by
              rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
                ← Real.exp_sum, Finset.sum_neg_distrib])
    rw [hneg, mul_assoc, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα_last.le,
      ← lintegral_mul_const _ (by fun_prop)]
    exact congrArg _ (setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
      fun t _ ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm)
  simp_rw [hpt]
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × (Fin n → ℝ) ↦
      ENNReal.ofReal (Real.exp (-∑ i : Fin n, p.2 i ^ (2 / α i) * (p.1 i.castSucc) ^ 2) *
        |p.1 (Fin.last n)| ^ α_last)) :=
    ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × (Fin n → ℝ) ↦
        Real.exp (-∑ i : Fin n, p.2 i ^ (2 / α i) * (p.1 i.castSucc) ^ 2)).mul
        ((measurable_abs_eval_rpow (Fin.last n) α_last).comp measurable_fst))
  have hm_int : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2) *
          |x (Fin.last n)| ^ α_last) ∂(Measure.pi fun _ : Fin n ↦ volume)) :=
    hm.lintegral_prod_right'
  rw [lintegral_const_mul _ hm_int, lintegral_lintegral_swap hm.aemeasurable]
  have hm_det : Measurable (fun t : Fin n → ℝ ↦
      ENNReal.ofReal ((1 + (2 : ℝ) • (Matrix.diagonal (fun i ↦ t i ^ (2 / α i)) * S₁)).det ^
        (-(1 : ℝ) / 2))) := by
    have hdiag_cont : Continuous (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        by_cases hij : i = j
        · subst hij; simpa only [Matrix.diagonal_apply_eq] using continuous_apply i
        · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const
    have hdet_cont : Continuous (fun D : Matrix (Fin n) (Fin n) ℝ ↦
        (1 + (2 : ℝ) • (D * S₁)).det) := continuous_id.matrix_det.comp
      (continuous_const.add ((continuous_id.matrix_mul continuous_const).const_smul (2 : ℝ)))
    exact ENNReal.measurable_ofReal.comp (((hdet_cont.comp hdiag_cont).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).pow_const _)).pow_const _)
  have hle_t :
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2) *
            |x (Fin.last n)| ^ α_last) ∂μ ∂(Measure.pi fun _ : Fin n ↦ volume) ≤
        (∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal ((1 + (2 : ℝ) • (Matrix.diagonal (fun i ↦ t i ^ (2 / α i)) * S₁)).det ^
              (-(1 : ℝ) / 2)) ∂(Measure.pi fun _ : Fin n ↦ volume)) *
          ENNReal.ofReal (∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1) := by
    rw [← lintegral_mul_const _ hm_det]
    refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
    have hd : ∀ i : Fin n, 0 < t i ^ (2 / α i) := fun i ↦
      Real.rpow_pos_of_pos (ht i (Set.mem_univ i)) _
    have hint_t : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2) *
          |x (Fin.last n)| ^ α_last) μ :=
      (integrable_abs_rpow_pos_of_gaussian S (Fin.last n) hα_last).mono'
        (((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i.castSucc) ^ 2)).mul
          (measurable_abs_eval_rpow (Fin.last n) α_last)).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          have hnn := Real.rpow_nonneg (abs_nonneg (x (Fin.last n))) α_last
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
          exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _)))))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall fun x ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg
        (det_one_add_two_smul_diagonal_mul_pos hS₁ fun i ↦ (hd i).le).le _)]
    exact ENNReal.ofReal_le_ofReal (theorem_1_3_fixed_d_posSemidef hS hSlast hd hα_last)
  have hfirst : ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        ENNReal.ofReal ((1 + (2 : ℝ) • (Matrix.diagonal (fun i ↦ t i ^ (2 / α i)) * S₁)).det ^
          (-(1 : ℝ) / 2)) ∂(Measure.pi fun _ : Fin n ↦ volume) =
      ∫⁻ x, ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i) ∂μ := by
    rw [← lintegral_prod_rpow_neg_multivariateGaussian_eq hS₁ hα,
      ← map_submatrix_multivariateGaussian Fin.castSucc hS,
      lintegral_map (by fun_prop) (by fun_prop)]
  have hsecond : ENNReal.ofReal (∫ u : ℝ, |u| ^ α_last ∂gaussianReal 0 1) =
      ∫⁻ x, (ENNReal.ofReal |x (Fin.last n)|) ^ α_last ∂μ := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin (n + 1)))) hS (i := Fin.last n)
    change MeasurePreserving _ _ (gaussianReal 0 (S (Fin.last n) (Fin.last n)).toNNReal) at hmp
    rw [hSlast, Real.toNNReal_one] at hmp
    rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (α := α_last) (by linarith))
        (.of_forall fun u ↦ Real.rpow_nonneg (abs_nonneg u) _),
      ← hmp.map_eq, lintegral_map (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα_last.le).symm
  exact (mul_le_mul_right hle_t _).trans_eq (by rw [← mul_assoc, hfirst, hsecond])

/-- **Unconditional extended-nonnegative (`ℝ≥0∞`) mixed-sign Gaussian product inequality**:
for any centered Gaussian random vector `X : Ω → EuclideanSpace ℝ (Fin (n + 1))`, any `αᵢ > 0`,
and any `α_last > 0`,
`𝔼[(∏ᵢ |Xᵢ|^(-αᵢ)) |Xₙ|^α_last] ≤ 𝔼[∏ᵢ |Xᵢ|^(-αᵢ)] * 𝔼[|Xₙ|^α_last]`. -/
theorem theorem_1_3_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i) {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫⁻ ω, (∏ i : Fin n, (ENNReal.ofReal |X ω i.castSucc|) ^ (-α i)) *
        (ENNReal.ofReal |X ω (Fin.last n)|) ^ α_last ∂P ≤
      (∫⁻ ω, ∏ i : Fin n, (ENNReal.ofReal |X ω i.castSucc|) ^ (-α i) ∂P) *
        (∫⁻ ω, (ENNReal.ofReal |X ω (Fin.last n)|) ^ α_last ∂P) := by
  have hS := covMatrix_posSemidef hX
  have hm_neg : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) := by fun_prop
  have hm_pos : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (ENNReal.ofReal |x (Fin.last n)|) ^ α_last) := by fun_prop
  have hm_mix : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) *
        (ENNReal.ofReal |x (Fin.last n)|) ^ α_last) := hm_neg.mul hm_pos
  rw [lintegral_multivariateGaussian_eq_of_hasGaussianLaw hX hmean hm_mix,
    lintegral_multivariateGaussian_eq_of_hasGaussianLaw hX hmean hm_neg,
    lintegral_multivariateGaussian_eq_of_hasGaussianLaw hX hmean hm_pos]
  let S := TauCeti.covMatrix (P.map X)
  by_cases hlast : S (Fin.last n) (Fin.last n) = 0
  · rw [lintegral_congr_ae (g := 0) ((ae_eval_eq_zero_of_diag_zero hS hlast).mono fun x hx ↦ by
      simp [hx, ENNReal.zero_rpow_of_pos hα_last])]; simp
  · have hlast_pos : 0 < S (Fin.last n) (Fin.last n) :=
      lt_of_le_of_ne (hS.diag_nonneg (i := Fin.last n)) (Ne.symm hlast)
    let σ : ℝ := Real.sqrt (S (Fin.last n) (Fin.last n))
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlast_pos
    let w : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) σ⁻¹
    have hS' : (Matrix.diagonal w * S * Matrix.diagonal w).PosSemidef := by
      simpa [Matrix.diagonal_transpose] using hS.conjTranspose_mul_mul_same (Matrix.diagonal w)
    have hS'_last : (Matrix.diagonal w * S * Matrix.diagonal w) (Fin.last n) (Fin.last n) = 1 := by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, w, Fin.snoc_last]
      have hsq : σ * σ = S (Fin.last n) (Fin.last n) := Real.mul_self_sqrt hlast_pos.le
      field_simp [hσ_pos.ne']; linarith
    have hunit := theorem_1_3_unit_lintegral hS' hS'_last hα hα_last
    have hm_diag : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        WithLp.toLp 2 (fun i ↦ w i * x i)) := (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        measurable_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable)
    rw [← map_diagonal_multivariateGaussian w hS, lintegral_map hm_mix hm_diag,
      lintegral_map hm_neg hm_diag, lintegral_map hm_pos hm_diag] at hunit
    dsimp only at hunit
    simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        ∏ i : Fin n, (ENNReal.ofReal |w i.castSucc * x i.castSucc|) ^ (-α i) =
          ∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i) from fun x ↦
            Finset.prod_congr rfl fun i _ ↦ by simp [w],
      show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        (ENNReal.ofReal |w (Fin.last n) * x (Fin.last n)|) ^ α_last =
          ENNReal.ofReal (σ⁻¹ ^ α_last) * (ENNReal.ofReal |x (Fin.last n)|) ^ α_last from
        fun x ↦ by
          simp only [w, Fin.snoc_last, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le),
            ENNReal.mul_rpow_of_nonneg _ _ hα_last.le,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hσ_pos)]] at hunit
    rw [show (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) *
            (ENNReal.ofReal (σ⁻¹ ^ α_last) * (ENNReal.ofReal |x (Fin.last n)|) ^ α_last)) =
        fun x ↦ ENNReal.ofReal (σ⁻¹ ^ α_last) *
          ((∏ i : Fin n, (ENNReal.ofReal |x i.castSucc|) ^ (-α i)) *
            (ENNReal.ofReal |x (Fin.last n)|) ^ α_last) from funext fun x ↦ by ring,
      lintegral_const_mul _ hm_mix, lintegral_const_mul _ hm_pos, mul_left_comm] at hunit
    have hc0 : ENNReal.ofReal (σ⁻¹ ^ α_last) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hσ_pos) _)).ne'
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul] using
      mul_le_mul_right hunit (ENNReal.ofReal (σ⁻¹ ^ α_last))⁻¹

/-- **Bochner mixed-sign Gaussian product inequality under integrability of the negative-exponent
factor**: proves both integrability of the full mixed product and the upper bound
`𝔼[(∏ᵢ |Xᵢ|^(-αᵢ)) |Xₙ|^α_last] ≤ 𝔼[∏ᵢ |Xᵢ|^(-αᵢ)] * 𝔼[|Xₙ|^α_last]`. -/
theorem theorem_1_3_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i) {α_last : ℝ} (hα_last : 0 < α_last)
    (hInt : Integrable (fun ω ↦ ∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) P) :
    Integrable (fun ω ↦ (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) *
        |X ω (Fin.last n)| ^ α_last) P ∧
      ∫ ω, (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) * |X ω (Fin.last n)| ^ α_last ∂P ≤
        (∫ ω, ∏ i : Fin n, |X ω i.castSucc| ^ (-α i) ∂P) *
          (∫ ω, |X ω (Fin.last n)| ^ α_last ∂P) := by
  by_cases hvar : ∀ i : Fin n, 0 < Var[fun ω ↦ X ω i.castSucc; P]
  · have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, X ω i.castSucc ≠ 0 :=
      ae_all_iff.mpr fun i ↦ ae_coord_ne_zero_of_var_pos hX hmean (hvar i)
    have hprod_nn : ∀ ω, 0 ≤ ∏ i : Fin n, |X ω i.castSucc| ^ (-α i) := fun ω ↦
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hmix_nn : ∀ ω, 0 ≤ (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) *
        |X ω (Fin.last n)| ^ α_last := fun ω ↦
      mul_nonneg (hprod_nn ω) (Real.rpow_nonneg (abs_nonneg _) _)
    have hInt_last : Integrable (fun ω ↦ |X ω (Fin.last n)| ^ α_last) P :=
      ((measurePreserving_mk_multivariateGaussian hX hmean).integrable_comp_of_integrable
        (integrable_abs_rpow_pos_of_gaussian _ (Fin.last n) hα_last)).congr
        (hX.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω])
    have hle := theorem_1_3_lintegral hX hmean hα hα_last
    rw [show ∫⁻ ω, ∏ i : Fin n, (ENNReal.ofReal |X ω i.castSucc|) ^ (-α i) ∂P =
          ENNReal.ofReal (∫ ω, ∏ i : Fin n, |X ω i.castSucc| ^ (-α i) ∂P) by
        rw [ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hprod_nn)]
        refine lintegral_congr_ae (hae.mono fun ω hω ↦ by
          dsimp only
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (hω i))),
      show ∫⁻ ω, (ENNReal.ofReal |X ω (Fin.last n)|) ^ α_last ∂P =
          ENNReal.ofReal (∫ ω, |X ω (Fin.last n)| ^ α_last ∂P) by
        rw [ofReal_integral_eq_lintegral_ofReal hInt_last
          (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        exact lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα_last.le,
      show ∫⁻ ω, (∏ i : Fin n, (ENNReal.ofReal |X ω i.castSucc|) ^ (-α i)) *
            (ENNReal.ofReal |X ω (Fin.last n)|) ^ α_last ∂P =
          ∫⁻ ω, ENNReal.ofReal ((∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) *
            |X ω (Fin.last n)| ^ α_last) ∂P from lintegral_congr_ae (hae.mono fun ω hω ↦ by
        dsimp only
        rw [ENNReal.ofReal_mul (hprod_nn ω),
          ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα_last.le]
        exact congrArg (· * _)
          (Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (hω i))))] at hle
    have hInt_mix : Integrable (fun ω ↦ (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) *
        |X ω (Fin.last n)| ^ α_last) P :=
      ⟨hInt.aestronglyMeasurable.mul hInt_last.aestronglyMeasurable, by
        rw [HasFiniteIntegral, show
            ∫⁻ ω, ‖(∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) * |X ω (Fin.last n)| ^ α_last‖ₑ ∂P =
              ∫⁻ ω, ENNReal.ofReal ((∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) *
                |X ω (Fin.last n)| ^ α_last) ∂P from lintegral_congr fun ω ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hmix_nn ω)]]
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
    refine ⟨hInt_mix, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_mix (.of_forall hmix_nn),
      ← ENNReal.ofReal_mul (integral_nonneg hprod_nn)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg hprod_nn)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _))).mp hle
  · push Not at hvar; rcases hvar with ⟨i, hi⟩
    have h0neg : (fun ω ↦ ∏ k : Fin n, |X ω k.castSucc| ^ (-α k)) =ᵐ[P] 0 :=
      (ae_coord_eq_zero_of_var_zero hX hmean (le_antisymm hi (variance_nonneg _ _))).mono
        fun ω hω ↦ Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [hω, Real.zero_rpow (by linarith [hα i] : -α i ≠ 0)])
    have h0mix : (fun ω ↦ (∏ k : Fin n, |X ω k.castSucc| ^ (-α k)) *
        |X ω (Fin.last n)| ^ α_last) =ᵐ[P] 0 := h0neg.mono fun ω hω ↦ by simp [hω]
    exact ⟨(integrable_zero _ _ _).congr h0mix.symm, by
      rw [integral_congr_ae h0mix, integral_congr_ae h0neg]; simp⟩

/-- **Main mixed-sign Gaussian product inequality**: for a centered Gaussian random vector
`X : Ω → EuclideanSpace ℝ (Fin (n + 1))` whose leading `n × n` covariance block is positive
definite, `αᵢ ∈ (0, 1)`, and `α_last > 0`,
`𝔼[(∏ᵢ |Xᵢ|^(-αᵢ)) |Xₙ|^α_last] ≤ 𝔼[∏ᵢ |Xᵢ|^(-αᵢ)] * 𝔼[|Xₙ|^α_last]`. -/
theorem theorem_1_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0)
    (hS₁ : ((TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc).PosDef)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, α i ∈ Set.Ioo (0 : ℝ) 1)
    {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫ ω, (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) * |X ω (Fin.last n)| ^ α_last ∂P ≤
      (∫ ω, ∏ i : Fin n, |X ω i.castSucc| ^ (-α i) ∂P) *
        (∫ ω, |X ω (Fin.last n)| ^ α_last ∂P) := by
  let proj : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)
  let S₁ := (TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc
  have hmp : MeasurePreserving (proj ∘ hX.aemeasurable.mk X) P (multivariateGaussian 0 S₁) :=
    (⟨by fun_prop, map_submatrix_multivariateGaussian Fin.castSucc (covMatrix_posSemidef hX)⟩ :
      MeasurePreserving proj _ _).comp (measurePreserving_mk_multivariateGaussian hX hmean)
  have hInt : Integrable (fun ω ↦ ∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) P :=
    (hmp.integrable_comp_of_integrable (integrable_prod_rpow_neg_of_posDef hS₁ hα)).congr
      (hX.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [proj, hω])
  exact (theorem_1_3_of_integrable hX hmean (fun i ↦ (hα i).1) hα_last hInt).2

/-! ### Part 2: Remark 1.4 -/

/-- Extended-nonnegative bivariate mixed-sign Gaussian product upper bound:
for any centered bivariate Gaussian `(X₀, X₁)`, `α₁ ∈ (-1, 0)`, and `α₂ > 0`,
`𝔼[|X₀|^α₁ |X₁|^α₂] ≤ 𝔼[|X₀|^α₁] * 𝔼[|X₁|^α₂]`. -/
theorem remark_1_4_i_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (-1 : ℝ) 0) (hα₂ : 0 < α₂) :
    ∫⁻ ω, (ENNReal.ofReal |X ω 0|) ^ α₁ * (ENNReal.ofReal |X ω 1|) ^ α₂ ∂P ≤
      (∫⁻ ω, (ENNReal.ofReal |X ω 0|) ^ α₁ ∂P) * (∫⁻ ω, (ENNReal.ofReal |X ω 1|) ^ α₂ ∂P) := by
  simpa [Fin.prod_univ_one] using theorem_1_3_lintegral (n := 1) hX hmean (α := fun _ ↦ -α₁)
    (fun _ ↦ neg_pos.mpr hα₁.2) hα₂

/-- Unconditional Bochner bivariate mixed-sign Gaussian product upper bound:
for any centered bivariate Gaussian `(X₀, X₁)` (with no variance restriction), `α₁ ∈ (-1, 0)`,
and `α₂ > 0`, `𝔼[|X₀|^α₁ |X₁|^α₂] ≤ 𝔼[|X₀|^α₁] * 𝔼[|X₁|^α₂]`. -/
theorem remark_1_4_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (-1 : ℝ) 0) (hα₂ : 0 < α₂) :
    ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P ≤
      (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) := by
  by_cases hvar0 : 0 < Var[fun ω ↦ X ω 0; P]
  · have hS₁ : ((TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc).PosDef := by
      have h0 : ((TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc) 0 0 =
          Var[fun ω ↦ X ω 0; P] := (var_coord_eq_covMatrix hX 0).symm
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
      have hx0 : x 0 ≠ 0 := fun h0' ↦ hx (by ext i; fin_cases i; exact h0')
      rw [show star x ⬝ᵥ ((TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc) *ᵥ x =
          Var[fun ω ↦ X ω 0; P] * (x 0) ^ 2 by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, h0]; ring]
      exact mul_pos hvar0 (sq_pos_of_ne_zero hx0)
    simpa [Fin.prod_univ_one] using theorem_1_3 (n := 1) hX hmean hS₁ (α := fun _ ↦ -α₁)
      (fun _ ↦ ⟨neg_pos.mpr hα₁.2, by linarith [hα₁.1]⟩) hα₂
  · have h0a : (fun ω ↦ |X ω 0| ^ α₁) =ᵐ[P] 0 :=
      (ae_coord_eq_zero_of_var_zero hX hmean
        (le_antisymm (not_lt.mp hvar0) (variance_nonneg _ _))).mono fun ω hω ↦ by
        simp [hω, Real.zero_rpow hα₁.2.ne]
    rw [integral_congr_ae h0a, integral_congr_ae (g := 0) (h0a.mono fun ω hω ↦ by simp [hω])]; simp

/-- Cholesky-factorized upper bound for mixed-sign Gaussian products: when `X` has covariance
`M * Mᵀ` with `M` lower triangular and strictly positive leading `n` diagonal entries,
`𝔼[(∏ᵢ |Xᵢ|^(-αᵢ)) |Xₙ|^α_last]` is bounded by
`(∏ᵢ (√Var[Xᵢ] / Mᵢᵢ)^αᵢ) * (∏ᵢ 𝔼[|Xᵢ|^(-αᵢ)]) * 𝔼[|Xₙ|^α_last]`. -/
theorem remark_1_4_ii_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : ∀ i j : Fin (n + 1), i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i.castSucc i.castSucc)
    (hcov : TauCeti.covMatrix (P.map X) = M * Mᵀ)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, α i ∈ Set.Ioo (0 : ℝ) 1)
    {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫ ω, (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) * |X ω (Fin.last n)| ^ α_last ∂P ≤
      (∏ i : Fin n,
          (Real.sqrt Var[fun ω ↦ X ω i.castSucc; P] / M i.castSucc i.castSucc) ^ α i) *
        (∏ i : Fin n, ∫ ω, |X ω i.castSucc| ^ (-α i) ∂P) *
        (∫ ω, |X ω (Fin.last n)| ^ α_last ∂P) := by
  let M₁ : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.castSucc Fin.castSucc
  have hM₁ : ∀ i j : Fin n, i < j → M₁ i j = 0 := fun i j hij ↦
    hM i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hS₁_eq : (TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc = M₁ * M₁ᵀ := by
    rw [hcov]; ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_castSucc, M₁,
      hM i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul, add_zero]
  have hS₁_pd : ((TauCeti.covMatrix (P.map X)).submatrix Fin.castSucc Fin.castSucc).PosDef :=
    hS₁_eq ▸ posDef_mul_transpose_of_lowerTriangular hM₁ hdiag
  let proj : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)
  have hmp : MeasurePreserving (proj ∘ hX.aemeasurable.mk X) P
      (multivariateGaussian 0 (M₁ * M₁ᵀ)) :=
    (⟨by fun_prop, by
      rw [← hS₁_eq]
      exact map_submatrix_multivariateGaussian Fin.castSucc (covMatrix_posSemidef hX)⟩ :
      MeasurePreserving proj _ _).comp (measurePreserving_mk_multivariateGaussian hX hmean)
  have hwei := wei_cholesky_upper_bound hM₁ hdiag hα
  rw [show ∫ y : EuclideanSpace ℝ (Fin n), ∏ i : Fin n, |y i| ^ (-α i)
        ∂multivariateGaussian 0 (M₁ * M₁ᵀ) =
      ∫ ω, ∏ i : Fin n, |X ω i.castSucc| ^ (-α i) ∂P by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (Finset.measurable_prod _ fun i _ ↦ measurable_abs_eval_rpow i (-α i)).aestronglyMeasurable]
    exact integral_congr_ae (hX.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [proj, hω])]
    at hwei
  have hfactor :
      (∏ i : Fin n, (M₁ i i) ^ (-α i)) *
          ∏ i : Fin n, ∫ u : ℝ, |u| ^ (-α i) ∂gaussianReal 0 1 =
        (∏ i : Fin n,
            (Real.sqrt Var[fun ω ↦ X ω i.castSucc; P] / M i.castSucc i.castSucc) ^ α i) *
          ∏ i : Fin n, ∫ ω, |X ω i.castSucc| ^ (-α i) ∂P := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hvi : 0 < Var[fun ω ↦ X ω i.castSucc; P] := by
      rw [var_coord_eq_covMatrix hX i.castSucc]; exact hS₁_pd.diag_pos (i := i)
    have hXi_law : HasGaussianLaw (fun ω ↦ X ω i.castSucc) P :=
      hX.map (EuclideanSpace.proj i.castSucc)
    rw [hXi_law.integral_abs_rpow_eq_var_rpow_mul
      (by
        simpa [hmean] using ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj i.castSucc) hX.integrable) hvi (by linarith [(hα i).2])]
    have hσ_pos : 0 < Real.sqrt Var[fun ω ↦ X ω i.castSucc; P] := Real.sqrt_pos.mpr hvi
    dsimp only [M₁]
    rw [Matrix.submatrix_apply, show Var[fun ω ↦ X ω i.castSucc; P] ^ (-α i / 2) =
        (Real.sqrt Var[fun ω ↦ X ω i.castSucc; P]) ^ (-α i) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hvi.le]; congr 1; ring,
      Real.div_rpow hσ_pos.le (hdiag i).le,
      Real.rpow_neg hσ_pos.le, Real.rpow_neg (hdiag i).le]
    field_simp [(Real.rpow_pos_of_pos hσ_pos _).ne',
      (Real.rpow_pos_of_pos (hdiag i) _).ne']
  rw [hfactor] at hwei
  exact (theorem_1_3 hX hmean hS₁_pd hα hα_last).trans
    (mul_le_mul_of_nonneg_right hwei (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _))

/-- Unit-variance specialization of the Cholesky-factorized mixed-sign upper bound. -/
theorem remark_1_4_ii_unit_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : ∀ i j : Fin (n + 1), i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i.castSucc i.castSucc)
    (hcov : TauCeti.covMatrix (P.map X) = M * Mᵀ)
    (hunit : ∀ i : Fin n, Var[fun ω ↦ X ω i.castSucc; P] = 1)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, α i ∈ Set.Ioo (0 : ℝ) 1)
    {α_last : ℝ} (hα_last : 0 < α_last) :
    ∫ ω, (∏ i : Fin n, |X ω i.castSucc| ^ (-α i)) * |X ω (Fin.last n)| ^ α_last ∂P ≤
      (∏ i : Fin n, (1 / M i.castSucc i.castSucc) ^ α i) *
        (∏ i : Fin n, ∫ ω, |X ω i.castSucc| ^ (-α i) ∂P) *
        (∫ ω, |X ω (Fin.last n)| ^ α_last ∂P) := by
  simpa only [hunit, Real.sqrt_one] using
    remark_1_4_ii_repaired hX hmean hM hdiag hcov hα hα_last

end Papers.arxiv_2308_13740
