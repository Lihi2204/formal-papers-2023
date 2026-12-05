module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2307_13750.StatisticalFoundation
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Approximate Backward Mapping and Sample Complexity for Gaussian MRFs
Formalizes the zero-mean Gaussian MRF exponential-family parameterization (Section 2) and Section
6.1 backward-mapping deviation and `(ProxGL)` sample complexity of Salar Fattahi and Andrés Gómez
(`arXiv:2307.13750v1`).

## Main declarations
- `gmrfSuffStat`, `gmrfLogPartition`, `multivariateGaussianPDFReal_inv_eq_expFamilyDensity`,
  `meanParam_multivariateGaussian_gmrfSuffStat`, `gmrfSampleCov`, `gmrfMaxDiag`,
  `gmrfSampleCov_hasExpTailBound`: GMRF carrier, moments, and sub-gamma sample-covariance tail.
- `matrixSoftThreshold`, `gmrfApproxBackward`, `HasGMRFBoundedNorm`, `IsWeaklySparse`,
  `isWeaklySparse_of_diagDominant`, `matrixSoftThreshold_opNorm_sub_le_general`,
  `one_le_mul_rpow_neg_of_hasGMRFBoundedNorm`, `matrixSoftThreshold_opNorm_sub_le`,
  `gmrfApproxBackward_bias_and_lip`: off-diagonal soft-thresholding, diagonal dominance weak
  sparsity, perturbation, invertibility, bias, and local Lipschitzness.
- `gmrfSampleThreshold`, `gmrfErrorConst`, `gmrf_backward_mapping_deviation`,
  `gmrf_sample_complexity`, `HasGMRFBoundedNorm.isWeaklySparse_card_mul`,
  `exists_twoByTwo_timeVarying_gmrf_witness`: sample complexity and `Fin 2` non-vacuity witness.

## Source correspondence
- `gmrf` (`main_arXiv.tex:297-302`), `l_Sigma` (`main_arXiv.tex:770-772`), `asp_bound`, `def_weak` &
  diagonal-dominance remark (`main_arXiv.tex:775-793`), `lem_yang` & `lem_error_lip`
  (`main_arXiv.tex:798-814`), `lem_bound_gmrf` & `thm_gmrf_sample` (`main_arXiv.tex:861-901`).
-/
@[expose] public section
namespace Papers.arxiv_2307_13750
open MeasureTheory ProbabilityTheory Real Set
open Function (uncurry curry support mem_support)
open Matrix (vecMulVec)
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace
@[simp] private lemma uncurry_mat {n : Type*} (M : Matrix n n ℝ) (p : n × n) : uncurry M p = M p.1
    p.2 := rfl
private lemma uncurry_sub {n : Type*} (A B : Matrix n n ℝ) :
    uncurry (A - B) = uncurry A - uncurry B := by ext ⟨_, _⟩; rfl
private lemma uncurry_zero {n : Type*} : uncurry (0 : Matrix n n ℝ) = 0 := by ext ⟨_, _⟩; rfl
@[simp] private lemma of_curry_uncurry {n : Type*} (M : Matrix n n ℝ) :
    Matrix.of (curry (uncurry M)) = M := by ext; rfl
/-- Pairwise outer-product sufficient statistic $\phi(x)_{ij} = x_i x_j$ on `EuclideanSpace ℝ n`. -/
def gmrfSuffStat {n : Type*} (x : EuclideanSpace ℝ n) : n × n → ℝ := fun p ↦ x p.1 * x p.2
@[simp] lemma gmrfSuffStat_apply {n : Type*} (x : EuclideanSpace ℝ n) (p : n × n) : gmrfSuffStat x p
    = x p.1 * x p.2 := rfl
/-- Log-partition $A(\Theta) = \frac{|n|}{2}\log(2\pi) - \frac{1}{2}\log\det(\Theta)$. -/
noncomputable def gmrfLogPartition {n : Type*} [Fintype n] [DecidableEq n] (Θ : Matrix n n ℝ) : ℝ :=
  ((Fintype.card n : ℝ) / 2) * log (2 * Real.pi) - (1 / 2) * log Θ.det
lemma gmrfLogPartition_def {n : Type*} [Fintype n] [DecidableEq n] (Θ : Matrix n n ℝ) :
    gmrfLogPartition Θ = ((Fintype.card n : ℝ) / 2) * log (2 * Real.pi) - (1 / 2) * log Θ.det := rfl
/-- For positive-definite $\Theta^\star$, the $\mathcal{N}(0, (\Theta^\star)^{-1})$ density equals
the exponential-family density with $-\frac{1}{2} x x^\top$ and `gmrfLogPartition`. -/
theorem multivariateGaussianPDFReal_inv_eq_expFamilyDensity {n : Type*} [Fintype n] [DecidableEq n]
    {ΘStar : Matrix n n ℝ} (hΘ : ΘStar.PosDef) (x : EuclideanSpace ℝ n) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (ΘStar⁻¹) x = expFamilyDensity (fun y p ↦ -(1
    / 2 : ℝ) * gmrfSuffStat y p) (fun θ ↦ gmrfLogPartition (Matrix.of (curry θ))) (uncurry ΘStar) x
    := by
  have hdet : 0 < ΘStar.det := hΘ.det_pos
  have hquad : ⟪x, ΘStar.toEuclideanLin x⟫ = ∑ p : n × n, ΘStar p.1 p.2 * (x p.1 * x p.2) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]; rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 (ΘStar⁻¹)) x,
    expFamilyDensity_def, of_curry_uncurry, gmrfLogPartition_def, sub_zero,
    Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv ΘStar hdet.ne'.isUnit), Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', rpow_def_of_pos (by positivity : 0 < 2 * Real.pi),
    rpow_def_of_pos (inv_pos.mpr hdet), log_inv, ← exp_add, ← exp_add, hquad]; congr 1
  rw [show (∑ p : n × n, uncurry ΘStar p * (-(1 / 2 : ℝ) * gmrfSuffStat x p)) =
      -(1 / 2 : ℝ) * ∑ p : n × n, ΘStar p.1 p.2 * (x p.1 * x p.2) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring]; ring
/-- For positive-semidefinite $\Sigma^\star$, `meanParam` of `gmrfSuffStat` under
$\mathcal{N}(0, \Sigma^\star)$ equals `uncurry SStar`. -/
theorem meanParam_multivariateGaussian_gmrfSuffStat {n : Type*} [Fintype n] [DecidableEq n] {SStar :
    Matrix n n ℝ} (hS : SStar.PosSemidef) : meanParam (multivariateGaussian 0 SStar) gmrfSuffStat =
    uncurry SStar := by
  ext ⟨i, j⟩; simp only [meanParam_apply, gmrfSuffStat_apply, uncurry_mat]; let f : n →
    EuclideanSpace ℝ n → ℝ := fun k z ↦ z k
  have hm : ∀ k, MemLp (f k) 2 (multivariateGaussian 0 SStar) := fun k ↦ by
    simpa only [f, id_eq, EuclideanSpace.coe_proj] using (IsGaussian.memLp_two_id (μ :=
      multivariateGaussian 0 SStar)).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcov := covariance_eq_sub (hm i) (hm j); have hij := covariance_eval_multivariateGaussian (μ
    := 0) hS i j; have hi0 := TauCeti.Probability.integral_eval_multivariateGaussian 0 SStar i
  have hj0 := TauCeti.Probability.integral_eval_multivariateGaussian 0 SStar j
  simp only [PiLp.zero_apply, f, Pi.mul_apply] at hi0 hj0 hcov hij
  rw [hij, hi0, hj0, mul_zero, sub_zero] at hcov; exact hcov.symm
/-- Sample covariance $\widehat{\Sigma}_{ij} = N^{-1} \sum_{s=1}^N x^{(s)}_i x^{(s)}_j$. -/
noncomputable def gmrfSampleCov {n : Type*} {N : ℕ} (x : Fin N → EuclideanSpace ℝ n) :
    Matrix n n ℝ := Matrix.of fun i j ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, x s i * x s j
@[simp] lemma gmrfSampleCov_apply {n : Type*} {N : ℕ} (x : Fin N → EuclideanSpace ℝ n) (i j : n) :
    gmrfSampleCov x i j = (N : ℝ)⁻¹ * ∑ s : Fin N, x s i * x s j := rfl
/-- The empirical sample covariance `gmrfSampleCov x` is symmetric. -/
theorem gmrfSampleCov_isSymm {n : Type*} {N : ℕ} (x : Fin N → EuclideanSpace ℝ n) :
    (gmrfSampleCov x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gmrfSampleCov_apply, mul_comm (x _ j)]
/-- Uncurrying `gmrfSampleCov` agrees with `empiricalMean gmrfSuffStat`. -/
@[simp] theorem uncurry_gmrfSampleCov_eq_empiricalMean {n : Type*} {N : ℕ} (x : Fin N →
    EuclideanSpace ℝ n) : uncurry (gmrfSampleCov x) = empiricalMean gmrfSuffStat x := by
  ext ⟨_, _⟩; rfl
/-- Maximum diagonal entry $\max_{k \in n} \Sigma_{kk}$ of a nonempty finite square matrix. -/
noncomputable def gmrfMaxDiag {n : Type*} [Fintype n] [Nonempty n] (S : Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ S k k)
@[simp] lemma gmrfMaxDiag_def {n : Type*} [Fintype n] [Nonempty n] (S : Matrix n n ℝ) : gmrfMaxDiag
    S = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ S k k) := rfl
lemma le_gmrfMaxDiag {n : Type*} [Fintype n] [Nonempty n] (S : Matrix n n ℝ) (k : n) :
    S k k ≤ gmrfMaxDiag S := Finset.le_sup' (fun i ↦ S i i) (Finset.mem_univ k)
section QuadraticFormSubGamma
open scoped MatrixOrder Matrix.Norms.L2Operator
private lemma psd_vecMulVec {n : Type*} [Finite n] (u : n → ℝ) : (vecMulVec u u).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm]))
    fun z ↦ (?_ : (∑ a : n, u a * z a) ^ 2 = _).symm.trans_ge (sq_nonneg _)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma trace_vecMulVec_symm {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm) (u : n
    → ℝ) : (vecMulVec u u * S).trace = star u ⬝ᵥ (S *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hS.apply a b]; ring
private lemma subGamma_quarter_quad {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) (u : n → ℝ) {B : ℝ≥0} (htr : (vecMulVec u
    u * S).trace ≤ 4 * (B : ℝ)) {Y : Ω → EuclideanSpace ℝ n} (hY : HasLaw Y (multivariateGaussian 0
    S) P) : HasTwoSidedSubGammaMGF (fun ω ↦ (1 / 4 : ℝ) * (⟪Y ω, (vecMulVec u u).toEuclideanLin (Y
    ω)⟫ - (vecMulVec u u * S).trace)) (2 * B ^ 2) (2 * B) P := by
  set Θ := vecMulVec u u; have hΘ := psd_vecMulVec u; set K := CFC.sqrt S * Θ * CFC.sqrt S
  have hK : K.PosSemidef := by
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq] using
      hΘ.conjTranspose_mul_mul_same (CFC.sqrt S)
  have ht : K.trace ≤ 4 * (B : ℝ) := (hS.trace_sqrt_mul_mul_sqrt Θ).trans_le htr
  have hop : 2 * ‖K‖₊ ≤ 8 * B := NNReal.coe_le_coe.mp (by
    push_cast; linarith [hK.l2_opNorm_le_trace, ht])
  have hnn : toNNReal (Θ * S * Θ * S).trace ≤ 16 * B ^ 2 := toNNReal_le_iff_le_coe.mpr (by
    push_cast; exact (hS.trace_sqrt_mul_mul_sqrt_mul_self Θ).symm.trans_le
      (hK.trace_mul_self_le_trace_sq.trans ((pow_le_pow_left₀ hK.trace_nonneg ht 2).trans_eq
        (by ring))))
  have hsq := (mul_le_mul_of_nonneg_left hnn zero_le_two).trans_eq (by ring : _ = 32 * B ^ 2)
  have hsc := (hasTwoSidedSubGammaMGF_iff.mpr
    ⟨(hY.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian hS hΘ).mono hsq hop,
      ((hY.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian hS hΘ).mono hsq
        (by positivity)).congr (.of_forall fun _ ↦ by simp)⟩).const_mul (1 / 4 : ℝ)
  have hn4 : (‖(1 / 4 : ℝ)‖₊ : ℝ) = 1 / 4 := by push_cast; exact norm_of_nonneg (by norm_num)
  rwa [show ‖(1 / 4 : ℝ)‖₊ ^ 2 * (32 * B ^ 2) = 2 * B ^ 2 by ext; push_cast [hn4]; ring,
    show ‖(1 / 4 : ℝ)‖₊ * (8 * B) = 2 * B by ext; push_cast [hn4]; ring] at hsc
end QuadraticFormSubGamma
private theorem sampleCov_expTail_of_diag_le {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] [Nonempty n] {S : Matrix n n ℝ} (hS :
    S.PosDef) {B : ℝ} (hB : ∀ k : n, S k k ≤ B) {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → EuclideanSpace
    ℝ n} (hI : iIndepFun X P) (hLaw : ∀ s : Fin N, HasLaw (X s) (multivariateGaussian 0 S) P) :
    HasExpTailBound P N (fun ω ↦ uncurry (gmrfSampleCov (fun s ↦ X s ω))) (uncurry S) (1 / (3200 * B
    ^ 2)) 4 (40 * B) := by
  have hBp : 0 < B := by obtain ⟨k₀⟩ := ‹Nonempty n›; exact hS.diag_pos.trans_le (hB k₀)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let Bnn : ℝ≥0 := ⟨B, hBp.le⟩; have hBnn : (Bnn : ℝ) = B := rfl
  have hSym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  refine hasExpTailBound_iff.mpr
    ⟨by positivity, by positivity, by positivity, fun ⟨i, j⟩ δ hδ hδB ↦ ?_⟩
  let u : ℝ → n → ℝ := fun c k ↦ (if k = i then (1 : ℝ) else 0) + c * (if k = j then 1 else 0)
  let Q : ℝ → Matrix n n ℝ := fun c ↦ vecMulVec (u c) (u c)
  have hu : ∀ (c : ℝ) (f : n → ℝ), (∑ k : n, u c k * f k) = f i + c * f j := fun c f ↦ by
    simp_rw [u, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hq : ∀ c : ℝ, star (u c) ⬝ᵥ (S *ᵥ u c) = S i i + c ^ 2 * S j j + 2 * c * S i j := fun c ↦ by
    have hm : ∀ a, (S *ᵥ u c) a = S a i + c * S a j := fun a ↦ by
      simpa only [Matrix.mulVec, dotProduct, mul_comm (S a _)] using hu c (S a)
    simp only [star_trivial, dotProduct, hm]; rw [hu, hSym.apply j i]; ring
  have ht : ∀ c : ℝ, c ^ 2 = 1 → (Q c * S).trace ≤ 4 * (Bnn : ℝ) := fun c hc ↦ by
    rw [trace_vecMulVec_symm hSym, hBnn]; nlinarith [hq c, hq (-c), hB i, hB j, hc,
      hS.posSemidef.dotProduct_mulVec_nonneg (u (-c))]
  let A : (n → ℝ) → Ω → ℝ := fun v ω ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, (1 / 4 : ℝ) * (⟪X s ω, (vecMulVec v
    v).toEuclideanLin (X s ω)⟫ - (vecMulVec v v * S).trace)
  have htail : ∀ v, (vecMulVec v v * S).trace ≤ 4 * (Bnn : ℝ) →
      P.real {ω | δ / 2 ≤ |A v ω|} ≤ 2 * exp (-(1 / (3200 * B ^ 2)) * (N : ℝ) * δ ^ 2) := by
    intro v htr; let Θ := vecMulVec v v; let g : EuclideanSpace ℝ n → ℝ := fun x ↦ (1 / 4 : ℝ) *
      (⟪x, Θ.toEuclideanLin x⟫ - (Θ * S).trace); have hgm : Measurable g := measurable_const.mul
      ((Continuous.inner continuous_id Θ.toEuclideanLin.toContinuousLinearMap.continuous).sub
      continuous_const).measurable; have hsg := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun (hI.comp
      (fun _ ↦ g) (fun _ ↦ hgm)) (s := Finset.univ) fun s _ ↦ subGamma_quarter_quad hS.posSemidef v
      htr (hLaw s)).mono (v' := N • (2 * Bnn ^ 2)) (c' := 2 * Bnn) (by simp) (Finset.sup_le fun _ _
      ↦ le_rfl)
    refine ((hsg.const_mul (N : ℝ)⁻¹).measureReal_abs_ge_le (t := δ / 2) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two)
    push_cast [hBnn]; rw [norm_of_nonneg (inv_nonneg.mpr hNp.le), nsmul_eq_mul, neg_div]
    have hden : 2 * ((N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (2 * B ^ 2)) + (N : ℝ)⁻¹ * (2 * B) * (δ / 2)) ≤
        800 * B ^ 2 / (N : ℝ) := (by field_simp [hNp.ne']; ring :
      _ = (4 * B ^ 2 + 2 * B * δ) / (N : ℝ)).trans_le (div_le_div_of_nonneg_right (by nlinarith)
        hNp.le)
    linarith [(by field_simp [hBp.ne', hNp.ne']; ring : (1 / (3200 * B ^ 2)) * (N : ℝ) * δ ^ 2 = (δ
      / 2) ^ 2 / (800 * B ^ 2 / (N : ℝ))).trans_le (div_le_div_of_nonneg_left (by positivity) (by
      positivity) hden)]
  set sij : ℝ := uncurry S (i, j); have hsij : S i j = sij := rfl
  have hpol : ∀ x : EuclideanSpace ℝ n, (1 / 4 : ℝ) * (⟪x, (Q 1).toEuclideanLin x⟫ -
      (Q 1 * S).trace) - (1 / 4 : ℝ) * (⟪x, (Q (-1)).toEuclideanLin x⟫ - (Q (-1) * S).trace) =
      x i * x j - sij := fun x ↦ by
    have hin : ∀ c : ℝ, ⟪x, (Q c).toEuclideanLin x⟫ = (x i + c * x j) ^ 2 := fun c ↦ by
      rw [← hu c x]; simp only [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hin 1, hin (-1), trace_vecMulVec_symm hSym, trace_vecMulVec_symm hSym, hq 1, hq (-1), hsij]
    ring
  have hsub : {ω | δ ≤ |uncurry (gmrfSampleCov (fun s ↦ X s ω)) (i, j) - sij|} ⊆
      {ω | δ / 2 ≤ |A (u 1) ω|} ∪ {ω | δ / 2 ≤ |A (u (-1)) ω|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union, uncurry_mat, gmrfSampleCov_apply] at hω ⊢
    have hdiff : (N : ℝ)⁻¹ * (∑ s : Fin N, X s ω i * X s ω j) - sij = A (u 1) ω - A (u (-1)) ω := by
      have hs := (Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ ↦ hpol (X s ω)).trans (by rw
        [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]); dsimp only [A]; rw [← mul_sub, ← Finset.sum_sub_distrib, hs]
      field_simp [hNp.ne']
    rw [hdiff] at hω; by_contra hn; push Not at hn; linarith [abs_sub (A (u 1) ω) (A (u (-1)) ω)]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (htail (u 1) (ht 1 (one_pow 2))) (htail (u (-1)) (ht (-1) (by norm_num)))).trans_eq
      (by ring)))
/-- For $N \ge 1$ independent $\mathcal{N}(0, \Sigma^\star)$ samples with positive-definite
$\Sigma^\star$ and $M = \max_k \Sigma^\star_{kk}$, `gmrfSampleCov` satisfies `HasExpTailBound` with
$c = 1 / (3200 M^2)$, $c' = 4$, and $v = 40 M$. -/
theorem gmrfSampleCov_hasExpTailBound {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] [Nonempty n] {SStar : Matrix n n ℝ} (hS :
    SStar.PosDef) {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → EuclideanSpace ℝ n} (hIndep : iIndepFun X P)
    (hLaw : ∀ s : Fin N, HasLaw (X s) (multivariateGaussian 0 SStar) P) : HasExpTailBound P N (fun ω
    ↦ uncurry (gmrfSampleCov (fun s ↦ X s ω))) (uncurry SStar) (1 / (3200 * gmrfMaxDiag SStar ^ 2))
    4 (40 * gmrfMaxDiag SStar) :=
  sampleCov_expTail_of_diag_le hS (le_gmrfMaxDiag SStar) hN hIndep hLaw
open scoped Matrix.Norms.Operator
/-- Off-diagonal matrix soft-thresholding $\mathrm{ST}_\nu(M)$ applying `Real.softThreshold ν` off
the diagonal and preserving diagonal entries. -/
noncomputable def matrixSoftThreshold {n : Type*} [DecidableEq n] (ν : ℝ) (M : Matrix n n ℝ) :
    Matrix n n ℝ := Matrix.of fun i j ↦ if i = j then M i j else Real.softThreshold ν (M i j)
@[simp] lemma matrixSoftThreshold_apply {n : Type*} [DecidableEq n] (ν : ℝ) (M : Matrix n n ℝ) (i j
    : n) : matrixSoftThreshold ν M i j = if i = j then M i j else Real.softThreshold ν (M i j) :=
    rfl
lemma matrixSoftThreshold_offDiag {n : Type*} [DecidableEq n] (ν : ℝ) (M : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : matrixSoftThreshold ν M i j = Real.softThreshold ν (M i j) := by
  simp [matrixSoftThreshold_apply, hij]
/-- Off-diagonal soft-thresholding preserves matrix symmetry. -/
theorem matrixSoftThreshold_isSymm {n : Type*} [DecidableEq n] (ν : ℝ) {M : Matrix n n ℝ} (hM :
    M.IsSymm) : (matrixSoftThreshold ν M).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.transpose_apply, matrixSoftThreshold_apply, hij, Ne.symm hij, hM.apply i j]
/-- Approximate backward mapping $\widetilde{F}^*(\Sigma) = [\mathrm{ST}_\nu(\Sigma)]^{-1}$. -/
noncomputable def gmrfApproxBackward {n : Type*} [Fintype n] [DecidableEq n] (ν : ℝ)
    (M : Matrix n n ℝ) : Matrix n n ℝ := (matrixSoftThreshold ν M)⁻¹
lemma gmrfApproxBackward_def {n : Type*} [Fintype n] [DecidableEq n] (ν : ℝ) (M : Matrix n n ℝ) :
    gmrfApproxBackward ν M = (matrixSoftThreshold ν M)⁻¹ := rfl
/-- Bounded-norm condition on positive-definite $\Theta^\star$ and $\Sigma^\star =
(\Theta^\star)^{-1}$: $\|\Theta^\star\|_\infty \le \kappa_1$,
$\kappa_2 \|w\|_\infty \le \|\Sigma^\star w\|_\infty$, and
$\|\Sigma^\star\|_{\infty/\infty} \le \kappa_3$ ($\kappa_1, \kappa_3 \ge 1$,
$0 < \kappa_2 \le 1$). -/
def HasGMRFBoundedNorm {n : Type*} [Fintype n] [DecidableEq n] (κ₁ κ₂ κ₃ : ℝ) (ΘStar SStar : Matrix
    n n ℝ) : Prop :=
  ΘStar.PosDef ∧ SStar = ΘStar⁻¹ ∧ 1 ≤ κ₁ ∧ 0 < κ₂ ∧ κ₂ ≤ 1 ∧ 1 ≤ κ₃ ∧
    ‖ΘStar‖ ≤ κ₁ ∧ (∀ w : n → ℝ, κ₂ * ‖w‖ ≤ ‖SStar *ᵥ w‖) ∧ ‖uncurry SStar‖ ≤ κ₃
@[simp] lemma hasGMRFBoundedNorm_iff {n : Type*} [Fintype n] [DecidableEq n] {κ₁ κ₂ κ₃ : ℝ} {ΘStar
    SStar : Matrix n n ℝ} : HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar SStar ↔ ΘStar.PosDef ∧ SStar = ΘStar⁻¹
    ∧ 1 ≤ κ₁ ∧ 0 < κ₂ ∧ κ₂ ≤ 1 ∧ 1 ≤ κ₃ ∧ ‖ΘStar‖ ≤ κ₁ ∧ (∀ w : n → ℝ, κ₂ * ‖w‖ ≤ ‖SStar *ᵥ w‖) ∧
    ‖uncurry SStar‖ ≤ κ₃ := Iff.rfl
/-- $(s, r)$-weak sparsity ($s \ge 0$, $0 \le r < 1$), bounding each row's `temporalPenalty r` sum
by $s$. -/
def IsWeaklySparse {n : Type*} [Fintype n] (s r : ℝ) (S : Matrix n n ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ r ∧ r < 1 ∧ ∀ i : n, (∑ j : n, temporalPenalty r (S i j)) ≤ s
@[simp] lemma isWeaklySparse_iff {n : Type*} [Fintype n] {s r : ℝ} {S : Matrix n n ℝ} :
    IsWeaklySparse s r S ↔ 0 ≤ s ∧ 0 ≤ r ∧ r < 1 ∧ ∀ i : n, (∑ j : n, temporalPenalty r (S i j)) ≤ s
    := Iff.rfl
private lemma opNorm_le_of_row_sum {n : Type*} [Fintype n] {M : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : n, (∑ j : n, |M i j|) ≤ C) : ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]; refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
    NNReal.coe_le_coe.mp ?_)).trans_eq (NNReal.coe_mk C hC); rw [NNReal.coe_mk, NNReal.coe_sum]
  simpa only [coe_nnNorm, norm_eq_abs] using hrow i
private lemma row_sum_le_opNorm {n : Type*} [Fintype n] (M : Matrix n n ℝ) (i : n) : (∑ j : n, |M i
    j|) ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]; simpa [norm_eq_abs] using NNReal.coe_le_coe.mpr (Finset.le_sup (f
    := fun k : n ↦ ∑ j : n, ‖M k j‖₊) (Finset.mem_univ i))
private lemma norm_uncurry_mul_mul_le {n : Type*} [Fintype n] (A M B : Matrix n n ℝ) : ‖uncurry (A *
    M * B)‖ ≤ ‖A‖ * ‖Bᵀ‖ * ‖uncurry M‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨i, j⟩ ↦ by
    let u : n → ℝ := M *ᵥ Bᵀ j
    have hu : ‖u‖ ≤ ‖uncurry M‖ * ‖Bᵀ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (uncurry M) (k, l))
          (abs_nonneg _)))).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
            (row_sum_le_opNorm Bᵀ j) (norm_nonneg _)))
    have hij : (A * M * B) i j = (A *ᵥ u) i := by
      simp only [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (congr_arg norm hij).trans_le ((norm_le_pi_norm (A *ᵥ u) i).trans
      ((Matrix.linfty_opNorm_mulVec A u).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg
        _)).trans_eq (by ring))))
private lemma rpow_sub_le {ν b r : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hr : r < 1) (h : ν ≤ b ^ (1 / (1 -
    r))) : ν ^ (1 - r) ≤ b := by
  simpa [← rpow_mul hb, inv_mul_cancel₀ (sub_pos.mpr hr).ne'] using rpow_le_rpow hν.le h
    (sub_pos.mpr hr).le
/-- General $\ell_\infty$ operator-norm error bound for off-diagonal soft-thresholding around an
$(s, r)$-weakly sparse matrix $\Sigma^\star$ when $0 < \nu$, $0 \le \alpha \le \nu / 2$, and
$\|\Sigma - \Sigma^\star\|_{\infty/\infty} \le \alpha$. -/
theorem matrixSoftThreshold_opNorm_sub_le_general {n : Type*} [Fintype n] [DecidableEq n] {s r ν α :
    ℝ} {S SStar : Matrix n n ℝ} (hSparse : IsWeaklySparse s r SStar) (hν : 0 < ν) (hα₀ : 0 ≤ α) (hα
    : α ≤ ν / 2) (hDiff : ‖uncurry (S - SStar)‖ ≤ α) : ‖matrixSoftThreshold ν S - SStar‖ ≤ 3 * s * ν
    ^ (1 - r) + 2 * s * ν ^ (-r) * α + α := by
  obtain ⟨hs, hr₀, hr₁, hrow⟩ := hSparse; have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hb : ∀ x, |softThreshold ν x - x| ≤ temporalPenalty r x * ν ^ (1 - r) := fun x ↦ by
    rcases hr₀.eq_or_lt with rfl | hr
    · by_cases hx0 : x = 0
      · simp [hx0, softThreshold_zero_right_of_nonneg hν.le]
      · simpa [temporalPenalty_zero_left_of_ne_zero hx0] using abs_softThreshold_sub_self_le hν.le x
    · rw [temporalPenalty_of_pos hr]; rcases le_or_gt |x| ν with hle | hgt
      · rw [softThreshold_of_abs_le hle, zero_sub, abs_neg]
        exact (by rw [← rpow_add' (abs_nonneg x) (by linarith), add_sub_cancel, rpow_one] :
          |x| = |x| ^ r * |x| ^ (1 - r)).trans_le (mul_le_mul_of_nonneg_left
            (rpow_le_rpow (abs_nonneg x) hle h1r.le) (by positivity))
      · exact (abs_softThreshold_sub_self_le hν.le x).trans
          ((by rw [← rpow_add hν, add_sub_cancel, rpow_one] : ν = ν ^ r * ν ^ (1 - r)).trans_le
            (mul_le_mul_of_nonneg_right (rpow_le_rpow hν.le hgt.le hr.le) (by positivity)))
  have hp : ∀ x y, |y - x| ≤ α →
      |softThreshold ν y - softThreshold ν x| ≤ (2 * ν ^ (-r) * α) * temporalPenalty r x :=
    fun x y hyx ↦ by
      rcases le_or_gt |x| (ν / 2) with hs1 | hl1
      · have hy : |y| ≤ ν := by have ht := abs_add_le x (y - x); rw [add_sub_cancel] at ht; linarith
        rw [softThreshold_of_abs_le (hs1.trans (by linarith)), softThreshold_of_abs_le hy, sub_self,
          abs_zero]; exact mul_nonneg (by positivity) (temporalPenalty_nonneg hr₀ x)
      · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hl1; linarith
        have h1 : 1 ≤ 2 * ν ^ (-r) * temporalPenalty r x := by
          rcases hr₀.eq_or_lt with rfl | hr
          · rw [temporalPenalty_zero_left_of_ne_zero hx0, neg_zero, rpow_zero]; norm_num
          · rw [temporalPenalty_of_pos hr]
            have ha : 1 ≤ (2 * |x| / ν) ^ r := one_le_rpow ((le_div_iff₀ hν).mpr (by linarith))
              hr.le
            have h2 : (2 : ℝ) ^ r ≤ 2 := by
              simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr₁.le
            rw [div_eq_mul_inv, mul_rpow (by positivity) (by positivity), mul_rpow zero_le_two
              (abs_nonneg x), ← rpow_neg_one, ← rpow_mul hν.le, neg_one_mul] at ha; exact ha.trans
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by
              positivity)).trans_eq (by ring))
        nlinarith [(abs_softThreshold_sub_softThreshold_le hν.le y x).trans hyx]
  refine opNorm_le_of_row_sum (by positivity) fun i ↦ ?_
  have he : ∀ j, |S i j - SStar i j| ≤ α := fun j ↦
    (norm_le_pi_norm (uncurry (S - SStar)) (i, j)).trans hDiff
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |(matrixSoftThreshold ν S - SStar) i j|)
    (Finset.mem_univ i)]
  have hd : |(matrixSoftThreshold ν S - SStar) i i| ≤ α := by simpa using he i
  have hoff : (∑ j ∈ Finset.univ.erase i, |(matrixSoftThreshold ν S - SStar) i j|) ≤
      (2 * ν ^ (-r) * α + ν ^ (1 - r)) * s := (Finset.sum_le_sum fun j hj ↦ (by
    simp only [Matrix.sub_apply, matrixSoftThreshold_offDiag ν S (Finset.mem_erase.mp hj).1.symm]
    have ht := abs_add_le (softThreshold ν (S i j) - softThreshold ν (SStar i j))
      (softThreshold ν (SStar i j) - SStar i j)
    rw [sub_add_sub_cancel] at ht; linarith [hp (SStar i j) (S i j) (he j),
      hb (SStar i j)])).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (by positivity)
      (temporalPenalty_nonneg hr₀ _)).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (hrow i) (by positivity))))
  linarith [show 0 ≤ s * ν ^ (1 - r) by positivity]
private lemma le_weakSparse {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {κ₁ κ₂ κ₃ s r : ℝ}
    {Θ S : Matrix n n ℝ} (hB : HasGMRFBoundedNorm κ₁ κ₂ κ₃ Θ S) (hSp : IsWeaklySparse s r S) : κ₂ ≤
    s ∧ κ₂ ^ r ≤ s := by
  obtain ⟨_, _, _, hκ₂, hκ₂1, _, _, hmv, _⟩ := hB; obtain ⟨k₀⟩ := ‹Nonempty n›; obtain ⟨_, hr₀, hr₁,
    hrow⟩ := hSp; have h1r : 0 < 1 - r := sub_pos.mpr hr₁; obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ∑ j : n, |S i j|; set R : ℝ := ∑ j : n,
    |S i₀ j|
  have hκR : κ₂ ≤ R := by
    have h1 := (hmv (Pi.single k₀ 1)).trans (Matrix.linfty_opNorm_mulVec S (Pi.single k₀ 1))
    rw [Pi.norm_single, norm_one, mul_one, mul_one] at h1
    exact h1.trans (opNorm_le_of_row_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun i ↦ hi₀ ▸ Finset.le_sup' (fun k ↦ ∑ j : n, |S k j|) (Finset.mem_univ i))
  have hRp : 0 < R := hκ₂.trans_le hκR
  have hκrs : κ₂ ^ r ≤ s := by
    rcases hr₀.eq_or_lt with rfl | hr
    · have ⟨j₀, hj₀⟩ : ∃ j₀ : n, S i₀ j₀ ≠ 0 := by
        by_contra ha; push Not at ha; linarith [show R = 0 from Finset.sum_eq_zero fun j _ ↦ by
          simp [ha j]]
      simpa using (temporalPenalty_zero_left_of_ne_zero hj₀).symm.trans_le
        ((Finset.single_le_sum (fun _ _ ↦ temporalPenalty_nonneg le_rfl _)
          (Finset.mem_univ j₀)).trans (hrow i₀))
    · have ht : ∀ j : n, |S i₀ j| ≤ |S i₀ j| ^ r * R ^ (1 - r) := fun j ↦
        (by rw [← rpow_add' (abs_nonneg _) (by linarith), add_sub_cancel, rpow_one] :
          |S i₀ j| = _).trans_le (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
            (Finset.single_le_sum (f := fun k ↦ |S i₀ k|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j)) h1r.le) (by positivity))
      have hsum : R ≤ s * R ^ (1 - r) := (Finset.sum_le_sum fun j _ ↦ ht j).trans ((by
        rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ ↦
          (temporalPenalty_of_pos hr _).symm :
            _ = (∑ j : n, temporalPenalty r (S i₀ j)) * R ^ (1 - r)).trans_le
              (mul_le_mul_of_nonneg_right (hrow i₀) (by positivity)))
      exact (rpow_le_rpow hκ₂.le hκR hr.le).trans (le_of_mul_le_mul_right ((by rw [← rpow_add hRp,
        add_sub_cancel, rpow_one] : R ^ r * R ^ (1 - r) = R).trans_le hsum) (rpow_pos_of_pos hRp _))
  exact ⟨(by simpa using rpow_le_rpow_of_exponent_ge hκ₂ hκ₂1 hr₁.le : κ₂ ≤ κ₂ ^ r).trans hκrs,
    hκrs⟩
/-- Under `HasGMRFBoundedNorm`, `IsWeaklySparse`, and $0 < \nu \le (\kappa_2 / (20 s))^{1 / (1 -
r)}$ on a nonempty index set, $1 \le s \nu^{-r}$ holds automatically. -/
theorem one_le_mul_rpow_neg_of_hasGMRFBoundedNorm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty
    n] {κ₁ κ₂ κ₃ s r ν : ℝ} {ΘStar SStar : Matrix n n ℝ} (hBound : HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar
    SStar) (hSparse : IsWeaklySparse s r SStar) (hν : 0 < ν) (hν_hi : ν ≤ (κ₂ / (20 * s)) ^ (1 / (1
    - r))) : 1 ≤ s * ν ^ (-r) := by
  obtain ⟨hκs, hκrs⟩ := le_weakSparse hBound hSparse; have hκ₂ : 0 < κ₂ := hBound.2.2.2.1; have hs :
    0 < s := hκ₂.trans_le hκs
  have h1r : 0 < 1 - r := sub_pos.mpr hSparse.2.2.1; rcases hSparse.2.1.eq_or_lt with rfl | hr
  · simpa using hκrs
  · have hpow := rpow_sub_le hν (by positivity) hSparse.2.2.1 hν_hi
    have hsν : s * ν ^ (1 - r) ≤ κ₂ := by
      have := mul_le_mul_of_nonneg_left (hpow.trans (div_le_div_of_nonneg_left hκ₂.le hs (by
        linarith))) hs.le; rwa [mul_div_cancel₀ _ hs.ne'] at this
    have hrs := rpow_le_rpow (by positivity) hsν hr.le; rw [mul_rpow hs.le (by positivity), ←
      rpow_mul hν.le, mul_comm (1 - r) r, rpow_mul hν.le] at hrs; have hp := rpow_le_rpow (by
      positivity) (le_of_mul_le_mul_left (hrs.trans (hκrs.trans_eq (by rw [← rpow_add hs,
      add_sub_cancel, rpow_one]))) (rpow_pos_of_pos hs r)) (one_div_pos.mpr h1r).le; rw [← rpow_mul
      (by positivity), ← rpow_mul hs.le, mul_one_div_cancel h1r.ne', rpow_one, rpow_one] at hp
    exact (by rw [← rpow_add hν, add_neg_cancel, rpow_zero] : (1 : ℝ) = ν ^ r * ν ^ (-r)).trans_le
      (mul_le_mul_of_nonneg_right hp (by positivity))
/-- Under `IsWeaklySparse s r SStar`, $0 < \nu$, $0 \le \alpha \le \nu / 2$,
$\|\Sigma - \Sigma^\star\|_{\infty/\infty} \le \alpha$, and $1 \le s \nu^{-r}$,
$\|\mathrm{ST}_\nu(\Sigma) - \Sigma^\star\|_\infty \le 5 s \nu^{1 - r} + 3 s \nu^{-r} \alpha$. -/
theorem matrixSoftThreshold_opNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n] {s r ν α : ℝ} {S
    SStar : Matrix n n ℝ} (hSparse : IsWeaklySparse s r SStar) (hν : 0 < ν) (hα₀ : 0 ≤ α) (hα : α ≤
    ν / 2) (hDiff : ‖uncurry (S - SStar)‖ ≤ α) (h1 : 1 ≤ s * ν ^ (-r)) : ‖matrixSoftThreshold ν S -
    SStar‖ ≤ 5 * s * ν ^ (1 - r) + 3 * s * ν ^ (-r) * α := by
  have hgen := matrixSoftThreshold_opNorm_sub_le_general hSparse hν hα₀ hα hDiff
  have hs : 0 ≤ s := hSparse.1; nlinarith [show 0 ≤ s * ν ^ (1 - r) by positivity]
/-- Under `HasGMRFBoundedNorm`, `IsWeaklySparse`, and $0 < \nu \le (\kappa_2 / (20 s))^{1 / (1 -
r)}$, on the symmetric ball of radius $\alpha = \min(\kappa_2 \nu^r / (24 s), \nu / 2)$:
$\mathrm{ST}_\nu(\Sigma)$ is invertible with inverse $\ell_\infty$ norm $\le 2 / \kappa_2$, bias is
$\le (2 \kappa_1 / \kappa_2) \nu$, and `gmrfApproxBackward ν` is $(4 / \kappa_2^2, \alpha)$-locally
Lipschitz. -/
theorem gmrfApproxBackward_bias_and_lip {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {κ₁ κ₂ κ₃ s r ν : ℝ} {ΘStar SStar : Matrix n n ℝ}
    (hBound : HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar SStar) (hSparse : IsWeaklySparse s r SStar)
    (hν : 0 < ν) (hν_hi : ν ≤ (κ₂ / (20 * s)) ^ (1 / (1 - r))) :
    let α := min (κ₂ * ν ^ r / (24 * s)) (ν / 2)
    (∀ S : Matrix n n ℝ, S.IsSymm → ‖uncurry (S - SStar)‖ ≤ α →
      IsUnit (matrixSoftThreshold ν S) ∧ ‖(matrixSoftThreshold ν S)⁻¹‖ ≤ 2 / κ₂) ∧
    ‖uncurry (ΘStar - gmrfApproxBackward ν SStar)‖ ≤ (2 * κ₁ / κ₂) * ν ∧
    IsLocallyLipschitzBackMap {μ | (Matrix.of (curry μ)).IsSymm} (uncurry SStar) (4 / κ₂ ^ 2) α
      (fun μ ↦ uncurry (gmrfApproxBackward ν (Matrix.of (curry μ)))) := by
  intro α; obtain ⟨hκs, _⟩ := le_weakSparse hBound hSparse; have h1 :=
    one_le_mul_rpow_neg_of_hasGMRFBoundedNorm hBound hSparse hν hν_hi; obtain ⟨hΘ, hS_eq, _, hκ₂, _,
    _, hΘ_op, hmv, _⟩ := hBound; have hs : 0 < s := hκ₂.trans_le hκs; have hα : 0 < α := lt_min (by
    positivity) (by positivity); have hΘS : ΘStar * SStar = 1 := hS_eq ▸ Matrix.mul_nonsing_inv
    ΘStar hΘ.det_pos.ne'.isUnit; have hSΘ : SStar * ΘStar = 1 := hS_eq ▸ Matrix.nonsing_inv_mul
    ΘStar hΘ.det_pos.ne'.isUnit; have hSu : IsUnit SStar := isUnit_iff_exists_inv.mpr ⟨ΘStar, hSΘ⟩
  have hSi : ‖SStar⁻¹‖ ≤ 1 / κ₂ := by
    rw [Matrix.inv_eq_right_inv hSΘ]; refine opNorm_le_of_row_sum (by positivity) fun i ↦ ?_; let v
      : n → ℝ := fun j ↦ if 0 ≤ ΘStar i j then 1 else -1
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      by_cases h : 0 ≤ ΘStar i j <;> simp [v, h]
    have hSv : SStar *ᵥ (ΘStar *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hSΘ, Matrix.one_mulVec]
    have hrw : (∑ j : n, |ΘStar i j|) = (ΘStar *ᵥ v) i := Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : 0 ≤ ΘStar i j <;> simp [v, h, abs_of_nonneg, abs_of_neg, not_le.mp]
    exact (hrw.trans_le (le_abs_self _)).trans ((norm_le_pi_norm (ΘStar *ᵥ v) i).trans
      ((le_div_iff₀' hκ₂).mpr ((hmv _).trans ((congr_arg norm hSv).trans_le hv))))
  have hinv : ∀ S : Matrix n n ℝ, ‖uncurry (S - SStar)‖ ≤ α →
      IsUnit (matrixSoftThreshold ν S) ∧ ‖(matrixSoftThreshold ν S)⁻¹‖ ≤ 2 / κ₂ := fun S hD ↦ by
    set E := matrixSoftThreshold ν S - SStar; have hEl := matrixSoftThreshold_opNorm_sub_le hSparse
      hν hα.le (min_le_right _ _) hD h1; have hp := rpow_sub_le hν (by positivity) hSparse.2.2.1
      hν_hi; have ht1 : 5 * s * ν ^ (1 - r) ≤ κ₂ / 4 := (mul_le_mul_of_nonneg_left hp (by
      positivity)).trans_eq (by field_simp [hs.ne']; ring)
    have ht2 : 3 * s * ν ^ (-r) * α ≤ κ₂ / 8 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by
        rw [show 3 * s * ν ^ (-r) * (κ₂ * ν ^ r / (24 * s)) = (3 * s / (24 * s)) * κ₂ *
          (ν ^ (-r) * ν ^ r) by ring, ← rpow_add hν, neg_add_cancel, rpow_zero]
        field_simp [hs.ne']; ring)
    have hpr : ‖SStar⁻¹‖ * ‖E‖ ≤ 1 / 2 := (mul_le_mul hSi (by linarith : ‖E‖ ≤ κ₂ / 2)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hκ₂.ne']); obtain ⟨hu, hop⟩ :=
      Matrix.isUnit_add_and_linfty_opNorm_inv_le hSu (hpr.trans_lt (by norm_num))
    have hse : SStar + E = matrixSoftThreshold ν S := add_sub_cancel SStar _; rw [hse] at hu; exact
      ⟨hu, (by rw [hse] : ‖(matrixSoftThreshold ν S)⁻¹‖ = ‖(SStar + E)⁻¹‖).trans_le (hop.trans
      ((div_le_div₀ (by positivity) hSi (by norm_num)
        (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖SStar⁻¹‖ * ‖E‖)).trans_eq (by ring)))⟩
  have hdif : ∀ {A B Ai : Matrix n n ℝ}, Ai * A = 1 → IsUnit B → B.IsSymm → ‖uncurry (Ai - B⁻¹)‖ ≤
      ‖Ai‖ * ‖B⁻¹‖ * ‖uncurry (B - A)‖ := fun {A B Ai} hAA hBu hBs ↦ by
    have hm := norm_uncurry_mul_mul_le Ai (B - A) B⁻¹
    rwa [Matrix.transpose_nonsing_inv, hBs.eq, show Ai * (B - A) * B⁻¹ = Ai - B⁻¹ by
      rw [Matrix.mul_sub, hAA, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hBu), Matrix.mul_one]] at hm
  have hSym : SStar.IsSymm := Matrix.isHermitian_iff_isSymm.mp (hS_eq ▸ hΘ.inv).isHermitian
  refine ⟨fun S _ hD ↦ hinv S hD, ?_, isLocallyLipschitzBackMap_iff.mpr ⟨by positivity, hα, ?_⟩⟩
  · obtain ⟨hBu, hBo⟩ := hinv SStar (by rw [sub_self, uncurry_zero, norm_zero]; exact hα.le)
    have hsh : ‖uncurry (matrixSoftThreshold ν SStar - SStar)‖ ≤ ν :=
      (pi_norm_le_iff_of_nonneg hν.le).mpr fun ⟨i, j⟩ ↦ by
        by_cases hij : i = j <;> simp [hij, matrixSoftThreshold_apply, hν.le,
          abs_softThreshold_sub_self_le]
    rw [gmrfApproxBackward_def]; exact (hdif hΘS hBu (matrixSoftThreshold_isSymm ν hSym)).trans
      ((mul_le_mul (mul_le_mul hΘ_op hBo (norm_nonneg _) (by positivity)) hsh (norm_nonneg _) (by
      positivity)).trans_eq (by ring))
  · intro μ _ hμb μ' hμ' hμ'b; set S := Matrix.of (curry μ); set S' := Matrix.of (curry μ')
    obtain ⟨hBu, hBo⟩ := hinv S (by rwa [uncurry_sub]); obtain ⟨hBu', hBo'⟩ := hinv S' (by
      rwa [uncurry_sub])
    have hst : ‖uncurry (matrixSoftThreshold ν S' - matrixSoftThreshold ν S)‖ ≤ ‖μ - μ'‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨i, j⟩ ↦ by
        have hij_le : |S' i j - S i j| ≤ ‖μ - μ'‖ :=
          abs_sub_comm (S i j) (S' i j) ▸ norm_le_pi_norm (μ - μ') (i, j)
        by_cases hij : i = j
        · subst hij; simpa using hij_le
        · simpa [hij, matrixSoftThreshold_apply] using
            (abs_softThreshold_sub_softThreshold_le hν.le (S' i j) (S i j)).trans hij_le
    rw [gmrfApproxBackward_def, gmrfApproxBackward_def, ← uncurry_sub]
    exact (hdif (Matrix.nonsing_inv_mul _ ((matrixSoftThreshold ν S).isUnit_iff_isUnit_det.mp hBu))
      hBu' (matrixSoftThreshold_isSymm ν hμ')).trans ((mul_le_mul (mul_le_mul hBo hBo'
      (norm_nonneg _) (by positivity)) hst (norm_nonneg _) (by positivity)).trans_eq (by ring))
/-- Sample-size prefactor $\mathcal{N}_{\mathrm{g}} = (480 \kappa_3)^2 (20 s / \kappa_2)^{2 / (1 -
r)}$ for high-probability GMRF backward-mapping concentration. -/
noncomputable def gmrfSampleThreshold (κ₂ κ₃ s r : ℝ) : ℝ :=
  (480 * κ₃) ^ 2 * (20 * s / κ₂) ^ (2 / (1 - r))
lemma gmrfSampleThreshold_def (κ₂ κ₃ s r : ℝ) : gmrfSampleThreshold κ₂ κ₃ s r = (480 * κ₃) ^ 2 * (20
    * s / κ₂) ^ (2 / (1 - r)) := rfl
/-- Estimation-error prefactor $\mathcal{E}_{\mathrm{g}} = 960 \kappa_3 (\kappa_1 + 1) / \kappa_2^2$
for the soft-thresholded GMRF backward mapping. -/
noncomputable def gmrfErrorConst (κ₁ κ₂ κ₃ : ℝ) : ℝ := 960 * κ₃ * (κ₁ + 1) / κ₂ ^ 2
lemma gmrfErrorConst_def (κ₁ κ₂ κ₃ : ℝ) : gmrfErrorConst κ₁ κ₂ κ₃ = 960 * κ₃ * (κ₁ + 1) / κ₂ ^ 2 :=
    rfl
private lemma gmrf_good_event {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n) {κ₁ κ₂ κ₃ s r :
    ℝ} {Θ S : Matrix n n ℝ} (hB : HasGMRFBoundedNorm κ₁ κ₂ κ₃ Θ S) (hSp : IsWeaklySparse s r S)
    {N : ℕ} (hN : gmrfSampleThreshold κ₂ κ₃ s r * log (Fintype.card n) ≤ (N : ℝ)) {X : Fin N → Ω →
    EuclideanSpace ℝ n} (hI : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) (multivariateGaussian 0 S) P)
    : let ν := 480 * κ₃ * sqrt (log (Fintype.card n) / (N : ℝ))
    ∃ E : Set Ω, NullMeasurableSet E P ∧ 1 - 4 * (Fintype.card n : ℝ) ^ (-15 : ℝ) ≤ P.real E ∧ E ⊆
      {ω | IsUnit (matrixSoftThreshold ν (gmrfSampleCov (fun k ↦ X k ω))) ∧ ‖uncurry (Θ -
        gmrfApproxBackward ν (gmrfSampleCov (fun k ↦ X k ω)))‖ ≤ gmrfErrorConst κ₁ κ₂ κ₃ *
          sqrt (log (Fintype.card n) / (N : ℝ))} := by
  intro ν; have : Nonempty n := Fintype.card_pos_iff.mp (by omega); obtain ⟨hκs, _⟩ := le_weakSparse
    hB hSp; have ⟨hΘ, hS_eq, hκ₁, hκ₂, hκ₂1, hκ₃, _, _, hSi⟩ := hB; have hs : 0 < s := hκ₂.trans_le
    hκs; have h1r : 0 < 1 - r := sub_pos.mpr hSp.2.2.1; set d : ℝ := (Fintype.card n : ℝ); have hd2
    : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hn; have hld : 0 < log d := log_pos (by linarith)
  have hNg : 0 < gmrfSampleThreshold κ₂ κ₃ s r := by rw [gmrfSampleThreshold_def]; positivity
  have hNp : 0 < (N : ℝ) := (mul_pos hNg hld).trans_le hN; have hνd : ν = 480 * κ₃ * sqrt (log d /
    (N : ℝ)) := rfl; have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hNp)
  have hν : 0 < ν := by positivity
  have hν_hi : ν ≤ (κ₂ / (20 * s)) ^ (1 / (1 - r)) := (sq_le_sq₀ hν.le (by positivity)).mp (by
    have hdiv : log d / (N : ℝ) ≤ 1 / gmrfSampleThreshold κ₂ κ₃ s r := by
      rw [div_le_div_iff₀ hNp hNg]; linarith
    exact (by rw [hνd, mul_pow, sq_sqrt (by positivity)] : ν ^ 2 = _).trans_le
      ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by
        rw [gmrfSampleThreshold_def, show ((κ₂ / (20 * s)) ^ (1 / (1 - r))) ^ 2 =
          (κ₂ / (20 * s)) ^ (2 / (1 - r)) by rw [sq, ← rpow_add (by positivity)]; congr 1; ring,
          ← inv_div (20 * s) κ₂, inv_rpow (by positivity)]; field_simp [hκ₃])))
  obtain ⟨hinv, hbias, hlip⟩ := gmrfApproxBackward_bias_and_lip hB hSp hν hν_hi
  set α := min (κ₂ * ν ^ r / (24 * s)) (ν / 2)
  have hα_eq : α = ν / 2 := min_eq_right (by
    have hm := mul_le_mul_of_nonneg_right (rpow_sub_le hν (by positivity) hSp.2.2.1 hν_hi)
      (rpow_nonneg hν.le r); rw [← rpow_add hν, sub_add_cancel, rpow_one] at hm
    linarith [show (5 / 6 : ℝ) * (κ₂ / (20 * s) * ν ^ r) = κ₂ * ν ^ r / (24 * s) by ring])
  have hν1 : ν ≤ 1 := hν_hi.trans (rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
    (by linarith)) (by positivity)); set c := 1 / (3200 * κ₃ ^ 2); set v := 40 * κ₃
  have hTail := sampleCov_expTail_of_diag_le (hS_eq ▸ hΘ.inv) (fun k ↦ (le_abs_self _).trans
    ((norm_le_pi_norm (uncurry S) (k, k)).trans hSi)) hN1 hI hLaw
  let μh : Ω → n × n → ℝ := fun ω ↦ uncurry (gmrfSampleCov (fun k ↦ X k ω)); let μs := uncurry S
  have hMeas : ∀ p : n × n, AEMeasurable (fun ω ↦ μh ω p) P := fun ⟨i, j⟩ ↦ by
    have hc : ∀ (k : Fin N) (m : n), AEMeasurable (fun ω ↦ X k ω m) P := fun k m ↦
      (EuclideanSpace.proj m).continuous.measurable.comp_aemeasurable (hLaw k).aemeasurable
    simpa [μh, gmrfSampleCov_apply, Finset.sum_apply] using
      (Finset.aemeasurable_sum Finset.univ fun k _ ↦ (hc k i).mul (hc k j)).const_mul (N : ℝ)⁻¹
  have hpc : 2 ≤ Fintype.card (n × n) := by rw [Fintype.card_prod]; nlinarith
  have hp2 : (Fintype.card (n × n) : ℝ) = d ^ 2 := by rw [Fintype.card_prod]; push_cast; ring
  have hlp : log (Fintype.card (n × n)) = 2 * log d := by rw [hp2, log_pow]; push_cast; ring
  have hcν : c * (ν / 2) ^ 2 = 18 * (log d / (N : ℝ)) := by
    rw [hνd, show c = 1 / (3200 * κ₃ ^ 2) from rfl, div_pow, mul_pow, mul_pow,
      sq_sqrt (by positivity)]; field_simp [show κ₃ ≠ 0 by linarith]; ring
  have hNd : (1 + (15 / 2 : ℝ)) / (c * min (v ^ 2) ((ν / 2) ^ 2)) * log (Fintype.card (n × n)) ≤
      (N : ℝ) := by
    rw [min_eq_right ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (by linarith [show v = 40 * κ₃ from rfl])), hlp, hcν]
    linarith [show (1 + (15 / 2 : ℝ)) / (18 * (log d / (N : ℝ))) * (2 * log d) =
      (17 / 18 : ℝ) * (N : ℝ) by field_simp [hld.ne', hNp.ne']; ring]
  have hdev := backward_mapping_deviation (θStar := μs) hpc hMeas hTail
    (isLocallyLipschitzBackMap_iff.mpr ⟨zero_lt_one, by positivity, fun _ _ _ _ _ _ ↦ by simp⟩ :
      IsLocallyLipschitzBackMap univ μs 1 (ν / 2) id)
    (mem_univ _) (.of_forall fun _ ↦ mem_univ _) (by norm_num : (0 : ℝ) ≤ 15 / 2) hNd
  rw [show (Fintype.card (n × n) : ℝ) ^ (-(15 / 2 : ℝ)) = d ^ (-15 : ℝ) by
    rw [hp2, show d ^ 2 = d ^ (2 : ℝ) by norm_num, ← rpow_mul (by positivity)]; congr 1; norm_num,
    backwardApproxBias_def, id_eq, sub_self, norm_zero, zero_add, hlp] at hdev
  set δ := sqrt (((1 + (15 / 2 : ℝ)) * (1 : ℝ) ^ 2 / c) * (2 * log d / (N : ℝ)))
  refine ⟨{ω | ‖μs - id (μh ω)‖ ≤ δ}, ?_, hdev, fun ω hω ↦ ?_⟩
  · rw [show {ω | ‖μs - id (μh ω)‖ ≤ δ} = ⋂ p : n × n, {ω | |μs p - μh ω p| ≤ δ} by
      ext ω; simp [pi_norm_le_iff_of_nonneg (show 0 ≤ δ by positivity)]]
    exact .iInter fun p ↦ (aemeasurable_const.sub (hMeas p)).norm.nullMeasurable measurableSet_Iic
  · simp only [mem_ofPred_eq, id_eq] at hω ⊢
    have hδ_le : δ ≤ ν / 2 := (sqrt_sq (by positivity : 0 ≤ ν / 2)) ▸ sqrt_le_sqrt (by
      rw [show ((1 + (15 / 2 : ℝ)) * (1 : ℝ) ^ 2 / c) * (2 * log d / (N : ℝ)) =
        (17 * (log d / (N : ℝ))) / c by ring, div_le_iff₀ (by positivity), mul_comm _ c]
      linarith [hcν, show 0 ≤ log d / (N : ℝ) by positivity])
    have hnα : ‖μh ω - μs‖ ≤ α := by rw [norm_sub_rev, hα_eq]; exact hω.trans hδ_le
    let Sh := gmrfSampleCov (fun k ↦ X k ω); refine ⟨(hinv Sh (gmrfSampleCov_isSymm _) (by
      rwa [uncurry_sub])).1, ?_⟩; obtain ⟨_, hαp, hlf⟩ := isLocallyLipschitzBackMap_iff.mp hlip
    have hls := hlf (μh ω) (gmrfSampleCov_isSymm _) hnα μs (Matrix.isHermitian_iff_isSymm.mp
      (hS_eq ▸ hΘ.inv).isHermitian) (by rw [sub_self, norm_zero]; exact hαp.le)
    dsimp only [μh, μs] at hls; rw [of_curry_uncurry, of_curry_uncurry] at hls
    have h2κ : 2 * κ₁ / κ₂ ≤ 2 * κ₁ / κ₂ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rw [show uncurry (Θ - gmrfApproxBackward ν Sh) = uncurry (Θ - gmrfApproxBackward ν S) +
      (uncurry (gmrfApproxBackward ν S) - uncurry (gmrfApproxBackward ν Sh)) by ext ⟨_, _⟩; simp]
    exact ((norm_add_le _ _).trans_eq (by rw [norm_sub_rev (uncurry (gmrfApproxBackward ν
      S))])).trans ((add_le_add hbias (hls.trans (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev])
      (by positivity)))).trans ((add_le_add (mul_le_mul_of_nonneg_right h2κ hν.le)
      (mul_le_mul_of_nonneg_left hδ_le (by positivity))).trans_eq
      (by rw [hνd, gmrfErrorConst_def]; ring)))
/-- For $|n| \ge 2$ and $N \ge \mathcal{N}_{\mathrm{g}} \log |n|$ independent
$\mathcal{N}(0, \Sigma^\star)$ samples under `HasGMRFBoundedNorm` and `IsWeaklySparse`, threshold
$\nu = 480 \kappa_3 \sqrt{\log |n| / N}$ makes $\mathrm{ST}_\nu(\widehat{\Sigma})$ invertible and
bounds $\|\Theta^\star - [\mathrm{ST}_\nu(\widehat{\Sigma})]^{-1}\|_{\infty/\infty} \le
\mathcal{E}_{\mathrm{g}} \sqrt{\log |n| / N}$ with probability $\ge 1 - 4 |n|^{-15}$. -/
theorem gmrf_backward_mapping_deviation {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n) {κ₁ κ₂ κ₃ s r :
    ℝ} {ΘStar SStar : Matrix n n ℝ} (hBound : HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar SStar)
    (hSparse : IsWeaklySparse s r SStar) {N : ℕ}
    (hN : gmrfSampleThreshold κ₂ κ₃ s r * log (Fintype.card n) ≤ (N : ℝ)) {X : Fin N → Ω →
    EuclideanSpace ℝ n} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (multivariateGaussian 0 SStar) P) :
    let ν := 480 * κ₃ * sqrt (log (Fintype.card n) / (N : ℝ))
    1 - 4 * (Fintype.card n : ℝ) ^ (-15 : ℝ) ≤ P.real {ω |
      IsUnit (matrixSoftThreshold ν (gmrfSampleCov (fun k ↦ X k ω))) ∧ ‖uncurry (ΘStar -
        gmrfApproxBackward ν (gmrfSampleCov (fun k ↦ X k ω)))‖ ≤ gmrfErrorConst κ₁ κ₂ κ₃ *
          sqrt (log (Fintype.card n) / (N : ℝ))} := by
  intro ν; obtain ⟨E, _, hp, hs⟩ := gmrf_good_event hn hBound hSparse hN hIndep hLaw
  exact hp.trans (measureReal_mono hs (measure_ne_top P _))
private lemma minNonzeroMag_pos {ι : Type*} [Finite ι] (f : ι → ℝ) : 0 < minNonzeroMag f := by
  rw [← ENNReal.ofReal_zero, ofReal_lt_minNonzeroMag_iff]; exact fun _ hp ↦ abs_pos.mpr hp
private lemma minSparsistencySignal_pos {T : ℕ} {ι : Type*} [Finite ι] (θ : Fin (T + 1) → ι → ℝ)
    (t : Fin (T + 1)) : 0 < minSparsistencySignal θ t := by
  let f : Fin T → ENNReal := fun s ↦ minNonzeroMag (θ s.succ - θ s.castSucc) / 2; have hf : ∀ s :
    Fin T, 0 < f s := fun _ ↦ ENNReal.div_pos (minNonzeroMag_pos _).ne' ENNReal.ofNat_ne_top
  have hiInf : 0 < ⨅ s : Fin T, f s := by
    rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT; obtain ⟨s₀, -, hs₀⟩ :=
      Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact (hf s₀).trans_le (le_iInf fun s ↦ hs₀ s (Finset.mem_univ s))
  rw [minSparsistencySignal_def]; exact lt_min (minNonzeroMag_pos _) (lt_min (hiInf.trans_le
    (iInf_mono fun _ ↦ le_iInf fun _ ↦ le_rfl)) (hiInf.trans_le (iInf_mono fun _ ↦ le_iInf fun _ ↦
    le_rfl)))
private lemma ofReal_two_mul_lt {E ld N : ℝ} {m : ENNReal} (hE : 0 < E) (hld : 0 < ld) (hNp : 0 < N)
    (hmp : 0 < m) (hN : 4 * (E / m.toReal) ^ 2 * ld < N) :
    ENNReal.ofReal (2 * (E * sqrt (ld / N))) < m := by
  rcases eq_or_ne m ⊤ with rfl | hmt; · exact ENNReal.ofReal_lt_top
  have hm : 0 < m.toReal := ENNReal.toReal_pos hmp.ne' hmt
  have hsq : (2 * (E * sqrt (ld / N))) ^ 2 < m.toReal ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]; exact (by ring : _ = (4 * E ^ 2 * ld) /
      N).trans_lt ((div_lt_iff₀' hNp).mpr ((by field_simp [hm.ne'] : 4 * E ^ 2 * ld =
        4 * (E / m.toReal) ^ 2 * ld * m.toReal ^ 2).trans_lt (mul_lt_mul_of_pos_right hN
          (sq_pos_of_pos hm))))
  rw [← ENNReal.ofReal_toReal hmt]
  exact (ENNReal.ofReal_lt_ofReal_iff hm).mpr (by nlinarith [sqrt_nonneg (ld / N)])
/-- Across $T + 1$ time steps ($|n| \ge 2$) under `HasGMRFBoundedNorm`, `IsWeaklySparse`, and
$N_t \ge \mathcal{N}_{\mathrm{g}} \log |n|$, with probability $\ge 1 - 4 (T + 1) |n|^{-15}$ every
`(ProxGL)` optimum achieves error $\le 2 \lambda_t$, smooth sparsistency ($D / (1 + D) < \gamma \le
1$), and sparse-change support and difference-support recovery ($q = 0$, $0 < \gamma < 1$). -/
theorem gmrf_sample_complexity {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n) {T : ℕ} {κ₁ κ₂ κ₃
    s r : ℝ} {ΘStar SStar : Fin (T + 1) → Matrix n n ℝ} (hBound : ∀ t, HasGMRFBoundedNorm κ₁ κ₂ κ₃
    (ΘStar t) (SStar t)) (hSparse : ∀ t, IsWeaklySparse s r (SStar t)) {N : Fin (T + 1) → ℕ}
    (hN : ∀ t, gmrfSampleThreshold κ₂ κ₃ s r * log (Fintype.card n) ≤ (N t : ℝ)) {X : (t : Fin (T +
    1)) → Fin (N t) → Ω → EuclideanSpace ℝ n} (hIndep : ∀ t, iIndepFun (X t) P)
    (hLaw : ∀ t k, HasLaw (X t k) (multivariateGaussian 0 (SStar t)) P) :
    let ν := fun t ↦ 480 * κ₃ * sqrt (log (Fintype.card n) / (N t : ℝ))
    let lam := fun t ↦ gmrfErrorConst κ₁ κ₂ κ₃ * sqrt (log (Fintype.card n) / (N t : ℝ))
    let center : Ω → Fin (T + 1) → n × n → ℝ := fun ω t ↦ uncurry (gmrfApproxBackward (ν t)
      (gmrfSampleCov (fun k ↦ X t k ω)))
    let goodEvent : Set Ω := {ω | (∀ t, IsUnit (matrixSoftThreshold (ν t) (gmrfSampleCov (fun k ↦ X
      t k ω)))) ∧ IsProxGLFeasible (center ω) lam (fun t ↦ uncurry (ΘStar t))}
    1 - 4 * ((T : ℝ) + 1) * (Fintype.card n : ℝ) ^ (-15 : ℝ) ≤ P.real goodEvent ∧ ∀ ω ∈ goodEvent,
      (∀ (γ q : ℝ) (ΘHat : Fin (T + 1) → Matrix n n ℝ), IsProxGLOptimal γ q (center ω) lam (fun t ↦
        uncurry (ΘHat t)) → ∀ t, ‖uncurry (ΘHat t - ΘStar t)‖ ≤ 2 * lam t) ∧
      (∀ (γ q D : ℝ) (ΘHat : Fin (T + 1) → Matrix n n ℝ), IsProxGLOptimal γ q (center ω) lam (fun t
        ↦ uncurry (ΘHat t)) → IsSmoothlyChanging q D (fun t ↦ uncurry (ΘStar t)) → 1 ≤ q → D / (1 +
        D) < γ → γ ≤ 1 → (∀ t, 4 * (gmrfErrorConst κ₁ κ₂ κ₃ / (minNonzeroMag (uncurry
        (ΘStar t))).toReal) ^ 2 * log (Fintype.card n) < (N t : ℝ)) →
          ∀ t, support (uncurry (ΘHat t)) = support (uncurry (ΘStar t))) ∧
      (∀ (γ : ℝ) (ΘHat : Fin (T + 1) → Matrix n n ℝ), IsProxGLOptimal γ 0 (center ω) lam (fun t ↦
        uncurry (ΘHat t)) → 0 < γ → γ < 1 → (∀ t, 4 * (gmrfErrorConst κ₁ κ₂ κ₃ /
        (minSparsistencySignal (fun u ↦ uncurry (ΘStar u)) t).toReal) ^ 2 * log (Fintype.card n) <
        (N t : ℝ)) → (∀ t, support (uncurry (ΘHat t)) = support (uncurry (ΘStar t))) ∧ ∀ u : Fin T,
          support (uncurry (ΘHat u.succ - ΘHat u.castSucc)) =
            support (uncurry (ΘStar u.succ - ΘStar u.castSucc))) := by
  intro ν lam center goodEvent; have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  choose E hEn hEp hEs using fun t ↦ gmrf_good_event hn (hBound t) (hSparse t) (hN t) (hIndep t)
    (hLaw t); refine ⟨?_, fun ω ⟨_, hA1⟩ ↦ ?_⟩
  · set b : ℝ := 4 * (Fintype.card n : ℝ) ^ (-15 : ℝ)
    have hcompl : ∀ S : Set Ω, NullMeasurableSet S P → P.real Sᶜ = 1 - P.real S := fun S hS ↦ by
      rw [measureReal_compl₀ hS, probReal_univ]
    have hu : P.real (⋃ t : Fin (T + 1), (E t)ᶜ) ≤ ((T : ℝ) + 1) * b :=
      ((measureReal_iUnion_fintype_le fun t ↦ (E t)ᶜ).trans (Finset.sum_le_sum (g := fun _ : Fin (T
      + 1) ↦ b) fun t _ ↦ by linarith [hcompl (E t) (hEn t), hEp t])).trans_eq (by simp)
    have hi : 1 - 4 * ((T : ℝ) + 1) * (Fintype.card n : ℝ) ^ (-15 : ℝ) ≤ P.real (⋂ t, E t) := by
      rw [show (⋂ t, E t) = (⋃ t, (E t)ᶜ)ᶜ by ext; simp,
        hcompl _ (NullMeasurableSet.iUnion fun t ↦ (hEn t).compl)]
      linarith [show b = 4 * (Fintype.card n : ℝ) ^ (-15 : ℝ) from rfl]
    refine hi.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    simp only [mem_iInter] at hω; exact ⟨fun t ↦ (hEs t (hω t)).1, isProxGLFeasible_iff.mpr fun t ↦
      by simpa only [uncurry_sub] using (hEs t (hω t)).2⟩
  · have hκ₁ : 1 ≤ κ₁ := (hBound 0).2.2.1; have hκ₂ : 0 < κ₂ := (hBound 0).2.2.2.1
    have hκ₃ : 1 ≤ κ₃ := (hBound 0).2.2.2.2.2.1; have hd2 : (2 : ℝ) ≤ (Fintype.card n : ℝ) :=
      Nat.ofNat_le_cast.mpr hn; have hld : 0 < log (Fintype.card n) := log_pos (by linarith)
    have hEp : 0 < gmrfErrorConst κ₁ κ₂ κ₃ := by rw [gmrfErrorConst_def]; positivity
    have hNp : ∀ t, 0 < (N t : ℝ) := fun t ↦ by
      obtain ⟨hκs, _⟩ := le_weakSparse (hBound t) (hSparse t); have hs : 0 < s := hκ₂.trans_le hκs
      exact (mul_pos (by rw [gmrfSampleThreshold_def]; positivity) hld).trans_le (hN t)
    refine ⟨fun γ q ΘHat hOpt t ↦ (uncurry_sub (ΘHat t) (ΘStar t)).symm ▸
      estimation_error_of_proxGLOptimal hA1 hOpt t, fun γ q D ΘHat hOpt hSm hq hγ₀ hγ₁ hNs ↦
        sparsistency_smooth_of_proxGLOptimal hA1 hOpt hSm hq hγ₀ hγ₁ fun t ↦
          ofReal_lt_minNonzeroMag_iff.mp (ofReal_two_mul_lt hEp hld (hNp t) (minNonzeroMag_pos _)
            (hNs t)), fun γ ΘHat hOpt hγ₀ hγ₁ hNs ↦ ?_⟩
    obtain ⟨hs1, hs2⟩ := signal_bounds_of_lt_minSparsistencySignal fun t ↦
      ofReal_two_mul_lt hEp hld (hNp t) (minSparsistencySignal_pos _ t) (hNs t)
    have hrec := sparsistency_sparse_of_proxGLOptimal hA1 hOpt hγ₀ hγ₁ hs1 hs2
    exact ⟨hrec.1, fun u ↦ by rw [uncurry_sub, uncurry_sub]; exact hrec.2 u⟩
/-- Every covariance matrix satisfying `HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar SStar` is automatically
$(|n| \kappa_3^r, r)$-weakly sparse for every $0 \le r < 1$. -/
theorem HasGMRFBoundedNorm.isWeaklySparse_card_mul {n : Type*} [Fintype n] [DecidableEq n] {κ₁ κ₂ κ₃
    r : ℝ} {ΘStar SStar : Matrix n n ℝ} (hBound : HasGMRFBoundedNorm κ₁ κ₂ κ₃ ΘStar SStar) (hr₀ : 0
    ≤ r) (hr₁ : r < 1) : IsWeaklySparse ((Fintype.card n : ℝ) * κ₃ ^ r) r SStar := by
  have hκ₃ : 1 ≤ κ₃ := hBound.2.2.2.2.2.1; have hSi : ‖uncurry SStar‖ ≤ κ₃ := hBound.2.2.2.2.2.2.2.2
  refine ⟨by positivity, hr₀, hr₁, fun i ↦
    (Finset.sum_le_sum (g := fun _ : n ↦ κ₃ ^ r) fun j _ ↦ ?_).trans_eq (by simp)⟩
  have hij : |SStar i j| ≤ κ₃ := (norm_le_pi_norm (uncurry SStar) (i, j)).trans hSi
  rcases hr₀.eq_or_lt with rfl | hr
  · by_cases h0 : SStar i j = 0 <;> simp [h0, temporalPenalty_zero_left_of_ne_zero]
  · rw [temporalPenalty_of_pos hr]; exact rpow_le_rpow (abs_nonneg _) hij hr.le
/-- If $\Theta$ is row diagonally dominant with margin $\delta > 0$ and $\Theta S = 1$, then $S$
is $(|n|^{1-r} / \delta^r, r)$-weakly sparse for every $0 \le r < 1$ (`main_arXiv.tex:793`). -/
theorem isWeaklySparse_of_diagDominant {n : Type*} [Fintype n] [DecidableEq n] {δ r : ℝ}
    (hδ : 0 < δ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) {Θ S : Matrix n n ℝ} (hΘS : Θ * S = 1)
    (hDom : ∀ i : n, δ ≤ Θ i i - ∑ j ∈ Finset.univ.erase i, |Θ i j|) :
    IsWeaklySparse ((Fintype.card n : ℝ) ^ (1 - r) / δ ^ r) r S := by
  refine ⟨by positivity, hr₀, hr₁, fun i ↦ ?_⟩
  have : Nonempty n := ⟨i⟩
  set d : ℝ := (Fintype.card n : ℝ); have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  rcases hr₀.eq_or_lt with rfl | hr
  · refine (Finset.sum_le_sum (g := fun _ : n ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp [d])
    by_cases h0 : S i j = 0 <;> simp [h0, temporalPenalty_zero_left_of_ne_zero]
  · have hmv : ∀ w : n → ℝ, δ * ‖w‖ ≤ ‖Θ *ᵥ w‖ := fun w ↦ by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k ↦ |w k|
      have hw : ‖w‖ = |w i₀| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
        fun k ↦ hi₀ ▸ Finset.le_sup' (fun m ↦ |w m|) (Finset.mem_univ k)) (norm_le_pi_norm w i₀)
      have hrow : Θ i₀ i₀ * w i₀ = (Θ *ᵥ w) i₀ - ∑ j ∈ Finset.univ.erase i₀, Θ i₀ j * w j := by
        simp only [Matrix.mulVec, dotProduct]
        linarith [Finset.add_sum_erase Finset.univ (fun j ↦ Θ i₀ j * w j) (Finset.mem_univ i₀)]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, |Θ i₀ j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hpos : 0 < Θ i₀ i₀ := lt_of_lt_of_le hδ (by linarith [hDom i₀])
      have habs : Θ i₀ i₀ * |w i₀| ≤ ‖Θ *ᵥ w‖ + (∑ j ∈ Finset.univ.erase i₀, |Θ i₀ j|) * |w i₀| :=
        calc Θ i₀ i₀ * |w i₀| = |Θ i₀ i₀ * w i₀| := by rw [abs_mul, abs_of_pos hpos]
          _ ≤ |(Θ *ᵥ w) i₀| + |∑ j ∈ Finset.univ.erase i₀, Θ i₀ j * w j| := hrow ▸ abs_sub _ _
          _ ≤ ‖Θ *ᵥ w‖ + ∑ j ∈ Finset.univ.erase i₀, |Θ i₀ j| * |w j| := add_le_add
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ i₀) ((Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
          _ ≤ ‖Θ *ᵥ w‖ + (∑ j ∈ Finset.univ.erase i₀, |Θ i₀ j|) * |w i₀| := add_le_add le_rfl
            ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _ ▸ norm_le_pi_norm w j).trans_eq hw) (abs_nonneg _)).trans_eq
              (Finset.sum_mul _ _ _).symm)
      have hmul := mul_le_mul_of_nonneg_right (hDom i₀) (abs_nonneg (w i₀))
      rw [sub_mul] at hmul; rw [hw]; linarith
    let v : n → ℝ := fun j ↦ if 0 ≤ S i j then 1 else -1
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      by_cases h : 0 ≤ S i j <;> simp [v, h]
    have hsum_abs : ∑ j : n, |S i j| ≤ 1 / δ := by
      have hrw : (∑ j : n, |S i j|) = (S *ᵥ v) i := Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : 0 ≤ S i j <;> simp [v, h, abs_of_nonneg, abs_of_neg, not_le.mp]
      have h1 := (hmv (S *ᵥ v)).trans (le_of_eq (congrArg norm (by
        rw [Matrix.mulVec_mulVec, hΘS, Matrix.one_mulVec])))
      exact (le_div_iff₀' hδ).mpr ((mul_le_mul_of_nonneg_left
        (hrw ▸ (le_abs_self ((S *ᵥ v) i)).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm (S *ᵥ v) i))
        hδ.le).trans (h1.trans hv))
    have hjen := (Real.concaveOn_rpow hr₀ hr₁.le).le_map_sum (t := Finset.univ)
      (w := fun _ : n ↦ d⁻¹) (p := fun j ↦ |S i j|) (fun _ _ ↦ by positivity)
      (by simp [d, hd.ne']) (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    have hpow := hjen.trans (rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_left hsum_abs
      (by positivity)).trans_eq (by rw [mul_one_div])) hr.le)
    simp_rw [temporalPenalty_of_pos hr]
    exact (by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] :
        (∑ j : n, |S i j| ^ r) = d * (d⁻¹ * ∑ j : n, |S i j| ^ r)).trans_le
      ((mul_le_mul_of_nonneg_left hpow hd.le).trans_eq (by
        rw [div_rpow (by positivity) hδ.le, inv_rpow hd.le, ← rpow_neg hd.le, ← mul_div_assoc]
        nth_rw 1 [← rpow_one d]; rw [← rpow_add hd, sub_eq_add_neg]))
/-- Non-degenerate $2 \times 2$ (`n = Fin 2`) two-step positive-definite Gaussian MRF witness with
off-diagonal interaction and temporal change satisfying `HasGMRFBoundedNorm`, `IsWeaklySparse`,
`IsSmoothlyChanging`, and `IsSparselyChanging`. -/
theorem exists_twoByTwo_timeVarying_gmrf_witness : ∃ (ΘStar SStar : Fin 2 → Matrix (Fin 2) (Fin 2)
    ℝ), ΘStar 1 0 1 ≠ 0 ∧ ΘStar 1 ≠ ΘStar 0 ∧ (∀ t : Fin 2, HasGMRFBoundedNorm 3 (1 / 3) 1 (ΘStar t)
    (SStar t)) ∧ (∀ t : Fin 2, IsWeaklySparse 2 (1 / 2) (SStar t)) ∧ IsSmoothlyChanging 1 1 (fun t ↦
    uncurry (ΘStar t)) ∧ IsSparselyChanging 2 (fun t ↦ uncurry (ΘStar t)) := by
  let Θ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j ↦ if i = j then 2 else if t = 0 then 0 else -1
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦
    if t = 0 then (if i = j then 1 / 2 else 0) else if i = j then 2 / 3 else 1 / 3
  have hB : ∀ t : Fin 2, HasGMRFBoundedNorm 3 (1 / 3) 1 (Θ t) (S t) := fun t ↦ by
    have hm : Θ t * S t = 1 := by fin_cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Θ, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpd : (Θ t).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Θ, eq_comm], fun x hx ↦ by
      have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by by_contra h; exact hx (funext fun i ↦ by
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      fin_cases t
      · simp [Fin.zero_eta, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Θ]; nlinarith
      · simp [Fin.mk_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Θ]
        nlinarith [sq_nonneg (x 0 - x 1)]⟩
    have hop : ‖Θ t‖ ≤ 3 := opNorm_le_of_row_sum (by norm_num) fun i ↦ by
      fin_cases t <;> fin_cases i <;> simp [Θ, Fin.sum_univ_two] <;> norm_num
    have hSi : ‖uncurry (S t)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨i, j⟩ ↦ by
      simp only [uncurry_mat, norm_eq_abs]; fin_cases t <;> fin_cases i <;> fin_cases j <;> simp [S]
        <;> norm_num
    refine ⟨hpd, (Matrix.inv_eq_right_inv hm).symm, by norm_num, by norm_num, by norm_num, le_rfl,
      hop, fun w ↦ ?_, hSi⟩
    have hle := (Matrix.linfty_opNorm_mulVec (Θ t) (S t *ᵥ w)).trans (mul_le_mul_of_nonneg_right hop
      (norm_nonneg _)); rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] at hle; linarith
  refine ⟨Θ, S, by simp [Θ], fun h ↦ by have h1 := congr_fun (congr_fun h 0) 1; simp [Θ] at h1,
    hB, fun t ↦ by
      convert (hB t).isWeaklySparse_card_mul (r := 1 / 2) (by norm_num) (by norm_num) using 2
      norm_num,
    isSmoothlyChanging_iff.mpr ⟨zero_le_one, fun ⟨i, j⟩ ↦ by
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, rpow_one, uncurry_mat]
      fin_cases i <;> fin_cases j <;> simp [Θ]⟩, isSparselyChanging_iff.mpr ⟨by norm_num, fun s ↦ by
      fin_cases s; rw [← sum_temporalPenalty_zero_eq_ncard_support, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, Θ, temporalPenalty_zero_left_of_ne_zero]; norm_num⟩⟩
end Papers.arxiv_2307_13750
