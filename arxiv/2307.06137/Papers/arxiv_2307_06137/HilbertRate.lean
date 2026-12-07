module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v3), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.Concentration.GaussianLinearForm
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Hilbert-Space Empirical Least-Squares Prediction Error Bounds

Formalization and sharp corrections of Theorem 3 (`draft_arXiv.tex:1211-1222`, Appendix A) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Empirical norm, least-squares risk, and weighted evaluation**:
  `hilbertEmpNormSq`, `hilbertEmpNorm`, `hilbertLsqRisk`, `hilbertEmpBall`, `hilbertEvalLinear`.
- **Counterexamples to literal Theorem 3**:
  - `errata_pred_error_hilbert_uncentered_fixed_counterexample`: fixed compact
    (convex-union-`{0}`) class showing that the uncentered ball $\mathcal{B}_n(\delta; \mathcal{G})$
    around `0` can have $J(\delta_n) = 0$ while the least-squares error stays bounded below by
    $(2\sqrt{n})^{-1} \gg \delta_n = n^{-1}$ with uniform positive probability.
  - `errata_pred_error_hilbert_non_starshaped_counterexample`: centered non-star-shaped class
    $\{0\} \cup \{\pm 1\}^{\mathbb{N}}$ with $J_{\mathrm{centered}}(\delta_n) = 0$ for
    $\delta_n = (2\sqrt{n})^{-1}$, while the least-squares error equals $1$ with probability
    tending to $1$.
- **Form A (finite-dimensional affine/linear subspace projection bounds)**:
  `pred_error_hilbert_subspace_sq_le`, `pred_error_hilbert_submodule_sq_le`,
  `pred_error_hilbert_subspace_isBigOInProbability`,
  `pred_error_hilbert_submodule_isBigOInProbability`.
- **Form B (centered star-shaped Dudley chaining bounds)**:
  `pred_error_hilbert_chaining_tail_le`, `pred_error_hilbert_chaining_isBigOInProbability`.

## Source correspondence

- Appendix A (Theorem 3, `draft_arXiv.tex:1211-1222`): counterexamples and sharp Forms A and B.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_06137

/-! ### 1. Empirical Hilbert-Space Norm, Least-Squares Risk, and Weighted Evaluation -/

section EmpiricalNorm

variable {𝒳 𝒴 : Type*}

/-- Empirical squared $L^2$-norm $n^{-1} \sum_{i=1}^n \|g(x_i)\|_{\mathcal{Y}}^2$ ($0$ when
$n = 0$). -/
@[expose, nolint defsWithUnderscore]
def hilbertEmpNormSq [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g (x i)‖ ^ 2

/-- Definitional expansion of `hilbertEmpNormSq`. -/
theorem hilbertEmpNormSq_def [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNormSq x g = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g (x i)‖ ^ 2 := rfl

/-- Empirical $L^2$-norm $\sqrt{n^{-1} \sum_{i=1}^n \|g(x_i)\|_{\mathcal{Y}}^2}$. -/
@[expose, nolint defsWithUnderscore]
def hilbertEmpNorm [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) : ℝ :=
  Real.sqrt (hilbertEmpNormSq x g)

/-- Definitional expansion of `hilbertEmpNorm`. -/
theorem hilbertEmpNorm_def [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNorm x g = Real.sqrt (hilbertEmpNormSq x g) := rfl

/-- Empirical least-squares risk $n^{-1} \sum_{i=1}^n \|Y_i - g(x_i)\|_{\mathcal{Y}}^2$. -/
@[expose, nolint defsWithUnderscore]
def hilbertLsqRisk [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (g : 𝒳 → 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Y i - g (x i)‖ ^ 2

/-- Definitional expansion of `hilbertLsqRisk`. -/
theorem hilbertLsqRisk_def [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (g : 𝒳 → 𝒴) :
    hilbertLsqRisk x Y g = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Y i - g (x i)‖ ^ 2 := rfl

/-- Empirical $\delta$-ball $\mathcal{B}_n(\delta; \mathcal{G}) = \{g \in \mathcal{G} :
\|g\|_n \le \delta\}$. -/
@[expose, nolint defsWithUnderscore]
def hilbertEmpBall [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (δ : ℝ)
    (𝒢 : Set (𝒳 → 𝒴)) : Set (𝒳 → 𝒴) :=
  {g ∈ 𝒢 | hilbertEmpNorm x g ≤ δ}

/-- Definitional expansion of `hilbertEmpBall`. -/
theorem hilbertEmpBall_def [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (δ : ℝ)
    (𝒢 : Set (𝒳 → 𝒴)) :
    hilbertEmpBall x δ 𝒢 = {g ∈ 𝒢 | hilbertEmpNorm x g ≤ δ} := rfl

/-- Membership characterization for `hilbertEmpBall`. -/
@[simp]
theorem mem_hilbertEmpBall_iff [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (δ : ℝ)
    (𝒢 : Set (𝒳 → 𝒴)) (g : 𝒳 → 𝒴) :
    g ∈ hilbertEmpBall x δ 𝒢 ↔ g ∈ 𝒢 ∧ hilbertEmpNorm x g ≤ δ := Iff.rfl

/-- Nonnegativity of `hilbertEmpNormSq`. -/
theorem hilbertEmpNormSq_nonneg [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳)
    (g : 𝒳 → 𝒴) : 0 ≤ hilbertEmpNormSq x g := by
  rw [hilbertEmpNormSq_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `hilbertEmpNorm`. -/
theorem hilbertEmpNorm_nonneg [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    0 ≤ hilbertEmpNorm x g := Real.sqrt_nonneg _

/-- Squaring `hilbertEmpNorm` recovers `hilbertEmpNormSq`. -/
@[simp]
theorem hilbertEmpNorm_sq [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNorm x g ^ 2 = hilbertEmpNormSq x g :=
  Real.sq_sqrt (hilbertEmpNormSq_nonneg x g)

/-- Nonnegativity of `hilbertLsqRisk`. -/
theorem hilbertLsqRisk_nonneg [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (g : 𝒳 → 𝒴) : 0 ≤ hilbertLsqRisk x Y g := by
  rw [hilbertLsqRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem hilbertEmpNormSq_zero [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) :
    hilbertEmpNormSq x (0 : 𝒳 → 𝒴) = 0 := by simp [hilbertEmpNormSq_def]

@[simp]
theorem hilbertEmpNorm_zero [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) :
    hilbertEmpNorm x (0 : 𝒳 → 𝒴) = 0 := by simp [hilbertEmpNorm_def]

@[simp]
theorem hilbertEmpNormSq_of_zero [NormedAddCommGroup 𝒴] (x : Fin 0 → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNormSq x g = 0 := by simp [hilbertEmpNormSq_def]

@[simp]
theorem hilbertEmpNorm_of_zero [NormedAddCommGroup 𝒴] (x : Fin 0 → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNorm x g = 0 := by simp [hilbertEmpNorm_def]

@[simp]
theorem hilbertEmpNormSq_neg [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNormSq x (-g) = hilbertEmpNormSq x g := by simp [hilbertEmpNormSq_def]

@[simp]
theorem hilbertEmpNorm_neg [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEmpNorm x (-g) = hilbertEmpNorm x g := by simp [hilbertEmpNorm_def]

theorem hilbertEmpNormSq_smul [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (c : ℝ) (g : 𝒳 → 𝒴) :
    hilbertEmpNormSq x (c • g) = c ^ 2 * hilbertEmpNormSq x g := by
  simp only [hilbertEmpNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  ring

theorem hilbertEmpNorm_smul [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (c : ℝ) (g : 𝒳 → 𝒴) :
    hilbertEmpNorm x (c • g) = |c| * hilbertEmpNorm x g := by
  rw [hilbertEmpNorm_def, hilbertEmpNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← hilbertEmpNorm_def]

theorem hilbertEmpNorm_sub_comm [NormedAddCommGroup 𝒴] {n : ℕ} (x : Fin n → 𝒳)
    (f g : 𝒳 → 𝒴) : hilbertEmpNorm x (f - g) = hilbertEmpNorm x (g - f) := by
  rw [← neg_sub g f, hilbertEmpNorm_neg]

/-- For scalar-valued functions, `hilbertEmpNorm x (f - g)` agrees with `empiricalL2Dist`. -/
theorem hilbertEmpNorm_eq_empiricalL2Dist {n : ℕ} (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    hilbertEmpNorm x (f - g) = empiricalL2Dist x f g := by
  rw [hilbertEmpNorm_def, hilbertEmpNormSq_def, empiricalL2Dist_def, empiricalExpectation_def,
    Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Weighted evaluation linear map $g \mapsto (n^{-1/2} g(x_i))_{i=1}^n$ into
$\ell^2(\mathrm{Fin}\,n; \mathcal{Y})$, whose $\ell^2$-norm equals `hilbertEmpNorm x g`. -/
@[expose, nolint defsWithUnderscore]
def hilbertEvalLinear [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) : (𝒳 → 𝒴) →ₗ[ℝ] PiLp 2 (fun _ : Fin n ↦ 𝒴) where
  toFun g := WithLp.toLp 2 (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • g (x i))
  map_add' g h := by
    ext i
    simp [smul_add]
  map_smul' c g := by
    ext i
    change (Real.sqrt (n : ℝ))⁻¹ • (c • g (x i)) = c • ((Real.sqrt (n : ℝ))⁻¹ • g (x i))
    rw [smul_comm]

/-- Definitional expansion of `hilbertEvalLinear`. -/
theorem hilbertEvalLinear_def [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    hilbertEvalLinear x g =
      WithLp.toLp 2 (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • g (x i)) := rfl

@[simp]
theorem hilbertEvalLinear_apply [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) (i : Fin n) :
    (hilbertEvalLinear x g).ofLp i = (Real.sqrt (n : ℝ))⁻¹ • g (x i) := rfl

theorem norm_sq_hilbertEvalLinear [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    ‖hilbertEvalLinear x g‖ ^ 2 = hilbertEmpNormSq x g := by
  rw [PiLp.norm_sq_eq_of_L2, hilbertEmpNormSq_def]
  simp only [hilbertEvalLinear_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum]

@[simp]
theorem norm_hilbertEvalLinear [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (g : 𝒳 → 𝒴) :
    ‖hilbertEvalLinear x g‖ = hilbertEmpNorm x g := by
  rw [hilbertEmpNorm_def, ← norm_sq_hilbertEvalLinear, Real.sqrt_sq (norm_nonneg _)]

theorem inner_hilbertEvalLinear [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (f g : 𝒳 → 𝒴) :
    ⟪hilbertEvalLinear x f, hilbertEvalLinear x g⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f (x i), g (x i)⟫ := by
  rw [PiLp.inner_apply]
  simp only [hilbertEvalLinear_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum]

theorem hilbertEmpNorm_triangle [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ}
    (x : Fin n → 𝒳) (f g h : 𝒳 → 𝒴) :
    hilbertEmpNorm x (f - h) ≤ hilbertEmpNorm x (f - g) + hilbertEmpNorm x (g - h) := by
  rw [← norm_hilbertEvalLinear, ← norm_hilbertEvalLinear, ← norm_hilbertEvalLinear,
    map_sub, map_sub, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ (hilbertEvalLinear x g) _

end EmpiricalNorm

/-! ### 2. Counterexamples Refuting Literal Theorem 3 (`draft_arXiv.tex:1211-1222`) -/

section Counterexamples

private lemma dudleyEntropyIntegral_singleton {T : Type*} [PseudoMetricSpace T]
    (D : ℝ) (u : T) : dudleyEntropyIntegral D ({u} : Set T) = 0 := by
  rw [dudleyEntropyIntegral_def]
  have hfun : (fun ε : ℝ ↦
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) ({u} : Set T)).toNat : ℝ))) =
      fun _ ↦ 0 := by
    ext ε
    simp [Metric.coveringNumber_singleton]
  rw [hfun, integral_zero]

private lemma gaussianReal_Ioc_half_one_pos :
    0 < (gaussianReal 0 1).real (Set.Ioc (1 / 2 : ℝ) 1) := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
  have hvol : volume (Set.Ioc (1 / 2 : ℝ) 1) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioc] at hvol
  norm_num at hvol

private lemma hasLaw_inv_sqrt_sum_gaussianReal {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω : Fin n → ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ω i)
      (gaussianReal 0 1) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have h_indep : iIndepFun (fun i (ω : Fin n → ℝ) ↦ ω i) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_law : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℝ ↦ ω i) (gaussianReal 0 1) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have h_gauss : HasGaussianLaw (fun ω : Fin n → ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ω i)
      μ :=
    (h_indep.hasGaussianLaw_fun_sum fun i ↦ (h_law i).hasGaussianLaw).fun_smul
      (Real.sqrt (n : ℝ))⁻¹
  have h_int_coord : ∀ i : Fin n, Integrable (fun ω : Fin n → ℝ ↦ ω i) μ := fun i ↦
    (h_law i).hasGaussianLaw.integrable
  have h_mean : ∫ ω, (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ω i ∂μ = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_int_coord i]
    have h0 : ∀ i : Fin n, ∫ ω : Fin n → ℝ, ω i ∂μ = 0 := fun i ↦ by
      rw [(h_law i).integral_eq]
      simp
    simp [h0]
  have h_var : Var[fun ω : Fin n → ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ω i; μ] = 1 := by
    have h_memLp : ∀ i : Fin n, MemLp (fun ω : Fin n → ℝ ↦ ω i) 2 μ := fun i ↦
      (h_law i).hasGaussianLaw.memLp_two
    have h_var_i : ∀ i : Fin n, Var[fun ω : Fin n → ℝ ↦ ω i; μ] = 1 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
      simpa using (hmp.variance_fun_comp (f := id) measurable_id.aemeasurable).trans
        variance_id_gaussianReal
    have hsum_eq : (fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i) = ∑ i : Fin n, fun ω : Fin n → ℝ ↦ ω i :=
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun i ω ↦ ω i)).symm
    rw [variance_const_mul, hsum_eq,
      IndepFun.variance_sum (fun i _ ↦ h_memLp i) (fun i _ j _ hij ↦ h_indep.indepFun hij)]
    simp only [h_var_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hn_ne
  have h_meas : AEMeasurable
      (fun ω : Fin n → ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ω i) μ :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_pi_apply i)).aemeasurable
  refine ⟨h_meas, ?_⟩
  simpa [h_mean, h_var] using h_gauss.map_eq_gaussianReal

private lemma lsqRisk_fin1_eq {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → ℝ) (g : Fin 1 → ℝ) :
    let x : Fin n → Fin 1 := fun _ ↦ 0
    let ybar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Y i
    hilbertLsqRisk x Y g = (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - ybar) ^ 2 + (g 0 - ybar) ^ 2 := by
  intro x ybar
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_zero : ∑ i : Fin n, (Y i - ybar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [ybar]
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
  rw [hilbertLsqRisk_def]
  have h_expand : ∑ i : Fin n, ‖Y i - g (x i)‖ ^ 2 =
      ∑ i : Fin n, ((Y i - ybar) ^ 2 + (Y i - ybar) * (2 * (ybar - g 0)) + (g 0 - ybar) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    dsimp only [x]
    ring
  rw [h_expand, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_zero,
    zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

private lemma proj_Icc_10_11_sq_le (y c : ℝ) (hc : c ∈ Set.Icc (10 : ℝ) 11) :
    (max 10 (min 11 y) - y) ^ 2 ≤ (c - y) ^ 2 := by
  have hc10 : 10 ≤ c := hc.1
  have hc11 : c ≤ 11 := hc.2
  by_cases h1 : y ≤ 10
  · have hmin : min 11 y = y := min_eq_right (by linarith)
    have hmax : max 10 (min 11 y) = 10 := by rw [hmin]; exact max_eq_left h1
    rw [hmax]
    have : 0 ≤ 10 - y := by linarith
    have : 10 - y ≤ c - y := by linarith
    nlinarith
  · push Not at h1
    by_cases h2 : y ≤ 11
    · have hmin : min 11 y = y := min_eq_right h2
      have hmax : max 10 (min 11 y) = y := by rw [hmin]; exact max_eq_right h1.le
      rw [hmax, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · push Not at h2
      have hmin : min 11 y = 11 := min_eq_left h2.le
      have hmax : max 10 (min 11 y) = 11 := by rw [hmin]; norm_num
      rw [hmax]
      have : 0 ≤ y - 11 := by linarith
      have : y - 11 ≤ y - c := by linarith
      nlinarith

/-- **Uncentered-ball counterexample (Theorem 3, `draft_arXiv.tex:1211-1222`)**: on $\mathcal{X} =
\mathrm{Fin}\,1$, $x_i = 0$, $\mathcal{Y} = \mathbb{R}$, with fixed regression function $g_0 \equiv
10$, fixed compact class $\mathcal{G} = \{0\} \cup \{g : g(0) \in [10, 11]\}$ (union of `{0}` and a
compact convex set), $\delta_k = (k+1)^{-1}$, and i.i.d. $\mathcal{N}(0, 1)$ noise, the uncentered
ball $\mathcal{B}_n(\delta_k; \mathcal{G}) = \{0\}$ gives Dudley integral
$0 \le \sqrt{n}\delta_k^2$, yet the exact global least-squares estimator $\hat{g}_k \in \mathcal{G}$
exceeds $(2\sqrt{k+1})^{-1}$ with probability bounded below by a universal positive constant
$c > 0$, refuting $\|\hat{g}_k - g_0\|_n = O_P(\delta_k)$. -/
theorem errata_pred_error_hilbert_uncentered_fixed_counterexample :
    ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (μ : ∀ k, Measure (Ω k))
      (x : ∀ k, Fin (k + 1) → Fin 1) (g₀ : Fin 1 → ℝ) (𝒢 : Set (Fin 1 → ℝ)) (δ : ℕ → ℝ)
      (ε : ∀ k, Fin (k + 1) → Ω k → ℝ) (Y : ∀ k, Fin (k + 1) → Ω k → ℝ)
      (gHat : ∀ k, Ω k → Fin 1 → ℝ),
      (∀ k, IsProbabilityMeasure (μ k)) ∧
      (∀ k, iIndepFun (ε k) (μ k)) ∧
      (∀ k i, HasLaw (ε k i) (gaussianReal 0 1) (μ k)) ∧
      (∀ k i ω, Y k i ω = g₀ (x k i) + ε k i ω) ∧
      g₀ ∈ 𝒢 ∧ (0 : Fin 1 → ℝ) ∈ 𝒢 ∧ IsCompact 𝒢 ∧
      Convex ℝ {g : Fin 1 → ℝ | g 0 ∈ Set.Icc (10 : ℝ) 11} ∧
      (∀ k, 0 < δ k ∧
        hilbertEmpBall (x k) (δ k) 𝒢 = {(0 : Fin 1 → ℝ)} ∧
        dudleyEntropyIntegral (δ k) (hilbertEvalLinear (x k) '' hilbertEmpBall (x k) (δ k) 𝒢) ≤
          1 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ k) ^ 2) ∧
      (∀ k ω, gHat k ω ∈ 𝒢 ∧
        ∀ g ∈ 𝒢, hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gHat k ω) ≤
          hilbertLsqRisk (x k) (fun i ↦ Y k i ω) g) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k,
        c ≤ (μ k).real {ω | (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ <
          hilbertEmpNorm (x k) (gHat k ω - g₀)}) ∧
      ¬ IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (x k) (gHat k ω - g₀)) δ := by
  let Ω : ℕ → Type := fun k ↦ Fin (k + 1) → ℝ
  let μ : ∀ k, Measure (Ω k) := fun k ↦ Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1
  let x : ∀ k, Fin (k + 1) → Fin 1 := fun _ _ ↦ 0
  let g₀ : Fin 1 → ℝ := fun _ ↦ 10
  let 𝒢_conv : Set (Fin 1 → ℝ) := {g : Fin 1 → ℝ | g 0 ∈ Set.Icc (10 : ℝ) 11}
  let 𝒢 : Set (Fin 1 → ℝ) := insert 0 𝒢_conv
  let δ : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  let ε : ∀ k, Fin (k + 1) → Ω k → ℝ := fun _ i ω ↦ ω i
  let Y : ∀ k, Fin (k + 1) → Ω k → ℝ := fun k i ω ↦ 10 + ω i
  let ybar : ∀ k, Ω k → ℝ := fun k ω ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), Y k i ω
  let cproj : ∀ k, Ω k → ℝ := fun k ω ↦ max 10 (min 11 (ybar k ω))
  let gHat : ∀ k, Ω k → Fin 1 → ℝ := fun k ω ↦
    if (ybar k ω) ^ 2 < (cproj k ω - ybar k ω) ^ 2 then 0 else fun _ ↦ cproj k ω
  have h_emp : ∀ k (g : Fin 1 → ℝ), hilbertEmpNorm (x k) g = |g 0| := fun k g ↦ by
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hilbertEmpNorm_def, hilbertEmpNormSq_def]
    simp only [x, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, Real.sqrt_sq_eq_abs]
  have hcproj_mem : ∀ k ω, cproj k ω ∈ Set.Icc (10 : ℝ) 11 := fun k ω ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h𝒢_conv : Convex ℝ 𝒢_conv := by
    intro f hf g hg a b ha hb hab
    simp only [𝒢_conv, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf hg ⊢
    exact ⟨by nlinarith [hf.1, hg.1], by nlinarith [hf.2, hg.2]⟩
  have h𝒢_compact : IsCompact 𝒢 := by
    have h_eq : 𝒢_conv = (Homeomorph.funUnique (Fin 1) ℝ).symm '' Set.Icc (10 : ℝ) 11 := by
      ext g
      simp only [𝒢_conv, Set.mem_ofPred_eq, Set.mem_image, Homeomorph.funUnique_symm_apply]
      exact ⟨fun hg ↦ ⟨g 0, hg, funext fun i ↦ by fin_cases i; rfl⟩,
        fun ⟨r, hr, hrg⟩ ↦ by rw [← hrg]; exact hr⟩
    exact isCompact_singleton.union
      (h_eq ▸ isCompact_Icc.image (Homeomorph.funUnique _ _).symm.continuous)
  have h_lower : ∀ k, (gaussianReal 0 1).real (Set.Ioc (1 / 2 : ℝ) 1) ≤
      (μ k).real {ω | (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ <
        hilbertEmpNorm (x k) (gHat k ω - g₀)} := by
    intro k
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1_le : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k)
    let Z : Ω k → ℝ := fun ω ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (k + 1), ω i
    have hZ_law : HasLaw Z (gaussianReal 0 1) (μ k) :=
      hasLaw_inv_sqrt_sum_gaussianReal (Nat.succ_pos k)
    have hsub : {ω : Ω k | Z ω ∈ Set.Ioc (1 / 2 : ℝ) 1} ⊆
        {ω : Ω k | (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ <
          hilbertEmpNorm (x k) (gHat k ω - g₀)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hω ⊢
      let ebar : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), ω i
      have hebar_eq : ebar = Z ω / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        dsimp only [ebar, Z]
        rw [div_eq_mul_inv, mul_comm (Z ω), ← mul_assoc, ← mul_inv_rev,
          Real.mul_self_sqrt hn_pos.le]
      have hybar_eq : ybar k ω = 10 + ebar := by
        dsimp only [ybar, Y, ebar]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hebar_lo : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ < ebar := by
        rw [hebar_eq, lt_div_iff₀ hsqrt_pos]
        calc (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt ((k + 1 : ℕ) : ℝ)
            = 2⁻¹ := by field_simp [hsqrt_pos.ne']
          _ < Z ω := by linarith [hω.1]
      have hebar_hi : ebar ≤ 1 := by
        rw [hebar_eq, div_le_one hsqrt_pos]
        exact hω.2.trans h1_le
      have hybar_mem : ybar k ω ∈ Set.Icc (10 : ℝ) 11 := by
        rw [hybar_eq]
        exact ⟨by linarith [inv_pos.mpr (by positivity : 0 < 2 * Real.sqrt ((k + 1 : ℕ) : ℝ))],
          by linarith⟩
      have hcproj_eq : cproj k ω = ybar k ω := by
        dsimp only [cproj]
        rw [min_eq_right hybar_mem.2, max_eq_right hybar_mem.1]
      have h_not_lt : ¬ (ybar k ω) ^ 2 < (cproj k ω - ybar k ω) ^ 2 := by
        rw [hcproj_eq, sub_self, zero_pow two_ne_zero]
        exact not_lt.mpr (sq_nonneg _)
      have hgHat_eq : gHat k ω = fun _ ↦ ybar k ω := by
        dsimp only [gHat]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h_not_lt h), hcproj_eq]
      rw [h_emp k (gHat k ω - g₀)]
      simp only [hgHat_eq, Pi.sub_apply, g₀, hybar_eq, add_sub_cancel_left]
      exact hebar_lo.trans_le (le_abs_self ebar)
    have h_meas_eq : (μ k).real {ω : Ω k | Z ω ∈ Set.Ioc (1 / 2 : ℝ) 1} =
        (gaussianReal 0 1).real (Set.Ioc (1 / 2 : ℝ) 1) := by
      rw [← hZ_law.map_eq, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioc]
      rfl
    exact h_meas_eq.ge.trans (measureReal_mono hsub)
  refine ⟨Ω, fun _ ↦ inferInstance, μ, x, g₀, 𝒢, δ, ε, Y, gHat,
    fun _ ↦ inferInstance,
    fun _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun k i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩,
    fun _ _ _ ↦ rfl,
    Set.mem_insert_of_mem _ ⟨le_rfl, by norm_num⟩,
    Set.mem_insert _ _, h𝒢_compact, h𝒢_conv, ?_, ?_,
    ⟨_, gaussianReal_Ioc_half_one_pos, h_lower⟩, ?_⟩
  · intro k
    have hδ_pos : 0 < δ k := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hball : hilbertEmpBall (x k) (δ k) 𝒢 = {(0 : Fin 1 → ℝ)} := by
      ext g
      simp only [mem_hilbertEmpBall_iff, Set.mem_singleton_iff, h_emp k g]
      constructor
      · rintro ⟨hg, hle⟩
        rcases hg with rfl | hg
        · rfl
        · have hδ_le : δ k ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
          linarith [hg.1, le_abs_self (g 0)]
      · rintro rfl
        exact ⟨Set.mem_insert _ _, by simp [hδ_pos.le]⟩
    refine ⟨hδ_pos, hball, ?_⟩
    rw [hball, Set.image_singleton, map_zero, dudleyEntropyIntegral_singleton]
    positivity
  · intro k ω
    have hmem : gHat k ω ∈ 𝒢 := by
      dsimp only [gHat]
      split_ifs
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hcproj_mem k ω)
    refine ⟨hmem, fun g hg ↦ ?_⟩
    rw [lsqRisk_fin1_eq (Nat.succ_pos k), lsqRisk_fin1_eq (Nat.succ_pos k)]
    refine add_le_add_right ?_ _
    have h0 : ((0 : Fin 1 → ℝ) 0 - ybar k ω) ^ 2 = ybar k ω ^ 2 := by simp
    dsimp only [gHat]
    split_ifs with hlt
    · rcases hg with rfl | hg
      · simp
      · rw [h0]; exact hlt.le.trans (proj_Icc_10_11_sq_le (ybar k ω) (g 0) hg)
    · rcases hg with rfl | hg
      · rw [h0]; exact le_of_not_gt hlt
      · exact proj_Icc_10_11_sq_le (ybar k ω) (g 0) hg
  · intro hBigO
    let c := (gaussianReal 0 1).real (Set.Ioc (1 / 2 : ℝ) 1)
    have hc : 0 < c := gaussianReal_Ioc_half_one_pos
    obtain ⟨M, hM, htail⟩ := (isBigOInProbability_def _ _ _).mp hBigO (c / 2) (half_pos hc)
    let k : ℕ := Nat.ceil (4 * M ^ 2)
    have hk_bound : 4 * M ^ 2 ≤ ((k + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil (4 * M ^ 2)).trans (by exact_mod_cast Nat.le_succ k)
    have h2M_le : 2 * M ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrate_le : M * |δ k| ≤ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
      have hδ_pos : 0 < δ k := inv_pos.mpr hn_pos
      rw [abs_of_pos hδ_pos]
      dsimp only [δ]
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hn_pos (by positivity), one_mul]
      calc M * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))
          = (2 * M) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
        _ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsub : {ω | (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ <
          hilbertEmpNorm (x k) (gHat k ω - g₀)} ⊆
        {ω | M * |δ k| < |hilbertEmpNorm (x k) (gHat k ω - g₀)|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_of_nonneg (hilbertEmpNorm_nonneg _ _)]
      exact hrate_le.trans_lt hω
    linarith [h_lower k, measureReal_mono hsub (measure_ne_top (μ k) _), htail k]

/-- **Non-star-shaped centered counterexample (Theorem 3, `draft_arXiv.tex:1211-1222`)**: even
after centering around $g_0 \equiv 0$, on $\mathcal{X} = \mathbb{N}$, $x_i = i$,
$\mathcal{Y} = \mathbb{R}$, with fixed class
$\mathcal{G} = \{0\} \cup \{g : \mathbb{N} \to \mathbb{R} \mid \forall t,\, g(t) \in \{-1, 1\}\}$
(not star-shaped at $0$), $\delta_k = (2\sqrt{k+1})^{-1}$, and i.i.d. $\mathcal{N}(0, 1)$ noise,
the centered empirical ball $\mathcal{B}_n(\delta_k; \mathcal{G} - g_0)$ equals $\{0\}$ with
Dudley integral $0 \le \sqrt{n}\delta_k^2$, yet the global least-squares estimator
$\hat{g}_k \in \mathcal{G}$ satisfies $\|\hat{g}_k - g_0\|_n = 1$ with
probability tending to $1$, refuting $\|\hat{g}_k - g_0\|_n = O_P(\delta_k)$. -/
theorem errata_pred_error_hilbert_non_starshaped_counterexample :
    ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (μ : ∀ k, Measure (Ω k))
      (x : ∀ k, Fin (k + 1) → ℕ) (g₀ : ℕ → ℝ) (𝒢 : Set (ℕ → ℝ)) (δ : ℕ → ℝ)
      (ε : ∀ k, Fin (k + 1) → Ω k → ℝ) (Y : ∀ k, Fin (k + 1) → Ω k → ℝ)
      (gHat : ∀ k, Ω k → ℕ → ℝ),
      (∀ k, IsProbabilityMeasure (μ k)) ∧
      (∀ k, iIndepFun (ε k) (μ k)) ∧
      (∀ k i, HasLaw (ε k i) (gaussianReal 0 1) (μ k)) ∧
      (∀ k i ω, Y k i ω = g₀ (x k i) + ε k i ω) ∧
      g₀ ∈ 𝒢 ∧ ¬ StarConvex ℝ g₀ 𝒢 ∧
      (∀ k, 0 < δ k ∧
        hilbertEmpBall (x k) (δ k) ((fun g ↦ g - g₀) '' 𝒢) = {(0 : ℕ → ℝ)} ∧
        dudleyEntropyIntegral (δ k)
            (hilbertEvalLinear (x k) ''
              hilbertEmpBall (x k) (δ k) ((fun g ↦ g - g₀) '' 𝒢)) ≤
          1 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ k) ^ 2) ∧
      (∀ k ω, gHat k ω ∈ 𝒢 ∧
        ∀ g ∈ 𝒢, hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gHat k ω) ≤
          hilbertLsqRisk (x k) (fun i ↦ Y k i ω) g) ∧
      Tendsto (fun k ↦ (μ k).real {ω | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1})
        atTop (𝓝 1) ∧
      ¬ IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (x k) (gHat k ω - g₀)) δ := by
  let Ω : ℕ → Type := fun k ↦ Fin (k + 1) → ℝ
  let μ : ∀ k, Measure (Ω k) := fun k ↦ Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1
  let x : ∀ k, Fin (k + 1) → ℕ := fun _ i ↦ i.1
  let g₀ : ℕ → ℝ := 0
  let 𝒢_pm : Set (ℕ → ℝ) := {g : ℕ → ℝ | ∀ t : ℕ, g t = 1 ∨ g t = -1}
  let 𝒢 : Set (ℕ → ℝ) := insert 0 𝒢_pm
  let δ : ℕ → ℝ := fun k ↦ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
  let ε : ∀ k, Fin (k + 1) → Ω k → ℝ := fun _ i ω ↦ ω i
  let Y : ∀ k, Fin (k + 1) → Ω k → ℝ := fun _ i ω ↦ ω i
  let absBar : ∀ k, Ω k → ℝ := fun k ω ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), |ω i|
  let gStar : ∀ k, Ω k → ℕ → ℝ := fun k ω t ↦
    if ht : t < k + 1 then (if 0 ≤ ω ⟨t, ht⟩ then 1 else -1) else 1
  let gHat : ∀ k, Ω k → ℕ → ℝ := fun k ω ↦ if 1 / 2 < absBar k ω then gStar k ω else 0
  have h_emp_pm : ∀ k {g : ℕ → ℝ}, g ∈ 𝒢_pm → hilbertEmpNorm (x k) g = 1 := fun k g hg ↦ by
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hilbertEmpNorm_def, hilbertEmpNormSq_def]
    have hsq : ∀ i : Fin (k + 1), ‖g (x k i)‖ ^ 2 = 1 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      rcases hg (x k i) with h1 | h1 <;> rw [h1] <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hk_ne, Real.sqrt_one]
  have h_center_img : (fun g : ℕ → ℝ ↦ g - g₀) '' 𝒢 = 𝒢 := by
    ext g
    simp [g₀]
  have h_gStar_mem : ∀ k ω, gStar k ω ∈ 𝒢_pm := fun k ω t ↦ by
    dsimp only [gStar]
    split_ifs <;> simp
  have h_not_star : ¬ StarConvex ℝ g₀ 𝒢 := by
    intro hstar
    have h1_mem : (fun _ : ℕ ↦ (1 : ℝ)) ∈ 𝒢 := Set.mem_insert_of_mem _ fun _ ↦ Or.inl rfl
    have hhalf : ((1 / 2 : ℝ) • fun _ : ℕ ↦ (1 : ℝ)) ∈ 𝒢 := by
      simpa [g₀] using hstar h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rcases hhalf with h0 | hpm
    · have := congrFun h0 0
      norm_num at this
    · rcases hpm 0 with h1 | h1 <;> norm_num at h1
  have h_tendsto :
      Tendsto (fun k ↦ (μ k).real {ω | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1}) atTop (𝓝 1) := by
    let m₀ : ℝ := Real.sqrt (2 / Real.pi)
    have hm₀_gt : 1 / 2 < m₀ := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have h1 : (1 / 2 : ℝ) ^ 2 < 2 / 4 := by norm_num
      have h2 : (2 : ℝ) / 4 < 2 / Real.pi :=
        div_lt_div_of_pos_left two_pos Real.pi_pos Real.pi_lt_four
      exact h1.trans h2
    let c₀ : ℝ := m₀ - 1 / 2
    have hc₀_pos : 0 < c₀ := sub_pos.mpr hm₀_gt
    have h_tail_le : ∀ k, (μ k).real {ω | absBar k ω ≤ 1 / 2} ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ / c₀ ^ 2 := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have h_indep : iIndepFun (fun i (ω : Ω k) ↦ |ω i|) (μ k) :=
        (iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ gaussianReal 0 1)
          fun _ ↦ aemeasurable_id).comp (fun _ z ↦ |z|) (fun _ ↦ continuous_abs.measurable)
      have h_law : ∀ i : Fin (k + 1), HasLaw (fun ω : Ω k ↦ ω i) (gaussianReal 0 1) (μ k) :=
        fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
      have h_memLp : ∀ i : Fin (k + 1), MemLp (fun ω : Ω k ↦ |ω i|) 2 (μ k) := fun i ↦ by
        simpa [Real.norm_eq_abs] using (h_law i).hasGaussianLaw.memLp_two.norm
      have h_int_abs : ∀ i : Fin (k + 1), ∫ ω : Ω k, |ω i| ∂(μ k) = m₀ := fun i ↦ by
        rw [show (fun ω : Ω k ↦ |ω i|) = fun ω ↦ abs ((fun ω : Ω k ↦ ω i) ω) from rfl,
          ← integral_map (h_law i).aemeasurable continuous_abs.aestronglyMeasurable,
          (h_law i).map_eq]
        simpa [m₀] using TauCeti.Probability.integral_abs_gaussianReal 1
      have h_mean : ∫ ω : Ω k, absBar k ω ∂(μ k) = m₀ := by
        dsimp only [absBar]
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ ↦ (h_memLp i).integrable one_le_two]
        simp only [h_int_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
      have h_var_i : ∀ i : Fin (k + 1), Var[fun ω : Ω k ↦ |ω i|; μ k] ≤ 1 := fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) i
        rw [hmp.variance_fun_comp (f := abs) continuous_abs.aemeasurable]
        refine (variance_le_expectation_sq continuous_abs.aestronglyMeasurable).trans_eq ?_
        have hsq_eq : (fun z : ℝ ↦ (abs z) ^ 2) = fun z : ℝ ↦ z ^ 2 := funext fun z ↦ sq_abs z
        change ∫ z : ℝ, (abs z) ^ 2 ∂gaussianReal 0 1 = 1
        rw [hsq_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1]
        norm_num
      have h_var : Var[absBar k; μ k] ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have hsum_eq : (fun ω : Ω k ↦ ∑ i : Fin (k + 1), |ω i|) =
            ∑ i : Fin (k + 1), fun ω : Ω k ↦ |ω i| :=
          funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun i ω ↦ |ω i|)).symm
        change Var[fun ω : Ω k ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), |ω i|; μ k] ≤ _
        rw [variance_const_mul, hsum_eq,
          IndepFun.variance_sum (fun i _ ↦ h_memLp i) (fun i _ j _ hij ↦ h_indep.indepFun hij)]
        calc ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i : Fin (k + 1), Var[fun ω : Ω k ↦ |ω i|; μ k]
            ≤ ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ _i : Fin (k + 1), (1 : ℝ) := by
              gcongr; exact h_var_i _
          _ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                sq, mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one]
      have h_memLp_bar : MemLp (absBar k) 2 (μ k) := by
        have hsum : MemLp (∑ i : Fin (k + 1), fun ω : Ω k ↦ |ω i|) 2 (μ k) :=
          Finset.sum_induction (fun i (ω : Ω k) ↦ |ω i|) (fun f ↦ MemLp f 2 (μ k))
            (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun i _ ↦ h_memLp i
        have heq : absBar k = ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (k + 1), fun ω : Ω k ↦ |ω i| := by
          ext ω; simp [absBar]
        rw [heq]
        exact hsum.const_smul _
      have hsub : {ω : Ω k | absBar k ω ≤ 1 / 2} ⊆
          {ω : Ω k | c₀ ≤ |absBar k ω - (μ k)[absBar k]|} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [h_mean]
        have h1 : c₀ ≤ m₀ - absBar k ω := by dsimp only [c₀]; linarith
        exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      have hcheb := meas_ge_le_variance_div_sq h_memLp_bar hc₀_pos
      refine (measureReal_mono hsub).trans ?_
      rw [measureReal_def]
      refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
        hcheb).trans ?_
      exact div_le_div_of_nonneg_right h_var (sq_nonneg c₀)
    have h_lower_one : ∀ k, 1 - ((k + 1 : ℕ) : ℝ)⁻¹ / c₀ ^ 2 ≤
        (μ k).real {ω | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1} := fun k ↦ by
      have hmeas_abs : Measurable (absBar k) :=
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          continuous_abs.measurable.comp (measurable_pi_apply i))
      have hsub : {ω : Ω k | 1 / 2 < absBar k ω} ⊆
          {ω : Ω k | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hg : gHat k ω = gStar k ω := ite_eq_left_iff.mpr fun h ↦ False.elim (h hω)
        rw [hg, show gStar k ω - g₀ = gStar k ω by simp [g₀]]
        exact h_emp_pm k (h_gStar_mem k ω)
      have hcompl : {ω : Ω k | 1 / 2 < absBar k ω}ᶜ = {ω : Ω k | absBar k ω ≤ 1 / 2} := by
        ext ω; simp [not_lt]
      have hprob : 1 - (μ k).real {ω | absBar k ω ≤ 1 / 2} =
          (μ k).real {ω | 1 / 2 < absBar k ω} := by
        rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hmeas_abs)]
        ring
      calc 1 - ((k + 1 : ℕ) : ℝ)⁻¹ / c₀ ^ 2
          ≤ 1 - (μ k).real {ω | absBar k ω ≤ 1 / 2} := sub_le_sub_left (h_tail_le k) 1
        _ = (μ k).real {ω | 1 / 2 < absBar k ω} := hprob
        _ ≤ (μ k).real {ω | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1} :=
            measureReal_mono hsub (measure_ne_top _ _)
    have h_inv_zero : Tendsto (fun k : ℕ ↦ 1 - ((k + 1 : ℕ) : ℝ)⁻¹ / c₀ ^ 2) atTop (𝓝 1) := by
      have ht : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.sub (ht.div_const (c₀ ^ 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_inv_zero tendsto_const_nhds
      h_lower_one (fun k ↦ measureReal_le_one)
  refine ⟨Ω, fun _ ↦ inferInstance, μ, x, g₀, 𝒢, δ, ε, Y, gHat,
    fun _ ↦ inferInstance,
    fun _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun k i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩,
    fun _ _ _ ↦ (zero_add _).symm,
    Set.mem_insert _ _, h_not_star, ?_, ?_, h_tendsto, ?_⟩
  · intro k
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hδ_pos : 0 < δ k := inv_pos.mpr (by positivity)
    have hδ_lt_one : δ k < 1 := by
      dsimp only [δ]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k)
      rw [inv_lt_one_iff₀]
      exact Or.inr (by linarith)
    have hball : hilbertEmpBall (x k) (δ k) ((fun g ↦ g - g₀) '' 𝒢) = {(0 : ℕ → ℝ)} := by
      rw [h_center_img]
      ext g
      simp only [mem_hilbertEmpBall_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hle⟩
        rcases hg with rfl | hg
        · rfl
        · rw [h_emp_pm k hg] at hle
          linarith
      · rintro rfl
        exact ⟨Set.mem_insert _ _, by simp [hδ_pos.le]⟩
    refine ⟨hδ_pos, hball, ?_⟩
    rw [hball, Set.image_singleton, map_zero, dudleyEntropyIntegral_singleton]
    positivity
  · intro k ω
    have hmem : gHat k ω ∈ 𝒢 := by
      dsimp only [gHat]
      split_ifs
      · exact Set.mem_insert_of_mem _ (h_gStar_mem k ω)
      · exact Set.mem_insert _ _
    refine ⟨hmem, fun g hg ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hgi_sq : ∀ i : Fin (k + 1), (gStar k ω (x k i)) ^ 2 = 1 := fun i ↦ by
      rcases h_gStar_mem k ω (x k i) with hs | hs <;> rw [hs] <;> norm_num
    have hstar_inner : ∀ i : Fin (k + 1), ω i * gStar k ω (x k i) = |ω i| := fun i ↦ by
      dsimp only [gStar, x]
      split_ifs with hlt hnonneg
      · simp [abs_of_nonneg hnonneg]
      · simp [abs_of_neg (lt_of_not_ge hnonneg)]
      · exact False.elim (hlt i.isLt)
    have hstar_le_pm : ∀ h ∈ 𝒢_pm,
        hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gStar k ω) ≤
          hilbertLsqRisk (x k) (fun i ↦ Y k i ω) h := fun h hh ↦ by
      rw [hilbertLsqRisk_def, hilbertLsqRisk_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      have hhi_sq : (h (x k i)) ^ 2 = 1 := by
        rcases hh (x k i) with hs | hs <;> rw [hs] <;> norm_num
      have hh_inner : ω i * h (x k i) ≤ |ω i| := by
        rcases hh (x k i) with hs | hs <;> rw [hs]
        · simpa using le_abs_self (ω i)
        · simpa [mul_neg] using neg_le_abs (ω i)
      have _ := hgi_sq i; have _ := hstar_inner i; dsimp only [Y]; nlinarith
    have hstar_vs_zero :
        hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gStar k ω) -
          hilbertLsqRisk (x k) (fun i ↦ Y k i ω) 0 = 1 - 2 * absBar k ω := by
      rw [hilbertLsqRisk_def, hilbertLsqRisk_def]
      have hterm : ∀ i : Fin (k + 1),
          ‖Y k i ω - gStar k ω (x k i)‖ ^ 2 - ‖Y k i ω - (0 : ℕ → ℝ) (x k i)‖ ^ 2 =
            1 - 2 * |ω i| := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_zero]
        have _ := hgi_sq i; have _ := hstar_inner i; dsimp only [Y]; linarith
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      dsimp only [absBar]; rw [mul_sub, inv_mul_cancel₀ hn_pos.ne']; ring
    dsimp only [gHat]
    split_ifs with hlt
    · rcases hg with rfl | hg
      · linarith
      · exact hstar_le_pm g hg
    · have hle : 0 ≤ hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gStar k ω) -
          hilbertLsqRisk (x k) (fun i ↦ Y k i ω) 0 := by linarith [not_lt.mp hlt]
      rcases hg with rfl | hg
      · exact le_rfl
      · linarith [hstar_le_pm g hg]
  · intro hBigO
    obtain ⟨M, hM, htail⟩ := (isBigOInProbability_def _ _ _).mp hBigO (1 / 4) (by norm_num)
    have h_ev_prob : ∀ᶠ k in atTop,
        (1 / 2 : ℝ) < (μ k).real {ω | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1} :=
      h_tendsto.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have h_ev_rate : ∀ᶠ k : ℕ in atTop, M * |δ k| < 1 := by
      have h_lim : Tendsto (fun k : ℕ ↦ M * |δ k|) atTop (𝓝 0) := by
        have hδ_lim : Tendsto δ atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          exact tendsto_inv_atTop_zero.comp (h1.const_mul_atTop two_pos)
        simpa using hδ_lim.abs.const_mul M
      exact h_lim.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨k, hk_prob, hk_rate⟩ := (h_ev_prob.and h_ev_rate).exists
    have hsub : {ω : Ω k | hilbertEmpNorm (x k) (gHat k ω - g₀) = 1} ⊆
        {ω : Ω k | M * |δ k| < |hilbertEmpNorm (x k) (gHat k ω - g₀)|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω, abs_one]
      exact hk_rate
    linarith [measureReal_mono hsub (measure_ne_top (μ k) _), htail k]

end Counterexamples

/-! ### 3. Form A: Finite-Dimensional Subspace Least-Squares Prediction Error -/

section SubspaceProjection

private lemma norm_sq_hilbertEvalLinear_le_two_inner_of_add {𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] {n : ℕ} (x : Fin n → 𝒳) (g₀ g : 𝒳 → 𝒴)
    (ε_vec Y_vec : Fin n → 𝒴) (hY : ∀ i, Y_vec i = g₀ (x i) + ε_vec i)
    (hrisk : hilbertLsqRisk x Y_vec g ≤ hilbertLsqRisk x Y_vec g₀) :
    let η : PiLp 2 (fun _ : Fin n ↦ 𝒴) :=
      WithLp.toLp 2 (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ε_vec i)
    ‖hilbertEvalLinear x (g - g₀)‖ ^ 2 ≤ 2 * ⟪η, hilbertEvalLinear x (g - g₀)⟫ := by
  intro η
  let v := hilbertEvalLinear x (g - g₀)
  have hnorm_sub : ‖η - v‖ ^ 2 = hilbertLsqRisk x Y_vec g := by
    rw [PiLp.norm_sq_eq_of_L2, hilbertLsqRisk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, hilbertEvalLinear_apply, Pi.sub_apply, η, v, ← smul_sub,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      hY i, show g₀ (x i) + ε_vec i - g (x i) = ε_vec i - (g (x i) - g₀ (x i)) by abel]
  have hnorm_zero : ‖η‖ ^ 2 = hilbertLsqRisk x Y_vec g₀ := by
    rw [PiLp.norm_sq_eq_of_L2, hilbertLsqRisk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [η, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), hY i, add_sub_cancel_left]
  have hle : ‖η - v‖ ^ 2 ≤ ‖η‖ ^ 2 := by rw [hnorm_sub, hnorm_zero]; exact hrisk
  rw [norm_sub_sq_real] at hle; linarith

private lemma norm_sq_le_four_sum_inner_sq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [FiniteDimensional ℝ W] {η v : E} (hv : v ∈ W)
    (hle : ‖v‖ ^ 2 ≤ 2 * ⟪η, v⟫) :
    ‖v‖ ^ 2 ≤ 4 * ∑ j : Fin (Module.finrank ℝ W), ⟪η, (stdOrthonormalBasis ℝ W j : E)⟫ ^ 2 := by
  let b := stdOrthonormalBasis ℝ W
  let vW : W := ⟨v, hv⟩
  have hv_repr : v = ∑ j : Fin (Module.finrank ℝ W), ⟪b j, vW⟫ • (b j : E) := by
    simpa [vW] using (congrArg Subtype.val (b.sum_repr' vW)).symm
  have hinner_eq : ⟪η, v⟫ = ∑ j : Fin (Module.finrank ℝ W), ⟪b j, vW⟫ * ⟪η, (b j : E)⟫ := by
    rw [hv_repr, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
  have hparseval : ∑ j : Fin (Module.finrank ℝ W), ⟪b j, vW⟫ ^ 2 = ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs, vW] using b.sum_sq_norm_inner_right vW
  have hcs : ⟪η, v⟫ ^ 2 ≤ ‖v‖ ^ 2 * ∑ j : Fin (Module.finrank ℝ W), ⟪η, (b j : E)⟫ ^ 2 := by
    rw [hinner_eq, ← hparseval]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0, zero_pow two_ne_zero]; positivity
  · have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv0
    have hsq : (‖v‖ ^ 2) ^ 2 ≤ 4 * ⟪η, v⟫ ^ 2 := by
      have : (‖v‖ ^ 2) ^ 2 ≤ (2 * ⟪η, v⟫) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2; linarith
    have hmul : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤
        ‖v‖ ^ 2 * (4 * ∑ j : Fin (Module.finrank ℝ W), ⟪η, (b j : E)⟫ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left hmul hv2_pos

private lemma integrable_and_integral_inner_weighted_noise_sq_le {𝒴 Ω : Type*}
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (ε : Fin n → Ω → 𝒴) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (u : PiLp 2 (fun _ : Fin n ↦ 𝒴)) :
    let η : Ω → PiLp 2 (fun _ : Fin n ↦ 𝒴) :=
      fun ω ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ε i ω)
    Integrable (fun ω ↦ ⟪η ω, u⟫ ^ 2) μ ∧ ∫ ω, ⟪η ω, u⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖u‖ ^ 2 / (n : ℝ) := by
  intro η
  let X : Fin n → Ω → ℝ := fun i ω ↦ ⟪ε i ω, u.ofLp i⟫
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (continuous_id.inner continuous_const).measurable.comp (hε_meas i)
  have hX_indep : iIndepFun X μ := hε_indep.comp (fun i y ↦ ⟪y, u.ofLp i⟫)
    fun _ ↦ (continuous_id.inner continuous_const).measurable
  have hX_pt : ∀ i ω, (X i ω) ^ 2 ≤ ‖ε i ω‖ ^ 2 * ‖u.ofLp i‖ ^ 2 := fun i ω ↦ by
    rw [← sq_abs (X i ω)]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (ε i ω) (u.ofLp i)) 2).trans_eq (mul_pow _ _ _)
  have hX_sq_int : ∀ i, Integrable (fun ω ↦ (X i ω) ^ 2) μ := fun i ↦
    ((hε_int i).mul_const (‖u.ofLp i‖ ^ 2)).mono'
      ((hX_meas i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hX_pt i ω)
  have hX_memLp : ∀ i, MemLp (X i) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq (hX_meas i).aestronglyMeasurable).mpr (hX_sq_int i)
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  let Y : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * S ω
  have hY_eq : (fun ω ↦ ⟪η ω, u⟫) = Y := by
    ext ω; rw [PiLp.inner_apply]
    simp only [η, real_inner_smul_left, ← Finset.mul_sum, Y, S, X]
  have hS_eq : S = ∑ i : Fin n, X i := by ext ω; simp [S]
  have hS_memLp : MemLp S 2 μ := by
    rw [hS_eq]
    exact Finset.sum_induction X (fun f ↦ MemLp f 2 μ) (fun _ _ ha hb ↦ ha.add hb)
      MeasureTheory.MemLp.zero fun i _ ↦ hX_memLp i
  have hY_memLp : MemLp Y 2 μ := hS_memLp.const_smul (Real.sqrt (n : ℝ))⁻¹
  have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hY_memLp.aestronglyMeasurable).mp hY_memLp
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    dsimp only [Y, S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_memLp i).integrable one_le_two]
    simp [X, hε_mean]
  have hX_var_le : ∀ i, Var[X i; μ] ≤ σ ^ 2 * ‖u.ofLp i‖ ^ 2 := fun i ↦ by
    rw [variance_eq_sub (hX_memLp i), show ∫ ω, X i ω ∂μ = 0 from hε_mean i (u.ofLp i)]
    simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero]
    calc ∫ ω, X i ω ^ 2 ∂μ ≤ ∫ ω, ‖ε i ω‖ ^ 2 * ‖u.ofLp i‖ ^ 2 ∂μ :=
          integral_mono (hX_sq_int i) ((hε_int i).mul_const _) (hX_pt i)
      _ = (∫ ω, ‖ε i ω‖ ^ 2 ∂μ) * ‖u.ofLp i‖ ^ 2 := integral_mul_const _ _
      _ ≤ σ ^ 2 * ‖u.ofLp i‖ ^ 2 := mul_le_mul_of_nonneg_right (hε_var i) (sq_nonneg _)
  have hY_sq_le : ∫ ω, (Y ω) ^ 2 ∂μ ≤ σ ^ 2 * ‖u‖ ^ 2 / (n : ℝ) := by
    have hvar_eq : Var[Y; μ] = ∫ ω, (Y ω) ^ 2 ∂μ := by rw [variance_eq_sub hY_memLp]; simp [hY_mean]
    rw [← hvar_eq]
    change Var[fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * S ω; μ] ≤ _
    rw [variance_const_mul, hS_eq,
      IndepFun.variance_sum (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hX_indep.indepFun hij),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X i; μ]
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, σ ^ 2 * ‖u.ofLp i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hX_var_le i) (by positivity)
      _ = (n : ℝ)⁻¹ * (σ ^ 2 * ∑ i : Fin n, ‖u.ofLp i‖ ^ 2) := by rw [← Finset.mul_sum]
      _ = σ ^ 2 * ‖u‖ ^ 2 / (n : ℝ) := by
          rw [← PiLp.norm_sq_eq_of_L2, div_eq_inv_mul, mul_comm (n : ℝ)⁻¹]
  have hY_sq_eq : (fun ω ↦ ⟪η ω, u⟫ ^ 2) = fun ω ↦ (Y ω) ^ 2 := by
    ext ω; exact congrArg (· ^ 2) (congrFun hY_eq ω)
  exact ⟨hY_sq_eq ▸ hY_sq_int, hY_sq_eq ▸ hY_sq_le⟩

private lemma subspace_orthonormal_domination {𝒳 𝒴 Ω : Type*}
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (x : Fin n → 𝒳) (W : Submodule ℝ (𝒳 → 𝒴))
    [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω - g₀ ∈ W ∧ ∀ g, g - g₀ ∈ W →
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g) :
    ∃ Z : Ω → ℝ, (∀ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ≤ Z ω ∧ 0 ≤ Z ω) ∧ Integrable Z μ ∧
      ∫ ω, Z ω ∂μ ≤
        4 * (Module.finrank ℝ (Submodule.map (hilbertEvalLinear x) W) : ℝ) * σ ^ 2 / (n : ℝ) := by
  let E := PiLp 2 (fun _ : Fin n ↦ 𝒴)
  let W_n : Submodule ℝ E := Submodule.map (hilbertEvalLinear x) W
  let b := stdOrthonormalBasis ℝ W_n
  let η : Ω → E := fun ω ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ε i ω)
  let Z : Ω → ℝ := fun ω ↦ 4 * ∑ j : Fin (Module.finrank ℝ W_n), ⟪η ω, (b j : E)⟫ ^ 2
  have hpt : ∀ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ≤ Z ω ∧ 0 ≤ Z ω := fun ω ↦ by
    have htwo := norm_sq_hilbertEvalLinear_le_two_inner_of_add x g₀ (gHat ω) (fun i ↦ ε i ω)
      (fun i ↦ Y i ω) (fun i ↦ hY i ω) ((hgHat ω).2 g₀ (by simp))
    have hbd := norm_sq_le_four_sum_inner_sq_of_mem W_n (Submodule.mem_map_of_mem (hgHat ω).1) htwo
    rw [norm_hilbertEvalLinear] at hbd
    exact ⟨by simpa [Z, b, W_n] using hbd,
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hterm : ∀ j : Fin (Module.finrank ℝ W_n),
      Integrable (fun ω ↦ ⟪η ω, (b j : E)⟫ ^ 2) μ ∧
        ∫ ω, ⟪η ω, (b j : E)⟫ ^ 2 ∂μ ≤ σ ^ 2 / (n : ℝ) := fun j ↦ by
    have hnorm : ‖(b j : E)‖ = 1 := by change ‖b j‖ = 1; exact b.orthonormal.1 j
    simpa [hnorm] using integrable_and_integral_inner_weighted_noise_sq_le hn ε hε_meas hε_indep
      hε_mean hε_int hε_var (b j : E)
  have hZ_int : Integrable Z μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hterm j).1).const_mul 4
  have hZ_le : ∫ ω, Z ω ∂μ ≤ 4 * (Module.finrank ℝ W_n : ℝ) * σ ^ 2 / (n : ℝ) := by
    dsimp only [Z]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hterm j).1]
    calc 4 * ∑ j : Fin (Module.finrank ℝ W_n), ∫ ω, ⟪η ω, (b j : E)⟫ ^ 2 ∂μ
        ≤ 4 * ∑ _j : Fin (Module.finrank ℝ W_n), σ ^ 2 / (n : ℝ) := by
          gcongr with j _; exact (hterm j).2
      _ = 4 * (Module.finrank ℝ W_n : ℝ) * σ ^ 2 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨Z, hpt, hZ_int, hZ_le⟩

/-- **Form A integrability (affine subspace)**: squared empirical prediction error of a
least-squares estimator over an affine subspace `g₀ + W` is integrable when `‖gHat - g₀‖_n` is
`AEStronglyMeasurable`. -/
theorem integrable_hilbertEmpNorm_sq_subspace {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳)
    (W : Submodule ℝ (𝒳 → 𝒴)) [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω - g₀ ∈ W ∧ ∀ g, g - g₀ ∈ W →
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀)) μ) :
    Integrable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀) ^ 2) μ := by
  obtain ⟨Z, hpt, hZ_int, _⟩ := subspace_orthonormal_domination n hn x W g₀ ε Y gHat
    hε_meas hε_indep hε_mean hε_int hε_var hY hgHat
  exact hZ_int.mono' (hg_meas.pow 2) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hpt ω).1)

/-- **Form A second-moment bound (affine subspace)**: under independent mean-zero noise with
$\mathbb{E}[\|\varepsilon_i\|^2] \le \sigma^2$, the least-squares estimator over `g₀ + W` satisfies
$\mathbb{E}[\|\hat{g} - g_0\|_n^2] \le 4 m \sigma^2 / n$, where
$m = \dim(\Phi_n(W))$. -/
theorem pred_error_hilbert_subspace_sq_le {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳)
    (W : Submodule ℝ (𝒳 → 𝒴)) [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω - g₀ ∈ W ∧ ∀ g, g - g₀ ∈ W →
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀)) μ) :
    ∫ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ∂μ ≤
      4 * (Module.finrank ℝ (Submodule.map (hilbertEvalLinear x) W) : ℝ) * σ ^ 2 / (n : ℝ) := by
  obtain ⟨Z, hpt, hZ_int, hZ_le⟩ := subspace_orthonormal_domination n hn x W g₀ ε Y gHat
    hε_meas hε_indep hε_mean hε_int hε_var hY hgHat
  have h_int := integrable_hilbertEmpNorm_sq_subspace hn x W g₀ ε Y gHat hε_meas hε_indep hε_mean
    hε_int hε_var hY hgHat hg_meas
  exact (integral_mono h_int hZ_int fun ω ↦ (hpt ω).1).trans hZ_le

/-- **Form A integrability (linear submodule)**: specialization of
`integrable_hilbertEmpNorm_sq_subspace` when `g₀ ∈ W` and `gHat` minimizes over `W`. -/
theorem integrable_hilbertEmpNorm_sq_submodule {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳)
    (W : Submodule ℝ (𝒳 → 𝒴)) [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (hg₀ : g₀ ∈ W) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω ∈ W ∧ ∀ g ∈ W,
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀)) μ) :
    Integrable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀) ^ 2) μ :=
  integrable_hilbertEmpNorm_sq_subspace hn x W g₀ ε Y gHat hε_meas hε_indep hε_mean hε_int
    hε_var hY (fun ω ↦ ⟨W.sub_mem (hgHat ω).1 hg₀,
      fun g hg ↦ (hgHat ω).2 g (by simpa using W.add_mem hg hg₀)⟩) hg_meas

/-- **Form A second-moment bound (linear submodule)**: specialization of
`pred_error_hilbert_subspace_sq_le` when `g₀ ∈ W` and `gHat` minimizes over `W`. -/
theorem pred_error_hilbert_submodule_sq_le {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳)
    (W : Submodule ℝ (𝒳 → 𝒴)) [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (hg₀ : g₀ ∈ W) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    {σ : ℝ} (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω ∈ W ∧ ∀ g ∈ W,
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ hilbertEmpNorm x (gHat ω - g₀)) μ) :
    ∫ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ∂μ ≤
      4 * (Module.finrank ℝ (Submodule.map (hilbertEvalLinear x) W) : ℝ) * σ ^ 2 / (n : ℝ) :=
  pred_error_hilbert_subspace_sq_le hn x W g₀ ε Y gHat hε_meas hε_indep hε_mean hε_int
    hε_var hY (fun ω ↦ ⟨W.sub_mem (hgHat ω).1 hg₀,
      fun g hg ↦ (hgHat ω).2 g (by simpa using W.add_mem hg hg₀)⟩) hg_meas

/-- **Form A rate bound (affine subspace)**: uniform `IsBigOInProbability` prediction-error rate
`√(dim(Φ_n(W)) / n)` across an arbitrary parameter family `ι`. -/
theorem pred_error_hilbert_subspace_isBigOInProbability {ι : Type*} {Ω 𝒳 𝒴 : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, NormedAddCommGroup (𝒴 k)] [∀ k, InnerProductSpace ℝ (𝒴 k)]
    [∀ k, MeasurableSpace (𝒴 k)] [∀ k, OpensMeasurableSpace (𝒴 k)]
    (n : ι → ℕ) (hn : ∀ k, 1 ≤ n k) (x : ∀ k, Fin (n k) → 𝒳 k)
    (W : ∀ k, Submodule ℝ (𝒳 k → 𝒴 k))
    [∀ k, FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k))]
    (g₀ : ∀ k, 𝒳 k → 𝒴 k) (ε Y : ∀ k, Fin (n k) → Ω k → 𝒴 k) (gHat : ∀ k, Ω k → 𝒳 k → 𝒴 k)
    (hε_meas : ∀ k i, Measurable (ε k i)) (hε_indep : ∀ k, iIndepFun (ε k) (μ k))
    (hε_mean : ∀ k i (v : 𝒴 k), ∫ ω, ⟪ε k i ω, v⟫ ∂(μ k) = 0)
    (hε_int : ∀ k i, Integrable (fun ω ↦ ‖ε k i ω‖ ^ 2) (μ k))
    {σ : ℝ} (hε_var : ∀ k i, ∫ ω, ‖ε k i ω‖ ^ 2 ∂(μ k) ≤ σ ^ 2)
    (hY : ∀ k i ω, Y k i ω = g₀ k (x k i) + ε k i ω)
    (hgHat : ∀ k ω, gHat k ω - g₀ k ∈ W k ∧ ∀ g, g - g₀ k ∈ W k →
      hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gHat k ω) ≤
        hilbertLsqRisk (x k) (fun i ↦ Y k i ω) g) :
    IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (x k) (gHat k ω - g₀ k))
      (fun k ↦ Real.sqrt
        ((Module.finrank ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k)) : ℝ) /
          (n k : ℝ))) := by
  choose Z hZ_pt hZ_int hZ_le using fun k ↦ subspace_orthonormal_domination (n k) (hn k) (x k)
    (W k) (g₀ k) (ε k) (Y k) (gHat k) (hε_meas k) (hε_indep k) (hε_mean k) (hε_int k) (hε_var k)
    (hY k) (hgHat k)
  let U : ∀ k, Ω k → ℝ := fun k ω ↦ Real.sqrt (Z k ω)
  let r : ι → ℝ := fun k ↦ Real.sqrt
    ((Module.finrank ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k)) : ℝ) / (n k : ℝ))
  have hU_sq : ∀ k ω, (U k ω) ^ 2 = Z k ω := fun k ω ↦ Real.sq_sqrt (hZ_pt k ω).2
  have hU_bigO : IsBigOInProbability μ U r := by
    refine isBigOInProbability_of_second_moment_le (C := 4 * σ ^ 2)
      (fun k ↦ by simpa only [hU_sq] using hZ_int k) (fun k ↦ ?_)
    have hr_sq : (r k) ^ 2 =
        (Module.finrank ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k)) : ℝ) / (n k : ℝ) :=
      Real.sq_sqrt (by positivity)
    simp_rw [hU_sq, hr_sq]
    exact (hZ_le k).trans_eq (by ring)
  intro ε_prob hε_prob
  obtain ⟨M, hM, htail⟩ := (isBigOInProbability_def _ _ _).mp hU_bigO ε_prob hε_prob
  refine ⟨M, hM, fun k ↦ (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (μ k) _)).trans
    (htail k)⟩
  simp only [Set.mem_ofPred_eq, abs_of_nonneg (hilbertEmpNorm_nonneg _ _)] at hω ⊢
  rw [show |U k ω| = U k ω from abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hω.trans_le (Real.le_sqrt_of_sq_le (hZ_pt k ω).1)

/-- **Form A rate bound (linear submodule)**: specialization of
`pred_error_hilbert_subspace_isBigOInProbability` when `g₀ k ∈ W k` and `gHat k` minimizes over
`W k`. -/
theorem pred_error_hilbert_submodule_isBigOInProbability {ι : Type*} {Ω 𝒳 𝒴 : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, NormedAddCommGroup (𝒴 k)] [∀ k, InnerProductSpace ℝ (𝒴 k)]
    [∀ k, MeasurableSpace (𝒴 k)] [∀ k, OpensMeasurableSpace (𝒴 k)]
    (n : ι → ℕ) (hn : ∀ k, 1 ≤ n k) (x : ∀ k, Fin (n k) → 𝒳 k)
    (W : ∀ k, Submodule ℝ (𝒳 k → 𝒴 k))
    [∀ k, FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k))]
    (g₀ : ∀ k, 𝒳 k → 𝒴 k) (hg₀ : ∀ k, g₀ k ∈ W k)
    (ε Y : ∀ k, Fin (n k) → Ω k → 𝒴 k) (gHat : ∀ k, Ω k → 𝒳 k → 𝒴 k)
    (hε_meas : ∀ k i, Measurable (ε k i)) (hε_indep : ∀ k, iIndepFun (ε k) (μ k))
    (hε_mean : ∀ k i (v : 𝒴 k), ∫ ω, ⟪ε k i ω, v⟫ ∂(μ k) = 0)
    (hε_int : ∀ k i, Integrable (fun ω ↦ ‖ε k i ω‖ ^ 2) (μ k))
    {σ : ℝ} (hε_var : ∀ k i, ∫ ω, ‖ε k i ω‖ ^ 2 ∂(μ k) ≤ σ ^ 2)
    (hY : ∀ k i ω, Y k i ω = g₀ k (x k i) + ε k i ω)
    (hgHat : ∀ k ω, gHat k ω ∈ W k ∧ ∀ g ∈ W k,
      hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gHat k ω) ≤
        hilbertLsqRisk (x k) (fun i ↦ Y k i ω) g) :
    IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (x k) (gHat k ω - g₀ k))
      (fun k ↦ Real.sqrt
        ((Module.finrank ℝ (Submodule.map (hilbertEvalLinear (x k)) (W k)) : ℝ) /
          (n k : ℝ))) :=
  pred_error_hilbert_subspace_isBigOInProbability μ n hn x W g₀ ε Y gHat
    hε_meas hε_indep hε_mean hε_int hε_var hY
    (fun k ω ↦ ⟨(W k).sub_mem (hgHat k ω).1 (hg₀ k),
      fun g hg ↦ (hgHat k ω).2 g (by simpa using (W k).add_mem hg (hg₀ k))⟩)

end SubspaceProjection

/-! ### 4. Form B: Centered Star-Shaped Dudley Entropy Chaining Bounds -/

section DudleyChaining

private lemma dudleyEntropyIntegral_subset_le_two_mul {E : Type*} [PseudoMetricSpace E]
    {F : Finset E} {A : Set E} (hFA : (F : Set E) ⊆ A) {δ : ℝ} (hδ : 0 < δ)
    (hA_tb : TotallyBounded A)
    (hA_int : IntegrableOn (fun t ↦
      √(Real.log ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ))) (Set.Ioc 0 δ)) :
    dudleyEntropyIntegral (2 * δ) (F : Set E) ≤ 2 * dudleyEntropyIntegral δ A := by
  let fF : ℝ → ℝ := fun t ↦
    √(Real.log ((Metric.coveringNumber (Real.toNNReal t) (F : Set E)).toNat : ℝ))
  let fA : ℝ → ℝ := fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ))
  have hF_int : IntegrableOn fF (Set.Ioc 0 (2 * δ)) :=
    integrableOn_dudleyEntropyIntegrand_of_finite F.finite_toSet (2 * δ)
  have h_half_ii : IntervalIntegrable (fun t ↦ fA (t / 2)) volume 0 (2 * δ) := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr hA_int).comp_mul_left
        (c := (1 / 2 : ℝ))
  have h_half_int : IntegrableOn (fun t ↦ fA (t / 2)) (Set.Ioc 0 (2 * δ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h_half_ii
  have hpt : ∀ t ∈ Set.Ioc 0 (2 * δ), fF t ≤ fA (t / 2) := fun t ht ↦ by
    have hr_pos : (0 : ℝ≥0) < Real.toNNReal (t / 2) := Real.toNNReal_pos.mpr (half_pos ht.1)
    obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
      Metric.exists_finite_isCover_of_totallyBounded hr_pos.ne' hA_tb
    have hne_top : Metric.coveringNumber (Real.toNNReal (t / 2)) A ≠ ⊤ :=
      ((hN_cov.coveringNumber_le_encard hN_sub).trans_lt (Set.encard_lt_top_iff.mpr hN_fin)).ne
    have hcov : Metric.coveringNumber (Real.toNNReal t) (F : Set E) ≤
        Metric.coveringNumber (Real.toNNReal (t / 2)) A := by
      have h2 : Real.toNNReal (t / 2) = Real.toNNReal t / 2 := by
        rw [Real.toNNReal_div' zero_le_two]; congr 1; ext; simp
      rw [h2]; exact Metric.coveringNumber_subset_le hFA
    have hnat := ENat.toNat_le_toNat hcov hne_top
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t) (F : Set E)).toNat with
      h0 | hm
    · simp only [fF, h0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]; exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hnat))
  calc dudleyEntropyIntegral (2 * δ) (F : Set E)
      ≤ ∫ t in Set.Ioc 0 (2 * δ), fA (t / 2) :=
        setIntegral_mono_on hF_int h_half_int measurableSet_Ioc hpt
    _ = ∫ t in (0 : ℝ)..(2 * δ), fA (t / 2) := (intervalIntegral.integral_of_le (by linarith)).symm
    _ = 2 * ∫ u in (0 : ℝ)..δ, fA u := by
        rw [intervalIntegral.integral_comp_div fA two_ne_zero, smul_eq_mul, zero_div,
          mul_div_cancel_left₀ _ two_ne_zero]
    _ = 2 * dudleyEntropyIntegral δ A := by rw [← dudleyEntropyIntegral_eq_intervalIntegral hδ.le A]

private lemma isSubgaussianIncrementProcess_inner_noise {𝒴 Ω : Type*}
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (ε : Fin n → Ω → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_gauss : ∀ i (v : 𝒴), HasGaussianLaw (fun ω ↦ ⟪ε i ω, v⟫) μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    (hε_trace : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ 1) :
    IsSubgaussianIncrementProcess
      (fun (u : PiLp 2 (fun _ : Fin n ↦ 𝒴)) ω ↦ ∑ i : Fin n, ⟪ε i ω, u.ofLp i⟫) 1 μ := by
  let Z : PiLp 2 (fun _ : Fin n ↦ 𝒴) → Ω → ℝ := fun u ω ↦ ∑ i : Fin n, ⟪ε i ω, u.ofLp i⟫
  refine ⟨fun u ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    (continuous_id.inner continuous_const).measurable.comp (hε_meas i), fun u v ↦ ?_⟩
  let X : Fin n → Ω → ℝ := fun i ω ↦ ⟪ε i ω, (u - v).ofLp i⟫
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (continuous_id.inner continuous_const).measurable.comp (hε_meas i)
  have hX_indep : iIndepFun X μ := hε_indep.comp (fun i y ↦ ⟪y, (u - v).ofLp i⟫)
    fun _ ↦ (continuous_id.inner continuous_const).measurable
  have hX_pt : ∀ i ω, (X i ω) ^ 2 ≤ ‖ε i ω‖ ^ 2 * ‖(u - v).ofLp i‖ ^ 2 := fun i ω ↦ by
    rw [← sq_abs (X i ω)]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (ε i ω) ((u - v).ofLp i)) 2).trans_eq (mul_pow _ _ _)
  have hX_sq_int : ∀ i, Integrable (fun ω ↦ (X i ω) ^ 2) μ := fun i ↦
    ((hε_int i).mul_const (‖(u - v).ofLp i‖ ^ 2)).mono'
      ((hX_meas i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hX_pt i ω)
  have hX_memLp : ∀ i, MemLp (X i) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq (hX_meas i).aestronglyMeasurable).mpr (hX_sq_int i)
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 (Var[X i; μ]).toNNReal) μ := fun i ↦
    ⟨(hX_meas i).aemeasurable, by
      simpa [X, hε_mean i _] using (hε_gauss i ((u - v).ofLp i)).map_eq_gaussianReal⟩
  have h_subg := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hX_indep
    fun i _ ↦ (hX_law i).hasSubgaussianMGF_gaussianReal_zero
  have h_eq : (fun ω ↦ ∑ i : Fin n, X i ω) = fun ω ↦ Z u ω - Z v ω := by
    ext ω; simp only [X, Z, PiLp.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  have hproxy :
      (∑ i : Fin n, (Var[X i; μ]).toNNReal : ℝ≥0) ≤ ((1 : ℝ≥0) * nndist u v) ^ 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [NNReal.coe_pow, one_mul, coe_nndist, dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_sub (hX_memLp i),
      show ∫ ω, X i ω ∂μ = 0 from hε_mean i ((u - v).ofLp i)]
    simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero]
    calc ∫ ω, X i ω ^ 2 ∂μ ≤ ∫ ω, ‖ε i ω‖ ^ 2 * ‖(u - v).ofLp i‖ ^ 2 ∂μ :=
          integral_mono (hX_sq_int i) ((hε_int i).mul_const _) (hX_pt i)
      _ = (∫ ω, ‖ε i ω‖ ^ 2 ∂μ) * ‖(u - v).ofLp i‖ ^ 2 := integral_mul_const _ _
      _ ≤ 1 * ‖(u - v).ofLp i‖ ^ 2 := mul_le_mul_of_nonneg_right (hε_trace i) (sq_nonneg _)
      _ = ‖(u - v).ofLp i‖ ^ 2 := one_mul _
  rw [h_eq] at h_subg
  refine ⟨h_subg.integrable_exp_mul, fun t ↦ (h_subg.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mod_cast hproxy) (sq_nonneg t))
    zero_le_two

private lemma measurable_sup' {ι Ω : Type*} [MeasurableSpace Ω] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Form B tail bound (centered star-shaped Dudley chaining)**: for a centered star-shaped hull
`ℋ` containing `𝒢 - g₀`, separable Hilbert space `𝒴`, independent centered Gaussian noise with
unit trace bound `𝔼[‖ε_i‖²] ≤ 1`, and Dudley entropy integral `≤ C * √n * δ²`, for every `1 ≤ M`
the least-squares estimator satisfies `μ.real {ω | M * δ < ‖gHat ω - g₀‖_n} ≤ 48 * C / M`. -/
theorem pred_error_hilbert_chaining_tail_le {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [TopologicalSpace.SeparableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳) {δ M C : ℝ} (hδ : 0 < δ)
    (hM : 1 ≤ M) (g₀ : 𝒳 → 𝒴) (𝒢 ℋ : Set (𝒳 → 𝒴)) (ε Y : Fin n → Ω → 𝒴)
    (gHat : Ω → 𝒳 → 𝒴) (hg₀ : g₀ ∈ 𝒢) (hsub : (fun g ↦ g - g₀) '' 𝒢 ⊆ ℋ)
    (hstar : StarConvex ℝ (0 : 𝒳 → 𝒴) ℋ)
    (hA_tb : TotallyBounded (hilbertEvalLinear x '' hilbertEmpBall x δ ℋ))
    (hA_int : IntegrableOn (fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t)
      (hilbertEvalLinear x '' hilbertEmpBall x δ ℋ)).toNat : ℝ))) (Set.Ioc 0 δ))
    (hdud : dudleyEntropyIntegral δ (hilbertEvalLinear x '' hilbertEmpBall x δ ℋ) ≤
      C * Real.sqrt (n : ℝ) * δ ^ 2)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_gauss : ∀ i (v : 𝒴), HasGaussianLaw (fun ω ↦ ⟪ε i ω, v⟫) μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    (hε_trace : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ 1) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω ∈ 𝒢 ∧ ∀ g ∈ 𝒢,
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g) :
    μ.real {ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)} ≤ 48 * C / M := by
  classical
  let E := PiLp 2 (fun _ : Fin n ↦ 𝒴)
  let A : Set E := hilbertEvalLinear x '' hilbertEmpBall x δ ℋ
  have h0_mem_H : (0 : 𝒳 → 𝒴) ∈ ℋ := by
    simpa using hsub (Set.mem_image_of_mem (fun g ↦ g - g₀) hg₀)
  have h0_mem_A : (0 : E) ∈ A := ⟨0, ⟨h0_mem_H, by simp [hδ.le]⟩, map_zero _⟩
  obtain ⟨D₀, hD₀_sub, hD₀_cnt, hA_clos⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace A).exists_countable_dense_subset
  let D₁ : Set E := insert 0 D₀
  have hD₁_sub : D₁ ⊆ A := Set.insert_subset h0_mem_A hD₀_sub
  have hD₁_clos : A ⊆ closure D₁ := hA_clos.trans (closure_mono (Set.subset_insert 0 D₀))
  obtain ⟨seq, hseq⟩ := (hD₀_cnt.insert 0).exists_eq_range ⟨0, Set.mem_insert 0 D₀⟩
  let F : ℕ → Finset E := fun m ↦ insert 0 ((Finset.range (m + 1)).image seq)
  have h0_F : ∀ m, (0 : E) ∈ F m := fun m ↦ Finset.mem_insert_self _ _
  have hF_sub : ∀ m, (F m : Set E) ⊆ A := fun m u hu ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu'
    · exact h0_mem_A
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu'
      exact hD₁_sub (by dsimp only [D₁]; rw [hseq]; exact Set.mem_range_self j)
  have hF_mono : Monotone F := fun _ _ hm ↦
    Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.range_mono (by omega)))
  let Z : E → Ω → ℝ := fun u ω ↦ ∑ i : Fin n, ⟪ε i ω, u.ofLp i⟫
  have hZ_subg : IsSubgaussianIncrementProcess Z 1 μ :=
    isSubgaussianIncrementProcess_inner_noise ε hε_meas hε_indep hε_gauss hε_mean hε_int hε_trace
  let S : ℕ → Ω → ℝ := fun m ω ↦ (F m).sup' ⟨0, h0_F m⟩ (fun u ↦ Z u ω)
  have hS_nonneg : ∀ m ω, 0 ≤ S m ω := fun m ω ↦ by
    have h0Z : Z 0 ω = 0 := by simp [Z]
    exact h0Z ▸ Finset.le_sup' (s := F m) (fun u ↦ Z u ω) (h0_F m)
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦
    measurable_sup' ⟨0, h0_F m⟩ fun u _ ↦ hZ_subg.measurable u
  have hS_mono : ∀ ω, Monotone (fun m ↦ S m ω) := fun ω _ _ hm ↦
    Finset.sup'_le ⟨0, h0_F _⟩ _ fun u hu ↦ Finset.le_sup' (fun u ↦ Z u ω) (hF_mono hm hu)
  have hA_norm_le : ∀ u ∈ A, ‖u‖ ≤ δ := by
    rintro u ⟨h, hh, rfl⟩; rw [norm_hilbertEvalLinear]; exact hh.2
  have hS_int : ∀ m, Integrable (S m) μ := fun m ↦ by
    have hZ0 : ∀ u : E, (fun ω ↦ Z u ω - Z 0 ω) = Z u := fun u ↦ by ext ω; simp [Z]
    have hsum : Integrable (fun ω ↦ ∑ u ∈ F m, ‖Z u ω‖) μ := integrable_finsetSum (F m)
      fun u _ ↦ by rw [← hZ0 u]; exact (hZ_subg.integrable_sub u 0).norm
    refine hsum.mono' (hS_meas m).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨u₀, hu₀, hS_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, h0_F m⟩ (fun u ↦ Z u ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS_nonneg m ω)]; dsimp only [S]; rw [hS_eq]
    exact ((le_abs_self (Z u₀ ω)).trans_eq (Real.norm_eq_abs _).symm).trans
      (Finset.single_le_sum (fun u _ ↦ norm_nonneg (Z u ω)) hu₀)
  have hS_exp_le : ∀ m, ∫ ω, S m ω ∂μ ≤ 24 * C * Real.sqrt (n : ℝ) * δ ^ 2 := fun m ↦ by
    have hdiam : ∀ u ∈ F m, ∀ v ∈ F m, dist u v ≤ 2 * δ := fun u hu v hv ↦
      (dist_triangle_right u v 0).trans (by
        have hu' : dist u 0 ≤ δ := by simpa [dist_zero_right] using hA_norm_le u (hF_sub m hu)
        have hv' : dist v 0 ≤ δ := by simpa [dist_zero_right] using hA_norm_le v (hF_sub m hv)
        linarith)
    have hch := hZ_subg.integral_sup'_sub_le_dudleyEntropyIntegral ⟨0, h0_F m⟩ (h0_F m)
      (by positivity) hdiam
    have hZ0_eq : (fun ω ↦ (F m).sup' ⟨0, h0_F m⟩ (fun u ↦ Z u ω - Z 0 ω)) = S m := by
      ext ω; congr 1; ext u; simp [Z]
    rw [hZ0_eq, NNReal.coe_one, mul_one] at hch
    calc ∫ ω, S m ω ∂μ
        ≤ 12 * dudleyEntropyIntegral (2 * δ) (F m : Set E) := hch
      _ ≤ 12 * (2 * dudleyEntropyIntegral δ A) :=
          mul_le_mul_of_nonneg_left (dudleyEntropyIntegral_subset_le_two_mul (hF_sub m) hδ
            hA_tb hA_int) (by norm_num)
      _ ≤ 12 * (2 * (C * Real.sqrt (n : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdud zero_le_two) (by norm_num)
      _ = 24 * C * Real.sqrt (n : ℝ) * δ ^ 2 := by ring
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left ((dudleyEntropyIntegral_nonneg δ A).trans hdud)
      (sq_pos_of_pos hδ)) hsqrt_pos
  let T : ℝ := M * Real.sqrt (n : ℝ) * δ ^ 2 / 2
  have hT_pos : 0 < T := by positivity
  let g : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (S m ω)
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ (hS_meas m).ennreal_ofReal
  have hg_mono : Monotone g := fun _ _ hm ω ↦ ENNReal.ofReal_le_ofReal (hS_mono ω hm)
  have hsub_ev : {ω : Ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)} ⊆
      {ω : Ω | ENNReal.ofReal T ≤ ⨆ m, g m ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let f := gHat ω - g₀
    have hf_H : f ∈ ℋ := hsub (Set.mem_image_of_mem (fun g ↦ g - g₀) (hgHat ω).1)
    have hnorm_pos : 0 < hilbertEmpNorm x f := (mul_pos (by linarith) hδ).trans hω
    let α : ℝ := δ / hilbertEmpNorm x f
    have hα_pos : 0 < α := div_pos hδ hnorm_pos
    have hα_le : α ≤ 1 := (div_le_one hnorm_pos).mpr ((le_mul_of_one_le_left hδ.le hM).trans hω.le)
    have hαf_norm : hilbertEmpNorm x (α • f) = δ := by
      rw [hilbertEmpNorm_smul, abs_of_pos hα_pos, div_mul_cancel₀ _ hnorm_pos.ne']
    let w : E := hilbertEvalLinear x (α • f)
    have hw_A : w ∈ A := ⟨α • f, ⟨hstar.smul_mem hf_H hα_pos.le hα_le, hαf_norm.le⟩, rfl⟩
    let η : E := WithLp.toLp 2 (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ε i ω)
    have htwo := norm_sq_hilbertEvalLinear_le_two_inner_of_add x g₀ (gHat ω) (fun i ↦ ε i ω)
      (fun i ↦ Y i ω) (fun i ↦ hY i ω) ((hgHat ω).2 g₀ hg₀)
    have hZ_inner : ∀ u : E, Z u ω = Real.sqrt (n : ℝ) * ⟪η, u⟫ := fun u ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [η, real_inner_smul_left]
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    have hZw_gt : T < Z w ω := by
      have hw_eq : w = α • hilbertEvalLinear x f := map_smul _ _ _
      rw [hZ_inner w, hw_eq, real_inner_smul_right]
      have h1 : δ * Real.sqrt (n : ℝ) * (M * δ) < δ * Real.sqrt (n : ℝ) * hilbertEmpNorm x f :=
        mul_lt_mul_of_pos_left hω (mul_pos hδ hsqrt_pos)
      have h2 : δ * Real.sqrt (n : ℝ) * hilbertEmpNorm x f =
          α * Real.sqrt (n : ℝ) * ‖hilbertEvalLinear x f‖ ^ 2 := by
        rw [norm_hilbertEvalLinear]; dsimp only [α]; field_simp [hnorm_pos.ne']
      have h3 : α * Real.sqrt (n : ℝ) * ‖hilbertEvalLinear x f‖ ^ 2 ≤
          2 * (Real.sqrt (n : ℝ) * (α * ⟪η, hilbertEvalLinear x f⟫)) := by
        nlinarith [mul_pos hα_pos hsqrt_pos, htwo]
      linarith [show 2 * T = δ * Real.sqrt (n : ℝ) * (M * δ) by dsimp only [T]; ring]
    have hZ_cont : Continuous (fun u : E ↦ Z u ω) := by
      simp_rw [hZ_inner]
      exact continuous_const.mul (continuous_const.inner continuous_id)
    obtain ⟨u, huT, huD₁⟩ := mem_closure_iff_nhds.mp (hD₁_clos hw_A) _
      ((isOpen_lt continuous_const hZ_cont).mem_nhds hZw_gt)
    have hu_rng : u ∈ Set.range seq := by dsimp only [D₁] at huD₁; rwa [← hseq]
    obtain ⟨m, rfl⟩ := hu_rng
    have hm_mem : seq m ∈ F m := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    exact (ENNReal.ofReal_le_ofReal
      (lt_of_lt_of_le huT (Finset.le_sup' (fun u ↦ Z u ω) hm_mem)).le).trans
        (le_iSup (fun k ↦ g k ω) m)
  have hchain : ENNReal.ofReal T * μ {ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)} ≤
      ENNReal.ofReal (24 * C * Real.sqrt (n : ℝ) * δ ^ 2) := by
    calc ENNReal.ofReal T * μ {ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)}
        ≤ ENNReal.ofReal T * μ {ω | ENNReal.ofReal T ≤ ⨆ m, g m ω} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_ev) (by positivity)
      _ ≤ ∫⁻ ω, ⨆ m, g m ω ∂μ :=
          mul_meas_ge_le_lintegral₀ (μ := μ) (Measurable.iSup hg_meas).aemeasurable
            (ENNReal.ofReal T)
      _ = ⨆ m, ∫⁻ ω, g m ω ∂μ := lintegral_iSup hg_meas hg_mono
      _ = ⨆ m, ENNReal.ofReal (∫ ω, S m ω ∂μ) := by
          congr 1; ext m
          exact (ofReal_integral_eq_lintegral_ofReal (hS_int m) (ae_of_all _ (hS_nonneg m))).symm
      _ ≤ ENNReal.ofReal (24 * C * Real.sqrt (n : ℝ) * δ ^ 2) :=
          iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hS_exp_le m)
  have hreal : T * μ.real {ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)} ≤
      24 * C * Real.sqrt (n : ℝ) * δ ^ 2 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
  rw [le_div_iff₀ (by positivity : 0 < M)]
  calc μ.real {ω | M * δ < hilbertEmpNorm x (gHat ω - g₀)} * M
      ≤ (24 * C * Real.sqrt (n : ℝ) * δ ^ 2 / T) * M :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hT_pos).mpr (by linarith)) (by positivity)
    _ = 48 * C := by
        dsimp only [T]; have hM_pos : 0 < M := by positivity
        field_simp [hM_pos.ne', hsqrt_pos.ne', hδ.ne']; ring

/-- **Form B rate bound (centered star-shaped Dudley chaining)**: uniform `IsBigOInProbability`
prediction-error rate `δ` across an arbitrary parameter family `ι`. -/
theorem pred_error_hilbert_chaining_isBigOInProbability {ι : Type*} {Ω 𝒳 𝒴 : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, NormedAddCommGroup (𝒴 k)] [∀ k, InnerProductSpace ℝ (𝒴 k)]
    [∀ k, MeasurableSpace (𝒴 k)] [∀ k, OpensMeasurableSpace (𝒴 k)]
    [∀ k, TopologicalSpace.SeparableSpace (𝒴 k)] (n : ι → ℕ) (hn : ∀ k, 1 ≤ n k)
    (x : ∀ k, Fin (n k) → 𝒳 k) (δ : ι → ℝ) (hδ : ∀ k, 0 < δ k) (g₀ : ∀ k, 𝒳 k → 𝒴 k)
    (𝒢 ℋ : ∀ k, Set (𝒳 k → 𝒴 k)) (ε Y : ∀ k, Fin (n k) → Ω k → 𝒴 k)
    (gHat : ∀ k, Ω k → 𝒳 k → 𝒴 k) (hg₀ : ∀ k, g₀ k ∈ 𝒢 k)
    (hsub : ∀ k, (fun g ↦ g - g₀ k) '' 𝒢 k ⊆ ℋ k)
    (hstar : ∀ k, StarConvex ℝ (0 : 𝒳 k → 𝒴 k) (ℋ k))
    (hA_tb : ∀ k, TotallyBounded (hilbertEvalLinear (x k) '' hilbertEmpBall (x k) (δ k) (ℋ k)))
    (hA_int : ∀ k, IntegrableOn (fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t)
      (hilbertEvalLinear (x k) '' hilbertEmpBall (x k) (δ k) (ℋ k))).toNat : ℝ)))
      (Set.Ioc 0 (δ k)))
    {C : ℝ} (hdud : ∀ k, dudleyEntropyIntegral (δ k)
      (hilbertEvalLinear (x k) '' hilbertEmpBall (x k) (δ k) (ℋ k)) ≤
        C * Real.sqrt (n k : ℝ) * (δ k) ^ 2)
    (hε_meas : ∀ k i, Measurable (ε k i)) (hε_indep : ∀ k, iIndepFun (ε k) (μ k))
    (hε_gauss : ∀ k i (v : 𝒴 k), HasGaussianLaw (fun ω ↦ ⟪ε k i ω, v⟫) (μ k))
    (hε_mean : ∀ k i (v : 𝒴 k), ∫ ω, ⟪ε k i ω, v⟫ ∂(μ k) = 0)
    (hε_int : ∀ k i, Integrable (fun ω ↦ ‖ε k i ω‖ ^ 2) (μ k))
    (hε_trace : ∀ k i, ∫ ω, ‖ε k i ω‖ ^ 2 ∂(μ k) ≤ 1)
    (hY : ∀ k i ω, Y k i ω = g₀ k (x k i) + ε k i ω)
    (hgHat : ∀ k ω, gHat k ω ∈ 𝒢 k ∧ ∀ g ∈ 𝒢 k,
      hilbertLsqRisk (x k) (fun i ↦ Y k i ω) (gHat k ω) ≤
        hilbertLsqRisk (x k) (fun i ↦ Y k i ω) g) :
    IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (x k) (gHat k ω - g₀ k)) δ := by
  intro ε_prob hε_prob
  let M : ℝ := max 1 (48 * max C 0 / ε_prob + 1)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun k ↦ ?_⟩
  have htail := pred_error_hilbert_chaining_tail_le (hn k) (x k) (hδ k) hM_ge (g₀ k) (𝒢 k) (ℋ k)
    (ε k) (Y k) (gHat k) (hg₀ k) (hsub k) (hstar k) (hA_tb k) (hA_int k) (hdud k)
    (hε_meas k) (hε_indep k) (hε_gauss k) (hε_mean k) (hε_int k) (hε_trace k) (hY k) (hgHat k)
  have hset : {ω : Ω k | M * |δ k| < |hilbertEmpNorm (x k) (gHat k ω - g₀ k)|} =
      {ω : Ω k | M * δ k < hilbertEmpNorm (x k) (gHat k ω - g₀ k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_of_pos (hδ k), abs_of_nonneg (hilbertEmpNorm_nonneg _ _)]
  rw [hset]
  refine htail.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left C 0)
    (by norm_num)) hM_pos.le).trans ((div_le_iff₀ hM_pos).mpr ?_))
  have hM2 : 48 * max C 0 / ε_prob ≤ M :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  exact ((div_le_iff₀ hε_prob).mp hM2).trans_eq (mul_comm _ _)

end DudleyChaining

end Papers.arxiv_2307_06137

end
