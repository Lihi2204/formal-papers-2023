module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.InnerProductSpace.Parseval
public import Papers.arxiv_2306_17329.SpectralCovariance

/-!
# Sequential MABC Filtration, Objective Scaling, and Hilbert–Schmidt Rank-One Calculus

This module formalizes the unnormalized-versus-normalized Tikhonov objective scaling relation
(Equations (3)–(4)), Hilbert–Schmidt rank-one and whitened covariance-deviation identities,
three-case double-sum and orthogonal vector decompositions, the sequential multi-armed bandit
with covariates (MABC) filtration $\mathcal{F}_t$, and measurability/Parseval helpers from
Sections 2.2, 3.1–3.2, and 7.1–7.3 of Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for
Multi-Armed Bandits with Covariates*, under standard Lean axioms.

## Main declarations

* `unnormalizedIpwkrObjective`, `unnormalizedIpwkrObjective_eq_mul_ipwkrObjective`,
  `counterexample_unnormalized_vs_normalized_ipwkrObjective`: scaling correspondence between
  Equation (3) and Equation (4) at $\lambda_{\mathrm{Eq.(3)}} = t \lambda_{\mathrm{Eq.(4)}}$ and
  explicit $t = 2$ counterexample when using the same $\lambda$.
* `hilbertSchmidtEnergy_rankOne_ne_top`, `norm_covDeviationOp_le_hilbertSchmidtNorm`,
  `sq_hilbertSchmidtNorm_covDeviationOp_eq`, `sum_double_eq_diag_add_offDiag`,
  `sum_double_eq_three_cases`, `integral_norm_average_sq_of_orthogonal`: Hilbert–Schmidt rank-one
  energy finiteness, pointwise $\|B_t\|_{HS}^2$ expansion, and three-case double-sum
  decompositions.
* `stepCovSigmaAlg`, `stepArmSigmaAlg`, `prefixFin`, `IsMABCFiltration`,
  `IsEpsGreedyMABCFiltration`: sequential MABC filtration $\mathcal{F}_t$, conditioning
  $\sigma$-algebras $\sigma(\mathcal{F}_{s-1}, X_s)$ and
  $\sigma(\mathcal{F}_{s-1}, X_s, \hat{a}_s)$, and $\epsilon$-greedy propensity filtration
  predicates.
* `countable_hilbertBasis_index`, `stronglyMeasurable_op_rkhsFeature`,
  `condExp_comp_cov_eq_const`, `inner_eigenbasis_apply_eq_tsum`,
  `integral_eigenbasis_quad_eq_tsum`: separability, strong measurability, independence
  conditional expectation, and trace-class eigenbasis Parseval helpers.

## Source correspondence

* Section 3.2:
  `unnormalizedIpwkrObjective`, `unnormalizedIpwkrObjective_eq_mul_ipwkrObjective`,
  `counterexample_unnormalized_vs_normalized_ipwkrObjective`.
* Section 2.2 and
  Section 3.1: `stepCovSigmaAlg`, `stepArmSigmaAlg`,
  `IsMABCFiltration`, `IsEpsGreedyMABCFiltration`.
* Section 7.1 (`\label{eq: B_t_eq1}`–`\label{eq: part2_term1_case3_bound}`), Section 7.2, and
  Section 7.3:
  `sq_hilbertSchmidtNorm_covDeviationOp_eq`, `sum_double_eq_three_cases`,
  `integral_norm_average_sq_of_orthogonal`, `integral_eigenbasis_quad_eq_tsum`.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

/-! ### 1. Unnormalized vs. normalized IPWKR Tikhonov objective scaling -/

section ObjectiveScaling

open scoped Papers.arxiv_2306_17329

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- The unnormalized Tikhonov weighted least-squares objective written in Equation (3):
$\sum_{s=1}^t w_s (Y_s - \langle f, k(\cdot, X_s) \rangle_{\mathcal{H}})^2 +
\lambda \|f\|_{\mathcal{H}}^2$. -/
noncomputable def unnormalizedIpwkrObjective {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ)
    (lam : ℝ) (f : H) : ℝ :=
  (∑ s : Fin t, w s * (Y s - ⟪f, rkhsFeature H (X_cov s)⟫_ℝ) ^ 2) + lam * ‖f‖ ^ 2

theorem unnormalizedIpwkrObjective_def {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ)
    (lam : ℝ) (f : H) :
    unnormalizedIpwkrObjective H X_cov w Y lam f =
      (∑ s : Fin t, w s * (Y s - ⟪f, rkhsFeature H (X_cov s)⟫_ℝ) ^ 2) + lam * ‖f‖ ^ 2 := by rfl

/-- Exact scaling relation between Equation (3) and Equation (4): for $t > 0$, evaluating the
unnormalized objective at $\lambda_{\mathrm{Eq.(3)}} = t \lambda$ equals $t$ times the normalized
objective `ipwkrObjective` at $\lambda$. -/
theorem unnormalizedIpwkrObjective_eq_mul_ipwkrObjective {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ) (f : H) :
    unnormalizedIpwkrObjective H X_cov w Y ((t : ℝ) * lam) f =
      (t : ℝ) * ipwkrObjective H X_cov w Y lam f := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [unnormalizedIpwkrObjective_def, ipwkrObjective_def]
  field_simp [ht_ne]

/-- The minimizer of `unnormalizedIpwkrObjective` with parameter $t \lambda$ coincides with
`ipwkrEstimator` with parameter $\lambda$. -/
theorem unnormalizedIpwkrObjective_minimizer_eq_ipwkrEstimator {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    (∀ g : H, unnormalizedIpwkrObjective H X_cov w Y ((t : ℝ) * lam) f ≤
        unnormalizedIpwkrObjective H X_cov w Y ((t : ℝ) * lam) g) ↔
      f = ipwkrEstimator H X_cov w Y lam := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  simp_rw [unnormalizedIpwkrObjective_eq_mul_ipwkrObjective H ht X_cov w Y lam,
    mul_le_mul_iff_of_pos_left ht_pos]
  refine ⟨fun hmin ↦ ?_, fun hEq g ↦ ?_⟩
  · have hle := hmin (ipwkrEstimator H X_cov w Y lam)
    have hge := ipwkrObjective_ipwkrEstimator_le H X_cov hw Y hlam f
    exact (ipwkrObjective_eq_iff H X_cov hw Y hlam f).mp (le_antisymm hle hge)
  · rw [hEq]
    exact ipwkrObjective_ipwkrEstimator_le H X_cov hw Y hlam g

/-- **Counterexample showing that Equation (3) and Equation (4) have distinct minimizers for
$t = 2$ unless $\lambda$ is rescaled by $t$.** On `EuclideanSpace ℝ (Fin 1)` with $t = 2$,
$X_s = e_0$, $w_s = 1$, $Y_s = 1$, and $\lambda = 1$, `ipwkrEstimator` equals $\frac{1}{2} e_0$,
which strictly fails to minimize `unnormalizedIpwkrObjective` with $\lambda = 1$. -/
theorem counterexample_unnormalized_vs_normalized_ipwkrObjective :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let X_cov : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Y : Fin 2 → ℝ := fun _ ↦ 1
    ipwkrEstimator (EuclideanSpace ℝ (Fin 1)) X_cov w Y 1 = (1 / 2 : ℝ) • e0 ∧
    unnormalizedIpwkrObjective (EuclideanSpace ℝ (Fin 1)) X_cov w Y 1 ((2 / 3 : ℝ) • e0) <
      unnormalizedIpwkrObjective (EuclideanSpace ℝ (Fin 1)) X_cov w Y 1
        (ipwkrEstimator (EuclideanSpace ℝ (Fin 1)) X_cov w Y 1) := by
  intro e0 X_cov w Y
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hfeat : rkhsFeature (EuclideanSpace ℝ (Fin 1)) e0 = e0 := rkhsFeature_euclideanSpace e0
  have hw0 : ∀ s : Fin 2, 0 ≤ w s := fun _ ↦ zero_le_one
  have hreg : regOp (empiricalCovOp (EuclideanSpace ℝ (Fin 1)) X_cov w) 1 ((1 / 2 : ℝ) • e0) =
      ipwSignalVec (EuclideanSpace ℝ (Fin 1)) X_cov w Y := by
    dsimp only [X_cov, w, Y]
    simp only [regOp_apply, empiricalCovOp_def, ipwSignalVec_def, smul_apply, add_apply,
      rankOne_apply, hfeat, Fin.sum_univ_two, one_smul, inner_smul_right, he0_inner, mul_one,
      Nat.cast_ofNat]
    module
  have hest : ipwkrEstimator (EuclideanSpace ℝ (Fin 1)) X_cov w Y 1 = (1 / 2 : ℝ) • e0 := by
    rw [ipwkrEstimator_def, ← hreg]
    exact resolventOp_regOp_apply
      (empiricalCovOp_nonneg (EuclideanSpace ℝ (Fin 1)) X_cov hw0) zero_lt_one _
  refine ⟨hest, ?_⟩
  rw [hest, unnormalizedIpwkrObjective_def, unnormalizedIpwkrObjective_def]
  dsimp only [X_cov, w, Y]
  simp only [hfeat, Fin.sum_univ_two, one_mul, inner_smul_left, RCLike.conj_to_real, he0_inner,
    norm_smul, he0_norm, Real.norm_eq_abs]
  norm_num

end ObjectiveScaling

/-! ### 2. Hilbert–Schmidt rank-one calculus and double-sum decompositions -/

section HilbertSchmidtCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every rank-one operator `rankOne ℝ v u` has finite Hilbert–Schmidt energy on any Hilbert
basis `b`. -/
theorem hilbertSchmidtEnergy_rankOne_ne_top {ι : Type*} (v u : H) (b : HilbertBasis ι ℝ H) :
    (rankOne ℝ v u).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  have hsum : Summable (fun i ↦ ‖⟪b i, u⟫_ℝ‖ ^ 2 * ‖v‖ ^ 2) :=
    (b.summable_norm_sq_inner u).mul_right (‖v‖ ^ 2)
  refine hsum.congr fun i ↦ ?_
  rw [rankOne_apply, norm_smul, mul_pow, real_inner_comm]

private theorem hilbertSchmidtEnergy_add_ne_top {ι : Type*} {S T : H →L[ℝ] H}
    {b : HilbertBasis ι ℝ H} (hS : S.hilbertSchmidtEnergy b ≠ ∞)
    (hT : T.hilbertSchmidtEnergy b ≠ ∞) : (S + T).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hS hT ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) ((hS.add hT).mul_left 2)
  have htri : ‖(S + T) (b i)‖ ≤ ‖S (b i)‖ + ‖T (b i)‖ := by
    rw [add_apply]; exact norm_add_le _ _
  have hsq : ‖(S + T) (b i)‖ ^ 2 ≤ (‖S (b i)‖ + ‖T (b i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖S (b i)‖ - ‖T (b i)‖)]

private theorem hilbertSchmidtEnergy_sub_ne_top {ι : Type*} {S T : H →L[ℝ] H}
    {b : HilbertBasis ι ℝ H} (hS : S.hilbertSchmidtEnergy b ≠ ∞)
    (hT : T.hilbertSchmidtEnergy b ≠ ∞) : (S - T).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hS hT ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) ((hS.add hT).mul_left 2)
  have htri : ‖(S - T) (b i)‖ ≤ ‖S (b i)‖ + ‖T (b i)‖ := by
    rw [sub_apply]; exact norm_sub_le _ _
  have hsq : ‖(S - T) (b i)‖ ^ 2 ≤ (‖S (b i)‖ + ‖T (b i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖S (b i)‖ - ‖T (b i)‖)]

private theorem hilbertSchmidtEnergy_smul_ne_top {ι : Type*} (c : ℝ) {T : H →L[ℝ] H}
    {b : HilbertBasis ι ℝ H} (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    (c • T).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hT

private theorem hilbertSchmidtEnergy_finset_sum_ne_top {ι α : Type*} {F : Finset α}
    {f : α → H →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    (hf : ∀ a ∈ F, (f a).hilbertSchmidtEnergy b ≠ ∞) :
    (∑ a ∈ F, f a).hilbertSchmidtEnergy b ≠ ∞ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.hilbertSchmidtEnergy_zero]
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact hilbertSchmidtEnergy_add_ne_top (hf a (Finset.mem_insert_self a F))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem hasSum_inner_mul_inner {ι : Type*} (b : HilbertBasis ι ℝ H) (x y : H) :
    HasSum (fun i ↦ ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ) ⟪x, y⟫_ℝ := by
  have hsum : HasSum (fun i ↦ ⟪b i, x⟫_ℝ • b i) x := by
    simpa only [← b.repr_apply_apply x] using b.hasSum_repr x
  have h1 := hsum.map (innerSL ℝ y) (innerSL ℝ y).continuous
  rw [innerSL_apply_apply, real_inner_comm x y] at h1
  refine h1.congr_fun fun i ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right, real_inner_comm (b i) y]

variable [CompleteSpace H]

private theorem hasSum_inner_apply_sum_rankOne {ι : Type*} (b : HilbertBasis ι ℝ H)
    (T : H →L[ℝ] H) {t : ℕ} (w : Fin t → ℝ) (v : Fin t → H) :
    HasSum (fun i ↦ ⟪T (b i), (∑ s : Fin t, w s • rankOne ℝ (v s) (v s)) (b i)⟫_ℝ)
      (∑ s : Fin t, w s * ⟪T (v s), v s⟫_ℝ) := by
  have hterm : ∀ s : Fin t,
      HasSum (fun i ↦ w s * (⟪b i, v s⟫_ℝ * ⟪b i, (adjoint T) (v s)⟫_ℝ))
        (w s * ⟪T (v s), v s⟫_ℝ) := fun s ↦ by
    have h := (hasSum_inner_mul_inner b (v s) ((adjoint T) (v s))).mul_left (w s)
    rwa [adjoint_inner_right] at h
  refine (hasSum_sum fun s _ ↦ hterm s).congr_fun fun i ↦ ?_
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right,
    ← adjoint_inner_right T (b i) (v s), real_inner_comm (v s) (b i)]

/-- Self-adjoint congruence on a symmetric rank-one operator:
$R (u \otimes u) R = (R u) \otimes (R u)$ when $R^\dagger = R$. -/
theorem comp_rankOne_self_comp_selfAdjoint {R : H →L[ℝ] H} (hR : IsSelfAdjoint R) (u : H) :
    R ∘L rankOne ℝ u u ∘L R = rankOne ℝ (R u) (R u) := by
  ext v
  rw [comp_apply, comp_apply, rankOne_apply, map_smul, rankOne_apply,
    ← adjoint_inner_right R u v, isSelfAdjoint_iff'.mp hR]

/-- Decomposition of a $t \times t$ double sum into diagonal and off-diagonal terms. -/
theorem sum_double_eq_diag_add_offDiag {M : Type*} [AddCommMonoid M] {t : ℕ}
    (a : Fin t → Fin t → M) :
    (∑ s : Fin t, ∑ ℓ : Fin t, a s ℓ) =
      (∑ s : Fin t, a s s) + ∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag, a p.1 p.2 := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag (s := Finset.univ)), Finset.sum_diag]

/-- Three-case double-sum decomposition into diagonal ($s = \ell$), upper off-diagonal
($s > \ell$), and lower off-diagonal ($s < \ell$) terms. -/
theorem sum_double_eq_three_cases {M : Type*} [AddCommMonoid M] {t : ℕ} (a : Fin t → Fin t → M) :
    (∑ s : Fin t, ∑ ℓ : Fin t, a s ℓ) = (∑ s : Fin t, a s s) +
        (∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag with p.2 < p.1, a p.1 p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag with p.1 < p.2, a p.1 p.2) := by
  rw [sum_double_eq_diag_add_offDiag a, add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin t)).offDiag) (fun p : Fin t × Fin t ↦ p.2 < p.1)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨s, ℓ⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, not_lt]
  exact ⟨fun ⟨hne, hle⟩ ↦ ⟨hne, lt_of_le_of_ne hle hne⟩, fun ⟨hne, hlt⟩ ↦ ⟨hne, hlt.le⟩⟩

/-- Operator-norm upper bound $\|B_t\| \le \|B_t\|_{HS}$ for the whitened covariance deviation
operator whenever $\Sigma$ is trace-class. -/
theorem norm_covDeviationOp_le_hilbertSchmidtNorm {X : Type*} [RKHS ℝ H X ℝ] {t : ℕ}
    (X_cov : Fin t → X) (w : Fin t → ℝ) {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) (lam : ℝ) :
    ‖covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam‖ ≤
      (covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam).hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  set R : H →L[ℝ] H := resolventSqrt SigmaCov lam
  set W : H →L[ℝ] H := R ∘L SigmaCov ∘L R
  have hW : W.hilbertSchmidtEnergy b ≠ ∞ := hilbertSchmidtEnergy_whitened_ne_top hTr lam b
  have hEmp_raw : (empiricalCovOp H X_cov w).hilbertSchmidtEnergy b ≠ ∞ := by
    rw [empiricalCovOp_def]
    refine hilbertSchmidtEnergy_smul_ne_top _ (hilbertSchmidtEnergy_finset_sum_ne_top fun s _ ↦ ?_)
    exact hilbertSchmidtEnergy_smul_ne_top _ (hilbertSchmidtEnergy_rankOne_ne_top _ _ b)
  have hEmp : (R ∘L empiricalCovOp H X_cov w ∘L R).hilbertSchmidtEnergy b ≠ ∞ := by
    have hle := ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le
      R (empiricalCovOp H X_cov w) R b b
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hEmp_raw)
      (ENNReal.pow_ne_top eNorm_ne_top)
  have hB_eq : covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam =
      W - (R ∘L empiricalCovOp H X_cov w ∘L R) := by
    ext v; simp [covDeviationOp_def, W, R, sub_apply]
  have hB_hs : (covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam).hilbertSchmidtEnergy b ≠
      ∞ := by
    rw [hB_eq]; exact hilbertSchmidtEnergy_sub_ne_top hW hEmp
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b hB_hs

/-- Pointwise expansion of $\|B_t\|_{HS}^2$ into deterministic, linear, and quadratic terms in
the IPW weights $w_s$. -/
theorem sq_hilbertSchmidtNorm_covDeviationOp_eq {X : Type*} [RKHS ℝ H X ℝ] {t : ℕ}
    (X_cov : Fin t → X) (w : Fin t → ℝ) {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam) :
    let R := resolventSqrt SigmaCov lam
    let W := R ∘L SigmaCov ∘L R
    let v := fun s : Fin t ↦ R (rkhsFeature H (X_cov s))
    (covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam).hilbertSchmidtNorm ^ 2 =
      effectiveDimTwo SigmaCov lam -
        2 * ((1 / (t : ℝ)) * ∑ s : Fin t, w s * ⟪W (v s), v s⟫_ℝ) +
        (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∑ ℓ : Fin t, w s * w ℓ * ⟪v s, v ℓ⟫_ℝ ^ 2 := by
  intro R W v
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_resolventSqrt SigmaCov lam
  have hW_hs : W.hilbertSchmidtEnergy b ≠ ∞ := hilbertSchmidtEnergy_whitened_ne_top hTr lam b
  set S₀ : H →L[ℝ] H := ∑ s : Fin t, w s • rankOne ℝ (v s) (v s)
  set S : H →L[ℝ] H := (1 / (t : ℝ)) • S₀
  have hS_hs : S.hilbertSchmidtEnergy b ≠ ∞ :=
    hilbertSchmidtEnergy_smul_ne_top _ (hilbertSchmidtEnergy_finset_sum_ne_top fun s _ ↦
      hilbertSchmidtEnergy_smul_ne_top _ (hilbertSchmidtEnergy_rankOne_ne_top (v s) (v s) b))
  have hB_eq : covDeviationOp (empiricalCovOp H X_cov w) SigmaCov lam = W - S := by
    have hemp : R ∘L empiricalCovOp H X_cov w ∘L R = S := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp only [comp_apply, empiricalCovOp_def, S, S₀, smul_apply, sum_apply, map_smul, map_sum]
      refine congr_arg ((1 / (t : ℝ)) • ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
      simp only [rankOne_apply, map_smul, ← adjoint_inner_right R _ z,
        isSelfAdjoint_iff'.mp hR_sa, v]
    rw [← hemp]
    ext z; simp [covDeviationOp_def, W, R, sub_apply]
  have hB_hs : (W - S).hilbertSchmidtEnergy b ≠ ∞ := hilbertSchmidtEnergy_sub_ne_top hW_hs hS_hs
  have hsum_W : Summable (fun i ↦ ‖W (b i)‖ ^ 2) :=
    (W.hilbertSchmidtEnergy_ne_top_iff_summable b).mp hW_hs
  have hsum_S : Summable (fun i ↦ ‖S (b i)‖ ^ 2) :=
    (S.hilbertSchmidtEnergy_ne_top_iff_summable b).mp hS_hs
  have hWS_hasSum : HasSum (fun i ↦ ⟪W (b i), S (b i)⟫_ℝ)
      ((1 / (t : ℝ)) * ∑ s : Fin t, w s * ⟪W (v s), v s⟫_ℝ) := by
    refine ((hasSum_inner_apply_sum_rankOne b W w v).mul_left (1 / (t : ℝ))).congr_fun fun i ↦ ?_
    simp only [S, S₀, smul_apply, inner_smul_right]
  have hSS_hasSum : HasSum (fun i ↦ ‖S (b i)‖ ^ 2)
      ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∑ ℓ : Fin t, w s * w ℓ * ⟪v s, v ℓ⟫_ℝ ^ 2) := by
    have h1 : HasSum (fun i ↦ ⟪S (b i), S (b i)⟫_ℝ)
        ((1 / (t : ℝ)) * ∑ s : Fin t, w s * ⟪S (v s), v s⟫_ℝ) := by
      refine ((hasSum_inner_apply_sum_rankOne b S w v).mul_left (1 / (t : ℝ))).congr_fun fun i ↦ ?_
      simp only [S, S₀, smul_apply, inner_smul_right]
    have hval : (1 / (t : ℝ)) * ∑ s : Fin t, w s * ⟪S (v s), v s⟫_ℝ =
        (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∑ ℓ : Fin t, w s * w ℓ * ⟪v s, v ℓ⟫_ℝ ^ 2 := by
      have hterm : ∀ s : Fin t,
          w s * ⟪S (v s), v s⟫_ℝ =
            (1 / (t : ℝ)) * ∑ ℓ : Fin t, w s * w ℓ * ⟪v s, v ℓ⟫_ℝ ^ 2 := fun s ↦ by
        simp only [S, S₀, smul_apply, sum_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
        rw [← mul_assoc, mul_comm (w s) (1 / (t : ℝ)), mul_assoc, Finset.mul_sum]
        refine congr_arg ((1 / (t : ℝ)) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
        rw [rankOne_apply, inner_smul_left, RCLike.conj_to_real, real_inner_comm (v ℓ) (v s), sq]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hval] at h1
    exact h1.congr_fun fun i ↦ (real_inner_self_eq_norm_sq (S (b i))).symm
  have hW_tsum : (∑' i, ‖W (b i)‖ ^ 2) = effectiveDimTwo SigmaCov lam := by
    rw [← sq_hilbertSchmidtNorm_eq_tsum_norm_sq W b hW_hs,
      sq_hilbertSchmidtNorm_whitened_eq_effectiveDimTwo hSigma hTr hlam]
  have hexpand : (fun i ↦ ‖(W - S) (b i)‖ ^ 2) =
      fun i ↦ ‖W (b i)‖ ^ 2 - 2 * ⟪W (b i), S (b i)⟫_ℝ + ‖S (b i)‖ ^ 2 := by
    ext i
    rw [sub_apply, norm_sub_sq_real]
  rw [hB_eq, sq_hilbertSchmidtNorm_eq_tsum_norm_sq (W - S) b hB_hs, hexpand,
    Summable.tsum_add (hsum_W.sub (hWS_hasSum.summable.mul_left 2)) hsum_S,
    Summable.tsum_sub hsum_W (hWS_hasSum.summable.mul_left 2),
    tsum_mul_left, hW_tsum, hWS_hasSum.tsum_eq, hSS_hasSum.tsum_eq]

omit [CompleteSpace H] in
theorem norm_average_sq_eq_diag_add_offDiag {t : ℕ} (Z : Fin t → H) :
    ‖(1 / (t : ℝ)) • ∑ s : Fin t, Z s‖ ^ 2 = (1 / (t : ℝ) ^ 2) * ((∑ s : Fin t, ‖Z s‖ ^ 2) +
          ∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag, ⟪Z p.1, Z p.2⟫_ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    sum_inner]
  simp_rw [inner_sum, sum_double_eq_diag_add_offDiag (fun s ℓ ↦ ⟪Z s, Z ℓ⟫_ℝ),
    real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace H] in
/-- Mean-square decomposition of an average of random vectors with orthogonal off-diagonal
expectations. -/
theorem integral_norm_average_sq_of_orthogonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t : ℕ} (Z : Fin t → Ω → H)
    (hint : ∀ s ℓ : Fin t, Integrable (fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ) μ)
    (horth : ∀ p ∈ (Finset.univ : Finset (Fin t)).offDiag, (∫ ω, ⟪Z p.1 ω, Z p.2 ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖(1 / (t : ℝ)) • ∑ s : Fin t, Z s ω‖ ^ 2 ∂μ) =
      (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∫ ω, ‖Z s ω‖ ^ 2 ∂μ := by
  have hdiag_int : ∀ s : Fin t, Integrable (fun ω ↦ ‖Z s ω‖ ^ 2) μ := fun s ↦ by
    simpa only [real_inner_self_eq_norm_sq] using hint s s
  simp_rw [norm_average_sq_eq_diag_add_offDiag]
  rw [integral_const_mul, integral_add (integrable_finsetSum _ fun s _ ↦ hdiag_int s)
      (integrable_finsetSum _ fun p _ ↦ hint p.1 p.2),
    integral_finsetSum Finset.univ (fun s _ ↦ hdiag_int s),
    integral_finsetSum _ (fun p _ ↦ hint p.1 p.2),
    Finset.sum_congr rfl horth, Finset.sum_const_zero, add_zero]

end HilbertSchmidtCalculus

/-! ### 3. Sequential MABC filtration and conditional expectation lemmas -/

section SequentialMABC

/-- Conditioning $\sigma$-algebra $\sigma(\mathcal{F}_{s-1}, X_s)$ generated by past history up to
step $s - 1$ and the current covariate $X_s$. -/
@[instance_reducible]
def stepCovSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X) (s : Fin T) :
    MeasurableSpace Ω :=
  ℱ s.castSucc ⊔ MeasurableSpace.comap (X_cov s) inferInstance

/-- Conditioning $\sigma$-algebra $\sigma(\mathcal{F}_{s-1}, X_s, \hat{a}_s)$ generated by past
history up to step $s - 1$, current covariate $X_s$, and chosen arm $\hat{a}_s$. -/
@[instance_reducible]
def stepArmSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {L T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X) (aHat : Fin T → Ω → Fin L)
    (s : Fin T) : MeasurableSpace Ω :=
  stepCovSigmaAlg ℱ X_cov s ⊔ MeasurableSpace.comap (aHat s) inferInstance

theorem stepCovSigmaAlg_def {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X) (s : Fin T) :
    stepCovSigmaAlg ℱ X_cov s = ℱ s.castSucc ⊔ MeasurableSpace.comap (X_cov s) inferInstance := by
  rfl

theorem stepArmSigmaAlg_def {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {L T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X) (aHat : Fin T → Ω → Fin L)
    (s : Fin T) :
    stepArmSigmaAlg ℱ X_cov aHat s =
      stepCovSigmaAlg ℱ X_cov s ⊔ MeasurableSpace.comap (aHat s) inferInstance := by rfl

theorem filtration_castSucc_le_stepCovSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (s : Fin T) : ℱ s.castSucc ≤ stepCovSigmaAlg ℱ X_cov s := le_sup_left

theorem comap_cov_le_stepCovSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (s : Fin T) :
    MeasurableSpace.comap (X_cov s) inferInstance ≤ stepCovSigmaAlg ℱ X_cov s := le_sup_right

theorem measurable_cov_stepCovSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (s : Fin T) : Measurable[stepCovSigmaAlg ℱ X_cov s] (X_cov s) :=
  measurable_iff_comap_le.mpr (comap_cov_le_stepCovSigmaAlg ℱ X_cov s)

theorem stepCovSigmaAlg_le_stepArmSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (aHat : Fin T → Ω → Fin L) (s : Fin T) :
    stepCovSigmaAlg ℱ X_cov s ≤ stepArmSigmaAlg ℱ X_cov aHat s := le_sup_left

theorem comap_arm_le_stepArmSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (aHat : Fin T → Ω → Fin L) (s : Fin T) :
    MeasurableSpace.comap (aHat s) inferInstance ≤ stepArmSigmaAlg ℱ X_cov aHat s := le_sup_right

theorem measurable_arm_stepArmSigmaAlg {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (aHat : Fin T → Ω → Fin L) (s : Fin T) :
    Measurable[stepArmSigmaAlg ℱ X_cov aHat s] (aHat s) :=
  measurable_iff_comap_le.mpr (comap_arm_le_stepArmSigmaAlg ℱ X_cov aHat s)

theorem stepCovSigmaAlg_le_filtration_succ {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) {X_cov : Fin T → Ω → X}
    {s : Fin T} (hX : Measurable[ℱ s.succ] (X_cov s)) :
    stepCovSigmaAlg ℱ X_cov s ≤ ℱ s.succ :=
  sup_le (ℱ.mono (Fin.castSucc_le_succ s)) (measurable_iff_comap_le.mp hX)

theorem stepArmSigmaAlg_le_filtration_succ {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) {X_cov : Fin T → Ω → X}
    {aHat : Fin T → Ω → Fin L} {s : Fin T} (hX : Measurable[ℱ s.succ] (X_cov s))
    (ha : Measurable[ℱ s.succ] (aHat s)) :
    stepArmSigmaAlg ℱ X_cov aHat s ≤ ℱ s.succ :=
  sup_le (stepCovSigmaAlg_le_filtration_succ ℱ hX) (measurable_iff_comap_le.mp ha)

theorem stepCovSigmaAlg_le {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) {X_cov : Fin T → Ω → X} {s : Fin T}
    (hX : Measurable[ℱ s.succ] (X_cov s)) :
    stepCovSigmaAlg ℱ X_cov s ≤ m₀ :=
  (stepCovSigmaAlg_le_filtration_succ ℱ hX).trans (ℱ.le s.succ)

theorem stepArmSigmaAlg_le {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] {L T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) {X_cov : Fin T → Ω → X} {aHat : Fin T → Ω → Fin L}
    {s : Fin T} (hX : Measurable[ℱ s.succ] (X_cov s)) (ha : Measurable[ℱ s.succ] (aHat s)) :
    stepArmSigmaAlg ℱ X_cov aHat s ≤ m₀ :=
  (stepArmSigmaAlg_le_filtration_succ ℱ hX ha).trans (ℱ.le s.succ)

theorem filtration_succ_le_castSucc_of_lt {Ω : Type*} [m₀ : MeasurableSpace Ω] {T : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) {s ℓ : Fin T} (hlt : s < ℓ) :
    ℱ s.succ ≤ ℱ ℓ.castSucc :=
  ℱ.mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))

theorem filtration_succ_le_stepCovSigmaAlg_of_lt {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    {s ℓ : Fin T} (hlt : s < ℓ) :
    ℱ s.succ ≤ stepCovSigmaAlg ℱ X_cov ℓ :=
  (filtration_succ_le_castSucc_of_lt ℱ hlt).trans (filtration_castSucc_le_stepCovSigmaAlg ℱ X_cov ℓ)

theorem filtration_succ_le_stepArmSigmaAlg_of_lt {Ω X : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀) (X_cov : Fin T → Ω → X)
    (aHat : Fin T → Ω → Fin L) {s ℓ : Fin T} (hlt : s < ℓ) :
    ℱ s.succ ≤ stepArmSigmaAlg ℱ X_cov aHat ℓ :=
  (filtration_succ_le_stepCovSigmaAlg_of_lt ℱ X_cov hlt).trans
    (stepCovSigmaAlg_le_stepArmSigmaAlg ℱ X_cov aHat ℓ)

/-- Prefix restriction of a sequence on `Fin T` to `Fin k` ($k \le T$). -/
def prefixFin {T k : ℕ} (hk : k ≤ T) {α : Type*} (f : Fin T → α) : Fin k → α :=
  fun s ↦ f (Fin.castLE hk s)

theorem prefixFin_def {T k : ℕ} (hk : k ≤ T) {α : Type*} (f : Fin T → α) :
    prefixFin hk f = fun s ↦ f (Fin.castLE hk s) := by rfl

@[simp, grind =]
theorem prefixFin_apply {T k : ℕ} (hk : k ≤ T) {α : Type*} (f : Fin T → α) (s : Fin k) :
    prefixFin hk f s = f (Fin.castLE hk s) := by rfl

/-- Sequential MABC stochastic filtration structure capturing the adaptive filtration
$\mathcal{F}_t$, independent identically covariated contexts $X_s \perp \mathcal{F}_{s-1}$ with
population covariance $\Sigma$, adapted propensity distributions $\pi_s(a) = P(\hat{a}_s = a \mid
\mathcal{F}_{s-1}, X_s)$, and conditional zero-mean finite-variance noise assumptions
$(\mathcal{A}_1)$–$(\mathcal{A}_2)$. -/
structure IsMABCFiltration {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀)
    (X_cov : Fin T → Ω → X) (π : Fin T → Ω → Fin L → ℝ) (aHat : Fin T → Ω → Fin L)
    (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H) (σSq : ℝ) : Prop where
  feat_measurable : ∀ f : H, Measurable (fun x : X ↦ f x)
  cov_measurable : ∀ s : Fin T, Measurable[ℱ s.succ] (X_cov s)
  cov_indep : ∀ s : Fin T,
    Indep (ℱ s.castSucc) (MeasurableSpace.comap (X_cov s) inferInstance) μ
  cov_exp : ∀ (s : Fin T) (f g : H), (∫ ω, f (X_cov s ω) * g (X_cov s ω) ∂μ) = ⟪SigmaCov f, g⟫_ℝ
  propensity_measurable : ∀ (s : Fin T) (a : Fin L),
    Measurable[stepCovSigmaAlg ℱ X_cov s] (fun ω ↦ π s ω a)
  propensity_pos : ∀ (s : Fin T) (a : Fin L) (ω : Ω), 0 < π s ω a
  arm_measurable : ∀ s : Fin T, Measurable[ℱ s.succ] (aHat s)
  condExp_arm_indicator : ∀ (s : Fin T) (a : Fin L),
    μ[Set.indicator {ω | aHat s ω = a} 1 | stepCovSigmaAlg ℱ X_cov s] =ᵐ[μ] fun ω ↦ π s ω a
  noise_measurable : ∀ s : Fin T, Measurable[ℱ s.succ] (e s)
  noise_sq_integrable : ∀ s : Fin T, Integrable (fun ω ↦ (e s ω) ^ 2) μ
  condExp_noise_zero : ∀ s : Fin T, μ[e s | stepArmSigmaAlg ℱ X_cov aHat s] =ᵐ[μ] 0
  condExp_noise_sq_le : ∀ s : Fin T,
    μ[fun ω ↦ (e s ω) ^ 2 | stepArmSigmaAlg ℱ X_cov aHat s] ≤ᵐ[μ] fun _ ↦ σSq

/-- Sequential MABC filtration specialized to the $\epsilon$-greedy arm selection policy
$\pi_s(\omega) = \text{epsGreedyPropensity}\ L\ (\epsilon_s)\ (A_s(\omega))$. -/
structure IsEpsGreedyMABCFiltration {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} (ℱ : Filtration (Fin (T + 1)) m₀)
    (X_cov : Fin T → Ω → X) (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ)
    (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H) (σSq : ℝ) : Prop where
  two_le_arms : 2 ≤ L
  eps_pos : ∀ s : Fin T, 0 < ε s
  eps_le : ∀ s : Fin T, ε s ≤ ((L : ℝ) - 1) / (L : ℝ)
  greedy_measurable : ∀ s : Fin T, Measurable[stepCovSigmaAlg ℱ X_cov s] (A s)
  base : IsMABCFiltration μ ℱ X_cov (fun s ω ↦ epsGreedyPropensity L (ε s) (A s ω))
    aHat e SigmaCov σSq

section FiltrationHelpers

variable {Ω X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

omit [CompleteSpace H] in
/-- In a separable Hilbert space, every orthonormal basis has a countable index type. -/
theorem countable_hilbertBasis_index [SeparableSpace H] {ι : Type*} (b : HilbertBasis ι ℝ H) :
    Countable ι := by
  by_cases hι : IsEmpty ι
  · exact inferInstance
  · rw [not_isEmpty_iff] at hι
    have : Nonempty H := ⟨b (Classical.arbitrary ι)⟩
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq H
    let f : ι → ℕ := fun i ↦
      (hu.exists_mem_open Metric.isOpen_ball
        ⟨b i, Metric.mem_ball_self (x := b i) (ε := (1 / 2 : ℝ)) (by norm_num)⟩).choose
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hi : u (f i) ∈ Metric.ball (b i) (1 / 2) :=
        (hu.exists_mem_open Metric.isOpen_ball
          ⟨b i, Metric.mem_ball_self (x := b i) (ε := (1 / 2 : ℝ)) (by norm_num)⟩).choose_spec
      have hj : u (f j) ∈ Metric.ball (b j) (1 / 2) :=
        (hu.exists_mem_open Metric.isOpen_ball
          ⟨b j, Metric.mem_ball_self (x := b j) (ε := (1 / 2 : ℝ)) (by norm_num)⟩).choose_spec
      rw [hij] at hi
      have hdist : dist (b i) (b j) < 1 := by
        calc dist (b i) (b j) ≤ dist (b i) (u (f j)) + dist (u (f j)) (b j) := dist_triangle _ _ _
          _ = dist (u (f j)) (b i) + dist (u (f j)) (b j) := by rw [dist_comm]
          _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
          _ = 1 := by norm_num
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
          b.orthonormal.1 j, b.orthonormal.2 hne, b.orthonormal.2 (Ne.symm hne)]
        norm_num
      rw [dist_eq_norm] at hdist
      have hsq_lt : ‖b i - b j‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      linarith
    exact hf.countable

/-- Measurability of $x \mapsto \langle A k(\cdot, x), y \rangle_{\mathcal{H}}$. -/
theorem measurable_inner_op_rkhsFeature
    (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x)) (A : H →L[ℝ] H) (y : H) :
    Measurable (fun x : X ↦ ⟪A (rkhsFeature H x), y⟫_ℝ) := by
  have heq : (fun x : X ↦ ⟪A (rkhsFeature H x), y⟫_ℝ) =
      (fun x : X ↦ ((ContinuousLinearMap.adjoint A) y) x) := by
    ext x; rw [← adjoint_inner_right A (rkhsFeature H x) y, rkhsFeature_inner]
  rw [heq]
  exact hFeat ((ContinuousLinearMap.adjoint A) y)

/-- Strong measurability of $\omega \mapsto A k(\cdot, Y_{\mathrm{cov}}(\omega))$ with respect to
any $\sigma$-algebra $m$ making $Y_{\mathrm{cov}}$ measurable, when $\mathcal{H}$ is separable. -/
theorem stronglyMeasurable_op_rkhsFeature [SeparableSpace H]
    (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x)) {m : MeasurableSpace Ω}
    {Y_cov : Ω → X} (hY : Measurable[m] Y_cov) (A : H →L[ℝ] H) :
    StronglyMeasurable[m] (fun ω ↦ A (rkhsFeature H (Y_cov ω))) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable s := countable_hilbertBasis_index b
  have hlim : ∀ ω : Ω,
      Tendsto (fun F : Finset s ↦ ∑ i ∈ F, (((adjoint A) (b i)) (Y_cov ω)) • b i)
        atTop (𝓝 (A (rkhsFeature H (Y_cov ω)))) := fun ω ↦ by
    refine (b.hasSum_repr (A (rkhsFeature H (Y_cov ω)))).congr_fun fun i ↦ ?_
    rw [HilbertBasis.repr_apply_apply, real_inner_comm (A (rkhsFeature H (Y_cov ω))) (b i),
      ← adjoint_inner_right A (rkhsFeature H (Y_cov ω)) (b i), rkhsFeature_inner]
  refine stronglyMeasurable_of_tendsto atTop (fun F ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  exact Finset.stronglyMeasurable_fun_sum F fun i _ ↦
    ((hFeat ((adjoint A) (b i))).comp hY).stronglyMeasurable.smul_const (b i)

/-- Strong measurability of $\omega \mapsto k(\cdot, Y_{\mathrm{cov}}(\omega))$ with respect to
$m$ when $\mathcal{H}$ is separable. -/
theorem stronglyMeasurable_rkhsFeature [SeparableSpace H]
    (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x)) {m : MeasurableSpace Ω}
    {Y_cov : Ω → X} (hY : Measurable[m] Y_cov) :
    StronglyMeasurable[m] (fun ω ↦ rkhsFeature H (Y_cov ω)) := by
  simpa using stronglyMeasurable_op_rkhsFeature hFeat hY (1 : H →L[ℝ] H)

/-- Conditional expectation of a bounded measurable function of an independent covariate $Y$ given
$m$ equals its unconditional expectation. -/
theorem condExp_comp_cov_eq_const {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m₀) {Y_cov : Ω → X}
    (hY_meas : Measurable[m₀] Y_cov)
    (hindep : Indep m (MeasurableSpace.comap Y_cov inferInstance) μ)
    {φ : X → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ M) :
    μ[fun ω ↦ φ (Y_cov ω) | m] =ᵐ[μ] fun _ ↦ ∫ ω', φ (Y_cov ω') ∂μ := by
  have hφY : Measurable[m₀] (fun ω ↦ φ (Y_cov ω)) := hφ_meas.comp hY_meas
  have hint : Integrable (fun ω ↦ φ (Y_cov ω)) μ :=
    Integrable.of_bound hφY.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ hφ_bdd (Y_cov ω))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun s _ _ ↦ integrableOn_const (hs := measure_ne_top μ s))
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable
  rw [setIntegral_const, smul_eq_mul,
    hindep.setIntegral_eq_mul hm hY_meas.aemeasurable hs hφ_meas.aestronglyMeasurable]

omit [CompleteSpace H] in
/-- Eigenbasis Parseval expansion for the quadratic form $\langle A u, u \rangle_{\mathcal{H}}$
when $A (b_i) = c_i b_i$. -/
theorem inner_eigenbasis_apply_eq_tsum {ι : Type*} (b : HilbertBasis ι ℝ H)
    {A : H →L[ℝ] H} {c : ι → ℝ} (hc : ∀ i, A (b i) = c i • b i) (u : H) :
    ⟪A u, u⟫_ℝ = ∑' i, c i * ⟪b i, u⟫_ℝ ^ 2 := by
  have hsum : HasSum (fun i ↦ ⟪b i, u⟫_ℝ • b i) u := by
    simpa only [← b.repr_apply_apply u] using b.hasSum_repr u
  have hA : HasSum (fun i ↦ A (⟪b i, u⟫_ℝ • b i)) (A u) := hsum.map A A.continuous
  have hinner : HasSum (fun i ↦ ⟪A (⟪b i, u⟫_ℝ • b i), u⟫_ℝ) ⟪A u, u⟫_ℝ := by
    have h1 := hA.map (innerSL ℝ u) (innerSL ℝ u).continuous
    have heq : (⇑(innerSL ℝ u) ∘ fun i ↦ A (⟪b i, u⟫_ℝ • b i)) =
        fun i ↦ ⟪A (⟪b i, u⟫_ℝ • b i), u⟫_ℝ := by
      ext i; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm u]
    rw [heq, innerSL_apply_apply, real_inner_comm (A u) u] at h1
    exact h1
  rw [← hinner.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [map_smul, hc i, smul_smul, inner_smul_left, RCLike.conj_to_real, sq]
  ring

/-- Expectation of a trace-class spectral quadratic form $\langle A k(\cdot, Y), k(\cdot, Y)
\rangle_{\mathcal{H}}$ over an eigenbasis of $\Sigma$. -/
theorem integral_eigenbasis_quad_eq_tsum [SeparableSpace H] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x))
    {Y_cov : Ω → X} (hY_meas : Measurable Y_cov)
    {SigmaCov : H →L[ℝ] H}
    (hexp : ∀ f g : H, (∫ ω, f (Y_cov ω) * g (Y_cov ω) ∂μ) = ⟪SigmaCov f, g⟫_ℝ)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {s : Set H} (b : HilbertBasis s ℝ H)
    {ν c : s → ℝ} (hν₀ : ∀ i, 0 ≤ ν i) (hν_sum : Summable ν)
    (hSigma_eig : ∀ i, SigmaCov (b i) = ν i • b i)
    (hc₀ : ∀ i, 0 ≤ c i) {C : ℝ} (hcC : ∀ i, c i ≤ C)
    {A : H →L[ℝ] H} (hA : ∀ i, A (b i) = c i • b i) :
    (∫ ω, ⟪A (rkhsFeature H (Y_cov ω)), rkhsFeature H (Y_cov ω)⟫_ℝ ∂μ) = ∑' i, c i * ν i := by
  have : Countable s := countable_hilbertBasis_index b
  have hexpand : ∀ ω, ⟪A (rkhsFeature H (Y_cov ω)), rkhsFeature H (Y_cov ω)⟫_ℝ =
      ∑' i, c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω)) := fun ω ↦ by
    rw [inner_eigenbasis_apply_eq_tsum b hA (rkhsFeature H (Y_cov ω))]
    refine tsum_congr fun i ↦ ?_
    rw [inner_rkhsFeature, sq]
  simp_rw [hexpand]
  have hint_i : ∀ i : s, Integrable (fun ω ↦ c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω))) μ :=
    fun i ↦ by
      refine Integrable.of_bound
        ((measurable_const.mul (((hFeat (b i)).comp hY_meas).mul
          ((hFeat (b i)).comp hY_meas)))).aestronglyMeasurable
        (C * κ) (Eventually.of_forall fun ω ↦ ?_)
      have hb_le : |(b i) (Y_cov ω)| ≤ Real.sqrt κ := by
        simpa [b.orthonormal.1 i] using hκ.abs_apply_le_sqrt_mul_norm (b i) (Y_cov ω)
      have hsq : ((b i) (Y_cov ω)) ^ 2 ≤ κ := by
        rw [← sq_abs]
        calc |(b i) (Y_cov ω)| ^ 2 ≤ (Real.sqrt κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_le 2
          _ = κ := Real.sq_sqrt hκ.kappa_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc₀ i), ← sq, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hcC i) hsq (sq_nonneg _) ((hc₀ i).trans (hcC i))
  have hint_val : ∀ i : s, (∫ ω, c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω)) ∂μ) = c i * ν i :=
    fun i ↦ by
      rw [integral_const_mul, hexp (b i) (b i), hSigma_eig i, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hnorm_eq :
      (fun i : s ↦ ∫ ω, ‖c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω))‖ ∂μ) = fun i ↦ c i * ν i := by
    ext i
    have hnonneg : ∀ ω, ‖c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω))‖ =
        c i * ((b i) (Y_cov ω) * (b i) (Y_cov ω)) := fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hc₀ i) (mul_self_nonneg _))]
    simp_rw [hnonneg, hint_val i]
  have hsum_ci_nu : Summable (fun i : s ↦ c i * ν i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hc₀ i) (hν₀ i))
      (fun i ↦ mul_le_mul_of_nonneg_right (hcC i) (hν₀ i)) (hν_sum.mul_left C)
  rw [← integral_tsum_of_summable_integral_norm hint_i (hnorm_eq ▸ hsum_ci_nu)]
  exact tsum_congr hint_val

end FiltrationHelpers

end SequentialMABC

end Papers.arxiv_2306_17329
