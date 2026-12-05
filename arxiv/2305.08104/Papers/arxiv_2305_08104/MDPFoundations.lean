module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Decision Process Foundations and TD Operator Properties

Foundational definitions and deterministic operator estimates for discounted Markov decision
processes, induced Markov reward processes, linear function approximation, and steady-state
temporal difference ($\mathrm{TD}(0)$) update directions from Sections 2–4 of
Dal Fabbro–Mitra–Pappas:

1. **Induced Markov reward process (MRP)**: `mrpTransition`, `mrpReward`, `bellmanMRP`, fixed-point
   equation for `ProbabilityTheory.policyValue`, and strict positivity of the stationary
   distribution under irreducibility (`stationaryDist_pos_of_isIrreducible`).
2. **Linear function approximation & feature covariance**: `featureRow`, `IsNormalizedFeatures`,
   `HasFullColumnRank`, `approxValue`, `weightedCov`, and minimum covariance eigenvalue
   `covMinEig`, including positive definiteness, Rayleigh quotient identity, and trace upper bound.
3. **TD update directions & projected Bellman equation**: `tdDir`, `steadyTDDir`,
   `IsProjectedBellmanFixedPoint`, equivalence with `steadyTDDir = 0` and orthogonal projection
   (`Submodule.starProjection`) in the $\mathbf{D}$-weighted inner product
   (`Matrix.toInnerProductSpace`), existence and uniqueness of `tdOptimalParam`, coercivity
   (`inner_sub_steadyTDDir_ge`), $2$-Lipschitz bounds, and norm bounds.

## Main declarations

- `mrpTransition`, `mrpReward`, `isStochasticMatrix_mrpTransition`, `policyValue_apply_eq`,
  `bellmanMRP`, `bellmanMRP_policyValue`, `stationaryDist_pos_of_isIrreducible`.
- `featureRow`, `IsNormalizedFeatures`, `HasFullColumnRank`, `approxValue`, `weightedCov`,
  `isHermitian_weightedCov`, `rayleigh_weightedCov_eq`, `posDef_weightedCov`, `covMinEig`,
  `covMinEig_pos`, `covMinEig_mul_norm_sq_le`, `mul_covMinEig_le_one`, `covMinEig_le_one`.
- `tdDir`, `steadyTDDir`, `featureSubspace`, `weightedStarProjection`,
  `IsProjectedBellmanFixedPoint`, `isProjectedBellmanFixedPoint_iff_steadyTDDir_eq_zero`,
  `isProjectedBellmanFixedPoint_iff_starProjection`, `steadyTDDir_eq_zero_iff_starProjection`,
  `existsUnique_steadyTDDir_eq_zero`, `tdOptimalParam`, `steadyTDDir_tdOptimalParam_eq_zero`,
  `tdOptimalParam_unique`, `inner_sub_steadyTDDir_ge`, `norm_tdDir_sub_le`,
  `norm_steadyTDDir_sub_le`, `norm_tdDir_le`, `norm_tdDir_sq_le`.

## Source correspondence

Corresponds to `ExtendedTechnicalReport.tex` (`arXiv:2305.08104v1`):
- , : `mrpTransition`, `mrpReward`,
  `policyValue_apply_eq`, `bellmanMRP`, `featureRow`, `IsNormalizedFeatures`, `HasFullColumnRank`,
  `approxValue`, `tdDir`.
- , : `stationaryDist_pos_of_isIrreducible`,
  `weightedCov`, `covMinEig`, `steadyTDDir`, `IsProjectedBellmanFixedPoint`,
  `isProjectedBellmanFixedPoint_iff_starProjection`, `tdOptimalParam`.
- , , , :
  `inner_sub_steadyTDDir_ge`, `norm_tdDir_sub_le`, `norm_steadyTDDir_sub_le`, `norm_tdDir_le`,
  `norm_tdDir_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2305_08104

/-! ### Part 1: Induced Markov Reward Process -/

section InducedMRP

variable {S A : Type*}

/-- Transition matrix $P_\mu(s, s') = P(s' \mid s, \mu(s))$ of the Markov reward process induced
by a deterministic stationary policy $\mu : S \to A$. -/
noncomputable def mrpTransition (P : S → A → PMF S) (μ : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (P s (μ s) s').toReal

/-- Definitional unfolding of `mrpTransition`. -/
lemma mrpTransition_def (P : S → A → PMF S) (μ : S → A) :
    mrpTransition P μ = Matrix.of fun s s' ↦ (P s (μ s) s').toReal :=
  rfl

/-- Entrywise evaluation of `mrpTransition`. -/
@[simp, grind =]
lemma mrpTransition_apply (P : S → A → PMF S) (μ : S → A) (s s' : S) :
    mrpTransition P μ s s' = (P s (μ s) s').toReal :=
  rfl

/-- Every entry of `mrpTransition` is nonnegative. -/
lemma mrpTransition_nonneg (P : S → A → PMF S) (μ : S → A) (s s' : S) :
    0 ≤ mrpTransition P μ s s' :=
  ENNReal.toReal_nonneg

/-- Reward vector $R_\mu(s) = r(s, \mu(s))$ of the Markov reward process induced by $\mu$. -/
def mrpReward (r : S → A → ℝ) (μ : S → A) : S → ℝ :=
  fun s ↦ r s (μ s)

/-- Definitional unfolding of `mrpReward`. -/
lemma mrpReward_def (r : S → A → ℝ) (μ : S → A) :
    mrpReward r μ = fun s ↦ r s (μ s) :=
  rfl

/-- Pointwise evaluation of `mrpReward`. -/
@[simp, grind =]
lemma mrpReward_apply (r : S → A → ℝ) (μ : S → A) (s : S) :
    mrpReward r μ s = r s (μ s) :=
  rfl

/-- On a finite state space, the policy-induced transition matrix `mrpTransition P μ` is
row-stochastic. -/
theorem isStochasticMatrix_mrpTransition [Fintype S] (P : S → A → PMF S) (μ : S → A) :
    IsStochasticMatrix (mrpTransition P μ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ mrpTransition_nonneg P μ s s', fun s ↦ ?_⟩
  simp only [mrpTransition_apply, PMF.sum_toReal_eq_one]

/-- Bellman fixed-point identity for `ProbabilityTheory.policyValue` expressed in terms of
`mrpReward` and `mrpTransition`. -/
theorem policyValue_apply_eq [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → A) (s : S) :
    policyValue P r hγ₀ hγ₁ μ s =
      mrpReward r μ s + γ * ∑ s' : S, mrpTransition P μ s s' * policyValue P r hγ₀ hγ₁ μ s' := by
  have h := congrFun (policyBellmanOp_policyValue P r hγ₀ hγ₁ μ) s
  rw [policyBellmanOp_apply, bellmanActionVal_def] at h
  simpa only [mrpReward_apply, mrpTransition_apply] using h.symm

/-- Policy-specific Bellman operator $\mathcal{T}_\mu v(s) = r_\mu(s) + \gamma \sum_{s'}
P_\mu(s, s') v(s')$ on a finite state space. -/
def bellmanMRP [Fintype S] (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  rμ s + γ * ∑ s' : S, Pμ s s' * v s'

/-- Definitional unfolding of `bellmanMRP`. -/
lemma bellmanMRP_def [Fintype S] (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (v : S → ℝ) :
    bellmanMRP Pμ rμ γ v = fun s ↦ rμ s + γ * ∑ s' : S, Pμ s s' * v s' :=
  rfl

/-- Pointwise evaluation of `bellmanMRP`. -/
@[simp, grind =]
lemma bellmanMRP_apply [Fintype S] (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (v : S → ℝ)
    (s : S) :
    bellmanMRP Pμ rμ γ v s = rμ s + γ * ∑ s' : S, Pμ s s' * v s' :=
  rfl

/-- Difference formula for `bellmanMRP` evaluated at two value vectors. -/
lemma bellmanMRP_sub [Fintype S] (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (v w : S → ℝ)
    (s : S) :
    bellmanMRP Pμ rμ γ v s - bellmanMRP Pμ rμ γ w s = γ * ∑ s' : S, Pμ s s' * (v s' - w s') := by
  simp only [bellmanMRP_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The policy value function `ProbabilityTheory.policyValue P r hγ₀ hγ₁ μ` is a fixed point of
`bellmanMRP (mrpTransition P μ) (mrpReward r μ) γ`. -/
theorem bellmanMRP_policyValue [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → A) :
    bellmanMRP (mrpTransition P μ) (mrpReward r μ) γ (policyValue P r hγ₀ hγ₁ μ) =
      policyValue P r hγ₀ hγ₁ μ := by
  ext s
  rw [bellmanMRP_apply, ← policyValue_apply_eq]

/-- Every state has strictly positive mass under the unique stationary distribution of a finite
irreducible stochastic matrix. -/
theorem stationaryDist_pos_of_isIrreducible [Fintype S] [DecidableEq S] [Nonempty S]
    {Pμ : Matrix S S ℝ} (hIrr : Pμ.IsIrreducible) (hP : IsStochasticMatrix Pμ) (s : S) :
    0 < (hIrr.isUnichain hP).stationary s := by
  rw [(hIrr.isUnichain hP).stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ (hIrr.isUnichain hP)]
  trivial

end InducedMRP

/-! ### Part 2: Linear Function Approximation and Feature Covariance -/

section LinearApprox

variable {S : Type*} {m : ℕ}

/-- The $s$-th row of the feature matrix $\Phi \in \mathbb{R}^{S \times m}$, viewed as a vector in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def featureRow (Φ : Matrix S (Fin m) ℝ) (s : S) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ Φ s j)

/-- Definitional unfolding of `featureRow`. -/
lemma featureRow_def (Φ : Matrix S (Fin m) ℝ) (s : S) :
    featureRow Φ s = WithLp.toLp 2 (fun j : Fin m ↦ Φ s j) :=
  rfl

/-- Coordinate evaluation of `featureRow`. -/
@[simp, grind =]
lemma featureRow_apply (Φ : Matrix S (Fin m) ℝ) (s : S) (j : Fin m) :
    featureRow Φ s j = Φ s j :=
  rfl

/-- Squared Euclidean norm of `featureRow Φ s` equals the sum of squared entries in row $s$. -/
lemma featureRow_norm_sq_eq (Φ : Matrix S (Fin m) ℝ) (s : S) :
    ‖featureRow Φ s‖ ^ 2 = ∑ j : Fin m, Φ s j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [featureRow_apply]

/-- Normalization condition on the feature matrix: every row vector has Euclidean norm at most $1$.
-/
def IsNormalizedFeatures (Φ : Matrix S (Fin m) ℝ) : Prop :=
  ∀ s : S, ‖featureRow Φ s‖ ≤ 1

/-- Definitional unfolding of `IsNormalizedFeatures`. -/
lemma isNormalizedFeatures_def (Φ : Matrix S (Fin m) ℝ) :
    IsNormalizedFeatures Φ = ∀ s : S, ‖featureRow Φ s‖ ≤ 1 :=
  rfl

/-- Characterization of `IsNormalizedFeatures` via row Euclidean norms. -/
@[simp, grind =]
lemma isNormalizedFeatures_iff (Φ : Matrix S (Fin m) ℝ) :
    IsNormalizedFeatures Φ ↔ ∀ s : S, ‖featureRow Φ s‖ ≤ 1 :=
  Iff.rfl

/-- Bound on each row norm under `IsNormalizedFeatures`. -/
lemma IsNormalizedFeatures.norm_le {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (s : S) : ‖featureRow Φ s‖ ≤ 1 :=
  hΦ s

/-- Bound on each squared row norm under `IsNormalizedFeatures`. -/
lemma IsNormalizedFeatures.norm_sq_le {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (s : S) : ‖featureRow Φ s‖ ^ 2 ≤ 1 := by
  nlinarith [norm_nonneg (featureRow Φ s), hΦ.norm_le s]

/-- Equivalence between `IsNormalizedFeatures` and squared row norms bounded by $1$. -/
lemma isNormalizedFeatures_iff_norm_sq_le (Φ : Matrix S (Fin m) ℝ) :
    IsNormalizedFeatures Φ ↔ ∀ s : S, ‖featureRow Φ s‖ ^ 2 ≤ 1 := by
  refine ⟨fun h s ↦ h.norm_sq_le s, fun h s ↦ ?_⟩
  nlinarith [norm_nonneg (featureRow Φ s), h s]

/-- Full column rank assumption: the $m$ columns of $\Phi \in \mathbb{R}^{S \times m}$ are
linearly independent over $\mathbb{R}$. -/
def HasFullColumnRank (Φ : Matrix S (Fin m) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin m ↦ fun s : S ↦ Φ s j)

/-- Definitional unfolding of `HasFullColumnRank`. -/
lemma hasFullColumnRank_def (Φ : Matrix S (Fin m) ℝ) :
    HasFullColumnRank Φ = LinearIndependent ℝ (fun j : Fin m ↦ fun s : S ↦ Φ s j) :=
  rfl

/-- Characterization of `HasFullColumnRank` as linear independence of columns. -/
@[simp, grind =]
lemma hasFullColumnRank_iff (Φ : Matrix S (Fin m) ℝ) :
    HasFullColumnRank Φ ↔ LinearIndependent ℝ (fun j : Fin m ↦ fun s : S ↦ Φ s j) :=
  Iff.rfl

/-- Linear value function approximation $\hat{V}_\theta(s) = \langle \theta, \phi'_s \rangle$. -/
noncomputable def approxValue (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m))
    (s : S) : ℝ :=
  ⟪θ, featureRow Φ s⟫_ℝ

/-- Definitional unfolding of `approxValue`. -/
lemma approxValue_def (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ θ s = ⟪θ, featureRow Φ s⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `approxValue`. -/
@[simp, grind =]
lemma approxValue_apply (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ θ s = ⟪θ, featureRow Φ s⟫_ℝ :=
  rfl

/-- Coordinate-sum formula for `approxValue`. -/
lemma approxValue_eq_sum (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ θ s = ∑ j : Fin m, θ j * Φ s j := by
  rw [approxValue_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Matrix-vector product formula for `approxValue`. -/
lemma approxValue_eq_mulVec (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ θ s = (Φ *ᵥ θ.ofLp) s := by
  rw [approxValue_eq_sum, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Linearity of `approxValue` at zero. -/
lemma approxValue_zero (Φ : Matrix S (Fin m) ℝ) (s : S) :
    approxValue Φ 0 s = 0 := by
  simp [approxValue_apply]

/-- Additivity of `approxValue` in the parameter vector. -/
lemma approxValue_add (Φ : Matrix S (Fin m) ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ (θ₁ + θ₂) s = approxValue Φ θ₁ s + approxValue Φ θ₂ s := by
  simp [approxValue_apply, inner_add_left]

/-- Subtraction linearity of `approxValue` in the parameter vector. -/
lemma approxValue_sub (Φ : Matrix S (Fin m) ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ (θ₁ - θ₂) s = approxValue Φ θ₁ s - approxValue Φ θ₂ s := by
  simp [approxValue_apply, inner_sub_left]

/-- Scalar homogeneity of `approxValue` in the parameter vector. -/
lemma approxValue_smul (Φ : Matrix S (Fin m) ℝ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin m))
    (s : S) :
    approxValue Φ (c • θ) s = c * approxValue Φ θ s := by
  simp [approxValue_apply, real_inner_smul_left]

/-- Negation linearity of `approxValue` in the parameter vector. -/
lemma approxValue_neg (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) (s : S) :
    approxValue Φ (-θ) s = -approxValue Φ θ s := by
  simp [approxValue_apply]

/-- If $\Phi$ has full column rank, then every nonzero parameter vector $\theta$ has a nonzero
inner product with some feature row. -/
lemma HasFullColumnRank.exists_inner_featureRow_ne_zero {Φ : Matrix S (Fin m) ℝ}
    (hΦ : HasFullColumnRank Φ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ≠ 0) :
    ∃ s : S, ⟪θ, featureRow Φ s⟫_ℝ ≠ 0 := by
  by_contra! hzero
  have hlin := Fintype.linearIndependent_iff.mp hΦ θ.ofLp
  have hsum : (∑ j : Fin m, θ.ofLp j • fun s : S ↦ Φ s j) = 0 := by
    ext s
    simpa [← approxValue_apply, approxValue_eq_sum, mul_comm] using hzero s
  have hcoord := hlin hsum
  apply hθ
  ext j
  exact hcoord j

/-- Full column rank implies injectivity of left multiplication by $\Phi$. -/
lemma HasFullColumnRank.mulVec_injective {Φ : Matrix S (Fin m) ℝ} (hΦ : HasFullColumnRank Φ) :
    Function.Injective Φ.mulVec := by
  intro x y hxy
  by_contra hne
  have hv : WithLp.toLp 2 (x - y) ≠ 0 :=
    fun h ↦ hne (funext fun j ↦ sub_eq_zero.mp (congrArg (fun v ↦ v j) h))
  obtain ⟨s, hs⟩ := hΦ.exists_inner_featureRow_ne_zero hv
  apply hs
  rw [← approxValue_apply, approxValue_eq_mulVec]
  change (Φ *ᵥ (x - y)) s = 0
  rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply]

/-- Weighted feature covariance matrix $\Sigma = \Phi^\top \mathbf{D} \Phi \in \mathbb{R}^{m
\times m}$, where $\mathbf{D} = \mathrm{diag}(\pi)$. -/
def weightedCov [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (π : S → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Φᵀ * Matrix.diagonal π * Φ

/-- Definitional unfolding of `weightedCov`. -/
lemma weightedCov_def [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (π : S → ℝ) :
    weightedCov Φ π = Φᵀ * Matrix.diagonal π * Φ :=
  rfl

/-- Entrywise evaluation of `weightedCov`. -/
@[simp, grind =]
lemma weightedCov_apply [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (π : S → ℝ)
    (i j : Fin m) :
    weightedCov Φ π i j = ∑ s : S, π s * Φ s i * Φ s j := by
  rw [weightedCov_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply]
  ring

/-- The weighted covariance matrix `weightedCov Φ π` is real symmetric (Hermitian). -/
lemma isHermitian_weightedCov [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ)
    (π : S → ℝ) :
    (weightedCov Φ π).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, weightedCov_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Rayleigh quotient identity for `weightedCov Φ π`: $v^\top \Sigma v = \sum_s \pi(s) \langle v,
\phi'_s \rangle^2$. -/
theorem rayleigh_weightedCov_eq [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (π : S → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    star v.ofLp ⬝ᵥ (weightedCov Φ π *ᵥ v.ofLp) = ∑ s : S, π s * ⟪v, featureRow Φ s⟫_ℝ ^ 2 := by
  calc
    star v.ofLp ⬝ᵥ (weightedCov Φ π *ᵥ v.ofLp)
        = (v.ofLp ᵥ* Φᵀ) ⬝ᵥ (Matrix.diagonal π *ᵥ (Φ *ᵥ v.ofLp)) := by
          rw [star_trivial, weightedCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = ∑ s : S, (Φ *ᵥ v.ofLp) s * (π s * (Φ *ᵥ v.ofLp) s) := by
          rw [Matrix.vecMul_transpose, dotProduct]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mulVec_diagonal]
    _ = ∑ s : S, π s * ⟪v, featureRow Φ s⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← approxValue_eq_mulVec, approxValue_apply]
          ring

/-- Under nonnegative state weights, `weightedCov Φ π` is positive semidefinite. -/
theorem posSemidef_weightedCov [Fintype S] [DecidableEq S] {Φ : Matrix S (Fin m) ℝ} {π : S → ℝ}
    (hπ : ∀ s : S, 0 ≤ π s) : (weightedCov Φ π).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightedCov Φ π) fun x ↦ ?_
  rw [show star x ⬝ᵥ (weightedCov Φ π *ᵥ x) =
      star (WithLp.toLp 2 x).ofLp ⬝ᵥ (weightedCov Φ π *ᵥ (WithLp.toLp 2 x).ofLp) by rfl]
  rw [rayleigh_weightedCov_eq]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (sq_nonneg _)

/-- Under full column rank and strictly positive weights, `weightedCov Φ π` is positive definite.
-/
theorem posDef_weightedCov [Fintype S] [DecidableEq S] {Φ : Matrix S (Fin m) ℝ} {π : S → ℝ}
    (hΦ : HasFullColumnRank Φ) (hπ : ∀ s : S, 0 < π s) :
    (weightedCov Φ π).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_weightedCov Φ π) fun x hx ↦ ?_
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (by ext j; exact congrArg (fun v ↦ v j) h)
  rw [show star x ⬝ᵥ (weightedCov Φ π *ᵥ x) =
      star (WithLp.toLp 2 x).ofLp ⬝ᵥ (weightedCov Φ π *ᵥ (WithLp.toLp 2 x).ofLp) by rfl]
  rw [rayleigh_weightedCov_eq]
  obtain ⟨s₀, hs₀⟩ := hΦ.exists_inner_featureRow_ne_zero hx'
  refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (hπ s).le (sq_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hπ s₀) (sq_pos_of_ne_zero hs₀)⟩

/-- Minimum eigenvalue $\omega = \lambda_{\min}(\Phi^\top \mathbf{D} \Phi)$ of the weighted
feature covariance matrix. -/
noncomputable def covMinEig [Fintype S] [DecidableEq S] [NeZero m] (Φ : Matrix S (Fin m) ℝ)
    (π : S → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isHermitian_weightedCov Φ π).eigenvalues

/-- Definitional unfolding of `covMinEig`. -/
lemma covMinEig_def [Fintype S] [DecidableEq S] [NeZero m] (Φ : Matrix S (Fin m) ℝ)
    (π : S → ℝ) :
    covMinEig Φ π =
      Finset.univ.inf' Finset.univ_nonempty (isHermitian_weightedCov Φ π).eigenvalues :=
  rfl

/-- Every eigenvalue of `weightedCov Φ π` is bounded below by `covMinEig Φ π`. -/
lemma covMinEig_le_eigenvalues [Fintype S] [DecidableEq S] [NeZero m] (Φ : Matrix S (Fin m) ℝ)
    (π : S → ℝ) (i : Fin m) :
    covMinEig Φ π ≤ (isHermitian_weightedCov Φ π).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Under nonnegative state weights, `covMinEig Φ π` is nonnegative. -/
theorem covMinEig_nonneg [Fintype S] [DecidableEq S] [NeZero m] {Φ : Matrix S (Fin m) ℝ}
    {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s) :
    0 ≤ covMinEig Φ π := by
  rw [covMinEig_def, Finset.le_inf'_iff]
  intro i _
  exact (posSemidef_weightedCov hπ).eigenvalues_nonneg i

/-- Under full column rank and strictly positive weights, `covMinEig Φ π` is strictly positive. -/
theorem covMinEig_pos [Fintype S] [DecidableEq S] [NeZero m] {Φ : Matrix S (Fin m) ℝ}
    {π : S → ℝ} (hΦ : HasFullColumnRank Φ) (hπ : ∀ s : S, 0 < π s) :
    0 < covMinEig Φ π := by
  rw [covMinEig_def, Finset.lt_inf'_iff]
  intro i _
  exact (posDef_weightedCov hΦ hπ).eigenvalues_pos i

private lemma norm_sq_eq_sum_repr_sq {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (hA.eigenvectorBasis.repr v i) ^ 2 := by
  have hparseval := hA.eigenvectorBasis.sum_sq_norm_inner_right v
  simp_rw [← hA.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
  exact hparseval.symm

private lemma rayleigh_eq_sum_eigenvalues {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin m)) :
    star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) =
      ∑ i : Fin m, hA.eigenvalues i * (hA.eigenvectorBasis.repr v i) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hv_sum : v.ofLp = ∑ i : Fin m, b.repr v i • (⇑(b i) : Fin m → ℝ) := by
    ext k
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x k) (b.sum_repr v).symm
  have hAv_sum :
      A *ᵥ v.ofLp = ∑ i : Fin m, (b.repr v i * hA.eigenvalues i) • (⇑(b i) : Fin m → ℝ) := by
    conv_lhs => rw [hv_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
  have hAv :
      WithLp.toLp 2 (A *ᵥ v.ofLp) = ∑ i : Fin m, (b.repr v i * hA.eigenvalues i) • b i := by
    ext k
    simp [hAv_sum]
  have hinner :
      ⟪∑ i : Fin m, b.repr v i • b i,
          ∑ i : Fin m, (b.repr v i * hA.eigenvalues i) • b i⟫_ℝ =
        star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [b.sum_repr v, ← hAv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← hinner]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [b.orthonormal.1 i]; ring
  · intro j _ hji; simp [b.orthonormal.2 hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Rayleigh-quotient lower bound: $\lambda_{\min}(\Sigma) \|v\|^2 \le v^\top \Sigma v$. -/
theorem covMinEig_mul_norm_sq_le [Fintype S] [DecidableEq S] [NeZero m] (Φ : Matrix S (Fin m) ℝ)
    (π : S → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    covMinEig Φ π * ‖v‖ ^ 2 ≤ star v.ofLp ⬝ᵥ (weightedCov Φ π *ᵥ v.ofLp) := by
  let hA := isHermitian_weightedCov Φ π
  rw [norm_sq_eq_sum_repr_sq hA v, rayleigh_eq_sum_eigenvalues hA v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (covMinEig_le_eigenvalues Φ π i) (sq_nonneg _)

/-- Weighted squared-approximation lower bound: $\lambda_{\min}(\Sigma) \|v\|^2 \le \sum_s \pi(s)
\hat{V}_v(s)^2$. -/
theorem covMinEig_mul_norm_sq_le_sum [Fintype S] [DecidableEq S] [NeZero m]
    (Φ : Matrix S (Fin m) ℝ) (π : S → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    covMinEig Φ π * ‖v‖ ^ 2 ≤ ∑ s : S, π s * approxValue Φ v s ^ 2 := by
  simpa only [rayleigh_weightedCov_eq, approxValue_apply] using covMinEig_mul_norm_sq_le Φ π v

/-- Trace bound on the minimum covariance eigenvalue: $m \cdot \lambda_{\min}(\Sigma) \le 1$ when
$\pi$ is a probability distribution and the feature rows are normalized. -/
theorem mul_covMinEig_le_one [Fintype S] [DecidableEq S] [NeZero m] {Φ : Matrix S (Fin m) ℝ}
    {π : S → ℝ} (hπ : IsProbDist π) (hΦ : IsNormalizedFeatures Φ) :
    (m : ℝ) * covMinEig Φ π ≤ 1 := by
  have hm : (m : ℝ) * covMinEig Φ π ≤ (weightedCov Φ π).trace := by
    rw [(isHermitian_weightedCov Φ π).trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    calc
      (m : ℝ) * covMinEig Φ π = ∑ _ : Fin m, covMinEig Φ π := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (isHermitian_weightedCov Φ π).eigenvalues i :=
        Finset.sum_le_sum fun i _ ↦ covMinEig_le_eigenvalues Φ π i
  have htr : (weightedCov Φ π).trace ≤ 1 := by
    calc
      (weightedCov Φ π).trace = ∑ i : Fin m, ∑ s : S, π s * Φ s i * Φ s i := by
        simp [Matrix.trace, weightedCov_apply]
      _ = ∑ s : S, π s * ∑ i : Fin m, Φ s i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ s : S, π s * ‖featureRow Φ s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ by rw [featureRow_norm_sq_eq]
      _ ≤ ∑ s : S, π s * 1 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hΦ.norm_sq_le s) (hπ.nonneg s)
      _ = 1 := by simp [hπ.sum_eq_one]
  exact hm.trans htr

/-- Under normalized features and a probability distribution $\pi$, `covMinEig Φ π ≤ 1`. -/
theorem covMinEig_le_one [Fintype S] [DecidableEq S] [NeZero m] {Φ : Matrix S (Fin m) ℝ}
    {π : S → ℝ} (hπ : IsProbDist π) (hΦ : IsNormalizedFeatures Φ) :
    covMinEig Φ π ≤ 1 := by
  have hpos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hnn : 0 ≤ covMinEig Φ π := covMinEig_nonneg hπ.nonneg
  calc
    covMinEig Φ π = 1 * covMinEig Φ π := (one_mul _).symm
    _ ≤ (m : ℝ) * covMinEig Φ π := mul_le_mul_of_nonneg_right hpos hnn
    _ ≤ 1 := mul_covMinEig_le_one hπ hΦ

end LinearApprox

/-! ### Part 3: TD Update Directions, Projected Bellman Fixed Point, Coercivity, and Bounds -/

section TDOperators

variable {S : Type*} {m : ℕ}

/-- Local $\mathrm{TD}(0)$ update direction $\mathbf{g}(\theta, o) = (r + \gamma \langle \theta,
\phi'_{s'} \rangle - \langle \theta, \phi'_s \rangle) \phi'_s$ for an observation $o = (s, r, s')$.
-/
noncomputable def tdDir (Φ : Matrix S (Fin m) ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin m))
    (o : S × ℝ × S) : EuclideanSpace ℝ (Fin m) :=
  (o.2.1 + γ * ⟪θ, featureRow Φ o.2.2⟫_ℝ - ⟪θ, featureRow Φ o.1⟫_ℝ) • featureRow Φ o.1

/-- Definitional unfolding of `tdDir`. -/
lemma tdDir_def (Φ : Matrix S (Fin m) ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin m))
    (o : S × ℝ × S) :
    tdDir Φ γ θ o =
      (o.2.1 + γ * ⟪θ, featureRow Φ o.2.2⟫_ℝ - ⟪θ, featureRow Φ o.1⟫_ℝ) • featureRow Φ o.1 :=
  rfl

/-- Coordinatewise evaluation of `tdDir`. -/
@[simp, grind =]
lemma tdDir_apply (Φ : Matrix S (Fin m) ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin m))
    (o : S × ℝ × S) (j : Fin m) :
    tdDir Φ γ θ o j =
      (o.2.1 + γ * ⟪θ, featureRow Φ o.2.2⟫_ℝ - ⟪θ, featureRow Φ o.1⟫_ℝ) * Φ o.1 j :=
  rfl

/-- Difference formula for `tdDir` at two parameter vectors. -/
lemma tdDir_sub (Φ : Matrix S (Fin m) ℝ) (γ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m))
    (o : S × ℝ × S) :
    tdDir Φ γ θ₁ o - tdDir Φ γ θ₂ o =
      (γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ - ⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ) •
        featureRow Φ o.1 := by
  rw [tdDir_def, tdDir_def, ← sub_smul]
  congr 1
  simp only [inner_sub_left]
  ring

/-- Steady-state expected $\mathrm{TD}(0)$ update direction
$\bar{\mathbf{g}}(\theta) = \sum_{s \in S} \pi(s) \sum_{s' \in S} P_\mu(s, s')\,
\mathbf{g}(\theta, (s, r_\mu(s), s'))$. -/
noncomputable def steadyTDDir [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ s : S, π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')

/-- Definitional unfolding of `steadyTDDir`. -/
lemma steadyTDDir_def [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ) (rμ : S → ℝ)
    (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    steadyTDDir Φ Pμ rμ γ π θ =
      ∑ s : S, π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s') :=
  rfl

/-- Coordinatewise evaluation of `steadyTDDir`. -/
@[simp, grind =]
lemma steadyTDDir_apply [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ) (rμ : S → ℝ)
    (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    steadyTDDir Φ Pμ rμ γ π θ j =
      ∑ s : S, π s * ∑ s' : S, Pμ s s' * tdDir Φ γ θ (s, rμ s, s') j := by
  rw [steadyTDDir_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Representation of `steadyTDDir` via the policy Bellman residual
$\mathcal{T}_\mu \hat{V}_\theta - \hat{V}_\theta$ when $P_\mu$ has unit row sums. -/
theorem steadyTDDir_eq_sum_bellmanMRP [Fintype S] (Φ : Matrix S (Fin m) ℝ) {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    steadyTDDir Φ Pμ rμ γ π θ =
      ∑ s : S,
        (π s * (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s)) • featureRow Φ s := by
  rw [steadyTDDir_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinner :
      ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s') =
        (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s) • featureRow Φ s := by
    simp only [tdDir_def, smul_smul, ← Finset.sum_smul]
    congr 1
    have hsplit : ∀ s' : S,
        Pμ s s' * (rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ) =
          Pμ s s' * rμ s + γ * (Pμ s s' * ⟪θ, featureRow Φ s'⟫_ℝ) -
            Pμ s s' * ⟪θ, featureRow Φ s⟫_ℝ := fun s' ↦ by ring
    calc
      ∑ s' : S, Pμ s s' * (rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ)
          = (∑ s' : S, Pμ s s') * rμ s +
              γ * ∑ s' : S, Pμ s s' * ⟪θ, featureRow Φ s'⟫_ℝ -
              (∑ s' : S, Pμ s s') * ⟪θ, featureRow Φ s⟫_ℝ := by
            simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum]
      _ = rμ s + γ * ∑ s' : S, Pμ s s' * approxValue Φ θ s' - approxValue Φ θ s := by
            rw [hP.row_sum s, one_mul, one_mul]
            rfl
      _ = bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s := rfl
  rw [hinner, smul_smul]

/-- Inner product of any test parameter vector $\theta'$ with `steadyTDDir` equals the
$\pi$-weighted pairing against the Bellman residual. -/
theorem inner_steadyTDDir_eq [Fintype S] (Φ : Matrix S (Fin m) ℝ) {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (θ' θ : EuclideanSpace ℝ (Fin m)) :
    ⟪θ', steadyTDDir Φ Pμ rμ γ π θ⟫_ℝ =
      ∑ s : S, π s * approxValue Φ θ' s *
        (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s) := by
  rw [steadyTDDir_eq_sum_bellmanMRP Φ hP rμ γ π θ, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_right, ← approxValue_apply]
  ring

/-- Subspace of $S \to \mathbb{R}$ spanned by the columns of the feature matrix $\Phi$. -/
def featureSubspace (Φ : Matrix S (Fin m) ℝ) : Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin m ↦ fun s : S ↦ Φ s j)

/-- Definitional unfolding of `featureSubspace`. -/
lemma featureSubspace_def (Φ : Matrix S (Fin m) ℝ) :
    featureSubspace Φ = Submodule.span ℝ (Set.range fun j : Fin m ↦ fun s : S ↦ Φ s j) :=
  rfl

/-- A function $v : S \to \mathbb{R}$ belongs to `featureSubspace Φ` iff $v = \hat{V}_\theta$ for
some parameter vector $\theta$. -/
theorem mem_featureSubspace_iff (Φ : Matrix S (Fin m) ℝ) (v : S → ℝ) :
    v ∈ featureSubspace Φ ↔ ∃ θ : EuclideanSpace ℝ (Fin m), approxValue Φ θ = v := by
  constructor
  · intro hv
    rw [featureSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    refine ⟨WithLp.toLp 2 c, funext fun s ↦ ?_⟩
    rw [approxValue_eq_sum]
    simpa [smul_eq_mul, mul_comm] using congrFun hc s
  · rintro ⟨θ, rfl⟩
    rw [featureSubspace_def, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨θ.ofLp, funext fun s ↦ ?_⟩
    rw [approxValue_eq_sum]
    simp [smul_eq_mul, mul_comm]

/-- Every linear approximation `approxValue Φ θ` belongs to `featureSubspace Φ`. -/
lemma approxValue_mem_featureSubspace (Φ : Matrix S (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    approxValue Φ θ ∈ featureSubspace Φ :=
  (mem_featureSubspace_iff Φ _).mpr ⟨θ, rfl⟩

/-- Galerkin orthogonality characterization of a projected Bellman fixed point: for every test
parameter $\theta'$, the $\pi$-weighted residual $\mathcal{T}_\mu \hat{V}_\theta - \hat{V}_\theta$
is orthogonal to $\hat{V}_{\theta'}$. -/
def IsProjectedBellmanFixedPoint [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ θ' : EuclideanSpace ℝ (Fin m),
    ∑ s : S, π s * approxValue Φ θ' s *
      (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s) = 0

/-- Definitional unfolding of `IsProjectedBellmanFixedPoint`. -/
lemma isProjectedBellmanFixedPoint_def [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    IsProjectedBellmanFixedPoint Φ Pμ rμ γ π θ =
      (∀ θ' : EuclideanSpace ℝ (Fin m),
        ∑ s : S, π s * approxValue Φ θ' s *
          (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s) = 0) :=
  rfl

/-- Characterization of `IsProjectedBellmanFixedPoint`. -/
@[simp, grind =]
lemma isProjectedBellmanFixedPoint_iff [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    IsProjectedBellmanFixedPoint Φ Pμ rμ γ π θ ↔
      ∀ θ' : EuclideanSpace ℝ (Fin m),
        ∑ s : S, π s * approxValue Φ θ' s *
          (bellmanMRP Pμ rμ γ (approxValue Φ θ) s - approxValue Φ θ s) = 0 :=
  Iff.rfl

/-- `θ` is a projected Bellman fixed point if and only if `steadyTDDir Φ Pμ rμ γ π θ = 0`. -/
theorem isProjectedBellmanFixedPoint_iff_steadyTDDir_eq_zero [Fintype S]
    (Φ : Matrix S (Fin m) ℝ) {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ)
    (γ : ℝ) (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    IsProjectedBellmanFixedPoint Φ Pμ rμ γ π θ ↔ steadyTDDir Φ Pμ rμ γ π θ = 0 := by
  rw [isProjectedBellmanFixedPoint_iff]
  simp_rw [← inner_steadyTDDir_eq Φ hP rμ γ π _ θ]
  refine ⟨fun h ↦ ?_, fun h θ' ↦ by rw [h, inner_zero_right]⟩
  exact inner_self_eq_zero.mp (h (steadyTDDir Φ Pμ rμ γ π θ))

/-- Every subspace of a finite-dimensional real inner product space admits an orthogonal
projection. -/
lemma hasOrthogonalProjection_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) : K.HasOrthogonalProjection := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  infer_instance

/-- Orthogonal projection onto `featureSubspace Φ` in `S → ℝ` equipped with the
`Matrix.diagonal π`-weighted inner product (`Matrix.toInnerProductSpace`). -/
noncomputable def weightedStarProjection [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ)
    {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (v : S → ℝ) : S → ℝ :=
  let hD := Matrix.posDef_diagonal_iff.mpr hπ
  let instN := (Matrix.diagonal π).toNormedAddCommGroup hD
  let instI := (Matrix.diagonal π).toInnerProductSpace hD.posSemidef
  let instProj := @hasOrthogonalProjection_of_finiteDimensional (S → ℝ) instN instI _
    (featureSubspace Φ)
  @Submodule.starProjection ℝ (S → ℝ) _ instN instI (featureSubspace Φ) instProj v

/-- Definitional unfolding of `weightedStarProjection` via `Submodule.starProjection` and
`Matrix.toInnerProductSpace`. -/
lemma weightedStarProjection_def [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ)
    {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (v : S → ℝ) :
    weightedStarProjection Φ hπ v =
      (let hD := Matrix.posDef_diagonal_iff.mpr hπ
      let instN := (Matrix.diagonal π).toNormedAddCommGroup hD
      let instI := (Matrix.diagonal π).toInnerProductSpace hD.posSemidef
      let instProj := @hasOrthogonalProjection_of_finiteDimensional (S → ℝ) instN instI _
        (featureSubspace Φ)
      @Submodule.starProjection ℝ (S → ℝ) _ instN instI (featureSubspace Φ) instProj v) :=
  rfl

/-- Connection to the $\mathbf{D}$-weighted orthogonal projection (`Submodule.starProjection` in
`Matrix.toInnerProductSpace` for `Matrix.diagonal π`): `IsProjectedBellmanFixedPoint` holds if
and only if $\Pi_{\mathbf{D}} \mathcal{T}_\mu (\hat{V}_\theta) = \hat{V}_\theta$. -/
theorem isProjectedBellmanFixedPoint_iff_starProjection [Fintype S] [DecidableEq S]
    (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) {π : S → ℝ}
    (hπ : ∀ s : S, 0 < π s) (θ : EuclideanSpace ℝ (Fin m)) :
    IsProjectedBellmanFixedPoint Φ Pμ rμ γ π θ ↔
      weightedStarProjection Φ hπ (bellmanMRP Pμ rμ γ (approxValue Φ θ)) =
        approxValue Φ θ := by
  let hD := Matrix.posDef_diagonal_iff.mpr hπ
  let instN := (Matrix.diagonal π).toNormedAddCommGroup hD
  let instI := (Matrix.diagonal π).toInnerProductSpace hD.posSemidef
  let instProj := @hasOrthogonalProjection_of_finiteDimensional (S → ℝ) instN instI _
    (featureSubspace Φ)
  have hinner (u w : S → ℝ) :
      @inner ℝ (S → ℝ) instI.toInner u w = ∑ s : S, π s * w s * u s := by
    change (Matrix.diagonal π *ᵥ w) ⬝ᵥ star u = ∑ s : S, π s * w s * u s
    rw [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_diagonal]
  rw [weightedStarProjection_def]
  constructor
  · intro h
    refine @Submodule.eq_starProjection_of_mem_of_inner_eq_zero ℝ (S → ℝ) _ instN instI
      (featureSubspace Φ) instProj _ _ (approxValue_mem_featureSubspace Φ θ) fun w hw ↦ ?_
    obtain ⟨θ', rfl⟩ := (mem_featureSubspace_iff Φ w).mp hw
    rw [hinner]
    simpa only [Pi.sub_apply] using h θ'
  · intro h θ'
    have horth := @Submodule.starProjection_inner_eq_zero ℝ (S → ℝ) _ instN instI
      (featureSubspace Φ) instProj (bellmanMRP Pμ rμ γ (approxValue Φ θ))
      (approxValue Φ θ') (approxValue_mem_featureSubspace Φ θ')
    change @inner ℝ (S → ℝ) instI.toInner
        (bellmanMRP Pμ rμ γ (approxValue Φ θ) -
          @Submodule.starProjection ℝ (S → ℝ) _ instN instI (featureSubspace Φ) instProj
            (bellmanMRP Pμ rμ γ (approxValue Φ θ)))
        (approxValue Φ θ') = 0 at horth
    rw [h, hinner] at horth
    simpa only [Pi.sub_apply] using horth

/-- Equivalence between `steadyTDDir Φ Pμ rμ γ π θ = 0` and the $\mathbf{D}$-weighted
projected Bellman fixed-point equation $\Pi_{\mathbf{D}} \mathcal{T}_\mu (\hat{V}_\theta) =
\hat{V}_\theta$. -/
theorem steadyTDDir_eq_zero_iff_starProjection [Fintype S] [DecidableEq S]
    (Φ : Matrix S (Fin m) ℝ) {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ)
    (γ : ℝ) {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (θ : EuclideanSpace ℝ (Fin m)) :
    steadyTDDir Φ Pμ rμ γ π θ = 0 ↔
      weightedStarProjection Φ hπ (bellmanMRP Pμ rμ γ (approxValue Φ θ)) =
        approxValue Φ θ :=
  (isProjectedBellmanFixedPoint_iff_steadyTDDir_eq_zero Φ hP rμ γ π θ).symm.trans
    (isProjectedBellmanFixedPoint_iff_starProjection Φ Pμ rμ γ hπ θ)

private noncomputable def steadyTDLin [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (γ : ℝ) (π : S → ℝ) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := ∑ s : S, π s • ∑ s' : S, Pμ s s' •
    ((γ * ⟪v, featureRow Φ s'⟫_ℝ - ⟪v, featureRow Φ s⟫_ℝ) • featureRow Φ s)
  map_add' u v := by
    simp only [inner_add_left, mul_add, add_sub_add_comm, add_smul, smul_add,
      Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [real_inner_smul_left, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring

private lemma steadyTDDir_sub_steadyTDDir [Fintype S] (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) :
    steadyTDDir Φ Pμ rμ γ π θ₁ - steadyTDDir Φ Pμ rμ γ π θ₂ =
      steadyTDLin Φ Pμ γ π (θ₁ - θ₂) := by
  simp only [steadyTDDir_def, steadyTDLin, LinearMap.coe_mk, AddHom.coe_mk,
    ← Finset.sum_sub_distrib, ← smul_sub, tdDir_sub]

private lemma neg_inner_steadyTDLin_ge [Fintype S] (Φ : Matrix S (Fin m) ℝ) {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hStat : IsStationaryMeasure Pμ π) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (1 - γ) * ∑ s : S, π s * approxValue Φ v s ^ 2 ≤ -⟪v, steadyTDLin Φ Pμ γ π v⟫_ℝ := by
  have hinner : -⟪v, steadyTDLin Φ Pμ γ π v⟫_ℝ =
      ∑ s : S, π s * approxValue Φ v s ^ 2 -
        γ * ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' := by
    simp only [steadyTDLin, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
    simp only [← approxValue_apply]
    have hrewrite :
        ∑ s : S, π s * ∑ s' : S, Pμ s s' *
          ((γ * approxValue Φ v s' - approxValue Φ v s) * approxValue Φ v s) =
          γ * ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' -
            ∑ s : S, π s * approxValue Φ v s ^ 2 := by
      calc
        ∑ s : S, π s * ∑ s' : S, Pμ s s' *
            ((γ * approxValue Φ v s' - approxValue Φ v s) * approxValue Φ v s)
            = ∑ s : S, (γ * ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' -
                π s * (∑ s' : S, Pμ s s') * approxValue Φ v s ^ 2) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              have hsplit : ∀ s' : S,
                  π s * (Pμ s s' *
                    ((γ * approxValue Φ v s' - approxValue Φ v s) * approxValue Φ v s)) =
                  γ * (π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s') -
                    Pμ s s' * (π s * approxValue Φ v s ^ 2) := fun s' ↦ by ring
              simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
              ring
        _ = γ * ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' -
              ∑ s : S, π s * approxValue Φ v s ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ by rw [hP.row_sum s, mul_one]
    rw [hrewrite]
    ring
  have hcross :
      ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' ≤
        ∑ s : S, π s * approxValue Φ v s ^ 2 := by
    have hpt : ∀ s s' : S,
        π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s' ≤
          (1 / 2 : ℝ) * (π s * Pμ s s' * approxValue Φ v s ^ 2 +
            π s * Pμ s s' * approxValue Φ v s' ^ 2) := by
      intro s s'
      have hw : 0 ≤ π s * Pμ s s' := mul_nonneg (hπ s) (hP.nonneg s s')
      nlinarith [sq_nonneg (approxValue Φ v s - approxValue Φ v s'), hw]
    have hsum1 :
        ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s ^ 2 =
          ∑ s : S, π s * approxValue Φ v s ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc
        ∑ s' : S, π s * Pμ s s' * approxValue Φ v s ^ 2
            = (π s * approxValue Φ v s ^ 2) * ∑ s' : S, Pμ s s' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = π s * approxValue Φ v s ^ 2 := by rw [hP.row_sum s, mul_one]
    have hsum2 :
        ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s' ^ 2 =
          ∑ s' : S, π s' * approxValue Φ v s' ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      calc
        ∑ s : S, π s * Pμ s s' * approxValue Φ v s' ^ 2
            = (∑ s : S, π s * Pμ s s') * approxValue Φ v s' ^ 2 := by rw [Finset.sum_mul]
        _ = π s' * approxValue Φ v s' ^ 2 := by
            have hs' : ∑ s : S, π s * Pμ s s' = π s' := by
              simpa [Matrix.vecMul, dotProduct] using congrFun hStat s'
            rw [hs']
    calc
      ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s * approxValue Φ v s'
          ≤ ∑ s : S, ∑ s' : S, (1 / 2 : ℝ) *
              (π s * Pμ s s' * approxValue Φ v s ^ 2 +
                π s * Pμ s s' * approxValue Φ v s' ^ 2) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ hpt s s'
      _ = (1 / 2 : ℝ) * (∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s ^ 2 +
            ∑ s : S, ∑ s' : S, π s * Pμ s s' * approxValue Φ v s' ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ s : S, π s * approxValue Φ v s ^ 2 := by rw [hsum1, hsum2]; ring
  rw [hinner]
  nlinarith [mul_le_mul_of_nonneg_left hcross hγ₀]

/-- Negative-coercivity bound for the steady-state $\mathrm{TD}(0)$ operator around any root
$\theta^*$: $\omega (1 - \gamma) \|\theta^* - \theta\|^2 \le \langle \theta^* - \theta,
\bar{\mathbf{g}}(\theta) \rangle$. -/
theorem inner_sub_steadyTDDir_ge [Fintype S] [DecidableEq S] [NeZero m]
    {Φ : Matrix S (Fin m) ℝ} {Pμ : Matrix S S ℝ} {rμ : S → ℝ} {γ : ℝ} {π : S → ℝ}
    {θStar θ : EuclideanSpace ℝ (Fin m)} (hP : IsStochasticMatrix Pμ)
    (hπ : ∀ s : S, 0 ≤ π s) (hStat : IsStationaryMeasure Pμ π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) :
    covMinEig Φ π * (1 - γ) * ‖θStar - θ‖ ^ 2 ≤
      ⟪θStar - θ, steadyTDDir Φ Pμ rμ γ π θ⟫_ℝ := by
  have h1 : covMinEig Φ π * (1 - γ) * ‖θStar - θ‖ ^ 2 ≤
      (1 - γ) * ∑ s : S, π s * approxValue Φ (θStar - θ) s ^ 2 := by
    calc
      covMinEig Φ π * (1 - γ) * ‖θStar - θ‖ ^ 2
          = (1 - γ) * (covMinEig Φ π * ‖θStar - θ‖ ^ 2) := by ring
      _ ≤ (1 - γ) * ∑ s : S, π s * approxValue Φ (θStar - θ) s ^ 2 :=
        mul_le_mul_of_nonneg_left (covMinEig_mul_norm_sq_le_sum Φ π (θStar - θ))
          (sub_nonneg.mpr hγ₁)
  have h2 := neg_inner_steadyTDLin_ge Φ hP hπ hStat hγ₀ (θStar - θ)
  have h3 : -⟪θStar - θ, steadyTDLin Φ Pμ γ π (θStar - θ)⟫_ℝ =
      ⟪θStar - θ, steadyTDDir Φ Pμ rμ γ π θ⟫_ℝ := by
    rw [← steadyTDDir_sub_steadyTDDir Φ Pμ rμ γ π θStar θ, hθStar, zero_sub, inner_neg_right,
      neg_neg]
  linarith

/-- Existence and uniqueness of a parameter vector $\theta^*$ satisfying
$\bar{\mathbf{g}}(\theta^*) = 0$ when $\Phi$ has full column rank, $\pi$ is stationary with
strictly positive entries, and $0 \le \gamma < 1$. -/
theorem existsUnique_steadyTDDir_eq_zero [Fintype S] {Φ : Matrix S (Fin m) ℝ}
    {Pμ : Matrix S S ℝ} (rμ : S → ℝ) {γ : ℝ} {π : S → ℝ} (hΦ : HasFullColumnRank Φ)
    (hP : IsStochasticMatrix Pμ) (hStat : IsStationaryMeasure Pμ π) (hπ : ∀ s : S, 0 < π s)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃! θ : EuclideanSpace ℝ (Fin m), steadyTDDir Φ Pμ rμ γ π θ = 0 := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, ?_, fun θ _ ↦ Subsingleton.elim θ 0⟩
    exact Subsingleton.elim _ _
  · classical
    have : NeZero m := ⟨hm⟩
    have hInj : Function.Injective (steadyTDLin Φ Pμ γ π) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hω : 0 < covMinEig Φ π := covMinEig_pos hΦ hπ
      have hcoer := neg_inner_steadyTDLin_ge Φ hP (fun s ↦ (hπ s).le) hStat hγ₀ v
      have hmin : covMinEig Φ π * (1 - γ) * ‖v‖ ^ 2 ≤
          (1 - γ) * ∑ s : S, π s * approxValue Φ v s ^ 2 := by
        calc
          covMinEig Φ π * (1 - γ) * ‖v‖ ^ 2 = (1 - γ) * (covMinEig Φ π * ‖v‖ ^ 2) := by ring
          _ ≤ (1 - γ) * ∑ s : S, π s * approxValue Φ v s ^ 2 :=
            mul_le_mul_of_nonneg_left (covMinEig_mul_norm_sq_le_sum Φ π v)
              (sub_pos.mpr hγ₁).le
      have hle : covMinEig Φ π * (1 - γ) * ‖v‖ ^ 2 ≤ 0 := by
        have hzero : -⟪v, steadyTDLin Φ Pμ γ π v⟫_ℝ = 0 := by simp [hv]
        linarith
      have hpos : 0 < covMinEig Φ π * (1 - γ) := mul_pos hω (sub_pos.mpr hγ₁)
      have hnorm : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
      have hnorm0 : ‖v‖ = 0 := by
        nlinarith [norm_nonneg v]
      exact norm_eq_zero.mp hnorm0
    have hSurj : Function.Surjective (steadyTDLin Φ Pμ γ π) :=
      LinearMap.injective_iff_surjective.mp hInj
    obtain ⟨θStar, hθStar⟩ := hSurj (-steadyTDDir Φ Pμ rμ γ π 0)
    have hzero : steadyTDDir Φ Pμ rμ γ π θStar = 0 := by
      have hdiff := steadyTDDir_sub_steadyTDDir Φ Pμ rμ γ π θStar 0
      rw [sub_zero] at hdiff
      rw [← hdiff] at hθStar
      calc
        steadyTDDir Φ Pμ rμ γ π θStar
            = (steadyTDDir Φ Pμ rμ γ π θStar - steadyTDDir Φ Pμ rμ γ π 0) +
                steadyTDDir Φ Pμ rμ γ π 0 := (sub_add_cancel _ _).symm
        _ = -steadyTDDir Φ Pμ rμ γ π 0 + steadyTDDir Φ Pμ rμ γ π 0 := by rw [hθStar]
        _ = 0 := neg_add_cancel _
    refine ⟨θStar, hzero, fun θ hθ ↦ ?_⟩
    apply hInj
    have h1 := steadyTDDir_sub_steadyTDDir Φ Pμ rμ γ π θ 0
    have h2 := steadyTDDir_sub_steadyTDDir Φ Pμ rμ γ π θStar 0
    rw [sub_zero, hθ] at h1
    rw [sub_zero, hzero] at h2
    exact h1.symm.trans h2

/-- Canonical projected Bellman fixed-point parameter $\theta^*$ solving
$\bar{\mathbf{g}}(\theta^*) = 0$ when a solution exists (and $0$ otherwise). -/
noncomputable def tdOptimalParam [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) : EuclideanSpace ℝ (Fin m) :=
  by classical exact if h : ∃ θ, steadyTDDir Φ Pμ rμ γ π θ = 0 then h.choose else 0

/-- Definitional unfolding of `tdOptimalParam`. -/
lemma tdOptimalParam_def [Fintype S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) :
    tdOptimalParam Φ Pμ rμ γ π =
      (by classical exact if h : ∃ θ, steadyTDDir Φ Pμ rμ γ π θ = 0 then h.choose else 0) :=
  rfl

/-- `tdOptimalParam` satisfies `steadyTDDir Φ Pμ rμ γ π (tdOptimalParam Φ Pμ rμ γ π) = 0`. -/
theorem steadyTDDir_tdOptimalParam_eq_zero [Fintype S] {Φ : Matrix S (Fin m) ℝ}
    {Pμ : Matrix S S ℝ} (rμ : S → ℝ) {γ : ℝ} {π : S → ℝ} (hΦ : HasFullColumnRank Φ)
    (hP : IsStochasticMatrix Pμ) (hStat : IsStationaryMeasure Pμ π) (hπ : ∀ s : S, 0 < π s)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    steadyTDDir Φ Pμ rμ γ π (tdOptimalParam Φ Pμ rμ γ π) = 0 := by
  have hex := (existsUnique_steadyTDDir_eq_zero rμ hΦ hP hStat hπ hγ₀ hγ₁).exists
  rw [tdOptimalParam_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Uniqueness of `tdOptimalParam`: any solution of `steadyTDDir Φ Pμ rμ γ π θ = 0` equals
`tdOptimalParam Φ Pμ rμ γ π`. -/
theorem tdOptimalParam_unique [Fintype S] {Φ : Matrix S (Fin m) ℝ} {Pμ : Matrix S S ℝ}
    (rμ : S → ℝ) {γ : ℝ} {π : S → ℝ} (hΦ : HasFullColumnRank Φ) (hP : IsStochasticMatrix Pμ)
    (hStat : IsStationaryMeasure Pμ π) (hπ : ∀ s : S, 0 < π s) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : steadyTDDir Φ Pμ rμ γ π θ = 0) :
    θ = tdOptimalParam Φ Pμ rμ γ π := by
  obtain ⟨_, _, hUniq⟩ := existsUnique_steadyTDDir_eq_zero rμ hΦ hP hStat hπ hγ₀ hγ₁
  have hopt := steadyTDDir_tdOptimalParam_eq_zero rμ hΦ hP hStat hπ hγ₀ hγ₁
  exact (hUniq θ hθ).trans (hUniq _ hopt).symm

/-- `tdOptimalParam` is a projected Bellman fixed point. -/
theorem isProjectedBellmanFixedPoint_tdOptimalParam [Fintype S] {Φ : Matrix S (Fin m) ℝ}
    {Pμ : Matrix S S ℝ} (rμ : S → ℝ) {γ : ℝ} {π : S → ℝ} (hΦ : HasFullColumnRank Φ)
    (hP : IsStochasticMatrix Pμ) (hStat : IsStationaryMeasure Pμ π) (hπ : ∀ s : S, 0 < π s)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsProjectedBellmanFixedPoint Φ Pμ rμ γ π (tdOptimalParam Φ Pμ rμ γ π) :=
  (isProjectedBellmanFixedPoint_iff_steadyTDDir_eq_zero Φ hP rμ γ π _).mpr
    (steadyTDDir_tdOptimalParam_eq_zero rμ hΦ hP hStat hπ hγ₀ hγ₁)

/-- Negative-coercivity bound specialized to `tdOptimalParam`. -/
theorem inner_sub_tdOptimalParam_ge [Fintype S] [DecidableEq S] [NeZero m]
    {Φ : Matrix S (Fin m) ℝ} {Pμ : Matrix S S ℝ} (rμ : S → ℝ) {γ : ℝ} {π : S → ℝ}
    (hΦ : HasFullColumnRank Φ) (hP : IsStochasticMatrix Pμ) (hStat : IsStationaryMeasure Pμ π)
    (hπ : ∀ s : S, 0 < π s) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (θ : EuclideanSpace ℝ (Fin m)) :
    covMinEig Φ π * (1 - γ) * ‖tdOptimalParam Φ Pμ rμ γ π - θ‖ ^ 2 ≤
      ⟪tdOptimalParam Φ Pμ rμ γ π - θ, steadyTDDir Φ Pμ rμ γ π θ⟫_ℝ :=
  inner_sub_steadyTDDir_ge hP (fun s ↦ (hπ s).le) hStat hγ₀ hγ₁.le
    (steadyTDDir_tdOptimalParam_eq_zero rμ hΦ hP hStat hπ hγ₀ hγ₁)

/-- $2$-Lipschitz continuity of the local $\mathrm{TD}(0)$ update direction `tdDir` in $\theta$
under normalized features and $0 \le \gamma \le 1$. -/
theorem norm_tdDir_sub_le {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) (o : S × ℝ × S) :
    ‖tdDir Φ γ θ₁ o - tdDir Φ γ θ₂ o‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  rw [tdDir_sub, norm_smul, Real.norm_eq_abs]
  have h1 : |γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ| ≤ γ * ‖θ₁ - θ₂‖ := by
    rw [abs_mul, abs_of_nonneg hγ₀]
    calc
      γ * |⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ|
          ≤ γ * (‖θ₁ - θ₂‖ * ‖featureRow Φ o.2.2‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ₀
      _ ≤ γ * (‖θ₁ - θ₂‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hΦ.norm_le o.2.2) (norm_nonneg _)) hγ₀
      _ = γ * ‖θ₁ - θ₂‖ := by ring
  have h2 : |⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ| ≤ ‖θ₁ - θ₂‖ := by
    calc
      |⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ| ≤ ‖θ₁ - θ₂‖ * ‖featureRow Φ o.1‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖θ₁ - θ₂‖ * 1 := mul_le_mul_of_nonneg_left (hΦ.norm_le o.1) (norm_nonneg _)
      _ = ‖θ₁ - θ₂‖ := mul_one _
  have hcoef : |γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ - ⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ| ≤
      2 * ‖θ₁ - θ₂‖ := by
    calc
      |γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ - ⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ|
          ≤ |γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ| + |⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ| :=
            abs_sub _ _
      _ ≤ γ * ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ := add_le_add h1 h2
      _ ≤ 1 * ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hγ₁ (norm_nonneg _)) le_rfl
      _ = 2 * ‖θ₁ - θ₂‖ := by ring
  calc
    |γ * ⟪θ₁ - θ₂, featureRow Φ o.2.2⟫_ℝ - ⟪θ₁ - θ₂, featureRow Φ o.1⟫_ℝ| *
        ‖featureRow Φ o.1‖
        ≤ (2 * ‖θ₁ - θ₂‖) * 1 :=
          mul_le_mul hcoef (hΦ.norm_le o.1) (norm_nonneg _) (by positivity)
    _ = 2 * ‖θ₁ - θ₂‖ := mul_one _

/-- $2$-Lipschitz continuity of the steady-state $\mathrm{TD}(0)$ update direction `steadyTDDir` in
$\theta$ under normalized features, $0 \le \gamma \le 1$, a stochastic matrix, and a probability
distribution. -/
theorem norm_steadyTDDir_sub_le [Fintype S] {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {π : S → ℝ} (hπ : IsProbDist π)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) :
    ‖steadyTDDir Φ Pμ rμ γ π θ₁ - steadyTDDir Φ Pμ rμ γ π θ₂‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  rw [steadyTDDir_def, steadyTDDir_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ s : S, ‖π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ₁ (s, rμ s, s') -
        π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ₂ (s, rμ s, s')‖
        = ∑ s : S, π s * ‖∑ s' : S, Pμ s s' •
            (tdDir Φ γ θ₁ (s, rμ s, s') - tdDir Φ γ θ₂ (s, rμ s, s'))‖ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
            Real.norm_of_nonneg (hπ.nonneg s)]
          congr 2
          refine Finset.sum_congr rfl fun s' _ ↦ (smul_sub _ _ _).symm
    _ ≤ ∑ s : S, π s * ∑ s' : S, Pμ s s' * (2 * ‖θ₁ - θ₂‖) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hP.nonneg s s')]
          exact mul_le_mul_of_nonneg_left (norm_tdDir_sub_le hΦ hγ₀ hγ₁ θ₁ θ₂ _) (hP.nonneg s s')
    _ = 2 * ‖θ₁ - θ₂‖ := by
          calc
            ∑ s : S, π s * ∑ s' : S, Pμ s s' * (2 * ‖θ₁ - θ₂‖)
                = ∑ s : S, π s * ((∑ s' : S, Pμ s s') * (2 * ‖θ₁ - θ₂‖)) := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [← Finset.sum_mul]
            _ = (∑ s : S, π s) * (2 * ‖θ₁ - θ₂‖) := by
                  simp_rw [hP.row_sum, one_mul, ← Finset.sum_mul]
            _ = 2 * ‖θ₁ - θ₂‖ := by rw [hπ.sum_eq_one, one_mul]

/-- Norm bound $\|g(\theta, (s, r, s'))\| \le 2 \|\theta\| + \bar{r}$ under normalized features,
$0 \le \gamma \le 1$, and $|r| \le \bar{r}$. -/
theorem norm_tdDir_le {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (θ : EuclideanSpace ℝ (Fin m)) {o : S × ℝ × S} {rbar : ℝ}
    (hr : |o.2.1| ≤ rbar) :
    ‖tdDir Φ γ θ o‖ ≤ 2 * ‖θ‖ + rbar := by
  have h0 : ‖tdDir Φ γ 0 o‖ ≤ rbar := by
    rw [tdDir_def]
    simp only [inner_zero_left, mul_zero, add_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    have hrbar : 0 ≤ rbar := (abs_nonneg o.2.1).trans hr
    calc
      |o.2.1| * ‖featureRow Φ o.1‖ ≤ rbar * 1 :=
        mul_le_mul hr (hΦ.norm_le o.1) (norm_nonneg _) hrbar
      _ = rbar := mul_one _
  have hlip := norm_tdDir_sub_le hΦ hγ₀ hγ₁ θ 0 o
  rw [sub_zero] at hlip
  calc
    ‖tdDir Φ γ θ o‖ = ‖(tdDir Φ γ θ o - tdDir Φ γ 0 o) + tdDir Φ γ 0 o‖ := by
      congr 1; abel
    _ ≤ ‖tdDir Φ γ θ o - tdDir Φ γ 0 o‖ + ‖tdDir Φ γ 0 o‖ := norm_add_le _ _
    _ ≤ 2 * ‖θ‖ + rbar := add_le_add hlip h0

/-- Coarse norm bound $\|g(\theta, (s, r, s'))\| \le 2 \|\theta\| + 2 \bar{r}$ under normalized
features, $0 \le \gamma \le 1$, and $|r| \le \bar{r}$. -/
theorem norm_tdDir_le_two {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (θ : EuclideanSpace ℝ (Fin m)) {o : S × ℝ × S} {rbar : ℝ}
    (hr : |o.2.1| ≤ rbar) :
    ‖tdDir Φ γ θ o‖ ≤ 2 * ‖θ‖ + 2 * rbar := by
  have hrbar : 0 ≤ rbar := (abs_nonneg o.2.1).trans hr
  linarith [norm_tdDir_le hΦ hγ₀ hγ₁ θ hr]

/-- Squared norm bound $\|g(\theta, (s, r, s'))\|^2 \le 8 \|\theta\|^2 + 8 \bar{r}^2$ under
normalized features, $0 \le \gamma \le 1$, and $|r| \le \bar{r}$. -/
theorem norm_tdDir_sq_le {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (θ : EuclideanSpace ℝ (Fin m)) {o : S × ℝ × S} {rbar : ℝ}
    (hr : |o.2.1| ≤ rbar) :
    ‖tdDir Φ γ θ o‖ ^ 2 ≤ 8 * ‖θ‖ ^ 2 + 8 * rbar ^ 2 := by
  have hbd := norm_tdDir_le hΦ hγ₀ hγ₁ θ hr
  have hrbar : 0 ≤ rbar := (abs_nonneg o.2.1).trans hr
  nlinarith [norm_nonneg (tdDir Φ γ θ o), norm_nonneg θ, sq_nonneg (2 * ‖θ‖ - rbar)]

end TDOperators

end Papers.arxiv_2305_08104
