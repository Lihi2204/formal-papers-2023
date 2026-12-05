module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Zavrakli, Andrew Parnell, and
   Subhrakanti Dey, "Output Feedback Reinforcement Learning with Parameter Optimisation for
   Temperature Control in a Material Extrusion Additive Manufacturing system",
   arXiv:2310.03599 (v1), https://arxiv.org/abs/2310.03599. Original paper copyright (c) 2023
   Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Bayesian Optimisation for LQT Weight Parameter Tuning

This module formalizes under standard Lean axioms the Bayesian Optimisation (BO) formulation for
tuning the Linear Quadratic Tracking (LQT) weighting matrices `Q` and `R` from Section 5
(`main.tex:449–490`) of Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey,
*Output Feedback Reinforcement Learning with Parameter Optimisation for Temperature Control in a
Material Extrusion Additive Manufacturing system* (`arXiv:2310.03599v1`):

1. **Diagonal parameterization of LQT weight matrices** (`main.tex:459`): `diagWeightMatrices`
   maps a parameter vector `θ : (p ⊕ m) → ℝ` (`θ = (q₁, …, q_p, r₁, …, r_m)`) to the diagonal
   matrices `(Q, R)`, together with `diagWeightMatrices_posDef_iff` characterizing positive
   definiteness of `Q` and `R` via strict positivity of all entries of `θ`, block-diagonal assembly
   `fromBlocks_diagWeightMatrices`, and the explicit diagonal quadratic stage cost identity
   `diagWeightMatrices_stageCost`.
2. **Finite-horizon tracking fitness function** (Eq. (37), `main.tex:456–458`): `boFitness`
   computes `∑_{t=0}^l γ^t (‖y(t) - r(t)‖² + ‖u(t)‖²)`, together with nonnegativity
   `boFitness_nonneg` for `0 ≤ γ`, zero-cost exact-tracking characterization, and monotonicity in
   the horizon `l` and discount factor `γ`.
3. **Squared-exponential (RBF) covariance kernel** (`main.tex:468–470`): `rbfKernel` defines
   `k₀(θ, θ') = exp(-‖θ - θ'‖²)`, together with symmetry (`rbfKernel_symm`), unit diagonal
   (`rbfKernel_self`), strict positivity (`rbfKernel_pos`), upper bound `≤ 1`
   (`rbfKernel_le_one`), and equality-to-`1` characterization (`rbfKernel_eq_one_iff`).
4. **Gaussian Process posterior conditioning** (Eq. (41), `main.tex:477–481`):
   `gpKernelVec`, `gpGramMatrix`, `gpPosteriorMean`, and `gpPosteriorVar`, together with the
   posterior variance upper bound `gpPosteriorVar_le_self` (`k_l(x) ≤ k(x, x)` when `K` is
   positive definite), posterior variance nonnegativity `gpPosteriorVar_nonneg` (`0 ≤ k_l(x)` via
   the Schur-complement quadratic form on the augmented sample Gram matrix `Option ι`), and exact
   noiseless interpolation at sampled points (`gpPosteriorMean_sample` and `gpPosteriorVar_sample`).
5. **GP-UCB acquisition function** (`main.tex:484–486`): `gpUcbAcquisition` defines
   `a_UCB(x; x_{1:l}) = μ_l(x) - ε k_l(x)`, together with pure-exploitation reduction at `ε = 0`
   (`gpUcbAcquisition_zero_eps`), sample-point evaluation (`gpUcbAcquisition_sample`), lower
   confidence bound `gpUcbAcquisition_le_mean`, and antitonicity in the exploration weight `ε`
   (`gpUcbAcquisition_anti_eps`).

## Main declarations

- `Papers.arxiv_2310_03599.diagWeightMatrices`,
  `Papers.arxiv_2310_03599.diagWeightMatrices_posDef_iff`,
  `Papers.arxiv_2310_03599.diagWeightMatrices_posSemidef_iff`,
  `Papers.arxiv_2310_03599.fromBlocks_diagWeightMatrices`,
  `Papers.arxiv_2310_03599.diagWeightMatrices_stageCost`.
- `Papers.arxiv_2310_03599.boFitness`, `Papers.arxiv_2310_03599.boFitness_nonneg`,
  `Papers.arxiv_2310_03599.boFitness_mono_horizon`,
  `Papers.arxiv_2310_03599.boFitness_mono_gamma`.
- `Papers.arxiv_2310_03599.rbfKernel`, `Papers.arxiv_2310_03599.rbfKernel_symm`,
  `Papers.arxiv_2310_03599.rbfKernel_self`, `Papers.arxiv_2310_03599.rbfKernel_pos`,
  `Papers.arxiv_2310_03599.rbfKernel_le_one`,
  `Papers.arxiv_2310_03599.rbfKernel_eq_one_iff`.
- `Papers.arxiv_2310_03599.gpKernelVec`, `Papers.arxiv_2310_03599.gpGramMatrix`,
  `Papers.arxiv_2310_03599.gpPosteriorMean`, `Papers.arxiv_2310_03599.gpPosteriorVar`,
  `Papers.arxiv_2310_03599.gpPosteriorVar_le_self`,
  `Papers.arxiv_2310_03599.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2310_03599.gpPosteriorMean_sample`,
  `Papers.arxiv_2310_03599.gpPosteriorVar_sample`.
- `Papers.arxiv_2310_03599.gpUcbAcquisition`,
  `Papers.arxiv_2310_03599.gpUcbAcquisition_zero_eps`,
  `Papers.arxiv_2310_03599.gpUcbAcquisition_sample`,
  `Papers.arxiv_2310_03599.gpUcbAcquisition_anti_eps`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2310.03599v1`):
- Diagonal parameterization `θ = (q₁, …, q_p, r₁, …, r_m)` (`main.tex:459`): `diagWeightMatrices`,
  `diagWeightMatrices_posDef_iff`, `fromBlocks_diagWeightMatrices`, `diagWeightMatrices_stageCost`.
- Finite-horizon tracking fitness (Eq. (37), `main.tex:456–458`): `boFitness`,
  `boFitness_nonneg`, `boFitness_mono_horizon`, `boFitness_mono_gamma`.
- Squared-exponential kernel (`main.tex:468–470`): `rbfKernel`, `rbfKernel_symm`,
  `rbfKernel_self`, `rbfKernel_pos`, `rbfKernel_le_one`, `rbfKernel_eq_one_iff`.
- Gaussian Process posterior mean and variance (Eq. (41), `main.tex:477–481`):
  `gpKernelVec`, `gpGramMatrix`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorVar_le_self`,
  `gpPosteriorVar_nonneg`, `gpPosteriorMean_sample`, `gpPosteriorVar_sample`.
- GP-UCB acquisition function (`main.tex:484–486`): `gpUcbAcquisition`,
  `gpUcbAcquisition_zero_eps`, `gpUcbAcquisition_sample`, `gpUcbAcquisition_anti_eps`.
-/

@[expose] public section

namespace Papers.arxiv_2310_03599

open Matrix

/-! ### 1. Diagonal parameterization of LQT weight matrices -/

section DiagonalWeights

variable {p m : Type*} [DecidableEq p] [DecidableEq m]

/-- Diagonal parameterization of the LQT output-error weight matrix `Q : Matrix p p ℝ` and
control-effort weight matrix `R : Matrix m m ℝ` from a combined parameter vector
`θ : (p ⊕ m) → ℝ` (`θ = (q₁, …, q_p, r₁, …, r_m)`). -/
def diagWeightMatrices (θ : (p ⊕ m) → ℝ) : Matrix p p ℝ × Matrix m m ℝ :=
  (Matrix.diagonal (fun i ↦ θ (Sum.inl i)), Matrix.diagonal (fun j ↦ θ (Sum.inr j)))

/-- Definitional unfolding of `diagWeightMatrices`. -/
theorem diagWeightMatrices_def (θ : (p ⊕ m) → ℝ) :
    diagWeightMatrices θ =
      (Matrix.diagonal (fun i ↦ θ (Sum.inl i)), Matrix.diagonal (fun j ↦ θ (Sum.inr j))) :=
  rfl

/-- First projection of `diagWeightMatrices θ` is the diagonal output-weight matrix `Q`. -/
@[simp, grind =]
lemma diagWeightMatrices_fst (θ : (p ⊕ m) → ℝ) :
    (diagWeightMatrices θ).1 = Matrix.diagonal (fun i ↦ θ (Sum.inl i)) :=
  rfl

/-- Second projection of `diagWeightMatrices θ` is the diagonal input-weight matrix `R`. -/
@[simp, grind =]
lemma diagWeightMatrices_snd (θ : (p ⊕ m) → ℝ) :
    (diagWeightMatrices θ).2 = Matrix.diagonal (fun j ↦ θ (Sum.inr j)) :=
  rfl

/-- Both matrices produced by `diagWeightMatrices θ` are symmetric. -/
theorem diagWeightMatrices_isSymm (θ : (p ⊕ m) → ℝ) :
    (diagWeightMatrices θ).1.IsSymm ∧ (diagWeightMatrices θ).2.IsSymm :=
  ⟨isSymm_diagonal _, isSymm_diagonal _⟩

/-- Both diagonal weight matrices `(Q, R) = diagWeightMatrices θ` are positive semidefinite if and
only if every component of `θ` is nonnegative. -/
theorem diagWeightMatrices_posSemidef_iff (θ : (p ⊕ m) → ℝ) :
    (diagWeightMatrices θ).1.PosSemidef ∧ (diagWeightMatrices θ).2.PosSemidef ↔
      ∀ idx, 0 ≤ θ idx := by
  simp [posSemidef_diagonal_iff, Sum.forall]

/-- Both diagonal weight matrices `(Q, R) = diagWeightMatrices θ` are positive definite if and
only if every component of `θ` is strictly positive (`θ ∈ ℝ₊^{p+m}`). -/
theorem diagWeightMatrices_posDef_iff (θ : (p ⊕ m) → ℝ) :
    (diagWeightMatrices θ).1.PosDef ∧ (diagWeightMatrices θ).2.PosDef ↔ ∀ idx, 0 < θ idx := by
  simp [posDef_diagonal_iff, Sum.forall]

/-- Assembling the two blocks of `diagWeightMatrices θ` yields the joint `(p ⊕ m) × (p ⊕ m)`
diagonal matrix `diagonal θ`. -/
theorem fromBlocks_diagWeightMatrices (θ : (p ⊕ m) → ℝ) :
    fromBlocks (diagWeightMatrices θ).1 0 0 (diagWeightMatrices θ).2 = diagonal θ := by
  ext (i | j) (i' | j') <;> simp [diagonal]

/-- Evaluating the LQT quadratic stage cost `(y - r)ᵀ Q (y - r) + uᵀ R u` at the diagonal
weights `(Q, R) = diagWeightMatrices θ` yields the coordinatewise weighted sum of squares. -/
theorem diagWeightMatrices_stageCost [Fintype p] [Fintype m] (θ : (p ⊕ m) → ℝ)
    (y r : p → ℝ) (u : m → ℝ) :
    (y - r) ⬝ᵥ ((diagWeightMatrices θ).1 *ᵥ (y - r)) + u ⬝ᵥ ((diagWeightMatrices θ).2 *ᵥ u) =
      ∑ i, θ (Sum.inl i) * (y i - r i) ^ 2 + ∑ j, θ (Sum.inr j) * u j ^ 2 := by
  simp only [diagWeightMatrices_fst, diagWeightMatrices_snd, dotProduct, mulVec_diagonal,
    Pi.sub_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

end DiagonalWeights

/-! ### 2. Finite-horizon tracking fitness function -/

section Fitness

variable {p m : Type*} [Fintype p] [Fintype m]

/-- Finite-horizon discounted tracking and control fitness objective
`F(θ) = ∑_{t=0}^l γ^t (‖y(t) - r(t)‖² + ‖u(t)‖²)` over experiment horizon `l`. -/
def boFitness (γ : ℝ) (l : ℕ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (l + 1), γ ^ t * ((y t - r t) ⬝ᵥ (y t - r t) + u t ⬝ᵥ u t)

/-- Definitional unfolding of `boFitness`. -/
theorem boFitness_def (γ : ℝ) (l : ℕ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    boFitness γ l y r u =
      ∑ t ∈ Finset.range (l + 1), γ ^ t * ((y t - r t) ⬝ᵥ (y t - r t) + u t ⬝ᵥ u t) :=
  rfl

/-- At horizon `l = 0`, `boFitness` reduces to the initial squared tracking and input norm. -/
@[simp, grind =]
lemma boFitness_zero (γ : ℝ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    boFitness γ 0 y r u = (y 0 - r 0) ⬝ᵥ (y 0 - r 0) + u 0 ⬝ᵥ u 0 := by
  simp [boFitness]

/-- Recursive horizon expansion of `boFitness` from `l` to `l + 1`. -/
theorem boFitness_succ (γ : ℝ) (l : ℕ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    boFitness γ (l + 1) y r u =
      boFitness γ l y r u +
        γ ^ (l + 1) * ((y (l + 1) - r (l + 1)) ⬝ᵥ (y (l + 1) - r (l + 1)) +
          u (l + 1) ⬝ᵥ u (l + 1)) := by
  simp [boFitness, Finset.sum_range_succ]

/-- For any nonnegative discount factor `0 ≤ γ`, the finite-horizon tracking fitness
`boFitness γ l y r u` is nonnegative. -/
theorem boFitness_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (l : ℕ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    0 ≤ boFitness γ l y r u := by
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ t) ?_
  have hy : 0 ≤ (y t - r t) ⬝ᵥ (y t - r t) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((y t - r t) i)
  have hu : 0 ≤ u t ⬝ᵥ u t :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u t j)
  exact add_nonneg hy hu

/-- If the output matches the reference and the control input vanishes on `0, …, l`, then
`boFitness` equals zero. -/
theorem boFitness_eq_zero_of_exact_tracking (γ : ℝ) (l : ℕ) (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ)
    (h : ∀ t ≤ l, y t = r t ∧ u t = 0) :
    boFitness γ l y r u = 0 := by
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have htl : t ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  obtain ⟨hyr, hu⟩ := h t htl
  simp [hyr, hu]

/-- For `0 ≤ γ`, `boFitness` is monotone nondecreasing in the experiment horizon `l`. -/
theorem boFitness_mono_horizon {γ : ℝ} (hγ : 0 ≤ γ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    boFitness γ l₁ y r u ≤ boFitness γ l₂ y r u := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hl)) ?_
  intro t _ _
  refine mul_nonneg (pow_nonneg hγ t) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- For `0 ≤ γ₁ ≤ γ₂`, `boFitness` is monotone nondecreasing in the discount factor `γ`. -/
theorem boFitness_mono_gamma {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (l : ℕ)
    (y r : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    boFitness γ₁ l y r u ≤ boFitness γ₂ l y r u := by
  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ₁ hγ t) ?_
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)

end Fitness

/-! ### 3. Squared-exponential (RBF) covariance kernel -/

section RBFKernel

variable {d : Type*} [Fintype d]

/-- Squared-exponential (RBF) covariance kernel `k₀(x, x') = exp(-‖x - x'‖²)`. -/
noncomputable def rbfKernel (x x' : d → ℝ) : ℝ :=
  Real.exp (-((x - x') ⬝ᵥ (x - x')))

/-- Definitional unfolding of `rbfKernel`. -/
theorem rbfKernel_def (x x' : d → ℝ) :
    rbfKernel x x' = Real.exp (-((x - x') ⬝ᵥ (x - x'))) :=
  rfl

/-- Symmetry of the squared-exponential kernel: `k₀(x, x') = k₀(x', x)`. -/
theorem rbfKernel_symm (x x' : d → ℝ) : rbfKernel x x' = rbfKernel x' x := by
  simp only [rbfKernel]
  congr 2
  have hneg : x - x' = -(x' - x) := (neg_sub x' x).symm
  rw [hneg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Unit diagonal value of the squared-exponential kernel: `k₀(x, x) = 1`. -/
@[simp, grind =]
lemma rbfKernel_self (x : d → ℝ) : rbfKernel x x = 1 := by
  simp [rbfKernel]

/-- Strict positivity of the squared-exponential kernel: `0 < k₀(x, x')`. -/
theorem rbfKernel_pos (x x' : d → ℝ) : 0 < rbfKernel x x' :=
  Real.exp_pos _

/-- Nonnegativity of the squared-exponential kernel: `0 ≤ k₀(x, x')`. -/
theorem rbfKernel_nonneg (x x' : d → ℝ) : 0 ≤ rbfKernel x x' :=
  (rbfKernel_pos x x').le

/-- Upper bound `k₀(x, x') ≤ 1` for the squared-exponential kernel. -/
theorem rbfKernel_le_one (x x' : d → ℝ) : rbfKernel x x' ≤ 1 := by
  rw [rbfKernel, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((x - x') i)

/-- The squared-exponential kernel satisfies `k₀(x, x') = 1` if and only if `x = x'`. -/
theorem rbfKernel_eq_one_iff (x x' : d → ℝ) : rbfKernel x x' = 1 ↔ x = x' := by
  rw [rbfKernel, Real.exp_eq_one_iff, neg_eq_zero]
  constructor
  · intro hsum
    have hzero : ∀ i ∈ (Finset.univ : Finset d), (x - x') i * (x - x') i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hsum
    ext i
    have hi : (x - x') i = 0 := mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
    exact sub_eq_zero.mp hi
  · rintro rfl
    simp

end RBFKernel

/-! ### 4. Gaussian Process posterior conditioning -/

section GaussianProcess

/-- Cross-covariance vector `k(x_{1:l}, x)` with entries `i ↦ k (xs i) x`. -/
def gpKernelVec {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) (x : α) : ι → ℝ :=
  fun i ↦ k (xs i) x

/-- Definitional unfolding of `gpKernelVec`. -/
theorem gpKernelVec_def {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) (x : α) :
    gpKernelVec k xs x = fun i ↦ k (xs i) x :=
  rfl

/-- Evaluation of `gpKernelVec` at index `i`. -/
@[simp, grind =]
lemma gpKernelVec_apply {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) (x : α) (i : ι) :
    gpKernelVec k xs x i = k (xs i) x :=
  rfl

/-- Sample Gram (covariance) matrix `K` with entries `K_{i,j} = k(x_i, x_j)`. -/
def gpGramMatrix {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (xs i) (xs j)

/-- Definitional unfolding of `gpGramMatrix`. -/
theorem gpGramMatrix_def {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) :
    gpGramMatrix k xs = Matrix.of fun i j ↦ k (xs i) (xs j) :=
  rfl

/-- Evaluation of `gpGramMatrix` at `(i, j)`. -/
@[simp, grind =]
lemma gpGramMatrix_apply {ι α : Type*} (k : α → α → ℝ) (xs : ι → α) (i j : ι) :
    gpGramMatrix k xs i j = k (xs i) (xs j) :=
  rfl

/-- Gaussian Process posterior mean
`μ_l(x) = μ₀(x) + k(x, x_{1:l}) K⁻¹ (y_{1:l} - μ₀(x_{1:l}))`. -/
noncomputable def gpPosteriorMean {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (x : α) : ℝ :=
  μ₀ x + gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ (ys - fun i ↦ μ₀ (xs i)))

/-- Definitional unfolding of `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (x : α) :
    gpPosteriorMean μ₀ k xs ys x =
      μ₀ x + gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ (ys - fun i ↦ μ₀ (xs i))) :=
  rfl

/-- Under a zero prior mean `μ₀ = 0`, `gpPosteriorMean` simplifies to
`k(x, x_{1:l}) K⁻¹ y_{1:l}`. -/
@[simp, grind =]
theorem gpPosteriorMean_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (x : α) :
    gpPosteriorMean (fun _ ↦ 0) k xs ys x =
      gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ ys) := by
  have hzero : (ys - fun _ : ι ↦ (0 : ℝ)) = ys := by
    ext i
    simp
  simp [gpPosteriorMean, hzero]

/-- Gaussian Process posterior variance
`k_l(x) = k(x, x) - k(x, x_{1:l}) K⁻¹ k(x_{1:l}, x)`. -/
noncomputable def gpPosteriorVar {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (k : α → α → ℝ) (xs : ι → α) (x : α) : ℝ :=
  k x x - gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ gpKernelVec k xs x)

/-- Definitional unfolding of `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (k : α → α → ℝ) (xs : ι → α) (x : α) :
    gpPosteriorVar k xs x =
      k x x - gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ gpKernelVec k xs x) :=
  rfl

/-- Conditioning on observations never increases the variance: when `K = gpGramMatrix k xs` is
positive definite, `gpPosteriorVar k xs x ≤ k x x`. -/
theorem gpPosteriorVar_le_self {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef) (x : α) :
    gpPosteriorVar k xs x ≤ k x x := by
  have hquad :
      0 ≤ gpKernelVec k xs x ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ gpKernelVec k xs x) := by
    simpa only [star_trivial] using
      hK.inv.posSemidef.dotProduct_mulVec_nonneg (gpKernelVec k xs x)
  exact sub_le_self (k x x) hquad

/-- When `K = gpGramMatrix k xs` is positive definite and the augmented Gram matrix on `Option ι`
(`none ↦ x`, `some i ↦ xs i`) is positive semidefinite, the posterior variance is nonnegative:
`0 ≤ gpPosteriorVar k xs x`. -/
theorem gpPosteriorVar_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef) {x : α}
    (hK_aug : (gpGramMatrix k (fun a : Option ι ↦ Option.elim a x xs)).PosSemidef) :
    0 ≤ gpPosteriorVar k xs x := by
  let K : Matrix ι ι ℝ := gpGramMatrix k xs
  let kx : ι → ℝ := gpKernelVec k xs x
  let w : ι → ℝ := K⁻¹ *ᵥ kx
  let K_aug : Matrix (Option ι) (Option ι) ℝ :=
    gpGramMatrix k (fun a : Option ι ↦ Option.elim a x xs)
  let v : Option ι → ℝ := fun a ↦ Option.elim a 1 (fun i ↦ -w i)
  have hsymm : ∀ j : ι, k x (xs j) = k (xs j) x := fun j ↦ by
    have hentry := congrFun (congrFun hK_aug.isHermitian.eq none) (some j)
    have hentry' : k (xs j) x = k x (xs j) := by
      simpa [K_aug, gpGramMatrix] using hentry
    exact hentry'.symm
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hKw : K *ᵥ w = kx := by
    change K *ᵥ (K⁻¹ *ᵥ kx) = kx
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv K hdet, one_mulVec]
  have haug_none : (K_aug *ᵥ v) none = gpPosteriorVar k xs x := by
    simp only [mulVec, dotProduct, Fintype.sum_option]
    have hsum :
        (∑ j : ι, K_aug none (some j) * v (some j)) = -(kx ⬝ᵥ w) := by
      simp only [K_aug, v, gpGramMatrix_apply, Option.elim_none, Option.elim_some, hsymm,
        dotProduct, kx, gpKernelVec_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]
    simp only [K_aug, v, gpGramMatrix_apply, Option.elim_none, mul_one]
    rw [gpPosteriorVar_def, ← sub_eq_add_neg]
  have haug_some : ∀ i : ι, (K_aug *ᵥ v) (some i) = 0 := fun i ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_option]
    have hsum : (∑ j : ι, K_aug (some i) (some j) * v (some j)) = -(K *ᵥ w) i := by
      simp only [K_aug, v, gpGramMatrix_apply, Option.elim_some, mulVec, dotProduct, K,
        mul_neg, Finset.sum_neg_distrib]
    rw [hsum]
    simp only [K_aug, v, gpGramMatrix_apply, Option.elim_some, Option.elim_none, mul_one,
      hKw, kx, gpKernelVec_apply, add_neg_cancel]
  have hquad : v ⬝ᵥ (K_aug *ᵥ v) = gpPosteriorVar k xs x := by
    simp [dotProduct, Fintype.sum_option, v, haug_none, haug_some]
  have hnonneg : 0 ≤ v ⬝ᵥ (K_aug *ᵥ v) := by
    simpa only [star_trivial] using hK_aug.dotProduct_mulVec_nonneg v
  rwa [hquad] at hnonneg

/-- Helper identity at a sample point `xs i`: `k(x_{1:l}, x_i)ᵀ K⁻¹ u = u i` whenever `K` is
positive definite. -/
private lemma gpKernelVec_sample_dotProduct_inv_mulVec {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef) (i : ι) (u : ι → ℝ) :
    gpKernelVec k xs (xs i) ⬝ᵥ ((gpGramMatrix k xs)⁻¹ *ᵥ u) = u i := by
  let K : Matrix ι ι ℝ := gpGramMatrix k xs
  have hcol : gpKernelVec k xs (xs i) = K *ᵥ Pi.single i 1 := by
    ext j
    simp [K, gpKernelVec, gpGramMatrix, mulVec, dotProduct, Pi.single_apply]
  have hKsymm : Kᵀ = K := by
    simpa using hK.isHermitian.eq
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  calc
    gpKernelVec k xs (xs i) ⬝ᵥ (K⁻¹ *ᵥ u)
      = (K *ᵥ Pi.single i 1) ⬝ᵥ (K⁻¹ *ᵥ u) := by rw [hcol]
    _ = (Pi.single i 1 ᵥ* Kᵀ) ⬝ᵥ (K⁻¹ *ᵥ u) := by rw [← vecMul_transpose]
    _ = Pi.single i 1 ⬝ᵥ (Kᵀ *ᵥ (K⁻¹ *ᵥ u)) := by
        rw [dotProduct_mulVec (Pi.single i 1) Kᵀ (K⁻¹ *ᵥ u)]
    _ = Pi.single i 1 ⬝ᵥ (K *ᵥ (K⁻¹ *ᵥ u)) := by rw [hKsymm]
    _ = Pi.single i 1 ⬝ᵥ ((K * K⁻¹) *ᵥ u) := by rw [mulVec_mulVec]
    _ = Pi.single i 1 ⬝ᵥ u := by rw [Matrix.mul_nonsing_inv K hdet, one_mulVec]
    _ = u i := by simp [dotProduct, Pi.single_apply]

/-- Exact noiseless interpolation of the GP posterior mean at any sampled point `xs i`:
`μ_l(x_i) = y_i` when `K = gpGramMatrix k xs` is positive definite. -/
theorem gpPosteriorMean_sample {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef)
    (ys : ι → ℝ) (i : ι) :
    gpPosteriorMean μ₀ k xs ys (xs i) = ys i := by
  rw [gpPosteriorMean_def, gpKernelVec_sample_dotProduct_inv_mulVec hK i]
  simp

/-- Exact vanishing of the GP posterior variance at any sampled point `xs i`:
`k_l(x_i) = 0` when `K = gpGramMatrix k xs` is positive definite. -/
theorem gpPosteriorVar_sample {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef) (i : ι) :
    gpPosteriorVar k xs (xs i) = 0 := by
  rw [gpPosteriorVar_def, gpKernelVec_sample_dotProduct_inv_mulVec hK i]
  simp

end GaussianProcess

/-! ### 5. GP-UCB acquisition function and sample-point instantiation -/

section Acquisition

/-- Gaussian Process Upper Confidence Bound (lower confidence bound for minimization) acquisition
function `a_UCB(x; x_{1:l}) = μ_l(x) - ε k_l(x)`. -/
noncomputable def gpUcbAcquisition {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (ε : ℝ) (x : α) : ℝ :=
  gpPosteriorMean μ₀ k xs ys x - ε * gpPosteriorVar k xs x

/-- Definitional unfolding of `gpUcbAcquisition`. -/
theorem gpUcbAcquisition_def {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (ε : ℝ) (x : α) :
    gpUcbAcquisition μ₀ k xs ys ε x =
      gpPosteriorMean μ₀ k xs ys x - ε * gpPosteriorVar k xs x :=
  rfl

/-- At `ε = 0` (pure exploitation), `gpUcbAcquisition` equals the GP posterior mean `μ_l(x)`. -/
@[simp, grind =]
lemma gpUcbAcquisition_zero_eps {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) (x : α) :
    gpUcbAcquisition μ₀ k xs ys 0 x = gpPosteriorMean μ₀ k xs ys x := by
  simp [gpUcbAcquisition]

/-- At any sampled point `xs i`, `gpUcbAcquisition` equals the observed target `ys i` whenever
the sample Gram matrix is positive definite. -/
theorem gpUcbAcquisition_sample {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) {k : α → α → ℝ} {xs : ι → α} (hK : (gpGramMatrix k xs).PosDef)
    (ys : ι → ℝ) (ε : ℝ) (i : ι) :
    gpUcbAcquisition μ₀ k xs ys ε (xs i) = ys i := by
  simp [gpUcbAcquisition, gpPosteriorMean_sample μ₀ hK ys i, gpPosteriorVar_sample hK i]

/-- For `0 ≤ ε` and `0 ≤ gpPosteriorVar k xs x`, the GP-UCB minimization acquisition function
lies below the posterior mean (`a_UCB(x) ≤ μ_l(x)`). -/
theorem gpUcbAcquisition_le_mean {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x : α}
    (hvar : 0 ≤ gpPosteriorVar k xs x) :
    gpUcbAcquisition μ₀ k xs ys ε x ≤ gpPosteriorMean μ₀ k xs ys x :=
  sub_le_self _ (mul_nonneg hε hvar)

/-- Increasing the exploration parameter `ε` decreases the minimization acquisition value
`a_UCB(x) = μ_l(x) - ε k_l(x)` whenever the posterior variance `k_l(x)` is nonnegative. -/
theorem gpUcbAcquisition_anti_eps {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : α → ℝ) (k : α → α → ℝ) (xs : ι → α) (ys : ι → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x : α}
    (hvar : 0 ≤ gpPosteriorVar k xs x) :
    gpUcbAcquisition μ₀ k xs ys ε₂ x ≤ gpUcbAcquisition μ₀ k xs ys ε₁ x :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right hε hvar) _

/-- The Gram matrix of the squared-exponential kernel `rbfKernel` is symmetric with unit diagonal
entries. -/
theorem rbfKernel_gramMatrix_isSymm_and_diag {ι d : Type*} [Fintype d] (xs : ι → d → ℝ) :
    (gpGramMatrix (rbfKernel (d := d)) xs).IsSymm ∧
      ∀ i, gpGramMatrix (rbfKernel (d := d)) xs i i = 1 := by
  refine ⟨?_, fun i ↦ rbfKernel_self (xs i)⟩
  ext i j
  exact rbfKernel_symm (xs j) (xs i)

/-- A single-point sample under the squared-exponential kernel `rbfKernel` always yields a
positive-definite `1 × 1` Gram matrix, witnessing non-vacuity of the GP conditioning hypotheses
for any parameter dimension `d`. -/
theorem rbfKernel_single_gramMatrix_posDef {d : Type*} [Fintype d] (x₀ : d → ℝ) :
    (gpGramMatrix (rbfKernel (d := d)) (fun _ : Fin 1 ↦ x₀)).PosDef := by
  have heq : gpGramMatrix (rbfKernel (d := d)) (fun _ : Fin 1 ↦ x₀) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [gpGramMatrix, rbfKernel_self]
  rw [heq]
  exact PosDef.one

end Acquisition

end Papers.arxiv_2310_03599
