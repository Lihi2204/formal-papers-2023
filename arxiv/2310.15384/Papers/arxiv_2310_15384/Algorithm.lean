module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Angelia Nedić,
"Accelerating Distributed Nash Equilibrium Seeking", arXiv:2310.15384 (v1),
https://arxiv.org/abs/2310.15384. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_15384.ConvexGame
public import «Papers».arxiv_2310_15384.MixingMatrix

/-!
# Augmented Action Set, Pseudo-Gradient Estimation, and Accelerated Direct Method

This module formalizes Section III-A and Lemma 1 of Tatiana Tatarenko and Angelia Nedić,
*"Accelerating Distributed Nash Equilibrium Seeking"* (`arXiv:2310.15384v1`):

1. **Augmented action set $\Omega_a$ and full-feasibility invariant subset**:
   `GameTheory.augActionSet` models $\Omega_a = \{\mathbf{x} \in \mathbb{R}^{n\times n} \mid
   \mathrm{diag}(\mathbf{x}) \in \Omega\}$, proves nonemptiness, closedness, and convexity, and
   computes `GameTheory.matrixProjection` onto $\Omega_a$ entrywise as scalar Hilbert projection on
   the diagonal and the identity off the diagonal. `GameTheory.fullActionSet` models matrices
   whose $j$-th column entries all lie in $\Omega_j$, which is invariant under row-stochastic
   mixing, consensus averaging, and $\Omega_a$-projection whenever off-diagonal entries stay
   feasible.
2. **Augmented pseudo-gradient estimation (`\label{eq:ext_gm}`)**:
   `GameTheory.augPseudoGrad` assembles the diagonal matrix $\mathbf{F}(\mathbf{x}) =
   \mathrm{diag}(\nabla_1 J_1(x_{(1)}), \ldots, \nabla_n J_n(x_{(n)}))$, bridging its inner
   product on consensus matrices to `GameTheory.pseudoGradient` and establishing variational
   nonnegativity and $(\mu / n)$-restricted strong monotonicity on consensus matrices.
3. **Lipschitz continuity of $\mathbf{F}$ (`\label{lem:Lip}`)**:
   `GameTheory.lipschitzOnWith_augPseudoGrad` establishes $L$-Lipschitz continuity on $\Omega_a$
   under `GameTheory.IsCoordLipschitzGame`, and `GameTheory.lipschitzWith_augPseudoGrad_of_isGlobal`
   establishes global $L$-Lipschitz continuity on $\mathbb{R}^{n\times n}$ under
   `GameTheory.IsGlobalCoordLipschitzGame` alongside $\mu \le L$ and $0 < L$.
4. **Algorithm 1 (`Accelerated Direct Method`) and compact iteration (`\label{eq:compactAlg}`)**:
   `GameTheory.admLocalSeq` formalizes the player-by-player distributed updates over
   `GameTheory.neighborSet`, `GameTheory.admSeq` and `GameTheory.admHatSeq` formalize the compact
   matrix recursion, and `GameTheory.admLocalSeq_eq_admSeq` proves their exact iterate equality.

## Main declarations

- `GameTheory.augActionSet`, `GameTheory.diagVec`, `GameTheory.nonempty_augActionSet`,
  `GameTheory.isClosed_augActionSet`, `GameTheory.convex_augActionSet`,
  `GameTheory.matrixProjection_augActionSet_apply`: augmented action set, diagonal vector
  extraction, and entrywise metric projection onto $\Omega_a$.
- `GameTheory.fullActionSet`, `GameTheory.fullActionSet_subset_augActionSet`,
  `GameTheory.mul_mem_fullActionSet_of_rowStochastic`,
  `GameTheory.consensusMatrix_mem_fullActionSet`,
  `GameTheory.matrixProjection_augActionSet_mem_fullActionSet_of_offDiag`: full-feasibility matrix
  set and its invariance under mixing, consensus averaging, and $\Omega_a$-projection.
- `GameTheory.augPseudoGrad`, `GameTheory.inner_augPseudoGrad_replicateRowMatrix`,
  `GameTheory.inner_augPseudoGrad_replicateRowMatrix_sub`,
  `GameTheory.inner_augPseudoGrad_eqStar_nonneg`,
  `GameTheory.mul_norm_sub_sq_le_inner_augPseudoGrad`: diagonal pseudo-gradient estimation
  operator and its consensus inner-product properties.
- `GameTheory.norm_augPseudoGrad_sub_le`, `GameTheory.lipschitzOnWith_augPseudoGrad`,
  `GameTheory.norm_augPseudoGrad_sub_le_of_isGlobal`,
  `GameTheory.lipschitzWith_augPseudoGrad_of_isGlobal`,
  `GameTheory.mu_le_pseudoGradLipConst_of_isGlobal`,
  `GameTheory.pseudoGradLipConst_pos_of_isGlobal`: $L$-Lipschitz continuity of $\mathbf{F}$ on
  $\Omega_a$ and globally on $\mathbb{R}^{n\times n}$.
- `GameTheory.admCompactStep`, `GameTheory.admSeq`, `GameTheory.admHatSeq`,
  `GameTheory.admLocalStep`, `GameTheory.admLocalSeq`, `GameTheory.admLocalHatSeq`,
  `GameTheory.admLocalSeq_eq_admSeq`, `GameTheory.admSeq_mem_augActionSet`,
  `GameTheory.admSeq_mem_fullActionSet`, `GameTheory.admHatSeq_mem_fullActionSet`,
  `GameTheory.consensusMatrix_admSeq_mem_fullActionSet`: distributed Algorithm 1, compact matrix
  formulation, equivalence theorem, and feasibility invariants.

## Source correspondence

Anchored to `root.tex` (`arXiv:2310.15384v1`):

- Section III-A augmented action set $\Omega_a$ (lines 356, 370): `GameTheory.augActionSet`,
  `GameTheory.augActionSet_def`, `GameTheory.mem_augActionSet_iff`, `GameTheory.diagVec`,
  `GameTheory.diagVec_def`, `GameTheory.diagVec_apply`, `GameTheory.diagVec_replicateRowMatrix`,
  `GameTheory.diagVec_mem_piLpStrategySet_iff`,
  `GameTheory.replicateRowMatrix_mem_augActionSet_iff`, `GameTheory.nonempty_augActionSet`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.nonempty_actionSets`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.nonempty_augActionSet`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.replicateRowMatrix_mem_augActionSet`,
  `GameTheory.isClosed_augActionSet`, `GameTheory.convex_augActionSet`,
  `GameTheory.matrixProjection_augActionSet_apply`,
  `GameTheory.matrixProjection_augActionSet_diag`,
  `GameTheory.matrixProjection_augActionSet_of_ne`.
- `\label{eq:ext_gm}` (lines 357–367, 555, 588–591): `GameTheory.augPseudoGrad`,
  `GameTheory.augPseudoGrad_def`, `GameTheory.augPseudoGrad_apply`,
  `GameTheory.augPseudoGrad_diag`, `GameTheory.augPseudoGrad_of_ne`,
  `GameTheory.inner_augPseudoGrad_replicateRowMatrix`,
  `GameTheory.inner_augPseudoGrad_replicateRowMatrix_sub`,
  `GameTheory.inner_augPseudoGrad_eqStar_nonneg`,
  `GameTheory.mul_norm_sub_sq_le_inner_augPseudoGrad`.
- `Algorithm 1` and `\label{eq:compactAlg}` (lines 378–405): `GameTheory.admCompactStep`,
  `GameTheory.admCompactStep_def`, `GameTheory.admSeq`, `GameTheory.admSeq_zero`,
  `GameTheory.admSeq_one`, `GameTheory.admSeq_succ_succ`, `GameTheory.admHatSeq`,
  `GameTheory.admHatSeq_def`, `GameTheory.admSeq_one_eq_admHatSeq_zero`,
  `GameTheory.admSeq_succ_of_pos`, `GameTheory.admLocalStep`, `GameTheory.admLocalStep_def`,
  `GameTheory.admLocalSeq`, `GameTheory.admLocalHatSeq`, `GameTheory.admLocalHatSeq_def`,
  `GameTheory.admLocalSeq_eq_admSeq`, `GameTheory.admSeq_mem_augActionSet`,
  `GameTheory.admSeq_mem_fullActionSet`, `GameTheory.admHatSeq_mem_fullActionSet`,
  `GameTheory.consensusMatrix_admSeq_mem_fullActionSet`.
- `\label{lem:Lip}` (lines 411–415): `GameTheory.norm_augPseudoGrad_sub_le`,
  `GameTheory.lipschitzOnWith_augPseudoGrad`, `GameTheory.norm_augPseudoGrad_sub_le_of_isGlobal`,
  `GameTheory.lipschitzWith_augPseudoGrad_of_isGlobal`,
  `GameTheory.mu_le_pseudoGradLipConst_of_isGlobal`,
  `GameTheory.pseudoGradLipConst_pos_of_isGlobal`.

## Formalization notes

See `README.md#formalization-notes` for the distinction between local coordinatewise Lipschitz
regularity on $\Omega_a$ (`GameTheory.lipschitzOnWith_augPseudoGrad`) and global coordinatewise
Lipschitz regularity or full-action initialization (`GameTheory.fullActionSet`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open GameTheory

namespace Papers.arxiv_2310_15384

private lemma matrix_norm_sq_eq_sum_sq' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-! ### 1. Augmented Action Set and Entrywise Matrix Projection -/

section AugmentedActionSet

/-- The augmented action set $\Omega_a = \{\mathbf{x} \in \mathbb{R}^{n\times n} \mid
\mathrm{diag}(\mathbf{x}) \in \Omega\}$, imposing player $i$'s constraint $\Omega_i$ on the
diagonal entry $X_{ii}$ and leaving off-diagonal entries unconstrained in $\mathbb{R}$. -/
def augActionSet {n : ℕ} (Ω : Fin n → Set ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ i : Fin n, X i i ∈ Ω i}

/-- Definitional unfolding of `GameTheory.augActionSet`. -/
theorem augActionSet_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    augActionSet Ω = {X | ∀ i : Fin n, X i i ∈ Ω i} :=
  rfl

@[simp, grind =]
theorem mem_augActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ augActionSet Ω ↔ ∀ i : Fin n, X i i ∈ Ω i :=
  Iff.rfl

/-- Extraction of the diagonal vector $\mathrm{diag}(X) \in \mathbb{R}^n$ of a square matrix. -/
def diagVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ X i i)

/-- Definitional unfolding of `GameTheory.diagVec`. -/
theorem diagVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    diagVec X = WithLp.toLp 2 (fun i ↦ X i i) :=
  rfl

@[simp, grind =]
theorem diagVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    diagVec X i = X i i :=
  rfl

@[simp]
theorem diagVec_replicateRowMatrix {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    diagVec (replicateRowMatrix v) = v := by
  ext i
  rw [diagVec_apply, replicateRowMatrix_apply]

/-- Membership of `diagVec X` in `piLpStrategySet Ω` is equivalent to membership of `X` in
`augActionSet Ω`. -/
theorem diagVec_mem_piLpStrategySet_iff {n : ℕ} {Ω : Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    diagVec X ∈ piLpStrategySet Ω ↔ X ∈ augActionSet Ω :=
  Iff.rfl

/-- Membership of a consensus matrix `replicateRowMatrix v` in `augActionSet Ω` is equivalent to
membership of `v` in `piLpStrategySet Ω`. -/
theorem replicateRowMatrix_mem_augActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    replicateRowMatrix v ∈ augActionSet Ω ↔ v ∈ piLpStrategySet Ω := by
  simp only [mem_augActionSet_iff, replicateRowMatrix_apply, mem_piLpStrategySet_iff]

/-- If every player's action set $\Omega_i$ is nonempty, then `augActionSet Ω` is nonempty. -/
theorem nonempty_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) :
    (augActionSet Ω).Nonempty :=
  ⟨Matrix.of fun i _ ↦ (hne i).choose, fun i ↦ (hne i).choose_spec⟩

/-- A restricted strongly monotone game has nonempty player action sets $\Omega_i$ (witnessed by
the Nash equilibrium `xStar`). -/
theorem IsRestrictedStronglyMonotoneGame.nonempty_actionSets {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar) : ∀ i, (Ω i).Nonempty :=
  fun i ↦ ⟨xStar i, Papers.arxiv_2310_15384.IsCostNashEquilibriumOn.mem
    hrsm.isCostNashEquilibriumOn i⟩

/-- The augmented action set `augActionSet Ω` of a restricted strongly monotone game is nonempty. -/
theorem IsRestrictedStronglyMonotoneGame.nonempty_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar) : (augActionSet Ω).Nonempty :=
  Papers.arxiv_2310_15384.nonempty_augActionSet hrsm.nonempty_actionSets

/-- The consensus equilibrium matrix `replicateRowMatrix xStar` lies in `augActionSet Ω`. -/
theorem IsRestrictedStronglyMonotoneGame.replicateRowMatrix_mem_augActionSet {n : ℕ}
    {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar) :
    replicateRowMatrix xStar ∈ augActionSet Ω :=
  replicateRowMatrix_mem_augActionSet_iff.mpr
    (Papers.arxiv_2310_15384.IsCostNashEquilibriumOn.mem_piLpStrategySet
      hrsm.isCostNashEquilibriumOn)

/-- If every player's action set $\Omega_i$ is closed in $\mathbb{R}$, then `augActionSet Ω` is
closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsClosed (augActionSet Ω) := by
  have heq : augActionSet Ω =
      ⋂ i : Fin n, (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i i) ⁻¹' Ω i := by
    ext X
    simp only [mem_augActionSet_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (hclosed i).preimage ((continuous_apply i).comp (continuous_apply i))

/-- If every player's action set $\Omega_i$ is convex over $\mathbb{R}$, then `augActionSet Ω` is
convex over $\mathbb{R}$. -/
theorem convex_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hconv : ∀ i, Convex ℝ (Ω i)) :
    Convex ℝ (augActionSet Ω) :=
  fun _ hX _ hY _ _ ha hb hab i ↦ hconv i (hX i) (hY i) ha hb hab

/-- Entrywise characterization of the Frobenius projection onto `augActionSet Ω`: it projects each
diagonal entry $Z_{ii}$ onto $\Omega_i$ via `hilbertProjection` and preserves every off-diagonal
entry $Z_{ij}$ ($i \ne j$). -/
theorem matrixProjection_augActionSet_apply {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
      (convex_augActionSet hconv) Z i j =
      if i = j then
        hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i) (Z i i)
      else Z i j := by
  let Q := matrixProjection (augActionSet Ω) (nonempty_augActionSet hne)
    (isClosed_augActionSet hclosed) (convex_augActionSet hconv) Z
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦
    if r = s then
      hilbertProjection (Ω r) (hne r) (hclosed r).isComplete (hconv r) (Z r r)
    else Z r s
  have hP_mem : P ∈ augActionSet Ω := fun r ↦ by
    simp only [P, Matrix.of_apply, ↓reduceIte]
    exact hilbertProjection_mem (Ω r) (hne r) (hclosed r).isComplete (hconv r) (Z r r)
  have hQ_mem : Q ∈ augActionSet Ω :=
    matrixProjection_mem (augActionSet Ω) (nonempty_augActionSet hne)
      (isClosed_augActionSet hclosed) (convex_augActionSet hconv) Z
  have h₁ : ⟪Z - P, Q - P⟫_ℝ ≤ 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_nonpos fun r _ ↦ Finset.sum_nonpos fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.sub_apply, P, Matrix.of_apply, ↓reduceIte]
      have hinner := inner_hilbertProjection_le_zero (hne r) (hclosed r).isComplete (hconv r)
        (Z r r) (hQ_mem r)
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
    · simp only [Matrix.sub_apply, P, Matrix.of_apply, hrs, ↓reduceIte, sub_self, zero_mul,
        le_refl]
  have h₂ : ⟪Z - Q, P - Q⟫_ℝ ≤ 0 :=
    inner_matrixProjection_le_zero (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
      (convex_augActionSet hconv) Z hP_mem
  have hneg : Q - P = -(P - Q) := by abel
  rw [hneg, inner_neg_right] at h₁
  have hsub : (Z - Q) - (Z - P) = P - Q := by abel
  have hself : ⟪P - Q, P - Q⟫_ℝ ≤ 0 := by
    calc ⟪P - Q, P - Q⟫_ℝ
        = ⟪(Z - Q) - (Z - P), P - Q⟫_ℝ := by rw [hsub]
      _ = ⟪Z - Q, P - Q⟫_ℝ - ⟪Z - P, P - Q⟫_ℝ := inner_sub_left _ _ _
      _ ≤ 0 := by linarith
  have hPQ : P = Q := sub_eq_zero.mp (real_inner_self_nonpos.mp hself)
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hPQ.symm
  simpa [P, Q] using hij

/-- Diagonal entries of `matrixProjection (augActionSet Ω)` are the scalar Hilbert projections
onto $\Omega_i$. -/
@[simp]
theorem matrixProjection_augActionSet_diag {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
      (convex_augActionSet hconv) Z i i =
      hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i) (Z i i) := by
  simp only [matrixProjection_augActionSet_apply hne hclosed hconv Z i i, ↓reduceIte]

/-- Off-diagonal entries of `matrixProjection (augActionSet Ω)` equal those of the input matrix. -/
@[simp]
theorem matrixProjection_augActionSet_of_ne {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (Z : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
      (convex_augActionSet hconv) Z i j = Z i j := by
  simp only [matrixProjection_augActionSet_apply hne hclosed hconv Z i j, hij, ↓reduceIte]

/-- The full-feasibility estimation set $\{X \in \mathbb{R}^{n\times n} \mid \forall i\, j,\;
X_{ij} \in \Omega_j\}$, requiring every player's estimate of player $j$'s action to remain in
$\Omega_j$. -/
def fullActionSet {n : ℕ} (Ω : Fin n → Set ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ i j : Fin n, X i j ∈ Ω j}

/-- Definitional unfolding of `GameTheory.fullActionSet`. -/
theorem fullActionSet_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    fullActionSet Ω = {X | ∀ i j : Fin n, X i j ∈ Ω j} :=
  rfl

@[simp, grind =]
theorem mem_fullActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ fullActionSet Ω ↔ ∀ i j : Fin n, X i j ∈ Ω j :=
  Iff.rfl

/-- Every matrix in `fullActionSet Ω` belongs to `augActionSet Ω`. -/
theorem fullActionSet_subset_augActionSet {n : ℕ} (Ω : Fin n → Set ℝ) :
    fullActionSet Ω ⊆ augActionSet Ω :=
  fun _ hX i ↦ hX i i

/-- A consensus matrix `replicateRowMatrix v` belongs to `fullActionSet Ω` if and only if
`v ∈ piLpStrategySet Ω`. -/
theorem replicateRowMatrix_mem_fullActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    replicateRowMatrix v ∈ fullActionSet Ω ↔ v ∈ piLpStrategySet Ω :=
  ⟨fun h j ↦ by
    have := h j j
    simpa only [replicateRowMatrix_apply] using this,
   fun h _ j ↦ by simpa only [replicateRowMatrix_apply] using h j⟩

/-- Left multiplication by a row-stochastic matrix `W` preserves `fullActionSet Ω` when each
action set $\Omega_j$ is convex. -/
theorem mul_mem_fullActionSet_of_rowStochastic {n : ℕ} {Ω : Fin n → Set ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ fullActionSet Ω)
    (hconv : ∀ i, Convex ℝ (Ω i)) :
    W * X ∈ fullActionSet Ω := by
  intro i j
  rw [Matrix.mul_apply]
  simpa only [smul_eq_mul] using
    (hconv j).sum_mem (fun k _ ↦ Matrix.nonneg_of_mem_rowStochastic hW)
      (Matrix.sum_row_of_mem_rowStochastic hW i) (fun k _ ↦ hX k j)

/-- Columnwise averaging `consensusMatrix` preserves `fullActionSet Ω` when `n ≠ 0` and each
$\Omega_j$ is convex. -/
theorem consensusMatrix_mem_fullActionSet {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ fullActionSet Ω)
    (hconv : ∀ i, Convex ℝ (Ω i)) :
    consensusMatrix X ∈ fullActionSet Ω := by
  intro i j
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_w : ∑ _ : Fin n, ((1 : ℝ) / n) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmem := (hconv j).sum_mem (fun k _ ↦ by positivity) hsum_w (fun k _ ↦ hX k j)
  simp only [smul_eq_mul, one_div, ← div_eq_inv_mul, ← Finset.sum_div] at hmem
  rw [consensusMatrix_apply]
  exact hmem

/-- `matrixProjection (augActionSet Ω)` sends any matrix whose off-diagonal entries $Z_{ij}$
($i \ne j$) already lie in $\Omega_j$ into `fullActionSet Ω`. -/
theorem matrixProjection_augActionSet_mem_fullActionSet_of_offDiag {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ∀ i j : Fin n, i ≠ j → Z i j ∈ Ω j) :
    matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
      (convex_augActionSet hconv) Z ∈ fullActionSet Ω := by
  intro i j
  rw [matrixProjection_augActionSet_apply hne hclosed hconv Z i j]
  split_ifs with hij
  · subst hij
    exact hilbertProjection_mem (Ω i) (hne i) (hclosed i).isComplete (hconv i) (Z i i)
  · exact hZ i j hij

end AugmentedActionSet

/-! ### 2. Augmented Pseudo-Gradient Estimation -/

section AugmentedPseudoGrad

/-- The augmented pseudo-gradient estimation $\mathbf{F}(\mathbf{x}) \in \mathbb{R}^{n\times n}$
with diagonal entries $\mathbf{F}(\mathbf{x})_{ii} = \nabla_i J_i(x_{(i)})$ and zero off-diagonal
entries. -/
noncomputable def augPseudoGrad {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ partialDerivJ J i (X i))

/-- Definitional unfolding of `GameTheory.augPseudoGrad`. -/
theorem augPseudoGrad_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    augPseudoGrad J X = Matrix.diagonal (fun i ↦ partialDerivJ J i (X i)) :=
  rfl

@[simp, grind =]
theorem augPseudoGrad_apply {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    augPseudoGrad J X i j = if i = j then partialDerivJ J i (X i) else 0 := by
  rw [augPseudoGrad_def, Matrix.diagonal_apply]

/-- Diagonal entries of `augPseudoGrad J X`. -/
theorem augPseudoGrad_diag {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    augPseudoGrad J X i i = partialDerivJ J i (X i) := by
  simp

/-- Off-diagonal entries of `augPseudoGrad J X` vanish. -/
theorem augPseudoGrad_of_ne {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    augPseudoGrad J X i j = 0 := by
  simp [hij]

/-- Frobenius inner product of `augPseudoGrad J (replicateRowMatrix u)` against
`X - replicateRowMatrix v` collapses to the vector inner product against `diagVec X - v`. -/
theorem inner_augPseudoGrad_replicateRowMatrix {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪augPseudoGrad J (replicateRowMatrix u), X - replicateRowMatrix v⟫_ℝ =
      ⟪pseudoGradient J u, diagVec X - v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, inner_pseudoGradient_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hrow : (replicateRowMatrix u) i = WithLp.ofLp u := by
      ext j
      simp [replicateRowMatrix_apply]
    simp only [augPseudoGrad_diag, Matrix.sub_apply, replicateRowMatrix_apply, PiLp.sub_apply,
      diagVec_apply, hrow]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Frobenius inner product of the difference `augPseudoGrad J (replicateRowMatrix u) -
augPseudoGrad J (replicateRowMatrix v)` against `replicateRowMatrix u - replicateRowMatrix v`
equals the vector pseudo-gradient pairing. -/
theorem inner_augPseudoGrad_replicateRowMatrix_sub {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪augPseudoGrad J (replicateRowMatrix u) - augPseudoGrad J (replicateRowMatrix v),
        replicateRowMatrix u - replicateRowMatrix v⟫_ℝ =
      ⟪pseudoGradient J u - pseudoGradient J v, u - v⟫_ℝ := by
  rw [inner_sub_left, inner_sub_left,
    inner_augPseudoGrad_replicateRowMatrix, inner_augPseudoGrad_replicateRowMatrix,
    diagVec_replicateRowMatrix]

/-- First-order variational inequality for `augPseudoGrad` at a Nash equilibrium `xStar` of a
convex game over all `X ∈ augActionSet Ω`. -/
theorem inner_augPseudoGrad_eqStar_nonneg {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ augActionSet Ω) :
    0 ≤ ⟪augPseudoGrad J (replicateRowMatrix xStar), X - replicateRowMatrix xStar⟫_ℝ := by
  rw [inner_augPseudoGrad_replicateRowMatrix]
  exact ((isCostNashEquilibriumOn_iff_forall_inner_nonneg hconv).mp hxStar).2
    (diagVec X) (diagVec_mem_piLpStrategySet_iff.mpr hX)

/-- On consensus matrices, `augPseudoGrad J` inherits $(\mu / n)$-restricted strong monotonicity at
`replicateRowMatrix xStar` with respect to the Frobenius inner product. -/
theorem mul_norm_sub_sq_le_inner_augPseudoGrad {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar) (u : EuclideanSpace ℝ (Fin n)) :
    (μ / n) * ‖replicateRowMatrix u - replicateRowMatrix xStar‖ ^ 2 ≤
      ⟪augPseudoGrad J (replicateRowMatrix u) - augPseudoGrad J (replicateRowMatrix xStar),
        replicateRowMatrix u - replicateRowMatrix xStar⟫_ℝ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [norm_replicateRowMatrix_sub_sq, inner_augPseudoGrad_replicateRowMatrix_sub,
    ← mul_assoc, div_mul_cancel₀ _ hn]
  exact hrsm.mul_norm_sub_sq_le_inner u

end AugmentedPseudoGrad

/-! ### 3. Lipschitz Continuity of `augPseudoGrad` -/

section AugPseudoGradLipschitz

/-- Pointwise Frobenius Lipschitz bound for `augPseudoGrad J` on `augActionSet Ω` under
`IsCoordLipschitzGame Ω J L_self L_opp`. -/
theorem norm_augPseudoGrad_sub_le {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ augActionSet Ω) (hY : Y ∈ augActionSet Ω) :
    ‖augPseudoGrad J X - augPseudoGrad J Y‖ ≤ pseudoGradLipConst L_self L_opp * ‖X - Y‖ := by
  set L : ℝ := pseudoGradLipConst L_self L_opp
  have hL : 0 ≤ L := pseudoGradLipConst_nonneg L_self L_opp
  have hsq : ‖augPseudoGrad J X - augPseudoGrad J Y‖ ^ 2 ≤ (L * ‖X - Y‖) ^ 2 := by
    rw [matrix_norm_sq_eq_sum_sq', mul_pow, matrix_norm_sq_eq_sum_sq', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag_only : ∑ j : Fin n, ((augPseudoGrad J X - augPseudoGrad J Y) i j) ^ 2 =
        (partialDerivJ J i (X i) - partialDerivJ J i (Y i)) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag_only, ← sq_abs]
    calc |partialDerivJ J i (X i) - partialDerivJ J i (Y i)| ^ 2
        ≤ (L_self i ^ 2 + L_opp i ^ 2) * ∑ j : Fin n, (X i j - Y i j) ^ 2 :=
          abs_partialDerivJ_sub_le hlip i (hX i) (hY i)
      _ ≤ L ^ 2 * ∑ j : Fin n, ((X - Y) i j) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (sq_add_sq_le_pseudoGradLipConst_sq L_self L_opp i)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (augPseudoGrad J X - augPseudoGrad J Y),
    mul_nonneg hL (norm_nonneg (X - Y))]

/-- `augPseudoGrad J` is `L`-Lipschitz continuous on `augActionSet Ω` under
`IsCoordLipschitzGame Ω J L_self L_opp`. -/
theorem lipschitzOnWith_augPseudoGrad {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp) :
    LipschitzOnWith (Real.toNNReal (pseudoGradLipConst L_self L_opp))
      (augPseudoGrad J) (augActionSet Ω) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro X hX Y hY
  rw [Real.coe_toNNReal _ (pseudoGradLipConst_nonneg L_self L_opp)]
  exact norm_augPseudoGrad_sub_le hlip hX hY

/-- Global Frobenius Lipschitz bound for `augPseudoGrad J` on all of `Matrix (Fin n) (Fin n) ℝ`
under `IsGlobalCoordLipschitzGame J L_self L_opp`. -/
theorem norm_augPseudoGrad_sub_le_of_isGlobal {n : ℕ} [NeZero n]
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖augPseudoGrad J X - augPseudoGrad J Y‖ ≤ pseudoGradLipConst L_self L_opp * ‖X - Y‖ :=
  norm_augPseudoGrad_sub_le hlip (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-- `augPseudoGrad J` is globally `L`-Lipschitz continuous on `Matrix (Fin n) (Fin n) ℝ` under
`IsGlobalCoordLipschitzGame J L_self L_opp`. -/
theorem lipschitzWith_augPseudoGrad_of_isGlobal {n : ℕ} [NeZero n]
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp) :
    LipschitzWith (Real.toNNReal (pseudoGradLipConst L_self L_opp)) (augPseudoGrad J) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  rw [Real.coe_toNNReal _ (pseudoGradLipConst_nonneg L_self L_opp)]
  exact norm_augPseudoGrad_sub_le_of_isGlobal hlip X Y

/-- Under global coordinatewise Lipschitz regularity and restricted strong monotonicity with
modulus $\mu$, $\mu \le L$ holds unconditionally for `n ≠ 0` without assuming nontriviality of
$\Omega$. -/
theorem mu_le_pseudoGradLipConst_of_isGlobal {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp) :
    μ ≤ pseudoGradLipConst L_self L_opp := by
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Function.update (WithLp.ofLp xStar) 0 (xStar 0 + 1))
  have hu_sub_sq : ‖u - xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (0 : Fin n)]
    · simp [u]
    · intro j _ hj0
      simp [u, Function.update_of_ne hj0]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin n)) h0
  have hu_inner :
      inner ℝ (pseudoGradient J u - pseudoGradient J xStar) (u - xStar) =
        partialDerivJ J 0 (WithLp.ofLp u) - partialDerivJ J 0 (WithLp.ofLp xStar) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin n)]
    · simp [u, RCLike.inner_apply]
    · intro j _ hj0
      simp [u, Function.update_of_ne hj0]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin n)) h0
  have hmono := hrsm.mul_norm_sub_sq_le_inner u
  rw [hu_sub_sq, mul_one, hu_inner] at hmono
  have hlip0 :
      |partialDerivJ J 0 (WithLp.ofLp u) - partialDerivJ J 0 (WithLp.ofLp xStar)| ≤
        L_self 0 := by
    have hself := (hlip.isCoordLipschitzGame (fun _ ↦ Set.univ)).lip_self 0 (WithLp.ofLp xStar)
      (Set.mem_univ _) (Set.mem_univ _) (u := xStar 0 + 1) (v := xStar 0)
    rw [Function.update_eq_self] at hself
    simpa [u] using hself
  have hmu_le_self : μ ≤ L_self 0 := hmono.trans ((le_abs_self _).trans hlip0)
  have hself_le : L_self 0 ≤ Real.sqrt (L_self 0 ^ 2 + L_opp 0 ^ 2) :=
    (Real.sqrt_sq (hlip.nonneg_self 0)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  exact (hmu_le_self.trans hself_le).trans
    (sqrt_sq_add_sq_le_pseudoGradLipConst L_self L_opp 0)

/-- Strict positivity $0 < L$ holds unconditionally for `n ≠ 0` under restricted strong
monotonicity and global coordinatewise Lipschitz regularity. -/
theorem pseudoGradLipConst_pos_of_isGlobal {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp) :
    0 < pseudoGradLipConst L_self L_opp :=
  hrsm.mu_pos.trans_le (mu_le_pseudoGradLipConst_of_isGlobal hrsm hlip)

end AugPseudoGradLipschitz

/-! ### 4. Accelerated Direct Method (`Algorithm 1` and Compact Form) -/

section AcceleratedDirectMethod

/-- Single compact update step of the Accelerated Direct Method computing $\mathbf{x}^{k+1}$ from
$\mathbf{x}^{k-1}$ and $\mathbf{x}^k$ via $\mathcal{P}_{\Omega_a}[\hat{\mathbf{x}}^k -
\alpha(\mathbf{F}(\hat{\mathbf{x}}^k) + \lambda(\mathbf{F}(\mathbf{x}^k) -
\mathbf{F}(\hat{\mathbf{x}}^{k-1})))]$. -/
noncomputable def admCompactStep {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X_prev X_curr : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Xhat_prev := W * X_prev
  let Xhat_curr := W * X_curr
  matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
    (convex_augActionSet hconv)
    (Xhat_curr - α • (augPseudoGrad J Xhat_curr +
      lam • (augPseudoGrad J X_curr - augPseudoGrad J Xhat_prev)))

/-- Definitional unfolding of `GameTheory.admCompactStep`. -/
theorem admCompactStep_def {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X_prev X_curr : Matrix (Fin n) (Fin n) ℝ) :
    admCompactStep Ω hne hclosed hconv J W α lam X_prev X_curr =
      matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
        (convex_augActionSet hconv)
        (W * X_curr - α • (augPseudoGrad J (W * X_curr) +
          lam • (augPseudoGrad J X_curr - augPseudoGrad J (W * X_prev)))) :=
  rfl

/-- Sequence of estimation matrices $\{\mathbf{x}^k\}_{k \ge 0}$ generated by the compact form
of the Accelerated Direct Method starting from $\mathbf{x}^0$, with $\mathbf{x}^1 =
W\mathbf{x}^0$. -/
noncomputable def admSeq {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => X0
  | 1 => W * X0
  | k + 2 =>
      admCompactStep Ω hne hclosed hconv J W α lam
        (admSeq Ω hne hclosed hconv J W α lam X0 k)
        (admSeq Ω hne hclosed hconv J W α lam X0 (k + 1))

@[simp]
theorem admSeq_zero {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X0 0 = X0 :=
  rfl

@[simp]
theorem admSeq_one {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X0 1 = W * X0 :=
  rfl

@[simp]
theorem admSeq_succ_succ {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    admSeq Ω hne hclosed hconv J W α lam X0 (k + 2) =
      admCompactStep Ω hne hclosed hconv J W α lam
        (admSeq Ω hne hclosed hconv J W α lam X0 k)
        (admSeq Ω hne hclosed hconv J W α lam X0 (k + 1)) :=
  rfl

/-- Sequence of communicated average matrices $\hat{\mathbf{x}}^k = W\mathbf{x}^k$ along the
Accelerated Direct Method. -/
noncomputable def admHatSeq {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  W * admSeq Ω hne hclosed hconv J W α lam X0 k

/-- Definitional unfolding of `GameTheory.admHatSeq`. -/
theorem admHatSeq_def {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    admHatSeq Ω hne hclosed hconv J W α lam X0 k =
      W * admSeq Ω hne hclosed hconv J W α lam X0 k :=
  rfl

/-- Initialization identity $\mathbf{x}^1 = \hat{\mathbf{x}}^0$. -/
theorem admSeq_one_eq_admHatSeq_zero {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X0 1 =
      admHatSeq Ω hne hclosed hconv J W α lam X0 0 :=
  rfl

/-- Compact recurrence $\mathbf{x}^{t+1} = \mathcal{P}_{\Omega_a}[\hat{\mathbf{x}}^t -
\alpha(\mathbf{F}(\hat{\mathbf{x}}^t) + \lambda(\mathbf{F}(\mathbf{x}^t) -
\mathbf{F}(\hat{\mathbf{x}}^{t-1})))]$ for every step $t \ge 1$. -/
theorem admSeq_succ_of_pos {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (ht : 1 ≤ t) :
    admSeq Ω hne hclosed hconv J W α lam X0 (t + 1) =
      matrixProjection (augActionSet Ω) (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
        (convex_augActionSet hconv)
        (admHatSeq Ω hne hclosed hconv J W α lam X0 t -
          α • (augPseudoGrad J (admHatSeq Ω hne hclosed hconv J W α lam X0 t) +
            lam • (augPseudoGrad J (admSeq Ω hne hclosed hconv J W α lam X0 t) -
              augPseudoGrad J (admHatSeq Ω hne hclosed hconv J W α lam X0 (t - 1))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, admSeq_succ_succ, admCompactStep_def, admHatSeq_def, admHatSeq_def]

/-- Every iterate $\mathbf{x}^k$ with $k \ge 2$ belongs to `augActionSet Ω`. -/
theorem admSeq_mem_augActionSet {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 2 ≤ k) :
    admSeq Ω hne hclosed hconv J W α lam X0 k ∈ augActionSet Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [admSeq_succ_succ, admCompactStep_def]
  exact matrixProjection_mem _ _ _ _ _

/-- When $W$ is row-stochastic, each $\Omega_j$ is convex, and $\mathbf{x}^0 \in
\mathrm{fullActionSet}\ \Omega$, every iterate $\mathbf{x}^k$ ($k \ge 0$) remains in
`fullActionSet Ω`. -/
theorem admSeq_mem_fullActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) (α lam : ℝ) {X0 : Matrix (Fin n) (Fin n) ℝ}
    (hX0 : X0 ∈ fullActionSet Ω) :
    ∀ k : ℕ, admSeq Ω hne hclosed hconv J W α lam X0 k ∈ fullActionSet Ω := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact hX0
    | 1 => exact mul_mem_fullActionSet_of_rowStochastic hW hX0 hconv
    | p + 2 =>
      rw [admSeq_succ_succ, admCompactStep_def]
      refine matrixProjection_augActionSet_mem_fullActionSet_of_offDiag hne hclosed hconv
        fun i j hij ↦ ?_
      have hhat : W * admSeq Ω hne hclosed hconv J W α lam X0 (p + 1) ∈ fullActionSet Ω :=
        mul_mem_fullActionSet_of_rowStochastic hW (ih (p + 1) (by omega)) hconv
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, augPseudoGrad_of_ne _ _ hij,
        sub_self, smul_zero, add_zero, sub_zero]
      exact hhat i j

/-- When $W$ is row-stochastic, each $\Omega_j$ is convex, and $\mathbf{x}^0 \in
\mathrm{fullActionSet}\ \Omega$, every communicated iterate $\hat{\mathbf{x}}^k$ ($k \ge 0$)
remains in `fullActionSet Ω`. -/
theorem admHatSeq_mem_fullActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) (α lam : ℝ) {X0 : Matrix (Fin n) (Fin n) ℝ}
    (hX0 : X0 ∈ fullActionSet Ω) (k : ℕ) :
    admHatSeq Ω hne hclosed hconv J W α lam X0 k ∈ fullActionSet Ω :=
  mul_mem_fullActionSet_of_rowStochastic hW
    (admSeq_mem_fullActionSet hne hclosed hconv J hW α lam hX0 k) hconv

/-- When `n ≠ 0`, $W$ is row-stochastic, each $\Omega_j$ is convex, and $\mathbf{x}^0 \in
\mathrm{fullActionSet}\ \Omega$, every consensus iterate $\mathbf{x}^k_\parallel$ ($k \ge 0$)
remains in `fullActionSet Ω`. -/
theorem consensusMatrix_admSeq_mem_fullActionSet {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) (α lam : ℝ) {X0 : Matrix (Fin n) (Fin n) ℝ}
    (hX0 : X0 ∈ fullActionSet Ω) (k : ℕ) :
    consensusMatrix (admSeq Ω hne hclosed hconv J W α lam X0 k) ∈ fullActionSet Ω :=
  consensusMatrix_mem_fullActionSet
    (admSeq_mem_fullActionSet hne hclosed hconv J hW α lam hX0 k) hconv

/-- Distributed player-by-player update step of Algorithm 1: each player $i$ communicates with its
graph neighbors `neighborSet A i` to compute $\hat{x}_{(i)}^k$ and $\hat{x}_{(i)}^{k-1}$, projects
its own coordinate update onto $\Omega_i$, and sets $\tilde{x}_{(i)\ell}^{k+1} =
\hat{x}_{(i)\ell}^k$ for $\ell \ne i$. -/
noncomputable def admLocalStep {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X_prev X_curr : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i ℓ ↦
    let xhat_prev : Fin n → ℝ :=
      ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_prev j)
    let xhat_curr : Fin n → ℝ :=
      ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_curr j)
    if i = ℓ then
      hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i)
        (xhat_curr i - α * (partialDerivJ J i xhat_curr +
          lam * (partialDerivJ J i (X_curr i) - partialDerivJ J i xhat_prev)))
    else xhat_curr ℓ

/-- Definitional unfolding of `GameTheory.admLocalStep`. -/
theorem admLocalStep_def {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X_prev X_curr : Matrix (Fin n) (Fin n) ℝ) :
    admLocalStep A Ω hne hclosed hconv J W α lam X_prev X_curr =
      Matrix.of fun i ℓ ↦
        let xhat_prev : Fin n → ℝ :=
          ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_prev j)
        let xhat_curr : Fin n → ℝ :=
          ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_curr j)
        if i = ℓ then
          hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i)
            (xhat_curr i - α * (partialDerivJ J i xhat_curr +
              lam * (partialDerivJ J i (X_curr i) - partialDerivJ J i xhat_prev)))
        else xhat_curr ℓ :=
  rfl

/-- Sequence of estimation matrices $\{\mathbf{x}^k\}_{k \ge 0}$ generated by the local
neighbor-communication implementation of Algorithm 1. -/
noncomputable def admLocalSeq {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => X0
  | 1 => Matrix.of fun i ↦ ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X0 j)
  | k + 2 =>
      admLocalStep A Ω hne hclosed hconv J W α lam
        (admLocalSeq A Ω hne hclosed hconv J W α lam X0 k)
        (admLocalSeq A Ω hne hclosed hconv J W α lam X0 (k + 1))

/-- Neighbor-sum communicated row vectors $\hat{x}_{(i)}^k = \sum_{j \in \mathcal{N}_i}
w_{ij} x_{(j)}^k$ in Algorithm 1. -/
noncomputable def admLocalHatSeq {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i ↦
    ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i),
      (W i j) • (admLocalSeq A Ω hne hclosed hconv J W α lam X0 k j)

/-- Definitional unfolding of `GameTheory.admLocalHatSeq`. -/
theorem admLocalHatSeq_def {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    admLocalHatSeq A Ω hne hclosed hconv J W α lam X0 k =
      Matrix.of fun i ↦
        ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i),
          (W i j) • (admLocalSeq A Ω hne hclosed hconv J W α lam X0 k j) :=
  rfl

private lemma admLocalStep_eq_admCompactStep {n : ℕ} {A : Set (Sym2 (Fin n))}
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W)
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (α lam : ℝ) (X_prev X_curr : Matrix (Fin n) (Fin n) ℝ) :
    admLocalStep A Ω hne hclosed hconv J W α lam X_prev X_curr =
      admCompactStep Ω hne hclosed hconv J W α lam X_prev X_curr := by
  ext i ℓ
  rw [admLocalStep_def, admCompactStep_def, matrixProjection_augActionSet_apply hne hclosed hconv]
  have hprev :
      (∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_prev j)) = (W * X_prev) i :=
    (mul_row_eq_sum_neighborSet hW X_prev i).symm
  have hcurr :
      (∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X_curr j)) = (W * X_curr) i :=
    (mul_row_eq_sum_neighborSet hW X_curr i).symm
  dsimp only [Matrix.of_apply]
  rw [hprev, hcurr]
  split_ifs with hij
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, augPseudoGrad_diag,
      smul_eq_mul]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, augPseudoGrad_of_ne _ _ hij,
      sub_self, smul_zero, add_zero, sub_zero]

/-- Exact equivalence between the distributed Algorithm 1 sequence `admLocalSeq` and its compact
matrix iteration `admSeq` for every $k \in \mathbb{N}$. -/
theorem admLocalSeq_eq_admSeq {n : ℕ} (A : Set (Sym2 (Fin n)))
    [∀ i : Fin n, DecidablePred (· ∈ neighborSet A i)]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W)
    (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (α lam : ℝ) (X0 : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ,
      admLocalSeq A Ω hne hclosed hconv J W α lam X0 k =
        admSeq Ω hne hclosed hconv J W α lam X0 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 =>
      ext i ℓ
      rw [admSeq_one]
      change (∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X0 j)) ℓ = (W * X0) i ℓ
      rw [← mul_row_eq_sum_neighborSet hW X0 i]
    | p + 2 =>
      change admLocalStep A Ω hne hclosed hconv J W α lam
          (admLocalSeq A Ω hne hclosed hconv J W α lam X0 p)
          (admLocalSeq A Ω hne hclosed hconv J W α lam X0 (p + 1)) =
        admCompactStep Ω hne hclosed hconv J W α lam
          (admSeq Ω hne hclosed hconv J W α lam X0 p)
          (admSeq Ω hne hclosed hconv J W α lam X0 (p + 1))
      rw [ih p (by omega), ih (p + 1) (by omega)]
      exact admLocalStep_eq_admCompactStep hW Ω hne hclosed hconv J α lam _ _

end AcceleratedDirectMethod

end Papers.arxiv_2310_15384
