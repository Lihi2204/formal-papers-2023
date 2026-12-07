module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Vacek, Erin Carson, Kirk M.
   Soodhalter, "The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid
   V-Cycle Methods", arXiv:2306.06182 (v2, arXiv:2306.06182v3), https://arxiv.org/abs/2306.06182,
   DOI: https://doi.org/10.1137/23m1578255, SIAM Journal on Scientific Computing (2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.EnergyOperatorNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid

/-!
# Multilevel Galerkin Hierarchy, Smoothers, and V-Cycle Algorithm

Formalization of Section 2 (multilevel Galerkin hierarchy, pre- and post-smoothing assumptions,
standalone smoother convergence, and Algorithm 1 V-cycle scheme) of Petr Vacek, Erin Carson, and
Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves on the Convergence of
Multigrid V-Cycle Methods* (`arXiv:2306.06182v3`, *SIAM Journal on Scientific Computing*, 2024,
`doi:10.1137/23m1578255`), proved under standard Lean axioms on canonical `Mathlib` and
`PaperLib` matrix carriers.

Levels are indexed by `0, ..., J`, where `0` is the coarsest level and `J` is the finest level;
for `k < J`, `P k : Matrix (I (k + 1)) (I k) ℝ` denotes the prolongation operator from level `k`
to level `k + 1` (written $\mathbf{P}_{k+1}$ in the paper). In Algorithm 1, the restriction step
uses the current level's right-hand side $\vec{f}_j$ inside
$\mathbf{P}_j^{\top}(\vec{f}_j - \mathbf{A}_j \vec{v}^{[1]}_j)$, matching the expansions in
Section 4 rather than the printed subscript $\vec{f}_{j-1}$.

## Main declarations

- **Multilevel Galerkin hierarchy**:
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy`,
  `Papers.arxiv_2306_06182.isGalerkinHierarchy_iff`,
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy.posDef_level`,
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy.mono`,
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy.isSymm_level`,
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy.isUnit_level`,
  `Papers.arxiv_2306_06182.IsGalerkinHierarchy.nonempty_level`.
- **Smoother predicates & standalone monotone convergence**:
  `Papers.arxiv_2306_06182.IsAdmissibleSmoother`,
  `Papers.arxiv_2306_06182.isAdmissibleSmoother_iff`,
  `Papers.arxiv_2306_06182.isAdmissibleSmoother_zero`,
  `Papers.arxiv_2306_06182.IsAdmissibleSmoother.energyOpNorm_one_sub_mul_le_one`,
  `Papers.arxiv_2306_06182.IsContractiveSmoother`,
  `Papers.arxiv_2306_06182.isContractiveSmoother_iff`,
  `Papers.arxiv_2306_06182.IsContractiveSmoother.isAdmissibleSmoother`,
  `Papers.arxiv_2306_06182.affineSmoother`,
  `Papers.arxiv_2306_06182.affineSmoother_sub_eq`,
  `Papers.arxiv_2306_06182.energyNorm_sub_affineSmoother_le`,
  `Papers.arxiv_2306_06182.energyNorm_sub_affineSmoother_lt`.
- **Algorithm 1 V-cycle scheme, iterates & coarse right-hand side**:
  `Papers.arxiv_2306_06182.vCycleStep`,
  `Papers.arxiv_2306_06182.vCycleStep_zero`,
  `Papers.arxiv_2306_06182.vCycleStep_succ`,
  `Papers.arxiv_2306_06182.exactSolveCoarse`,
  `Papers.arxiv_2306_06182.exVCycleStep`,
  `Papers.arxiv_2306_06182.exVCycleIterate`,
  `Papers.arxiv_2306_06182.inVCycleIterate`,
  `Papers.arxiv_2306_06182.inVCycleIterate_exact`,
  `Papers.arxiv_2306_06182.vCycleCoarseRhs`,
  `Papers.arxiv_2306_06182.vCycleStep_congr_solveCoarse`,
  `Papers.arxiv_2306_06182.inVCycleCoarseRhs`,
  `Papers.arxiv_2306_06182.vCycleCoarseRhs_step`.

## Source correspondence

- `ex_article_current.tex` (`arXiv:2306.06182v3`):
  - Section `\label{sec:Vcycle}` & `\label{eq:galerkin_condition}`:
    `IsGalerkinHierarchy`, `isGalerkinHierarchy_iff`, `IsGalerkinHierarchy.posDef_level`,
    `IsGalerkinHierarchy.mono`, `IsGalerkinHierarchy.isSymm_level`,
    `IsGalerkinHierarchy.isUnit_level`, `IsGalerkinHierarchy.nonempty_level`.
  - `\label{eq:smoothing_convergence_Anorms}`, standalone smoother convergence & omitted-smoothing
    relaxation:
    `IsContractiveSmoother`, `IsAdmissibleSmoother`,
    `IsAdmissibleSmoother.energyOpNorm_one_sub_mul_le_one`, `affineSmoother`,
    `affineSmoother_sub_eq`, `energyNorm_sub_affineSmoother_le`,
    `energyNorm_sub_affineSmoother_lt`.
  - Algorithm 1 (`\label{alg:V-cycle}`):
    `vCycleStep`, `vCycleStep_zero`, `vCycleStep_succ`, `exactSolveCoarse`, `exVCycleStep`,
    `exVCycleIterate`, `inVCycleIterate`, `inVCycleIterate_exact`, `vCycleCoarseRhs`,
    `vCycleStep_congr_solveCoarse`, `inVCycleCoarseRhs`, `vCycleCoarseRhs_step`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Multilevel Galerkin Hierarchy and Smoother Predicates -/

section HierarchyAndSmoothers

/-- A `(J + 1)`-level Galerkin multigrid hierarchy `(A_0, ..., A_J)` with prolongation operators
`P k : ℝ^{I k} → ℝ^{I (k + 1)}` (`k < J`): the finest-level matrix `A J` is symmetric positive
definite, each prolongation `P k` has injective column action (full column rank), and each coarse
matrix satisfies the Galerkin condition `A k = (P k)ᵀ * A (k + 1) * P k`. -/
class IsGalerkinHierarchy {I : ℕ → Type*} [∀ k, Fintype (I k)] (J : ℕ)
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) : Prop where
  /-- The finest-level system matrix `A J` is symmetric positive definite. -/
  posDef_finest : (A J).PosDef
  /-- Each prolongation matrix `P k` (`k < J`) has injective column action. -/
  injective_prolongation : ∀ k < J, Function.Injective (P k).mulVec
  /-- Each coarse matrix `A k` (`k < J`) satisfies
  `A k = amgCoarseMatrix (P k)ᵀ (A (k + 1)) (P k)`. -/
  galerkin_eq : ∀ k < J, A k = Matrix.amgCoarseMatrix (P k)ᵀ (A (k + 1)) (P k)

/-- Equivalence characterization of `IsGalerkinHierarchy`. -/
@[simp, grind =]
theorem isGalerkinHierarchy_iff {I : ℕ → Type*} [∀ k, Fintype (I k)] (J : ℕ)
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) :
    IsGalerkinHierarchy J A P ↔
      (A J).PosDef ∧
      (∀ k < J, Function.Injective (P k).mulVec) ∧
      (∀ k < J, A k = Matrix.amgCoarseMatrix (P k)ᵀ (A (k + 1)) (P k)) :=
  ⟨fun h ↦ ⟨h.posDef_finest, h.injective_prolongation, h.galerkin_eq⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every level matrix `A k` (`k ≤ J`) in a Galerkin hierarchy is symmetric positive definite. -/
theorem IsGalerkinHierarchy.posDef_level {I : ℕ → Type*} [∀ k, Fintype (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (h : IsGalerkinHierarchy J A P) (k : ℕ) (hk : k ≤ J) : (A k).PosDef := by
  have hstep : ∀ d m, m + d = J → (A m).PosDef := by
    intro d
    induction d with
    | zero =>
      intro m hmd
      rw [add_zero] at hmd
      subst hmd
      exact h.posDef_finest
    | succ d ih =>
      intro m hmd
      have hmJ : m < J := by omega
      have hsucc : (A (m + 1)).PosDef := ih (m + 1) (by omega)
      rw [h.galerkin_eq m hmJ, ← conjTranspose_eq_transpose_of_trivial]
      exact posDef_amgCoarseMatrix hsucc (h.injective_prolongation m hmJ)
  exact hstep (J - k) k (Nat.add_sub_of_le hk)

/-- Truncating a Galerkin hierarchy of depth `J` to depth `J' ≤ J` preserves
`IsGalerkinHierarchy`. -/
theorem IsGalerkinHierarchy.mono {I : ℕ → Type*} [∀ k, Fintype (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (h : IsGalerkinHierarchy J A P) {J' : ℕ} (hJ' : J' ≤ J) :
    IsGalerkinHierarchy J' A P :=
  ⟨h.posDef_level J' hJ',
    fun k hk ↦ h.injective_prolongation k (lt_of_lt_of_le hk hJ'),
    fun k hk ↦ h.galerkin_eq k (lt_of_lt_of_le hk hJ')⟩

/-- Every level matrix `A k` (`k ≤ J`) in a Galerkin hierarchy is symmetric. -/
theorem IsGalerkinHierarchy.isSymm_level {I : ℕ → Type*} [∀ k, Fintype (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (h : IsGalerkinHierarchy J A P) (k : ℕ) (hk : k ≤ J) : (A k).IsSymm := by
  simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using (h.posDef_level k hk).isHermitian.eq

/-- Every level matrix `A k` (`k ≤ J`) in a Galerkin hierarchy is invertible. -/
theorem IsGalerkinHierarchy.isUnit_level {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (h : IsGalerkinHierarchy J A P) (k : ℕ) (hk : k ≤ J) : IsUnit (A k) :=
  (h.posDef_level k hk).isUnit

/-- If the coarsest index space `I 0` is nonempty, then every level index space `I k` (`k ≤ J`)
in a Galerkin hierarchy is nonempty. -/
theorem IsGalerkinHierarchy.nonempty_level {I : ℕ → Type*} [∀ k, Fintype (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (h : IsGalerkinHierarchy J A P) [Nonempty (I 0)] (k : ℕ) (hk : k ≤ J) : Nonempty (I k) := by
  induction k with
  | zero => infer_instance
  | succ k ih =>
    have hkJ : k < J := hk
    obtain ⟨i₀⟩ := ih (Nat.le_of_succ_le hk)
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h01 : (0 : I k → ℝ) = fun _ ↦ 1 :=
      h.injective_prolongation k hkJ (funext fun x ↦ (hne.false x).elim)
    exact zero_ne_one (congr_fun h01 i₀)

/-- Admissible smoother predicate for a matrix `A`: either `S` is nonsingular with strict
`A`-energy contraction `twoMetricEnergyOpNorm A A (1 - S * A) < 1`, or smoothing is omitted
(`S = 0`). -/
def IsAdmissibleSmoother {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) : Prop :=
  (IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1) ∨ S = 0

/-- Definitional expansion of `IsAdmissibleSmoother`. -/
theorem isAdmissibleSmoother_def {n : Type*} [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) :
    IsAdmissibleSmoother A S =
      ((IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1) ∨ S = 0) := rfl

/-- Equivalence characterization of `IsAdmissibleSmoother`. -/
@[simp, grind =]
theorem isAdmissibleSmoother_iff {n : Type*} [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) :
    IsAdmissibleSmoother A S ↔ (IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1) ∨ S = 0 :=
  Iff.rfl

/-- The zero matrix (`S = 0`, representing omitted smoothing) is always an admissible smoother. -/
theorem isAdmissibleSmoother_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsAdmissibleSmoother A 0 :=
  Or.inr rfl

/-- For a positive definite matrix `A`, any admissible smoother `S` satisfies
`twoMetricEnergyOpNorm A A (1 - S * A) ≤ 1`. -/
theorem IsAdmissibleSmoother.energyOpNorm_one_sub_mul_le_one {n : Type*} [Fintype n]
    [DecidableEq n] {A S : Matrix n n ℝ} (hS : IsAdmissibleSmoother A S) (hA : A.PosDef) :
    twoMetricEnergyOpNorm A A (1 - S * A) ≤ 1 := by
  rcases hS with ⟨_, hlt⟩ | rfl
  · exact hlt.le
  · rw [Matrix.zero_mul, sub_zero]
    exact twoMetricEnergyOpNorm_one_self_le hA

/-- Contractive smoother predicate for `A`: `S` is nonsingular and `1 - S * A` is a strict
contraction in the `A`-energy operator norm (`twoMetricEnergyOpNorm A A (1 - S * A) < 1`). -/
def IsContractiveSmoother {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) : Prop :=
  IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1

/-- Definitional expansion of `IsContractiveSmoother`. -/
theorem isContractiveSmoother_def {n : Type*} [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) :
    IsContractiveSmoother A S = (IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1) := rfl

/-- Equivalence characterization of `IsContractiveSmoother`. -/
@[simp, grind =]
theorem isContractiveSmoother_iff {n : Type*} [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) :
    IsContractiveSmoother A S ↔ IsUnit S ∧ twoMetricEnergyOpNorm A A (1 - S * A) < 1 :=
  Iff.rfl

/-- Every contractive smoother is admissible. -/
theorem IsContractiveSmoother.isAdmissibleSmoother {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℝ} (hS : IsContractiveSmoother A S) : IsAdmissibleSmoother A S :=
  Or.inl hS

end HierarchyAndSmoothers

/-! ### 2. Affine Smoothers, Algorithm 1 V-Cycle Scheme, Iterates, and Coarse RHS -/

section VCycleAlgorithm

/-- Single stationary affine smoothing update `v ↦ v + S *ᵥ (f - A *ᵥ v)`. -/
def affineSmoother {n : Type*} [Fintype n]
    (A S : Matrix n n ℝ) (f v : n → ℝ) : n → ℝ :=
  v + S *ᵥ (f - A *ᵥ v)

/-- Definitional expansion of `affineSmoother`. -/
theorem affineSmoother_def {n : Type*} [Fintype n]
    (A S : Matrix n n ℝ) (f v : n → ℝ) :
    affineSmoother A S f v = v + S *ᵥ (f - A *ᵥ v) := rfl

/-- Coordinatewise evaluation of `affineSmoother`. -/
@[simp, grind =]
theorem affineSmoother_apply {n : Type*} [Fintype n]
    (A S : Matrix n n ℝ) (f v : n → ℝ) (i : n) :
    affineSmoother A S f v i = v i + (S *ᵥ (f - A *ᵥ v)) i := rfl

/-- Omitting smoothing (`S = 0`) leaves the iterate `v` unchanged. -/
@[simp, grind =]
theorem affineSmoother_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (f v : n → ℝ) :
    affineSmoother A 0 f v = v := by
  simp [affineSmoother_def]

/-- Exact-solution error propagation for `affineSmoother`: if `A *ᵥ x = f`, then
`x - affineSmoother A S f v = (1 - S * A) *ᵥ (x - v)`. -/
theorem affineSmoother_sub_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℝ} {f x : n → ℝ} (hx : A *ᵥ x = f) (v : n → ℝ) :
    x - affineSmoother A S f v = (1 - S * A) *ᵥ (x - v) := by
  rw [affineSmoother_def, ← hx, ← mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Difference of two affine smoothing updates with shared right-hand side `f`:
`affineSmoother A S f v₁ - affineSmoother A S f v₂ = (1 - S * A) *ᵥ (v₁ - v₂)`. -/
theorem affineSmoother_sub_affineSmoother {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (f v₁ v₂ : n → ℝ) :
    affineSmoother A S f v₁ - affineSmoother A S f v₂ = (1 - S * A) *ᵥ (v₁ - v₂) := by
  rw [affineSmoother_def, affineSmoother_def, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, mulVec_sub]
  ring

/-- Single-step `A`-energy error bound for an affine smoother as a standalone solver: if
`A.toEuclideanLin x = f`, then
`A.energyNorm (x - v_new) ≤ twoMetricEnergyOpNorm A A (1 - S * A) * A.energyNorm (x - v)`. -/
theorem energyNorm_sub_affineSmoother_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (S : Matrix n n ℝ)
    {f x : EuclideanSpace ℝ n} (hx : A.toEuclideanLin x = f) (v : EuclideanSpace ℝ n) :
    A.energyNorm (x - WithLp.toLp 2 (affineSmoother A S f.ofLp v.ofLp)) ≤
      twoMetricEnergyOpNorm A A (1 - S * A) * A.energyNorm (x - v) := by
  have hx_mul : A *ᵥ x.ofLp = f.ofLp := congr_arg WithLp.ofLp hx
  have herr : x - WithLp.toLp 2 (affineSmoother A S f.ofLp v.ofLp) =
      (1 - S * A).toEuclideanLin (x - v) :=
    WithLp.ofLp_injective 2 (affineSmoother_sub_eq hx_mul v.ofLp)
  rw [herr]
  exact hA.energyNorm_mulVec_le_twoMetricEnergyOpNorm hA (1 - S * A) (x - v)

/-- Strict monotone error reduction in the `A`-energy norm for any contractive smoother applied to
a non-equilibrium iterate `v ≠ x`. -/
theorem energyNorm_sub_affineSmoother_lt {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℝ} (hA : A.PosDef) (hS : IsContractiveSmoother A S)
    {f x v : EuclideanSpace ℝ n} (hx : A.toEuclideanLin x = f) (hne : v ≠ x) :
    A.energyNorm (x - WithLp.toLp 2 (affineSmoother A S f.ofLp v.ofLp)) <
      A.energyNorm (x - v) := by
  have hpos : 0 < A.energyNorm (x - v) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _)
      (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne.symm)))
  calc A.energyNorm (x - WithLp.toLp 2 (affineSmoother A S f.ofLp v.ofLp))
      ≤ twoMetricEnergyOpNorm A A (1 - S * A) * A.energyNorm (x - v) :=
        energyNorm_sub_affineSmoother_le hA S hx v
    _ < 1 * A.energyNorm (x - v) := mul_lt_mul_of_pos_right hS.2 hpos
    _ = A.energyNorm (x - v) := one_mul _

/-- One step of the recursive V-cycle scheme (Algorithm 1), built directly on
`Matrix.localMGVcycle` with Galerkin transpose restriction `(P k)ᵀ`, affine smoothers `M k`,
`N k`, and coarsest-level solver `solveCoarse`. -/
noncomputable def vCycleStep {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarse : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) : EuclideanSpace ℝ (I j) :=
  WithLp.toLp 2
    (Matrix.localMGVcycle A P (fun k ↦ (P k)ᵀ)
      (fun r ↦ (solveCoarse (WithLp.toLp 2 r)).ofLp)
      (fun k fk vk ↦ affineSmoother (A k) (M k) fk vk)
      (fun k fk vk ↦ affineSmoother (A k) (N k) fk vk)
      j v₀.ofLp f.ofLp)

/-- Definitional expansion of `vCycleStep`. -/
theorem vCycleStep_def {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarse : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) :
    vCycleStep A P M N solveCoarse j f v₀ =
      WithLp.toLp 2
        (Matrix.localMGVcycle A P (fun k ↦ (P k)ᵀ)
          (fun r ↦ (solveCoarse (WithLp.toLp 2 r)).ofLp)
          (fun k fk vk ↦ affineSmoother (A k) (M k) fk vk)
          (fun k fk vk ↦ affineSmoother (A k) (N k) fk vk)
          j v₀.ofLp f.ofLp) := rfl

/-- At the coarsest level `j = 0`, `vCycleStep` returns `solveCoarse f`. -/
@[simp, grind =]
theorem vCycleStep_zero {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarse : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (f v₀ : EuclideanSpace ℝ (I 0)) :
    vCycleStep A P M N solveCoarse 0 f v₀ = solveCoarse f :=
  rfl

/-- Recursive step-by-step unfolding of `vCycleStep` at level `j + 1`, matching pre-smoothing
`v₁`, restriction `f_coarse`, recursive coarse solve `v₂`, prolongation `v₃`, and post-smoothing
`v₄` in Algorithm 1. -/
theorem vCycleStep_succ {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarse : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) (j : ℕ)
    (f v₀ : EuclideanSpace ℝ (I (j + 1))) :
    vCycleStep A P M N solveCoarse (j + 1) f v₀ =
      let v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
      let f_coarse := (P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁)
      let v₂ := vCycleStep A P M N solveCoarse j f_coarse 0
      let v₃ := v₁ + (P j).toEuclideanLin v₂
      v₃ + (N (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₃) :=
  rfl

/-- Exact coarsest-level linear solver `f₀ ↦ A₀⁻¹ f₀`. -/
noncomputable def exactSolveCoarse {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (f₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  A₀⁻¹.toEuclideanLin f₀

/-- Definitional expansion of `exactSolveCoarse` as a linear map. -/
theorem exactSolveCoarse_def {n : Type*} [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) :
    exactSolveCoarse A₀ = A₀⁻¹.toEuclideanLin := rfl

/-- Evaluation of `exactSolveCoarse`. -/
@[simp, grind =]
theorem exactSolveCoarse_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (f₀ : EuclideanSpace ℝ n) :
    exactSolveCoarse A₀ f₀ = A₀⁻¹.toEuclideanLin f₀ := rfl

/-- One iteration of the exact V-cycle (`exV-cycle`) method, using `exactSolveCoarse (A 0)` on the
coarsest level. -/
noncomputable def exVCycleStep {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) : EuclideanSpace ℝ (I j) :=
  vCycleStep A P M N (exactSolveCoarse (A 0)) j f v₀

/-- Definitional expansion of `exVCycleStep`. -/
theorem exVCycleStep_def {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) :
    exVCycleStep A P M N j f v₀ = vCycleStep A P M N (exactSolveCoarse (A 0)) j f v₀ := rfl

/-- Multi-step sequence of exact V-cycle (`exV-cycle`) iterates starting at `x₀`. -/
noncomputable def exVCycleIterate {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) : ℕ → EuclideanSpace ℝ (I j)
  | 0 => x₀
  | k + 1 => exVCycleStep A P M N j b (exVCycleIterate A P M N j b x₀ k)

/-- At step `0`, `exVCycleIterate` equals the initial approximation `x₀`. -/
@[simp, grind =]
theorem exVCycleIterate_zero {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) :
    exVCycleIterate A P M N j b x₀ 0 = x₀ := rfl

/-- Step recurrence for `exVCycleIterate`. -/
@[simp, grind =]
theorem exVCycleIterate_succ {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (k : ℕ) :
    exVCycleIterate A P M N j b x₀ (k + 1) =
      exVCycleStep A P M N j b (exVCycleIterate A P M N j b x₀ k) := rfl

/-- Multi-step sequence of inexact V-cycle (`inV-cycle`) iterates starting at `x₀`, where step
`k + 1` uses the coarsest-level solver `solveCoarseSeq (k + 1)`. -/
noncomputable def inVCycleIterate {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) : ℕ → EuclideanSpace ℝ (I j)
  | 0 => x₀
  | k + 1 =>
    vCycleStep A P M N (solveCoarseSeq (k + 1)) j b
      (inVCycleIterate A P M N solveCoarseSeq j b x₀ k)

/-- At step `0`, `inVCycleIterate` equals the initial approximation `x₀`. -/
@[simp, grind =]
theorem inVCycleIterate_zero {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) :
    inVCycleIterate A P M N solveCoarseSeq j b x₀ 0 = x₀ := rfl

/-- Step recurrence for `inVCycleIterate`. -/
@[simp, grind =]
theorem inVCycleIterate_succ {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (k : ℕ) :
    inVCycleIterate A P M N solveCoarseSeq j b x₀ (k + 1) =
      vCycleStep A P M N (solveCoarseSeq (k + 1)) j b
        (inVCycleIterate A P M N solveCoarseSeq j b x₀ k) := rfl

/-- When the coarsest-level solver sequence is constantly `exactSolveCoarse (A 0)`,
`inVCycleIterate` reduces to `exVCycleIterate`. -/
theorem inVCycleIterate_exact {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (n : ℕ) :
    inVCycleIterate A P M N (fun _ ↦ exactSolveCoarse (A 0)) j b x₀ n =
      exVCycleIterate A P M N j b x₀ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [exVCycleStep_def, ih]

/-- Coarsest-level right-hand side `f₀` generated by the downward leg of Algorithm 1 starting at
level `j` with right-hand side `f` and initial guess `v₀`. -/
noncomputable def vCycleCoarseRhs {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M : ∀ k, Matrix (I k) (I k) ℝ) :
    ∀ j : ℕ, EuclideanSpace ℝ (I j) → EuclideanSpace ℝ (I j) → EuclideanSpace ℝ (I 0)
  | 0, f, _ => f
  | j + 1, f, v₀ =>
    let v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
    vCycleCoarseRhs A P M j ((P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁)) 0

/-- Definitional expansion of `vCycleCoarseRhs`. -/
theorem vCycleCoarseRhs_def {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M : ∀ k, Matrix (I k) (I k) ℝ) :
    vCycleCoarseRhs A P M = fun j f v₀ ↦ match j, f, v₀ with
      | 0, f, _ => f
      | k + 1, f, v₀ =>
        let v₁ := v₀ + (M (k + 1)).toEuclideanLin (f - (A (k + 1)).toEuclideanLin v₀)
        vCycleCoarseRhs A P M k ((P k)ᵀ.toEuclideanLin (f - (A (k + 1)).toEuclideanLin v₁)) 0 := by
  funext j f v₀
  cases j <;> rfl

/-- At level `0`, `vCycleCoarseRhs` returns the right-hand side `f`. -/
@[simp, grind =]
theorem vCycleCoarseRhs_zero {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M : ∀ k, Matrix (I k) (I k) ℝ) (f v₀ : EuclideanSpace ℝ (I 0)) :
    vCycleCoarseRhs A P M 0 f v₀ = f := rfl

/-- Recursive step equation for `vCycleCoarseRhs` at level `j + 1`. -/
theorem vCycleCoarseRhs_succ {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M : ∀ k, Matrix (I k) (I k) ℝ) (j : ℕ) (f v₀ : EuclideanSpace ℝ (I (j + 1))) :
    vCycleCoarseRhs A P M (j + 1) f v₀ =
      let v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
      vCycleCoarseRhs A P M j ((P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁)) 0 :=
  rfl

/-- Two coarsest-level solvers agreeing at `vCycleCoarseRhs A P M j f v₀` produce the same
`vCycleStep` output. -/
theorem vCycleStep_congr_solveCoarse {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    {sc₁ sc₂ : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)}
    {j : ℕ} {f v₀ : EuclideanSpace ℝ (I j)}
    (h : sc₁ (vCycleCoarseRhs A P M j f v₀) = sc₂ (vCycleCoarseRhs A P M j f v₀)) :
    vCycleStep A P M N sc₁ j f v₀ = vCycleStep A P M N sc₂ j f v₀ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [vCycleStep_succ, vCycleStep_succ]
    dsimp only
    rw [ih (by simpa [vCycleCoarseRhs_succ] using h)]

/-- Coarsest-level right-hand side encountered at iteration `k + 1` of `inVCycleIterate` (starting
from the `k`-th iterate). -/
noncomputable def inVCycleCoarseRhs {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (k : ℕ) : EuclideanSpace ℝ (I 0) :=
  vCycleCoarseRhs A P M j b (inVCycleIterate A P M N solveCoarseSeq j b x₀ k)

/-- Definitional expansion of `inVCycleCoarseRhs`. -/
theorem inVCycleCoarseRhs_def {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (k : ℕ) :
    inVCycleCoarseRhs A P M N solveCoarseSeq j b x₀ k =
      vCycleCoarseRhs A P M j b (inVCycleIterate A P M N solveCoarseSeq j b x₀ k) := rfl

/-- Initial coarsest-level right-hand side at `k = 0`. -/
@[simp, grind =]
theorem inVCycleCoarseRhs_zero {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) :
    inVCycleCoarseRhs A P M N solveCoarseSeq j b x₀ 0 = vCycleCoarseRhs A P M j b x₀ := rfl

/-- Step formula showing that `inVCycleIterate ... (k + 1)` depends on `solveCoarseSeq (k + 1)`
solely through its value at `inVCycleCoarseRhs ... k`. -/
theorem vCycleCoarseRhs_step {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (solveCoarseSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (b x₀ : EuclideanSpace ℝ (I j)) (k : ℕ) :
    inVCycleIterate A P M N solveCoarseSeq j b x₀ (k + 1) =
      vCycleStep A P M N
        (fun _ ↦ solveCoarseSeq (k + 1) (inVCycleCoarseRhs A P M N solveCoarseSeq j b x₀ k))
        j b (inVCycleIterate A P M N solveCoarseSeq j b x₀ k) := by
  rw [inVCycleIterate_succ]
  exact vCycleStep_congr_solveCoarse A P M N rfl

end VCycleAlgorithm

end Papers.arxiv_2306_06182
