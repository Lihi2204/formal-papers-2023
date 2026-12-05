module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Definitions for Super-Resolved Lasso and Group-Lasso Sparsistency

Core mathematical definitions and basic API for the group-Lasso problem, its convex dual,
the refined nullspace condition `(N)` and irrepresentability condition `(IC)`, discretized
continuous operators and their dual certificate functions, the super-resolved Lasso (SR-Lasso)
problem, stable support recovery, and translation-invariant kernel constructions.

## Main declarations

- `GroupSpace`, `GroupSubspace`: canonical `PiLp 2` product spaces of Euclidean group blocks.
- `groupOp`, `groupOpRestrict`, `gramRestrict`: group-Lasso forward and restricted Gram operators.
- `groupNorm12`, `groupSupport`, `groupSign`, `groupSignOn`: group `ℓ_{1,2}` norm, support, and
  blockwise sign map.
- `groupOrthProj`, `groupOrthProjPerp`: blockwise rank-one projections `P_z` and `Q_z^⊥`.
- `groupLassoObj`, `IsGroupLassoMinimizer`, `dualFeasibleSet`, `dualObj`, `IsDualMaximizer`:
  primal and dual group-Lasso variational problems.
- `preCertificate`, `SatisfiesNullspaceCondition`, `SatisfiesIC`: precertificate `p_0`,
  nullspace condition `(N)`, and irrepresentability condition `(IC)`.
- `discretizedBlockOp`, `discretizedGamma`, `dualCertificateFn`: discretized continuous operators
  and dual certificate `f_0(x) = ‖γ̄(x) p_0‖²`.
- `normalizedDeriv`, `srAtoms`, `srPack`, `srLassoObj`, `IsSRLassoMinimizer`, `srShift`:
  SR-Lasso operators, objective, shift recovery formula, and group-Lasso equivalence.
- `IsTranslationInvariantKernel`, `StableSupportRecoveryAt`, `StableSupportRecovery`:
  translation-invariant kernels and stable support recovery.
- `normKernel`, `kernelK0`, `kernelK1`, `kernelK2`, `approxAtomFn`, `approxCertFn`:
  normalized kernel derivatives `κ̃_j`, auxiliary functions `K_0, K_1, K_2`, and single-spike
  approximants `g_i, G_i`.

## Source correspondence

- `arXiv:2311.09928`, Section 2 (`sections/super-resolve-lasso.tex`: `eq:c-BP-unconstr`,
  `eq:normalizing-psi`, `eq:group_cbp`, `eq:recovering-measure`).
- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`: `eq:group_lasso`,
  `eq:cond-ic`, `eq:null`, `eq:c-BP-unconstr-dual`).
- `arXiv:2311.09928`, Section 4 (`sections/sparsitency-discretized.tex`: `eq:f_0`).
- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: Definition 1, `eq:eta`,
  `eq:min_sep`, `eq:kernel_fns`, `eq:G`).

Statement discrepancies in downstream theorems and lemmas are documented in
`Papers/arxiv-2311.09928/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

/-- Product Hilbert space `∏ i, ℝ^{n_i}` equipped with the Euclidean `ℓ²` inner product across
groups, serving as the ambient variable space for group-Lasso. -/
public abbrev GroupSpace {ι : Type*} (n : ι → ℕ) : Type _ :=
  PiLp 2 (fun i : ι ↦ EuclideanSpace ℝ (Fin (n i)))

/-- Restricted product Hilbert space `∏_{i ∈ I} ℝ^{n_i}` supported on a finite subset `I` of
group indices. -/
public abbrev GroupSubspace {ι : Type*} (n : ι → ℕ) (I : Finset ι) : Type _ :=
  PiLp 2 (fun i : I ↦ EuclideanSpace ℝ (Fin (n i.1)))

public section

section GroupProjections

variable {ι : Type*} {n : ι → ℕ}

/-- Coordinate evaluation continuous linear map extracting block `i` from `GroupSpace n`. -/
noncomputable def groupProj (n : ι → ℕ) (i : ι) :
    GroupSpace n →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
  PiLp.proj 2 (fun j : ι ↦ EuclideanSpace ℝ (Fin (n j))) i

lemma groupProj_def (n : ι → ℕ) (i : ι) :
    groupProj n i = PiLp.proj 2 (fun j : ι ↦ EuclideanSpace ℝ (Fin (n j))) i := by
  rfl

@[simp]
lemma groupProj_apply (n : ι → ℕ) (i : ι) (z : GroupSpace n) :
    groupProj n i z = z i := by
  rfl

/-- Coordinate evaluation continuous linear map extracting block `i ∈ I` from
`GroupSubspace n I`. -/
noncomputable def groupSubProj (n : ι → ℕ) (I : Finset ι) (i : I) :
    GroupSubspace n I →L[ℝ] EuclideanSpace ℝ (Fin (n i.1)) :=
  PiLp.proj 2 (fun j : I ↦ EuclideanSpace ℝ (Fin (n j.1))) i

lemma groupSubProj_def (n : ι → ℕ) (I : Finset ι) (i : I) :
    groupSubProj n I i = PiLp.proj 2 (fun j : I ↦ EuclideanSpace ℝ (Fin (n j.1))) i := by
  rfl

@[simp]
lemma groupSubProj_apply (n : ι → ℕ) (I : Finset ι) (i : I) (z : GroupSubspace n I) :
    groupSubProj n I i z = z i := by
  rfl

/-- Blockwise unit-vector sign map `sign(z)_i = z_i / ‖z_i‖_2` (with `0 ↦ 0`). -/
noncomputable def groupSign (z : GroupSpace n) : GroupSpace n :=
  WithLp.toLp 2 (fun i ↦ (‖z i‖)⁻¹ • z i)

lemma groupSign_def (z : GroupSpace n) :
    groupSign z = WithLp.toLp 2 (fun i ↦ (‖z i‖)⁻¹ • z i) := by
  rfl

@[simp]
lemma groupSign_apply (z : GroupSpace n) (i : ι) :
    groupSign z i = (‖z i‖)⁻¹ • z i := by
  rfl

lemma norm_groupSign_apply {z : GroupSpace n} {i : ι} (hi : z i ≠ 0) :
    ‖groupSign z i‖ = 1 := by
  rw [groupSign_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

/-- Blockwise unit-vector sign map restricted to `GroupSubspace n I`. -/
noncomputable def groupSignOn {I : Finset ι} (z : GroupSubspace n I) : GroupSubspace n I :=
  WithLp.toLp 2 (fun i : I ↦ (‖z i‖)⁻¹ • z i)

lemma groupSignOn_def {I : Finset ι} (z : GroupSubspace n I) :
    groupSignOn z = WithLp.toLp 2 (fun i : I ↦ (‖z i‖)⁻¹ • z i) := by
  rfl

@[simp]
lemma groupSignOn_apply {I : Finset ι} (z : GroupSubspace n I) (i : I) :
    groupSignOn z i = (‖z i‖)⁻¹ • z i := by
  rfl

lemma norm_groupSignOn_apply {I : Finset ι} {z : GroupSubspace n I} {i : I} (hi : z i ≠ 0) :
    ‖groupSignOn z i‖ = 1 := by
  rw [groupSignOn_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

/-- Blockwise rank-one orthogonal projection `P_z v = ((‖z_i‖²)⁻¹ ⟪z_i, v_i⟫ z_i)_{i ∈ I}`. -/
noncomputable def groupOrthProj {I : Finset ι} (z : GroupSubspace n I) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : I ↦ ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i)
      map_add' := fun u v ↦ by
        ext i k
        simp [inner_add_right, mul_add, add_mul]
      map_smul' := fun c u ↦ by
        ext i k
        simp [inner_smul_right]
        ring }

@[simp]
lemma groupOrthProj_apply {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    groupOrthProj z v i = ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i := by
  rfl

/-- Blockwise complementary orthogonal projection `Q_z^⊥ = Id - P_z` on `GroupSubspace n I`. -/
noncomputable def groupOrthProjPerp {I : Finset ι} (z : GroupSubspace n I) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  ContinuousLinearMap.id ℝ (GroupSubspace n I) - groupOrthProj z

lemma groupOrthProjPerp_def {I : Finset ι} (z : GroupSubspace n I) :
    groupOrthProjPerp z = ContinuousLinearMap.id ℝ (GroupSubspace n I) - groupOrthProj z := by
  rfl

@[simp]
lemma groupOrthProjPerp_apply {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    groupOrthProjPerp z v i = v i - ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i := by
  rfl

/-- `P_z` is idempotent on `GroupSubspace n I`. -/
theorem groupOrthProj_idem {I : Finset ι} (z v : GroupSubspace n I) :
    groupOrthProj z (groupOrthProj z v) = groupOrthProj z v := by
  ext i k
  by_cases hzi : z i = 0
  · simp [hzi]
  · have hnorm : ‖z i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzi)
    simp only [groupOrthProj_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hnorm]

/-- `Q_z^⊥` is idempotent on `GroupSubspace n I`. -/
theorem groupOrthProjPerp_idem {I : Finset ι} (z v : GroupSubspace n I) :
    groupOrthProjPerp z (groupOrthProjPerp z v) = groupOrthProjPerp z v := by
  have h : groupOrthProj z (groupOrthProj z v) = groupOrthProj z v := groupOrthProj_idem z v
  simp only [groupOrthProjPerp_def, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, h, sub_self, sub_zero]

/-- `P_z` is self-adjoint on `GroupSubspace n I`. -/
theorem groupOrthProj_adjoint {I : Finset ι} (z : GroupSubspace n I) :
    (groupOrthProj z).adjoint = groupOrthProj z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [groupOrthProj_apply, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm (z i) (u i)]
  ring

/-- `Q_z^⊥` is self-adjoint on `GroupSubspace n I`. -/
theorem groupOrthProjPerp_adjoint {I : Finset ι} (z : GroupSubspace n I) :
    (groupOrthProjPerp z).adjoint = groupOrthProjPerp z := by
  rw [groupOrthProjPerp_def, map_sub, ContinuousLinearMap.adjoint_id, groupOrthProj_adjoint]

end GroupProjections

section GroupSubspaceMaps

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

/-- Restrict a vector in `GroupSpace n` to the coordinates in `I`. -/
noncomputable def restrictToSupport (I : Finset ι) : GroupSpace n →L[ℝ] GroupSubspace n I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : I ↦ z i.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

lemma restrictToSupport_def (I : Finset ι) (z : GroupSpace n) :
    restrictToSupport I z = WithLp.toLp 2 (fun i : I ↦ z i.1) := by
  rfl

@[simp]
lemma restrictToSupport_apply (I : Finset ι) (z : GroupSpace n) (i : I) :
    restrictToSupport I z i = z i.1 := by
  rfl

/-- Extend a vector in `GroupSubspace n I` by zero outside `I`. -/
noncomputable def extendByZero (I : Finset ι) : GroupSubspace n I →L[ℝ] GroupSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ by
        classical
        exact WithLp.toLp 2 (fun i : ι ↦ if hi : i ∈ I then z ⟨i, hi⟩ else 0)
      map_add' := fun x y ↦ by
        classical
        ext i k
        by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c x ↦ by
        classical
        ext i k
        by_cases hi : i ∈ I <;> simp [hi] }

@[simp]
lemma extendByZero_apply_of_mem {I : Finset ι} (z : GroupSubspace n I) {i : ι} (hi : i ∈ I) :
    extendByZero I z i = z ⟨i, hi⟩ := by
  classical
  dsimp [extendByZero]
  simp [hi]

@[simp]
lemma extendByZero_apply_of_not_mem {I : Finset ι} (z : GroupSubspace n I) {i : ι} (hi : i ∉ I) :
    extendByZero I z i = 0 := by
  classical
  dsimp [extendByZero]
  simp [hi]

@[simp]
lemma restrictToSupport_extendByZero (I : Finset ι) (z : GroupSubspace n I) :
    restrictToSupport I (extendByZero I z) = z := by
  ext i k
  simp [i.2]

@[simp]
lemma groupSignOn_restrictToSupport (I : Finset ι) (z : GroupSpace n) :
    groupSignOn (restrictToSupport I z) = restrictToSupport I (groupSign z) := by
  ext i k
  simp

/-- The group `ℓ_{1,2}` norm `‖z‖_{1,2} = ∑_i ‖z_i‖_2`. -/
noncomputable def groupNorm12 (z : GroupSpace n) : ℝ :=
  ∑ i : ι, ‖z i‖

lemma groupNorm12_def (z : GroupSpace n) :
    groupNorm12 z = ∑ i : ι, ‖z i‖ := by
  rfl

lemma groupNorm12_nonneg (z : GroupSpace n) : 0 ≤ groupNorm12 z :=
  Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

@[simp]
lemma groupNorm12_zero : groupNorm12 (0 : GroupSpace n) = 0 := by
  simp [groupNorm12]

@[simp]
lemma groupNorm12_extendByZero (I : Finset ι) (z : GroupSubspace n I) :
    groupNorm12 (extendByZero I z) = ∑ i : I, ‖z i‖ := by
  classical
  rw [groupNorm12_def]
  trans ∑ i ∈ I, ‖extendByZero I z i‖
  · symm
    refine Finset.sum_subset (Finset.subset_univ I) ?_
    intro i _ hi
    simp [hi]
  · rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [i.2]

/-- Group support `Supp(z) = {i | z_i ≠ 0}` of a block vector `z`. -/
noncomputable def groupSupport (z : GroupSpace n) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ z i ≠ 0)

@[simp]
lemma mem_groupSupport {z : GroupSpace n} {i : ι} : i ∈ groupSupport z ↔ z i ≠ 0 := by
  classical
  simp [groupSupport]

/-- Extend-by-zero reproduces `z` when `groupSupport z ⊆ I`. -/
theorem extendByZero_restrictToSupport_of_support_subset {I : Finset ι} {z : GroupSpace n}
    (hz : groupSupport z ⊆ I) : extendByZero I (restrictToSupport I z) = z := by
  classical
  ext i k
  by_cases hi : i ∈ I
  · simp [hi]
  · have hzero : z i = 0 := by
      by_contra hne
      exact hi (hz (mem_groupSupport.mpr hne))
    simp [hi, hzero]

end GroupSubspaceMaps

section GroupOperatorsBasic

variable {ι : Type*} {n : ι → ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Blockwise linear forward operator `Γ z = ∑ i, Γ_i z_i` for the group-Lasso problem. -/
noncomputable def groupOp [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    GroupSpace n →L[ℝ] H :=
  ∑ i : ι, (Γ i).comp (groupProj n i)

lemma groupOp_def [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    groupOp Γ = ∑ i : ι, (Γ i).comp (groupProj n i) := by
  rfl

@[simp]
lemma groupOp_apply [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (z : GroupSpace n) : groupOp Γ z = ∑ i : ι, Γ i (z i) := by
  simp [groupOp]

/-- Restriction `Γ_I z = ∑_{i ∈ I} Γ_i z_i` of the group-Lasso forward operator to index set
`I`. -/
noncomputable def groupOpRestrict (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : GroupSubspace n I →L[ℝ] H :=
  ∑ i : I, (Γ i.1).comp (groupSubProj n I i)

lemma groupOpRestrict_def (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) :
    groupOpRestrict Γ I = ∑ i : I, (Γ i.1).comp (groupSubProj n I i) := by
  rfl

@[simp]
lemma groupOpRestrict_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) : groupOpRestrict Γ I z = ∑ i : I, Γ i.1 (z i) := by
  simp [groupOpRestrict]

/-- The range of `groupOp Γ` is finite-dimensional, hence closed in `H`. -/
theorem groupOp_isClosed_range [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    IsClosed ((groupOp Γ).range : Set H) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The range of `groupOpRestrict Γ I` is finite-dimensional, hence closed in `H`. -/
theorem groupOpRestrict_isClosed_range (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : IsClosed ((groupOpRestrict Γ I).range : Set H) :=
  Submodule.isClosed_of_finiteDimensional _

/-- `groupOp Γ` evaluated on `extendByZero I z` equals `groupOpRestrict Γ I z`. -/
theorem groupOp_extendByZero [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) :
    groupOp Γ (extendByZero I z) = groupOpRestrict Γ I z := by
  classical
  rw [groupOp_apply, groupOpRestrict_apply]
  trans ∑ i ∈ I, Γ i (extendByZero I z i)
  · symm
    refine Finset.sum_subset (Finset.subset_univ I) ?_
    intro i _ hi
    simp [hi]
  · rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [i.2]

/-- The group-Lasso primal objective `λ ‖z‖_{1,2} + (1/2) ‖Γ z - y‖²`. -/
noncomputable def groupLassoObj [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (z : GroupSpace n) : ℝ :=
  lam * groupNorm12 z + (1 / 2 : ℝ) * ‖groupOp Γ z - y‖ ^ 2

lemma groupLassoObj_def [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (z : GroupSpace n) :
    groupLassoObj Γ y lam z = lam * groupNorm12 z + (1 / 2 : ℝ) * ‖groupOp Γ z - y‖ ^ 2 := by
  rfl

/-- Predicate that `z` is a global minimizer of the group-Lasso problem with observation `y`
and regularization parameter `lam`. -/
def IsGroupLassoMinimizer [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (z : GroupSpace n) : Prop :=
  ∀ z' : GroupSpace n, groupLassoObj Γ y lam z ≤ groupLassoObj Γ y lam z'

lemma isGroupLassoMinimizer_iff [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (z : GroupSpace n) :
    IsGroupLassoMinimizer Γ y lam z ↔
      ∀ z' : GroupSpace n, groupLassoObj Γ y lam z ≤ groupLassoObj Γ y lam z' := by
  rfl

/-- Dual group-Lasso objective `⟨y, p⟩ - (λ / 2) ‖p‖²`. -/
noncomputable def dualObj (y : H) (lam : ℝ) (p : H) : ℝ :=
  ⟪y, p⟫ - (lam / 2) * ‖p‖ ^ 2

lemma dualObj_def (y : H) (lam : ℝ) (p : H) :
    dualObj y lam p = ⟪y, p⟫ - (lam / 2) * ‖p‖ ^ 2 := by
  rfl

/-- Refined nullspace condition `(N)`: `ker(Γ_I) ∩ ker(Q_{z^*}^⊥) = {0}`. -/
def SatisfiesNullspaceCondition [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) : Prop :=
  (groupOpRestrict Γ I).ker ⊓ (groupOrthProjPerp (restrictToSupport I zStar)).ker = ⊥

lemma satisfiesNullspaceCondition_iff [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) (zStar : GroupSpace n) :
    SatisfiesNullspaceCondition Γ I zStar ↔
      ∀ v : GroupSubspace n I,
        groupOpRestrict Γ I v = 0 → groupOrthProjPerp (restrictToSupport I zStar) v = 0 → v = 0 :=
  by
  constructor
  · intro h v hv1 hv2
    have hmem : v ∈ (groupOpRestrict Γ I).ker ⊓
        (groupOrthProjPerp (restrictToSupport I zStar)).ker := ⟨hv1, hv2⟩
    rw [h] at hmem
    exact hmem
  · intro h
    rw [SatisfiesNullspaceCondition, eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    exact h v hv1 hv2

end GroupOperatorsBasic

section GroupOperatorsHilbert

variable {ι : Type*} {n : ι → ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Restricted Gram operator `Υ_I = Γ_I^* Γ_I` on `GroupSubspace n I`. -/
noncomputable def gramRestrict (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  (groupOpRestrict Γ I).adjoint.comp (groupOpRestrict Γ I)

lemma gramRestrict_def (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) :
    gramRestrict Γ I = (groupOpRestrict Γ I).adjoint.comp (groupOpRestrict Γ I) := by
  rfl

@[simp]
lemma gramRestrict_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) :
    gramRestrict Γ I z = (groupOpRestrict Γ I).adjoint (groupOpRestrict Γ I z) := by
  rfl

/-- The range of `(groupOpRestrict Γ I).adjoint` is closed in `GroupSubspace n I`. -/
theorem groupOpRestrict_adjoint_isClosed_range
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) :
    IsClosed ((groupOpRestrict Γ I).adjoint.range : Set (GroupSubspace n I)) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The range of `gramRestrict Γ I` is closed in `GroupSubspace n I`. -/
theorem gramRestrict_isClosed_range (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : IsClosed ((gramRestrict Γ I).range : Set (GroupSubspace n I)) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Adjoint of `groupOp Γ` acts blockwise via `(Γ^* p)_i = Γ_i^* p`. -/
@[simp]
theorem groupOp_adjoint_apply [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (p : H) (i : ι) : (groupOp Γ).adjoint p i = (Γ i).adjoint p := by
  classical
  apply ext_inner_right ℝ
  intro v
  let z : GroupSpace n := WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ v else 0)
  have hz_inner : ⟪(groupOp Γ).adjoint p, z⟫ = ⟪(groupOp Γ).adjoint p i, v⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hji
      simp [z, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hGz : groupOp Γ z = Γ i v := by
    rw [groupOp_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hji
      simp [z, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    ⟪(groupOp Γ).adjoint p i, v⟫ = ⟪(groupOp Γ).adjoint p, z⟫ := hz_inner.symm
    _ = ⟪p, groupOp Γ z⟫ := ContinuousLinearMap.adjoint_inner_left (groupOp Γ) z p
    _ = ⟪p, Γ i v⟫ := by rw [hGz]
    _ = ⟪(Γ i).adjoint p, v⟫ := (ContinuousLinearMap.adjoint_inner_left (Γ i) v p).symm

/-- Adjoint of `groupOpRestrict Γ I` acts blockwise via `(Γ_I^* p)_i = Γ_i^* p`. -/
@[simp]
theorem groupOpRestrict_adjoint_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (p : H) (i : I) :
    (groupOpRestrict Γ I).adjoint p i = (Γ i.1).adjoint p := by
  classical
  apply ext_inner_right ℝ
  intro v
  let z : GroupSubspace n I := WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ v else 0)
  have hz_inner :
      ⟪(groupOpRestrict Γ I).adjoint p, z⟫ = ⟪(groupOpRestrict Γ I).adjoint p i, v⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hji
      simp [z, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hGz : groupOpRestrict Γ I z = Γ i.1 v := by
    rw [groupOpRestrict_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hji
      simp [z, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    ⟪(groupOpRestrict Γ I).adjoint p i, v⟫ = ⟪(groupOpRestrict Γ I).adjoint p, z⟫ :=
      hz_inner.symm
    _ = ⟪p, groupOpRestrict Γ I z⟫ :=
      ContinuousLinearMap.adjoint_inner_left (groupOpRestrict Γ I) z p
    _ = ⟪p, Γ i.1 v⟫ := by rw [hGz]
    _ = ⟪(Γ i.1).adjoint p, v⟫ := (ContinuousLinearMap.adjoint_inner_left (Γ i.1) v p).symm

/-- Dual feasible set `{p ∈ H | ∀ i, ‖Γ_i^* p‖ ≤ 1}` of the group-Lasso dual problem. -/
def dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) : Set H :=
  {p : H | ∀ i : ι, ‖(Γ i).adjoint p‖ ≤ 1}

@[simp]
lemma mem_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (p : H) :
    p ∈ dualFeasibleSet Γ ↔ ∀ i : ι, ‖(Γ i).adjoint p‖ ≤ 1 := by
  rfl

lemma zero_mem_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    (0 : H) ∈ dualFeasibleSet Γ := by
  intro i
  simp

lemma nonempty_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    (dualFeasibleSet Γ).Nonempty :=
  ⟨0, zero_mem_dualFeasibleSet Γ⟩

lemma isClosed_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    IsClosed (dualFeasibleSet Γ) := by
  have h : dualFeasibleSet Γ = ⋂ i : ι, {p : H | ‖(Γ i).adjoint p‖ ≤ 1} := by
    ext p
    simp
  rw [h]
  refine isClosed_iInter (fun i ↦ ?_)
  exact isClosed_le ((Γ i).adjoint.continuous.norm) continuous_const

lemma isComplete_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    IsComplete (dualFeasibleSet Γ) :=
  (isClosed_dualFeasibleSet Γ).isComplete

lemma convex_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) :
    Convex ℝ (dualFeasibleSet Γ) := by
  intro p hp q hq a b ha hb hab i
  rw [map_add, map_smul, map_smul]
  calc
    ‖a • (Γ i).adjoint p + b • (Γ i).adjoint q‖
        ≤ ‖a • (Γ i).adjoint p‖ + ‖b • (Γ i).adjoint q‖ := norm_add_le _ _
    _ = a * ‖(Γ i).adjoint p‖ + b * ‖(Γ i).adjoint q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by
      gcongr
      · exact hp i
      · exact hq i
    _ = 1 := by linarith

/-- Predicate that `p` maximizes the dual problem `(D_λ(y))` over `dualFeasibleSet Γ`. -/
def IsDualMaximizer (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (p : H) : Prop :=
  p ∈ dualFeasibleSet Γ ∧ ∀ q ∈ dualFeasibleSet Γ, dualObj y lam q ≤ dualObj y lam p

lemma isDualMaximizer_iff (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) (p : H) :
    IsDualMaximizer Γ y lam p ↔
      p ∈ dualFeasibleSet Γ ∧ ∀ q ∈ dualFeasibleSet Γ, dualObj y lam q ≤ dualObj y lam p := by
  rfl

/-- Minimal-norm dual precertificate `p_0 = Γ_I (Γ_I^* Γ_I)^† sign(z^*_I)`. -/
noncomputable def preCertificate [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) : H :=
  groupOpRestrict Γ I
    ((gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)
      (groupSignOn (restrictToSupport I zStar)))

lemma preCertificate_def [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) :
    preCertificate Γ I zStar =
      groupOpRestrict Γ I
        ((gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)
          (groupSignOn (restrictToSupport I zStar))) := by
  rfl

/-- Irrepresentability condition `(IC)`: `Γ_i^* p_0 = sign(z^*)_i` for `i ∈ I` and
`‖Γ_i^* p_0‖ < 1` for `i ∉ I`. -/
def SatisfiesIC [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) : Prop :=
  (∀ i ∈ I, (Γ i).adjoint (preCertificate Γ I zStar) = groupSign zStar i) ∧
    (∀ i ∉ I, ‖(Γ i).adjoint (preCertificate Γ I zStar)‖ < 1)

lemma satisfiesIC_iff [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) :
    SatisfiesIC Γ I zStar ↔
      (∀ i ∈ I, (Γ i).adjoint (preCertificate Γ I zStar) = groupSign zStar i) ∧
        (∀ i ∉ I, ‖(Γ i).adjoint (preCertificate Γ I zStar)‖ < 1) := by
  rfl

end GroupOperatorsHilbert

section DiscretizedAndSRLassoDefs

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-point block operator `γ(x) : ℝ^q →L[ℝ] H` sending `v ↦ ∑ k, v_k • γ_k(x)`. -/
noncomputable def discretizedBlockOp {q : ℕ} (γ : Fin q → ℝ → H) (x : ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ k : Fin q, v k • γ k x
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp]
lemma discretizedBlockOp_apply {q : ℕ} (γ : Fin q → ℝ → H) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    discretizedBlockOp γ x v = ∑ k : Fin q, v k • γ k x := by
  rfl

/-- Adjoint of `discretizedBlockOp γ x` evaluates `p ↦ (⟪γ_k(x), p⟫)_{k=1}^q`. -/
@[simp]
theorem discretizedBlockOp_adjoint_apply [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H)
    (x : ℝ) (p : H) (k : Fin q) :
    (discretizedBlockOp γ x).adjoint p k = ⟪γ k x, p⟫ := by
  classical
  have h1 : ⟪(discretizedBlockOp γ x).adjoint p, EuclideanSpace.single k (1 : ℝ)⟫ =
      (discretizedBlockOp γ x).adjoint p k := by
    rw [EuclideanSpace.inner_single_right]
    simp
  have h2 : discretizedBlockOp γ x (EuclideanSpace.single k (1 : ℝ)) = γ k x := by
    rw [discretizedBlockOp_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [EuclideanSpace.single, hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  calc
    (discretizedBlockOp γ x).adjoint p k
        = ⟪(discretizedBlockOp γ x).adjoint p, EuclideanSpace.single k (1 : ℝ)⟫ := h1.symm
    _ = ⟪p, discretizedBlockOp γ x (EuclideanSpace.single k (1 : ℝ))⟫ :=
      ContinuousLinearMap.adjoint_inner_left (discretizedBlockOp γ x) _ p
    _ = ⟪p, γ k x⟫ := by rw [h2]
    _ = ⟪γ k x, p⟫ := real_inner_comm _ _

/-- Discretized block family `Γ_i = γ(x_i)` over a grid `xGrid : ι → ℝ`. -/
noncomputable def discretizedGamma {q : ℕ} (γ : Fin q → ℝ → H) (xGrid : ι → ℝ) :
    ∀ _ : ι, EuclideanSpace ℝ (Fin q) →L[ℝ] H :=
  fun i ↦ discretizedBlockOp γ (xGrid i)

@[simp]
lemma discretizedGamma_apply {q : ℕ} (γ : Fin q → ℝ → H) (xGrid : ι → ℝ) (i : ι) :
    discretizedGamma γ xGrid i = discretizedBlockOp γ (xGrid i) := by
  rfl

/-- Continuous dual certificate function `f(x) = ‖γ̄(x) p‖² = ∑_k ⟪γ_k(x), p⟫²`. -/
noncomputable def dualCertificateFn [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H)
    (p : H) (x : ℝ) : ℝ :=
  ‖(discretizedBlockOp γ x).adjoint p‖ ^ 2

lemma dualCertificateFn_def [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H) (p : H) (x : ℝ) :
    dualCertificateFn γ p x = ‖(discretizedBlockOp γ x).adjoint p‖ ^ 2 := by
  rfl

/-- Coordinate expansion `f(x) = ∑_k ⟪γ_k(x), p⟫²`. -/
theorem dualCertificateFn_eq_sum [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H)
    (p : H) (x : ℝ) :
    dualCertificateFn γ p x = ∑ k : Fin q, ⟪γ k x, p⟫ ^ 2 := by
  rw [dualCertificateFn_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Real.norm_eq_abs, sq_abs, discretizedBlockOp_adjoint_apply]

lemma dualCertificateFn_nonneg [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H)
    (p : H) (x : ℝ) : 0 ≤ dualCertificateFn γ p x :=
  sq_nonneg _

/-- Normalized derivative atom `ψ(x) = φ'(x) / ‖φ'(x)‖`. -/
noncomputable def normalizedDeriv (φ : ℝ → H) (x : ℝ) : H :=
  (‖deriv φ x‖)⁻¹ • deriv φ x

lemma normalizedDeriv_def (φ : ℝ → H) (x : ℝ) :
    normalizedDeriv φ x = (‖deriv φ x‖)⁻¹ • deriv φ x := by
  rfl

/-- Pair of atoms `(φ, τ ψ)` defining the 1D SR-Lasso discretized operator. -/
noncomputable def srAtoms (φ : ℝ → H) (τ : ℝ) : Fin 2 → ℝ → H
  | 0 => φ
  | 1 => fun x ↦ τ • normalizedDeriv φ x

@[simp]
lemma srAtoms_zero (φ : ℝ → H) (τ : ℝ) (x : ℝ) : srAtoms φ τ 0 x = φ x := by
  rfl

@[simp]
lemma srAtoms_one (φ : ℝ → H) (τ : ℝ) (x : ℝ) :
    srAtoms φ τ 1 x = τ • normalizedDeriv φ x := by
  rfl

/-- Pack amplitude and shift coefficient vectors `(a, b)` into `GroupSpace (fun _ : ι ↦ 2)`. -/
noncomputable def srPack (a b : ι → ℝ) : GroupSpace (fun _ : ι ↦ 2) :=
  WithLp.toLp 2 (fun i : ι ↦ WithLp.toLp 2 ![a i, b i])

@[simp]
lemma srPack_apply_zero (a b : ι → ℝ) (i : ι) : srPack a b i 0 = a i := by
  rfl

@[simp]
lemma srPack_apply_one (a b : ι → ℝ) (i : ι) : srPack a b i 1 = b i := by
  rfl

/-- Extract the amplitude vector `a` from a size-2 group vector `z`. -/
def srUnpackA (z : GroupSpace (fun _ : ι ↦ 2)) (i : ι) : ℝ :=
  z i 0

/-- Extract the shift-coefficient vector `b` from a size-2 group vector `z`. -/
def srUnpackB (z : GroupSpace (fun _ : ι ↦ 2)) (i : ι) : ℝ :=
  z i 1

@[simp]
lemma srPack_unpack (z : GroupSpace (fun _ : ι ↦ 2)) :
    srPack (srUnpackA z) (srUnpackB z) = z := by
  ext i k
  fin_cases k <;> rfl

@[simp]
lemma srUnpackA_srPack (a b : ι → ℝ) : srUnpackA (srPack a b) = a := by
  rfl

@[simp]
lemma srUnpackB_srPack (a b : ι → ℝ) : srUnpackB (srPack a b) = b := by
  rfl

/-- Blockwise Euclidean norm of `srPack a b` is `√(a_i² + b_i²)`. -/
theorem norm_srPack_apply (a b : ι → ℝ) (i : ι) :
    ‖srPack a b i‖ = Real.sqrt (a i ^ 2 + b i ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Group `ℓ_{1,2}` norm of `srPack a b` is `∑_i √(a_i² + b_i²)`. -/
theorem groupNorm12_srPack [Fintype ι] (a b : ι → ℝ) :
    groupNorm12 (srPack a b) = ∑ i : ι, Real.sqrt (a i ^ 2 + b i ^ 2) := by
  rw [groupNorm12_def]
  exact Finset.sum_congr rfl (fun i _ ↦ norm_srPack_apply a b i)

/-- The SR-Lasso objective
`(1/2) ‖∑_j a_j φ(x_j) + τ ∑_j b_j ψ(x_j) - y‖² + λ ∑_j √(a_j² + b_j²)`. -/
noncomputable def srLassoObj [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (τ lam : ℝ) (y : H)
    (a b : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖(∑ j : ι, a j • φ (xGrid j)) +
      τ • (∑ j : ι, b j • normalizedDeriv φ (xGrid j)) - y‖ ^ 2 +
    lam * ∑ j : ι, Real.sqrt (a j ^ 2 + b j ^ 2)

lemma srLassoObj_def [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (τ lam : ℝ) (y : H) (a b : ι → ℝ) :
    srLassoObj φ xGrid τ lam y a b =
      (1 / 2 : ℝ) * ‖(∑ j : ι, a j • φ (xGrid j)) +
          τ • (∑ j : ι, b j • normalizedDeriv φ (xGrid j)) - y‖ ^ 2 +
        lam * ∑ j : ι, Real.sqrt (a j ^ 2 + b j ^ 2) := by
  rfl

/-- SR-Lasso is identical to group-Lasso with groups of size 2 and atoms `(φ, τ ψ)`. -/
theorem srLassoObj_eq_groupLassoObj [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (τ lam : ℝ) (y : H)
    (a b : ι → ℝ) :
    srLassoObj φ xGrid τ lam y a b =
      groupLassoObj (discretizedGamma (srAtoms φ τ) xGrid) y lam (srPack a b) := by
  rw [srLassoObj_def, groupLassoObj_def, groupNorm12_srPack, add_comm]
  congr 2
  have hOp : groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) =
      (∑ j : ι, a j • φ (xGrid j)) + τ • (∑ j : ι, b j • normalizedDeriv φ (xGrid j)) := by
    rw [groupOp_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two]
    simp [smul_smul, mul_comm]
  rw [hOp]

/-- Predicate that `(a, b)` is a global minimizer of the SR-Lasso problem `(P_λ(y))`. -/
def IsSRLassoMinimizer [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (τ lam : ℝ) (y : H)
    (a b : ι → ℝ) : Prop :=
  ∀ a' b' : ι → ℝ, srLassoObj φ xGrid τ lam y a b ≤ srLassoObj φ xGrid τ lam y a' b'

/-- Minimizing SR-Lasso is equivalent to minimizing the corresponding size-2 group-Lasso. -/
theorem isSRLassoMinimizer_iff_isGroupLassoMinimizer [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ)
    (τ lam : ℝ) (y : H) (a b : ι → ℝ) :
    IsSRLassoMinimizer φ xGrid τ lam y a b ↔
      IsGroupLassoMinimizer (discretizedGamma (srAtoms φ τ) xGrid) y lam (srPack a b) := by
  constructor
  · intro h z'
    rw [← srPack_unpack z', ← srLassoObj_eq_groupLassoObj, ← srLassoObj_eq_groupLassoObj]
    exact h (srUnpackA z') (srUnpackB z')
  · intro h a' b'
    rw [srLassoObj_eq_groupLassoObj, srLassoObj_eq_groupLassoObj]
    exact h (srPack a' b')

/-- Recovered shift `t_j = τ b_j / (a_j ‖φ'(x_j)‖)` from an SR-Lasso solution pair `(a_j, b_j)`. -/
noncomputable def srShift (φ : ℝ → H) (τ x a b : ℝ) : ℝ :=
  τ * b / (a * ‖deriv φ x‖)

lemma srShift_def (φ : ℝ → H) (τ x a b : ℝ) :
    srShift φ τ x a b = τ * b / (a * ‖deriv φ x‖) := by
  rfl

end DiscretizedAndSRLassoDefs

section TranslationInvariantDefs

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translation-invariant kernel relation `⟪φ(x), φ(x')⟫ = κ(x - x')`. -/
def IsTranslationInvariantKernel (φ : ℝ → H) (κ : ℝ → ℝ) : Prop :=
  ∀ x x' : ℝ, ⟪φ x, φ x'⟫ = κ (x - x')

lemma isTranslationInvariantKernel_iff (φ : ℝ → H) (κ : ℝ → ℝ) :
    IsTranslationInvariantKernel φ κ ↔ ∀ x x' : ℝ, ⟪φ x, φ x'⟫ = κ (x - x') := by
  rfl

/-- Stable support recovery at a specific regularization level `lam` with error constant `C`:
`(P_λ(y))` has a unique minimizer `(â, b̂)` whose joint support equals `I` and satisfies
`‖â - a‖₂ + ‖b̂ - b‖₂ ≤ C * lam`. -/
def StableSupportRecoveryAt (φ : ℝ → H) (xGrid : ι → ℝ) (τ : ℝ) (y : H)
    (I : Finset ι) (a b : ι → ℝ) (lam C : ℝ) : Prop :=
  ∃ p : (ι → ℝ) × (ι → ℝ),
    IsSRLassoMinimizer φ xGrid τ lam y p.1 p.2 ∧
      (∀ q : (ι → ℝ) × (ι → ℝ), IsSRLassoMinimizer φ xGrid τ lam y q.1 q.2 → q = p) ∧
      groupSupport (srPack p.1 p.2) = I ∧
      ‖WithLp.toLp 2 (p.1 - a)‖ + ‖WithLp.toLp 2 (p.2 - b)‖ ≤ C * lam

lemma stableSupportRecoveryAt_iff (φ : ℝ → H) (xGrid : ι → ℝ) (τ : ℝ) (y : H)
    (I : Finset ι) (a b : ι → ℝ) (lam C : ℝ) :
    StableSupportRecoveryAt φ xGrid τ y I a b lam C ↔
      ∃ p : (ι → ℝ) × (ι → ℝ),
        IsSRLassoMinimizer φ xGrid τ lam y p.1 p.2 ∧
          (∀ q : (ι → ℝ) × (ι → ℝ), IsSRLassoMinimizer φ xGrid τ lam y q.1 q.2 → q = p) ∧
          groupSupport (srPack p.1 p.2) = I ∧
          ‖WithLp.toLp 2 (p.1 - a)‖ + ‖WithLp.toLp 2 (p.2 - b)‖ ≤ C * lam := by
  rfl

/-- Verbatim Definition 1 (stable support recovery): there exist `λ₀ > 0` and `C ≥ 0` such that
for all `λ ∈ (0, λ₀]`, `(P_λ(y))` has a unique solution supported on `I` with `O(λ)` error. -/
def StableSupportRecovery (φ : ℝ → H) (xGrid : ι → ℝ) (τ : ℝ) (y : H)
    (I : Finset ι) (a b : ι → ℝ) : Prop :=
  ∃ lam0 > 0, ∃ C ≥ 0, ∀ lam, 0 < lam → lam ≤ lam0 →
    StableSupportRecoveryAt φ xGrid τ y I a b lam C

lemma stableSupportRecovery_iff (φ : ℝ → H) (xGrid : ι → ℝ) (τ : ℝ) (y : H)
    (I : Finset ι) (a b : ι → ℝ) :
    StableSupportRecovery φ xGrid τ y I a b ↔
      ∃ lam0 > 0, ∃ C ≥ 0, ∀ lam, 0 < lam → lam ≤ lam0 →
        StableSupportRecoveryAt φ xGrid τ y I a b lam C := by
  rfl

end TranslationInvariantDefs

section KernelAuxiliaryDefs

/-- Normalized `j`-th derivative kernel `κ̃_j(x) = κ^{(j)}(x) |κ''(0)|^{-j/2}`. -/
noncomputable def normKernel (κ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv j κ x * |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2)

lemma normKernel_def (κ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    normKernel κ j x = iteratedDeriv j κ x * |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2) := by
  rfl

@[simp]
lemma normKernel_zero (κ : ℝ → ℝ) (x : ℝ) : normKernel κ 0 x = κ x := by
  simp [normKernel]

/-- Auxiliary kernel function `K_0(x) = κ(x)² + τ² κ̃_1(x)²`. -/
noncomputable def kernelK0 (κ : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  κ x ^ 2 + τ ^ 2 * normKernel κ 1 x ^ 2

lemma kernelK0_def (κ : ℝ → ℝ) (τ x : ℝ) :
    kernelK0 κ τ x = κ x ^ 2 + τ ^ 2 * normKernel κ 1 x ^ 2 := by
  rfl

/-- Auxiliary kernel function `K_1(x) = κ̃_1(x) (κ(x) + τ² κ̃_2(x))`. -/
noncomputable def kernelK1 (κ : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  normKernel κ 1 x * (κ x + τ ^ 2 * normKernel κ 2 x)

lemma kernelK1_def (κ : ℝ → ℝ) (τ x : ℝ) :
    kernelK1 κ τ x = normKernel κ 1 x * (κ x + τ ^ 2 * normKernel κ 2 x) := by
  rfl

/-- Auxiliary kernel function `K_2(x) = τ^{-2} (κ̃_1(x)² + τ² κ̃_2(x)²)`. -/
noncomputable def kernelK2 (κ : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2)

lemma kernelK2_def (κ : ℝ → ℝ) (τ x : ℝ) :
    kernelK2 κ τ x = τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2) := by
  rfl

/-- Single-spike approximant `g(x) = s_a κ(x) - s_b τ^{-1} κ̃_1(x)`. -/
noncomputable def approxAtomFn (κ : ℝ → ℝ) (τ sa sb x : ℝ) : ℝ :=
  sa * κ x - sb * τ⁻¹ * normKernel κ 1 x

lemma approxAtomFn_def (κ : ℝ → ℝ) (τ sa sb x : ℝ) :
    approxAtomFn κ τ sa sb x = sa * κ x - sb * τ⁻¹ * normKernel κ 1 x := by
  rfl

/-- Single-spike certificate approximant `G(x) = g(x)² + τ² |κ''(0)|⁻¹ g'(x)²`. -/
noncomputable def approxCertFn (κ : ℝ → ℝ) (τ sa sb x : ℝ) : ℝ :=
  approxAtomFn κ τ sa sb x ^ 2 +
    τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * deriv (approxAtomFn κ τ sa sb) x ^ 2

lemma approxCertFn_def (κ : ℝ → ℝ) (τ sa sb x : ℝ) :
    approxCertFn κ τ sa sb x =
      approxAtomFn κ τ sa sb x ^ 2 +
        τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * deriv (approxAtomFn κ τ sa sb) x ^ 2 := by
  rfl

/-- Separation tail bound `δ_min` for a kernel `κ` at minimum separation `Δ_min`: for every
`ℓ ∈ {0, 1, 2, 3, 4}` and every finite collection of points `z_0, z_1, ..., z_s` separated by at
least `Δ_min / 2`, `∑_{i=1}^s |κ̃_ℓ(z_0 - z_i)| ≤ δ_min`. -/
def IsKernelDecayBound (κ : ℝ → ℝ) (Δmin δmin : ℝ) : Prop :=
  0 ≤ δmin ∧
    ∀ ℓ : ℕ, ℓ ≤ 4 →
      ∀ (s : ℕ) (z0 : ℝ) (z : Fin s → ℝ),
        (∀ i : Fin s, Δmin / 2 ≤ |z0 - z i|) →
        (∀ i j : Fin s, i ≠ j → Δmin / 2 ≤ |z i - z j|) →
        ∑ i : Fin s, |normKernel κ ℓ (z0 - z i)| ≤ δmin

lemma isKernelDecayBound_iff (κ : ℝ → ℝ) (Δmin δmin : ℝ) :
    IsKernelDecayBound κ Δmin δmin ↔
      0 ≤ δmin ∧
        ∀ ℓ : ℕ, ℓ ≤ 4 →
          ∀ (s : ℕ) (z0 : ℝ) (z : Fin s → ℝ),
            (∀ i : Fin s, Δmin / 2 ≤ |z0 - z i|) →
            (∀ i j : Fin s, i ≠ j → Δmin / 2 ≤ |z i - z j|) →
            ∑ i : Fin s, |normKernel κ ℓ (z0 - z i)| ≤ δmin := by
  rfl

end KernelAuxiliaryDefs

end

end Papers.arxiv_2311_09928
