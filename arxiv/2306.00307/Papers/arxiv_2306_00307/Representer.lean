module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00307.Problem

import Mathlib.Algebra.Order.Star.Real

/-!
# Sampling Operator, Resolvent, and Mini-Batch Representer (`arXiv:2306.00307v3`)

This module formalizes the finite-dimensional reduction of the infinite-dimensional Hilbert-space
mini-batch subproblems and full-batch Moreau-envelope problem of Xianjin Yang and Houman Owhadi,
*A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes*
(`arXiv:2306.00307v3`, `MinibatchGP.tex`):

1. **Sampling block spaces, restriction/patching maps, and flat vector coordinates**:
   `BlockSpace`, `FlatIdx`, `restrictBox`, `patchOutside`, `toFlatVec`, and `ofFlatVec`, together
   with inner-product / dot-product isometric identifications and box-constraint preservation.
2. **Sampling operator, Gram matrix, and resolvent identities (Lemma 2.4)**:
   `samplingOp`, `gramMatrix`, positive semidefiniteness of the Gram matrix, strict positive
   definiteness and invertibility of `gramMatrix phi I + γ • 1` for `0 < γ`, explicit finite-sum
   adjoint formula `samplingOp_adjoint_apply`, Gram factorization `samplingOp_comp_adjoint`, and the
   infinite-to-finite-dimensional resolvent identities `samplingOp_comp_adjoint_add_smul_symm`,
   `samplingOp_resolvent_adjoint_eq`, and `id_sub_samplingOp_resolvent`.
3. **Representer formula and reduced objective (Lemma 2.5 & Eq. (3.15))**:
   `representerMap`, `reducedBatchObj`, `reducedFullObj`, the exact completing-the-square
   identities `miniBatchObj_add_prox_eq_reducedBatchObj` and `relaxedObj_eq_reducedFullObj_add`,
   the full representer characterization `isMinOn_miniBatchObj_iff_reducedBatchObj`, convexity of
   the reduced quadratic term `convexOn_reducedFullQuad`, and existence of constrained mini-batch
   minimizers `exists_isMinOn_miniBatchObj`.

## Main declarations

- `BlockSpace`, `FlatIdx`, `restrictBox`, `patchOutside`, `toFlatVec`, `ofFlatVec`,
  `dotProduct_toFlatVec`, `norm_sq_eq_dotProduct_self`.
- `samplingOp`, `gramMatrix`, `gramMatrix_posSemidef`, `gramMatrix_add_smul_posDef`,
  `samplingOp_adjoint_apply`, `samplingOp_comp_adjoint`, `isPositive_samplingOp_adjoint_comp`,
  `isPositive_samplingOp_comp_adjoint`, `bijective_samplingOp_adjoint_comp_add_smul`,
  `bijective_samplingOp_comp_adjoint_add_smul`, `samplingOp_comp_adjoint_add_smul_symm`,
  `samplingOp_resolvent_adjoint_eq`, `id_sub_samplingOp_resolvent`.
- `representerMap`, `reducedBatchObj`, `reducedFullObj`,
  `miniBatchObj_add_prox_eq_reducedBatchObj`, `relaxedObj_eq_reducedFullObj_add`,
  `representer_of_isMinOn_miniBatchObj`, `isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj`,
  `isMinOn_reducedBatchObj_patchOutside`, `eq_patchOutside_of_isMinOn_miniBatchObj`,
  `isMinOn_miniBatchObj_iff_reducedBatchObj`, `isMinOn_relaxedObj_iff_reducedFullObj`,
  `convexOn_reducedFullQuad`, `exists_isMinOn_miniBatchObj`.

## Source correspondence

- Lemma 2.4 (`MinibatchGP.tex:446-464`, Eqs. (2.13)–(2.14)):
  `samplingOp`, `gramMatrix`, `gramMatrix_posSemidef`, `gramMatrix_add_smul_posDef`,
  `samplingOp_adjoint_apply`, `samplingOp_comp_adjoint`,
  `bijective_samplingOp_adjoint_comp_add_smul`, `bijective_samplingOp_comp_adjoint_add_smul`,
  `samplingOp_comp_adjoint_add_smul_symm`, `samplingOp_resolvent_adjoint_eq`,
  `id_sub_samplingOp_resolvent`.
- Lemma 2.5 and Appendix A proof (`MinibatchGP.tex:467-484`, `1201-1227`, Eqs. (2.15)–(2.17)):
  `representerMap`, `reducedBatchObj`, `miniBatchObj_add_prox_eq_reducedBatchObj`,
  `representer_of_isMinOn_miniBatchObj`, `isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj`,
  `isMinOn_reducedBatchObj_patchOutside`, `eq_patchOutside_of_isMinOn_miniBatchObj`,
  `isMinOn_miniBatchObj_iff_reducedBatchObj`, `exists_isMinOn_miniBatchObj`.
- Section 3.3 Corollary 3.9 (`MinibatchGP.tex:710-726`, Eq. (3.15)):
  `reducedFullObj`, `relaxedObj_eq_reducedFullObj_add`,
  `isMinOn_relaxedObj_iff_reducedFullObj`, `convexOn_reducedFullQuad`.

## Formalization Notes

None in the finite-dimensional reduction results formalized in this module; note that for
`γ = 0` in Lemma 2.5, coordinates outside `I` are not forced
to match `z̄`, though `patchOutside I zBar zDag` remains a valid minimizer
in `Optimization.productSet X` (`isMinOn_reducedBatchObj_patchOutside`), and uniqueness outside
`I` holds whenever `γ > 0` (`eq_patchOutside_of_isMinOn_miniBatchObj`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open InnerProductSpace Set
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Sampling block spaces, restriction, patching, and flat coordinates -/

section BlockAndFlat

variable {N : ℕ} {n : Fin N → ℕ}

/-- The $L^2$-direct-sum block Euclidean space indexed by a mini-batch `I : Finset (Fin N)`. -/
abbrev BlockSpace {N : ℕ} (n : Fin N → ℕ) (I : Finset (Fin N)) : Type _ :=
  PiLp 2 (fun i : I ↦ EuclideanSpace ℝ (Fin (n i.1)))

/-- Flattened sigma index type `(i, j)` over blocks `i ∈ I` and component indices `j : Fin (n i.1)`.
-/
abbrev FlatIdx {N : ℕ} (n : Fin N → ℕ) (I : Finset (Fin N)) : Type _ :=
  Σ i : I, Fin (n i.1)

/-- Continuous linear restriction `z ↦ z_I` from `LatentSpace n` onto `BlockSpace n I`. -/
def restrictBox (I : Finset (Fin N)) : LatentSpace n →L[ℝ] BlockSpace n I :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun i : I ↦ z i.1
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
    1
    fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      change ∑ i : I, ‖z i.1‖ ^ 2 ≤ ∑ i : Fin N, ‖z i‖ ^ 2
      rw [Finset.sum_coe_sort I fun i ↦ ‖z i‖ ^ 2]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _

/-- Definitional unfolding of `restrictBox`. -/
theorem restrictBox_def (I : Finset (Fin N)) (z : LatentSpace n) :
    restrictBox I z = WithLp.toLp 2 fun i : I ↦ z i.1 := by rfl

/-- Block-coordinate evaluation of `restrictBox`. -/
@[simp, grind =]
theorem restrictBox_apply (I : Finset (Fin N)) (z : LatentSpace n) (i : I) :
    restrictBox I z i = z i.1 := by rfl

/-- Squared Euclidean norm of `restrictBox I z` equals `∑ i ∈ I, ‖z i‖ ^ 2`. -/
theorem norm_sq_restrictBox (I : Finset (Fin N)) (z : LatentSpace n) :
    ‖restrictBox I z‖ ^ 2 = ∑ i ∈ I, ‖z i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ i : I, ‖restrictBox I z i‖ ^ 2 = ∑ i ∈ I, ‖z i‖ ^ 2
  simp only [restrictBox_apply]
  exact Finset.sum_coe_sort I fun i ↦ ‖z i‖ ^ 2

/-- Replace coordinates of `zBar` at indices `i ∈ I` with those of `z`, leaving `i ∉ I` equal
to `zBar i` (`(\bar{z}_{N\I}, z_I)`). -/
def patchOutside (I : Finset (Fin N)) (zBar z : LatentSpace n) : LatentSpace n :=
  WithLp.toLp 2 fun i ↦ if i ∈ I then z i else zBar i

/-- Definitional unfolding of `patchOutside`. -/
theorem patchOutside_def (I : Finset (Fin N)) (zBar z : LatentSpace n) :
    patchOutside I zBar z = WithLp.toLp 2 fun i ↦ if i ∈ I then z i else zBar i := by rfl

/-- Inside `I`, `patchOutside I zBar z` agrees with `z`. -/
@[simp, grind =]
theorem patchOutside_of_mem {I : Finset (Fin N)} (zBar z : LatentSpace n) {i : Fin N}
    (hi : i ∈ I) : patchOutside I zBar z i = z i := by
  simp [patchOutside_def, hi]

/-- Outside `I`, `patchOutside I zBar z` agrees with `zBar`. -/
@[simp, grind =]
theorem patchOutside_of_notMem {I : Finset (Fin N)} (zBar z : LatentSpace n) {i : Fin N}
    (hi : i ∉ I) : patchOutside I zBar z i = zBar i := by
  simp [patchOutside_def, hi]

/-- Patching two points in `Optimization.productSet X` stays in `Optimization.productSet X`. -/
theorem patchOutside_mem_productSet
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (I : Finset (Fin N)) {zBar z : LatentSpace n}
    (hzBar : zBar ∈ Optimization.productSet X) (hz : z ∈ Optimization.productSet X) :
    patchOutside I zBar z ∈ Optimization.productSet X := by
  intro i
  by_cases hi : i ∈ I
  · simp [hi, hz i]
  · simp [hi, hzBar i]

/-- Restricting `patchOutside I zBar z` to `I` recovers `restrictBox I z`. -/
@[simp, grind =]
theorem restrictBox_patchOutside (I : Finset (Fin N)) (zBar z : LatentSpace n) :
    restrictBox I (patchOutside I zBar z) = restrictBox I z := by
  ext i j
  simp [i.2]

private lemma norm_sq_sub_eq_patchOutside_add (I : Finset (Fin N)) (zBar z : LatentSpace n) :
    ‖z - zBar‖ ^ 2 =
      ‖patchOutside I zBar z - zBar‖ ^ 2 + ∑ i ∈ Finset.univ \ I, ‖z i - zBar i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hpatch : ∑ i : Fin N, ‖(patchOutside I zBar z - zBar) i‖ ^ 2 =
      ∑ i ∈ I, ‖z i - zBar i‖ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have h1 : ∑ i ∈ Finset.univ \ I, ‖(patchOutside I zBar z - zBar) i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp [hnot]
    have h2 : ∑ i ∈ I, ‖(patchOutside I zBar z - zBar) i‖ ^ 2 = ∑ i ∈ I, ‖z i - zBar i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    rw [h1, h2, zero_add]
  rw [hpatch, add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ I) (f := fun i ↦ ‖z i - zBar i‖ ^ 2)).symm

private lemma patchOutside_eq_self_iff (I : Finset (Fin N)) (zBar z : LatentSpace n) :
    z = patchOutside I zBar z ↔ ∀ i ∉ I, z i = zBar i := by
  constructor
  · intro h i hi
    have hi_eq := congrArg (fun w : LatentSpace n ↦ w i) h
    simpa [hi] using hi_eq
  · intro h
    ext i
    by_cases hi : i ∈ I
    · simp [hi]
    · simp [hi, h i hi]

/-- Linear flattening map `BlockSpace n I →ₗ[ℝ] (FlatIdx n I → ℝ)`. -/
def toFlatVec (I : Finset (Fin N)) : BlockSpace n I →ₗ[ℝ] (FlatIdx n I → ℝ) where
  toFun v p := v p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `toFlatVec`. -/
theorem toFlatVec_def (I : Finset (Fin N)) (v : BlockSpace n I) (p : FlatIdx n I) :
    toFlatVec I v p = v p.1 p.2 := by rfl

/-- Evaluation of `toFlatVec` at a sigma index `p : FlatIdx n I`. -/
@[simp, grind =]
theorem toFlatVec_apply (I : Finset (Fin N)) (v : BlockSpace n I) (p : FlatIdx n I) :
    toFlatVec I v p = v p.1 p.2 := by rfl

/-- Linear un-flattening map `(FlatIdx n I → ℝ) →ₗ[ℝ] BlockSpace n I`. -/
def ofFlatVec (I : Finset (Fin N)) : (FlatIdx n I → ℝ) →ₗ[ℝ] BlockSpace n I where
  toFun c := WithLp.toLp 2 fun i : I ↦ WithLp.toLp 2 fun j : Fin (n i.1) ↦ c ⟨i, j⟩
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

/-- Definitional unfolding of `ofFlatVec`. -/
theorem ofFlatVec_def (I : Finset (Fin N)) (c : FlatIdx n I → ℝ) :
    ofFlatVec I c =
      WithLp.toLp 2 fun i : I ↦ WithLp.toLp 2 fun j : Fin (n i.1) ↦ c ⟨i, j⟩ := by rfl

/-- Block and entry evaluation of `ofFlatVec`. -/
@[simp, grind =]
theorem ofFlatVec_apply (I : Finset (Fin N)) (c : FlatIdx n I → ℝ) (i : I) (j : Fin (n i.1)) :
    ofFlatVec I c i j = c ⟨i, j⟩ := by rfl

/-- Left inverse relation `ofFlatVec I (toFlatVec I v) = v`. -/
@[simp, grind =]
theorem ofFlatVec_toFlatVec (I : Finset (Fin N)) (v : BlockSpace n I) :
    ofFlatVec I (toFlatVec I v) = v := by
  ext i j; rfl

/-- Right inverse relation `toFlatVec I (ofFlatVec I c) = c`. -/
@[simp, grind =]
theorem toFlatVec_ofFlatVec (I : Finset (Fin N)) (c : FlatIdx n I → ℝ) :
    toFlatVec I (ofFlatVec I c) = c := by
  ext ⟨i, j⟩; rfl

/-- Euclidean inner product on `BlockSpace n I` equals the flat dot product under `toFlatVec I`. -/
theorem dotProduct_toFlatVec (I : Finset (Fin N)) (u v : BlockSpace n I) :
    toFlatVec I u ⬝ᵥ toFlatVec I v = ⟪u, v⟫_ℝ := by
  rw [dotProduct, Fintype.sum_sigma, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Squared norm on `BlockSpace n I` equals the self dot product `toFlatVec I u ⬝ᵥ toFlatVec I u`.
-/
theorem norm_sq_eq_dotProduct_self (I : Finset (Fin N)) (u : BlockSpace n I) :
    ‖u‖ ^ 2 = toFlatVec I u ⬝ᵥ toFlatVec I u := by
  rw [dotProduct_toFlatVec, real_inner_self_eq_norm_sq]

private lemma continuous_toFlatVec (I : Finset (Fin N)) :
    Continuous (toFlatVec I : BlockSpace n I → FlatIdx n I → ℝ) := by
  refine continuous_pi fun p ↦ ?_
  have h1 : Continuous fun v : BlockSpace n I ↦ v p.1 :=
    (continuous_apply p.1).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
  have h2 : Continuous fun w : EuclideanSpace ℝ (Fin (n p.1.1)) ↦ w p.2 :=
    (continuous_apply p.2).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
  exact h2.comp h1

end BlockAndFlat

/-! ### Sampling operator and Gram-matrix resolvent -/

section SamplingOperator

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Mini-batch sampling operator `S_I : U →L[ℝ] BlockSpace n I` sending
`u ↦ (evalVec (phi i) u)_{i ∈ I}`. -/
def samplingOp (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) : U →L[ℝ] BlockSpace n I :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun i : I ↦ EuclideanSpace ℝ (Fin (n i.1)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : I ↦ evalVecCLM (phi i.1))

/-- Definitional unfolding of `samplingOp`. -/
theorem samplingOp_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (u : U) :
    samplingOp phi I u = WithLp.toLp 2 fun i : I ↦ evalVec (phi i.1) u := by
  ext i j
  simp [samplingOp, evalVecCLM_apply]

/-- Block-coordinate evaluation of `samplingOp`. -/
@[simp, grind =]
theorem samplingOp_apply (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (u : U) (i : I) :
    samplingOp phi I u i = evalVec (phi i.1) u := by
  simp [samplingOp, evalVecCLM_apply]

private lemma norm_sq_samplingOp_sub (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (u : U) (z : LatentSpace n) :
    ‖samplingOp phi I u - restrictBox I z‖ ^ 2 = ∑ i ∈ I, ‖evalVec (phi i) u - z i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ i : I, ‖(samplingOp phi I u - restrictBox I z) i‖ ^ 2 =
      ‖evalVec (phi i.1) u - z i.1‖ ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, samplingOp_apply, restrictBox_apply]
  change ∑ i : I, ‖(samplingOp phi I u - restrictBox I z) i‖ ^ 2 =
    ∑ i ∈ I, ‖evalVec (phi i) u - z i‖ ^ 2
  simp_rw [h]
  exact Finset.sum_coe_sort I fun i ↦ ‖evalVec (phi i) u - z i‖ ^ 2

end SamplingOperator

section GramAndResolvent

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Mini-batch Gram matrix `K(ϕ_I, ϕ_I)` with `(p, q)` entry `ϕ_{p.1} p.2 (covOp U (ϕ_{q.1} q.2))`.
-/
def gramMatrix (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) : Matrix (FlatIdx n I) (FlatIdx n I) ℝ :=
  Matrix.of fun p q ↦ phi p.1.1 p.2 (covOp U (phi q.1.1 q.2))

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) :
    gramMatrix phi I = Matrix.of fun p q ↦ phi p.1.1 p.2 (covOp U (phi q.1.1 q.2)) := by rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (p q : FlatIdx n I) :
    gramMatrix phi I p q = phi p.1.1 p.2 (covOp U (phi q.1.1 q.2)) := by rfl

/-- The Gram matrix `gramMatrix phi I` is symmetric (Hermitian over `ℝ`). -/
theorem gramMatrix_isHermitian (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) : (gramMatrix phi I).IsHermitian := by
  ext p q
  simp [covOp_symm_pair]

/-- The Gram matrix `gramMatrix phi I` is positive semidefinite. -/
theorem gramMatrix_posSemidef (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) : (gramMatrix phi I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian phi I, fun x ↦ ?_⟩
  have hid : star x ⬝ᵥ gramMatrix phi I *ᵥ x =
      ‖∑ p : FlatIdx n I, x p • covOp U (phi p.1.1 p.2)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, dotProduct]
    simp_rw [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, inner_sum,
      real_inner_smul_left, real_inner_smul_right, covOp_inner, gramMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hid]
  exact sq_nonneg _

/-- For `0 < γ`, the regularized Gram matrix `gramMatrix phi I + γ • 1` is positive definite. -/
theorem gramMatrix_add_smul_posDef (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) :
    (gramMatrix phi I + γ • (1 : Matrix (FlatIdx n I) (FlatIdx n I) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef phi I) (Matrix.PosDef.one.smul hγ)

/-- Explicit formula for the adjoint `(samplingOp phi I).adjoint c`. -/
theorem samplingOp_adjoint_apply (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (c : BlockSpace n I) :
    (samplingOp phi I).adjoint c =
      ∑ i : I, ∑ j : Fin (n i.1), c i j • covOp U (phi i.1 j) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply, sum_inner, samplingOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, covOp_inner, evalVec_apply, RCLike.inner_apply, conj_trivial,
    mul_comm]

/-- Composition `(samplingOp phi I) ∘ (samplingOp phi I).adjoint` acts via multiplication by
`gramMatrix phi I` in flat coordinates. -/
theorem samplingOp_comp_adjoint (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (c : BlockSpace n I) :
    samplingOp phi I ((samplingOp phi I).adjoint c) =
      ofFlatVec I (gramMatrix phi I *ᵥ toFlatVec I c) := by
  ext i j
  rw [samplingOp_apply, evalVec_apply, samplingOp_adjoint_apply, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  rw [ofFlatVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [gramMatrix_apply, toFlatVec_apply, mul_comm]

/-- The operator `(samplingOp phi I).adjoint.comp (samplingOp phi I)` is positive on `U`. -/
theorem isPositive_samplingOp_adjoint_comp (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) :
    ((samplingOp phi I).adjoint.comp (samplingOp phi I)).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (samplingOp phi I)

/-- The operator `(samplingOp phi I).comp (samplingOp phi I).adjoint` is positive on
`BlockSpace n I`. -/
theorem isPositive_samplingOp_comp_adjoint (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) :
    ((samplingOp phi I).comp (samplingOp phi I).adjoint).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (samplingOp phi I)

/-- For `0 < γ`, the regularized operator `(samplingOp phi I).adjoint.comp (samplingOp phi I) +
γ • 1` is bijective on `U`. -/
theorem bijective_samplingOp_adjoint_comp_add_smul
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) :
    Function.Bijective
      (((samplingOp phi I).adjoint.comp (samplingOp phi I) + γ • (1 : U →L[ℝ] U) : U →L[ℝ] U)) := by
  rw [← ContinuousLinearMap.posAddSmulEquiv_toCLM _ (isPositive_samplingOp_adjoint_comp phi I) hγ]
  exact (ContinuousLinearMap.posAddSmulEquiv _ (isPositive_samplingOp_adjoint_comp phi I)
    hγ).bijective

/-- For `0 < γ`, the regularized operator `(samplingOp phi I).comp (samplingOp phi I).adjoint +
γ • 1` is bijective on `BlockSpace n I`. -/
theorem bijective_samplingOp_comp_adjoint_add_smul
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) :
    Function.Bijective
      (((samplingOp phi I).comp (samplingOp phi I).adjoint +
        γ • (1 : BlockSpace n I →L[ℝ] BlockSpace n I) :
          BlockSpace n I →L[ℝ] BlockSpace n I)) := by
  rw [← ContinuousLinearMap.posAddSmulEquiv_toCLM _ (isPositive_samplingOp_comp_adjoint phi I) hγ]
  exact (ContinuousLinearMap.posAddSmulEquiv _ (isPositive_samplingOp_comp_adjoint phi I)
    hγ).bijective

/-- Finite-dimensional matrix inversion formula for
`((samplingOp phi I).comp (samplingOp phi I).adjoint + γ • 1)⁻¹`. -/
theorem samplingOp_comp_adjoint_add_smul_symm
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) (c : BlockSpace n I) :
    (ContinuousLinearMap.posAddSmulEquiv
        ((samplingOp phi I).comp (samplingOp phi I).adjoint)
        (isPositive_samplingOp_comp_adjoint phi I) hγ).symm c =
      ofFlatVec I ((gramMatrix phi I + γ • 1)⁻¹ *ᵥ toFlatVec I c) := by
  set E := ContinuousLinearMap.posAddSmulEquiv
    ((samplingOp phi I).comp (samplingOp phi I).adjoint)
    (isPositive_samplingOp_comp_adjoint phi I) hγ
  apply E.injective
  rw [E.apply_symm_apply, ContinuousLinearMap.posAddSmulEquiv_apply,
    ContinuousLinearMap.comp_apply, samplingOp_comp_adjoint, toFlatVec_ofFlatVec]
  set A := gramMatrix phi I + γ • (1 : Matrix (FlatIdx n I) (FlatIdx n I) ℝ)
  have hA : IsUnit A := (gramMatrix_add_smul_posDef phi I hγ).isUnit
  have hid :
      ofFlatVec I (gramMatrix phi I *ᵥ (A⁻¹ *ᵥ toFlatVec I c)) +
          γ • ofFlatVec I (A⁻¹ *ᵥ toFlatVec I c) =
        ofFlatVec I ((A * A⁻¹) *ᵥ toFlatVec I c) := by
    rw [← map_smul, ← map_add]
    congr 1
    symm
    simp only [A, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hid]
  have hmul : A * A⁻¹ = 1 := by
    let : Invertible A := hA.invertible
    exact Matrix.mul_inv_of_invertible A
  rw [hmul, Matrix.one_mulVec, ofFlatVec_toFlatVec]

/-- Resolvent intertwining identity `(S_I^* S_I + γ I)⁻¹ S_I^* c = S_I^* (K + γ I)⁻¹ c`. -/
theorem samplingOp_resolvent_adjoint_eq
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) (c : BlockSpace n I) :
    (ContinuousLinearMap.posAddSmulEquiv
        ((samplingOp phi I).adjoint.comp (samplingOp phi I))
        (isPositive_samplingOp_adjoint_comp phi I) hγ).symm
        ((samplingOp phi I).adjoint c) =
      (samplingOp phi I).adjoint
        (ofFlatVec I ((gramMatrix phi I + γ • 1)⁻¹ *ᵥ toFlatVec I c)) := by
  set E_adj := ContinuousLinearMap.posAddSmulEquiv
    ((samplingOp phi I).adjoint.comp (samplingOp phi I))
    (isPositive_samplingOp_adjoint_comp phi I) hγ
  set E := ContinuousLinearMap.posAddSmulEquiv
    ((samplingOp phi I).comp (samplingOp phi I).adjoint)
    (isPositive_samplingOp_comp_adjoint phi I) hγ
  rw [← samplingOp_comp_adjoint_add_smul_symm phi I hγ c]
  apply E_adj.injective
  rw [E_adj.apply_symm_apply, ContinuousLinearMap.posAddSmulEquiv_apply,
    ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  congr 1
  simpa only [E, ContinuousLinearMap.posAddSmulEquiv_apply,
    ContinuousLinearMap.comp_apply] using (E.apply_symm_apply c).symm

/-- Complementary resolvent identity
`I - S_I (S_I^* S_I + γ I)⁻¹ S_I^* = γ (K + γ I)⁻¹`. -/
theorem id_sub_samplingOp_resolvent
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) {γ : ℝ} (hγ : 0 < γ) (c : BlockSpace n I) :
    c - samplingOp phi I
        ((ContinuousLinearMap.posAddSmulEquiv
            ((samplingOp phi I).adjoint.comp (samplingOp phi I))
            (isPositive_samplingOp_adjoint_comp phi I) hγ).symm
            ((samplingOp phi I).adjoint c)) =
      γ • ofFlatVec I ((gramMatrix phi I + γ • 1)⁻¹ *ᵥ toFlatVec I c) := by
  set E := ContinuousLinearMap.posAddSmulEquiv
    ((samplingOp phi I).comp (samplingOp phi I).adjoint)
    (isPositive_samplingOp_comp_adjoint phi I) hγ
  rw [samplingOp_resolvent_adjoint_eq phi I hγ c,
    ← samplingOp_comp_adjoint_add_smul_symm phi I hγ c]
  have hE : samplingOp phi I ((samplingOp phi I).adjoint (E.symm c)) + γ • E.symm c = c := by
    simpa only [E, ContinuousLinearMap.posAddSmulEquiv_apply,
      ContinuousLinearMap.comp_apply] using E.apply_symm_apply c
  exact sub_eq_of_eq_add' hE.symm

end GramAndResolvent

/-! ### Representer formula and reduced finite-dimensional objective -/

section Representer

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Explicit finite-dimensional representer map (`MinibatchGP.tex:475`, Eq. (2.16)):
`u†(z) = S_I^* (K(ϕ_I, ϕ_I) + (λ |I| / β) I)⁻¹ z_I`. -/
def representerMap (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (lam beta : ℝ) (z : LatentSpace n) : U :=
  (samplingOp phi I).adjoint
    (ofFlatVec I
      ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
        toFlatVec I (restrictBox I z)))

/-- Definitional unfolding of `representerMap`. -/
theorem representerMap_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (I : Finset (Fin N)) (lam beta : ℝ) (z : LatentSpace n) :
    representerMap phi I lam beta z =
      (samplingOp phi I).adjoint
        (ofFlatVec I
          ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
            toFlatVec I (restrictBox I z))) := by rfl

private lemma representerMap_eq_resolvent (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {I : Finset (Fin N)} (hI : I.Nonempty) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (z : LatentSpace n) :
    let δ : ℝ := lam * (I.card : ℝ) / beta
    have hδ : 0 < δ := div_pos (mul_pos hlam (Nat.cast_pos.mpr hI.card_pos)) hbeta
    representerMap phi I lam beta z =
      (ContinuousLinearMap.posAddSmulEquiv
          ((samplingOp phi I).adjoint.comp (samplingOp phi I))
          (isPositive_samplingOp_adjoint_comp phi I) hδ).symm
        ((samplingOp phi I).adjoint (restrictBox I z)) := by
  intro δ hδ
  rw [representerMap_def, samplingOp_resolvent_adjoint_eq phi I hδ (restrictBox I z)]

/-- Reduced finite-dimensional mini-batch objective (`MinibatchGP.tex:480`, Eq. (2.17)):
`(λ / 2) z_I^T (K(ϕ_I, ϕ_I) + (λ |I| / β) I)⁻¹ z_I + (2 |I|)⁻¹ ∑_{i ∈ I} (f_i(z_i) - y_i)^2`
plus the proximal term `(γ / 2) ‖z - zBar‖^2`. -/
def reducedBatchObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (I : Finset (Fin N))
    (gamma : ℝ) (zBar z : LatentSpace n) : ℝ :=
  (lam / 2) *
      (toFlatVec I (restrictBox I z) ⬝ᵥ
        ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
          toFlatVec I (restrictBox I z))) +
    (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 +
    (gamma / 2) * ‖z - zBar‖ ^ 2

/-- Definitional unfolding of `reducedBatchObj`. -/
theorem reducedBatchObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (I : Finset (Fin N))
    (gamma : ℝ) (zBar z : LatentSpace n) :
    reducedBatchObj phi f y lam beta I gamma zBar z =
      (lam / 2) *
          (toFlatVec I (restrictBox I z) ⬝ᵥ
            ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
              toFlatVec I (restrictBox I z))) +
        (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 +
        (gamma / 2) * ‖z - zBar‖ ^ 2 := by rfl

/-- Reduced finite-dimensional full-sample objective `ψ(z)` (`MinibatchGP.tex:716`, Eq. (3.15)):
`(λ / 2) z^T (K(ϕ, ϕ) + (λ N / β) I)⁻¹ z + (2 N)⁻¹ ∑_i (f_i(z_i) - y_i)^2`. -/
def reducedFullObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (z : LatentSpace n) : ℝ :=
  (lam / 2) *
      (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
        ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
          toFlatVec Finset.univ (restrictBox Finset.univ z))) +
    (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2

/-- Definitional unfolding of `reducedFullObj`. -/
theorem reducedFullObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (z : LatentSpace n) :
    reducedFullObj phi f y lam beta z =
      (lam / 2) *
          (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
            ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
              toFlatVec Finset.univ (restrictBox Finset.univ z))) +
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 := by rfl

/-- Over `Finset.univ`, `reducedBatchObj` splits as `reducedFullObj` plus the proximal term. -/
theorem reducedBatchObj_univ (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta gamma : ℝ) (zBar z : LatentSpace n) :
    reducedBatchObj phi f y lam beta Finset.univ gamma zBar z =
      reducedFullObj phi f y lam beta z + (gamma / 2) * ‖z - zBar‖ ^ 2 := by
  simp [reducedBatchObj_def, reducedFullObj_def]

/-- Exact completing-the-square identity for the proximal mini-batch objective: for `I.Nonempty`,
`0 < lam`, and `0 < beta`, separating `u - u†(z)` turns
`miniBatchObj phi f y lam beta I u z + (gamma / 2) * ‖z - zBar‖ ^ 2` into
`reducedBatchObj phi f y lam beta I gamma zBar z` plus explicit nonnegative quadratic excess terms
in `u - representerMap phi I lam beta z`. -/
theorem miniBatchObj_add_prox_eq_reducedBatchObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) (gamma : ℝ) (zBar : LatentSpace n)
    (u : U) (z : LatentSpace n) :
    miniBatchObj phi f y lam beta I u z + (gamma / 2) * ‖z - zBar‖ ^ 2 =
      reducedBatchObj phi f y lam beta I gamma zBar z +
        (lam / 2) * ‖u - representerMap phi I lam beta z‖ ^ 2 +
        (beta / (2 * (I.card : ℝ))) *
          ‖samplingOp phi I (u - representerMap phi I lam beta z)‖ ^ 2 := by
  set M : ℝ := (I.card : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr hI.card_pos
  set δ : ℝ := lam * M / beta
  have hδ : 0 < δ := div_pos (mul_pos hlam hM) hbeta
  set S := samplingOp phi I
  set zI := restrictBox I z
  set uHat := representerMap phi I lam beta z
  set v := u - uHat
  set E_adj := ContinuousLinearMap.posAddSmulEquiv (S.adjoint.comp S)
    (isPositive_samplingOp_adjoint_comp phi I) hδ
  have huHat_res : uHat = E_adj.symm (S.adjoint zI) :=
    representerMap_eq_resolvent phi hI hlam hbeta z
  have hnorm : S.adjoint (S uHat) + δ • uHat = S.adjoint zI := by
    have hE := E_adj.apply_symm_apply (S.adjoint zI)
    rw [← huHat_res] at hE
    simpa only [E_adj, ContinuousLinearMap.posAddSmulEquiv_apply,
      ContinuousLinearMap.comp_apply] using hE
  have horth : ∀ w : U, lam * ⟪uHat, w⟫_ℝ + (beta / M) * ⟪S uHat - zI, S w⟫_ℝ = 0 := by
    intro w
    have h1 := congrArg (fun x : U ↦ ⟪x, w⟫_ℝ) hnorm
    rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left] at h1
    have hinner : ⟪S uHat - zI, S w⟫_ℝ = ⟪S uHat, S w⟫_ℝ - ⟪zI, S w⟫_ℝ :=
      inner_sub_left _ _ _
    rw [hinner]
    have hscale : lam * ⟪uHat, w⟫_ℝ + (beta / M) * (⟪S uHat, S w⟫_ℝ - ⟪zI, S w⟫_ℝ) =
        (beta / M) * (⟪S uHat, S w⟫_ℝ + δ * ⟪uHat, w⟫_ℝ - ⟪zI, S w⟫_ℝ) := by
      simp only [δ]
      field_simp [hM.ne', hbeta.ne']
      ring
    rw [hscale, show ⟪S uHat, S w⟫_ℝ + δ * ⟪uHat, w⟫_ℝ - ⟪zI, S w⟫_ℝ = 0 by linarith, mul_zero]
  have hu_eq : u = uHat + v := by simp [v]
  have hnorm_u : ‖u‖ ^ 2 = ‖uHat‖ ^ 2 + 2 * ⟪uHat, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [hu_eq, norm_add_sq_real]
  have hnorm_Su : ‖S u - zI‖ ^ 2 = ‖S uHat - zI‖ ^ 2 + 2 * ⟪S uHat - zI, S v⟫_ℝ + ‖S v‖ ^ 2 := by
    have hsplit : S u - zI = (S uHat - zI) + S v := by
      rw [hu_eq, map_add]; abel
    rw [hsplit, norm_add_sq_real]
  have hval_uHat : (lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * M)) * ‖S uHat - zI‖ ^ 2 =
      (lam / 2) * (toFlatVec I zI ⬝ᵥ ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI)) := by
    have h0 := horth uHat
    rw [real_inner_self_eq_norm_sq] at h0
    have hres_diff : zI - S uHat =
        δ • ofFlatVec I ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI) := by
      rw [huHat_res]
      exact id_sub_samplingOp_resolvent phi I hδ zI
    have hnorm_res : ‖S uHat - zI‖ ^ 2 =
        ⟪S uHat - zI, S uHat⟫_ℝ + ⟪zI - S uHat, zI⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, sub_eq_add_neg, ← inner_neg_left, neg_sub]
    have hterm_zI : ⟪zI - S uHat, zI⟫_ℝ =
        δ * (toFlatVec I zI ⬝ᵥ ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI)) := by
      rw [hres_diff, real_inner_smul_left, ← dotProduct_toFlatVec, toFlatVec_ofFlatVec,
        dotProduct_comm]
    have hcancel : (lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * M)) * ⟪S uHat - zI, S uHat⟫_ℝ = 0 := by
      have hdiv : beta / (2 * M) = (beta / M) / 2 := by ring
      rw [hdiv]
      linarith
    calc (lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * M)) * ‖S uHat - zI‖ ^ 2
        = ((lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * M)) * ‖S uHat - zI‖ ^ 2) := rfl
      _ = ((lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * M)) * ⟪S uHat - zI, S uHat⟫_ℝ) +
            (beta / (2 * M)) * ⟪zI - S uHat, zI⟫_ℝ := by
          rw [hnorm_res]; ring
      _ = (beta / (2 * M)) *
            (δ * (toFlatVec I zI ⬝ᵥ ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI))) := by
          rw [hcancel, zero_add, hterm_zI]
      _ = (lam / 2) *
            (toFlatVec I zI ⬝ᵥ ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI)) := by
          rw [← mul_assoc]
          congr 1
          simp only [δ]
          field_simp [hM.ne', hbeta.ne']
  rw [miniBatchObj_def, reducedBatchObj_def, ← norm_sq_samplingOp_sub phi I u z]
  change (lam / 2) * ‖u‖ ^ 2 + (beta / (2 * M)) * ‖S u - zI‖ ^ 2 +
      (2 * M)⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 + (gamma / 2) * ‖z - zBar‖ ^ 2 =
    (lam / 2) * (toFlatVec I zI ⬝ᵥ ((gramMatrix phi I + δ • 1)⁻¹ *ᵥ toFlatVec I zI)) +
      (2 * M)⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 + (gamma / 2) * ‖z - zBar‖ ^ 2 +
      (lam / 2) * ‖v‖ ^ 2 + (beta / (2 * M)) * ‖S v‖ ^ 2
  rw [hnorm_u, hnorm_Su]
  have hcross : (lam / 2) * (2 * ⟪uHat, v⟫_ℝ) +
      (beta / (2 * M)) * (2 * ⟪S uHat - zI, S v⟫_ℝ) = 0 := by
    have h0 := horth v
    have h1 : (lam / 2) * (2 * ⟪uHat, v⟫_ℝ) + (beta / (2 * M)) * (2 * ⟪S uHat - zI, S v⟫_ℝ) =
        lam * ⟪uHat, v⟫_ℝ + (beta / M) * ⟪S uHat - zI, S v⟫_ℝ := by
      field_simp [hM.ne']
    rw [h1, h0]
  linarith [hval_uHat, hcross]

/-- Exact completing-the-square reduction for the full-sample relaxed objective `relaxedObj` in
terms of `reducedFullObj`, valid for `0 < N`, `0 < lam`, and `0 < beta`. -/
theorem relaxedObj_eq_reducedFullObj_add (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (u : U) (z : LatentSpace n) :
    relaxedObj phi f y lam beta u z =
      reducedFullObj phi f y lam beta z +
        (lam / 2) * ‖u - representerMap phi Finset.univ lam beta z‖ ^ 2 +
        (beta / (2 * (N : ℝ))) *
          ‖samplingOp phi Finset.univ (u - representerMap phi Finset.univ lam beta z)‖ ^ 2 := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have h := miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta huniv 0 0 u z
  simp only [miniBatchObj_univ, reducedBatchObj_univ, zero_div, zero_mul, add_zero,
    Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Representer formula (`MinibatchGP.tex:475`, Eq. (2.16), Lemma 2.5): any minimizer
`(uDag, zDag)` of `miniBatchObj phi f y lam beta I u z + (gamma / 2) * ‖z - zBar‖ ^ 2` over
`Set.univ ×ˢ Optimization.productSet X` satisfies `uDag = representerMap phi I lam beta zDag`. -/
theorem representer_of_isMinOn_miniBatchObj
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {uDag : U} {zDag : LatentSpace n} (hzDag : zDag ∈ Optimization.productSet X)
    (hmin : IsMinOn
      (fun p : U × LatentSpace n ↦
        miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag)) :
    uDag = representerMap phi I lam beta zDag := by
  have hle : miniBatchObj phi f y lam beta I uDag zDag + (gamma / 2) * ‖zDag - zBar‖ ^ 2 ≤
      miniBatchObj phi f y lam beta I (representerMap phi I lam beta zDag) zDag +
        (gamma / 2) * ‖zDag - zBar‖ ^ 2 :=
    hmin (Set.mk_mem_prod (Set.mem_univ (representerMap phi I lam beta zDag)) hzDag)
  rw [miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar uDag zDag,
    miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar
      (representerMap phi I lam beta zDag) zDag] at hle
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, map_zero] at hle
  have hM : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hterm2 : 0 ≤ (beta / (2 * (I.card : ℝ))) *
      ‖samplingOp phi I (uDag - representerMap phi I lam beta zDag)‖ ^ 2 := by positivity
  have hsq : (lam / 2) * ‖uDag - representerMap phi I lam beta zDag‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖uDag - representerMap phi I lam beta zDag‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq (half_pos hlam)
  have hzero : ‖uDag - representerMap phi I lam beta zDag‖ = 0 := by
    nlinarith [norm_nonneg (uDag - representerMap phi I lam beta zDag)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Reduced finite-dimensional minimization (`MinibatchGP.tex:480`, Eq. (2.17), Lemma 2.5):
if `(uDag, zDag)` minimizes `miniBatchObj phi f y lam beta I u z + (gamma / 2) * ‖z - zBar‖ ^ 2`
over `Set.univ ×ˢ Optimization.productSet X`, then `zDag` minimizes
`reducedBatchObj phi f y lam beta I gamma zBar` over `Optimization.productSet X`. -/
theorem isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {uDag : U} {zDag : LatentSpace n}
    (hmin : IsMinOn
      (fun p : U × LatentSpace n ↦
        miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag)) :
    IsMinOn (reducedBatchObj phi f y lam beta I gamma zBar) (Optimization.productSet X) zDag := by
  intro z hz
  have hle : miniBatchObj phi f y lam beta I uDag zDag + (gamma / 2) * ‖zDag - zBar‖ ^ 2 ≤
      miniBatchObj phi f y lam beta I (representerMap phi I lam beta z) z +
        (gamma / 2) * ‖z - zBar‖ ^ 2 :=
    hmin (Set.mk_mem_prod (Set.mem_univ (representerMap phi I lam beta z)) hz)
  rw [miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar uDag zDag,
    miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar
      (representerMap phi I lam beta z) z] at hle
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, map_zero] at hle
  have hM : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hterm1 : 0 ≤ (lam / 2) * ‖uDag - representerMap phi I lam beta zDag‖ ^ 2 := by positivity
  have hterm2 : 0 ≤ (beta / (2 * (I.card : ℝ))) *
      ‖samplingOp phi I (uDag - representerMap phi I lam beta zDag)‖ ^ 2 := by positivity
  change reducedBatchObj phi f y lam beta I gamma zBar zDag ≤
    reducedBatchObj phi f y lam beta I gamma zBar z
  linarith

private lemma reducedBatchObj_patchOutside_le
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (I : Finset (Fin N))
    (gamma : ℝ) (zBar z : LatentSpace n) :
    reducedBatchObj phi f y lam beta I gamma zBar (patchOutside I zBar z) +
        (gamma / 2) * ∑ i ∈ Finset.univ \ I, ‖z i - zBar i‖ ^ 2 =
      reducedBatchObj phi f y lam beta I gamma zBar z := by
  rw [reducedBatchObj_def, reducedBatchObj_def, restrictBox_patchOutside]
  have hsum : ∑ i ∈ I, (f i (patchOutside I zBar z i) - y i) ^ 2 =
      ∑ i ∈ I, (f i (z i) - y i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  rw [hsum, norm_sq_sub_eq_patchOutside_add I zBar z]
  ring

/-- For `0 ≤ gamma` and `zBar ∈ Optimization.productSet X`, the patched vector
`patchOutside I zBar zDag` belongs to `Optimization.productSet X` and also minimizes
`reducedBatchObj` over `Optimization.productSet X` (Lemma 2.5, `MinibatchGP.tex:467-484`). -/
theorem isMinOn_reducedBatchObj_patchOutside
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {zBar : LatentSpace n} (hzBar : zBar ∈ Optimization.productSet X)
    {uDag : U} {zDag : LatentSpace n} (hzDag : zDag ∈ Optimization.productSet X)
    (hmin : IsMinOn
      (fun p : U × LatentSpace n ↦
        miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag)) :
    patchOutside I zBar zDag ∈ Optimization.productSet X ∧
      IsMinOn (reducedBatchObj phi f y lam beta I gamma zBar) (Optimization.productSet X)
        (patchOutside I zBar zDag) := by
  have hz_mem := patchOutside_mem_productSet I hzBar hzDag
  have hz_min := isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj hlam hbeta hI gamma zBar hmin
  refine ⟨hz_mem, fun z hz ↦ ?_⟩
  have hle_eq := reducedBatchObj_patchOutside_le phi f y lam beta I gamma zBar zDag
  have hrem : 0 ≤ (gamma / 2) * ∑ i ∈ Finset.univ \ I, ‖zDag i - zBar i‖ ^ 2 := by positivity
  have hle : reducedBatchObj phi f y lam beta I gamma zBar (patchOutside I zBar zDag) ≤
      reducedBatchObj phi f y lam beta I gamma zBar zDag := by linarith
  exact hle.trans (hz_min hz)

/-- When `0 < gamma` and `zBar ∈ Optimization.productSet X`, any minimizer `(uDag, zDag)` of the
proximal mini-batch objective agrees with `zBar` outside `I`, i.e. `zDag = patchOutside I zBar zDag`
(Lemma 2.5, `MinibatchGP.tex:467-484`). -/
theorem eq_patchOutside_of_isMinOn_miniBatchObj
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) {gamma : ℝ} (hgamma : 0 < gamma)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {zBar : LatentSpace n} (hzBar : zBar ∈ Optimization.productSet X)
    {uDag : U} {zDag : LatentSpace n} (hzDag : zDag ∈ Optimization.productSet X)
    (hmin : IsMinOn
      (fun p : U × LatentSpace n ↦
        miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag)) :
    zDag = patchOutside I zBar zDag := by
  have hz_min := isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj hlam hbeta hI gamma zBar hmin
  have hpatch_mem := patchOutside_mem_productSet I hzBar hzDag
  have hle : reducedBatchObj phi f y lam beta I gamma zBar zDag ≤
      reducedBatchObj phi f y lam beta I gamma zBar (patchOutside I zBar zDag) :=
    hz_min hpatch_mem
  have hle_eq := reducedBatchObj_patchOutside_le phi f y lam beta I gamma zBar zDag
  have hsum_le : (gamma / 2) * ∑ i ∈ Finset.univ \ I, ‖zDag i - zBar i‖ ^ 2 ≤ 0 := by linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ \ I, ‖zDag i - zBar i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero : ∑ i ∈ Finset.univ \ I, ‖zDag i - zBar i‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsum_le (half_pos hgamma)) hsum_nonneg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_zero
  rw [patchOutside_eq_self_iff]
  intro i hi
  have hi_mem : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hsq : ‖zDag i - zBar i‖ ^ 2 = 0 := hsum_zero i hi_mem
  have hnorm : ‖zDag i - zBar i‖ = 0 := by nlinarith [norm_nonneg (zDag i - zBar i)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Full equivalence between minimizing the infinite-dimensional proximal mini-batch objective over
`Set.univ ×ˢ Optimization.productSet X` and minimizing `reducedBatchObj` over
`Optimization.productSet X` paired with the representer formula
`uDag = representerMap phi I lam beta zDag` (Lemma 2.5, `MinibatchGP.tex:467-484`). -/
theorem isMinOn_miniBatchObj_iff_reducedBatchObj
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {uDag : U} {zDag : LatentSpace n} (hzDag : zDag ∈ Optimization.productSet X) :
    IsMinOn
        (fun p : U × LatentSpace n ↦
          miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag) ↔
      uDag = representerMap phi I lam beta zDag ∧
        IsMinOn (reducedBatchObj phi f y lam beta I gamma zBar) (Optimization.productSet X) zDag :=
        by
  constructor
  · intro hmin
    exact ⟨representer_of_isMinOn_miniBatchObj hlam hbeta hI gamma zBar hzDag hmin,
      isMinOn_reducedBatchObj_of_isMinOn_miniBatchObj hlam hbeta hI gamma zBar hmin⟩
  · rintro ⟨hu, hz⟩ p hp
    rcases hp with ⟨_, hpz⟩
    change miniBatchObj phi f y lam beta I uDag zDag + (gamma / 2) * ‖zDag - zBar‖ ^ 2 ≤
      miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2
    rw [miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar uDag zDag,
      miniBatchObj_add_prox_eq_reducedBatchObj phi f y hlam hbeta hI gamma zBar p.1 p.2,
      hu]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, map_zero]
    have hM : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have h1 : 0 ≤ (lam / 2) * ‖p.1 - representerMap phi I lam beta p.2‖ ^ 2 := by positivity
    have h2 : 0 ≤ (beta / (2 * (I.card : ℝ))) *
        ‖samplingOp phi I (p.1 - representerMap phi I lam beta p.2)‖ ^ 2 := by positivity
    have hle : reducedBatchObj phi f y lam beta I gamma zBar zDag ≤
        reducedBatchObj phi f y lam beta I gamma zBar p.2 := hz hpz
    linarith

/-- Full-sample specialization of `isMinOn_miniBatchObj_iff_reducedBatchObj`:
for `0 < N`, `0 < lam`, `0 < beta`, and `zDag ∈ Optimization.productSet X`, `(uDag, zDag)` minimizes
`relaxedObj phi f y lam beta p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2` over
`Set.univ ×ˢ Optimization.productSet X` iff `uDag = representerMap phi Finset.univ lam beta zDag`
and
`zDag` minimizes `fun z ↦ reducedFullObj phi f y lam beta z + (gamma / 2) * ‖z - zBar‖ ^ 2`
over `Optimization.productSet X`. -/
theorem isMinOn_relaxedObj_iff_reducedFullObj (hN : 0 < N)
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {uDag : U} {zDag : LatentSpace n} (hzDag : zDag ∈ Optimization.productSet X) :
    IsMinOn
        (fun p : U × LatentSpace n ↦
          relaxedObj phi f y lam beta p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag) ↔
      uDag = representerMap phi Finset.univ lam beta zDag ∧
        IsMinOn (fun z ↦ reducedFullObj phi f y lam beta z + (gamma / 2) * ‖z - zBar‖ ^ 2)
          (Optimization.productSet X) zDag := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have h := isMinOn_miniBatchObj_iff_reducedBatchObj
    (phi := phi) (f := f) (y := y) hlam hbeta huniv gamma zBar (uDag := uDag) hzDag
  have hfun : reducedBatchObj phi f y lam beta Finset.univ gamma zBar =
      fun z ↦ reducedFullObj phi f y lam beta z + (gamma / 2) * ‖z - zBar‖ ^ 2 :=
    funext fun z ↦ reducedBatchObj_univ phi f y lam beta gamma zBar z
  rw [hfun] at h
  simpa only [miniBatchObj_univ] using h

private lemma convexOn_quadForm_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : ∀ u v : ι → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by simpa using hA.isHermitian.apply i j
    rw [hij]
    ring
  have hdiff :
      a * (x ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ y)) -
          ((a • x + b • y) ⬝ᵥ (A *ᵥ (a • x + b • y))) =
        (a * b) * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) := by
    have hlin : (a • x + b • y) ⬝ᵥ (A *ᵥ (a • x + b • y)) =
        a ^ 2 * (x ⬝ᵥ (A *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (A *ᵥ y)) +
          b ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm y x]
      ring
    have hxy : (x - y) ⬝ᵥ (A *ᵥ (x - y)) =
        (x ⬝ᵥ (A *ᵥ x)) - 2 * (x ⬝ᵥ (A *ᵥ y)) + (y ⬝ᵥ (A *ᵥ y)) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm y x]
      ring
    rw [hlin, hxy]
    have ha' : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
        _ = a * b := by ring
    have hb' : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
        _ = a * b := by ring
    calc a * (x ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ y)) -
            (a ^ 2 * (x ⬝ᵥ (A *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (A *ᵥ y)) +
              b ^ 2 * (y ⬝ᵥ (A *ᵥ y)))
        = (a - a ^ 2) * (x ⬝ᵥ (A *ᵥ x)) - 2 * a * b * (x ⬝ᵥ (A *ᵥ y)) +
            (b - b ^ 2) * (y ⬝ᵥ (A *ᵥ y)) := by ring
      _ = (a * b) * (x ⬝ᵥ (A *ᵥ x)) - 2 * a * b * (x ⬝ᵥ (A *ᵥ y)) +
            (a * b) * (y ⬝ᵥ (A *ᵥ y)) := by rw [ha', hb']
      _ = (a * b) * (x ⬝ᵥ (A *ᵥ x) - 2 * (x ⬝ᵥ (A *ᵥ y)) + y ⬝ᵥ (A *ᵥ y)) := by ring
  have hnonneg : 0 ≤ (a * b) * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) :=
    mul_nonneg (mul_nonneg ha hb)
      (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - y))
  simp only [smul_eq_mul]
  linarith

/-- Convexity of the quadratic kernel-ridge term in `reducedFullObj`:
for `0 ≤ lam` and `0 ≤ beta`, `z ↦ (lam / 2) * (toFlatVec Finset.univ (restrictBox Finset.univ z)`
`⬝ᵥ ((gramMatrix phi Finset.univ + (lam * N / beta) • 1)⁻¹ *ᵥ ...))` is `ConvexOn ℝ Set.univ`. -/
theorem convexOn_reducedFullQuad (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta) :
    ConvexOn ℝ Set.univ fun z : LatentSpace n ↦
      (lam / 2) *
        (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
          ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
            toFlatVec Finset.univ (restrictBox Finset.univ z))) := by
  have hδ : 0 ≤ lam * (N : ℝ) / beta := div_nonneg (mul_nonneg hlam (Nat.cast_nonneg N)) hbeta
  have hpsd : (gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) •
      (1 : Matrix (FlatIdx n Finset.univ) (FlatIdx n Finset.univ) ℝ)).PosSemidef :=
    (gramMatrix_posSemidef phi Finset.univ).add (Matrix.PosSemidef.one.smul hδ)
  have hinv_psd := hpsd.inv
  let L : LatentSpace n →ₗ[ℝ] (FlatIdx n Finset.univ → ℝ) :=
    (toFlatVec Finset.univ).comp (restrictBox Finset.univ).toLinearMap
  have hq : ConvexOn ℝ (L ⁻¹' Set.univ)
      ((fun x : FlatIdx n Finset.univ → ℝ ↦
        x ⬝ᵥ ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ x)) ∘ L) :=
    (convexOn_quadForm_of_posSemidef hinv_psd).comp_linearMap L
  rw [Set.preimage_univ] at hq
  exact hq.smul (div_nonneg hlam zero_le_two)

/-- Existence of a constrained minimizer `(uDag, zDag)` for the proximal mini-batch objective over
`Set.univ ×ˢ Optimization.productSet X` when each `X i` is compact and nonempty and each `f i` is
continuous on `X i` (Lemma 2.5, `MinibatchGP.tex:467-484`). -/
theorem exists_isMinOn_miniBatchObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {I : Finset (Fin N)} (hI : I.Nonempty) (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) :
    ∃ uDag : U, ∃ zDag ∈ Optimization.productSet X,
      IsMinOn
        (fun p : U × LatentSpace n ↦
          miniBatchObj phi f y lam beta I p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) (uDag, zDag) := by
  have hcomp : IsCompact (Optimization.productSet X) := isCompact_productSet hXc
  have hne : (Optimization.productSet X).Nonempty := Optimization.nonempty_productSet_iff.mpr hXn
  have hcont_lin : Continuous fun z : LatentSpace n ↦ toFlatVec I (restrictBox I z) :=
    (continuous_toFlatVec I).comp (restrictBox I).continuous
  have hcont_quad : Continuous fun z : LatentSpace n ↦
      (lam / 2) *
        (toFlatVec I (restrictBox I z) ⬝ᵥ
          ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
            toFlatVec I (restrictBox I z))) := by
    refine continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
    refine ((continuous_apply p).comp hcont_lin).mul ?_
    refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
    exact continuous_const.mul ((continuous_apply q).comp hcont_lin)
  have hcont_loss : ContinuousOn
      (fun z : LatentSpace n ↦ (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2)
      (Optimization.productSet X) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetSum I fun i _ ↦ ?_
    have hcoord : Continuous fun z : LatentSpace n ↦ z i :=
      (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    have hmaps : MapsTo (fun z : LatentSpace n ↦ z i) (Optimization.productSet X) (X i) :=
      fun z hz ↦ (Optimization.mem_productSet_iff.mp hz) i
    exact (((hf i).comp hcoord.continuousOn hmaps).sub continuousOn_const).pow 2
  have hcont_prox : Continuous fun z : LatentSpace n ↦ (gamma / 2) * ‖z - zBar‖ ^ 2 :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hcont_red :
      ContinuousOn (reducedBatchObj phi f y lam beta I gamma zBar) (Optimization.productSet X) := by
    have hfun : reducedBatchObj phi f y lam beta I gamma zBar =
        fun z ↦
          (lam / 2) *
              (toFlatVec I (restrictBox I z) ⬝ᵥ
                ((gramMatrix phi I + (lam * (I.card : ℝ) / beta) • 1)⁻¹ *ᵥ
                  toFlatVec I (restrictBox I z))) +
            (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 +
            (gamma / 2) * ‖z - zBar‖ ^ 2 :=
      funext fun z ↦ reducedBatchObj_def phi f y lam beta I gamma zBar z
    rw [hfun]
    exact (hcont_quad.continuousOn.add hcont_loss).add hcont_prox.continuousOn
  obtain ⟨zDag, hzDag, hmin_red⟩ := hcomp.exists_isMinOn hne hcont_red
  refine ⟨representerMap phi I lam beta zDag, zDag, hzDag, ?_⟩
  exact (isMinOn_miniBatchObj_iff_reducedBatchObj hlam hbeta hI gamma zBar hzDag).mpr
    ⟨rfl, hmin_red⟩

end Representer

end Papers.arxiv_2306_00307
