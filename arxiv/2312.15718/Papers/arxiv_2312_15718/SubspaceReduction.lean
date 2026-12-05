module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Stationarity
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Reduction, Relaxed Switch Condition, and Numerical Parameter Remarks

Formalizes compiled Sections 6.1.1, 6.1.2, and 6.1.3 of Wu–Pan–Yang (`arXiv:2312.15718v1`, LaTeX
labels `sec7.1.1`, `sec7.1.3`, `sec7.1.4`), under standard Lean axioms:

- Subspace embedding/restriction `subspaceInject` and `subspaceProj`, and reduced subproblem data
  `reducedMat`, `reducedGrad`, `reducedB`, `reducedBNzRows`, `reducedBTilde`, `reducedPi`, and
  `reducedTheta` (`\eqref{reduce_pn}`).
- **Lemma 6.1** (`lemma_subspace_obj_eq`, `lemma_subspace_infDist_eq`,
  `lemma_subspace_inexact_iff`, `lemma_subspace_inexact_infDist_iff`,
  `lemma_subspace_isInexactNewtonCond_iff`): equivalence between the full-space subproblem
  `\eqref{subp}` (`main.tex:153`) and the reduced-dimension subproblem `\eqref{reduce_pn}`
  (`main.tex:985`), including the orthogonal normal-cone decomposition on `S^c`.
- **Section 6.1.2** (`RelaxedSwitchCond`,
  `relaxedSwitchCond_iff_switchCond_of_lt`, `exists_k0_relaxedSwitchCond_eq`,
  `exists_relaxedSwitchCond_not_switchCond_of_ge_one`): the relaxed switch condition
  `\eqref{relax-condition}` (`main.tex:1016`) and its eventual equivalence to
  `\eqref{switch-condition}` (`main.tex:136`).
- **Section 6.1.3** (`sec613_sigma_violates_PGiPNParam`,
  `sec613_param_valid_of_sigma_lt_half`): check that the experimental parameter choice `\sigma =
  1/2` in Section 6.1.3 (`\label{sec7.1.4}`, `main.tex:1027`) lies outside the open interval
  `\sigma \in (0, 1/2)` required by Algorithm 2 (`PGiPNParam`).

## Source correspondence

Formalizes Lemma `\ref{lemma-subspace}` (Lemma 6.1), equations `\eqref{reduce_pn}` and
`\eqref{relax-condition}`, and the parameter choice remark from `main.tex` (L979–1030, compiled
Sections 6.1.1, 6.1.2, and 6.1.3, labeled `sec7.1.1`, `sec7.1.3`, `sec7.1.4`).

## Formalization Notes

In `main.tex:1027` (compiled Section 6.1.3), the numerical experiments set
`\sigma = 1/2`, violating the strict upper bound `\sigma < 1/2` in Algorithm 2 (`main.tex:571`,
`PGiPNParam`). This is verified explicitly in `sec613_sigma_violates_PGiPNParam`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2312_15718

/-! ### Subspace Embedding, Coordinate Restriction, and Reduced Data -/

section SubspaceData

private theorem toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin A x = WithLp.toLp 2 (A.mulVec x.ofLp) := rfl

private theorem sum_fin_eq_sum_coe {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℝ)
    (hg : ∀ i, i ∉ S → g i = 0) : ∑ i : Fin n, g i = ∑ i : S, g i.1 := by
  have hsub : ∑ i : Fin n, g i = ∑ i ∈ S, g i :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hg i hi).symm
  rw [hsub, ← Finset.sum_coe_sort S g]

/-- Canonical linear isometric embedding `EuclideanSpace ℝ S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`
extending `v : EuclideanSpace ℝ S` by zero outside `S`. -/
noncomputable def subspaceInject {n : ℕ} (S : Finset (Fin n)) :
    EuclideanSpace ℝ S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i : Fin n ↦ if h : i ∈ S then v ⟨i, h⟩ else 0)
  map_add' v w := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin n, (if h : i ∈ S then v ⟨i, h⟩ else 0) ^ 2 = ∑ i : S, v i ^ 2
    rw [sum_fin_eq_sum_coe S _ fun i hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Definitional unfolding of `subspaceInject`. -/
theorem subspaceInject_def {n : ℕ} (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    subspaceInject S v = WithLp.toLp 2 (fun i : Fin n ↦ if h : i ∈ S then v ⟨i, h⟩ else 0) := by
  rfl

/-- Evaluation of `subspaceInject S v` at an index `i ∈ S`. -/
@[simp]
theorem subspaceInject_apply_mem {n : ℕ} {S : Finset (Fin n)} (v : EuclideanSpace ℝ S)
    {i : Fin n} (hi : i ∈ S) : subspaceInject S v i = v ⟨i, hi⟩ := by
  rw [subspaceInject_def]; dsimp; simp [hi]

/-- Evaluation of `subspaceInject S v` at an index `i ∉ S`. -/
@[simp]
theorem subspaceInject_apply_notMem {n : ℕ} {S : Finset (Fin n)} (v : EuclideanSpace ℝ S)
    {i : Fin n} (hi : i ∉ S) : subspaceInject S v i = 0 := by
  rw [subspaceInject_def]; dsimp; simp [hi]

/-- Evaluation of `subspaceInject S v` at an element `i : S`. -/
theorem subspaceInject_apply_coe {n : ℕ} {S : Finset (Fin n)} (v : EuclideanSpace ℝ S) (i : S) :
    subspaceInject S v i.1 = v i := subspaceInject_apply_mem v i.2

/-- The support of `subspaceInject S v` is contained in `S`. -/
theorem suppFinset_subspaceInject_subset {n : ℕ} (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    suppFinset (subspaceInject S v) ⊆ S := fun _ hi ↦ by
  by_contra hnot; exact mem_suppFinset_iff.mp hi (subspaceInject_apply_notMem v hnot)

/-- Canonical coordinate restriction `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ S` sending
`x` to its restriction `x_S`. -/
noncomputable def subspaceProj {n : ℕ} (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ S :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun i : S ↦ x i.1)
     map_add' := fun x y ↦ by ext i; simp [PiLp.add_apply]
     map_smul' := fun c x ↦ by ext i; simp [PiLp.smul_apply] } :
     EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ S).toContinuousLinearMap

/-- Definitional unfolding of `subspaceProj`. -/
theorem subspaceProj_def {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceProj S x = WithLp.toLp 2 (fun i : S ↦ x i.1) := by rfl

/-- Coordinate evaluation formula for `subspaceProj`. -/
@[simp]
theorem subspaceProj_apply {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : S) :
    subspaceProj S x i = x i.1 := by rfl

/-- `subspaceProj S` is a left inverse to `subspaceInject S`. -/
@[simp]
theorem subspaceProj_subspaceInject {n : ℕ} (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    subspaceProj S (subspaceInject S v) = v := by
  ext i; rw [subspaceProj_apply, subspaceInject_apply_coe]

/-- Vectors supported inside `S` are fixed by `subspaceInject S ∘ subspaceProj S`. -/
theorem subspaceInject_subspaceProj_of_supp_subset {n : ℕ} {S : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : suppFinset x ⊆ S) :
    subspaceInject S (subspaceProj S x) = x := by
  ext i; by_cases hi : i ∈ S
  · rw [subspaceInject_apply_mem _ hi, subspaceProj_apply]
  · rw [subspaceInject_apply_notMem _ hi]; symm; by_contra hne
    exact hi (hx (mem_suppFinset_iff.mpr hne))

/-- Every vector is recovered by projecting onto and injecting from its own support. -/
@[simp]
theorem subspaceInject_subspaceProj_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    subspaceInject (suppFinset x) (subspaceProj (suppFinset x) x) = x :=
  subspaceInject_subspaceProj_of_supp_subset Finset.Subset.rfl

/-- Adjunction identity `⟪subspaceInject S v, x⟫_ℝ = ⟪v, subspaceProj S x⟫_ℝ`. -/
theorem inner_subspaceInject_left {n : ℕ} (S : Finset (Fin n)) (v : EuclideanSpace ℝ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪subspaceInject S v, x⟫_ℝ = ⟪v, subspaceProj S x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [sum_fin_eq_sum_coe S _ fun i hi ↦ by rw [subspaceInject_apply_notMem v hi, mul_zero]]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [subspaceInject_apply_coe, subspaceProj_apply]

/-- Symmetric adjunction identity `⟪x, subspaceInject S v⟫_ℝ = ⟪subspaceProj S x, v⟫_ℝ`. -/
theorem inner_subspaceInject_right {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ S) : ⟪x, subspaceInject S v⟫_ℝ = ⟪subspaceProj S x, v⟫_ℝ := by
  rw [real_inner_comm, inner_subspaceInject_left, real_inner_comm]

/-- `subspaceProj S` is nonexpansive (`‖x_S‖ ≤ ‖x‖`). -/
theorem norm_subspaceProj_le {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖subspaceProj S x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs, subspaceProj_apply]
  rw [Finset.sum_coe_sort S (fun i : Fin n ↦ (x i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ sq_nonneg _

/-- The range of `subspaceInject Sᶜ` equals `{z | ∀ i ∈ S, z i = 0}`, corresponding to
`Range(I_{S^c \cdot}ᵀ)` in `main.tex:1010`. -/
theorem range_subspaceInject_compl_eq {n : ℕ} (S : Finset (Fin n)) :
    (LinearMap.range (subspaceInject Sᶜ).toLinearMap : Set (EuclideanSpace ℝ (Fin n))) =
      {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ S, z i = 0} := by
  ext z
  simp only [SetLike.mem_coe, LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_ofPred_eq]
  refine ⟨fun ⟨w, hw⟩ i hi ↦ hw ▸ subspaceInject_apply_notMem w (Finset.notMem_compl.mpr hi),
    fun hz ↦ ⟨subspaceProj Sᶜ z, subspaceInject_subspaceProj_of_supp_subset fun i hi ↦
      Finset.mem_compl.mpr fun hiS ↦ mem_suppFinset_iff.mp hi (hz i hiS)⟩⟩

/-- Principal submatrix `G_{S, S}` for `G : Matrix (Fin n) (Fin n) ℝ` and `S : Finset (Fin n)`. -/
def reducedMat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Matrix S S ℝ :=
  G.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `reducedMat`. -/
theorem reducedMat_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    reducedMat G S = G.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `reducedMat`. -/
@[simp]
theorem reducedMat_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (i j : S) :
    reducedMat G S i j = G i.1 j.1 := by rfl

/-- Symmetry is preserved under passing to `reducedMat G S`. -/
theorem isSymm_reducedMat_of_isSymm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    (S : Finset (Fin n)) : (reducedMat G S).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, reducedMat_apply]
  exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j.1 i.1) hG).symm

/-- Action of `reducedMat G S` equals restricting `G (subspaceInject S v)` to `S`. -/
theorem toEuclideanLin_reducedMat_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (v : EuclideanSpace ℝ S) :
    Matrix.toEuclideanLin (reducedMat G S) v =
      subspaceProj S (Matrix.toEuclideanLin G (subspaceInject S v)) := by
  ext i; rw [subspaceProj_apply, toEuclideanLin_apply, toEuclideanLin_apply]
  change (reducedMat G S).mulVec v.ofLp i = G.mulVec (subspaceInject S v).ofLp i.1
  simp only [Matrix.mulVec, dotProduct, reducedMat_apply]
  rw [sum_fin_eq_sum_coe S _ fun j hj ↦ by
    change G i.1 j * subspaceInject S v j = 0; rw [subspaceInject_apply_notMem v hj, mul_zero]]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change G i.1 j.1 * v j = G i.1 j.1 * subspaceInject S v j.1; rw [subspaceInject_apply_coe]

/-- Quadratic/bilinear pairing identity for `reducedMat G S`. -/
theorem inner_toEuclideanLin_reducedMat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (v w : EuclideanSpace ℝ S) :
    ⟪v, Matrix.toEuclideanLin (reducedMat G S) w⟫_ℝ =
      ⟪subspaceInject S v, Matrix.toEuclideanLin G (subspaceInject S w)⟫_ℝ := by
  rw [toEuclideanLin_reducedMat_eq, inner_subspaceInject_left]

/-- Positive semidefinite lower bound `G ⪰ c I` transfers to `reducedMat G S ⪰ c I_S`. -/
theorem matrixGeScalarId_reducedMat {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hG : MatrixGeScalarId G c) (S : Finset (Fin n)) :
    (reducedMat G S - c • (1 : Matrix S S ℝ)).PosSemidef := by
  rw [matrixGeScalarId_def] at hG
  have hsub := hG.submatrix (Subtype.val : S → Fin n)
  rwa [show (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix Subtype.val Subtype.val =
      reducedMat G S - c • (1 : Matrix S S ℝ) by ext i j; simp [reducedMat_apply, Matrix.one_apply]]
    at hsub

/-- Restricted gradient `[∇f(x^k)]_S ∈ EuclideanSpace ℝ S`. -/
noncomputable def reducedGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ S := subspaceProj S (gradMap f xk)

/-- Definitional unfolding of `reducedGrad`. -/
theorem reducedGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) : reducedGrad f S xk = subspaceProj S (gradMap f xk) := by rfl

/-- Coordinate evaluation of `reducedGrad`. -/
@[simp]
theorem reducedGrad_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) (i : S) : reducedGrad f S xk i = gradMap f xk i.1 := by rfl

/-- Inner product pairing with `reducedGrad f S xk`. -/
theorem inner_reducedGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ S) :
    ⟪reducedGrad f S xk, v⟫_ℝ = ⟪gradMap f xk, subspaceInject S v⟫_ℝ := by
  rw [reducedGrad_def, inner_subspaceInject_right]

/-- Submatrix `B_{Tᶜ, S}` for `B : Matrix (Fin p) (Fin n) ℝ`, `T : Finset (Fin p)`, and
`S : Finset (Fin n)`. -/
def reducedB {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) : Matrix ↥Tᶜ ↥S ℝ := B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `reducedB`. -/
theorem reducedB_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) : reducedB B T S = B.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `reducedB`. -/
@[simp]
theorem reducedB_apply {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) (j : ↥Tᶜ) (i : ↥S) : reducedB B T S j i = B j.1 i.1 := by rfl

/-- Index finset of rows of `B_{Tᶜ, S}` containing at least one nonzero entry. -/
noncomputable def reducedBNzRows {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) : Finset ↥Tᶜ := by
  classical exact Finset.univ.filter fun j : ↥Tᶜ ↦ ∃ i : ↥S, reducedB B T S j i ≠ 0

/-- Definitional unfolding of `reducedBNzRows`. -/
theorem reducedBNzRows_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) :
    reducedBNzRows B T S =
      (by classical exact Finset.univ.filter fun j : ↥Tᶜ ↦ ∃ i : ↥S, reducedB B T S j i ≠ 0) := by
  rfl

/-- Membership characterization for `reducedBNzRows`. -/
@[simp]
theorem mem_reducedBNzRows_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ} {T : Finset (Fin p)}
    {S : Finset (Fin n)} {j : ↥Tᶜ} :
    j ∈ reducedBNzRows B T S ↔ ∃ i : ↥S, reducedB B T S j i ≠ 0 := by
  classical simp [reducedBNzRows_def]

/-- Matrix `B̃_k` obtained by removing the all-zero rows of `B_{Tᶜ, S}` (`main.tex:984`). -/
noncomputable def reducedBTilde {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) : Matrix (reducedBNzRows B T S) ↥S ℝ :=
  (reducedB B T S).submatrix Subtype.val id

/-- Definitional unfolding of `reducedBTilde`. -/
theorem reducedBTilde_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) :
    reducedBTilde B T S = (reducedB B T S).submatrix Subtype.val id := by rfl

/-- Entrywise evaluation of `reducedBTilde`. -/
@[simp]
theorem reducedBTilde_apply {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (T : Finset (Fin p))
    (S : Finset (Fin n)) (j : reducedBNzRows B T S) (i : ↥S) :
    reducedBTilde B T S j i = reducedB B T S j.1 i := by rfl

/-- Removing all-zero rows does not change the null space: `B̃_k v = 0 ↔ B_{Tᶜ, S} v = 0`. -/
theorem toEuclideanLin_reducedBTilde_eq_zero_iff {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (T : Finset (Fin p)) (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    Matrix.toEuclideanLin (reducedBTilde B T S) v = 0 ↔
      Matrix.toEuclideanLin (reducedB B T S) v = 0 := by
  simp only [PiLp.ext_iff, toEuclideanLin_apply, PiLp.zero_apply]
  change (∀ j : reducedBNzRows B T S, (reducedBTilde B T S).mulVec v.ofLp j = 0) ↔
    (∀ j : ↥Tᶜ, (reducedB B T S).mulVec v.ofLp j = 0)
  refine ⟨fun h j ↦ ?_, fun h j ↦ by simpa [Matrix.mulVec, dotProduct] using h j.1⟩
  by_cases hj : j ∈ reducedBNzRows B T S
  · simpa [Matrix.mulVec, dotProduct] using h ⟨j, hj⟩
  · rw [mem_reducedBNzRows_iff, not_exists] at hj; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [not_not.mp (hj i), zero_mul]

/-- `B_{Tᶜ, S} v = 0` holds iff `(matMulLin B (subspaceInject S v)) j = 0` for all `j ∈ Tᶜ`. -/
theorem toEuclideanLin_reducedB_eq_zero_iff {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (T : Finset (Fin p)) (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    Matrix.toEuclideanLin (reducedB B T S) v = 0 ↔
      ∀ j ∈ Tᶜ, (matMulLin B (subspaceInject S v)) j = 0 := by
  have hcoord : ∀ (j : Fin p) (hj : j ∈ Tᶜ),
      (Matrix.toEuclideanLin (reducedB B T S) v) ⟨j, hj⟩ =
        (matMulLin B (subspaceInject S v)) j := fun j hj ↦ by
    rw [toEuclideanLin_apply, matMulLin_apply_coord]
    change ∑ i : ↥S, reducedB B T S ⟨j, hj⟩ i * v i = ∑ i : Fin n, B j i * subspaceInject S v i
    rw [sum_fin_eq_sum_coe S _ fun i hi ↦ by rw [subspaceInject_apply_notMem v hi, mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [reducedB_apply, subspaceInject_apply_coe]
  rw [PiLp.ext_iff]; simp only [PiLp.zero_apply]
  exact ⟨fun h j hj ↦ (hcoord j hj).symm.trans (h ⟨j, hj⟩),
    fun h ⟨j, hj⟩ ↦ (hcoord j hj).trans (h j hj)⟩

/-- Reduced feasible polyhedron `Π̂_k` consisting of `v ∈ ℝ^{|S_k|}` with `B_{T_kᶜ, S_k} v = 0`
and `l_{S_k} ≤ v ≤ u_{S_k}` (equivalently defined with `B̃_k` as in `\eqref{reduce_pn}`). -/
def reducedPi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (suppFinset xk)) :=
  {v | Matrix.toEuclideanLin (reducedB B (suppFinset (matMulLin B xk)) (suppFinset xk)) v = 0 ∧
    ∀ i : suppFinset xk, l i.1 ≤ v i ∧ v i ≤ u i.1}

/-- Definitional unfolding of `reducedPi`. -/
theorem reducedPi_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n)) :
    reducedPi B l u xk =
      {v | Matrix.toEuclideanLin
        (reducedB B (suppFinset (matMulLin B xk)) (suppFinset xk)) v = 0 ∧
        ∀ i : suppFinset xk, l i.1 ≤ v i ∧ v i ≤ u i.1} := by rfl

/-- Membership characterization of `reducedPi` in terms of `reducedB`. -/
@[simp]
theorem mem_reducedPi_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u xk : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (suppFinset xk)} :
    v ∈ reducedPi B l u xk ↔
      Matrix.toEuclideanLin (reducedB B (suppFinset (matMulLin B xk)) (suppFinset xk)) v = 0 ∧
        ∀ i : suppFinset xk, l i.1 ≤ v i ∧ v i ≤ u i.1 := by rw [reducedPi_def]; rfl

/-- Membership characterization of `reducedPi` using the zero-row-pruned matrix `B̃_k` of
`main.tex:982`. -/
theorem mem_reducedPi_iff_BTilde {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u xk : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (suppFinset xk)} :
    v ∈ reducedPi B l u xk ↔
      Matrix.toEuclideanLin
        (reducedBTilde B (suppFinset (matMulLin B xk)) (suppFinset xk)) v = 0 ∧
        ∀ i : suppFinset xk, l i.1 ≤ v i ∧ v i ≤ u i.1 := by
  rw [mem_reducedPi_iff, toEuclideanLin_reducedBTilde_eq_zero_iff]

/-- `reducedPi B l u xk` is closed. -/
theorem isClosed_reducedPi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xk : EuclideanSpace ℝ (Fin n)) : IsClosed (reducedPi B l u xk) := by
  let L := (Matrix.toEuclideanLin
    (reducedB B (suppFinset (matMulLin B xk)) (suppFinset xk))).toContinuousLinearMap
  have heq : reducedPi B l u xk = (L ⁻¹' {0}) ∩ (⋂ i : suppFinset xk,
      {v : EuclideanSpace ℝ (suppFinset xk) | l i.1 ≤ v i ∧ v i ≤ u i.1}) := by
    ext v; simp [mem_reducedPi_iff, L]
  rw [heq]
  exact (isClosed_singleton.preimage L.continuous).inter (isClosed_iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
      (isClosed_le (EuclideanSpace.proj i).continuous continuous_const))

/-- `reducedPi B l u xk` is convex. -/
theorem convex_reducedPi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xk : EuclideanSpace ℝ (Fin n)) : Convex ℝ (reducedPi B l u xk) := by
  intro v hv w hw a b ha hb hab; rw [mem_reducedPi_iff] at hv hw ⊢
  refine ⟨by rw [map_add, map_smul, map_smul, hv.1, hw.1, smul_zero, smul_zero, add_zero],
    fun i ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hvi := hv.2 i; have hwi := hw.2 i
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hvi.1 ha, mul_le_mul_of_nonneg_left hwi.1 hb,
      show a * l i.1 + b * l i.1 = l i.1 by rw [← add_mul, hab, one_mul]],
    by linarith [mul_le_mul_of_nonneg_left hvi.2 ha, mul_le_mul_of_nonneg_left hwi.2 hb,
      show a * u i.1 + b * u i.1 = u i.1 by rw [← add_mul, hab, one_mul]]⟩

/-- When `xk ∈ boxSet l u`, its restriction `subspaceProj (suppFinset xk) xk` lies in
`reducedPi B l u xk`. -/
theorem self_mem_reducedPi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u) :
    subspaceProj (suppFinset xk) xk ∈ reducedPi B l u xk := by
  rw [mem_reducedPi_iff]
  refine ⟨(toEuclideanLin_reducedB_eq_zero_iff B _ _ _).mpr fun j hj ↦ ?_,
    fun i ↦ mem_boxSet_iff.mp hxk i.1⟩
  rw [subspaceInject_subspaceProj_self]
  by_contra hne; exact Finset.notMem_compl.mpr (mem_suppFinset_iff.mpr hne) hj

/-- Under `l ≤ 0 ≤ u`, `subspaceInject (suppFinset xk) vHat ∈ PiMap B l u xk ↔ vHat ∈ reducedPi`.
-/
theorem subspaceInject_mem_PiMap_iff {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    subspaceInject (suppFinset xk) vHat ∈ PiMap B l u xk ↔ vHat ∈ reducedPi B l u xk := by
  rw [mem_PiMap_iff, mem_reducedPi_iff, mem_boxSet_iff, toEuclideanLin_reducedB_eq_zero_iff]
  constructor
  · rintro ⟨hbox, _, hsuppB⟩
    refine ⟨fun j hj ↦ by
        by_contra hne; exact Finset.notMem_compl.mpr (hsuppB (mem_suppFinset_iff.mpr hne)) hj,
      fun i ↦ by have hi := hbox i.1; rwa [subspaceInject_apply_coe] at hi⟩
  · rintro ⟨hB, hbox⟩
    refine ⟨fun i ↦ ?_, suppFinset_subspaceInject_subset (suppFinset xk) vHat, fun j hj ↦ ?_⟩
    · by_cases hi : i ∈ suppFinset xk
      · rw [subspaceInject_apply_mem vHat hi]; exact hbox ⟨i, hi⟩
      · rw [subspaceInject_apply_notMem vHat hi]; exact ⟨hl i, hu i⟩
    · by_contra hjT; exact mem_suppFinset_iff.mp hj (hB j (Finset.mem_compl.mpr hjT))

/-- Under `l ≤ 0 ≤ u`, `PiMap B l u xk` is the isometric image of `reducedPi B l u xk`. -/
theorem PiMap_eq_image_reducedPi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) :
    PiMap B l u xk = (subspaceInject (suppFinset xk)) '' (reducedPi B l u xk) := by
  ext y; constructor
  · intro hy
    refine ⟨subspaceProj (suppFinset xk) y, ?_,
      subspaceInject_subspaceProj_of_supp_subset (mem_PiMap_iff.mp hy).2.1⟩
    rwa [← subspaceInject_mem_PiMap_iff B hl hu,
      subspaceInject_subspaceProj_of_supp_subset (mem_PiMap_iff.mp hy).2.1]
  · rintro ⟨v, hv, rfl⟩; exact (subspaceInject_mem_PiMap_iff B hl hu v).mpr hv

/-- Reduced second-order subproblem objective `θ_k(v̂)` from `\eqref{reduce_pn}`
(`main.tex:985-989`). -/
noncomputable def reducedTheta {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) (vHat : EuclideanSpace ℝ (suppFinset xk)) : EReal :=
  let S := suppFinset xk; let vk := subspaceProj S xk
  ((f (subspaceInject S vk) + ⟪reducedGrad f S xk, vHat - vk⟫_ℝ +
    (1 / 2 : ℝ) * ⟪vHat - vk, Matrix.toEuclideanLin (reducedMat Gk S) (vHat - vk)⟫_ℝ : ℝ) :
      EReal) + VariationalAnalysis.charIndicator (reducedPi B l u xk) vHat

/-- Definitional unfolding of `reducedTheta`. -/
theorem reducedTheta_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    reducedTheta f B l u xk Gk vHat =
      ((f (subspaceInject (suppFinset xk) (subspaceProj (suppFinset xk) xk)) +
        ⟪reducedGrad f (suppFinset xk) xk, vHat - subspaceProj (suppFinset xk) xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪vHat - subspaceProj (suppFinset xk) xk,
          Matrix.toEuclideanLin (reducedMat Gk (suppFinset xk))
            (vHat - subspaceProj (suppFinset xk) xk)⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (reducedPi B l u xk) vHat := by rfl

/-- On `reducedPi B l u xk`, `reducedTheta` equals the finite real quadratic model. -/
@[simp]
theorem reducedTheta_of_mem {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (Gk : Matrix (Fin n) (Fin n) ℝ) {vHat : EuclideanSpace ℝ (suppFinset xk)}
    (hv : vHat ∈ reducedPi B l u xk) :
    reducedTheta f B l u xk Gk vHat =
      ((f xk + ⟪reducedGrad f (suppFinset xk) xk, vHat - subspaceProj (suppFinset xk) xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪vHat - subspaceProj (suppFinset xk) xk,
          Matrix.toEuclideanLin (reducedMat Gk (suppFinset xk))
            (vHat - subspaceProj (suppFinset xk) xk)⟫_ℝ : ℝ) : EReal) := by
  rw [reducedTheta_def, subspaceInject_subspaceProj_self,
    VariationalAnalysis.charIndicator_of_mem hv, add_zero]

/-- Outside `reducedPi B l u xk`, `reducedTheta` equals `⊤`. -/
@[simp]
theorem reducedTheta_of_notMem {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (Gk : Matrix (Fin n) (Fin n) ℝ) {vHat : EuclideanSpace ℝ (suppFinset xk)}
    (hv : vHat ∉ reducedPi B l u xk) :
    reducedTheta f B l u xk Gk vHat = ⊤ := by
  rw [reducedTheta_def, VariationalAnalysis.charIndicator_of_notMem hv, EReal.coe_add_top]

/-- `reducedTheta` never attains `⊥`. -/
@[simp]
theorem reducedTheta_ne_bot {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    reducedTheta f B l u xk Gk vHat ≠ ⊥ := by
  by_cases hv : vHat ∈ reducedPi B l u xk
  · rw [reducedTheta_of_mem f B Gk hv]; exact EReal.coe_ne_bot _
  · rw [reducedTheta_of_notMem f B Gk hv]; exact top_ne_bot

end SubspaceData

/-! ### Lemma 6.1: Subspace Dimension Reduction Equivalence -/

section Lemma61

private theorem contDiff_quadForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (g x₀ : H) (T : H →L[ℝ] H) :
    ContDiff ℝ 1 (fun x : H ↦ c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫_ℝ) :=
  (contDiff_const.add ((innerSL ℝ g).contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (T.contDiff.comp (contDiff_id.sub contDiff_const))))

private theorem fderiv_quadForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (g x₀ : H) (T : H →L[ℝ] H) (hT : ∀ u v : H, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) (y : H) :
    fderiv ℝ (fun x : H ↦ c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫_ℝ) y =
      innerSL ℝ (g + T (y - x₀)) := by
  have hsub : HasFDerivAt (fun x : H ↦ x - x₀) (ContinuousLinearMap.id ℝ H) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hquad := (((innerSL ℝ g).hasFDerivAt.comp y hsub).const_add c).add
    ((hsub.inner ℝ (T.hasFDerivAt.comp y hsub)).const_mul (1 / 2 : ℝ))
  have hf := hquad.fderiv
  change fderiv ℝ (fun x : H ↦ c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫_ℝ) y =
    _ at hf
  rw [hf]; ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
    Function.comp_apply, inner_add_left]
  rw [hT (y - x₀) v, real_inner_comm v (T (y - x₀))]; ring

private theorem inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin G v⟫_ℝ = ⟪Matrix.toEuclideanLin G u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    toEuclideanLin_apply, toEuclideanLin_apply]
  simp only [star_trivial]
  rw [dotProduct_comm _ u.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq]
  exact dotProduct_comm _ _

private theorem mem_innerLimitingSubdiff_quad_charIndicator_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (c : ℝ) (g x₀ : H) (T : H →L[ℝ] H)
    (hT : ∀ u v : H, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) (y ζ : H) :
    ζ ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun x : H ↦ ((c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator C x) y ↔
      y ∈ C ∧ ∀ z ∈ C, ⟪ζ - (g + T (y - x₀)), z - y⟫_ℝ ≤ 0 := by
  set q : H → ℝ := fun x ↦ c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫_ℝ
  have hcomm : (fun x : H ↦ (q x : EReal) + VariationalAnalysis.charIndicator C x) =
      fun x : H ↦ VariationalAnalysis.charIndicator C x + (q x : EReal) :=
    funext fun x ↦ add_comm _ _
  rw [hcomm, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (contDiff_quadForm c g x₀ T).contDiffAt,
    fderiv_quadForm c g x₀ T hT y, ← map_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      hC_closed]
  by_cases hy : y ∈ C
  · rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hC_conv hy,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC_conv hy]
    simp only [innerSL_apply_apply]; exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ False.elim (hy
      (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hC_closed ⟨_, h⟩)),
      fun h ↦ False.elim (hy h.1)⟩

/-- **Lemma 6.1(a)** (`lemma-subspace`, `main.tex:993`): under `l ≤ 0 ≤ u`,
`Θ_k(y^k) = θ_k(v̂)` for `y^k = subspaceInject (suppFinset xk) vHat`. -/
theorem lemma_subspace_obj_eq {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) (Gk : Matrix (Fin n) (Fin n) ℝ)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    ThetaFun f (PiMap B l u xk) xk Gk (subspaceInject (suppFinset xk) vHat) =
      reducedTheta f B l u xk Gk vHat := by
  have hdiff : subspaceInject (suppFinset xk) vHat - xk =
      subspaceInject (suppFinset xk) (vHat - subspaceProj (suppFinset xk) xk) := by
    rw [map_sub, subspaceInject_subspaceProj_self]
  by_cases hv : vHat ∈ reducedPi B l u xk
  · rw [thetaFun_of_mem f xk Gk ((subspaceInject_mem_PiMap_iff B hl hu vHat).mpr hv),
      reducedTheta_of_mem f B Gk hv, hdiff, inner_reducedGrad, inner_toEuclideanLin_reducedMat]
  · rw [thetaFun_of_notMem f xk Gk
      (fun h ↦ hv ((subspaceInject_mem_PiMap_iff B hl hu vHat).mp h)),
      reducedTheta_of_notMem f B Gk hv]

/-- `Range(I_{S_k^c \cdot}ᵀ) = {z | ∀ i ∈ S_k, z i = 0} ⊆ N_{Π_k}(y)` for every `y ∈ Π_k`
(`main.tex:1006-1010`). -/
theorem range_subspaceInject_compl_subset_normalCone_PiMap {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ PiMap B l u xk) :
    (LinearMap.range (subspaceInject (suppFinset xk)ᶜ).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n))) ⊆
      VariationalAnalysis.innerLimitingNormalCone (PiMap B l u xk) y := by
  rw [range_subspaceInject_compl_eq]; intro z hz
  rw [mem_innerLimitingNormalCone_PiMap_iff_forall]
  refine ⟨hy, fun w hw ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
  by_cases hi : i ∈ suppFinset xk
  · rw [hz i hi, mul_zero]
  · have hw0 : w i = 0 := by
      by_contra hne; exact hi ((mem_PiMap_iff.mp hw).2.1 (mem_suppFinset_iff.mpr hne))
    have hy0 : y i = 0 := by
      by_contra hne; exact hi ((mem_PiMap_iff.mp hy).2.1 (mem_suppFinset_iff.mpr hne))
    simp [PiLp.sub_apply, hw0, hy0]

/-- Coordinatewise zero-on-`S_k` subspace inclusion into `N_{Π_k}(y)` for `y ∈ Π_k`. -/
theorem zero_on_supp_subset_normalCone_PiMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ PiMap B l u xk) :
    {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ suppFinset xk, z i = 0} ⊆
      VariationalAnalysis.innerLimitingNormalCone (PiMap B l u xk) y := by
  rw [← range_subspaceInject_compl_eq]
  exact range_subspaceInject_compl_subset_normalCone_PiMap B hy

private theorem thetaFun_fun_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) (xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) :
    ThetaFun f P xk Gk = fun x ↦ ((f xk + ⟪gradMap f xk, x - xk⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x - xk, (Matrix.toEuclideanLin Gk).toContinuousLinearMap (x - xk)⟫_ℝ :
        ℝ) : EReal) + VariationalAnalysis.charIndicator P x :=
  funext fun x ↦ thetaFun_def f P xk Gk x

private theorem reducedTheta_fun_eq {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) :
    reducedTheta f B l u xk Gk = fun v ↦
      ((f (subspaceInject (suppFinset xk) (subspaceProj (suppFinset xk) xk)) +
        ⟪reducedGrad f (suppFinset xk) xk, v - subspaceProj (suppFinset xk) xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪v - subspaceProj (suppFinset xk) xk,
          (Matrix.toEuclideanLin (reducedMat Gk (suppFinset xk))).toContinuousLinearMap
            (v - subspaceProj (suppFinset xk) xk)⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (reducedPi B l u xk) v :=
  funext fun v ↦ reducedTheta_def f B l u xk Gk v

/-- Explicit subdifferential correspondence for Lemma 6.1: `ζ ∈ ∂Θ_k(y^k)` if and only if
`subspaceProj S_k ζ ∈ ∂θ_k(v̂)`. -/
theorem mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) (ζ : EuclideanSpace ℝ (Fin n)) :
    ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
        (subspaceInject (suppFinset xk) vHat) ↔
      subspaceProj (suppFinset xk) ζ ∈
        VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat := by
  let TF := (Matrix.toEuclideanLin Gk).toContinuousLinearMap
  let TR := (Matrix.toEuclideanLin (reducedMat Gk (suppFinset xk))).toContinuousLinearMap
  rw [thetaFun_fun_eq, reducedTheta_fun_eq,
    mem_innerLimitingSubdiff_quad_charIndicator_iff (isClosed_PiMap B l u xk)
      (convex_PiMap B l u xk) (f xk) (gradMap f xk) xk TF (inner_toEuclideanLin_symm hG)
      (subspaceInject (suppFinset xk) vHat) ζ,
    mem_innerLimitingSubdiff_quad_charIndicator_iff (isClosed_reducedPi B l u xk)
      (convex_reducedPi B l u xk)
      (f (subspaceInject (suppFinset xk) (subspaceProj (suppFinset xk) xk)))
      (reducedGrad f (suppFinset xk) xk) (subspaceProj (suppFinset xk) xk) TR
      (inner_toEuclideanLin_symm (isSymm_reducedMat_of_isSymm hG (suppFinset xk))) vHat
      (subspaceProj (suppFinset xk) ζ)]
  have hgrad_proj : subspaceProj (suppFinset xk)
        (gradMap f xk + TF (subspaceInject (suppFinset xk) vHat - xk)) =
      reducedGrad f (suppFinset xk) xk + TR (vHat - subspaceProj (suppFinset xk) xk) := by
    rw [map_add, ← reducedGrad_def]; congr 1
    change subspaceProj (suppFinset xk)
        (Matrix.toEuclideanLin Gk (subspaceInject (suppFinset xk) vHat - xk)) =
      Matrix.toEuclideanLin (reducedMat Gk (suppFinset xk))
        (vHat - subspaceProj (suppFinset xk) xk)
    rw [show subspaceInject (suppFinset xk) vHat - xk =
        subspaceInject (suppFinset xk) (vHat - subspaceProj (suppFinset xk) xk) by
      rw [map_sub, subspaceInject_subspaceProj_self]]
    exact (toEuclideanLin_reducedMat_eq Gk (suppFinset xk) _).symm
  rw [subspaceInject_mem_PiMap_iff B hl hu vHat]
  refine and_congr Iff.rfl ⟨fun hz w hw ↦ ?_, fun hw z hz ↦ ?_⟩
  · have hzw := hz (subspaceInject (suppFinset xk) w)
      ((subspaceInject_mem_PiMap_iff B hl hu w).mpr hw)
    rwa [← map_sub, inner_subspaceInject_right, map_sub, hgrad_proj] at hzw
  · obtain ⟨w, hw_mem, rfl⟩ := (PiMap_eq_image_reducedPi B hl hu).subset hz
    have hle := hw w hw_mem
    rw [← hgrad_proj, ← map_sub, ← inner_subspaceInject_right] at hle
    rwa [← (subspaceInject (suppFinset xk)).map_sub w vHat]

/-- Image characterization for Lemma 6.1: `subspaceProj S_k '' ∂Θ_k(y^k) = ∂θ_k(v̂)`. -/
theorem image_subspaceProj_innerLimitingSubdiff_ThetaFun {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    subspaceProj (suppFinset xk) ''
        VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
          (subspaceInject (suppFinset xk) vHat) =
      VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat := by
  ext ζHat; constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact (mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat ζ).mp hζ
  · intro hζHat
    refine ⟨subspaceInject (suppFinset xk) ζHat, ?_, subspaceProj_subspaceInject _ _⟩
    rwa [mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat,
      subspaceProj_subspaceInject]

/-- Lifting characterization for Lemma 6.1: `subspaceInject S_k ζ̂ ∈ ∂Θ_k(y^k) ↔ ζ̂ ∈ ∂θ_k(v̂)`.
-/
theorem subspaceInject_mem_innerLimitingSubdiff_ThetaFun_iff {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat ζHat : EuclideanSpace ℝ (suppFinset xk)) :
    subspaceInject (suppFinset xk) ζHat ∈
        VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
          (subspaceInject (suppFinset xk) vHat) ↔
      ζHat ∈ VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat := by
  rw [mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat,
    subspaceProj_subspaceInject]

/-- **Lemma 6.1(b) (distance equality)** (`lemma-subspace`, `main.tex:993`):
`dist(0, ∂Θ_k(y^k)) = dist(0, ∂θ_k(v̂))`. -/
theorem lemma_subspace_infDist_eq {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
          (subspaceInject (suppFinset xk) vHat)) =
      Metric.infDist (0 : EuclideanSpace ℝ (suppFinset xk))
        (VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat) := by
  set A := VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
    (subspaceInject (suppFinset xk) vHat)
  set Bset := VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat
  by_cases hB : Bset.Nonempty
  · have hA : A.Nonempty := let ⟨ζHat, hζHat⟩ := hB; ⟨subspaceInject (suppFinset xk) ζHat,
      (subspaceInject_mem_innerLimitingSubdiff_ThetaFun_iff f B hl hu hG vHat ζHat).mpr hζHat⟩
    have : Nonempty A := hA.to_subtype; have : Nonempty Bset := hB.to_subtype
    refine le_antisymm ?_ ?_
    · rw [Metric.infDist_eq_iInf (s := Bset)]; refine le_ciInf fun ⟨ζHat, hζHat⟩ ↦ ?_
      calc Metric.infDist 0 A
          ≤ dist 0 (subspaceInject (suppFinset xk) ζHat) := Metric.infDist_le_dist_of_mem
            ((subspaceInject_mem_innerLimitingSubdiff_ThetaFun_iff f B hl hu hG vHat ζHat).mpr
              hζHat)
        _ = dist 0 ζHat := by
            rw [dist_zero_left, dist_zero_left, (subspaceInject (suppFinset xk)).norm_map]
    · rw [Metric.infDist_eq_iInf (s := A)]; refine le_ciInf fun ⟨ζ, hζ⟩ ↦ ?_
      calc Metric.infDist 0 Bset
          ≤ dist 0 (subspaceProj (suppFinset xk) ζ) := Metric.infDist_le_dist_of_mem
            ((mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat ζ).mp hζ)
        _ ≤ dist 0 ζ := by
            rw [dist_zero_left, dist_zero_left]; exact norm_subspaceProj_le _ _
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ ↦ by
      have hmem := (mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat ζ).mp hζ
      change _ ∈ Bset at hmem; rwa [hB] at hmem
    rw [hA, hB, Metric.infDist_empty, Metric.infDist_empty]

private theorem innerLimitingSubdiff_reducedTheta_nonempty_of_mem {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    {vHat : EuclideanSpace ℝ (suppFinset xk)} (hv : vHat ∈ reducedPi B l u xk) :
    (VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat).Nonempty := by
  let S := suppFinset xk
  let TR := (Matrix.toEuclideanLin (reducedMat Gk S)).toContinuousLinearMap
  refine ⟨reducedGrad f S xk + TR (vHat - subspaceProj S xk), ?_⟩
  rw [reducedTheta_fun_eq, mem_innerLimitingSubdiff_quad_charIndicator_iff
    (isClosed_reducedPi B l u xk) (convex_reducedPi B l u xk)
    (f (subspaceInject S (subspaceProj S xk))) (reducedGrad f S xk) (subspaceProj S xk) TR
    (inner_toEuclideanLin_symm (isSymm_reducedMat_of_isSymm hG S)) vHat _]
  exact ⟨hv, fun z _ ↦ by rw [sub_self, inner_zero_left]⟩

private theorem infDist_zero_le_iff_exists_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {S : Set E} (hS : IsClosed S) (hne : S.Nonempty)
    (rhs : ℝ) : Metric.infDist (0 : E) S ≤ rhs ↔ ∃ ζ ∈ S, ‖ζ‖ ≤ rhs := by
  refine ⟨fun hle ↦ ?_, fun ⟨ζ, hζ, hnorm⟩ ↦
    (Metric.infDist_le_dist_of_mem hζ).trans (by rwa [dist_zero_left])⟩
  obtain ⟨ζ, hζ, hnorm, _⟩ := VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed
    hS hne 0
  rw [zero_sub, norm_neg] at hnorm; exact ⟨ζ, hζ, hnorm.trans_le hle⟩

/-- **Lemma 6.1(c) (existential subgradient bound)** (`lemma-subspace`, `main.tex:994-998`):
the reduced inexact conditions hold at `v̂` if and only if the full-space inexact conditions
`\eqref{inexact-cond1}`–`\eqref{inexact-cond2}` hold at `y^k = subspaceInject (suppFinset xk) v̂`.
-/
theorem lemma_subspace_inexact_iff {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) (rhs : ℝ) :
    (reducedTheta f B l u xk Gk vHat -
        reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) ≤ 0 ∧
      ∃ ζHat ∈ VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat,
        ‖ζHat‖ ≤ rhs) ↔
    (ThetaFun f (PiMap B l u xk) xk Gk (subspaceInject (suppFinset xk) vHat) -
        ThetaFun f (PiMap B l u xk) xk Gk xk ≤ 0 ∧
      ∃ ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
        (subspaceInject (suppFinset xk) vHat), ‖ζ‖ ≤ rhs) := by
  have h1 : reducedTheta f B l u xk Gk vHat -
      reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) =
      ThetaFun f (PiMap B l u xk) xk Gk (subspaceInject (suppFinset xk) vHat) -
        ThetaFun f (PiMap B l u xk) xk Gk xk := by
    rw [lemma_subspace_obj_eq f B hl hu Gk vHat,
      ← lemma_subspace_obj_eq f B hl hu Gk (subspaceProj (suppFinset xk) xk),
      subspaceInject_subspaceProj_self]
  rw [h1]
  refine and_congr Iff.rfl ⟨fun ⟨ζHat, hζHat, hnorm⟩ ↦ ⟨subspaceInject (suppFinset xk) ζHat,
      (subspaceInject_mem_innerLimitingSubdiff_ThetaFun_iff f B hl hu hG vHat ζHat).mpr hζHat,
      by simpa [(subspaceInject (suppFinset xk)).norm_map] using hnorm⟩,
    fun ⟨ζ, hζ, hnorm⟩ ↦ ⟨subspaceProj (suppFinset xk) ζ,
      (mem_innerLimitingSubdiff_ThetaFun_iff_subspaceProj f B hl hu hG vHat ζ).mp hζ,
      (norm_subspaceProj_le (suppFinset xk) ζ).trans hnorm⟩⟩

/-- **Lemma 6.1(c) (`dist` form, `main.tex:994-998`)**: when `xk ∈ boxSet l u`, the reduced
descent + `dist(0, ∂θ_k(v̂)) ≤ rhs` criterion is equivalent to
`\eqref{inexact-cond1}`–`\eqref{inexact-cond2}` (`main.tex:164-166`). -/
theorem lemma_subspace_inexact_infDist_iff {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ boxSet l u) (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (vHat : EuclideanSpace ℝ (suppFinset xk)) (rhs : ℝ) :
    (reducedTheta f B l u xk Gk vHat -
        reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) ≤ 0 ∧
      Metric.infDist (0 : EuclideanSpace ℝ (suppFinset xk))
        (VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat) ≤ rhs) ↔
    (ThetaFun f (PiMap B l u xk) xk Gk (subspaceInject (suppFinset xk) vHat) -
        ThetaFun f (PiMap B l u xk) xk Gk xk ≤ 0 ∧
      ∃ ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk)
        (subspaceInject (suppFinset xk) vHat), ‖ζ‖ ≤ rhs) := by
  have hTheta_x : ThetaFun f (PiMap B l u xk) xk Gk xk = (f xk : EReal) := by
    rw [thetaFun_of_mem f xk Gk (self_mem_PiMap hxk), sub_self, inner_zero_right, map_zero,
      inner_zero_right, mul_zero, add_zero, add_zero]
  have hred_x : reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) = (f xk : EReal) := by
    rw [← lemma_subspace_obj_eq f B hl hu Gk (subspaceProj (suppFinset xk) xk),
      subspaceInject_subspaceProj_self, hTheta_x]
  have mem_of_dec : ∀ hdec : reducedTheta f B l u xk Gk vHat -
      reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) ≤ 0,
      vHat ∈ reducedPi B l u xk := fun hdec ↦ by
    by_contra hnot
    rw [reducedTheta_of_notMem f B Gk hnot, hred_x, EReal.top_sub_coe] at hdec
    exact not_le_of_gt EReal.zero_lt_top hdec
  have hcl := VariationalAnalysis.isClosed_innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat
  constructor
  · rintro ⟨hdec, hdist⟩
    obtain ⟨ζHat, hζHat, hnorm⟩ := (infDist_zero_le_iff_exists_norm_le hcl
      (innerLimitingSubdiff_reducedTheta_nonempty_of_mem f B hG (mem_of_dec hdec)) rhs).mp hdist
    exact (lemma_subspace_inexact_iff f B hl hu hG vHat rhs).mp ⟨hdec, ζHat, hζHat, hnorm⟩
  · rintro ⟨hdec, ζ, hζ, hnorm⟩
    obtain ⟨hdec', ζHat, hζHat, hnorm'⟩ :=
      (lemma_subspace_inexact_iff f B hl hu hG vHat rhs).mpr ⟨hdec, ζ, hζ, hnorm⟩
    exact ⟨hdec', (infDist_zero_le_iff_exists_norm_le hcl
      (innerLimitingSubdiff_reducedTheta_nonempty_of_mem f B hG (mem_of_dec hdec')) rhs).mpr
      ⟨ζHat, hζHat, hnorm'⟩⟩

/-- Equivalence with `IsInexactNewtonCond` for `y^k = subspaceInject (suppFinset xk) vHat`. -/
theorem lemma_subspace_isInexactNewtonCond_iff {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk xBark : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ boxSet l u) (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Gk : Matrix (Fin n) (Fin n) ℝ} (hG : Gk.IsSymm)
    (b₁ σ ς μBar : ℝ) (vHat : EuclideanSpace ℝ (suppFinset xk)) :
    IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark (subspaceInject (suppFinset xk) vHat) Gk ↔
      MatrixGeScalarId Gk (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧
        reducedTheta f B l u xk Gk vHat -
          reducedTheta f B l u xk Gk (subspaceProj (suppFinset xk) xk) ≤ 0 ∧
        Metric.infDist (0 : EuclideanSpace ℝ (suppFinset xk))
          (VariationalAnalysis.innerLimitingSubdiff (reducedTheta f B l u xk Gk) vHat) ≤
          (min μBar⁻¹ 1 / 2) *
            min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς)) := by
  rw [isInexactNewtonCond_def]
  exact and_congr Iff.rfl (lemma_subspace_inexact_infDist_iff f B hxk hl hu hG vHat _).symm

end Lemma61

/-! ### Section 6.1.2: Relaxed Switch Condition `\eqref{relax-condition}` -/

section RelaxedSwitch

/-- Relaxed switch condition `\eqref{relax-condition}` (`main.tex:1016-1017`):
`‖|sign(B x)| - |sign(B x̄)|‖₁ ≤ η₁ n / k` and `‖|sign(x)| - |sign(x̄)|‖₁ ≤ η₂ n / k`. -/
noncomputable def RelaxedSwitchCond {p n : ℕ} (η₁ η₂ : ℝ) (k : ℕ)
    (B : Matrix (Fin p) (Fin n) ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∑ i : Fin p, |(|Real.sign ((matMulLin B x) i)|) - (|Real.sign ((matMulLin B xBar) i)|)| ≤
      η₁ * (n : ℝ) / (k : ℝ)) ∧
    (∑ i : Fin n, |(|Real.sign (x i)|) - (|Real.sign (xBar i)|)| ≤ η₂ * (n : ℝ) / (k : ℝ))

/-- Definitional unfolding of `RelaxedSwitchCond`. -/
theorem relaxedSwitchCond_def {p n : ℕ} (η₁ η₂ : ℝ) (k : ℕ)
    (B : Matrix (Fin p) (Fin n) ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) :
    RelaxedSwitchCond η₁ η₂ k B x xBar =
      ((∑ i : Fin p,
          |(|Real.sign ((matMulLin B x) i)|) - (|Real.sign ((matMulLin B xBar) i)|)| ≤
            η₁ * (n : ℝ) / (k : ℝ)) ∧
        (∑ i : Fin n, |(|Real.sign (x i)|) - (|Real.sign (xBar i)|)| ≤
          η₂ * (n : ℝ) / (k : ℝ))) := by rfl

private theorem abs_sign_eq_ite (r : ℝ) :
    |Real.sign r| = (by classical exact if r = 0 then (0 : ℝ) else 1) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [Real.sign_of_neg hr, hr.ne]
  · simp
  · simp [Real.sign_of_pos hr, hr.ne']

/-- Exact cardinality formula: `∑ i, ||sign(x_i)| - |sign(y_i)|| = #(symmDiff (supp x) (supp y))`.
-/
@[simp]
theorem sum_abs_sub_abs_sign_eq_card_symmDiff {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, |(|Real.sign (x i)|) - (|Real.sign (y i)|)|) =
      ((symmDiff (suppFinset x) (suppFinset y)).card : ℝ) := by
  classical
  have hterm : ∀ i : Fin m, |(|Real.sign (x i)|) - (|Real.sign (y i)|)| =
      if i ∈ symmDiff (suppFinset x) (suppFinset y) then (1 : ℝ) else 0 := fun i ↦ by
    simp only [abs_sign_eq_ite, Finset.mem_symmDiff, mem_suppFinset_iff]
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> simp [hx, hy]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Combinatorial characterization of `RelaxedSwitchCond` via support symmetric differences. -/
theorem relaxedSwitchCond_iff {p n : ℕ} {η₁ η₂ : ℝ} {k : ℕ}
    {B : Matrix (Fin p) (Fin n) ℝ} {x xBar : EuclideanSpace ℝ (Fin n)} :
    RelaxedSwitchCond η₁ η₂ k B x xBar ↔
      ((symmDiff (suppFinset (matMulLin B x)) (suppFinset (matMulLin B xBar))).card : ℝ) ≤
          η₁ * (n : ℝ) / (k : ℝ) ∧
        ((symmDiff (suppFinset x) (suppFinset xBar)).card : ℝ) ≤ η₂ * (n : ℝ) / (k : ℝ) := by
  rw [relaxedSwitchCond_def, sum_abs_sub_abs_sign_eq_card_symmDiff,
    sum_abs_sub_abs_sign_eq_card_symmDiff]

private theorem card_symmDiff_le_iff_eq {α : Type*} [DecidableEq α] {s t : Finset α}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : ((symmDiff s t).card : ℝ) ≤ c ↔ s = t := by
  constructor
  · intro h
    have hzero : (symmDiff s t).card = 0 := Nat.lt_one_iff.mp (by exact_mod_cast h.trans_lt hc1)
    rwa [Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot] at hzero
  · rintro rfl; simpa using hc0

/-- **Section 6.1.2 equivalence (`main.tex:1019`)**: when `η₁, η₂ ≥ 0`,
`k ≥ 1`, and `η₁ n / k < 1` and `η₂ n / k < 1`, the relaxed switch condition
`\eqref{relax-condition}` coincides with `\eqref{switch-condition}`. -/
theorem relaxedSwitchCond_iff_switchCond_of_lt {p n : ℕ} {η₁ η₂ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) {k : ℕ} (hk : 1 ≤ k)
    (hlt₁ : η₁ * (n : ℝ) / (k : ℝ) < 1) (hlt₂ : η₂ * (n : ℝ) / (k : ℝ) < 1)
    (B : Matrix (Fin p) (Fin n) ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) :
    RelaxedSwitchCond η₁ η₂ k B x xBar ↔ SwitchCond B x xBar := by
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast (zero_lt_one.trans_le hk).le
  rw [relaxedSwitchCond_iff, switchCond_iff,
    card_symmDiff_le_iff_eq (div_nonneg (mul_nonneg hη₁ (Nat.cast_nonneg n)) hk0) hlt₁,
    card_symmDiff_le_iff_eq (div_nonneg (mul_nonneg hη₂ (Nat.cast_nonneg n)) hk0) hlt₂]
  exact and_comm

/-- Eventual coincidence of `\eqref{relax-condition}` and `\eqref{switch-condition}` for
sufficiently large iteration index `k ≥ K₀`. -/
theorem exists_k0_relaxedSwitchCond_eq {p n : ℕ} {η₁ η₂ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (B : Matrix (Fin p) (Fin n) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, RelaxedSwitchCond η₁ η₂ k B x xBar ↔ SwitchCond B x xBar := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (η₁ * (n : ℝ)) (η₂ * (n : ℝ)))
  refine ⟨max K 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hK_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_left K 1) hk)
  exact relaxedSwitchCond_iff_switchCond_of_lt hη₁ hη₂ hk1
    ((div_lt_one hk_pos).mpr (lt_of_le_of_lt (le_max_left _ _) (hK.trans_le hK_le)))
    ((div_lt_one hk_pos).mpr (lt_of_le_of_lt (le_max_right _ _) (hK.trans_le hK_le))) B x xBar

/-- When `η₁ n / k ≥ 1` and `η₂ n / k ≥ 1` (for `p, n ≥ 1`), `\eqref{relax-condition}` strictly
relaxes `\eqref{switch-condition}` (`main.tex:1019`). -/
theorem exists_relaxedSwitchCond_not_switchCond_of_ge_one {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    {η₁ η₂ : ℝ} {k : ℕ} (hge₁ : 1 ≤ η₁ * (n : ℝ) / (k : ℝ))
    (hge₂ : 1 ≤ η₂ * (n : ℝ) / (k : ℝ)) :
    ∃ (B : Matrix (Fin p) (Fin n) ℝ) (x xBar : EuclideanSpace ℝ (Fin n)),
      RelaxedSwitchCond η₁ η₂ k B x xBar ∧ ¬ SwitchCond B x xBar := by
  let B : Matrix (Fin p) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hp⟩ ∧ j = ⟨0, hn⟩ then (1 : ℝ) else 0
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = ⟨0, hn⟩ then (1 : ℝ) else 0
  have hBx : matMulLin B x = WithLp.toLp 2 fun i : Fin p ↦ if i = ⟨0, hp⟩ then (1 : ℝ) else 0 := by
    ext i; rw [matMulLin_apply_coord]; simp only [B, x, Matrix.of_apply]
    by_cases hi : i = ⟨0, hp⟩
    · subst hi; simp [Finset.sum_ite_eq']
    · simp [hi]
  have hsx : suppFinset x = {⟨0, hn⟩} := by
    ext j; simp only [mem_suppFinset_iff, x, Finset.mem_singleton]; split_ifs with hj <;> simp [hj]
  have hsBx : suppFinset (matMulLin B x) = {⟨0, hp⟩} := by
    ext i; rw [mem_suppFinset_iff, hBx]; simp only [Finset.mem_singleton]
    split_ifs with hi <;> simp [hi]
  have hs0 : ∀ {m : ℕ}, suppFinset (0 : EuclideanSpace ℝ (Fin m)) = ∅ := fun {m} ↦ by
    ext j; simp [mem_suppFinset_iff]
  refine ⟨B, x, 0, ?_, ?_⟩
  · rw [relaxedSwitchCond_iff, map_zero, hsBx, hs0, hsx, hs0]
    simp only [← Finset.bot_eq_empty, symmDiff_bot, Finset.card_singleton, Nat.cast_one]
    exact ⟨hge₁, hge₂⟩
  · rw [switchCond_iff]; rintro ⟨h, _⟩
    have h0 : ⟨0, hn⟩ ∈ suppFinset x := by simp [mem_suppFinset_iff, x]
    rw [h] at h0; simp [mem_suppFinset_iff] at h0

end RelaxedSwitch

/-! ### Section 6.1.3: Parameter Selection Remark -/

section ParameterRemark

/-- **Section 6.1.3 parameter remark (`main.tex:1027`)**: the choice
`\sigma = 1 / 2` stated in Section 6.1.3 violates the strict inequality `\sigma < 1 / 2` in
`PGiPNParam` (`main.tex:571`). -/
theorem sec613_sigma_violates_PGiPNParam (ε μMin μMax τ α b₁ b₂ ϱ ς β : ℝ) :
    ¬ PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ (1 / 2) ς β := by
  intro h; rw [PGiPNParam_iff] at h; linarith [h.2.2.2.2.2.2.2.2.2.2.1]

/-- For any `b₁ > 0` (covering both `10⁻³` and `10⁻⁸`) and `σ ∈ (0, 1 / 2)`, the remaining
Section 6.1.3 parameter choices satisfy `PGiPNParam`. -/
theorem sec613_param_valid_of_sigma_lt_half {b₁ σ : ℝ} (hb₁ : 0 < b₁) (hσ0 : 0 < σ)
    (hσ1 : σ < 1 / 2) :
    PGiPNParam 0 1 2 2 (10 ^ (-8 : ℤ)) b₁ 1 (10 ^ (-4 : ℤ)) σ (2 / 3) (1 / 2) := by
  rw [PGiPNParam_iff]
  refine ⟨le_rfl, zero_lt_one, one_lt_two, one_lt_two, by norm_num, hb₁, le_rfl,
    by norm_num, by norm_num, hσ0, hσ1, by linarith, by norm_num, by norm_num, by norm_num⟩

end ParameterRemark

end Papers.arxiv_2312_15718
