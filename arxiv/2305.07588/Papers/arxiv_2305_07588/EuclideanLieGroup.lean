module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v1),
   https://arxiv.org/abs/2305.07588v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2305_07588.Defs
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# The Euclidean Lie Group $E(d)$, Its Lie Algebra $\mathfrak{e}(d)$, and Stabilizer Lemmas

Realizes $E(d)$ both as `EuclidGroup d` (`AffineIsometryEquiv`) and as the closed embedded
homogeneous matrix Lie subgroup `HomogeneousEuclideanGroup d` of $\mathrm{GL}_{d + 1}(\mathbb{R})$,
computes its Lie algebra $\mathfrak{e}(d)$ linearly equivalent to
`EuclideanGeometry.infinitesimalRigidMotionSubmodule`, and proves the Euclidean group lemmas of
Section 4.1 (`dist-group`, `E(d)-self_normalising`, `continuous-dist-group`, and `dim_stab_E`).

## Main declarations

* `EuclidGroup`, `homogeneousEuclideanSubgroup`, `isClosed_homogeneousEuclideanSubgroup`,
  `isEmbeddedLieSubgroup_homogeneousEuclideanSubgroup`, `EuclideanLieModel`,
  `homogeneousEuclideanEmbeddedData`, `HomogeneousEuclideanGroup`, `euclidEquivHomogeneous`.
* `mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff`, `euclideanLieAlgebraEquiv`,
  `homogeneousEuclideanLieEquiv`, `homogeneousEuclideanInfinitesimalEquiv`,
  `finrank_euclideanLieAlgebra`, `mem_lieSubalgebra_stabilizer_iff`.
* `norm_sub_eq_iff_exists_affineIsometryEquiv`, `norm_sub_eq_iff_exists_homogeneousEuclideanGroup`,
  `fixedPoints_stabilizer_eq_singleton`, `stabilizer_eq_stabilizer_iff`,
  `normalizer_stabilizer_eq_self`, `continuous_dist_eq_iff_exists_continuous_path`.
* `iInf_stabilizer_eq_iInf_affineSpan`, `infinitesimalStabilizerSubmodule`,
  `finrank_infinitesimalStabilizerSubmodule`, `finrank_lieSubalgebra_iInf_stabilizer`,
  `finrank_trivialFlexSubmodule`.

## Source correspondence

Section 4.1 (`sec: bar-joints`) of `arXiv:2305.07588v1` (`First_revision27August2024.tex`):
* Euclidean group $E(d)$ & closed stabilizers (L853–863): `HomogeneousEuclideanGroup`,
  `euclidEquivHomogeneous`, `isClosed_stabilizer`.
* Lemma `\label{dist-group}` (L864–871): `norm_sub_eq_iff_exists_affineIsometryEquiv`,
  `norm_sub_eq_iff_exists_homogeneousEuclideanGroup`.
* Lemma `\label{E(d)-self_normalising}` (L874–879, all $d$):
  `fixedPoints_stabilizer_eq_singleton`, `stabilizer_eq_stabilizer_iff`,
  `normalizer_stabilizer_eq_self`.
* Lemma `\label{continuous-dist-group}` (L938–953): `continuous_dist_eq_iff_exists_continuous_path`.
* Lemma `\label{dim_stab_E}` (L965–987): `iInf_stabilizer_eq_iInf_affineSpan`,
  `finrank_infinitesimalStabilizerSubmodule`, `finrank_lieSubalgebra_iInf_stabilizer`,
  `finrank_trivialFlexSubmodule`.
* Lie algebra $\mathfrak{e}(d)$ & infinitesimal vector fields (L996–1018):
  `mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff`, `euclideanLieAlgebraEquiv`,
  `homogeneousEuclideanInfinitesimalEquiv`, `mem_lieSubalgebra_stabilizer_iff`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology
open Manifold Matrix TauCeti.Lie

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_2305_07588

/-! ### Block-matrix helpers and the homogeneous Euclidean subgroup -/

section HomogeneousSubgroup

/-- The Euclidean group $E(d)$ realized as affine isometric equivalences of $\mathbb{R}^d$. -/
abbrev EuclidGroup (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)

/-- The top-left $d \times d$ block of a $(d + 1) \times (d + 1)$ real matrix. -/
def topLeftBlock {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M.submatrix Fin.castSucc Fin.castSucc

theorem topLeftBlock_def {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    topLeftBlock M = M.submatrix Fin.castSucc Fin.castSucc := by rfl

@[simp] theorem topLeftBlock_apply {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (i j : Fin d) : topLeftBlock M i j = M i.castSucc j.castSucc := by rfl

/-- The top-right $d$-vector (translation column) of a $(d + 1) \times (d + 1)$ real matrix. -/
def topRightVec {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ M i.castSucc (Fin.last d))

theorem topRightVec_def {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    topRightVec M = WithLp.toLp 2 (fun i : Fin d ↦ M i.castSucc (Fin.last d)) := by rfl

@[simp] theorem topRightVec_apply {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i : Fin d) :
    topRightVec M i = M i.castSucc (Fin.last d) := by rfl

/-- The homogeneous affine matrix $\begin{bmatrix} Q & b \\ 0 & 1 \end{bmatrix}$. -/
def homogeneousMatrix {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ Q i' j') j) i

theorem homogeneousMatrix_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    homogeneousMatrix Q b = fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ Q i' j') j) i := by rfl

@[simp] theorem homogeneousMatrix_castSucc_castSucc {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    homogeneousMatrix Q b i.castSucc j.castSucc = Q i j := by simp [homogeneousMatrix_def]

@[simp] theorem homogeneousMatrix_castSucc_last {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    homogeneousMatrix Q b i.castSucc (Fin.last d) = b i := by simp [homogeneousMatrix_def]

@[simp] theorem homogeneousMatrix_last_castSucc {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    homogeneousMatrix Q b (Fin.last d) j.castSucc = 0 := by simp [homogeneousMatrix_def]

@[simp] theorem homogeneousMatrix_last_last {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    homogeneousMatrix Q b (Fin.last d) (Fin.last d) = 1 := by simp [homogeneousMatrix_def]

@[simp] theorem topLeftBlock_homogeneousMatrix {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : topLeftBlock (homogeneousMatrix Q b) = Q := by ext i j; simp

@[simp] theorem topRightVec_homogeneousMatrix {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : topRightVec (homogeneousMatrix Q b) = b := by ext i; simp

@[simp] theorem homogeneousMatrix_one_zero (d : ℕ) :
    homogeneousMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Fin.ne_of_gt (Fin.castSucc_lt_last j')]
  · simp [Fin.ne_of_lt (Fin.castSucc_lt_last i')]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

theorem homogeneousMatrix_mul {d : ℕ} (Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d)) :
    homogeneousMatrix Q₁ b₁ * homogeneousMatrix Q₂ b₂ =
      homogeneousMatrix (Q₁ * Q₂) (WithLp.toLp 2 (Q₁ *ᵥ b₂.ofLp) + b₁) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private theorem eq_homogeneousMatrix_of_bottom_row {d : ℕ}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h0 : ∀ j : Fin d, M (Fin.last d) j.castSucc = 0) (h1 : M (Fin.last d) (Fin.last d) = 1) :
    M = homogeneousMatrix (topLeftBlock M) (topRightVec M) := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [h0, h1]

/-- The element of $\mathrm{GL}_{d + 1}(\mathbb{R})$ associated to
$(Q, b) \in O(d) \times \mathbb{R}^d$. -/
def homogeneousGL {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : GL (Fin (d + 1)) ℝ where
  val := homogeneousMatrix (Q : Matrix (Fin d) (Fin d) ℝ) b
  inv := homogeneousMatrix (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ
    (-WithLp.toLp 2 ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ b.ofLp))
  val_inv := by
    have hQ := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2
    rw [homogeneousMatrix_mul, hQ]; convert homogeneousMatrix_one_zero d using 2
    ext i; simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hQ]
  inv_val := by
    have hQ := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp Q.2
    rw [homogeneousMatrix_mul, hQ]; convert homogeneousMatrix_one_zero d using 2; ext i; simp

theorem homogeneousGL_val {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    (homogeneousGL Q b : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      homogeneousMatrix (Q : Matrix (Fin d) (Fin d) ℝ) b := by rfl

theorem homogeneousGL_inv_val {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    (((homogeneousGL Q b)⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      homogeneousMatrix (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ
        (-WithLp.toLp 2 ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ b.ofLp)) := by rfl

/-- The closed subgroup of $\mathrm{GL}_{d + 1}(\mathbb{R})$ of homogeneous Euclidean matrices
$\begin{bmatrix} Q & b \\ 0 & 1 \end{bmatrix}$ with $Q \in O(d)$ and $b \in \mathbb{R}^d$. -/
def homogeneousEuclideanSubgroup (d : ℕ) : Subgroup (GL (Fin (d + 1)) ℝ) where
  carrier :=
    { g : GL (Fin (d + 1)) ℝ |
      topLeftBlock (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      (∀ j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc = 0) ∧
      (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d) = 1 }
  one_mem' := by
    refine ⟨?_, fun j ↦ by simp [Fin.ne_of_gt (Fin.castSucc_lt_last j)], by simp⟩
    have h1 : topLeftBlock (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.castSucc_inj]
    change topLeftBlock (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∈ _; simp [h1]
  mul_mem' := by
    intro g₁ g₂ ⟨hQ₁, h0₁, h1₁⟩ ⟨hQ₂, h0₂, h1₂⟩
    have hmul : ((g₁ * g₂ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        homogeneousMatrix (topLeftBlock (g₁ : Matrix _ _ ℝ) * topLeftBlock (g₂ : Matrix _ _ ℝ))
          (WithLp.toLp 2 (topLeftBlock (g₁ : Matrix _ _ ℝ) *ᵥ
            (topRightVec (g₂ : Matrix _ _ ℝ)).ofLp) + topRightVec (g₁ : Matrix _ _ ℝ)) := by
      conv_lhs => rw [Units.val_mul, eq_homogeneousMatrix_of_bottom_row h0₁ h1₁,
        eq_homogeneousMatrix_of_bottom_row h0₂ h1₂, homogeneousMatrix_mul]
    exact ⟨by rw [hmul, topLeftBlock_homogeneousMatrix]; exact Submonoid.mul_mem _ hQ₁ hQ₂,
      fun j ↦ by rw [hmul]; simp, by rw [hmul]; simp⟩
  inv_mem' := by
    intro g ⟨hQ, h0, h1⟩
    let Q : Matrix.orthogonalGroup (Fin d) ℝ := ⟨topLeftBlock (g : Matrix _ _ ℝ), hQ⟩
    let b : EuclideanSpace ℝ (Fin d) := topRightVec (g : Matrix _ _ ℝ)
    have hinv : ((g⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        homogeneousMatrix (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ
          (-WithLp.toLp 2 ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ b.ofLp)) := by
      rw [show g = homogeneousGL Q b from Units.ext (eq_homogeneousMatrix_of_bottom_row h0 h1),
        homogeneousGL_inv_val]
    exact ⟨by rw [hinv, topLeftBlock_homogeneousMatrix]
              exact Matrix.transpose_mem_unitaryGroup_iff.mpr hQ,
      fun j ↦ by rw [hinv]; simp, by rw [hinv]; simp⟩

theorem homogeneousEuclideanSubgroup_def (d : ℕ) :
    (homogeneousEuclideanSubgroup d : Set (GL (Fin (d + 1)) ℝ)) =
      { g : GL (Fin (d + 1)) ℝ |
        topLeftBlock (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∈
          Matrix.orthogonalGroup (Fin d) ℝ ∧
        (∀ j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc = 0) ∧
        (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d) = 1 } := by rfl

@[simp] theorem mem_homogeneousEuclideanSubgroup_iff {d : ℕ} {g : GL (Fin (d + 1)) ℝ} :
    g ∈ homogeneousEuclideanSubgroup d ↔
      topLeftBlock (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      (∀ j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc = 0) ∧
      (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d) = 1 := by rfl

private noncomputable def topLeftBlockCLM (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := topLeftBlock, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem topLeftBlockCLM_apply {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    topLeftBlockCLM d M = topLeftBlock M :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) M

private noncomputable def matrixEntryCLM {n : Type*} [Fintype n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ M i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }

private theorem matrixEntryCLM_apply {n : Type*} [Fintype n] (i j : n) (M : Matrix n n ℝ) :
    matrixEntryCLM i j M = M i j :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) M

/-- The homogeneous Euclidean subgroup is closed in $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
theorem isClosed_homogeneousEuclideanSubgroup (d : ℕ) :
    IsClosed (homogeneousEuclideanSubgroup d : Set (GL (Fin (d + 1)) ℝ)) := by
  have hO : IsClosed (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) ℝ).symm ▸
      TauCeti.Matrix.isClosed_orthogonalGroup
  have h1 := hO.preimage ((topLeftBlockCLM d).continuous.comp Units.continuous_val)
  have h2 := isClosed_iInter fun j : Fin d ↦
    isClosed_eq ((matrixEntryCLM (Fin.last d) j.castSucc).continuous.comp Units.continuous_val)
      (continuous_const (y := (0 : ℝ)))
  have h3 := isClosed_eq ((matrixEntryCLM (Fin.last d) (Fin.last d)).continuous.comp
    Units.continuous_val) (continuous_const (y := (1 : ℝ)))
  convert h1.inter (h2.inter h3) using 1
  ext g; simp [topLeftBlockCLM_apply, matrixEntryCLM_apply]

/-- By Cartan's closed-subgroup theorem, `homogeneousEuclideanSubgroup d` is an embedded Lie
subgroup of $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
theorem isEmbeddedLieSubgroup_homogeneousEuclideanSubgroup (d : ℕ) :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
      (homogeneousEuclideanSubgroup d) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_homogeneousEuclideanSubgroup d)

end HomogeneousSubgroup

/-! ### The Lie group `HomogeneousEuclideanGroup d`, its action, and isomorphism with `E(d)` -/

section HomogeneousGroup

/-- Model vector space for the embedded Lie-group structure on `HomogeneousEuclideanGroup d`. -/
@[expose] def EuclideanLieModel (d : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (homogeneousEuclideanSubgroup d)).toSubmodule

noncomputable instance instNormedAddCommGroupEuclideanLieModel (d : ℕ) :
    NormedAddCommGroup (EuclideanLieModel d) :=
  inferInstanceAs (NormedAddCommGroup (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (homogeneousEuclideanSubgroup d)).toSubmodule)

noncomputable instance instNormedSpaceEuclideanLieModel (d : ℕ) :
    NormedSpace ℝ (EuclideanLieModel d) :=
  inferInstanceAs (NormedSpace ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (homogeneousEuclideanSubgroup d)).toSubmodule)

instance instFiniteDimensionalEuclideanLieModel (d : ℕ) :
    FiniteDimensional ℝ (EuclideanLieModel d) :=
  inferInstanceAs (FiniteDimensional ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (homogeneousEuclideanSubgroup d)).toSubmodule)

/-- Native embedded Lie-subgroup data for `homogeneousEuclideanSubgroup d` inside
$\mathrm{GL}_{d + 1}(\mathbb{R})$, supplied by Cartan's closed-subgroup theorem. -/
noncomputable def homogeneousEuclideanEmbeddedData (d : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (homogeneousEuclideanSubgroup d) (EuclideanLieModel d) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (isClosed_homogeneousEuclideanSubgroup d)

/-- The homogeneous matrix Lie group $E(d) \le \mathrm{GL}_{d + 1}(\mathbb{R})$, carrying its
subspace topology, Cartan embedded Lie-group structure, and continuous Euclidean action. -/
@[expose] def HomogeneousEuclideanGroup (d : ℕ) : Type := homogeneousEuclideanSubgroup d

instance instGroupHomogeneousEuclideanGroup (d : ℕ) : Group (HomogeneousEuclideanGroup d) :=
  inferInstanceAs (Group (homogeneousEuclideanSubgroup d))

noncomputable instance instTopologicalSpaceHomogeneousEuclideanGroup (d : ℕ) :
    TopologicalSpace (HomogeneousEuclideanGroup d) :=
  inferInstanceAs (TopologicalSpace (homogeneousEuclideanSubgroup d))

instance instT2SpaceHomogeneousEuclideanGroup (d : ℕ) : T2Space (HomogeneousEuclideanGroup d) :=
  inferInstanceAs (T2Space (homogeneousEuclideanSubgroup d))

instance instIsTopologicalGroupHomogeneousEuclideanGroup (d : ℕ) :
    IsTopologicalGroup (HomogeneousEuclideanGroup d) :=
  inferInstanceAs (IsTopologicalGroup (homogeneousEuclideanSubgroup d))

noncomputable instance instChartedSpaceHomogeneousEuclideanGroup (d : ℕ) :
    ChartedSpace (EuclideanLieModel d) (HomogeneousEuclideanGroup d) :=
  (homogeneousEuclideanEmbeddedData d).chartedSpace

noncomputable instance instLieGroupHomogeneousEuclideanGroup (d : ℕ) :
    LieGroup 𝓘(ℝ, EuclideanLieModel d) ∞ (HomogeneousEuclideanGroup d) :=
  (homogeneousEuclideanEmbeddedData d).lieGroup

namespace HomogeneousEuclideanGroup

/-- Canonical inclusion of `HomogeneousEuclideanGroup d` into $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
def toGL (d : ℕ) : HomogeneousEuclideanGroup d →* GL (Fin (d + 1)) ℝ :=
  (homogeneousEuclideanSubgroup d).subtype

theorem toGL_def (d : ℕ) : toGL d = (homogeneousEuclideanSubgroup d).subtype := by rfl

theorem toGL_injective (d : ℕ) : Function.Injective (toGL d) := Subtype.val_injective

theorem toGL_mem {d : ℕ} (g : HomogeneousEuclideanGroup d) :
    toGL d g ∈ homogeneousEuclideanSubgroup d := g.2

theorem continuous_toGL (d : ℕ) : Continuous (toGL d) := continuous_subtype_val

/-- The orthogonal (linear) part $Q \in O(d)$ of a homogeneous Euclidean motion. -/
def rotPart (d : ℕ) : HomogeneousEuclideanGroup d →* Matrix.orthogonalGroup (Fin d) ℝ where
  toFun g := ⟨topLeftBlock (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    (mem_homogeneousEuclideanSubgroup_iff.mp (toGL_mem g)).1⟩
  map_one' := by apply Subtype.ext; ext i j; simp [Matrix.one_apply, Fin.castSucc_inj]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    let M₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := toGL d g₁
    let M₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := toGL d g₂
    have h₁ := mem_homogeneousEuclideanSubgroup_iff.mp (toGL_mem g₁)
    have h₂ := mem_homogeneousEuclideanSubgroup_iff.mp (toGL_mem g₂)
    have hmul : (toGL d (g₁ * g₂) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        homogeneousMatrix (topLeftBlock M₁ * topLeftBlock M₂)
          (WithLp.toLp 2 (topLeftBlock M₁ *ᵥ (topRightVec M₂).ofLp) + topRightVec M₁) := by
      rw [map_mul, Units.val_mul, eq_homogeneousMatrix_of_bottom_row h₁.2.1 h₁.2.2,
        eq_homogeneousMatrix_of_bottom_row h₂.2.1 h₂.2.2, homogeneousMatrix_mul]
    change topLeftBlock (toGL d (g₁ * g₂) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = _
    rw [hmul, topLeftBlock_homogeneousMatrix]; rfl

theorem rotPart_val {d : ℕ} (g : HomogeneousEuclideanGroup d) :
    (rotPart d g : Matrix (Fin d) (Fin d) ℝ) =
      topLeftBlock (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by rfl

/-- The translation part $b \in \mathbb{R}^d$ of a homogeneous Euclidean motion. -/
def transPart {d : ℕ} (g : HomogeneousEuclideanGroup d) : EuclideanSpace ℝ (Fin d) :=
  topRightVec (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)

theorem transPart_def {d : ℕ} (g : HomogeneousEuclideanGroup d) :
    transPart g = topRightVec (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by rfl

theorem toGL_eq_homogeneousMatrix {d : ℕ} (g : HomogeneousEuclideanGroup d) :
    (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      homogeneousMatrix (rotPart d g : Matrix (Fin d) (Fin d) ℝ) (transPart g) := by
  have hg := mem_homogeneousEuclideanSubgroup_iff.mp (toGL_mem g)
  exact eq_homogeneousMatrix_of_bottom_row hg.2.1 hg.2.2

@[simp] theorem transPart_one (d : ℕ) : transPart (1 : HomogeneousEuclideanGroup d) = 0 := by
  ext i; simp [transPart_def, Fin.ne_of_lt (Fin.castSucc_lt_last i)]

@[simp] theorem transPart_mul {d : ℕ} (g₁ g₂ : HomogeneousEuclideanGroup d) :
    transPart (g₁ * g₂) =
      WithLp.toLp 2 ((rotPart d g₁ : Matrix (Fin d) (Fin d) ℝ) *ᵥ (transPart g₂).ofLp) +
        transPart g₁ := by
  rw [transPart_def, map_mul, Units.val_mul, toGL_eq_homogeneousMatrix g₁,
    toGL_eq_homogeneousMatrix g₂, homogeneousMatrix_mul, topRightVec_homogeneousMatrix]

/-- Construct an element of `HomogeneousEuclideanGroup d` from $Q \in O(d)$ and
$b \in \mathbb{R}^d$. -/
def ofOrthogonalTrans {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : HomogeneousEuclideanGroup d :=
  ⟨homogeneousGL Q b, by
    rw [mem_homogeneousEuclideanSubgroup_iff, homogeneousGL_val]
    exact ⟨by simp [Q.2], fun j ↦ by simp, by simp⟩⟩

theorem toGL_ofOrthogonalTrans {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : toGL d (ofOrthogonalTrans Q b) = homogeneousGL Q b := by rfl

@[simp] theorem rotPart_ofOrthogonalTrans {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : rotPart d (ofOrthogonalTrans Q b) = Q := by
  apply Subtype.ext; simp [rotPart_val, toGL_ofOrthogonalTrans, homogeneousGL_val]

@[simp] theorem transPart_ofOrthogonalTrans {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : transPart (ofOrthogonalTrans Q b) = b := by
  simp [transPart_def, toGL_ofOrthogonalTrans, homogeneousGL_val]

@[simp] theorem ofOrthogonalTrans_one_zero (d : ℕ) :
    ofOrthogonalTrans (1 : Matrix.orthogonalGroup (Fin d) ℝ) 0 = 1 := by
  apply toGL_injective d; apply Units.ext; simp [toGL_ofOrthogonalTrans, homogeneousGL_val]

@[ext] theorem ext {d : ℕ} {g₁ g₂ : HomogeneousEuclideanGroup d}
    (hQ : rotPart d g₁ = rotPart d g₂) (hb : transPart g₁ = transPart g₂) : g₁ = g₂ := by
  apply toGL_injective d; apply Units.ext
  rw [toGL_eq_homogeneousMatrix g₁, toGL_eq_homogeneousMatrix g₂, hQ, hb]

theorem continuous_rotPart (d : ℕ) : Continuous (rotPart d) :=
  Continuous.subtype_mk
    ((topLeftBlockCLM d).continuous.comp (Units.continuous_val.comp (continuous_toGL d))) _

theorem continuous_transPart (d : ℕ) : Continuous (transPart (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (matrixEntryCLM i.castSucc (Fin.last d)).continuous.comp
      (Units.continuous_val.comp (continuous_toGL d)))

private theorem continuous_homogeneousMatrix (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      homogeneousMatrix p.1 p.2) := by
  let L : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ]
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ homogeneousMatrix p.1 p.2 - homogeneousMatrix 0 0
        map_add' := fun p q ↦ by
          ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
            refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
        map_smul' := fun c p ↦ by
          ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
            refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp }
  exact (L.continuous.add continuous_const).congr fun p ↦ by
    change (homogeneousMatrix p.1 p.2 - homogeneousMatrix 0 0) + homogeneousMatrix 0 0 = _
    exact sub_add_cancel _ _

private theorem continuous_matrix_mulVec_ofLp (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)) :=
  (((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).comp continuous_fst).clm_apply
    continuous_snd).congr fun p ↦ by simp [Matrix.toLpLin_apply]

theorem continuous_ofOrthogonalTrans (d : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      ofOrthogonalTrans p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  have hQt : Continuous (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (p.1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose
  exact ⟨(continuous_homogeneousMatrix d).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    (continuous_homogeneousMatrix d).comp
      (hQt.prodMk (((continuous_matrix_mulVec_ofLp d).comp (hQt.prodMk continuous_snd)).neg))⟩

/-- The canonical left action of `HomogeneousEuclideanGroup d` on `EuclideanSpace ℝ (Fin d)`:
$(Q, b) \cdot x = Q x + b$. -/
instance instMulAction (d : ℕ) :
    MulAction (HomogeneousEuclideanGroup d) (EuclideanSpace ℝ (Fin d)) where
  smul g x :=
    WithLp.toLp 2 ((rotPart d g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) + transPart g
  one_smul x := by ext i; simp [HSMul.hSMul, SMul.smul]
  mul_smul g₁ g₂ x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul, map_mul, Submonoid.coe_mul, transPart_mul,
      PiLp.add_apply, Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring

theorem smul_def {d : ℕ} (g : HomogeneousEuclideanGroup d) (x : EuclideanSpace ℝ (Fin d)) :
    g • x = WithLp.toLp 2 ((rotPart d g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) + transPart g := by
  rfl

@[simp] theorem ofOrthogonalTrans_smul {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (b x : EuclideanSpace ℝ (Fin d)) :
    ofOrthogonalTrans Q b • x = WithLp.toLp 2 ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) + b := by
  simp [smul_def]

/-- Action in homogeneous coordinates: `(toGL d g) *ᵥ (x, 1) = (g • x, 1)`. -/
theorem toGL_mulVec_snoc_one {d : ℕ} (g : HomogeneousEuclideanGroup d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *ᵥ Fin.snoc x.ofLp 1 =
      Fin.snoc (g • x).ofLp 1 := by
  ext i
  rw [toGL_eq_homogeneousMatrix g]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [smul_def, Matrix.mulVec, dotProduct]

/-- The Euclidean action of `HomogeneousEuclideanGroup d` is jointly continuous. -/
instance instContinuousSMul (d : ℕ) :
    ContinuousSMul (HomogeneousEuclideanGroup d) (EuclideanSpace ℝ (Fin d)) where
  continuous_smul :=
    ((continuous_matrix_mulVec_ofLp d).comp
      ((continuous_subtype_val.comp ((continuous_rotPart d).comp continuous_fst)).prodMk
        continuous_snd)).add ((continuous_transPart d).comp continuous_fst)

/-- Every element of `HomogeneousEuclideanGroup d` preserves Euclidean distances. -/
@[simp] theorem norm_smul_sub_smul {d : ℕ} (g : HomogeneousEuclideanGroup d)
    (x y : EuclideanSpace ℝ (Fin d)) : ‖g • x - g • y‖ = ‖x - y‖ := by
  have hsub : g • x - g • y =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (rotPart d g) (x - y) := by
    ext i; simp [smul_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_sub]
  rw [hsub, LinearIsometryEquiv.norm_map]

end HomogeneousEuclideanGroup

/-- Group isomorphism between $O(d)$ and linear isometric equivalences of $\mathbb{R}^d$. -/
noncomputable def orthogonalGroupEquivLinearIsometryEquiv (d : ℕ) :
    Matrix.orthogonalGroup (Fin d) ℝ ≃*
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  MulEquiv.ofBijective
    (Matrix.UnitaryGroup.toLinearIsometryEquiv (ι := Fin d) (𝕜 := ℝ))
    ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv_injective,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective⟩

@[simp] theorem orthogonalGroupEquivLinearIsometryEquiv_apply {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalGroupEquivLinearIsometryEquiv d Q x =
      WithLp.toLp 2 ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := by
  change Matrix.UnitaryGroup.toLinearIsometryEquiv Q x = _
  ext i; simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- Explicit group isomorphism $E(d) \simeq \mathrm{HomogeneousEuclideanGroup}(d)$ intertwining the
canonical actions on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidEquivHomogeneous (d : ℕ) :
    EuclidGroup d ≃* HomogeneousEuclideanGroup d where
  toFun f := HomogeneousEuclideanGroup.ofOrthogonalTrans
    ((orthogonalGroupEquivLinearIsometryEquiv d).symm f.linearIsometryEquiv) (f 0)
  invFun g := (orthogonalGroupEquivLinearIsometryEquiv d
    (HomogeneousEuclideanGroup.rotPart d g)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (HomogeneousEuclideanGroup.transPart g))
  left_inv f := by
    ext x; have hfx : f x = f.linearIsometryEquiv x + f 0 := by simpa using f.map_vadd 0 x
    simp [hfx]
  right_inv g := by
    refine HomogeneousEuclideanGroup.ext ?_ (by simp)
    rw [HomogeneousEuclideanGroup.rotPart_ofOrthogonalTrans]
    apply (orthogonalGroupEquivLinearIsometryEquiv d).injective
    rw [MulEquiv.apply_symm_apply]; apply LinearIsometryEquiv.ext; intro x
    simpa [vsub_eq_sub] using ((orthogonalGroupEquivLinearIsometryEquiv d
      (HomogeneousEuclideanGroup.rotPart d g)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ (HomogeneousEuclideanGroup.transPart g))).map_vsub x 0
  map_mul' f₁ f₂ := by
    have hlin : (f₁ * f₂).linearIsometryEquiv =
        f₁.linearIsometryEquiv * f₂.linearIsometryEquiv := by
      apply LinearIsometryEquiv.ext; intro x
      have h4 : (f₁ * f₂).linearIsometryEquiv x = f₁ (f₂ x) - f₁ (f₂ 0) := by
        simpa [vsub_eq_sub] using (f₁ * f₂).map_vsub x 0
      have h2 : f₁ (f₂ x) - f₁ (f₂ 0) = f₁.linearIsometryEquiv (f₂ x - f₂ 0) := by
        simpa [vsub_eq_sub] using (f₁.map_vsub (f₂ x) (f₂ 0)).symm
      have h3 : f₂ x - f₂ 0 = f₂.linearIsometryEquiv x := by
        simpa [vsub_eq_sub] using (f₂.map_vsub x 0).symm
      rw [h4, h2, h3]; rfl
    refine HomogeneousEuclideanGroup.ext (by simp [hlin, map_mul]) ?_
    have hf₁ : f₁ (f₂ 0) = f₁.linearIsometryEquiv (f₂ 0) + f₁ 0 := by
      simpa using f₁.map_vadd 0 (f₂ 0)
    have hQ : WithLp.toLp 2
        (((orthogonalGroupEquivLinearIsometryEquiv d).symm f₁.linearIsometryEquiv :
          Matrix (Fin d) (Fin d) ℝ) *ᵥ (f₂ 0).ofLp) = f₁.linearIsometryEquiv (f₂ 0) := by
      rw [← orthogonalGroupEquivLinearIsometryEquiv_apply, MulEquiv.apply_symm_apply]
    simp [AffineIsometryEquiv.coe_mul, hf₁, hQ]

@[simp] theorem euclidEquivHomogeneous_smul {d : ℕ} (f : EuclidGroup d)
    (x : EuclideanSpace ℝ (Fin d)) : euclidEquivHomogeneous d f • x = f x := by
  have hQ : WithLp.toLp 2
      (((orthogonalGroupEquivLinearIsometryEquiv d).symm f.linearIsometryEquiv :
        Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) = f.linearIsometryEquiv x := by
    rw [← orthogonalGroupEquivLinearIsometryEquiv_apply, MulEquiv.apply_symm_apply]
  have hfx : f x = f.linearIsometryEquiv x + f 0 := by simpa using f.map_vadd 0 x
  change HomogeneousEuclideanGroup.ofOrthogonalTrans _ _ • x = f x
  rw [HomogeneousEuclideanGroup.ofOrthogonalTrans_smul, hQ, hfx]

@[simp] theorem euclidEquivHomogeneous_symm_apply {d : ℕ} (g : HomogeneousEuclideanGroup d)
    (x : EuclideanSpace ℝ (Fin d)) : (euclidEquivHomogeneous d).symm g x = g • x := by
  simpa using (euclidEquivHomogeneous_smul ((euclidEquivHomogeneous d).symm g) x).symm

/-- Every point stabilizer $\mathrm{Stab}_{E(d)}(x)$ is closed in `HomogeneousEuclideanGroup d`. -/
theorem isClosed_stabilizer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (MulAction.stabilizer (HomogeneousEuclideanGroup d) x :
      Set (HomogeneousEuclideanGroup d)) :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

/-- Every pointwise stabilizer $\bigcap_i \mathrm{Stab}_{E(d)}(x_i)$ is closed. -/
theorem isClosed_iInf_stabilizer {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    IsClosed ((⨅ i : ι, MulAction.stabilizer (HomogeneousEuclideanGroup d) (x i) :
      Subgroup (HomogeneousEuclideanGroup d)) : Set (HomogeneousEuclideanGroup d)) := by
  rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i ↦ isClosed_stabilizer (x i)

end HomogeneousGroup

/-! ### The Lie algebra $\mathfrak{e}(d)$ and infinitesimal rigid motions -/

section LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The infinitesimal homogeneous matrix $\begin{bmatrix} S & b \\ 0 & 0 \end{bmatrix}$. -/
def homogeneousLieMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j ↦ Fin.lastCases 0 (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ S i' j') j) i

theorem homogeneousLieMatrix_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    homogeneousLieMatrix S b =
      fun i j ↦ Fin.lastCases 0 (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ S i' j') j) i := by rfl

@[simp] theorem homogeneousLieMatrix_castSucc_castSucc {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    homogeneousLieMatrix S b i.castSucc j.castSucc = S i j := by simp [homogeneousLieMatrix_def]

@[simp] theorem homogeneousLieMatrix_castSucc_last {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    homogeneousLieMatrix S b i.castSucc (Fin.last d) = b i := by simp [homogeneousLieMatrix_def]

@[simp] theorem homogeneousLieMatrix_last {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) :
    homogeneousLieMatrix S b (Fin.last d) j = 0 := by simp [homogeneousLieMatrix_def]

@[simp] theorem topLeftBlock_homogeneousLieMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : topLeftBlock (homogeneousLieMatrix S b) = S := by ext i j; simp

@[simp] theorem topRightVec_homogeneousLieMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : topRightVec (homogeneousLieMatrix S b) = b := by ext i; simp

private theorem eq_homogeneousLieMatrix_of_bottom_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h0 : ∀ j : Fin (d + 1), A (Fin.last d) j = 0) :
    A = homogeneousLieMatrix (topLeftBlock A) (topRightVec A) := by
  ext i j
  refine Fin.lastCases (by simp [h0 j]) (fun _ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i

private theorem pow_topLeftBlock_of_bottom_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h0 : ∀ j : Fin (d + 1), A (Fin.last d) j = 0) (n : ℕ) :
    topLeftBlock (A ^ n) = (topLeftBlock A) ^ n := by
  induction n with
  | zero => ext i j; simp [Matrix.one_apply, Fin.castSucc_inj]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]; ext i j
    simp [topLeftBlock_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, h0]

private theorem exp_topLeftBlock_of_bottom_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h0 : ∀ j : Fin (d + 1), A (Fin.last d) j = 0) :
    topLeftBlock (NormedSpace.exp A) = NormedSpace.exp (topLeftBlock A) := by
  have hL : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (topLeftBlock A) ^ n)
      (topLeftBlock (NormedSpace.exp A)) := by
    have h := (topLeftBlockCLM d).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
    rw [topLeftBlockCLM_apply] at h
    refine h.congr_fun fun n ↦ ?_
    rw [topLeftBlockCLM_apply, ← pow_topLeftBlock_of_bottom_zero h0 n]; rfl
  exact hL.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (topLeftBlock A))

private theorem exp_last_of_bottom_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h0 : ∀ j : Fin (d + 1), A (Fin.last d) j = 0) (j : Fin (d + 1)) :
    NormedSpace.exp A (Fin.last d) j =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j := by
  have hL := (matrixEntryCLM (Fin.last d) j).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  rw [matrixEntryCLM_apply] at hL
  refine hL.unique (by
    convert hasSum_single (f := fun n : ℕ ↦ matrixEntryCLM (Fin.last d) j
      ((n.factorial : ℝ)⁻¹ • A ^ n)) 0 fun n hn ↦ ?_ using 1
    · rw [matrixEntryCLM_apply]; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [matrixEntryCLM_apply]; change ((m + 1).factorial : ℝ)⁻¹ * (A ^ (m + 1)) (Fin.last d) j = 0
      rw [pow_succ', Matrix.mul_apply]; simp [h0])

private noncomputable def mulVecCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }

private theorem mulVecCLM_apply {n : Type*} [Fintype n] (v : n → ℝ) (M : Matrix n n ℝ) :
    mulVecCLM v M = M *ᵥ v :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) M

private theorem exp_mulVec_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {v : n → ℝ} (hv : A *ᵥ v = 0) : NormedSpace.exp A *ᵥ v = v := by
  have hL := (mulVecCLM v).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  rw [mulVecCLM_apply] at hL
  refine hL.unique (by
    convert hasSum_single (f := fun k : ℕ ↦ mulVecCLM v ((k.factorial : ℝ)⁻¹ • A ^ k)) 0
      fun k hk ↦ ?_ using 1
    · rw [mulVecCLM_apply]; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [mulVecCLM_apply, Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, smul_zero])

/-- Characterization of $\mathfrak{e}(d)$ in matrix coordinates: a matrix $A$ belongs to the Lie
algebra of `homogeneousEuclideanSubgroup d` iff its top-left $d \times d$ block is skew-symmetric
and its bottom row is zero. -/
theorem mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
          (homogeneousEuclideanSubgroup d) ↔
      (topLeftBlock A)ᵀ = -(topLeftBlock A) ∧ ∀ j : Fin (d + 1), A (Fin.last d) j = 0 := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_homogeneousEuclideanSubgroup d)]
  constructor
  · intro hexp
    have hbot : ∀ j : Fin (d + 1), A (Fin.last d) j = 0 := fun j ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) (Fin.last d) j)
          (A (Fin.last d) j) 0 := by
        have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
        simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
        simpa only [Function.comp_def, matrixEntryCLM_apply] using
          (matrixEntryCLM (Fin.last d) j).hasFDerivAt.comp_hasDerivAt 0 h1
      have hconst : (fun t : ℝ ↦ NormedSpace.exp (t • A) (Fin.last d) j) =
          fun _ ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j := by
        funext t; have ht := mem_homogeneousEuclideanSubgroup_iff.mp (hexp t)
        rw [TauCeti.expUnit_coe] at ht
        refine Fin.lastCases (by simp [ht.2.2])
          (fun j' ↦ by simp [ht.2.1 j', Fin.ne_of_gt (Fin.castSucc_lt_last j')]) j
      exact hd1.unique (hconst.symm ▸ hasDerivAt_const 0 _)
    refine ⟨?_, hbot⟩
    have horth : ∀ t : ℝ, NormedSpace.exp (t • topLeftBlock A) ∈
        Matrix.orthogonalGroup (Fin d) ℝ := fun t ↦ by
      have ht := (mem_homogeneousEuclideanSubgroup_iff.mp (hexp t)).1
      rw [TauCeti.expUnit_coe] at ht
      have htl := exp_topLeftBlock_of_bottom_zero (A := t • A) (fun j ↦ by simp [hbot j])
      rw [show topLeftBlock (t • A) = t • topLeftBlock A from rfl] at htl; rwa [← htl]
    exact (LieAlgebra.Orthogonal.mem_so (Fin d) ℝ (topLeftBlock A)).mp
      ((Matrix.forall_exp_smul_mem_orthogonalGroup_iff_mem_so (topLeftBlock A)).mp horth)
  · rintro ⟨hskew, hbot⟩ t
    rw [mem_homogeneousEuclideanSubgroup_iff, TauCeti.expUnit_coe]
    have hbot_t : ∀ j : Fin (d + 1), (t • A) (Fin.last d) j = 0 := fun j ↦ by simp [hbot j]
    refine ⟨?_, fun j ↦ by rw [exp_last_of_bottom_zero hbot_t j.castSucc]
                           simp [Fin.ne_of_gt (Fin.castSucc_lt_last j)],
      by rw [exp_last_of_bottom_zero hbot_t (Fin.last d)]; simp⟩
    rw [exp_topLeftBlock_of_bottom_zero hbot_t]
    exact (Matrix.forall_exp_smul_mem_orthogonalGroup_iff_mem_so (topLeftBlock A)).mpr
      ((LieAlgebra.Orthogonal.mem_so (Fin d) ℝ (topLeftBlock A)).mpr hskew) t

private noncomputable def euclideanLieToPair (d : ℕ) :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d) ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d) where
  toFun X :=
    let A := unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1
    (⟨topLeftBlock A, Matrix.mem_skewAdjoint_matrix_iff.mpr
      ((mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff A).mp
        (by rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]; exact X.2)).1⟩,
     topRightVec A)
  map_add' X Y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i j; change topLeftBlock (unitsLieAlgebraEquiv (X.1 + Y.1)) i j =
        topLeftBlock (unitsLieAlgebraEquiv X.1) i j + topLeftBlock (unitsLieAlgebraEquiv Y.1) i j
      rw [map_add]; rfl
    · ext i; change topRightVec (unitsLieAlgebraEquiv (X.1 + Y.1)) i =
        topRightVec (unitsLieAlgebraEquiv X.1) i + topRightVec (unitsLieAlgebraEquiv Y.1) i
      rw [map_add]; rfl
  map_smul' c X := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i j; change topLeftBlock (unitsLieAlgebraEquiv (c • X.1)) i j =
        c * topLeftBlock (unitsLieAlgebraEquiv X.1) i j
      rw [map_smul]; rfl
    · ext i; change topRightVec (unitsLieAlgebraEquiv (c • X.1)) i =
        c * topRightVec (unitsLieAlgebraEquiv X.1) i
      rw [map_smul]; rfl
  invFun p :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm
      (homogeneousLieMatrix p.1.1 p.2),
      (mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff _).mpr
        ⟨by simpa using Matrix.mem_skewAdjoint_matrix_iff.mp p.1.2, fun j ↦ by simp⟩⟩
  left_inv X := by
    apply Subtype.ext
    apply (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).injective
    change unitsLieAlgebraEquiv ((unitsLieAlgebraLieEquiv
      (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm
        (homogeneousLieMatrix (topLeftBlock (unitsLieAlgebraEquiv X.1))
          (topRightVec (unitsLieAlgebraEquiv X.1)))) = unitsLieAlgebraEquiv X.1
    rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    have hbot := ((mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff
      (unitsLieAlgebraEquiv X.1)).mp
      (by rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]; exact X.2)).2
    exact (eq_homogeneousLieMatrix_of_bottom_zero hbot).symm
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change topLeftBlock (unitsLieAlgebraEquiv
        ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm _)) = p.1.1
      rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        topLeftBlock_homogeneousLieMatrix]
    · change topRightVec (unitsLieAlgebraEquiv
        ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm _)) = p.2
      rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        topRightVec_homogeneousLieMatrix]

/-- Explicit $\mathbb{R}$-linear equivalence identifying the ambient Lie subalgebra of
`homogeneousEuclideanSubgroup d` with
`EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def euclideanLieAlgebraEquiv (d : ℕ) :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d) ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)) :=
  (euclideanLieToPair d).trans
    (((EuclideanGeometry.skewSymmetricLinearEquivSkewAdjointMatrix d).symm.prodCongr
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))).trans
      (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin d))).symm)

/-- Evaluation formula for `euclideanLieAlgebraEquiv`: a matrix $A$ yields the vector field
$x \mapsto \mathrm{topLeft}(A)\, x + \mathrm{topRight}(A)$. -/
theorem euclideanLieAlgebraEquiv_apply_apply {d : ℕ}
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
      (homogeneousEuclideanSubgroup d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanLieAlgebraEquiv d X).1 x =
      WithLp.toLp 2
        (topLeftBlock
          (unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1) *ᵥ x.ofLp) +
      topRightVec
        (unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1) := by
  ext i
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (topLeftBlock (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1))
      x) i +
    topRightVec (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1) i = _
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, Pi.single_apply, unitsLieAlgebraLieEquiv_apply]

/-- Canonical Lie-algebra isomorphism between the native Lie algebra of
`HomogeneousEuclideanGroup d` and the ambient Lie subalgebra of `homogeneousEuclideanSubgroup d`.
-/
noncomputable def homogeneousEuclideanLieEquiv (d : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d) ≃ₗ⁅ℝ⁆
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d) :=
  (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup

/-- Canonical $\mathbb{R}$-linear equivalence between the native Lie algebra of
`HomogeneousEuclideanGroup d` and `EuclideanGeometry.infinitesimalRigidMotionSubmodule`. -/
noncomputable def homogeneousEuclideanInfinitesimalEquiv (d : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d) ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)) :=
  (homogeneousEuclideanLieEquiv d).toLinearEquiv.trans (euclideanLieAlgebraEquiv d)

theorem homogeneousEuclideanInfinitesimalEquiv_apply {d : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    homogeneousEuclideanInfinitesimalEquiv d X =
      euclideanLieAlgebraEquiv d (homogeneousEuclideanLieEquiv d X) := by rfl

/-- The ambient Lie algebra $\mathfrak{e}(d)$ has real dimension $\binom{d + 1}{2}$. -/
theorem finrank_euclideanLieAlgebra (d : ℕ) :
    Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d)) = (d + 1).choose 2 := by
  rw [(euclideanLieAlgebraEquiv d).finrank_eq,
    EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose]

/-- The native Lie algebra of `HomogeneousEuclideanGroup d` has real dimension
$\binom{d + 1}{2}$. -/
theorem finrank_homogeneousEuclideanLieAlgebra (d : ℕ) :
    Module.finrank ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) =
      (d + 1).choose 2 := by
  rw [(homogeneousEuclideanInfinitesimalEquiv d).finrank_eq,
    EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose]

private theorem matrix_mulVec_snoc_one_eq_zero_iff {d : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d))
    (x : EuclideanSpace ℝ (Fin d)) :
    unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (homogeneousEuclideanLieEquiv d X).1 *ᵥ Fin.snoc x.ofLp 1 = 0 ↔
      (homogeneousEuclideanInfinitesimalEquiv d X).1 x = 0 := by
  let eUnits := unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  set A := eUnits (homogeneousEuclideanLieEquiv d X).1
  have hmem : eUnits.symm A ∈ lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (homogeneousEuclideanSubgroup d) := by
    rw [show eUnits.symm A = (homogeneousEuclideanLieEquiv d X).1 from eUnits.symm_apply_apply _]
    exact (homogeneousEuclideanLieEquiv d X).2
  have hbot := ((mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff A).mp hmem).2
  have hfun : ∀ i : Fin d, (A *ᵥ Fin.snoc x.ofLp 1) i.castSucc =
      ((homogeneousEuclideanInfinitesimalEquiv d X).1 x) i := fun i ↦ by
    rw [homogeneousEuclideanInfinitesimalEquiv_apply, euclideanLieAlgebraEquiv_apply_apply]
    simp [A, eUnits, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i; rw [← hfun i, h]; rfl
  · ext i
    refine Fin.lastCases (by simp [Matrix.mulVec, dotProduct, hbot]) (fun i' ↦ ?_) i
    rw [hfun i', h]; rfl

/-- Under `homogeneousEuclideanInfinitesimalEquiv d`, the Lie subalgebra of the point stabilizer
$\mathrm{Stab}_{E(d)}(x)$ consists precisely of infinitesimal rigid motions vanishing at $x$. -/
theorem mem_lieSubalgebra_stabilizer_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (MulAction.stabilizer (HomogeneousEuclideanGroup d) x) ↔
      (homogeneousEuclideanInfinitesimalEquiv d X).1 x = 0 := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_stabilizer x)]
  set A := unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (homogeneousEuclideanLieEquiv d X).1
  have hexp : ∀ t : ℝ,
      (HomogeneousEuclideanGroup.toGL d (lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X)) :
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = NormedSpace.exp (t • A) := fun t ↦ by
    have hcoe := (homogeneousEuclideanEmbeddedData d).coe_lieExp_smul X t
    rw [EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
    have hA : unitsLieAlgebraEquiv
        ((homogeneousEuclideanEmbeddedData d).lieMapSubtypeVal X) = A := by
      have h1 := (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup_apply X
      rw [← h1]; exact (unitsLieAlgebraLieEquiv_apply _).symm
    rw [hA] at hcoe; exact hcoe
  rw [← matrix_mulVec_snoc_one_eq_zero_iff X x]
  constructor
  · intro hstab
    have hconst : (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1) =
        fun _ ↦ Fin.snoc x.ofLp 1 := by
      funext t; have ht : lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X) • x = x := hstab t
      rw [← hexp t, HomogeneousEuclideanGroup.toGL_mulVec_snoc_one, ht]
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1)
        (A *ᵥ Fin.snoc x.ofLp 1) 0 := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      simpa only [Function.comp_def, mulVecCLM_apply] using
        (mulVecCLM (Fin.snoc x.ofLp 1)).hasFDerivAt.comp_hasDerivAt 0 h1
    exact hd1.unique (hconst.symm ▸ hasDerivAt_const 0 _)
  · intro hA t; rw [MulAction.mem_stabilizer_iff]
    have hexpv := exp_mulVec_of_mulVec_eq_zero
      (show (t • A) *ᵥ Fin.snoc x.ofLp 1 = 0 by rw [Matrix.smul_mulVec, hA, smul_zero])
    rw [← hexp t, HomogeneousEuclideanGroup.toGL_mulVec_snoc_one] at hexpv
    ext i; simpa using congrFun hexpv i.castSucc

end LieAlgebra

/-! ### Lemma `dist-group` (L864–871) -/

section DistGroup

/-- Lemma `dist-group` (affine-isometry form): two pairs in $\mathbb{R}^d$ lie at the same
distance iff an affine isometry carries the first pair to the second. -/
theorem norm_sub_eq_iff_exists_affineIsometryEquiv {d : ℕ}
    (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖x₁ - y₁‖ = ‖x₂ - y₂‖ ↔ ∃ f : EuclidGroup d, f x₁ = x₂ ∧ f y₁ = y₂ := by
  have hcong : ‖x₁ - y₁‖ = ‖x₂ - y₂‖ ↔
      EuclideanGeometry.AreFrameworkCongruent ![x₁, y₁] ![x₂, y₂] := by
    rw [EuclideanGeometry.areFrameworkCongruent_iff]
    exact ⟨fun h i j ↦ by fin_cases i <;> fin_cases j <;> simp [h, norm_sub_rev],
      fun h ↦ by simpa using h 0 1⟩
  rw [hcong, EuclideanGeometry.areFrameworkCongruent_iff_exists_affineIsometryEquiv]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, by simpa using hf 0, by simpa using hf 1⟩,
    fun ⟨f, hx, hy⟩ ↦ ⟨f, fun i ↦ by fin_cases i <;> simp [*]⟩⟩

/-- Lemma `dist-group` (homogeneous matrix group form): two pairs in $\mathbb{R}^d$ have equal
distance iff some $g \in E(d)$ maps the first pair to the second. -/
theorem norm_sub_eq_iff_exists_homogeneousEuclideanGroup {d : ℕ}
    (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖x₁ - y₁‖ = ‖x₂ - y₂‖ ↔
      ∃ g : HomogeneousEuclideanGroup d, g • x₁ = x₂ ∧ g • y₁ = y₂ := by
  rw [norm_sub_eq_iff_exists_affineIsometryEquiv]
  exact ⟨fun ⟨f, hx, hy⟩ ↦ ⟨euclidEquivHomogeneous d f, by simpa using hx, by simpa using hy⟩,
    fun ⟨g, hx, hy⟩ ↦ ⟨(euclidEquivHomogeneous d).symm g, by simpa using hx, by simpa using hy⟩⟩

end DistGroup

/-! ### Lemma `E(d)-self_normalising` (L874–879) -/

section SelfNormalising

/-- Lemma `E(d)-self_normalising` (all $d \in \mathbb{N}$): any point $x \in \mathbb{R}^d$ is
determined by its stabilizer, i.e., $\mathrm{Fix}(\mathrm{Stab}_{E(d)}(x)) = \{x\}$. -/
theorem fixedPoints_stabilizer_eq_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MulAction.fixedPoints (MulAction.stabilizer (HomogeneousEuclideanGroup d) x)
      (EuclideanSpace ℝ (Fin d)) = {x} := by
  ext y; simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h ↦ by rintro ⟨g, hg⟩; exact h ▸ hg⟩
  by_contra hne
  let z : EuclideanSpace ℝ (Fin d) := x - (y - x)
  have hdist : ‖x - y‖ = ‖x - z‖ := by rw [show x - z = y - x by simp [z], norm_sub_rev]
  obtain ⟨g, hgx, hgy⟩ := (norm_sub_eq_iff_exists_homogeneousEuclideanGroup x y x z).mp hdist
  have hyz : y = x - (y - x) := (hy ⟨g, hgx⟩).symm.trans hgy
  have h2 : (2 : ℝ) • (y - x) = 0 := by
    have hsub : y - x = x - y := by calc y - x = (x - (y - x)) - x := by rw [← hyz]
      _ = x - y := by abel
    calc (2 : ℝ) • (y - x) = (y - x) + (y - x) := two_smul ℝ _
      _ = (y - x) + (x - y) := congrArg ((y - x) + ·) hsub
      _ = 0 := by abel
  exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num)))

/-- Point stabilizers in $E(d)$ determine their fixed points:
$\mathrm{Stab}_{E(d)}(x) = \mathrm{Stab}_{E(d)}(y) \iff x = y$. -/
theorem stabilizer_eq_stabilizer_iff {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MulAction.stabilizer (HomogeneousEuclideanGroup d) x =
      MulAction.stabilizer (HomogeneousEuclideanGroup d) y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hy : y ∈ MulAction.fixedPoints (MulAction.stabilizer (HomogeneousEuclideanGroup d) x)
      (EuclideanSpace ℝ (Fin d)) := fun ⟨g, hg⟩ ↦ by rw [h] at hg; exact hg
  rw [fixedPoints_stabilizer_eq_singleton] at hy; exact hy.symm

/-- Every point stabilizer $\mathrm{Stab}_{E(d)}(x)$ is self-normalizing in $E(d)$. -/
theorem normalizer_stabilizer_eq_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Subgroup.normalizer (MulAction.stabilizer (HomogeneousEuclideanGroup d) x :
      Set (HomogeneousEuclideanGroup d)) =
      MulAction.stabilizer (HomogeneousEuclideanGroup d) x := by
  ext g
  rw [← conjSubgroup_eq_self_iff_mem_normalizer, conjSubgroup_stabilizer,
    stabilizer_eq_stabilizer_iff, MulAction.mem_stabilizer_iff]

end SelfNormalising

/-! ### Lemma `continuous-dist-group` (L938–953) -/

section ContinuousDistGroup

private theorem sphere_ne_neg_self {d : ℕ}
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : b ≠ -b := fun h ↦ by
  have h2 : (2 : ℝ) • (b : EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val h)
  have h0 : (b : EuclideanSpace ℝ (Fin d)) = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖(b : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm

private theorem sphereRotation_self {d : ℕ}
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : TauCeti.sphereRotation b b = 1 := by
  apply Subtype.ext; rw [TauCeti.coe_sphereRotation_of_ne (sphere_ne_neg_self b)]
  set v : Fin d → ℝ := WithLp.ofLp (b : EuclideanSpace ℝ (Fin d))
  have hv : v ⬝ᵥ v = 1 := by
    have hnorm : ‖(b : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    simp [v, EuclideanSpace.dotProduct_ofLp_self, hnorm]
  have hadd : WithLp.ofLp ((b : EuclideanSpace ℝ (Fin d)) + (b : EuclideanSpace ℝ (Fin d))) =
      fun i ↦ 2 * v i := by ext i; simp [v, two_mul]
  have hdot : (fun i : Fin d ↦ (2 : ℝ) * v i) ⬝ᵥ (fun i : Fin d ↦ 2 * v i) = 4 := by
    change ((2 : ℝ) • v) ⬝ᵥ ((2 : ℝ) • v) = 4; rw [dotProduct_smul, smul_dotProduct, hv]; norm_num
  rw [hadd, hdot, TauCeti.reflectionMatrix_smul, show (2 : ℝ) * 2 * (2 / 4) = 2 by norm_num]
  exact TauCeti.reflectionMatrix_mul_self (by rw [hv]; norm_num)

private theorem sphere_ne_neg_of_dist_lt_one {d : ℕ}
    {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (h : dist a b < 1) : b ≠ -a := by
  intro heq
  have hdist : dist a b = 2 := by
    rw [heq, Subtype.dist_eq]
    change ‖(a : EuclideanSpace ℝ (Fin d)) - (-(a : EuclideanSpace ℝ (Fin d)))‖ = 2
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, show ‖(a : EuclideanSpace ℝ (Fin d))‖ = 1 by simp]
    norm_num
  linarith

private theorem exists_continuous_orthogonal_lift_sphere {d : ℕ}
    {u : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hu : Continuous u) :
    ∃ Q : unitInterval → Matrix.orthogonalGroup (Fin d) ℝ,
      Continuous Q ∧ Q 0 = 1 ∧
      ∀ t : unitInterval,
        WithLp.toLp 2
          ((Q t : Matrix (Fin d) (Fin d) ℝ) *ᵥ (u 0 : EuclideanSpace ℝ (Fin d)).ofLp) =
          (u t : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hu) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδpos
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMdiv : (1 : ℝ) / (M : ℝ) < δ := by simpa [M, Nat.cast_add, Nat.cast_one] using hN
  let grid : (k : ℕ) → k ≤ M → unitInterval := fun k hk ↦
    ⟨(k : ℝ) / (M : ℝ), by positivity, (div_le_one hMpos).mpr (by exact_mod_cast hk)⟩
  let clamp : (k : ℕ) → k < M → unitInterval → unitInterval := fun k hk t ↦
    ⟨max ((k : ℝ) / (M : ℝ)) (min (t : ℝ) (((k + 1 : ℕ) : ℝ) / (M : ℝ))),
      le_trans (by positivity) (le_max_left _ _),
      max_le ((div_le_one hMpos).mpr (by exact_mod_cast le_of_lt hk))
        (le_trans (min_le_right _ _) ((div_le_one hMpos).mpr (by exact_mod_cast hk)))⟩
  have hclamp_cont : ∀ (k : ℕ) (hk : k < M), Continuous (clamp k hk) := fun k hk ↦
    Continuous.subtype_mk (continuous_const.max (continuous_subtype_val.min continuous_const)) _
  have hclamp_ne : ∀ (k : ℕ) (hk : k < M) (t : unitInterval),
      u (clamp k hk t) ≠ -u (grid k (le_of_lt hk)) := fun k hk t ↦ by
    refine sphere_ne_neg_of_dist_lt_one (hδ ?_)
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlo : (k : ℝ) / (M : ℝ) ≤ (clamp k hk t : ℝ) := le_max_left _ _
    have hhi : (clamp k hk t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
      max_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
        (min_le_right _ _)
    have hdiff : |(grid k (le_of_lt hk) : ℝ) - (clamp k hk t : ℝ)| ≤ 1 / (M : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
      have h1 : (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]; ring
      linarith
    exact lt_of_le_of_lt hdiff hMdiv
  let stepRot : (k : ℕ) → k < M → unitInterval → Matrix.orthogonalGroup (Fin d) ℝ :=
    fun k hk t ↦
      ⟨(TauCeti.sphereRotation (u (grid k (le_of_lt hk))) (u (clamp k hk t)) :
        Matrix (Fin d) (Fin d) ℝ),
       (TauCeti.sphereRotation (u (grid k (le_of_lt hk))) (u (clamp k hk t))).2.1⟩
  have hstep_cont : ∀ (k : ℕ) (hk : k < M), Continuous (stepRot k hk) := fun k hk ↦
    Continuous.subtype_mk (continuous_subtype_val.comp
      ((TauCeti.continuousOn_sphereRotation _).comp_continuous
        (hu.comp (hclamp_cont k hk)) (fun t ↦ hclamp_ne k hk t))) _
  have hstep_one : ∀ (k : ℕ) (hk : k < M) (t : unitInterval),
      (t : ℝ) ≤ (k : ℝ) / (M : ℝ) → stepRot k hk t = 1 := fun k hk t ht ↦ by
    have hcl : clamp k hk t = grid k (le_of_lt hk) :=
      Subtype.ext (max_eq_left (le_trans (min_le_left _ _) ht))
    apply Subtype.ext
    change (TauCeti.sphereRotation (u (grid k (le_of_lt hk))) (u (clamp k hk t)) :
      Matrix (Fin d) (Fin d) ℝ) = 1
    rw [hcl, sphereRotation_self]; rfl
  let trunc : (m : ℕ) → m ≤ M → unitInterval → unitInterval := fun m _ t ↦
    ⟨min (t : ℝ) ((m : ℝ) / (M : ℝ)), le_min t.2.1 (by positivity),
      le_trans (min_le_left _ _) t.2.2⟩
  have hprod : ∀ (m : ℕ) (hm : m ≤ M),
      ∃ P : unitInterval → Matrix.orthogonalGroup (Fin d) ℝ, Continuous P ∧ P 0 = 1 ∧
        ∀ t : unitInterval,
          (P t : Matrix (Fin d) (Fin d) ℝ) *ᵥ (u 0 : EuclideanSpace ℝ (Fin d)).ofLp =
            (u (trunc m hm t) : EuclideanSpace ℝ (Fin d)).ofLp := by
    intro m; induction m with
    | zero =>
      intro hm; refine ⟨fun _ ↦ 1, continuous_const, rfl, fun t ↦ ?_⟩
      rw [show trunc 0 hm t = 0 from Subtype.ext (by simp [trunc, min_eq_right t.2.1])]; simp
    | succ k ih =>
      intro hkm; have hk : k < M := Nat.lt_of_succ_le hkm
      obtain ⟨P, hPcont, hP0, hPact⟩ := ih (le_of_lt hk)
      refine ⟨fun t ↦ stepRot k hk t * P t, (hstep_cont k hk).mul hPcont, ?_, fun t ↦ ?_⟩
      · dsimp only; rw [hstep_one k hk 0 (by positivity), hP0, one_mul]
      · dsimp only; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hPact t]
        rcases le_total (t : ℝ) ((k : ℝ) / (M : ℝ)) with hle | hge
        · rw [hstep_one k hk t hle]
          have hle' : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
            le_trans hle (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
          have htr : trunc k (le_of_lt hk) t = trunc (k + 1) hkm t :=
            Subtype.ext (by change min _ _ = min _ _; rw [min_eq_left hle, min_eq_left hle'])
          rw [htr]; simp
        · have htr1 : trunc k (le_of_lt hk) t = grid k (le_of_lt hk) :=
            Subtype.ext (min_eq_right hge)
          have htr2 : clamp k hk t = trunc (k + 1) hkm t :=
            Subtype.ext (max_eq_right (le_min hge
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)))
          rw [htr1]; simpa [stepRot, htr2] using TauCeti.sphereRotation_mulVec (hclamp_ne k hk t)
  obtain ⟨Q, hQcont, hQ0, hQact⟩ := hprod M le_rfl
  refine ⟨Q, hQcont, hQ0, fun t ↦ ?_⟩
  have htrM : trunc M le_rfl t = t :=
    Subtype.ext (by change min (t : ℝ) ((M : ℝ) / (M : ℝ)) = (t : ℝ)
                    rw [div_self hMpos.ne', min_eq_left t.2.2])
  have h := hQact t; rw [htrM] at h; ext i; exact congrFun h i

/-- Lemma `continuous-dist-group` (L938–953): two continuous curves $x, y \colon [0, 1] \to
\mathbb{R}^d$ maintain constant distance iff there exists a continuous curve
$g \colon [0, 1] \to E(d)$ with $g(0) = 1$, $g(t) \cdot x(0) = x(t)$, and
$g(t) \cdot y(0) = y(t)$ for all $t \in [0, 1]$. -/
theorem continuous_dist_eq_iff_exists_continuous_path {d : ℕ}
    {x y : unitInterval → EuclideanSpace ℝ (Fin d)} (hx : Continuous x) (hy : Continuous y) :
    (∀ t : unitInterval, ‖x t - y t‖ = ‖x 0 - y 0‖) ↔
      ∃ g : unitInterval → HomogeneousEuclideanGroup d, Continuous g ∧ g 0 = 1 ∧
        ∀ t : unitInterval, g t • x 0 = x t ∧ g t • y 0 = y t := by
  refine ⟨fun hdist ↦ ?_, fun ⟨g, _, _, hg⟩ t ↦ by
    rw [← (hg t).1, ← (hg t).2, HomogeneousEuclideanGroup.norm_smul_sub_smul]⟩
  let r : ℝ := ‖y 0 - x 0‖
  have hnorm_t : ∀ t : unitInterval, ‖y t - x t‖ = r := fun t ↦ by
    rw [norm_sub_rev (y t), hdist t, norm_sub_rev (x 0)]
  by_cases hr : r = 0
  · have hxy : ∀ t : unitInterval, y t = x t := fun t ↦
      sub_eq_zero.mp (norm_eq_zero.mp ((hnorm_t t).trans hr))
    refine ⟨fun t ↦ HomogeneousEuclideanGroup.ofOrthogonalTrans 1 (x t - x 0),
      (HomogeneousEuclideanGroup.continuous_ofOrthogonalTrans d).comp
        (continuous_const.prodMk (hx.sub continuous_const)),
      by simp, fun t ↦ ⟨by ext i; simp, by rw [hxy 0, hxy t]; ext i; simp⟩⟩
  · have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let u : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun t ↦
      ⟨r⁻¹ • (y t - x t), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le),
          hnorm_t t, inv_mul_cancel₀ hr]⟩
    have hu_cont : Continuous u := Continuous.subtype_mk ((hy.sub hx).const_smul r⁻¹) _
    obtain ⟨Q, hQcont, hQ0, hQact⟩ := exists_continuous_orthogonal_lift_sphere hu_cont
    let b : unitInterval → EuclideanSpace ℝ (Fin d) := fun t ↦
      x t - WithLp.toLp 2 ((Q t : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x 0).ofLp)
    have hb_cont : Continuous b :=
      hx.sub ((HomogeneousEuclideanGroup.continuous_matrix_mulVec_ofLp d).comp
        ((continuous_subtype_val.comp hQcont).prodMk continuous_const))
    refine ⟨fun t ↦ HomogeneousEuclideanGroup.ofOrthogonalTrans (Q t) (b t),
      (HomogeneousEuclideanGroup.continuous_ofOrthogonalTrans d).comp (hQcont.prodMk hb_cont),
      ?_, fun t ↦ ⟨by simp [b], ?_⟩⟩
    · dsimp only
      have hb0 : b 0 = 0 := by ext i; simp [b, hQ0]
      rw [hQ0, hb0, HomogeneousEuclideanGroup.ofOrthogonalTrans_one_zero]
    · rw [HomogeneousEuclideanGroup.ofOrthogonalTrans_smul]
      let L := orthogonalGroupEquivLinearIsometryEquiv d (Q t)
      have hL : ∀ v, WithLp.toLp 2 ((Q t : Matrix (Fin d) (Fin d) ℝ) *ᵥ v.ofLp) = L v := fun v ↦
        (orthogonalGroupEquivLinearIsometryEquiv_apply (Q t) v).symm
      have hsub : L (y 0) - L (x 0) = y t - x t := by
        rw [← map_sub, show y 0 - x 0 = r • (u 0 : EuclideanSpace ℝ (Fin d)) by
          simp [u, smul_smul, mul_inv_cancel₀ hr], map_smul, ← hL, hQact t]
        simp [u, smul_smul, mul_inv_cancel₀ hr]
      rw [hL (y 0)]; simp only [b, hL (x 0)]
      calc L (y 0) + (x t - L (x 0)) = (L (y 0) - L (x 0)) + x t := by abel
        _ = y t := by rw [hsub, sub_add_cancel]

end ContinuousDistGroup

/-! ### Lemma `dim_stab_E` (L965–987) and trivial flex dimension -/

section DimStabE

/-- The pointwise stabilizer of $x \colon \iota \to \mathbb{R}^d$ equals the pointwise stabilizer
of its affine span $\mathrm{aff}(x(\iota))$. -/
theorem iInf_stabilizer_eq_iInf_affineSpan {ι : Type*} [Nonempty ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (⨅ i : ι, MulAction.stabilizer (HomogeneousEuclideanGroup d) (x i)) =
      ⨅ y : affineSpan ℝ (Set.range x),
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (y : EuclideanSpace ℝ (Fin d)) := by
  ext g; simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  refine ⟨fun hg ⟨y, hy⟩ ↦ ?_, fun hy i ↦ hy ⟨x i, mem_affineSpan ℝ ⟨i, rfl⟩⟩⟩
  let i₀ : ι := Classical.arbitrary ι
  let f : EuclidGroup d := (euclidEquivHomogeneous d).symm g
  have hf : ∀ z, f z = g • z := euclidEquivHomogeneous_symm_apply g
  have hdir : y - x i₀ ∈ (affineSpan ℝ (Set.range x)).direction :=
    AffineSubspace.vsub_mem_direction hy (mem_affineSpan ℝ ⟨i₀, rfl⟩)
  rw [EuclideanGeometry.direction_affineSpan_range_eq_span_sub x i₀] at hdir
  have hlin : f.linearIsometryEquiv (y - x i₀) = y - x i₀ := by
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun _ _ _ _ ihu ihv ↦ by rw [map_add, ihu, ihv])
      (fun _ _ _ ihv ↦ by rw [map_smul, ihv]) hdir
    rcases hv with ⟨i, rfl⟩; change f.linearIsometryEquiv (x i -ᵥ x i₀) = x i - x i₀
    rw [f.map_vsub, vsub_eq_sub, hf (x i), hf (x i₀), hg i, hg i₀]
  rw [← hf y, show f y = f.linearIsometryEquiv (y - x i₀) + f (x i₀) by
    simpa [vadd_eq_add, sub_add_cancel] using f.map_vadd (x i₀) (y - x i₀),
    hlin, hf (x i₀), hg i₀, sub_add_cancel]

private theorem mem_iInf_lieSubalgebra {ι : Type*} {d : ℕ}
    (L : ι → LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)))
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    X ∈ (⨅ i : ι, L i) ↔ ∀ i : ι, X ∈ L i := by
  refine ⟨fun h i ↦ (iInf_le L i) h, fun h ↦ ?_⟩
  have hle : LieSubalgebra.lieSpan ℝ _ ({X} : Set _) ≤ ⨅ i : ι, L i :=
    le_iInf fun i ↦ LieSubalgebra.lieSpan_le.mpr (by simpa using h i)
  exact hle (LieSubalgebra.subset_lieSpan (Set.mem_singleton X))

/-- The Lie subalgebra of an arbitrary intersection of closed subgroups is the intersection of
their Lie subalgebras. -/
theorem lieSubalgebraOfSubgroup_iInf {ι : Type*} {d : ℕ}
    {H : ι → Subgroup (HomogeneousEuclideanGroup d)}
    (hH : ∀ i : ι, IsClosed (H i : Set (HomogeneousEuclideanGroup d))) :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (⨅ i : ι, H i) =
      ⨅ i : ι, lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (H i) := by
  have hinf : IsClosed ((⨅ i : ι, H i : Subgroup (HomogeneousEuclideanGroup d)) :
      Set (HomogeneousEuclideanGroup d)) := by rw [Subgroup.coe_iInf]; exact isClosed_iInter hH
  ext X; rw [mem_lieSubalgebraOfSubgroup hinf, mem_iInf_lieSubalgebra]
  simp only [mem_lieSubalgebraOfSubgroup (hH _), Subgroup.mem_iInf]; exact forall_comm

/-- The $\mathbb{R}$-submodule of infinitesimal rigid motions on $\mathbb{R}^d$ vanishing on a
configuration $x \colon \iota \to \mathbb{R}^d$. -/
noncomputable def infinitesimalStabilizerSubmodule {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.ker ((EuclideanGeometry.restrictToConfig x).domRestrict
    (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))))

theorem infinitesimalStabilizerSubmodule_def {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    infinitesimalStabilizerSubmodule x =
      LinearMap.ker ((EuclideanGeometry.restrictToConfig x).domRestrict
        (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)))) := by
  rfl

@[simp] theorem mem_infinitesimalStabilizerSubmodule_iff {ι : Type*} {d : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))} :
    v ∈ infinitesimalStabilizerSubmodule x ↔ ∀ i : ι, v.1 (x i) = 0 := by
  rw [infinitesimalStabilizerSubmodule_def, LinearMap.mem_ker, funext_iff]; rfl

/-- Linear equivalence between the Lie subalgebra of $\bigcap_i \mathrm{Stab}_{E(d)}(x_i)$ and
`infinitesimalStabilizerSubmodule x`. -/
noncomputable def lieSubalgebra_iInf_stabilizer_equiv {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (⨅ i : ι, MulAction.stabilizer (HomogeneousEuclideanGroup d) (x i))).toSubmodule ≃ₗ[ℝ]
      infinitesimalStabilizerSubmodule x where
  toFun X := ⟨homogeneousEuclideanInfinitesimalEquiv d X.1, by
    rw [mem_infinitesimalStabilizerSubmodule_iff]; intro i
    have hX : X.1 ∈ ⨅ j : ι, lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (MulAction.stabilizer (HomogeneousEuclideanGroup d) (x j)) :=
      (lieSubalgebraOfSubgroup_iInf (fun j ↦ isClosed_stabilizer (x j))) ▸ X.2
    exact (mem_lieSubalgebra_stabilizer_iff (x i) X.1).mp
      ((mem_iInf_lieSubalgebra _ X.1).mp hX i)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun v := ⟨(homogeneousEuclideanInfinitesimalEquiv d).symm v.1, by
    rw [LieSubalgebra.mem_toSubmodule,
      lieSubalgebraOfSubgroup_iInf (fun j ↦ isClosed_stabilizer (x j)), mem_iInf_lieSubalgebra]
    intro i; rw [mem_lieSubalgebra_stabilizer_iff, LinearEquiv.apply_symm_apply]
    exact (mem_infinitesimalStabilizerSubmodule_iff.mp v.2) i⟩
  left_inv _ := Subtype.ext ((homogeneousEuclideanInfinitesimalEquiv d).symm_apply_apply _)
  right_inv _ := Subtype.ext ((homogeneousEuclideanInfinitesimalEquiv d).apply_symm_apply _)

/-- Linear isomorphism between `infinitesimalStabilizerSubmodule x` and skew-symmetric linear
operators on the orthogonal complement $W^\perp$ of the direction $W$ of $\mathrm{aff}(x(\iota))$.
-/
noncomputable def infinitesimalStabilizerSubmoduleEquivSkewOrthogonal {ι : Type*} [Nonempty ι]
    {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    infinitesimalStabilizerSubmodule x ≃ₗ[ℝ]
      EuclideanGeometry.skewSymmetricLinearSubmodule
        ↥(affineSpan ℝ (Set.range x)).directionᗮ := by
  let V := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ V := (affineSpan ℝ (Set.range x)).direction
  let i₀ : ι := Classical.arbitrary ι
  let p₀ : V := x i₀
  have hW : W = Submodule.span ℝ (Set.range fun i : ι ↦ x i - p₀) :=
    EuclideanGeometry.direction_affineSpan_range_eq_span_sub x i₀
  have hinner_proj : ∀ (u : Wᗮ) (y : V),
      ⟪(u : V), y⟫_ℝ = ⟪u, Wᗮ.orthogonalProjectionOnto y⟫_ℝ := fun u y ↦ by
    have h0 : ⟪(u : V), y - Wᗮ.starProjection y⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero y (u : V) u.2
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [h0, ← Submodule.coe_orthogonalProjectionOnto_apply]; rfl
  have hAv_of_mem : ∀ (v : infinitesimalStabilizerSubmodule x) {w : V}, w ∈ W →
      (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv V v.1).1.1 w = 0 := by
    intro v w hw; rw [hW] at hw
    refine Submodule.span_induction (fun u hu ↦ ?_) (map_zero _)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
      (fun _ _ _ ih ↦ by rw [map_smul, ih, smul_zero]) hw
    rcases hu with ⟨i, rfl⟩
    have hsub : (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv V v.1).1.1 (x i - p₀) =
        v.1.1 (x i) - v.1.1 p₀ := by
      rw [map_sub]
      simp only [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_apply_fst_apply]; abel
    rw [hsub, (mem_infinitesimalStabilizerSubmodule_iff.mp v.2) i,
      (mem_infinitesimalStabilizerSubmodule_iff.mp v.2) i₀, sub_zero]
  refine
    { toFun := fun v ↦
        let A := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv V v.1).1
        have hmem : ∀ z : Wᗮ, A.1 (z : V) ∈ Wᗮ := fun z w hw ↦ by
          have hsk := A.2 (z : V) w
          rw [hAv_of_mem v hw, inner_zero_right, add_zero, real_inner_comm] at hsk; exact hsk
        ⟨{ toFun := fun z ↦ ⟨A.1 (z : V), hmem z⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add A.1 _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul A.1 _ _) },
         fun z₁ z₂ ↦ A.2 (z₁ : V) (z₂ : V)⟩
      map_add' := fun _ _ ↦ by
        apply Subtype.ext; ext z i
        simp [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_apply_fst_apply]; rfl
      map_smul' := fun _ _ ↦ by
        apply Subtype.ext; ext z i
        simp [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_apply_fst_apply]; rfl
      invFun := fun B ↦
        let A : V →ₗ[ℝ] V := Wᗮ.subtype ∘ₗ B.1 ∘ₗ Wᗮ.orthogonalProjectionOnto.toLinearMap
        have hAskew : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun y₁ y₂ ↦ by
          have h1 : ⟪A y₁, y₂⟫_ℝ =
              ⟪B.1 (Wᗮ.orthogonalProjectionOnto y₁), Wᗮ.orthogonalProjectionOnto y₂⟫_ℝ :=
            hinner_proj (B.1 (Wᗮ.orthogonalProjectionOnto y₁)) y₂
          have h2 : ⟪y₁, A y₂⟫_ℝ =
              ⟪Wᗮ.orthogonalProjectionOnto y₁, B.1 (Wᗮ.orthogonalProjectionOnto y₂)⟫_ℝ := by
            rw [real_inner_comm (A y₂) y₁, real_inner_comm (B.1 (Wᗮ.orthogonalProjectionOnto y₂))]
            exact hinner_proj (B.1 (Wᗮ.orthogonalProjectionOnto y₂)) y₁
          change ⟪A y₁, y₂⟫_ℝ + ⟪y₁, A y₂⟫_ℝ = 0; rw [h1, h2]
          exact B.2 (Wᗮ.orthogonalProjectionOnto y₁) (Wᗮ.orthogonalProjectionOnto y₂)
        ⟨(EuclideanGeometry.infinitesimalRigidMotionLinearEquiv V).symm (⟨A, hAskew⟩, -A p₀), by
          rw [mem_infinitesimalStabilizerSubmodule_iff]; intro i
          rw [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply]
          have h0 : A (x i - p₀) = 0 := by
            have hp : Wᗮ.orthogonalProjectionOnto (x i - p₀) = 0 :=
              Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
                (Submodule.le_orthogonal_orthogonal W (hW.symm ▸ Submodule.subset_span ⟨i, rfl⟩))
            simp [A, hp]
          rw [map_sub, sub_eq_zero] at h0; simp [h0]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext; ext y i
        have hvi₀ : v.1.1 p₀ = 0 := (mem_infinitesimalStabilizerSubmodule_iff.mp v.2) i₀
        let A := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv V v.1).1
        have hdecomp : ∀ u : V, A.1 (Wᗮ.orthogonalProjectionOnto u : V) = A.1 u := fun u ↦ by
          have hdiff : u - (Wᗮ.orthogonalProjectionOnto u : V) ∈ W := by
            have horth := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) u
            rw [Submodule.orthogonal_orthogonal] at horth
            rwa [Submodule.coe_orthogonalProjectionOnto_apply]
          have h0 := hAv_of_mem v hdiff; rw [map_sub, sub_eq_zero] at h0; exact h0.symm
        change (A.1 (Wᗮ.orthogonalProjectionOnto y : V) +
            -(A.1 (Wᗮ.orthogonalProjectionOnto p₀ : V))) i = v.1.1 y i
        rw [hdecomp y, hdecomp p₀]
        have hsub : A.1 y + -A.1 p₀ = v.1.1 y - v.1.1 p₀ := by
          simp only [A, EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_apply_fst_apply]; abel
        rw [hsub, hvi₀, sub_zero]
      right_inv := fun B ↦ by
        apply Subtype.ext; ext z i
        change ((B.1 (Wᗮ.orthogonalProjectionOnto (z : V)) : V) +
          -(B.1 (Wᗮ.orthogonalProjectionOnto p₀) : V) -
          ((B.1 (Wᗮ.orthogonalProjectionOnto 0) : V) +
          -(B.1 (Wᗮ.orthogonalProjectionOnto p₀) : V))) i = (B.1 z : V) i
        simp }

private noncomputable def skewConj {U₁ U₂ : Type*} [NormedAddCommGroup U₁]
    [InnerProductSpace ℝ U₁] [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂]
    (f : U₁ ≃ₗᵢ[ℝ] U₂) (A : EuclideanGeometry.skewSymmetricLinearSubmodule U₁) :
    EuclideanGeometry.skewSymmetricLinearSubmodule U₂ :=
  ⟨f.toLinearEquiv.toLinearMap ∘ₗ A.1 ∘ₗ f.symm.toLinearEquiv.toLinearMap, fun x y ↦ by
    have h1 : ⟪f (A.1 (f.symm x)), y⟫_ℝ = ⟪A.1 (f.symm x), f.symm y⟫_ℝ := by
      simpa using f.inner_map_map (A.1 (f.symm x)) (f.symm y)
    have h2 : ⟪x, f (A.1 (f.symm y))⟫_ℝ = ⟪f.symm x, A.1 (f.symm y)⟫_ℝ := by
      simpa using f.inner_map_map (f.symm x) (A.1 (f.symm y))
    change ⟪f (A.1 (f.symm x)), y⟫_ℝ + ⟪x, f (A.1 (f.symm y))⟫_ℝ = 0
    rw [h1, h2]; exact A.2 (f.symm x) (f.symm y)⟩

private noncomputable def skewSymmetricLinearEquivOfLinearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) :
    EuclideanGeometry.skewSymmetricLinearSubmodule V ≃ₗ[ℝ]
      EuclideanGeometry.skewSymmetricLinearSubmodule W where
  toFun := skewConj e
  invFun := skewConj e.symm
  map_add' _ _ := by apply Subtype.ext; ext x; simp [skewConj]
  map_smul' _ _ := by apply Subtype.ext; ext x; simp [skewConj]
  left_inv _ := by apply Subtype.ext; ext x; simp [skewConj]
  right_inv _ := by apply Subtype.ext; ext x; simp [skewConj]

/-- Lemma `dim_stab_E` (infinitesimal rigid motion form): for a nonempty family
$x \colon \iota \to \mathbb{R}^d$ spanning a $k$-dimensional affine subspace,
$\dim(\mathrm{infinitesimalStabilizerSubmodule}\, x) = \binom{d - k}{2}$. -/
theorem finrank_infinitesimalStabilizerSubmodule {ι : Type*} [Nonempty ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (infinitesimalStabilizerSubmodule x) =
      (d - Module.finrank ℝ (affineSpan ℝ (Set.range x)).direction).choose 2 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range x)).direction
  let e : ↥Wᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Wᗮ)) :=
    (stdOrthonormalBasis ℝ ↥Wᗮ).repr
  have hdim : Module.finrank ℝ ↥Wᗮ = d - Module.finrank ℝ W := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hadd; omega
  rw [(infinitesimalStabilizerSubmoduleEquivSkewOrthogonal x).finrank_eq,
    (skewSymmetricLinearEquivOfLinearIsometryEquiv e).finrank_eq,
    EuclideanGeometry.finrank_skewSymmetricLinearSubmodule, hdim]

/-- Lemma `dim_stab_E` (L965–987): for a nonempty family $x \colon \iota \to \mathbb{R}^d$ spanning
a $k$-dimensional affine subspace, the Lie algebra of $\bigcap_i \mathrm{Stab}_{E(d)}(x_i)$ has
dimension $\binom{d - k}{2}$. -/
theorem finrank_lieSubalgebra_iInf_stabilizer {ι : Type*} [Nonempty ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (⨅ i : ι, MulAction.stabilizer (HomogeneousEuclideanGroup d) (x i))) =
      (d - Module.finrank ℝ (affineSpan ℝ (Set.range x)).direction).choose 2 := by
  change Module.finrank ℝ
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (⨅ i : ι, MulAction.stabilizer (HomogeneousEuclideanGroup d) (x i))).toSubmodule = _
  rw [(lieSubalgebra_iInf_stabilizer_equiv x).finrank_eq,
    finrank_infinitesimalStabilizerSubmodule x]

/-- Dimension of the trivial infinitesimal flex space of a nonempty configuration
$x \colon \iota \to \mathbb{R}^d$ spanning a $k$-dimensional affine subspace:
$\dim T_x = \binom{d + 1}{2} - \binom{d - k}{2}$. -/
theorem finrank_trivialFlexSubmodule {ι : Type*} [Nonempty ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule x) =
      (d + 1).choose 2 -
        (d - Module.finrank ℝ (affineSpan ℝ (Set.range x)).direction).choose 2 := by
  let f := (EuclideanGeometry.restrictToConfig x).domRestrict
    (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)))
  have : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanLieModel d))
  have : FiniteDimensional ℝ
      (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))) :=
    Module.Finite.equiv (euclideanLieAlgebraEquiv d)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, ← EuclideanGeometry.trivialFlexSubmodule_def,
    show LinearMap.ker f = infinitesimalStabilizerSubmodule x from rfl,
    finrank_infinitesimalStabilizerSubmodule x,
    EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose d] at hrk
  omega

end DimStabE

end Papers.arxiv_2305_07588
