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

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Papers.arxiv_2305_07588.Defs
public import Papers.arxiv_2305_07588.LieRigidity
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# The Scene Group and Scene Maxwell Bound

Formalizes Section 4.3.1 (`sec:scenes`, L1264–1306) of Vermant and Stokes (`arXiv:2305.07588v1`).

## Main declarations

* `sceneMatrix`, `sceneLieMatrix`, `sceneGL`, `sceneSubgroup`, `isClosed_sceneSubgroup`,
  `SceneLieModel`, `sceneEmbeddedData`, `SceneGroup`: the closed matrix Lie group
  $G_{\mathrm{scene}} \le \mathrm{GL}_{d + 1}(\mathbb{R})$ of scene transformations
  $\begin{bmatrix} I_d & 0 \\ a^T & \lambda \end{bmatrix}$ ($\lambda \ne 0$).
* `mem_lieSubalgebraOfSubgroup_sceneSubgroup_iff`, `sceneLieEquiv`, `finrank_sceneLieAlgebra`:
  identification of $\mathfrak{g}_{\mathrm{scene}}$ with $\mathbb{R}^d \times \mathbb{R}$ and
  dimension $d + 1$.
* `sceneCenter`, `sceneProj`, `scenePointStab`, `mem_scenePointStab_mk_snoc_iff`,
  `finrank_quot_lieSubalgebra_scenePointStab_snoc`: central projection $\pi$ from
  $Z = [0 : \dots : 0 : 1]$ and point stabilizers of codimension $1$.
* `sceneHyperplane`, `sceneHyperplaneStab`, `mem_sceneHyperplaneStab_iff`,
  `finrank_quot_lieSubalgebra_sceneHyperplaneStab`: non-vertical hyperplane stabilizers of
  codimension $d$.
* `sceneRealisation`, `isLieRealisation_sceneRealisation`, `scene_maxwell_bound`: associated
  Lie graph-of-groups realisation $\rho_s(\Gamma)$ and the Maxwell-type bound
  $|V| + d|E| - |I| \le \dim(\pi(A))$.

## Source correspondence

Corresponds to Section 4.3.1 (`sec:scenes`, L1264–1306) of `arXiv:2305.07588v1`
(`First_revision27August2024.tex`), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Manifold Matrix TauCeti.Lie
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix
open scoped Matrix.Norms.Operator MatrixGroups Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Papers.arxiv_2305_07588

private noncomputable def scEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem scEntryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    scEntryCLM i j M = M i j := congrFun (LinearMap.coe_toContinuousLinearMap' _) M

private noncomputable def scMulVecCLM {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }

private theorem scMulVecCLM_apply {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    scMulVecCLM v M = M *ᵥ v := congrFun (LinearMap.coe_toContinuousLinearMap' _) M

private theorem exp_entry_eq_one_of_row_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hrow : ∀ j : Fin n, A i j = 0) (j : Fin n) :
    NormedSpace.exp A i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hL := (scEntryCLM i j).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  rw [scEntryCLM_apply] at hL
  refine hL.unique (by
    convert hasSum_single (f := fun k : ℕ ↦ scEntryCLM i j ((k.factorial : ℝ)⁻¹ • A ^ k)) 0
      fun k hk ↦ ?_ using 1
    · rw [scEntryCLM_apply]; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [scEntryCLM_apply]
      change ((m + 1).factorial : ℝ)⁻¹ * (A ^ (m + 1)) i j = 0
      rw [pow_succ', Matrix.mul_apply]; simp [hrow])

/-! ### Section 4.3.1: The scene group $G_{\mathrm{scene}}$ and scene Maxwell bound -/

section SceneGroupSection

/-- The homogeneous scene matrix $\begin{bmatrix} I_d & 0 \\ a^T & \lambda \end{bmatrix}$. -/
def sceneMatrix {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (Fin.lastCases lam a j)
    (fun i' ↦ Fin.lastCases 0 (fun j' ↦ if i' = j' then 1 else 0) j) i

theorem sceneMatrix_def {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) :
    sceneMatrix a lam = fun i j ↦ Fin.lastCases (Fin.lastCases lam a j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ if i' = j' then 1 else 0) j) i := by rfl

@[simp] theorem sceneMatrix_castSucc_castSucc {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) (i j : Fin d) :
    sceneMatrix a lam i.castSucc j.castSucc = if i = j then 1 else 0 := by simp [sceneMatrix_def]

@[simp] theorem sceneMatrix_castSucc_last {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) (i : Fin d) :
    sceneMatrix a lam i.castSucc (Fin.last d) = 0 := by simp [sceneMatrix_def]

@[simp] theorem sceneMatrix_last_castSucc {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) (j : Fin d) :
    sceneMatrix a lam (Fin.last d) j.castSucc = a j := by simp [sceneMatrix_def]

@[simp] theorem sceneMatrix_last_last {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) :
    sceneMatrix a lam (Fin.last d) (Fin.last d) = lam := by simp [sceneMatrix_def]

@[simp] theorem sceneMatrix_zero_one (d : ℕ) : sceneMatrix (0 : Fin d → ℝ) 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Fin.ne_of_gt (Fin.castSucc_lt_last j')]
  · simp [Fin.ne_of_lt (Fin.castSucc_lt_last i')]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

theorem sceneMatrix_mul {d : ℕ} (a₁ a₂ : Fin d → ℝ) (lam₁ lam₂ : ℝ) :
    sceneMatrix a₁ lam₁ * sceneMatrix a₂ lam₂ =
      sceneMatrix (a₁ + lam₁ • a₂) (lam₁ * lam₂) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp

/-- The scene Lie matrix $\begin{bmatrix} 0 & 0 \\ a^T & \mu \end{bmatrix}$. -/
def sceneLieMatrix {d : ℕ} (a : Fin d → ℝ) (mu : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (Fin.lastCases mu a j) (fun _ ↦ 0) i

theorem sceneLieMatrix_def {d : ℕ} (a : Fin d → ℝ) (mu : ℝ) :
    sceneLieMatrix a mu = fun i j ↦ Fin.lastCases (Fin.lastCases mu a j) (fun _ ↦ 0) i := by rfl

@[simp] theorem sceneLieMatrix_castSucc {d : ℕ} (a : Fin d → ℝ) (mu : ℝ) (i : Fin d)
    (j : Fin (d + 1)) : sceneLieMatrix a mu i.castSucc j = 0 := by simp [sceneLieMatrix_def]

@[simp] theorem sceneLieMatrix_last_castSucc {d : ℕ} (a : Fin d → ℝ) (mu : ℝ) (j : Fin d) :
    sceneLieMatrix a mu (Fin.last d) j.castSucc = a j := by simp [sceneLieMatrix_def]

@[simp] theorem sceneLieMatrix_last_last {d : ℕ} (a : Fin d → ℝ) (mu : ℝ) :
    sceneLieMatrix a mu (Fin.last d) (Fin.last d) = mu := by simp [sceneLieMatrix_def]

private theorem eq_sceneMatrix_of_top_rows {d : ℕ} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (htl : ∀ i j : Fin d, M i.castSucc j.castSucc = if i = j then 1 else 0)
    (htr : ∀ i : Fin d, M i.castSucc (Fin.last d) = 0) :
    M = sceneMatrix (fun j : Fin d ↦ M (Fin.last d) j.castSucc) (M (Fin.last d) (Fin.last d)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [htl, htr]

/-- Element of $\mathrm{GL}_{d + 1}(\mathbb{R})$ associated to $(a, \lambda) \in \mathbb{R}^d
\times \mathbb{R}^*$. -/
def sceneGL {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) : GL (Fin (d + 1)) ℝ where
  val := sceneMatrix a (lam : ℝ)
  inv := sceneMatrix (-((lam⁻¹ : ℝˣ) : ℝ) • a) ((lam⁻¹ : ℝˣ) : ℝ)
  val_inv := by
    rw [sceneMatrix_mul]
    have h1 : a + (lam : ℝ) • (-((lam⁻¹ : ℝˣ) : ℝ) • a) = 0 := by ext j; simp
    rw [h1, Units.mul_inv, sceneMatrix_zero_one]
  inv_val := by
    rw [sceneMatrix_mul]
    have h1 : -((lam⁻¹ : ℝˣ) : ℝ) • a + ((lam⁻¹ : ℝˣ) : ℝ) • a = 0 := by ext j; simp
    rw [h1, Units.inv_mul, sceneMatrix_zero_one]

@[simp] theorem sceneGL_val {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) :
    (sceneGL a lam : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = sceneMatrix a (lam : ℝ) := by rfl

theorem sceneGL_inv_val {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) :
    (((sceneGL a lam)⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      sceneMatrix (-((lam⁻¹ : ℝˣ) : ℝ) • a) ((lam⁻¹ : ℝˣ) : ℝ) := by rfl

/-- The scene subgroup $G_{\mathrm{scene}} \le \mathrm{GL}_{d + 1}(\mathbb{R})$ of matrices
$\begin{bmatrix} I_d & 0 \\ a^T & \lambda \end{bmatrix}$ with $\lambda \ne 0$. -/
def sceneSubgroup (d : ℕ) : Subgroup (GL (Fin (d + 1)) ℝ) where
  carrier :=
    { g : GL (Fin (d + 1)) ℝ |
      (∀ i j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j.castSucc =
        if i = j then 1 else 0) ∧
      (∀ i : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d) = 0) }
  one_mem' := ⟨fun i j ↦ by simp [Matrix.one_apply, Fin.castSucc_inj],
    fun i ↦ by simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    have hm₁ := eq_sceneMatrix_of_top_rows h₁.1 h₁.2
    have hm₂ := eq_sceneMatrix_of_top_rows h₂.1 h₂.2
    have hmul : ((g₁ * g₂ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        sceneMatrix ((fun j : Fin d ↦ (g₁ : Matrix _ _ ℝ) (Fin.last d) j.castSucc) +
          (g₁ : Matrix _ _ ℝ) (Fin.last d) (Fin.last d) •
            fun j : Fin d ↦ (g₂ : Matrix _ _ ℝ) (Fin.last d) j.castSucc)
          ((g₁ : Matrix _ _ ℝ) (Fin.last d) (Fin.last d) *
            (g₂ : Matrix _ _ ℝ) (Fin.last d) (Fin.last d)) := by
      conv_lhs => rw [Units.val_mul, hm₁, hm₂, sceneMatrix_mul]
    exact ⟨fun i j ↦ by rw [hmul]; simp, fun i ↦ by rw [hmul]; simp⟩
  inv_mem' {g} hg := by
    have hM := eq_sceneMatrix_of_top_rows hg.1 hg.2
    set lam : ℝ := (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d)
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hgg : (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
          ((g⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul := congrArg (fun M : Matrix _ _ ℝ ↦ M (Fin.last d) (Fin.last d)) hgg
      have hrow_inv : ∀ i : Fin d,
          ((g⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            i.castSucc (Fin.last d) = 0 := fun i ↦ by
        have h := congrArg (fun M : Matrix _ _ ℝ ↦ M i.castSucc (Fin.last d)) hgg
        rw [hM, Matrix.mul_apply, Fin.sum_univ_castSucc] at h
        simpa [Fin.ne_of_lt (Fin.castSucc_lt_last i)] using h
      rw [hM, Matrix.mul_apply, Fin.sum_univ_castSucc] at hmul
      simp [hrow_inv, lam, h0] at hmul
    let u : ℝˣ := Units.mk0 lam hlam_ne
    have hg_eq : g = sceneGL (fun j : Fin d ↦ (g : Matrix _ _ ℝ) (Fin.last d) j.castSucc) u :=
      Units.ext hM
    have hinv : ((g⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        sceneMatrix (-((u⁻¹ : ℝˣ) : ℝ) • fun j : Fin d ↦
          (g : Matrix _ _ ℝ) (Fin.last d) j.castSucc) ((u⁻¹ : ℝˣ) : ℝ) := by
      conv_lhs => rw [hg_eq]
      rfl
    exact ⟨fun i j ↦ by rw [hinv]; simp, fun i ↦ by rw [hinv]; simp⟩

theorem sceneSubgroup_def (d : ℕ) :
    (sceneSubgroup d : Set (GL (Fin (d + 1)) ℝ)) =
      { g : GL (Fin (d + 1)) ℝ |
        (∀ i j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j.castSucc =
          if i = j then 1 else 0) ∧
        (∀ i : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d) = 0) } :=
  by rfl

@[simp] theorem mem_sceneSubgroup_iff {d : ℕ} {g : GL (Fin (d + 1)) ℝ} :
    g ∈ sceneSubgroup d ↔
      (∀ i j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j.castSucc =
        if i = j then 1 else 0) ∧
      (∀ i : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d) = 0) :=
  by rfl

/-- `sceneSubgroup d` is closed in $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
theorem isClosed_sceneSubgroup (d : ℕ) :
    IsClosed (sceneSubgroup d : Set (GL (Fin (d + 1)) ℝ)) := by
  have h1 := isClosed_iInter fun i : Fin d ↦ isClosed_iInter fun j : Fin d ↦
    isClosed_eq ((scEntryCLM i.castSucc j.castSucc).continuous.comp Units.continuous_val)
      (continuous_const (y := if i = j then (1 : ℝ) else 0))
  have h2 := isClosed_iInter fun i : Fin d ↦
    isClosed_eq ((scEntryCLM i.castSucc (Fin.last d)).continuous.comp Units.continuous_val)
      (continuous_const (y := (0 : ℝ)))
  convert h1.inter h2 using 1; ext g; simp [scEntryCLM_apply]

/-- Model vector space for the embedded Lie-group structure on `SceneGroup d`. -/
@[expose] def SceneLieModel (d : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (sceneSubgroup d)).toSubmodule

noncomputable instance instNormedAddCommGroupSceneLieModel (d : ℕ) :
    NormedAddCommGroup (SceneLieModel d) :=
  inferInstanceAs (NormedAddCommGroup (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (sceneSubgroup d)).toSubmodule)

noncomputable instance instNormedSpaceSceneLieModel (d : ℕ) : NormedSpace ℝ (SceneLieModel d) :=
  inferInstanceAs (NormedSpace ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (sceneSubgroup d)).toSubmodule)

instance instFiniteDimensionalSceneLieModel (d : ℕ) : FiniteDimensional ℝ (SceneLieModel d) :=
  inferInstanceAs (FiniteDimensional ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (sceneSubgroup d)).toSubmodule)

/-- Embedded Lie-subgroup data for `sceneSubgroup d`. -/
noncomputable def sceneEmbeddedData (d : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (sceneSubgroup d) (SceneLieModel d) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (isClosed_sceneSubgroup d)

/-- The closed matrix Lie group `SceneGroup d` of scene transformations. -/
@[expose] def SceneGroup (d : ℕ) : Type := sceneSubgroup d

instance instGroupSceneGroup (d : ℕ) : Group (SceneGroup d) :=
  inferInstanceAs (Group (sceneSubgroup d))

noncomputable instance instTopologicalSpaceSceneGroup (d : ℕ) : TopologicalSpace (SceneGroup d) :=
  inferInstanceAs (TopologicalSpace (sceneSubgroup d))

instance instT2SpaceSceneGroup (d : ℕ) : T2Space (SceneGroup d) :=
  inferInstanceAs (T2Space (sceneSubgroup d))

instance instIsTopologicalGroupSceneGroup (d : ℕ) : IsTopologicalGroup (SceneGroup d) :=
  inferInstanceAs (IsTopologicalGroup (sceneSubgroup d))

noncomputable instance instChartedSpaceSceneGroup (d : ℕ) :
    ChartedSpace (SceneLieModel d) (SceneGroup d) := (sceneEmbeddedData d).chartedSpace

noncomputable instance instLieGroupSceneGroup (d : ℕ) :
    LieGroup 𝓘(ℝ, SceneLieModel d) ∞ (SceneGroup d) := (sceneEmbeddedData d).lieGroup

namespace SceneGroup

/-- Inclusion of `SceneGroup d` into $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
def toGL (d : ℕ) : SceneGroup d →* GL (Fin (d + 1)) ℝ := (sceneSubgroup d).subtype

theorem toGL_injective (d : ℕ) : Function.Injective (toGL d) := Subtype.val_injective

/-- The bottom-left row vector $a \in \mathbb{R}^d$ of a scene matrix. -/
def rowVec {d : ℕ} (g : SceneGroup d) : Fin d → ℝ :=
  fun j ↦ (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc

/-- The bottom-right nonzero scaling entry $\lambda \in \mathbb{R}^*$ of a scene matrix. -/
def scale {d : ℕ} (g : SceneGroup d) : ℝ :=
  (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d)

theorem toGL_eq_sceneMatrix {d : ℕ} (g : SceneGroup d) :
    (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = sceneMatrix (rowVec g) (scale g) :=
  eq_sceneMatrix_of_top_rows g.2.1 g.2.2

theorem scale_ne_zero {d : ℕ} (g : SceneGroup d) : scale g ≠ 0 := by
  intro h0
  have hgg : (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
      (toGL d g⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hmul := congrArg (fun M : Matrix _ _ ℝ ↦ M (Fin.last d) (Fin.last d)) hgg
  rw [toGL_eq_sceneMatrix g, toGL_eq_sceneMatrix g⁻¹, sceneMatrix_mul, sceneMatrix_last_last, h0,
    zero_mul, Matrix.one_apply_eq] at hmul
  exact zero_ne_one hmul

/-- The bottom-right entry as a unit in $\mathbb{R}^\times$. -/
noncomputable def scaleUnit {d : ℕ} (g : SceneGroup d) : ℝˣ :=
  Units.mk0 (scale g) (scale_ne_zero g)

@[simp] theorem scaleUnit_val {d : ℕ} (g : SceneGroup d) : (scaleUnit g : ℝ) = scale g := by rfl

theorem toGL_inv_eq_sceneMatrix {d : ℕ} (g : SceneGroup d) :
    (((toGL d g)⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      sceneMatrix (-(scale g)⁻¹ • rowVec g) (scale g)⁻¹ := by
  have hg : toGL d g = sceneGL (rowVec g) (scaleUnit g) := Units.ext (toGL_eq_sceneMatrix g)
  rw [hg, sceneGL_inv_val]
  simp [Units.val_inv_eq_inv_val]

/-- Construct an element of `SceneGroup d` from $a \in \mathbb{R}^d$ and
$\lambda \in \mathbb{R}^\times$. -/
def mk {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) : SceneGroup d :=
  ⟨sceneGL a lam, ⟨fun i j ↦ by simp, fun i ↦ by simp⟩⟩

@[simp] theorem rowVec_mk {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) : rowVec (mk a lam) = a := by
  ext j; exact sceneMatrix_last_castSucc a (lam : ℝ) j

@[simp] theorem scale_mk {d : ℕ} (a : Fin d → ℝ) (lam : ℝˣ) : scale (mk a lam) = (lam : ℝ) :=
  sceneMatrix_last_last a (lam : ℝ)

@[ext] theorem ext {d : ℕ} {g₁ g₂ : SceneGroup d} (ha : rowVec g₁ = rowVec g₂)
    (hl : scale g₁ = scale g₂) : g₁ = g₂ := by
  apply toGL_injective d; apply Units.ext
  rw [toGL_eq_sceneMatrix g₁, toGL_eq_sceneMatrix g₂, ha, hl]

@[simp] theorem rowVec_mul {d : ℕ} (g₁ g₂ : SceneGroup d) :
    rowVec (g₁ * g₂) = rowVec g₁ + scale g₁ • rowVec g₂ := by
  ext j
  have h : (toGL d (g₁ * g₂) : Matrix _ _ ℝ) =
      sceneMatrix (rowVec g₁ + scale g₁ • rowVec g₂) (scale g₁ * scale g₂) := by
    rw [map_mul, Units.val_mul, toGL_eq_sceneMatrix g₁, toGL_eq_sceneMatrix g₂, sceneMatrix_mul]
  simpa [rowVec] using congrArg (fun M : Matrix _ _ ℝ ↦ M (Fin.last d) j.castSucc) h

@[simp] theorem scale_mul {d : ℕ} (g₁ g₂ : SceneGroup d) :
    scale (g₁ * g₂) = scale g₁ * scale g₂ := by
  have h : (toGL d (g₁ * g₂) : Matrix _ _ ℝ) =
      sceneMatrix (rowVec g₁ + scale g₁ • rowVec g₂) (scale g₁ * scale g₂) := by
    rw [map_mul, Units.val_mul, toGL_eq_sceneMatrix g₁, toGL_eq_sceneMatrix g₂, sceneMatrix_mul]
  simpa [scale] using congrArg (fun M : Matrix _ _ ℝ ↦ M (Fin.last d) (Fin.last d)) h

theorem continuous_rowVec (d : ℕ) : Continuous (rowVec (d := d)) :=
  continuous_pi fun j ↦ (scEntryCLM (Fin.last d) j.castSucc).continuous.comp
    (Units.continuous_val.comp continuous_subtype_val)

theorem continuous_scale (d : ℕ) : Continuous (scale (d := d)) :=
  (scEntryCLM (Fin.last d) (Fin.last d)).continuous.comp
    (Units.continuous_val.comp continuous_subtype_val)

/-- Continuity of `SceneGroup.mk` in terms of its coordinate functions. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a : X → Fin d → ℝ} {lam : X → ℝˣ}
    (ha : Continuous a) (hlam : Continuous fun x ↦ (lam x : ℝ)) :
    Continuous fun x ↦ mk (a x) (lam x) := by
  refine Continuous.subtype_mk ?_ _; rw [Units.continuous_iff]
  have hmat : ∀ (f₁ : X → Fin d → ℝ) (f₂ : X → ℝ),
      Continuous f₁ → Continuous f₂ → Continuous fun x ↦ sceneMatrix (f₁ x) (f₂ x) := by
    intro f₁ f₂ hf₁ hf₂; rw [Matrix.linftyOpTopologicalSpace_eq]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [sceneMatrix_last_last]; exact hf₂
    · simp only [sceneMatrix_last_castSucc]; exact (continuous_apply j').comp hf₁
    · simp only [sceneMatrix_castSucc_last]; exact continuous_const
    · simp only [sceneMatrix_castSucc_castSucc]; exact continuous_const
  have hinv : Continuous fun x ↦ ((lam x)⁻¹ : ℝˣ).val := by
    have heq : (fun x ↦ ((lam x)⁻¹ : ℝˣ).val) = fun x ↦ (lam x : ℝ)⁻¹ :=
      funext fun x ↦ Units.val_inv_eq_inv_val (lam x)
    rw [heq]; exact hlam.inv₀ fun x ↦ (lam x).ne_zero
  exact ⟨hmat a (fun x ↦ (lam x : ℝ)) ha hlam,
    hmat (fun x ↦ -((lam x)⁻¹ : ℝˣ).val • a x) (fun x ↦ ((lam x)⁻¹ : ℝˣ).val)
      (hinv.neg.smul ha) hinv⟩

/-- Canonical homomorphism `SceneGroup d →* PGL(Fin (d + 1), ℝ)`. -/
def toPGL (d : ℕ) : SceneGroup d →* PGL(Fin (d + 1), ℝ) :=
  Matrix.ProjGenLinGroup.mk.comp (toGL d)

theorem toPGL_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (toPGL d) := by
  intro g₁ g₂ h
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h00 := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      M (⟨0, hd⟩ : Fin d).castSucc (⟨0, hd⟩ : Fin d).castSucc) (congrArg Units.val hu)
  rw [Units.val_mul, toGL_eq_sceneMatrix g₁, toGL_eq_sceneMatrix g₂,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal] at h00
  simp only [sceneMatrix_castSucc_castSucc, ↓reduceIte, one_mul] at h00
  rw [show u = 1 from Units.ext h00, map_one, mul_one] at hu
  exact toGL_injective d hu

end SceneGroup

/-- Characterization of the Lie algebra of `sceneSubgroup d`: a matrix $A$ lies in it iff its top
$d$ rows vanish. -/
theorem mem_lieSubalgebraOfSubgroup_sceneSubgroup_iff {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
          (sceneSubgroup d) ↔
      ∀ (i : Fin d) (j : Fin (d + 1)), A i.castSucc j = 0 := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff (isClosed_sceneSubgroup d)]
  constructor
  · intro hexp i j
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i.castSucc j)
        (A i.castSucc j) 0 := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      simpa only [Function.comp_def, scEntryCLM_apply] using
        (scEntryCLM i.castSucc j).hasFDerivAt.comp_hasDerivAt 0 h1
    have hconst : (fun t : ℝ ↦ NormedSpace.exp (t • A) i.castSucc j) =
        fun _ ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j := by
      funext t
      have ht := mem_sceneSubgroup_iff.mp (hexp t)
      rw [TauCeti.expUnit_coe] at ht
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [ht.2 i, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
      · simp [ht.1 i j', Matrix.one_apply, Fin.castSucc_inj]
    exact hd1.unique (hconst.symm ▸ hasDerivAt_const 0 _)
  · intro htop t
    rw [mem_sceneSubgroup_iff, TauCeti.expUnit_coe]
    have ht_row : ∀ (i : Fin d) (j : Fin (d + 1)), (t • A) i.castSucc j = 0 := fun i j ↦ by
      simp [htop i j]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [exp_entry_eq_one_of_row_zero (ht_row i) j.castSucc]
      simp [Matrix.one_apply, Fin.castSucc_inj]
    · rw [exp_entry_eq_one_of_row_zero (ht_row i) (Fin.last d)]
      simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]

private noncomputable def sceneAmbientLieEquiv (d : ℕ) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
      (sceneSubgroup d)).toSubmodule ≃ₗ[ℝ] (Fin d → ℝ) × ℝ where
  toFun X :=
    let A := unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1
    (fun j ↦ A (Fin.last d) j.castSucc, A (Fin.last d) (Fin.last d))
  map_add' _ _ := Prod.ext (funext fun _ ↦ by simp [map_add]; rfl) (by simp [map_add]; rfl)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by simp [map_smul]; rfl) (by simp [map_smul]; rfl)
  invFun p :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm
        (sceneLieMatrix p.1 p.2),
      (mem_lieSubalgebraOfSubgroup_sceneSubgroup_iff _).mpr fun i j ↦ by simp⟩
  left_inv X := by
    apply Subtype.ext
    apply (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).injective
    change unitsLieAlgebraEquiv
      ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm _) = _
    rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    have htop := (mem_lieSubalgebraOfSubgroup_sceneSubgroup_iff
      (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) X.1)).mp
        (by rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]; exact X.2)
    ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (by simp) (fun j' ↦ by simp) j
    · simp [htop i' j]
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · change unitsLieAlgebraEquiv
        ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm
          (sceneLieMatrix p.1 p.2)) (Fin.last d) j.castSucc = p.1 j
      rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        sceneLieMatrix_last_castSucc]
    · change unitsLieAlgebraEquiv
        ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).symm
          (sceneLieMatrix p.1 p.2)) (Fin.last d) (Fin.last d) = p.2
      rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        sceneLieMatrix_last_last]

/-- Linear equivalence identifying the Lie algebra of `SceneGroup d` with $\mathbb{R}^d \times
\mathbb{R}$. -/
noncomputable def sceneLieEquiv (d : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ≃ₗ[ℝ] (Fin d → ℝ) × ℝ :=
  (sceneEmbeddedData d).lieEquivLieSubalgebraOfSubgroup.toLinearEquiv.trans
    (sceneAmbientLieEquiv d)

/-- The scene group has dimension $d + 1$. -/
theorem finrank_sceneLieAlgebra (d : ℕ) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d)) = d + 1 := by
  rw [(sceneLieEquiv d).finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self]

private theorem scene_coe_lieExp_smul {d : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d)) (t : ℝ) :
    (SceneGroup.toGL d (lieExp (I := 𝓘(ℝ, SceneLieModel d)) (t • X)) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      NormedSpace.exp (t • sceneLieMatrix (sceneLieEquiv d X).1 (sceneLieEquiv d X).2) := by
  have hcoe := (sceneEmbeddedData d).coe_lieExp_smul X t
  rw [EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
  have hmat : unitsLieAlgebraEquiv ((sceneEmbeddedData d).lieMapSubtypeVal X) =
      sceneLieMatrix (sceneLieEquiv d X).1 (sceneLieEquiv d X).2 := by
    let Y := (sceneEmbeddedData d).lieEquivLieSubalgebraOfSubgroup X
    rw [← (sceneEmbeddedData d).lieEquivLieSubalgebraOfSubgroup_apply X]
    have htop := (mem_lieSubalgebraOfSubgroup_sceneSubgroup_iff
      (unitsLieAlgebraEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) Y.1)).mp
        (by rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]; exact Y.2)
    ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases
        (by rw [sceneLieMatrix_last_last]; rfl)
        (fun j' ↦ by rw [sceneLieMatrix_last_castSucc]; rfl) j
    · rw [htop i' j]; simp
  rwa [hmat] at hcoe

private theorem pow_sceneLieMatrix_last_dot_add {d : ℕ} (a : Fin d → ℝ) (mu : ℝ)
    (x : Fin d → ℝ) (xd : ℝ) (h0 : a ⬝ᵥ x + mu * xd = 0) :
    ∀ k : ℕ, 1 ≤ k → (sceneLieMatrix a mu ^ k *ᵥ Fin.snoc x xd) = 0 := by
  have h1 : sceneLieMatrix a mu *ᵥ Fin.snoc x xd = 0 := by
    ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, sceneLieMatrix_last_castSucc, sceneLieMatrix_last_last, Pi.zero_apply]
      exact h0
    · simp [Matrix.mulVec, dotProduct]
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, pow_one, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

private theorem exp_sceneLieMatrix_mulVec_of_eq_zero {d : ℕ} (a : Fin d → ℝ) (mu : ℝ)
    (x : Fin d → ℝ) (xd : ℝ) (h0 : a ⬝ᵥ x + mu * xd = 0) :
    NormedSpace.exp (sceneLieMatrix a mu) *ᵥ Fin.snoc x xd = Fin.snoc x xd := by
  have hL := (scMulVecCLM (Fin.snoc x xd)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (sceneLieMatrix a mu))
  rw [scMulVecCLM_apply] at hL
  refine hL.unique (by
    convert hasSum_single (f := fun k : ℕ ↦ scMulVecCLM (Fin.snoc x xd)
      ((k.factorial : ℝ)⁻¹ • sceneLieMatrix a mu ^ k)) 0 fun k hk ↦ ?_ using 1
    · rw [scMulVecCLM_apply]; simp
    · rw [scMulVecCLM_apply, Matrix.smul_mulVec,
        pow_sceneLieMatrix_last_dot_add a mu x xd h0 k (Nat.pos_of_ne_zero hk), smul_zero])

/-- The projection center $Z = [0 : \dots : 0 : 1] \in \mathbb{R}P^d$. -/
noncomputable def sceneCenter (d : ℕ) : ℙ ℝ (Fin (d + 1) → ℝ) :=
  Projectivization.mk ℝ (Pi.single (Fin.last d) (1 : ℝ)) (by
    intro h; have h1 := congrFun h (Fin.last d); simp at h1)

theorem sceneCenter_def (d : ℕ) :
    sceneCenter d = Projectivization.mk ℝ (Pi.single (Fin.last d) (1 : ℝ)) (by
      intro h; have h1 := congrFun h (Fin.last d); simp at h1) := by rfl

private theorem init_ne_zero_of_ne_sceneCenter {d : ℕ} {v : Fin (d + 1) → ℝ} (hv : v ≠ 0)
    (hZ : Projectivization.mk ℝ v hv ≠ sceneCenter d) : (fun i : Fin d ↦ v i.castSucc) ≠ 0 := by
  intro h0; apply hZ; rw [sceneCenter_def, Projectivization.mk_eq_mk_iff']
  refine ⟨v (Fin.last d), ?_⟩; ext i
  refine Fin.lastCases (by simp) (fun i' ↦ ?_) i
  have hi := congrFun h0 i'; simp [Fin.ne_of_lt (Fin.castSucc_lt_last i'), hi]

/-- The central projection $\pi \colon \mathbb{R}P^d \setminus \{Z\} \to \mathbb{R}P^{d - 1}$,
$[x_0 : \dots : x_d] \mapsto [x_0 : \dots : x_{d - 1}]$. -/
noncomputable def sceneProj (d : ℕ) (p : { p : ℙ ℝ (Fin (d + 1) → ℝ) // p ≠ sceneCenter d }) :
    ℙ ℝ (Fin d → ℝ) :=
  Projectivization.mk ℝ (fun i : Fin d ↦ p.1.rep i.castSucc)
    (init_ne_zero_of_ne_sceneCenter p.1.rep_ne_zero (by simpa using p.2))

/-- The stabilizer $\mathrm{Stab}_{G_{\mathrm{scene}}}(p)$ of a point $p \in \mathbb{R}P^d$. -/
def scenePointStab {d : ℕ} (p : ℙ ℝ (Fin (d + 1) → ℝ)) : Subgroup (SceneGroup d) where
  carrier := { g : SceneGroup d |
    p.submodule.map (Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) =
      p.submodule }
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change p.submodule.map (Matrix.toLin' ((SceneGroup.toGL d (g₁ * g₂) : GL (Fin (d + 1)) ℝ) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) = p.submodule
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp, h₂, h₁]
  inv_mem' {g} hg := by
    change p.submodule.map (Matrix.toLin' ((SceneGroup.toGL d g⁻¹ : GL (Fin (d + 1)) ℝ) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) = p.submodule
    conv_lhs => rw [← hg]
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, Matrix.toLin'_one, Submodule.map_id]

/-- Appending a coordinate to a nonzero vector yields a nonzero vector. -/
theorem fin_snoc_ne_zero_of_left {d : ℕ} {x : Fin d → ℝ} {xd : ℝ} (hx : x ≠ 0) :
    (Fin.snoc x xd : Fin (d + 1) → ℝ) ≠ 0 :=
  fun h ↦ hx (funext fun i ↦ by simpa using congrFun h i.castSucc)

/-- Explicit coordinate equation for `scenePointStab` at a point
$p = [x_0 : \dots : x_{d - 1} : x_d] \ne Z$: $a \cdot x + (\lambda - 1) x_d = 0$. -/
theorem mem_scenePointStab_mk_snoc_iff {d : ℕ} {x : Fin d → ℝ} {xd : ℝ} (hx : x ≠ 0)
    (g : SceneGroup d) :
    g ∈ scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd) (fin_snoc_ne_zero_of_left hx)) ↔
      SceneGroup.rowVec g ⬝ᵥ x + (SceneGroup.scale g - 1) * xd = 0 := by
  change (ℝ ∙ Fin.snoc x xd).map
      (Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) =
      ℝ ∙ Fin.snoc x xd ↔ _
  rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_span_singleton]
  have hmul : Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (Fin.snoc x xd) =
      Fin.snoc x (SceneGroup.rowVec g ⬝ᵥ x + SceneGroup.scale g * xd) := by
    rw [Matrix.toLin'_apply, SceneGroup.toGL_eq_sceneMatrix g]; ext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  rw [hmul]
  constructor
  · rintro ⟨u, hu⟩
    have hu1 : (u : ℝ) = 1 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x i₀ ≠ 0 := Function.ne_iff.mp hx
      have hi := congrFun hu i₀.castSucc
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc] at hi
      exact mul_right_cancel₀ hi₀ (by linarith)
    have hlast := congrFun hu (Fin.last d)
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, hu1, one_mul] at hlast
    linarith
  · intro heq; refine ⟨1, ?_⟩; ext i
    refine Fin.lastCases (by simp only [one_smul, Fin.snoc_last]; linarith) (fun _ ↦ by simp) i

/-- `scenePointStab` is closed for every $p \ne Z$. -/
theorem isClosed_scenePointStab_snoc {d : ℕ} {x : Fin d → ℝ} {xd : ℝ} (hx : x ≠ 0) :
    IsClosed (scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd)
      (fin_snoc_ne_zero_of_left hx)) : Set (SceneGroup d)) := by
  have hset : (scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd)
        (fin_snoc_ne_zero_of_left hx)) : Set (SceneGroup d)) =
      { g : SceneGroup d | SceneGroup.rowVec g ⬝ᵥ x + (SceneGroup.scale g - 1) * xd = 0 } := by
    ext g; exact mem_scenePointStab_mk_snoc_iff hx g
  rw [hset]
  have hdot : Continuous (fun g : SceneGroup d ↦ SceneGroup.rowVec g ⬝ᵥ x) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (SceneGroup.continuous_rowVec d)).mul continuous_const
  exact isClosed_eq
    (hdot.add (((SceneGroup.continuous_scale d).sub continuous_const).mul continuous_const))
    continuous_const

/-- Lie algebra characterization of `scenePointStab` at $[x : x_d] \ne Z$:
$(a, \mu)$ satisfies $a \cdot x + \mu x_d = 0$. -/
theorem mem_lieSubalgebra_scenePointStab_snoc_iff {d : ℕ} {x : Fin d → ℝ} {xd : ℝ} (hx : x ≠ 0)
    (X : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d))
        (scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd) (fin_snoc_ne_zero_of_left hx))) ↔
      (sceneLieEquiv d X).1 ⬝ᵥ x + (sceneLieEquiv d X).2 * xd = 0 := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_scenePointStab_snoc hx)]
  set a : Fin d → ℝ := (sceneLieEquiv d X).1; set mu : ℝ := (sceneLieEquiv d X).2
  constructor
  · intro hexp
    have hconst : (fun t : ℝ ↦
        (NormedSpace.exp (t • sceneLieMatrix a mu) *ᵥ Fin.snoc x xd) (Fin.last d)) =
        fun _ ↦ xd := by
      funext t
      have ht := (mem_scenePointStab_mk_snoc_iff hx _).mp (hexp t)
      rw [← scene_coe_lieExp_smul X t, SceneGroup.toGL_eq_sceneMatrix]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, sceneMatrix_last_castSucc, sceneMatrix_last_last]
      change SceneGroup.rowVec _ ⬝ᵥ x + SceneGroup.scale _ * xd = xd; linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦
        (NormedSpace.exp (t • sceneLieMatrix a mu) *ᵥ Fin.snoc x xd) (Fin.last d))
        ((sceneLieMatrix a mu *ᵥ Fin.snoc x xd) (Fin.last d)) 0 := by
      let evLast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last d)
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (sceneLieMatrix a mu) 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, scMulVecCLM_apply, evLast] using
        (evLast.comp (scMulVecCLM (Fin.snoc x xd))).hasFDerivAt.comp_hasDerivAt 0 h1
    have h0 := hd1.unique (hconst.symm ▸ hasDerivAt_const 0 xd)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] using h0
  · intro h0 t
    rw [mem_scenePointStab_mk_snoc_iff hx]
    have hsmul : t • sceneLieMatrix a mu = sceneLieMatrix (t • a) (t * mu) := by
      ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
    have hfix := exp_sceneLieMatrix_mulVec_of_eq_zero (t • a) (t * mu) x xd (by
      rw [smul_dotProduct, smul_eq_mul, mul_assoc, ← mul_add, h0, mul_zero])
    rw [← hsmul, ← scene_coe_lieExp_smul X t, SceneGroup.toGL_eq_sceneMatrix] at hfix
    have hlast := congrFun hfix (Fin.last d)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, sceneMatrix_last_castSucc, sceneMatrix_last_last] at hlast
    change SceneGroup.rowVec _ ⬝ᵥ x + (SceneGroup.scale _ - 1) * xd = 0
    change SceneGroup.rowVec _ ⬝ᵥ x + SceneGroup.scale _ * xd = xd at hlast; linarith

/-- The stabilizer of a point $p \ne Z$ in `SceneGroup d` has Lie algebra codimension $1$. -/
theorem finrank_quot_lieSubalgebra_scenePointStab_snoc {d : ℕ} {x : Fin d → ℝ} {xd : ℝ}
    (hx : x ≠ 0) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d))
        (scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd)
          (fin_snoc_ne_zero_of_left hx)))).toSubmodule) = 1 := by
  let f : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (sceneLieEquiv d X).1 ⬝ᵥ x + (sceneLieEquiv d X).2 * xd
      map_add' := fun X Y ↦ by simp [map_add, add_dotProduct]; ring
      map_smul' := fun c X ↦ by simp [map_smul, smul_dotProduct]; ring }
  have hker : LinearMap.ker f =
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d))
        (scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd)
          (fin_snoc_ne_zero_of_left hx)))).toSubmodule := by
    ext X; exact (mem_lieSubalgebra_scenePointStab_snoc_iff hx X).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x i₀ ≠ 0 := Function.ne_iff.mp hx
  have hsurj : Function.Surjective f := fun r ↦
    ⟨(sceneLieEquiv d).symm (Pi.single i₀ (r / x i₀), 0), by
      simp [f, dotProduct, Pi.single_apply, div_mul_cancel₀ _ hi₀]⟩
  rw [← hker, (f.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]

/-- The non-vertical hyperplane
$H_\beta = \{(x, x_d) \in \mathbb{R}^{d + 1} \mid x_d = \beta \cdot x\}$ in
$\mathbb{R}^{d + 1}$ not containing $Z = [0 : \dots : 0 : 1]$. -/
def sceneHyperplane {d : ℕ} (β : Fin d → ℝ) : Submodule ℝ (Fin (d + 1) → ℝ) where
  carrier := { v : Fin (d + 1) → ℝ | v (Fin.last d) = β ⬝ᵥ (fun i : Fin d ↦ v i.castSucc) }
  add_mem' {v w} hv hw := by
    change v (Fin.last d) + w (Fin.last d) = β ⬝ᵥ _; rw [hv, hw, ← dotProduct_add]; rfl
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change c * v (Fin.last d) = β ⬝ᵥ _; rw [hv, ← smul_eq_mul, ← dotProduct_smul]; rfl

@[simp] theorem mem_sceneHyperplane_iff {d : ℕ} {β : Fin d → ℝ} {v : Fin (d + 1) → ℝ} :
    v ∈ sceneHyperplane β ↔ v (Fin.last d) = β ⬝ᵥ (fun i : Fin d ↦ v i.castSucc) := by rfl

/-- The stabilizer $\mathrm{Stab}_{G_{\mathrm{scene}}}(H_\beta)$ of the non-vertical hyperplane
$H_\beta$. -/
def sceneHyperplaneStab {d : ℕ} (β : Fin d → ℝ) : Subgroup (SceneGroup d) where
  carrier := { g : SceneGroup d |
    (sceneHyperplane β).map
        (Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) =
      sceneHyperplane β }
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (sceneHyperplane β).map (Matrix.toLin' ((SceneGroup.toGL d (g₁ * g₂) :
      GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) = sceneHyperplane β
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp, h₂, h₁]
  inv_mem' {g} hg := by
    change (sceneHyperplane β).map (Matrix.toLin' ((SceneGroup.toGL d g⁻¹ :
      GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) = sceneHyperplane β
    conv_lhs => rw [← hg]
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, Matrix.toLin'_one, Submodule.map_id]

/-- Explicit coordinate characterization of `sceneHyperplaneStab β`:
$M(a, \lambda)$ stabilizes $H_\beta$ iff $a = (1 - \lambda)\beta$. -/
theorem mem_sceneHyperplaneStab_iff {d : ℕ} (β : Fin d → ℝ) (g : SceneGroup d) :
    g ∈ sceneHyperplaneStab β ↔ SceneGroup.rowVec g = (1 - SceneGroup.scale g) • β := by
  have hle_iff : g ∈ sceneHyperplaneStab β ↔
      ∀ v ∈ sceneHyperplane β,
        (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *ᵥ v ∈
          sceneHyperplane β := by
    change (sceneHyperplane β).map (Matrix.toLin' _) = sceneHyperplane β ↔ _
    refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
    · have hmem : Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) v ∈
          sceneHyperplane β := h ▸ Submodule.mem_map_of_mem hv
      simpa [Matrix.toLin'_apply] using hmem
    have hle : (sceneHyperplane β).map
        (Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) ≤
        sceneHyperplane β := by rintro _ ⟨v, hv, rfl⟩; simpa [Matrix.toLin'_apply] using h v hv
    let eg : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
      { Matrix.toLin' (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) with
        invFun := Matrix.toLin' ((SceneGroup.toGL d g⁻¹ : GL (Fin (d + 1)) ℝ) :
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        left_inv := fun v ↦ by
          change Matrix.toLin' ((SceneGroup.toGL d g⁻¹ : GL (Fin (d + 1)) ℝ) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Matrix.toLin' ((SceneGroup.toGL d g : GL (Fin (d + 1)) ℝ) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) v) = v
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul, ← map_mul,
            inv_mul_cancel, map_one, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]
        right_inv := fun v ↦ by
          change Matrix.toLin' ((SceneGroup.toGL d g : GL (Fin (d + 1)) ℝ) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Matrix.toLin' ((SceneGroup.toGL d g⁻¹ : GL (Fin (d + 1)) ℝ) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) v) = v
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul, ← map_mul,
            mul_inv_cancel, map_one, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply] }
    exact Submodule.eq_of_le_of_finrank_eq hle (eg.submoduleMap (sceneHyperplane β)).finrank_eq.symm
  rw [hle_iff]
  constructor
  · intro h; ext j
    let v : Fin (d + 1) → ℝ := Fin.snoc (Pi.single j (1 : ℝ)) (β j)
    have hv : v ∈ sceneHyperplane β := by
      rw [mem_sceneHyperplane_iff]; simp [v, dotProduct, Pi.single_apply]
    have hgv := h v hv
    rw [mem_sceneHyperplane_iff, SceneGroup.toGL_eq_sceneMatrix g] at hgv
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, sceneMatrix_last_castSucc,
      sceneMatrix_last_last, sceneMatrix_castSucc_castSucc, sceneMatrix_castSucc_last,
      mul_ite, mul_one, mul_zero, zero_mul, add_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, v, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_apply] at hgv
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  · intro ha v hv
    rw [mem_sceneHyperplane_iff] at hv ⊢; rw [SceneGroup.toGL_eq_sceneMatrix g]
    have hcast : (fun i : Fin d ↦ (sceneMatrix (SceneGroup.rowVec g) (SceneGroup.scale g) *ᵥ v)
        i.castSucc) = fun i : Fin d ↦ v i.castSucc := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    rw [hcast]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, sceneMatrix_last_castSucc,
      sceneMatrix_last_last, ha, Pi.smul_apply, smul_eq_mul]
    have hdot : (∑ x : Fin d, (1 - SceneGroup.scale g) * β x * v x.castSucc) =
        (1 - SceneGroup.scale g) * (β ⬝ᵥ fun i : Fin d ↦ v i.castSucc) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, hv, dotProduct]; ring

/-- `sceneHyperplaneStab β` is closed in `SceneGroup d`. -/
theorem isClosed_sceneHyperplaneStab {d : ℕ} (β : Fin d → ℝ) :
    IsClosed (sceneHyperplaneStab β : Set (SceneGroup d)) := by
  have hset : (sceneHyperplaneStab β : Set (SceneGroup d)) =
      { g : SceneGroup d | SceneGroup.rowVec g = (1 - SceneGroup.scale g) • β } := by
    ext g; exact mem_sceneHyperplaneStab_iff β g
  rw [hset]
  exact isClosed_eq (SceneGroup.continuous_rowVec d)
    ((continuous_const.sub (SceneGroup.continuous_scale d)).smul continuous_const)

/-- Whenever $p = [x : \beta \cdot x] \in H_\beta$ ($x \ne 0$),
$\mathrm{Stab}_{G_{\mathrm{scene}}}(H_\beta) \le \mathrm{Stab}_{G_{\mathrm{scene}}}(p)$. -/
theorem sceneHyperplaneStab_le_scenePointStab_snoc {d : ℕ} {β x : Fin d → ℝ} {xd : ℝ}
    (hx : x ≠ 0) (hinc : xd = β ⬝ᵥ x) :
    sceneHyperplaneStab β ≤
      scenePointStab (Projectivization.mk ℝ (Fin.snoc x xd) (fin_snoc_ne_zero_of_left hx)) := by
  intro g hg
  rw [mem_sceneHyperplaneStab_iff] at hg
  rw [mem_scenePointStab_mk_snoc_iff hx, hg, smul_dotProduct, smul_eq_mul, hinc]; ring

/-- Lie algebra characterization of `sceneHyperplaneStab β`: $(a, \mu)$ satisfies
$a = -\mu \beta$. -/
theorem mem_lieSubalgebra_sceneHyperplaneStab_iff {d : ℕ} (β : Fin d → ℝ)
    (X : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d)) (sceneHyperplaneStab β) ↔
      (sceneLieEquiv d X).1 = -(sceneLieEquiv d X).2 • β := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_sceneHyperplaneStab β)]
  set a : Fin d → ℝ := (sceneLieEquiv d X).1; set mu : ℝ := (sceneLieEquiv d X).2
  constructor
  · intro hexp; ext j
    have hconst : (fun t : ℝ ↦
        (NormedSpace.exp (t • sceneLieMatrix a mu) *ᵥ Fin.snoc (Pi.single j 1) (β j))
          (Fin.last d)) = fun _ ↦ β j := by
      funext t
      have ht := (mem_sceneHyperplaneStab_iff β _).mp (hexp t)
      rw [← scene_coe_lieExp_smul X t, SceneGroup.toGL_eq_sceneMatrix]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, sceneMatrix_last_castSucc, sceneMatrix_last_last, ht,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hd1 : HasDerivAt (fun t : ℝ ↦
        (NormedSpace.exp (t • sceneLieMatrix a mu) *ᵥ Fin.snoc (Pi.single j 1) (β j))
          (Fin.last d))
        ((sceneLieMatrix a mu *ᵥ Fin.snoc (Pi.single j 1) (β j)) (Fin.last d)) 0 := by
      let evLast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last d)
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (sceneLieMatrix a mu) 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, scMulVecCLM_apply, evLast] using
        (evLast.comp (scMulVecCLM (Fin.snoc (Pi.single j 1) (β j)))).hasFDerivAt.comp_hasDerivAt
          0 h1
    have h0 := hd1.unique (hconst.symm ▸ hasDerivAt_const 0 (β j))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      sceneLieMatrix_last_castSucc, sceneLieMatrix_last_last, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul]; linarith
  · intro ha t; rw [mem_sceneHyperplaneStab_iff]; ext j
    have hsmul : t • sceneLieMatrix a mu = sceneLieMatrix (t • a) (t * mu) := by
      ext i k; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
    have h0 : (t • a) ⬝ᵥ Pi.single j (1 : ℝ) + (t * mu) * β j = 0 := by
      rw [ha]; simp [dotProduct, Pi.single_apply]; ring
    have hfix := exp_sceneLieMatrix_mulVec_of_eq_zero (t • a) (t * mu) (Pi.single j 1) (β j) h0
    rw [← hsmul, ← scene_coe_lieExp_smul X t, SceneGroup.toGL_eq_sceneMatrix] at hfix
    have hlast := congrFun hfix (Fin.last d)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, sceneMatrix_last_castSucc, sceneMatrix_last_last, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlast
    simp only [Pi.smul_apply, smul_eq_mul]; linarith

/-- The stabilizer of a non-vertical hyperplane $H_\beta$ in `SceneGroup d` has Lie algebra
codimension $d$ (dimension $1$). -/
theorem finrank_quot_lieSubalgebra_sceneHyperplaneStab {d : ℕ} (β : Fin d → ℝ) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d))
        (sceneHyperplaneStab β)).toSubmodule) = d := by
  let f : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun X ↦ (sceneLieEquiv d X).1 + (sceneLieEquiv d X).2 • β
      map_add' := fun X Y ↦ by ext i; simp [map_add]; ring
      map_smul' := fun c X ↦ by ext i; simp [map_smul]; ring }
  have hker : LinearMap.ker f =
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d))
        (sceneHyperplaneStab β)).toSubmodule := by
    ext X
    rw [LinearMap.mem_ker, LieSubalgebra.mem_toSubmodule,
      mem_lieSubalgebra_sceneHyperplaneStab_iff β X]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul]; linarith
    · have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at hi
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]; linarith
  have hsurj : Function.Surjective f := fun v ↦ ⟨(sceneLieEquiv d).symm (v, 0), by simp [f]⟩
  rw [← hker, (f.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Graph-of-groups realisation $\rho_s(\Gamma)$ in `SceneGroup d` for a scene with vertex points
$s(v) = [x_v : t_v] \ne Z$ and non-vertical hyperplanes $H_{\beta_e}$. -/
noncomputable def sceneRealisation {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ) :
    Realisation Γ (SceneGroup d) where
  subgroup
    | Sum.inl v =>
        scenePointStab (Projectivization.mk ℝ (Fin.snoc (x v) (t v))
          (fin_snoc_ne_zero_of_left (hx v)))
    | Sum.inr e => sceneHyperplaneStab (β e)

theorem sceneRealisation_def {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ) :
    sceneRealisation Γ x t hx β =
      ⟨fun
        | Sum.inl v =>
            scenePointStab (Projectivization.mk ℝ (Fin.snoc (x v) (t v))
              (fin_snoc_ne_zero_of_left (hx v)))
        | Sum.inr e => sceneHyperplaneStab (β e)⟩ := by rfl

@[simp] theorem sceneRealisation_subgroup_inl {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ) (v : V) :
    (sceneRealisation Γ x t hx β).subgroup (Sum.inl v) =
      scenePointStab (Projectivization.mk ℝ (Fin.snoc (x v) (t v))
        (fin_snoc_ne_zero_of_left (hx v))) := by rfl

@[simp] theorem sceneRealisation_subgroup_inr {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ) (e : E) :
    (sceneRealisation Γ x t hx β).subgroup (Sum.inr e) = sceneHyperplaneStab (β e) := by rfl

/-- Every scene realisation is a Lie graph-of-groups realisation in `SceneGroup d`. -/
theorem isLieRealisation_sceneRealisation {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ) :
    IsLieRealisation (sceneRealisation Γ x t hx β) := by
  rw [isLieRealisation_iff]; intro z
  cases z with
  | inl v => exact isClosed_scenePointStab_snoc (hx v)
  | inr e => exact isClosed_sceneHyperplaneStab (β e)

/-- Maxwell-type lower bound for scenes over a picture:
$|V| + d|E| - |I| \le \dim(\pi(A))$. -/
theorem scene_maxwell_bound {V E : Type*} [Fintype V] [Fintype E] {d : ℕ}
    (Γ : IncidenceHypergraph V E) [Fintype (Incidence Γ)]
    (x : V → Fin d → ℝ) (t : V → ℝ) (hx : ∀ v : V, x v ≠ 0) (β : E → Fin d → ℝ)
    (hinc : ∀ (v : V) (e : E), Γ.inc v e → t v = β e ⬝ᵥ x v) :
    (Fintype.card V : ℤ) + (d : ℤ) * (Fintype.card E : ℤ) - (Fintype.card (Incidence Γ) : ℤ) ≤
      Module.finrank ℝ
        (lieInfMotionSpace 𝓘(ℝ, SceneLieModel d) (sceneRealisation Γ x t hx β)) := by
  have h := maxwellincLie_const_codim (I := 𝓘(ℝ, SceneLieModel d))
    (sceneRealisation Γ x t hx β) (k₁ := 1) (k₂ := (d : ℤ)) (lam := 1)
    (fun v ↦ by
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
      exact_mod_cast finrank_quot_lieSubalgebra_scenePointStab_snoc (hx v))
    (fun e ↦ by
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
      exact_mod_cast finrank_quot_lieSubalgebra_sceneHyperplaneStab (β e))
    (fun i ↦ by
      have hle := sceneHyperplaneStab_le_scenePointStab_snoc (hx i.vertex)
        (hinc i.vertex i.edge i.inc_mem)
      have hinf : (sceneRealisation Γ x t hx β).subgroupAt (Sum.inr i) =
          sceneHyperplaneStab (β i.edge) := by
        rw [Realisation.subgroupAt_inr]
        exact inf_eq_right.mpr hle
      have hq : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ⧸
          lieSubalgebraAt 𝓘(ℝ, SceneLieModel d) (sceneRealisation Γ x t hx β) (Sum.inr i)) = d := by
        rw [lieSubalgebraAt_apply, hinf]
        exact finrank_quot_lieSubalgebra_sceneHyperplaneStab (β i.edge)
      have hz : (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ⧸
          lieSubalgebraAt 𝓘(ℝ, SceneLieModel d) (sceneRealisation Γ x t hx β) (Sum.inr i)) : ℤ) =
          (d : ℤ) := by exact_mod_cast hq
      linarith)
  simpa only [one_mul] using h

end SceneGroupSection

end Papers.arxiv_2305_07588
