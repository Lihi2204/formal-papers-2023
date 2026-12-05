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
public import Papers.arxiv_2305_07588.Groupoid
public import Papers.arxiv_2305_07588.LieRigidity
public import Papers.arxiv_2305_07588.SceneGroup
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Redrawings and Crapo–Whiteley Scene Duality

Formalizes Sections 4.3.2–4.3.3 (`sec:parallel_redrawings_and_scenes`, L1308–1405) of Vermant and
Stokes (`arXiv:2305.07588v1`).

## Main declarations

* `dilationMatrix`, `dilationGL`, `dilationSubgroup`, `isClosed_dilationSubgroup`,
  `DilationLieModel`, `dilationEmbeddedData`, `DilationGroup`: the closed matrix Lie group
  $D \le \mathrm{GL}_{d + 1}(\mathbb{R})$ of dilations and translations
  $\begin{bmatrix} \lambda I_d & b \\ 0 & 1 \end{bmatrix}$ ($\lambda \ne 0$).
* `dilationPointStab`, `dilationHyperplaneStab`, `finrank_dilationLieAlgebra`,
  `finrank_quot_lieSubalgebra_dilationPointStab`,
  `finrank_quot_lieSubalgebra_dilationHyperplaneStab`: point stabilizers (codimension $d$) and
  hyperplane stabilizers (codimension $1$) in $D$.
* `parallelRedrawingRealisation`, `isLieRealisation_parallelRedrawingRealisation`,
  `parallelRedrawing_maxwell_bound`: associated Lie graph-of-groups realisation $\rho_r(\Gamma)$
  and the Maxwell-type bound $d|V| + |E| - |I| \le \dim(\pi(A))$.
* `sceneDilationIso`, `sceneDilationIso_agrees_with_transpose_inv_PGL`, `sceneDilationLieEquiv`,
  `sceneToDilationFunctor`, `dilationToSceneFunctor`, `sceneToDilationFunctor_obj_sceneRealisation`:
  the Crapo–Whiteley Lie group isomorphism $G_{\mathrm{scene}} \simeq^* D$ (induced by
  $A \mapsto (A^{-1})^T$ in $\mathrm{PGL}_{d + 1}(\mathbb{R})$) and induced groupoid isomorphism
  carrying scene realisations of $\Gamma$ to parallel-redrawing realisations of $\Gamma^*$.

## Source correspondence

Corresponds to Sections 4.3.2–4.3.3 (`sec:parallel_redrawings_and_scenes`, L1308–1405) of
`arXiv:2305.07588v1` (`First_revision27August2024.tex`), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open CategoryTheory Manifold Matrix TauCeti.Lie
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

/-! ### Section 4.3.2: The dilation-translation group $D$ and parallel redrawings -/

section DilationGroupSection

/-- The homogeneous dilation-translation matrix $\begin{bmatrix} \lambda I_d & b \\ 0 & 1
\end{bmatrix}$ (L1328–1335). -/
def dilationMatrix {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ if i' = j' then lam else 0) j) i

theorem dilationMatrix_def {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) :
    dilationMatrix lam b = fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ if i' = j' then lam else 0) j) i := by rfl

@[simp] theorem dilationMatrix_castSucc_castSucc {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) (i j : Fin d) :
    dilationMatrix lam b i.castSucc j.castSucc = if i = j then lam else 0 := by
  simp [dilationMatrix_def]

@[simp] theorem dilationMatrix_castSucc_last {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) (i : Fin d) :
    dilationMatrix lam b i.castSucc (Fin.last d) = b i := by simp [dilationMatrix_def]

@[simp] theorem dilationMatrix_last_castSucc {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) (j : Fin d) :
    dilationMatrix lam b (Fin.last d) j.castSucc = 0 := by simp [dilationMatrix_def]

@[simp] theorem dilationMatrix_last_last {d : ℕ} (lam : ℝ) (b : Fin d → ℝ) :
    dilationMatrix lam b (Fin.last d) (Fin.last d) = 1 := by simp [dilationMatrix_def]

@[simp] theorem dilationMatrix_one_zero (d : ℕ) : dilationMatrix (1 : ℝ) (0 : Fin d → ℝ) = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Fin.ne_of_gt (Fin.castSucc_lt_last j')]
  · simp [Fin.ne_of_lt (Fin.castSucc_lt_last i')]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

theorem dilationMatrix_mul {d : ℕ} (lam₁ lam₂ : ℝ) (b₁ b₂ : Fin d → ℝ) :
    dilationMatrix lam₁ b₁ * dilationMatrix lam₂ b₂ =
      dilationMatrix (lam₁ * lam₂) (lam₁ • b₂ + b₁) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Element of $\mathrm{GL}_{d + 1}(\mathbb{R})$ associated to $(\lambda, b) \in \mathbb{R}^*
\times \mathbb{R}^d$. -/
def dilationGL {d : ℕ} (lam : ℝˣ) (b : Fin d → ℝ) : GL (Fin (d + 1)) ℝ where
  val := dilationMatrix (lam : ℝ) b
  inv := dilationMatrix ((lam⁻¹ : ℝˣ) : ℝ) (-((lam⁻¹ : ℝˣ) : ℝ) • b)
  val_inv := by
    rw [dilationMatrix_mul]
    have h2 : (lam : ℝ) • (-((lam⁻¹ : ℝˣ) : ℝ) • b) + b = 0 := by ext i; simp
    rw [Units.mul_inv, h2, dilationMatrix_one_zero]
  inv_val := by
    rw [dilationMatrix_mul]
    have h2 : ((lam⁻¹ : ℝˣ) : ℝ) • b + -((lam⁻¹ : ℝˣ) : ℝ) • b = 0 := by ext i; simp
    rw [Units.inv_mul, h2, dilationMatrix_one_zero]

@[simp] theorem dilationGL_val {d : ℕ} (lam : ℝˣ) (b : Fin d → ℝ) :
    (dilationGL lam b : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = dilationMatrix (lam : ℝ) b := by rfl

/-- The dilation-translation subgroup $D \le \mathrm{GL}_{d + 1}(\mathbb{R})$ of matrices
$\begin{bmatrix} \lambda I_d & b \\ 0 & 1 \end{bmatrix}$ ($\lambda \ne 0$) (L1318–1336). -/
def dilationSubgroup (d : ℕ) : Subgroup (GL (Fin (d + 1)) ℝ) where
  carrier :=
    { g : GL (Fin (d + 1)) ℝ |
      (∃ lam : ℝ, ∀ i j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j.castSucc =
        if i = j then lam else 0) ∧
      (∀ j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc = 0) ∧
      (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d) = 1 }
  one_mem' := ⟨⟨1, fun i j ↦ by simp [Matrix.one_apply, Fin.castSucc_inj]⟩,
    fun j ↦ by simp [Fin.ne_of_gt (Fin.castSucc_lt_last j)], by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨⟨l₁, hl₁⟩, h0₁, h1₁⟩; rcases h₂ with ⟨⟨l₂, hl₂⟩, h0₂, h1₂⟩
    have hm₁ : (g₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        dilationMatrix l₁
          (fun i ↦ (g₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)) := by
      ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [hl₁, h0₁, h1₁]
    have hm₂ : (g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        dilationMatrix l₂
          (fun i ↦ (g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)) := by
      ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [hl₂, h0₂, h1₂]
    have hmul : ((g₁ * g₂ : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        dilationMatrix (l₁ * l₂)
          (l₁ • (fun i ↦ (g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)) +
            fun i ↦ (g₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)) := by
      conv_lhs => rw [Units.val_mul, hm₁, hm₂, dilationMatrix_mul]
    exact ⟨⟨l₁ * l₂, fun i j ↦ by rw [hmul]; simp⟩, fun j ↦ by rw [hmul]; simp, by rw [hmul]; simp⟩
  inv_mem' {g} hg := by
    rcases hg with ⟨⟨l, hl⟩, h0, h1⟩
    let b : Fin d → ℝ :=
      fun i ↦ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)
    have hM : (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = dilationMatrix l b := by
      ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [hl, h0, h1, b]
    cases d with
    | zero =>
      have hg1 : g = 1 := Units.ext <| by
        ext i j; refine Fin.lastCases ?_ (fun i' ↦ Fin.elim0 i') i
        refine Fin.lastCases (by simpa using h1) (fun j' ↦ Fin.elim0 j') j
      rw [hg1, inv_one]; exact ⟨⟨1, fun i ↦ Fin.elim0 i⟩, fun j ↦ Fin.elim0 j, by simp⟩
    | succ m =>
      have hl_ne : l ≠ 0 := by
        intro hl0
        have hgg : (g : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) *
            ((g⁻¹ : GL (Fin (m + 2)) ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hmul := congrArg (fun M : Matrix _ _ ℝ ↦
            M (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).castSucc) hgg
        have hcol_inv : ((g⁻¹ : GL (Fin (m + 2)) ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
            (Fin.last (m + 1)) (0 : Fin (m + 1)).castSucc = 0 := by
          have h := congrArg (fun M : Matrix _ _ ℝ ↦
              M (Fin.last (m + 1)) (0 : Fin (m + 1)).castSucc) hgg
          rw [hM, Matrix.mul_apply, Fin.sum_univ_castSucc] at h
          simpa [Fin.ne_of_gt (Fin.castSucc_lt_last (0 : Fin (m + 1))), Matrix.one_apply] using h
        rw [hM, Matrix.mul_apply, Fin.sum_univ_castSucc, hcol_inv, mul_zero, add_zero,
          Matrix.one_apply_eq] at hmul
        simp only [dilationMatrix_castSucc_castSucc, hl0, ite_self, zero_mul,
          Finset.sum_const_zero] at hmul
        exact zero_ne_one hmul
      let u : ℝˣ := Units.mk0 l hl_ne
      have hinv : ((g⁻¹ : GL (Fin (m + 2)) ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) =
          dilationMatrix ((u⁻¹ : ℝˣ) : ℝ) (-((u⁻¹ : ℝˣ) : ℝ) • b) := by
        conv_lhs => rw [show g = dilationGL u b from Units.ext hM]
        rfl
      exact ⟨⟨((u⁻¹ : ℝˣ) : ℝ), fun i j ↦ by rw [hinv]; simp⟩,
        fun j ↦ by rw [hinv]; simp, by rw [hinv]; simp⟩

theorem dilationSubgroup_def (d : ℕ) :
    (dilationSubgroup d : Set (GL (Fin (d + 1)) ℝ)) =
      { g : GL (Fin (d + 1)) ℝ |
        (∃ lam : ℝ, ∀ i j : Fin d,
          (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc j.castSucc =
            if i = j then lam else 0) ∧
        (∀ j : Fin d, (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) j.castSucc = 0) ∧
        (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin.last d) (Fin.last d) = 1 } := by rfl

/-- `dilationSubgroup d` is closed in $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
theorem isClosed_dilationSubgroup (d : ℕ) :
    IsClosed (dilationSubgroup d : Set (GL (Fin (d + 1)) ℝ)) := by
  have h1 : IsClosed { g : GL (Fin (d + 1)) ℝ |
      ∃ lam : ℝ, ∀ i j : Fin d, (g : Matrix _ _ ℝ) i.castSucc j.castSucc =
        if i = j then lam else 0 } := by
    cases d with
    | zero =>
      convert isClosed_univ using 1; ext g; simp
    | succ m =>
      have hset : { g : GL (Fin (m + 2)) ℝ |
          ∃ lam : ℝ, ∀ i j : Fin (m + 1), (g : Matrix _ _ ℝ) i.castSucc j.castSucc =
            if i = j then lam else 0 } =
          (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
            { g : GL (Fin (m + 2)) ℝ | i = j →
              (g : Matrix _ _ ℝ) i.castSucc j.castSucc =
                (g : Matrix _ _ ℝ) (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).castSucc }) ∩
          (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
            { g : GL (Fin (m + 2)) ℝ | i ≠ j →
              (g : Matrix _ _ ℝ) i.castSucc j.castSucc = 0 }) := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨fun ⟨lam, hlam⟩ ↦ ?_, fun ⟨hd, ho⟩ ↦
          ⟨(g : Matrix _ _ ℝ) (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).castSucc, fun i j ↦ by
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; exact hd i i rfl
            · simp only [hij, ↓reduceIte]; exact ho i j hij⟩⟩
        have h0 : (g : Matrix _ _ ℝ) (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).castSucc = lam :=
          by simpa using hlam 0 0
        exact ⟨fun i j hij ↦ by rw [hlam i j, h0]; simp [hij],
          fun i j hne ↦ by rw [hlam i j]; simp [hne]⟩
      rw [hset]
      refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
      · by_cases hij : i = j
        · simpa [hij, scEntryCLM_apply] using isClosed_eq
            ((scEntryCLM i.castSucc j.castSucc).continuous.comp Units.continuous_val)
            ((scEntryCLM (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).castSucc).continuous.comp
              Units.continuous_val)
        · convert isClosed_univ using 1; ext g; simp [hij]
      · by_cases hij : i = j
        · convert isClosed_univ using 1; ext g; simp [hij]
        · simpa [hij, scEntryCLM_apply] using isClosed_eq
            ((scEntryCLM i.castSucc j.castSucc).continuous.comp Units.continuous_val)
            (continuous_const (y := (0 : ℝ)))
  have h2 := isClosed_iInter fun j : Fin d ↦
    isClosed_eq ((scEntryCLM (Fin.last d) j.castSucc).continuous.comp Units.continuous_val)
      (continuous_const (y := (0 : ℝ)))
  have h3 := isClosed_eq
    ((scEntryCLM (Fin.last d) (Fin.last d)).continuous.comp Units.continuous_val)
    (continuous_const (y := (1 : ℝ)))
  convert h1.inter (h2.inter h3) using 1; ext g; simp [scEntryCLM_apply, dilationSubgroup]

/-- Model vector space for the embedded Lie-group structure on `DilationGroup d`. -/
@[expose] def DilationLieModel (d : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (dilationSubgroup d)).toSubmodule

noncomputable instance instNormedAddCommGroupDilationLieModel (d : ℕ) :
    NormedAddCommGroup (DilationLieModel d) :=
  inferInstanceAs (NormedAddCommGroup (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (dilationSubgroup d)).toSubmodule)

noncomputable instance instNormedSpaceDilationLieModel (d : ℕ) :
    NormedSpace ℝ (DilationLieModel d) :=
  inferInstanceAs (NormedSpace ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (dilationSubgroup d)).toSubmodule)

instance instFiniteDimensionalDilationLieModel (d : ℕ) :
    FiniteDimensional ℝ (DilationLieModel d) :=
  inferInstanceAs (FiniteDimensional ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (dilationSubgroup d)).toSubmodule)

/-- Embedded Lie-subgroup data for `dilationSubgroup d`. -/
noncomputable def dilationEmbeddedData (d : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (dilationSubgroup d) (DilationLieModel d) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (isClosed_dilationSubgroup d)

/-- The closed matrix Lie group `DilationGroup d` of dilations and translations (L1318–1336). -/
@[expose] def DilationGroup (d : ℕ) : Type := dilationSubgroup d

instance instGroupDilationGroup (d : ℕ) : Group (DilationGroup d) :=
  inferInstanceAs (Group (dilationSubgroup d))

noncomputable instance instTopologicalSpaceDilationGroup (d : ℕ) :
    TopologicalSpace (DilationGroup d) := inferInstanceAs (TopologicalSpace (dilationSubgroup d))

instance instT2SpaceDilationGroup (d : ℕ) : T2Space (DilationGroup d) :=
  inferInstanceAs (T2Space (dilationSubgroup d))

instance instIsTopologicalGroupDilationGroup (d : ℕ) : IsTopologicalGroup (DilationGroup d) :=
  inferInstanceAs (IsTopologicalGroup (dilationSubgroup d))

noncomputable instance instChartedSpaceDilationGroup (d : ℕ) :
    ChartedSpace (DilationLieModel d) (DilationGroup d) := (dilationEmbeddedData d).chartedSpace

noncomputable instance instLieGroupDilationGroup (d : ℕ) :
    LieGroup 𝓘(ℝ, DilationLieModel d) ∞ (DilationGroup d) := (dilationEmbeddedData d).lieGroup

namespace DilationGroup

/-- Inclusion of `DilationGroup d` into $\mathrm{GL}_{d + 1}(\mathbb{R})$. -/
def toGL (d : ℕ) : DilationGroup d →* GL (Fin (d + 1)) ℝ := (dilationSubgroup d).subtype

theorem toGL_injective (d : ℕ) : Function.Injective (toGL d) := Subtype.val_injective

/-- The translation vector $b \in \mathbb{R}^d$ of a dilation-translation element. -/
def transVec {d : ℕ} (g : DilationGroup d) : Fin d → ℝ :=
  fun i ↦ (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.castSucc (Fin.last d)

/-- The dilation factor $\lambda \in \mathbb{R}^*$ ($1$ when $d = 0$). -/
def scale {d : ℕ} (g : DilationGroup d) : ℝ :=
  if h : 0 < d then
    (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (⟨0, h⟩ : Fin d).castSucc
      (⟨0, h⟩ : Fin d).castSucc
  else 1

theorem toGL_eq_dilationMatrix {d : ℕ} (g : DilationGroup d) :
    (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = dilationMatrix (scale g) (transVec g) := by
  rcases g.2 with ⟨⟨lam, hlam⟩, h0, h1⟩
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [dilationMatrix_last_last]; exact h1
  · simp only [dilationMatrix_last_castSucc]; exact h0 j'
  · simp only [dilationMatrix_castSucc_last]; rfl
  · have hpos : 0 < d := Fin.pos i'
    have hsc : scale g = lam := by
      simp only [scale, hpos, ↓reduceDIte]
      exact (hlam ⟨0, hpos⟩ ⟨0, hpos⟩).trans (by simp)
    simp only [dilationMatrix_castSucc_castSucc, hsc]
    exact hlam i' j'

theorem scale_ne_zero {d : ℕ} (g : DilationGroup d) : scale g ≠ 0 := by
  by_cases hpos : 0 < d
  · intro h0
    have hgg : (toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
        (toGL d g⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have hmul := congrArg (fun M : Matrix _ _ ℝ ↦
        M (⟨0, hpos⟩ : Fin d).castSucc (⟨0, hpos⟩ : Fin d).castSucc) hgg
    rw [toGL_eq_dilationMatrix g, toGL_eq_dilationMatrix g⁻¹, dilationMatrix_mul,
      dilationMatrix_castSucc_castSucc, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), h0, zero_mul,
      Matrix.one_apply_eq] at hmul
    exact zero_ne_one hmul
  · simp [scale, hpos]

/-- Construct an element of `DilationGroup d` from $\lambda \in \mathbb{R}^\times$ and
$b \in \mathbb{R}^d$. -/
def mk {d : ℕ} (lam : ℝˣ) (b : Fin d → ℝ) : DilationGroup d :=
  ⟨dilationGL lam b, ⟨⟨(lam : ℝ), fun i j ↦ by simp⟩, fun j ↦ by simp, by simp⟩⟩

@[simp] theorem transVec_mk {d : ℕ} (lam : ℝˣ) (b : Fin d → ℝ) : transVec (mk lam b) = b := by
  ext i; exact dilationMatrix_castSucc_last (lam : ℝ) b i

@[simp] theorem scale_mk {d : ℕ} (hd : 1 ≤ d) (lam : ℝˣ) (b : Fin d → ℝ) :
    scale (mk lam b) = (lam : ℝ) := by
  have hpos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  simp only [scale, hpos, ↓reduceDIte]
  exact (dilationMatrix_castSucc_castSucc (lam : ℝ) b ⟨0, hpos⟩ ⟨0, hpos⟩).trans (by simp)

@[ext] theorem ext {d : ℕ} {g₁ g₂ : DilationGroup d} (hl : scale g₁ = scale g₂)
    (hb : transVec g₁ = transVec g₂) : g₁ = g₂ := by
  apply toGL_injective d; apply Units.ext
  rw [toGL_eq_dilationMatrix g₁, toGL_eq_dilationMatrix g₂, hl, hb]

theorem continuous_transVec (d : ℕ) : Continuous (transVec (d := d)) :=
  continuous_pi fun i ↦ (scEntryCLM i.castSucc (Fin.last d)).continuous.comp
    (Units.continuous_val.comp continuous_subtype_val)

theorem continuous_scale (d : ℕ) : Continuous (scale (d := d)) := by
  by_cases hpos : 0 < d
  · have hfun : scale (d := d) = fun g ↦
        scEntryCLM (⟨0, hpos⟩ : Fin d).castSucc (⟨0, hpos⟩ : Fin d).castSucc
          (toGL d g : Matrix _ _ ℝ) :=
      funext fun g ↦ by simp [scale, hpos, scEntryCLM_apply]
    rw [hfun]
    exact (scEntryCLM _ _).continuous.comp (Units.continuous_val.comp continuous_subtype_val)
  · have hfun : scale (d := d) = fun _ ↦ (1 : ℝ) := funext fun g ↦ by simp [scale, hpos]
    rw [hfun]; exact continuous_const

/-- Action of `DilationGroup d` on $\mathbb{R}^d$ via $(\lambda, b) \cdot x = \lambda x + b$
(L1318). -/
def actPoint {d : ℕ} (g : DilationGroup d) (x : Fin d → ℝ) : Fin d → ℝ :=
  scale g • x + transVec g

@[simp] theorem actPoint_one {d : ℕ} (x : Fin d → ℝ) : actPoint (1 : DilationGroup d) x = x := by
  have hsc : scale (1 : DilationGroup d) = 1 := by
    by_cases hpos : 0 < d <;> simp [scale, hpos, map_one]
  have htr : transVec (1 : DilationGroup d) = 0 := by
    ext i; simp [transVec, map_one, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
  simp [actPoint, hsc, htr]

@[simp] theorem actPoint_mul {d : ℕ} (g₁ g₂ : DilationGroup d) (x : Fin d → ℝ) :
    actPoint (g₁ * g₂) x = actPoint g₁ (actPoint g₂ x) := by
  have hmul : (toGL d (g₁ * g₂) : Matrix _ _ ℝ) =
      dilationMatrix (scale g₁ * scale g₂) (scale g₁ • transVec g₂ + transVec g₁) := by
    rw [map_mul, Units.val_mul, toGL_eq_dilationMatrix g₁, toGL_eq_dilationMatrix g₂,
      dilationMatrix_mul]
  ext i; have hpos : 0 < d := Fin.pos i
  have hsc : scale (g₁ * g₂) = scale g₁ * scale g₂ := by
    simp only [scale, hpos, ↓reduceDIte, hmul, dilationMatrix_castSucc_castSucc, ↓reduceIte]
  have htr : transVec (g₁ * g₂) = scale g₁ • transVec g₂ + transVec g₁ := by
    ext j; simp only [transVec, hmul, dilationMatrix_castSucc_last]
  simp only [actPoint, hsc, htr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Canonical homomorphism `DilationGroup d →* PGL(Fin (d + 1), ℝ)`. -/
def toPGL (d : ℕ) : DilationGroup d →* PGL(Fin (d + 1), ℝ) :=
  Matrix.ProjGenLinGroup.mk.comp (toGL d)

end DilationGroup

/-- Point stabilizer $\mathrm{Stab}_D(p) = \{g \in D \mid \lambda p + b = p\}$ (L1323). -/
def dilationPointStab {d : ℕ} (p : Fin d → ℝ) : Subgroup (DilationGroup d) where
  carrier := { g : DilationGroup d | DilationGroup.actPoint g p = p }
  one_mem' := DilationGroup.actPoint_one p
  mul_mem' {g₁ g₂} h₁ h₂ := by rw [Set.mem_ofPred_eq, DilationGroup.actPoint_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change DilationGroup.actPoint g⁻¹ p = p
    conv_lhs => rw [← hg]
    rw [← DilationGroup.actPoint_mul, inv_mul_cancel, DilationGroup.actPoint_one]

theorem mem_dilationPointStab_iff {d : ℕ} {p : Fin d → ℝ} {g : DilationGroup d} :
    g ∈ dilationPointStab p ↔ DilationGroup.transVec g = (1 - DilationGroup.scale g) • p := by
  change DilationGroup.scale g • p + DilationGroup.transVec g = p ↔ _
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
    (have hi := congrFun h i
     simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
     linarith)

/-- `dilationPointStab p` is closed in `DilationGroup d`. -/
theorem isClosed_dilationPointStab {d : ℕ} (p : Fin d → ℝ) :
    IsClosed (dilationPointStab p : Set (DilationGroup d)) := by
  have hset : (dilationPointStab p : Set (DilationGroup d)) =
      { g : DilationGroup d | DilationGroup.transVec g = (1 - DilationGroup.scale g) • p } := by
    ext g; exact mem_dilationPointStab_iff
  rw [hset]
  exact isClosed_eq (DilationGroup.continuous_transVec d)
    ((continuous_const.sub (DilationGroup.continuous_scale d)).smul continuous_const)

/-- Affine hyperplane stabilizer $\mathrm{Stab}_D(H)$ for $H = \{x \mid \alpha \cdot x = c\}$:
consists of $(\lambda, b)$ satisfying $b \cdot \alpha + (\lambda - 1)c = 0$ (L1338–1360). -/
def dilationHyperplaneStab {d : ℕ} (α : Fin d → ℝ) (c : ℝ) : Subgroup (DilationGroup d) where
  carrier := { g : DilationGroup d |
    DilationGroup.transVec g ⬝ᵥ α + (DilationGroup.scale g - 1) * c = 0 }
  one_mem' := by
    have hsc : DilationGroup.scale (1 : DilationGroup d) = 1 := by
      by_cases hpos : 0 < d <;> simp [DilationGroup.scale, hpos, map_one]
    have htr : DilationGroup.transVec (1 : DilationGroup d) = 0 := by
      ext i; simp [DilationGroup.transVec, map_one, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
    simp [hsc, htr]
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change DilationGroup.transVec g₁ ⬝ᵥ α + (DilationGroup.scale g₁ - 1) * c = 0 at h₁
    change DilationGroup.transVec g₂ ⬝ᵥ α + (DilationGroup.scale g₂ - 1) * c = 0 at h₂
    have hmul : (DilationGroup.toGL d (g₁ * g₂) : Matrix _ _ ℝ) =
        dilationMatrix (DilationGroup.scale g₁ * DilationGroup.scale g₂)
          (DilationGroup.scale g₁ • DilationGroup.transVec g₂ + DilationGroup.transVec g₁) := by
      rw [map_mul, Units.val_mul, DilationGroup.toGL_eq_dilationMatrix g₁,
        DilationGroup.toGL_eq_dilationMatrix g₂, dilationMatrix_mul]
    by_cases hpos : 0 < d
    · have hsc : DilationGroup.scale (g₁ * g₂) = DilationGroup.scale g₁ * DilationGroup.scale g₂ :=
        by simp only [DilationGroup.scale, hpos, ↓reduceDIte, hmul,
             dilationMatrix_castSucc_castSucc, ↓reduceIte]
      have htr : DilationGroup.transVec (g₁ * g₂) =
          DilationGroup.scale g₁ • DilationGroup.transVec g₂ + DilationGroup.transVec g₁ := by
        ext j; simp only [DilationGroup.transVec, hmul, dilationMatrix_castSucc_last]
      change DilationGroup.transVec (g₁ * g₂) ⬝ᵥ α + (DilationGroup.scale (g₁ * g₂) - 1) * c = 0
      rw [hsc, htr, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination DilationGroup.scale g₁ * h₂ + h₁
    · have hsc : DilationGroup.scale (g₁ * g₂) = 1 := by simp [DilationGroup.scale, hpos]
      have htr : DilationGroup.transVec (g₁ * g₂) = 0 := funext fun i ↦ (hpos (Fin.pos i)).elim
      change DilationGroup.transVec (g₁ * g₂) ⬝ᵥ α + (DilationGroup.scale (g₁ * g₂) - 1) * c = 0
      simp [hsc, htr]
  inv_mem' {g} hg := by
    change DilationGroup.transVec g ⬝ᵥ α + (DilationGroup.scale g - 1) * c = 0 at hg
    by_cases hpos : 0 < d
    · have hmul : (DilationGroup.toGL d (g * g⁻¹) : Matrix _ _ ℝ) =
          dilationMatrix (DilationGroup.scale g * DilationGroup.scale g⁻¹)
            (DilationGroup.scale g • DilationGroup.transVec g⁻¹ + DilationGroup.transVec g) := by
        rw [map_mul, Units.val_mul, DilationGroup.toGL_eq_dilationMatrix g,
          DilationGroup.toGL_eq_dilationMatrix g⁻¹, dilationMatrix_mul]
      rw [mul_inv_cancel, map_one, Units.val_one] at hmul
      have hsc : DilationGroup.scale g * DilationGroup.scale g⁻¹ = 1 := by
        have h := congrArg (fun M : Matrix _ _ ℝ ↦
            M (⟨0, hpos⟩ : Fin d).castSucc (⟨0, hpos⟩ : Fin d).castSucc) hmul
        simp only [dilationMatrix_castSucc_castSucc, ↓reduceIte, Matrix.one_apply_eq] at h
        exact h.symm
      have htr : DilationGroup.scale g • DilationGroup.transVec g⁻¹ +
          DilationGroup.transVec g = 0 :=
        funext fun i ↦ by
          have h := congrArg (fun M : Matrix _ _ ℝ ↦ M i.castSucc (Fin.last d)) hmul
          simpa [Fin.ne_of_lt (Fin.castSucc_lt_last i)] using h.symm
      have hdot : DilationGroup.scale g * (DilationGroup.transVec g⁻¹ ⬝ᵥ α) +
          DilationGroup.transVec g ⬝ᵥ α = 0 := by
        simpa [add_dotProduct, smul_dotProduct, smul_eq_mul] using congrArg (· ⬝ᵥ α) htr
      change DilationGroup.transVec g⁻¹ ⬝ᵥ α + (DilationGroup.scale g⁻¹ - 1) * c = 0
      apply mul_left_cancel₀ (DilationGroup.scale_ne_zero g)
      linear_combination hdot - hg + c * hsc
    · have hsc : DilationGroup.scale g⁻¹ = 1 := by simp [DilationGroup.scale, hpos]
      have htr : DilationGroup.transVec g⁻¹ = 0 := funext fun i ↦ (hpos (Fin.pos i)).elim
      change DilationGroup.transVec g⁻¹ ⬝ᵥ α + (DilationGroup.scale g⁻¹ - 1) * c = 0
      simp [hsc, htr]

@[simp] theorem mem_dilationHyperplaneStab_iff {d : ℕ} {α : Fin d → ℝ} {c : ℝ}
    {g : DilationGroup d} :
    g ∈ dilationHyperplaneStab α c ↔
      DilationGroup.transVec g ⬝ᵥ α + (DilationGroup.scale g - 1) * c = 0 := by rfl

/-- Geometric characterization of `dilationHyperplaneStab α c` (L1338–1360): $g$ stabilizes
$H = \{x \mid \alpha \cdot x = c\}$ iff $g \cdot x \in H$ for all $x \in H$ ($\alpha \ne 0$). -/
theorem mem_dilationHyperplaneStab_iff_maps_hyperplane {d : ℕ} {α : Fin d → ℝ} {c : ℝ}
    (hα : α ≠ 0) (g : DilationGroup d) :
    g ∈ dilationHyperplaneStab α c ↔
      ∀ x : Fin d → ℝ, α ⬝ᵥ x = c → α ⬝ᵥ DilationGroup.actPoint g x = c := by
  rw [mem_dilationHyperplaneStab_iff]
  constructor
  · intro hg x hx
    simp only [DilationGroup.actPoint, dotProduct_add, dotProduct_smul, smul_eq_mul, hx]
    rw [dotProduct_comm α (DilationGroup.transVec g)]; linarith
  · intro h
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, α i₀ ≠ 0 := Function.ne_iff.mp hα
    let x₀ : Fin d → ℝ := Pi.single i₀ (c / α i₀)
    have hx₀ : α ⬝ᵥ x₀ = c := by simp [x₀, dotProduct, Pi.single_apply, mul_div_cancel₀ _ hi₀]
    have hg := h x₀ hx₀
    simp only [DilationGroup.actPoint, dotProduct_add, dotProduct_smul, smul_eq_mul, hx₀] at hg
    rw [dotProduct_comm α (DilationGroup.transVec g)] at hg; linarith

/-- `dilationHyperplaneStab α c` is closed in `DilationGroup d`. -/
theorem isClosed_dilationHyperplaneStab {d : ℕ} (α : Fin d → ℝ) (c : ℝ) :
    IsClosed (dilationHyperplaneStab α c : Set (DilationGroup d)) := by
  have hdot : Continuous (fun g : DilationGroup d ↦ DilationGroup.transVec g ⬝ᵥ α) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (DilationGroup.continuous_transVec d)).mul continuous_const
  exact isClosed_eq
    (hdot.add (((DilationGroup.continuous_scale d).sub continuous_const).mul continuous_const))
    continuous_const

/-- Whenever $p \in H = \{x \mid \alpha \cdot x = c\}$,
$\mathrm{Stab}_D(p) \le \mathrm{Stab}_D(H)$ (L1323). -/
theorem dilationPointStab_le_dilationHyperplaneStab {d : ℕ} {p α : Fin d → ℝ} {c : ℝ}
    (hinc : α ⬝ᵥ p = c) : dilationPointStab p ≤ dilationHyperplaneStab α c := fun g hg ↦ by
  rw [mem_dilationPointStab_iff] at hg
  rw [mem_dilationHyperplaneStab_iff, hg, smul_dotProduct, smul_eq_mul, dotProduct_comm p α, hinc]
  ring

end DilationGroupSection

/-! ### Section 4.3.3: Crapo–Whiteley duality isomorphism $\psi : G_{\mathrm{scene}} \simeq^* D$ -/

section SceneDilationDuality

/-- The group isomorphism $\psi \colon G_{\mathrm{scene}} \xrightarrow{\sim} D$ ($d \ge 1$)
given by $M(a, \lambda) \mapsto P(\lambda, -a)$, agreeing with
$A \mapsto (A^T)^{-1}$ in $PGL(d + 1, \mathbb{R})$ (L1372–1396). -/
noncomputable def sceneDilationIso {d : ℕ} (hd : 1 ≤ d) : SceneGroup d ≃* DilationGroup d where
  toFun g := DilationGroup.mk (SceneGroup.scaleUnit g) (-SceneGroup.rowVec g)
  invFun h := SceneGroup.mk (-DilationGroup.transVec h)
    (Units.mk0 (DilationGroup.scale h) (DilationGroup.scale_ne_zero h))
  left_inv g := by
    apply SceneGroup.ext
    · simp
    · simp [DilationGroup.scale_mk hd]
  right_inv h := by
    apply DilationGroup.ext
    · simp [DilationGroup.scale_mk hd]
    · simp
  map_mul' g₁ g₂ := by
    have hmul : (DilationGroup.toGL d
        (DilationGroup.mk (SceneGroup.scaleUnit g₁) (-SceneGroup.rowVec g₁) *
          DilationGroup.mk (SceneGroup.scaleUnit g₂) (-SceneGroup.rowVec g₂)) :
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        dilationMatrix (SceneGroup.scale g₁ * SceneGroup.scale g₂)
          (SceneGroup.scale g₁ • (-SceneGroup.rowVec g₂) + -SceneGroup.rowVec g₁) := by
      rw [map_mul, Units.val_mul, DilationGroup.toGL_eq_dilationMatrix,
        DilationGroup.toGL_eq_dilationMatrix, dilationMatrix_mul]
      simp [DilationGroup.scale_mk hd]
    apply DilationGroup.ext
    · rw [DilationGroup.scale_mk hd]
      have hpos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
      simp only [DilationGroup.scale, hpos, ↓reduceDIte, hmul, dilationMatrix_castSucc_castSucc,
        ↓reduceIte, SceneGroup.scaleUnit_val, SceneGroup.scale_mul]
    · ext i; rw [DilationGroup.transVec_mk]
      have htr : DilationGroup.transVec
          (DilationGroup.mk (SceneGroup.scaleUnit g₁) (-SceneGroup.rowVec g₁) *
            DilationGroup.mk (SceneGroup.scaleUnit g₂) (-SceneGroup.rowVec g₂)) i =
          (SceneGroup.scale g₁ • (-SceneGroup.rowVec g₂) + -SceneGroup.rowVec g₁) i := by
        simpa only [DilationGroup.transVec, dilationMatrix_castSucc_last] using
          congrArg (fun M : Matrix _ _ ℝ ↦ M i.castSucc (Fin.last d)) hmul
      rw [htr]
      simp only [SceneGroup.rowVec_mul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

@[simp] theorem sceneDilationIso_scale {d : ℕ} (hd : 1 ≤ d) (g : SceneGroup d) :
    DilationGroup.scale (sceneDilationIso hd g) = SceneGroup.scale g := by
  simp [sceneDilationIso, DilationGroup.scale_mk hd]

@[simp] theorem sceneDilationIso_transVec {d : ℕ} (hd : 1 ≤ d) (g : SceneGroup d) :
    DilationGroup.transVec (sceneDilationIso hd g) = -SceneGroup.rowVec g := by
  simp [sceneDilationIso]

/-- In $PGL(d + 1, \mathbb{R})$, `sceneDilationIso` agrees with $A \mapsto (A^T)^{-1}$
(L1372–1396). -/
theorem sceneDilationIso_agrees_with_transpose_inv_PGL {d : ℕ} (hd : 1 ≤ d) (g : SceneGroup d) :
    DilationGroup.toPGL d (sceneDilationIso hd g) =
      Matrix.ProjGenLinGroup.mk
        { val := (((SceneGroup.toGL d g)⁻¹ : GL (Fin (d + 1)) ℝ) :
            Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)ᵀ
          inv := (SceneGroup.toGL d g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)ᵀ
          val_inv := by
            rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.transpose_one]
          inv_val := by
            rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.transpose_one] } := by
  rw [DilationGroup.toPGL, MonoidHom.comp_apply, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨(SceneGroup.scaleUnit g)⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, DilationGroup.toGL_eq_dilationMatrix, sceneDilationIso_scale,
    sceneDilationIso_transVec, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hinv_mat : (((SceneGroup.toGL d g)⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix _ _ ℝ) =
      sceneMatrix (-(SceneGroup.scale g)⁻¹ • SceneGroup.rowVec g) (SceneGroup.scale g)⁻¹ :=
    SceneGroup.toGL_inv_eq_sceneMatrix g
  ext i j
  rw [Matrix.mul_diagonal]
  change dilationMatrix (SceneGroup.scale g) (-SceneGroup.rowVec g) i j *
      (((SceneGroup.scaleUnit g)⁻¹ : ℝˣ) : ℝ) =
    ((((SceneGroup.toGL d g)⁻¹ : GL (Fin (d + 1)) ℝ) : Matrix _ _ ℝ)ᵀ) i j
  rw [Matrix.transpose_apply, hinv_mat, Units.val_inv_eq_inv_val, SceneGroup.scaleUnit_val]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp [mul_comm]
  · by_cases hij : i' = j'
    · subst hij; simp [mul_inv_cancel₀ (SceneGroup.scale_ne_zero g)]
    · simp [hij, Ne.symm hij]

/-- Polarity theorem (L1402–1403): for an affine hyperplane $H = \{x \mid \alpha \cdot x = c\}$
($\alpha \ne 0$) and its polar point $p = [\alpha_1 : \dots : \alpha_d : -c] \ne Z$,
$\psi(\mathrm{Stab}_G(p)) = \mathrm{Stab}_D(H)$. -/
theorem map_sceneDilationIso_scenePointStab {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c : ℝ}
    (hα : α ≠ 0) :
    (scenePointStab (Projectivization.mk ℝ (Fin.snoc α (-c)) (fin_snoc_ne_zero_of_left hα))).map
        (sceneDilationIso hd).toMonoidHom =
      dilationHyperplaneStab α c := by
  ext h; rw [Subgroup.mem_map, mem_dilationHyperplaneStab_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_scenePointStab_mk_snoc_iff hα] at hg
    rw [MulEquiv.coe_toMonoidHom, sceneDilationIso_transVec, sceneDilationIso_scale,
      neg_dotProduct]
    linarith
  · intro hh
    refine ⟨(sceneDilationIso hd).symm h, ?_, (sceneDilationIso hd).apply_symm_apply h⟩
    rw [mem_scenePointStab_mk_snoc_iff hα]
    have htr : SceneGroup.rowVec ((sceneDilationIso hd).symm h) = -DilationGroup.transVec h := by
      simp [sceneDilationIso]
    have hsc : SceneGroup.scale ((sceneDilationIso hd).symm h) = DilationGroup.scale h := by
      simp [sceneDilationIso]
    rw [htr, hsc, neg_dotProduct]; linarith

/-- Dual polarity for hyperplanes and points: for $p \in \mathbb{R}^d$ and its polar hyperplane
$H_{-p} = \{(x, x_d) \mid p \cdot x + x_d = 0\}$,
$\psi(\mathrm{Stab}_G(H_{-p})) = \mathrm{Stab}_D(p)$. -/
theorem map_sceneDilationIso_sceneHyperplaneStab {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) :
    (sceneHyperplaneStab (-p)).map (sceneDilationIso hd).toMonoidHom = dilationPointStab p := by
  ext h; rw [Subgroup.mem_map, mem_dilationPointStab_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_sceneHyperplaneStab_iff] at hg
    rw [MulEquiv.coe_toMonoidHom, sceneDilationIso_transVec, sceneDilationIso_scale, hg, smul_neg,
      neg_neg]
  · intro hh
    refine ⟨(sceneDilationIso hd).symm h, ?_, (sceneDilationIso hd).apply_symm_apply h⟩
    rw [mem_sceneHyperplaneStab_iff]
    have htr : SceneGroup.rowVec ((sceneDilationIso hd).symm h) = -DilationGroup.transVec h := by
      simp [sceneDilationIso]
    have hsc : SceneGroup.scale ((sceneDilationIso hd).symm h) = DilationGroup.scale h := by
      simp [sceneDilationIso]
    rw [htr, hsc, hh, smul_neg]

/-- `sceneDilationIso` is continuous. -/
theorem continuous_sceneDilationIso {d : ℕ} (hd : 1 ≤ d) : Continuous (sceneDilationIso hd) := by
  refine Continuous.subtype_mk ?_ _; rw [Units.continuous_iff]
  have hsc_inv : Continuous (fun g : SceneGroup d ↦ (SceneGroup.scale g)⁻¹) :=
    (SceneGroup.continuous_scale d).inv₀ SceneGroup.scale_ne_zero
  have hmat : ∀ (f₁ : SceneGroup d → ℝ) (f₂ : SceneGroup d → Fin d → ℝ),
      Continuous f₁ → Continuous f₂ → Continuous (fun g ↦ dilationMatrix (f₁ g) (f₂ g)) := by
    intro f₁ f₂ hf₁ hf₂; rw [Matrix.linftyOpTopologicalSpace_eq]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [dilationMatrix_last_last]; exact continuous_const
    · simp only [dilationMatrix_last_castSucc]; exact continuous_const
    · simp only [dilationMatrix_castSucc_last]; exact (continuous_apply i').comp hf₂
    · simp only [dilationMatrix_castSucc_castSucc]
      by_cases hij : i' = j'
      · simp only [hij, ↓reduceIte]; exact hf₁
      · simp only [hij, ↓reduceIte]; exact continuous_const
  refine ⟨(hmat _ _ (SceneGroup.continuous_scale d) (SceneGroup.continuous_rowVec d).neg).congr
      fun g ↦ ?_,
    (hmat _ _ hsc_inv (hsc_inv.smul (SceneGroup.continuous_rowVec d))).congr fun g ↦ ?_⟩
  · change dilationMatrix (SceneGroup.scale g) (-SceneGroup.rowVec g) =
      (DilationGroup.toGL d (sceneDilationIso hd g) : Matrix _ _ ℝ)
    rw [DilationGroup.toGL_eq_dilationMatrix, sceneDilationIso_scale, sceneDilationIso_transVec]
  · change dilationMatrix (SceneGroup.scale g)⁻¹ ((SceneGroup.scale g)⁻¹ • SceneGroup.rowVec g) =
      dilationMatrix ((SceneGroup.scaleUnit g)⁻¹ : ℝˣ).val
        (-((SceneGroup.scaleUnit g)⁻¹ : ℝˣ).val • -SceneGroup.rowVec g)
    simp [Units.val_inv_eq_inv_val]

/-- Inverse `sceneDilationIso.symm` is also continuous. -/
theorem continuous_sceneDilationIso_symm {d : ℕ} (hd : 1 ≤ d) :
    Continuous (sceneDilationIso hd).symm :=
  SceneGroup.continuous_mk (DilationGroup.continuous_transVec d).neg
    (DilationGroup.continuous_scale d)

/-- Lie-algebra isomorphism induced by the topological group isomorphism `sceneDilationIso`. -/
noncomputable def sceneDilationLieEquiv {d : ℕ} (hd : 1 ≤ d) :
    LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d) (DilationGroup d) :=
  let φ : ContinuousMonoidHom (SceneGroup d) (DilationGroup d) :=
    ⟨(sceneDilationIso hd).toMonoidHom, continuous_sceneDilationIso hd⟩
  let ψ : ContinuousMonoidHom (DilationGroup d) (SceneGroup d) :=
    ⟨(sceneDilationIso hd).symm.toMonoidHom, continuous_sceneDilationIso_symm hd⟩
  LieEquiv.ofBijective (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, SceneLieModel d))
      (I' := 𝓘(ℝ, DilationLieModel d)) φ) <| by
    have hcomp1 : ψ.comp φ = ContinuousMonoidHom.id (SceneGroup d) :=
      ContinuousMonoidHom.ext fun g ↦ (sceneDilationIso hd).symm_apply_apply g
    have hcomp2 : φ.comp ψ = ContinuousMonoidHom.id (DilationGroup d) :=
      ContinuousMonoidHom.ext fun h ↦ (sceneDilationIso hd).apply_symm_apply h
    have hl1 : (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, DilationLieModel d))
        (I' := 𝓘(ℝ, SceneLieModel d)) ψ).comp
        (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, SceneLieModel d))
          (I' := 𝓘(ℝ, DilationLieModel d)) φ) = 1 := by
      rw [← ContinuousMonoidHom.lieMap_comp, hcomp1, ContinuousMonoidHom.lieMap_id]
    have hl2 : (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, SceneLieModel d))
        (I' := 𝓘(ℝ, DilationLieModel d)) φ).comp
        (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, DilationLieModel d))
          (I' := 𝓘(ℝ, SceneLieModel d)) ψ) = 1 := by
      rw [← ContinuousMonoidHom.lieMap_comp, hcomp2, ContinuousMonoidHom.lieMap_id]
    exact ⟨Function.LeftInverse.injective fun X ↦ by
        simpa using congrArg (fun L : _ →ₗ⁅ℝ⁆ _ ↦ L X) hl1,
      Function.RightInverse.surjective fun Y ↦ by
        simpa using congrArg (fun L : _ →ₗ⁅ℝ⁆ _ ↦ L Y) hl2⟩

/-- The dilation-translation group $D$ has dimension $d + 1$ for $d \ge 1$ (L1326). -/
theorem finrank_dilationLieAlgebra {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d) (DilationGroup d)) =
      d + 1 := by
  rw [← (sceneDilationLieEquiv hd).toLinearEquiv.finrank_eq, finrank_sceneLieAlgebra d]

private theorem map_lieSubalgebra_sceneDilationLieEquiv {d : ℕ} (hd : 1 ≤ d)
    {K : Subgroup (SceneGroup d)} (hK : IsClosed (K : Set (SceneGroup d)))
    {L : Subgroup (DilationGroup d)} (hL : IsClosed (L : Set (DilationGroup d)))
    (hKL : K.map (sceneDilationIso hd).toMonoidHom = L) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SceneLieModel d)) K).toSubmodule.map
        (sceneDilationLieEquiv hd).toLinearMap =
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, DilationLieModel d)) L).toSubmodule := by
  let φ : ContinuousMonoidHom (SceneGroup d) (DilationGroup d) :=
    ⟨(sceneDilationIso hd).toMonoidHom, continuous_sceneDilationIso hd⟩
  have hmem_map : ∀ g : SceneGroup d, g ∈ K ↔ φ g ∈ L := fun g ↦ by
    rw [← hKL, Subgroup.mem_map]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', heq⟩ ↦ (sceneDilationIso hd).injective heq ▸ hg'⟩
  have hexp : ∀ (X : LeftInvariantDerivation 𝓘(ℝ, SceneLieModel d) (SceneGroup d)) (t : ℝ),
      φ (lieExp (I := 𝓘(ℝ, SceneLieModel d)) (t • X)) =
        lieExp (I := 𝓘(ℝ, DilationLieModel d)) (t • sceneDilationLieEquiv hd X) := fun X t ↦ by
    have h := ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, SceneLieModel d))
      (I' := 𝓘(ℝ, DilationLieModel d)) φ (t • X)
    rwa [map_smul] at h
  ext Y
  rw [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, mem_lieSubalgebraOfSubgroup hL]
  constructor
  · rintro ⟨X, hX, rfl⟩ t
    rw [LieSubalgebra.mem_toSubmodule, mem_lieSubalgebraOfSubgroup hK] at hX
    change lieExp (I := 𝓘(ℝ, DilationLieModel d)) (t • sceneDilationLieEquiv hd X) ∈ L
    rw [← hexp X t, ← hmem_map]; exact hX t
  · intro hY
    refine ⟨(sceneDilationLieEquiv hd).symm Y, ?_, (sceneDilationLieEquiv hd).apply_symm_apply Y⟩
    rw [LieSubalgebra.mem_toSubmodule, mem_lieSubalgebraOfSubgroup hK]
    intro t; rw [hmem_map, hexp, (sceneDilationLieEquiv hd).apply_symm_apply]; exact hY t

private noncomputable def quotEquivOfMapEq {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    (e : M₁ ≃ₗ[ℝ] M₂) {S₁ : Submodule ℝ M₁} {S₂ : Submodule ℝ M₂}
    (hmap : S₁.map e.toLinearMap = S₂) : (M₁ ⧸ S₁) ≃ₗ[ℝ] (M₂ ⧸ S₂) where
  toFun := Submodule.mapQ S₁ S₂ e.toLinearMap (by rw [← hmap]; exact Submodule.le_comap_map _ _)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  invFun := Submodule.mapQ S₂ S₁ e.symm.toLinearMap (fun y hy ↦ by
    rw [← hmap, Submodule.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩; simpa using hx)
  left_inv q := Submodule.Quotient.induction_on _ q fun _ ↦ by simp
  right_inv q := Submodule.Quotient.induction_on _ q fun _ ↦ by simp

/-- Codimension of `dilationHyperplaneStab α c` ($\alpha \ne 0$, $d \ge 1$) is $1$
(L1326, L1365). -/
theorem finrank_quot_lieSubalgebra_dilationHyperplaneStab {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c : ℝ} (hα : α ≠ 0) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d) (DilationGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, DilationLieModel d))
        (dilationHyperplaneStab α c)).toSubmodule) = 1 := by
  have hmap := map_lieSubalgebra_sceneDilationLieEquiv hd (isClosed_scenePointStab_snoc hα)
    (isClosed_dilationHyperplaneStab α c) (map_sceneDilationIso_scenePointStab hd hα)
  rw [← (quotEquivOfMapEq (sceneDilationLieEquiv hd).toLinearEquiv hmap).finrank_eq]
  exact finrank_quot_lieSubalgebra_scenePointStab_snoc hα

/-- Codimension of `dilationPointStab p` ($d \ge 1$) is $d$ (L1326, L1365). -/
theorem finrank_quot_lieSubalgebra_dilationPointStab {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d) (DilationGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, DilationLieModel d))
        (dilationPointStab p)).toSubmodule) = d := by
  have hmap := map_lieSubalgebra_sceneDilationLieEquiv hd (isClosed_sceneHyperplaneStab (-p))
    (isClosed_dilationPointStab p) (map_sceneDilationIso_sceneHyperplaneStab hd p)
  rw [← (quotEquivOfMapEq (sceneDilationLieEquiv hd).toLinearEquiv hmap).finrank_eq]
  exact finrank_quot_lieSubalgebra_sceneHyperplaneStab (-p)

/-- Graph-of-groups realisation $\rho_r(\Gamma)$ in `DilationGroup d` associated to a parallel
redrawing problem $(\Gamma, p, h)$ with $h(e) = \{x \mid \alpha_e \cdot x = c_e\}$ (L1321–1325). -/
def parallelRedrawingRealisation {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ) :
    Realisation Γ (DilationGroup d) where
  subgroup
    | Sum.inl v => dilationPointStab (p v)
    | Sum.inr e => dilationHyperplaneStab (α e) (c e)

theorem parallelRedrawingRealisation_def {V E : Type*} {d : ℕ} (Γ : IncidenceHypergraph V E)
    (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ) :
    parallelRedrawingRealisation Γ p α c =
      ⟨fun | Sum.inl v => dilationPointStab (p v)
           | Sum.inr e => dilationHyperplaneStab (α e) (c e)⟩ := by rfl

@[simp] theorem parallelRedrawingRealisation_subgroup_inl {V E : Type*} {d : ℕ}
    (Γ : IncidenceHypergraph V E) (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ) (v : V) :
    (parallelRedrawingRealisation Γ p α c).subgroup (Sum.inl v) = dilationPointStab (p v) := by
  rfl

@[simp] theorem parallelRedrawingRealisation_subgroup_inr {V E : Type*} {d : ℕ}
    (Γ : IncidenceHypergraph V E) (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ) (e : E) :
    (parallelRedrawingRealisation Γ p α c).subgroup (Sum.inr e) =
      dilationHyperplaneStab (α e) (c e) := by rfl

/-- Every parallel-redrawing realisation is a Lie realisation in `DilationGroup d`. -/
theorem isLieRealisation_parallelRedrawingRealisation {V E : Type*} {d : ℕ}
    (Γ : IncidenceHypergraph V E) (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ) :
    IsLieRealisation (parallelRedrawingRealisation Γ p α c) := by
  rw [isLieRealisation_iff]; intro z
  cases z with
  | inl v => exact isClosed_dilationPointStab (p v)
  | inr e => exact isClosed_dilationHyperplaneStab (α e) (c e)

/-- Maxwell-type lower bound for parallel redrawings ($d \ge 1$):
$d|V| + |E| - |I| \le \dim(\pi(A))$ (L1364–1367). -/
theorem parallelRedrawing_maxwell_bound {V E : Type*} [Fintype V] [Fintype E] {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) [Fintype (Incidence Γ)]
    (p : V → Fin d → ℝ) (α : E → Fin d → ℝ) (c : E → ℝ)
    (hα : ∀ e : E, α e ≠ 0) (hinc : ∀ (v : V) (e : E), Γ.inc v e → α e ⬝ᵥ p v = c e) :
    (d : ℤ) * (Fintype.card V : ℤ) + (Fintype.card E : ℤ) - (Fintype.card (Incidence Γ) : ℤ) ≤
      Module.finrank ℝ (lieInfMotionSpace 𝓘(ℝ, DilationLieModel d)
        (parallelRedrawingRealisation Γ p α c)) := by
  have h := maxwellincLie_const_codim (I := 𝓘(ℝ, DilationLieModel d))
    (parallelRedrawingRealisation Γ p α c) (k₁ := (d : ℤ)) (k₂ := 1) (lam := 1)
    (fun v ↦ by
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
      exact_mod_cast finrank_quot_lieSubalgebra_dilationPointStab hd (p v))
    (fun e ↦ by
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
      exact_mod_cast finrank_quot_lieSubalgebra_dilationHyperplaneStab hd (hα e))
    (fun i ↦ by
      have hle := dilationPointStab_le_dilationHyperplaneStab (hinc i.vertex i.edge i.inc_mem)
      have hinf : (parallelRedrawingRealisation Γ p α c).subgroupAt (Sum.inr i) =
          dilationPointStab (p i.vertex) := by
        rw [Realisation.subgroupAt_inr]
        exact inf_eq_left.mpr hle
      have hq : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d)
          (DilationGroup d) ⧸ lieSubalgebraAt 𝓘(ℝ, DilationLieModel d)
            (parallelRedrawingRealisation Γ p α c) (Sum.inr i)) = d := by
        rw [lieSubalgebraAt_apply, hinf]
        exact finrank_quot_lieSubalgebra_dilationPointStab hd (p i.vertex)
      have hz : (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, DilationLieModel d)
          (DilationGroup d) ⧸ lieSubalgebraAt 𝓘(ℝ, DilationLieModel d)
            (parallelRedrawingRealisation Γ p α c) (Sum.inr i)) : ℤ) = (d : ℤ) := by
        exact_mod_cast hq
      linarith)
  simpa only [one_mul] using h

/-- Crapo–Whiteley duality groupoid isomorphism carrying scene realisations of $\Gamma$ in
`SceneGroup d` to parallel-redrawing realisations of $\Gamma^*$ in `DilationGroup d`
(L1404–1405). -/
noncomputable def sceneToDilationFunctor {V E : Type*} {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) :
    Realisation Γ (SceneGroup d) ⥤ Realisation (dualHypergraph Γ) (DilationGroup d) :=
  mapRealisationFunctor Γ (sceneDilationIso hd).toMonoidHom ⋙
    dualRealisationFunctor Γ (DilationGroup d)

/-- Inverse of `sceneToDilationFunctor`. -/
noncomputable def dilationToSceneFunctor {V E : Type*} {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) :
    Realisation (dualHypergraph Γ) (DilationGroup d) ⥤ Realisation Γ (SceneGroup d) :=
  dualRealisationInvFunctor Γ (DilationGroup d) ⋙
    mapRealisationFunctor Γ (sceneDilationIso hd).symm.toMonoidHom

theorem sceneToDilationFunctor_comp_inv {V E : Type*} {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) :
    sceneToDilationFunctor hd Γ ⋙ dilationToSceneFunctor hd Γ =
      𝟭 (Realisation Γ (SceneGroup d)) := by
  unfold sceneToDilationFunctor dilationToSceneFunctor
  rw [Functor.assoc, ← Functor.assoc (dualRealisationFunctor Γ _),
    dualRealisationFunctor_comp_inv, Functor.id_comp, mapRealisationFunctor_mulEquiv_comp_symm]

theorem dilationToSceneFunctor_comp {V E : Type*} {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) :
    dilationToSceneFunctor hd Γ ⋙ sceneToDilationFunctor hd Γ =
      𝟭 (Realisation (dualHypergraph Γ) (DilationGroup d)) := by
  unfold sceneToDilationFunctor dilationToSceneFunctor
  rw [Functor.assoc, ← Functor.assoc (mapRealisationFunctor Γ _),
    mapRealisationFunctor_mulEquiv_symm_comp, Functor.id_comp, dualRealisationInvFunctor_comp]

/-- `sceneToDilationFunctor` maps a scene realisation $\rho_s(\Gamma)$ with vertices
$s(v) = [\alpha_v : -c_v]$ and polar hyperplanes $H_{-p_e}$ directly to the parallel-redrawing
realisation $\rho_r(\Gamma^*)$ with vertices $p_e$ and hyperplanes $\{\alpha_v \cdot x = c_v\}$
(L1402–1405). -/
theorem sceneToDilationFunctor_obj_sceneRealisation {V E : Type*} {d : ℕ} (hd : 1 ≤ d)
    (Γ : IncidenceHypergraph V E) (α : V → Fin d → ℝ) (c : V → ℝ)
    (hα : ∀ v : V, α v ≠ 0) (p : E → Fin d → ℝ) :
    (sceneToDilationFunctor hd Γ).obj
        (sceneRealisation Γ α (fun v ↦ -c v) hα (fun e ↦ -p e)) =
      parallelRedrawingRealisation (dualHypergraph Γ) p α c := by
  rw [sceneToDilationFunctor, Functor.comp_obj, mapRealisationFunctor_obj,
    dualRealisationFunctor_obj]
  apply Realisation.ext; funext x
  cases x with
  | inl e =>
    rw [dualRealisation_subgroup_inl, mapRealisation_subgroup, sceneRealisation_subgroup_inr,
      parallelRedrawingRealisation_subgroup_inl]
    exact map_sceneDilationIso_sceneHyperplaneStab hd (p e)
  | inr v =>
    rw [dualRealisation_subgroup_inr, mapRealisation_subgroup, sceneRealisation_subgroup_inl,
      parallelRedrawingRealisation_subgroup_inr]
    exact map_sceneDilationIso_scenePointStab hd (hα v)

end SceneDilationDuality

end Papers.arxiv_2305_07588
