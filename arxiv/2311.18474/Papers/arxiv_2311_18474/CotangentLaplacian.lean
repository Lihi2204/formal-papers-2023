module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.TriangleGeometry

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Surface Cotangent Laplacian, Discrete Conformal Energy, and Area Gradient

This module builds the closed-surface cotangent Laplacian $L(f)$, image area $A(f)$, discrete
conformal energy $E_C(f)$, difference Laplacian $D(f) = L(v) - L(f)$, Fréchet derivative
identities $\nabla_{\mathbf{f}} A(f) = L(f)\mathbf{f}$ and $\nabla_{\mathbf{f}} E_C(f) =
D(f)\mathbf{f}$, global non-negativity, conformal rigidity, and the regular spherical tetrahedron
witness on `DiscreteConformal.tetrahedronSurface`.

## Main declarations

* `faceArea`, `IsNonDegenerateEmbedding`, `isOpen_nonDegenerateEmbedding`, `IsUnitSphereMap`,
  `vertexGradCLM`: face areas, non-degeneracy openness, unit-sphere constraint, and vertex-wise
  gradient functionals.
* `cotWeight`, `cotLaplacian`, `cotLaplacian_isSymm`, `cotLaplacian_mulVec_one`,
  `sum_cotLaplacian_inner`: edge cotangent weights, symmetric zero-row-sum cotangent Laplacian
  $L(f)$, and quadratic form identity.
* `surfaceArea`, `discreteDirichletEnergy`, `discreteConformalEnergy`, `diffCotWeight`,
  `diffLaplacian`: surface area, Dirichlet/conformal energies, difference Laplacian, and
  $\mathrm{SO}(3)$ invariance.
* `surfaceArea_eq_dirichletEnergy`, `hasFDerivAt_surfaceArea`,
  `discreteConformalEnergy_eq_diffLaplacian`, `hasFDerivAt_discreteConformalEnergy`,
  `discreteConformalEnergy_nonneg`, `discreteConformalEnergy_eq_zero_of_cotWeight_eq`,
  `cotWeight_eq_of_discreteConformalEnergy_eq_zero`: image-area representation
  $A(f) = \frac{1}{2}\langle L(f)\mathbf{f}, \mathbf{f}\rangle$, gradients $\nabla_{\mathbf{f}}
  A(f) = L(f)\mathbf{f}$ and $\nabla_{\mathbf{f}} E_C(f) = D(f)\mathbf{f}$, energy
  non-negativity, and conformal rigidity.
* `regularSphericalTetrahedron`: regular spherical tetrahedron on
  `DiscreteConformal.tetrahedronSurface` inscribed in $\mathbb{S}^2$.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3 (`\label{sec:Hessian}`):
* `\label{opt:conformal}`, `\label{def:CE}`, `\label{def:L}`: `IsUnitSphereMap`, `cotWeight`,
  `cotLaplacian`, `surfaceArea`, `discreteDirichletEnergy`, `discreteConformalEnergy`.
* `\label{lemma:Af}`, `\label{eq:3cotf}`, `\label{eq:pfV}`: `surfaceArea_eq_dirichletEnergy`,
  `surfaceArea_eq_frob`, `hasFDerivAt_surfaceArea`, `fderiv_surfaceArea_apply`.
* `\label{eq:CE=D(f)}`, `\label{eq:pEpf}`, Remark 1: `diffCotWeight`, `diffLaplacian`,
  `discreteConformalEnergy_eq_diffLaplacian`, `hasFDerivAt_discreteConformalEnergy`,
  `discreteConformalEnergy_nonneg`, `discreteConformalEnergy_eq_zero_of_cotWeight_eq`,
  `cotWeight_eq_of_discreteConformalEnergy_eq_zero` (under explicit face non-degeneracy
  `IsNonDegenerateEmbedding T f`; note that the line after `\eqref{eq:3cotf}` writes $2|T_{ijk}|$
  for $2|f(T_{ijk})|$, and Remark 1 writes $D(f) = \mathbf{0}$ for $D(f^*) = \mathbf{0}$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18474

open scoped InnerProductSpace Matrix RealInnerProductSpace

section SurfaceHelpers

private lemma continuous_triArea_eval {V : Type*} (a b c : V) :
    Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ triArea (f a) (f b) (f c)) := by
  have ha : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ f a) := continuous_apply a
  have hb : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ f b) := continuous_apply b
  have hc : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ f c) := continuous_apply c
  have hcoord : ∀ (k : Fin 3)
      (g : (V → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)),
      Continuous g → Continuous (fun f ↦ g f k) :=
    fun k g hg ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hg
  have hab : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ f a - f b) := ha.sub hb
  have hbc : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ f b - f c) := hb.sub hc
  have hcomp : Continuous (fun f : V → EuclideanSpace ℝ (Fin 3) ↦
      EuclideanGeometry.euclideanCross (f a - f b) (f b - f c)) := by
    simp_rw [EuclideanGeometry.euclideanCross_apply]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simp only [cross_apply]
      exact ((hcoord 1 _ hab).mul (hcoord 2 _ hbc)).sub ((hcoord 2 _ hab).mul (hcoord 1 _ hbc))
    · simp only [cross_apply]
      exact ((hcoord 2 _ hab).mul (hcoord 0 _ hbc)).sub ((hcoord 0 _ hab).mul (hcoord 2 _ hbc))
    · simp only [cross_apply]
      exact ((hcoord 0 _ hab).mul (hcoord 1 _ hbc)).sub ((hcoord 1 _ hab).mul (hcoord 0 _ hbc))
  have heq : (fun f : V → EuclideanSpace ℝ (Fin 3) ↦ triArea (f a) (f b) (f c)) =
      fun f ↦ (1 / 2 : ℝ) * ‖EuclideanGeometry.euclideanCross (f a - f b) (f b - f c)‖ := by
    ext f; exact triArea_eq_norm_cross (f a) (f b) (f c)
  rw [heq]
  exact continuous_const.mul hcomp.norm

/-- Unit-sphere vertex constraint $\|\mathbf{f}_i\| = 1$ for all $i \in V$. -/
def IsUnitSphereMap {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i : V, ‖f i‖ = 1

lemma isUnitSphereMap_def {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) :
    IsUnitSphereMap f = ∀ i : V, ‖f i‖ = 1 := rfl

@[simp, grind =]
lemma isUnitSphereMap_iff {V : Type*} {f : V → EuclideanSpace ℝ (Fin 3)} :
    IsUnitSphereMap f ↔ ∀ i : V, ‖f i‖ = 1 := Iff.rfl

lemma IsUnitSphereMap.linearIsometry {V : Type*} {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsUnitSphereMap f) (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsUnitSphereMap (fun i ↦ U (f i)) := fun i ↦ by rw [U.norm_map]; exact hf i

lemma IsUnitSphereMap.specialOrthogonalGroup {V : Type*} {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsUnitSphereMap f) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsUnitSphereMap (rotateMap R.1 f) :=
  hf.linearIsometry (orthogonalLinearIsometry R.1 R.2.1)

/-- Continuous linear functional representing the vertex-wise inner product with a gradient
field `grad : V → EuclideanSpace ℝ (Fin 3)`: `df ↦ ∑ i : V, ⟪grad i, df i⟫_ℝ`. -/
noncomputable def vertexGradCLM {V : Type*} [Fintype V] (grad : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  ∑ i : V, (innerSL ℝ (grad i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) i)

@[simp]
lemma vertexGradCLM_apply {V : Type*} [Fintype V] (grad df : V → EuclideanSpace ℝ (Fin 3)) :
    vertexGradCLM grad df = ∑ i : V, ⟪grad i, df i⟫_ℝ := by
  simp [vertexGradCLM]

private lemma face_eq_triple_of_mem {V : Type*} [DecidableEq V] {F : Finset V} (hcard : F.card = 3)
    {i j k : V} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F) : ({i, j, k} : Finset V) = F := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hj
      · rcases Finset.mem_singleton.mp hx with rfl; exact hk
  · rw [hcard, Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_pair hkj.symm]

private lemma triDirichletEnergy_swap_left {V : Type*} (v f : V → EuclideanSpace ℝ (Fin 3))
    (a b c : V) :
    triDirichletEnergy (v b) (v a) (v c) (f b) (f a) (f c) =
      triDirichletEnergy (v a) (v b) (v c) (f a) (f b) (f c) := by
  simp only [triDirichletEnergy_def, triCotOpp_swap, norm_sub_rev]
  ring

private lemma triDirichletEnergy_cycle {V : Type*} (v f : V → EuclideanSpace ℝ (Fin 3))
    (a b c : V) :
    triDirichletEnergy (v b) (v c) (v a) (f b) (f c) (f a) =
      triDirichletEnergy (v a) (v b) (v c) (f a) (f b) (f c) := by
  simp only [triDirichletEnergy_def]
  ring

private lemma triDirichletEnergy_comp_perm {V : Type*} (v f : V → EuclideanSpace ℝ (Fin 3))
    (g₁ g₂ : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) (hσ : ∀ k : Fin 3, g₁ (σ k) = g₂ k) :
    triDirichletEnergy (v (g₁ 0)) (v (g₁ 1)) (v (g₁ 2))
        (f (g₁ 0)) (f (g₁ 1)) (f (g₁ 2)) =
      triDirichletEnergy (v (g₂ 0)) (v (g₂ 1)) (v (g₂ 2))
        (f (g₂ 0)) (f (g₂ 1)) (f (g₂ 2)) := by
  have hx0 := hσ 0; have hx1 := hσ 1; have hx2 := hσ 2
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  rw [← hx0, ← hx1, ← hx2]
  have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hfin (σ 0) with e0 | e0 | e0 <;>
    rcases hfin (σ 1) with e1 | e1 | e1 <;>
    rcases hfin (σ 2) with e2 | e2 | e2
  all_goals try exact absurd (e0.trans e1.symm) h01
  all_goals try exact absurd (e0.trans e2.symm) h02
  all_goals try exact absurd (e1.trans e2.symm) h12
  · rw [e0, e1, e2]
  · rw [e0, e1, e2]; exact ((triDirichletEnergy_cycle v f _ _ _).trans
      (triDirichletEnergy_swap_left v f _ _ _)).symm
  · rw [e0, e1, e2]; exact (triDirichletEnergy_swap_left v f _ _ _).symm
  · rw [e0, e1, e2]; exact (triDirichletEnergy_cycle v f _ _ _).symm
  · rw [e0, e1, e2]; exact ((triDirichletEnergy_cycle v f _ _ _).trans
      (triDirichletEnergy_cycle v f _ _ _)).symm
  · rw [e0, e1, e2]; exact ((triDirichletEnergy_swap_left v f _ _ _).trans
      (triDirichletEnergy_cycle v f _ _ _)).symm

end SurfaceHelpers

section SurfaceCotangentLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical unsigned Euclidean area $|f(F)|$ of a triangular face $F \in \mathcal{F}(M)$ under
vertex embedding $f : V \to \mathbb{R}^3$. -/
noncomputable def faceArea (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) : ℝ :=
  let g := DiscreteConformal.faceVerts F (T.face_card F hF)
  triArea (f (g 0)) (f (g 1)) (f (g 2))

lemma faceArea_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) :
    faceArea T f F hF =
      triArea (f (DiscreteConformal.faceVerts F (T.face_card F hF) 0))
        (f (DiscreteConformal.faceVerts F (T.face_card F hF) 1))
        (f (DiscreteConformal.faceVerts F (T.face_card F hF) 2)) := rfl

lemma faceArea_nonneg (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) :
    0 ≤ faceArea T f F hF := triArea_nonneg _ _ _

/-- `faceArea` agrees with `triArea` evaluated on any `Fin 3 ↪ V` embedding enumerating `F`. -/
theorem faceArea_eq_triArea (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {F : Finset V} (hF : F ∈ T.faces)
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = F) :
    faceArea T f F hF = triArea (f (g 0)) (f (g 1)) (f (g 2)) := by
  dsimp only [faceArea]
  exact DiscreteConformal.face_symmetric_eq (fun a b c ↦ triArea (f a) (f b) (f c))
    (fun a b c ↦ (triArea_swap_left (f a) (f b) (f c)).symm)
    (fun a b c ↦ (triArea_swap_right (f a) (f b) (f c)).symm)
    (DiscreteConformal.faceVerts F (T.face_card F hF)) g
    (DiscreteConformal.image_faceVerts F (T.face_card F hF)) hg

/-- `faceArea` on a triple `{i, j, k}` with pairwise distinct vertices equals
`triArea (f i) (f j) (f k)`. -/
lemma faceArea_triple (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hF : ({i, j, k} : Finset V) ∈ T.faces) :
    faceArea T f {i, j, k} hF = triArea (f i) (f j) (f k) := by
  let g : Fin 3 ↪ V :=
    ⟨![i, j, k], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hg : Finset.univ.image g = {i, j, k} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]
    tauto
  have h0 : g 0 = i := rfl; have h1 : g 1 = j := rfl; have h2 : g 2 = k := rfl
  rw [faceArea_eq_triArea T f hF g hg, h0, h1, h2]

lemma faceArea_linearIsometry (T : DiscreteConformal.TriangulatedSurface V)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) :
    faceArea T (fun i ↦ U (f i)) F hF = faceArea T f F hF :=
  triArea_linearIsometry U _ _ _

lemma faceArea_specialOrthogonalGroup (T : DiscreteConformal.TriangulatedSurface V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : V → EuclideanSpace ℝ (Fin 3))
    (F : Finset V) (hF : F ∈ T.faces) :
    faceArea T (rotateMap R.1 f) F hF = faceArea T f F hF :=
  faceArea_linearIsometry T (orthogonalLinearIsometry R.1 R.2.1) f F hF

/-- A vertex map `f : V → EuclideanSpace ℝ (Fin 3)` is non-degenerate on `T` if every
triangular face has strictly positive area. -/
def IsNonDegenerateEmbedding (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ F (hF : F ∈ T.faces), 0 < faceArea T f F hF

lemma isNonDegenerateEmbedding_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateEmbedding T f = ∀ F (hF : F ∈ T.faces), 0 < faceArea T f F hF := rfl

@[simp, grind =]
lemma isNonDegenerateEmbedding_iff {T : DiscreteConformal.TriangulatedSurface V}
    {f : V → EuclideanSpace ℝ (Fin 3)} :
    IsNonDegenerateEmbedding T f ↔ ∀ F (hF : F ∈ T.faces), 0 < faceArea T f F hF := Iff.rfl

lemma IsNonDegenerateEmbedding.tri {T : DiscreteConformal.TriangulatedSurface V}
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hF : ({i, j, k} : Finset V) ∈ T.faces) :
    IsNonDegenerateTri (f i) (f j) (f k) := by
  rw [isNonDegenerateTri_iff, ← faceArea_triple T f hij hik hjk hF]; exact hf {i, j, k} hF

lemma IsNonDegenerateEmbedding.linearIsometry {T : DiscreteConformal.TriangulatedSurface V}
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateEmbedding T (fun i ↦ U (f i)) := fun F hF ↦ by
  rw [faceArea_linearIsometry]; exact hf F hF

lemma IsNonDegenerateEmbedding.specialOrthogonalGroup {T : DiscreteConformal.TriangulatedSurface V}
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsNonDegenerateEmbedding T (rotateMap R.1 f) :=
  hf.linearIsometry (orthogonalLinearIsometry R.1 R.2.1)

/-- The set of non-degenerate embeddings is open in `V → EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_nonDegenerateEmbedding (T : DiscreteConformal.TriangulatedSurface V) :
    IsOpen {f : V → EuclideanSpace ℝ (Fin 3) | IsNonDegenerateEmbedding T f} := by
  have heq : {f : V → EuclideanSpace ℝ (Fin 3) | IsNonDegenerateEmbedding T f} =
      ⋂ F : {F : Finset V // F ∈ T.faces},
        {f : V → EuclideanSpace ℝ (Fin 3) | 0 < faceArea T f F.1 F.2} := by
    ext f; simp [isNonDegenerateEmbedding_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun F ↦ isOpen_lt continuous_const (continuous_triArea_eval _ _ _)

/-- Cotangent weight $w_{ij}(f) = \frac{1}{2}\sum_{k \in \mathrm{opp}(i, j)} c_{ij}(f)$ on edge
$\{i, j\} \in \mathcal{E}(M)$ (and `0` off $\mathcal{E}(M)$). -/
noncomputable def cotWeight (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) : ℝ :=
  if s(i, j) ∈ T.edges then
    ∑ k ∈ T.oppositeVerts i j, (1 / 2 : ℝ) * triCotOpp (f i) (f j) (f k)
  else 0

lemma cotWeight_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    cotWeight T f i j = if s(i, j) ∈ T.edges then
      ∑ k ∈ T.oppositeVerts i j, (1 / 2 : ℝ) * triCotOpp (f i) (f j) (f k) else 0 := rfl

lemma cotWeight_symm (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    cotWeight T f i j = cotWeight T f j i := by
  simp only [cotWeight_def, Sym2.eq_swap, T.oppositeVerts_symm]
  split_ifs with h
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [triCotOpp_swap]
  · rfl

@[simp]
lemma cotWeight_self (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    cotWeight T f i i = 0 := by simp [cotWeight_def, T.not_diag_mem_edges]

lemma cotWeight_eq_zero_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (h : s(i, j) ∉ T.edges) :
    cotWeight T f i j = 0 := by simp [cotWeight_def, h]

/-- Explicit two-opposite-triangle formula for the edge cotangent weight
$w_{ij}(f) = \frac{1}{2}\bigl(\cot\alpha_{ij}(f) + \cot\alpha_{ji}(f)\bigr)$. -/
theorem cotWeight_eq_of_opposite (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i j k l : V} (h : s(i, j) ∈ T.edges) (hkl : k ≠ l)
    (hfk : ({i, j, k} : Finset V) ∈ T.faces) (hfl : ({i, j, l} : Finset V) ∈ T.faces)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    cotWeight T f i j =
      (1 / 2 : ℝ) * (triCotOpp (f i) (f j) (f k) + triCotOpp (f i) (f j) (f l)) := by
  have hset : ({k, l} : Finset V) = T.oppositeVerts i j := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · refine ⟨{i, j, x}, (T.mem_incidentFaces_iff s(i, j) _).mpr ⟨hfk, fun v hv ↦ ?_⟩,
          Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, by simp⟩⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · rcases Finset.mem_singleton.mp hx with rfl
        refine ⟨{i, j, x}, (T.mem_incidentFaces_iff s(i, j) _).mpr ⟨hfl, fun v hv ↦ ?_⟩,
          Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, by simp⟩⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · rw [T.card_oppositeVerts h, Finset.card_pair hkl]
  rw [cotWeight_def, ite_eq_left h, ← hset, Finset.sum_pair hkl]; ring

lemma cotWeight_linearIsometry (T : DiscreteConformal.TriangulatedSurface V)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    cotWeight T (fun v ↦ U (f v)) i j = cotWeight T f i j := by
  simp only [cotWeight_def, triCotOpp_linearIsometry]

lemma cotWeight_specialOrthogonalGroup (T : DiscreteConformal.TriangulatedSurface V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : V → EuclideanSpace ℝ (Fin 3))
    (i j : V) :
    cotWeight T (rotateMap R.1 f) i j = cotWeight T f i j :=
  cotWeight_linearIsometry T (orthogonalLinearIsometry R.1 R.2.1) f i j

/-- Discrete cotangent Laplacian matrix $L(f) \in \mathbb{R}^{|V| \times |V|}$ of a vertex
embedding `f` on `T`. -/
noncomputable def cotLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ T.graph.neighborFinset i, cotWeight T f i k
    else -cotWeight T f i j

lemma cotLaplacian_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    cotLaplacian T f = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ T.graph.neighborFinset i, cotWeight T f i k
      else -cotWeight T f i j := rfl

lemma cotLaplacian_apply_diag (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    cotLaplacian T f i i = ∑ k ∈ T.graph.neighborFinset i, cotWeight T f i k := by
  simp [cotLaplacian_def]

lemma cotLaplacian_apply_diag_univ (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    cotLaplacian T f i i = ∑ k : V, cotWeight T f i k := by
  rw [cotLaplacian_apply_diag]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, T.graph_adj_iff] at hk
  exact cotWeight_eq_zero_of_notMem T f hk

lemma cotLaplacian_apply_offDiag (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) :
    cotLaplacian T f i j = -cotWeight T f i j := by simp [cotLaplacian_def, hij]

lemma cotLaplacian_apply_not_edge (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) (h : s(i, j) ∉ T.edges) :
    cotLaplacian T f i j = 0 := by
  rw [cotLaplacian_apply_offDiag T f hij, cotWeight_eq_zero_of_notMem T f h, neg_zero]

/-- Symmetry of the cotangent Laplacian matrix $L(f)^\top = L(f)$. -/
theorem cotLaplacian_isSymm (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    (cotLaplacian T f).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cotLaplacian_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, cotWeight_symm]

/-- Row sums of the cotangent Laplacian vanish: $L(f)\mathbf{1} = \mathbf{0}$. -/
theorem cotLaplacian_mulVec_one (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    cotLaplacian T f *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), cotLaplacian_apply_diag_univ]
  have hoff : ∑ j ∈ Finset.univ.erase i, cotLaplacian T f i j =
      -∑ j ∈ Finset.univ.erase i, cotWeight T f i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      cotLaplacian_apply_offDiag T f (Finset.ne_of_mem_erase hj).symm
  rw [hoff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cotWeight_self, zero_add,
    add_neg_cancel]

lemma cotLaplacian_mulVec_apply (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (x : V → ℝ) (i : V) :
    (cotLaplacian T f *ᵥ x) i = ∑ j : V, cotWeight T f i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), cotLaplacian_apply_diag_univ]
  have h1 : (∑ k : V, cotWeight T f i k) * x i =
      ∑ k ∈ Finset.univ.erase i, cotWeight T f i k * x i := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cotWeight_self, zero_mul,
      zero_add]
  have h2 : ∑ j ∈ Finset.univ.erase i, cotLaplacian T f i j * x j =
      -∑ j ∈ Finset.univ.erase i, cotWeight T f i j * x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [cotLaplacian_apply_offDiag T f (Finset.ne_of_mem_erase hj).symm, neg_mul]
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma sum_cotLaplacian_smul_inner (T : DiscreteConformal.TriangulatedSurface V)
    (f g h : V → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : V, ⟪∑ j : V, cotLaplacian T f i j • g j, h i⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i - h j⟫_ℝ := by
  have hrow : ∀ i : V,
      ∑ j : V, cotLaplacian T f i j • g j = ∑ j : V, cotWeight T f i j • (g i - g j) := by
    intro i; apply WithLp.ofLp_injective 2; ext c
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using
      cotLaplacian_mulVec_apply T f (fun v ↦ g v c) i
  simp_rw [hrow, sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hswap : ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i⟫_ℝ =
      ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, -h j⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cotWeight_symm T f i j, inner_neg_right, ← inner_neg_left, neg_sub]
  have hdouble : 2 * ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i⟫_ℝ =
      ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i - h j⟫_ℝ := by
    have h2 : 2 * ∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i⟫_ℝ =
        (∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i⟫_ℝ) +
          (∑ i : V, ∑ j : V, cotWeight T f i j * ⟪g i - g j, h i⟫_ℝ) := two_mul _
    rw [h2]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, ← inner_add_right, ← sub_eq_add_neg]
  linarith

/-- Quadratic form identity for the cotangent Laplacian:
$\sum_{i,j} [L(f)]_{ij} \langle g_i, g_j\rangle
= \frac{1}{2}\sum_{i,j} w_{ij}(f) \|g_i - g_j\|^2$. -/
theorem sum_cotLaplacian_inner (T : DiscreteConformal.TriangulatedSurface V)
    (f g : V → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : V, ∑ j : V, cotLaplacian T f i j * ⟪g i, g j⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotWeight T f i j * ‖g i - g j‖ ^ 2 := by
  have h := sum_cotLaplacian_smul_inner T f g g
  simp only [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]

lemma cotLaplacian_linearIsometry (T : DiscreteConformal.TriangulatedSurface V)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    cotLaplacian T (fun v ↦ U (f v)) = cotLaplacian T f := by
  ext i j; simp only [cotLaplacian_def, Matrix.of_apply, cotWeight_linearIsometry]

lemma cotLaplacian_specialOrthogonalGroup (T : DiscreteConformal.TriangulatedSurface V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : V → EuclideanSpace ℝ (Fin 3)) :
    cotLaplacian T (rotateMap R.1 f) = cotLaplacian T f :=
  cotLaplacian_linearIsometry T (orthogonalLinearIsometry R.1 R.2.1) f

/-- Total image area $A(f) = \sum_{F \in \mathcal{F}(M)} |f(F)|$ of the triangulation under $f$. -/
noncomputable def surfaceArea (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ F ∈ T.faces.attach, faceArea T f F.1 F.2

lemma surfaceArea_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    surfaceArea T f = ∑ F ∈ T.faces.attach, faceArea T f F.1 F.2 := rfl

lemma surfaceArea_nonneg (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ surfaceArea T f := Finset.sum_nonneg fun F _ ↦ faceArea_nonneg T f F.1 F.2

lemma surfaceArea_linearIsometry (T : DiscreteConformal.TriangulatedSurface V)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    surfaceArea T (fun v ↦ U (f v)) = surfaceArea T f := by
  simp only [surfaceArea_def, faceArea_linearIsometry]

lemma surfaceArea_specialOrthogonalGroup (T : DiscreteConformal.TriangulatedSurface V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : V → EuclideanSpace ℝ (Fin 3)) :
    surfaceArea T (rotateMap R.1 f) = surfaceArea T f :=
  surfaceArea_linearIsometry T (orthogonalLinearIsometry R.1 R.2.1) f

/-- Discrete Dirichlet energy $\frac{1}{2}\langle L(v)\mathbf{f}, \mathbf{f}\rangle$ of $f$
with respect to reference embedding $v$. -/
noncomputable def discreteDirichletEnergy (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪f i, f j⟫_ℝ

lemma discreteDirichletEnergy_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteDirichletEnergy T v f =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪f i, f j⟫_ℝ := rfl

lemma discreteDirichletEnergy_eq_frob (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteDirichletEnergy T v f =
      (1 / 2 : ℝ) * ((cotLaplacian T v * vertexMatrix f)ᵀ * vertexMatrix f).trace := by
  rw [discreteDirichletEnergy_def, trace_transpose_mul_vertexMatrix]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]

/-- Discrete conformal energy $E_C(f) = \frac{1}{2}\langle L(v)\mathbf{f}, \mathbf{f}\rangle - A(f)$
relative to reference embedding $v$. -/
noncomputable def discreteConformalEnergy (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  discreteDirichletEnergy T v f - surfaceArea T f

lemma discreteConformalEnergy_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy T v f = discreteDirichletEnergy T v f - surfaceArea T f := rfl

lemma discreteConformalEnergy_linearIsometry (T : DiscreteConformal.TriangulatedSurface V)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy T v (fun i ↦ U (f i)) = discreteConformalEnergy T v f := by
  simp only [discreteConformalEnergy_def, discreteDirichletEnergy_def, U.inner_map_map,
    surfaceArea_linearIsometry]

lemma discreteConformalEnergy_specialOrthogonalGroup (T : DiscreteConformal.TriangulatedSurface V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy T v (rotateMap R.1 f) = discreteConformalEnergy T v f :=
  discreteConformalEnergy_linearIsometry T (orthogonalLinearIsometry R.1 R.2.1) v f

private lemma sum_faces_orderedPairs_eq (T : DiscreteConformal.TriangulatedSurface V)
    (ψ : V → V → V → ℝ) (hψ : ∀ i j k, ψ i j k = ψ j i k) :
    ∑ F ∈ T.faces.attach,
        (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
         ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1)) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if s(i, j) ∈ T.edges then ∑ k ∈ T.oppositeVerts i j, ψ i j k else 0 := by
  have hface_id : ∀ F (hF : F ∈ T.faces),
      (let g := DiscreteConformal.faceVerts F (T.face_card F hF)
       2 * (ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1))) =
      ∑ i : V, ∑ j : V,
        if i ∈ F then if j ∈ F then if i ≠ j then
          ∑ k ∈ (F.erase i).erase j, ψ i j k else 0 else 0 else 0 := by
    intro F hF
    set g := DiscreteConformal.faceVerts F (T.face_card F hF)
    have hstep1 : ∀ i : V,
        (∑ j : V, if i ∈ F then if j ∈ F then if i ≠ j then
            ∑ k ∈ (F.erase i).erase j, ψ i j k else 0 else 0 else 0) =
          if i ∈ F then
            ∑ b : Fin 3, if i ≠ g b then ∑ k ∈ (F.erase i).erase (g b), ψ i (g b) k else 0
          else 0 := by
      intro i; split_ifs with hi
      · have hsub : (∑ j : V, if j ∈ F then
            if i ≠ j then ∑ k ∈ (F.erase i).erase j, ψ i j k else 0 else 0) =
            ∑ j ∈ F, if i ≠ j then ∑ k ∈ (F.erase i).erase j, ψ i j k else 0 :=
          (Finset.sum_subset (Finset.subset_univ F)
            (fun j _ hj ↦ ite_eq_right hj)).symm.trans
            (Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj)
        rw [hsub]
        exact (DiscreteConformal.sum_faceVerts_eq F (T.face_card F hF)
          (fun j ↦ if i ≠ j then ∑ k ∈ (F.erase i).erase j, ψ i j k else 0)).symm
      · simp
    simp_rw [hstep1]
    have hsub2 :
        ∑ i : V, (if i ∈ F then
            ∑ b : Fin 3, if i ≠ g b then ∑ k ∈ (F.erase i).erase (g b), ψ i (g b) k else 0
          else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          if g a ≠ g b then ∑ k ∈ (F.erase (g a)).erase (g b), ψ (g a) (g b) k else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi ↦ ite_eq_right hi),
        ← DiscreteConformal.sum_faceVerts_eq F (T.face_card F hF)]
      exact Finset.sum_congr rfl fun a _ ↦
        ite_eq_left (DiscreteConformal.faceVerts_mem F (T.face_card F hF) a)
    rw [hsub2]
    have h01 : g 0 ≠ g 1 := g.injective.ne (by decide)
    have h02 : g 0 ≠ g 2 := g.injective.ne (by decide)
    have h12 : g 1 ≠ g 2 := g.injective.ne (by decide)
    have her : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (F.erase (g a)).erase (g b) = {g c} := by
      intro a b c hab hac hbc
      have hcard := T.face_card F hF
      have hFeq : F = {g a, g b, g c} :=
        (face_eq_triple_of_mem hcard (g.injective.ne hab) (g.injective.ne hac.symm)
          (g.injective.ne hbc.symm) (DiscreteConformal.faceVerts_mem F hcard a)
          (DiscreteConformal.faceVerts_mem F hcard b)
          (DiscreteConformal.faceVerts_mem F hcard c)).symm
      ext x
      simp only [hFeq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxb, hxa, rfl | rfl | rfl⟩ <;> [contradiction; contradiction; rfl]
      · rintro rfl; exact ⟨g.injective.ne hbc.symm, g.injective.ne hac.symm, Or.inr (Or.inr rfl)⟩
    simp only [Fin.sum_univ_three, ne_self_iff_false, ↓reduceIte,
      ite_eq_left h01, ite_eq_left h02, ite_eq_left h12,
      ite_eq_left h01.symm, ite_eq_left h02.symm, ite_eq_left h12.symm,
      her 0 1 2 (by decide) (by decide) (by decide),
      her 0 2 1 (by decide) (by decide) (by decide),
      her 1 0 2 (by decide) (by decide) (by decide),
      her 1 2 0 (by decide) (by decide) (by decide),
      her 2 0 1 (by decide) (by decide) (by decide),
      her 2 1 0 (by decide) (by decide) (by decide),
      Finset.sum_singleton, hψ (g 1) (g 0) (g 2), hψ (g 0) (g 2) (g 1), hψ (g 2) (g 1) (g 0)]
    ring
  have htot :
      2 * ∑ F ∈ T.faces.attach,
          (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
           ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1)) =
        ∑ i : V, ∑ j : V,
          if s(i, j) ∈ T.edges then ∑ k ∈ T.oppositeVerts i j, ψ i j k else 0 := by
    rw [Finset.mul_sum]
    have hattach :
        (∑ F ∈ T.faces.attach, 2 *
          (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
           ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1))) =
        ∑ F ∈ T.faces.attach, ∑ i : V, ∑ j : V,
          if i ∈ F.1 then if j ∈ F.1 then if i ≠ j then
            ∑ k ∈ (F.1.erase i).erase j, ψ i j k else 0 else 0 else 0 :=
      Finset.sum_congr rfl fun F _ ↦ hface_id F.1 F.2
    rw [hattach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases he : s(i, j) ∈ T.edges
    · rw [ite_eq_left he]
      have hij : i ≠ j := T.ne_of_mem_edges he
      have hsub :
          (∑ F ∈ T.faces.attach,
            if i ∈ F.1 then if j ∈ F.1 then if i ≠ j then
              ∑ k ∈ (F.1.erase i).erase j, ψ i j k else 0 else 0 else 0) =
          ∑ F ∈ T.faces,
            if F ∈ T.incidentFaces s(i, j) then ∑ k ∈ (F.erase i).erase j, ψ i j k else 0 := by
        rw [← Finset.sum_attach (s := T.faces) (f := fun F ↦
          if F ∈ T.incidentFaces s(i, j) then ∑ k ∈ (F.erase i).erase j, ψ i j k else 0)]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        by_cases hinc : F.1 ∈ T.incidentFaces s(i, j)
        · have hmem := (T.mem_incidentFaces_iff s(i, j) F.1).mp hinc
          rw [ite_eq_left hinc, ite_eq_left (hmem.2 i (Sym2.mem_mk_left i j)),
            ite_eq_left (hmem.2 j (Sym2.mem_mk_right i j)), ite_eq_left hij]
        · rw [ite_eq_right hinc]
          by_cases hi : i ∈ F.1
          · rw [ite_eq_left hi]
            by_cases hj : j ∈ F.1
            · exact absurd ((T.mem_incidentFaces_iff s(i, j) F.1).mpr ⟨F.2, fun v hv ↦ by
                rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩) hinc
            · rw [ite_eq_right hj]
          · rw [ite_eq_right hi]
      rw [hsub, ← Finset.sum_filter]
      have hfilt : T.faces.filter (fun F ↦ F ∈ T.incidentFaces s(i, j)) =
          T.incidentFaces s(i, j) := by
        ext F; simp only [Finset.mem_filter, T.mem_incidentFaces_iff]; tauto
      rw [hfilt, DiscreteConformal.TriangulatedSurface.oppositeVerts_def]
      refine (Finset.sum_biUnion ?_).symm
      intro F₁ hF₁ F₂ hF₂ hFne
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
      have hF₁' := (T.mem_incidentFaces_iff s(i, j) F₁).mp hF₁
      have hF₂' := (T.mem_incidentFaces_iff s(i, j) F₂).mp hF₂
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk₁)
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk₁
      have h1 := face_eq_triple_of_mem (T.face_card F₁ hF₁'.1) hij hki hkj
        (hF₁'.2 i (Sym2.mem_mk_left i j)) (hF₁'.2 j (Sym2.mem_mk_right i j))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk₁))
      have h2 := face_eq_triple_of_mem (T.face_card F₂ hF₂'.1) hij hki hkj
        (hF₂'.2 i (Sym2.mem_mk_left i j)) (hF₂'.2 j (Sym2.mem_mk_right i j))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk₂))
      exact hFne (h1.symm.trans h2)
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun F _ ↦ ?_
      by_cases hi : i ∈ F.1
      · by_cases hj : j ∈ F.1
        · by_cases hij : i ≠ j
          · exact absurd (T.edge_mem_of_face F.1 F.2 i hi j hj hij) he
          · simp [hi, hj, hij]
        · simp [hi, hj]
      · simp [hi]
  linarith

private lemma discreteDirichletEnergy_eq_sum_faces (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteDirichletEnergy T v f = ∑ F ∈ T.faces.attach,
      (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
       triDirichletEnergy (v (g 0)) (v (g 1)) (v (g 2)) (f (g 0)) (f (g 1)) (f (g 2))) := by
  rw [discreteDirichletEnergy_def, sum_cotLaplacian_inner]
  have hin :
      (∑ i : V, ∑ j : V, cotWeight T v i j * ‖f i - f j‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if s(i, j) ∈ T.edges then
          ∑ k ∈ T.oppositeVerts i j, triCotOpp (v i) (v j) (v k) * ‖f i - f j‖ ^ 2
        else 0 := by
    have hterm : ∀ i j : V, cotWeight T v i j * ‖f i - f j‖ ^ 2 =
        (1 / 2 : ℝ) * (if s(i, j) ∈ T.edges then
          ∑ k ∈ T.oppositeVerts i j, triCotOpp (v i) (v j) (v k) * ‖f i - f j‖ ^ 2
        else 0) := by
      intro i j; rw [cotWeight_def]; split_ifs
      · rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · ring
    simp_rw [hterm, ← Finset.mul_sum]
  have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotWeight T v i j * ‖f i - f j‖ ^ 2) =
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if s(i, j) ∈ T.edges then
          ∑ k ∈ T.oppositeVerts i j, triCotOpp (v i) (v j) (v k) * ‖f i - f j‖ ^ 2
        else 0) := by rw [hin]; ring
  rw [h1, ← sum_faces_orderedPairs_eq T
    (fun i j k ↦ triCotOpp (v i) (v j) (v k) * ‖f i - f j‖ ^ 2)
    (fun i j k ↦ by rw [triCotOpp_swap, norm_sub_rev]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [triDirichletEnergy_def]; ring

/-- Image area representation $A(f) = \frac{1}{2}\langle L(f)\mathbf{f}, \mathbf{f}\rangle$
for any non-degenerate embedding $f$. -/
theorem surfaceArea_eq_dirichletEnergy (T : DiscreteConformal.TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    surfaceArea T f = discreteDirichletEnergy T f f := by
  rw [surfaceArea_def, discreteDirichletEnergy_eq_sum_faces]
  exact Finset.sum_congr rfl fun F _ ↦ triArea_eq_cot_sum (hf F.1 F.2)

/-- Frobenius matrix form of the image area identity:
$A(f) = \frac{1}{2}\mathrm{tr}\bigl((L(f)\mathbf{F})^\top \mathbf{F}\bigr)$. -/
theorem surfaceArea_eq_frob (T : DiscreteConformal.TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    surfaceArea T f =
      (1 / 2 : ℝ) * ((cotLaplacian T f * vertexMatrix f)ᵀ * vertexMatrix f).trace := by
  rw [surfaceArea_eq_dirichletEnergy T hf, discreteDirichletEnergy_eq_frob]

/-- Fréchet derivative of the image area $A(f)$ at a non-degenerate embedding $f$:
$\nabla_{\mathbf{f}} A(f) = L(f)\mathbf{f}$, i.e., the directional derivative along `df` is
$\sum_i \langle \sum_j [L(f)]_{ij} f_j, df_i \rangle$. -/
theorem hasFDerivAt_surfaceArea (T : DiscreteConformal.TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    HasFDerivAt (surfaceArea T)
      (vertexGradCLM (fun i ↦ ∑ j : V, cotLaplacian T f i j • f j)) f := by
  have hface : ∀ F ∈ T.faces.attach,
      HasFDerivAt (fun x : V → EuclideanSpace ℝ (Fin 3) ↦ faceArea T x F.1 F.2)
        (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
         ((innerSL ℝ (triAreaGradI (f (g 0)) (f (g 1)) (f (g 2)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 0)) +
          (innerSL ℝ (triAreaGradI (f (g 1)) (f (g 2)) (f (g 0)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 1))) +
          (innerSL ℝ (triAreaGradI (f (g 2)) (f (g 0)) (f (g 1)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 2))) f := by
    intro F _
    set g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
    exact hasFDerivAt_triArea_cross
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3))
        (g 0)).hasFDerivAt)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3))
        (g 1)).hasFDerivAt)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3))
        (g 2)).hasFDerivAt) (hf F.1 F.2)
  have hsum : HasFDerivAt (fun x : V → EuclideanSpace ℝ (Fin 3) ↦
        ∑ F ∈ T.faces.attach, faceArea T x F.1 F.2)
      (∑ F ∈ T.faces.attach,
        (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
         ((innerSL ℝ (triAreaGradI (f (g 0)) (f (g 1)) (f (g 2)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 0)) +
          (innerSL ℝ (triAreaGradI (f (g 1)) (f (g 2)) (f (g 0)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 1))) +
          (innerSL ℝ (triAreaGradI (f (g 2)) (f (g 0)) (f (g 1)))).comp
            (ContinuousLinearMap.proj (R := ℝ) (g 2)))) f :=
    HasFDerivAt.fun_sum hface
  refine hsum.congr_fderiv ?_
  ext df
  simp only [sum_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, vertexGradCLM_apply]
  have htri_eval : ∀ F ∈ T.faces.attach,
      (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
       ⟪triAreaGradI (f (g 0)) (f (g 1)) (f (g 2)), df (g 0)⟫_ℝ +
        ⟪triAreaGradI (f (g 1)) (f (g 2)) (f (g 0)), df (g 1)⟫_ℝ +
        ⟪triAreaGradI (f (g 2)) (f (g 0)) (f (g 1)), df (g 2)⟫_ℝ) =
      (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
       (1 / 2 : ℝ) * triCotOpp (f (g 0)) (f (g 1)) (f (g 2)) *
          ⟪f (g 0) - f (g 1), df (g 0) - df (g 1)⟫_ℝ +
        (1 / 2 : ℝ) * triCotOpp (f (g 1)) (f (g 2)) (f (g 0)) *
          ⟪f (g 1) - f (g 2), df (g 1) - df (g 2)⟫_ℝ +
        (1 / 2 : ℝ) * triCotOpp (f (g 2)) (f (g 0)) (f (g 1)) *
          ⟪f (g 2) - f (g 0), df (g 2) - df (g 0)⟫_ℝ) := by
    intro F _
    dsimp only
    rw [triAreaGradI_def, triAreaGradI_def, triAreaGradI_def]
    simp only [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_sub_right]; ring
  rw [Finset.sum_congr rfl htri_eval]
  have hpair := sum_faces_orderedPairs_eq T
    (fun i j k ↦ (1 / 2 : ℝ) * triCotOpp (f i) (f j) (f k) * ⟪f i - f j, df i - df j⟫_ℝ)
    (fun i j k ↦ by
      rw [triCotOpp_swap, show f j - f i = -(f i - f j) by abel,
        show df j - df i = -(df i - df j) by abel, inner_neg_neg])
  rw [hpair, sum_cotLaplacian_smul_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cotWeight_def]
  split_ifs with he
  · rw [Finset.sum_mul]
  · simp only [zero_mul]

lemma fderiv_surfaceArea_apply (T : DiscreteConformal.TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (df : V → EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (surfaceArea T) f df = ∑ i : V, ⟪∑ j : V, cotLaplacian T f i j • f j, df i⟫_ℝ := by
  rw [(hasFDerivAt_surfaceArea T hf).fderiv, vertexGradCLM_apply]

/-- Difference of edge cotangent weights $\tilde{w}_{ij} = w_{ij}(v) - w_{ij}(f)$. -/
noncomputable def diffCotWeight (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) : ℝ :=
  cotWeight T v i j - cotWeight T f i j

lemma diffCotWeight_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    diffCotWeight T v f i j = cotWeight T v i j - cotWeight T f i j := rfl

lemma diffCotWeight_symm (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    diffCotWeight T v f i j = diffCotWeight T v f j i := by
  simp only [diffCotWeight_def, cotWeight_symm]

/-- Difference Laplacian matrix $D(f) = L(v) - L(f)$. -/
noncomputable def diffLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : Matrix V V ℝ :=
  cotLaplacian T v - cotLaplacian T f

lemma diffLaplacian_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    diffLaplacian T v f = cotLaplacian T v - cotLaplacian T f := rfl

lemma diffLaplacian_apply_diag (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    diffLaplacian T v f i i = ∑ k ∈ T.graph.neighborFinset i, diffCotWeight T v f i k := by
  simp only [diffLaplacian_def, Matrix.sub_apply, cotLaplacian_apply_diag,
    diffCotWeight_def, Finset.sum_sub_distrib]

lemma diffLaplacian_apply_offDiag (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) :
    diffLaplacian T v f i j = -diffCotWeight T v f i j := by
  simp only [diffLaplacian_def, Matrix.sub_apply, cotLaplacian_apply_offDiag _ _ hij,
    diffCotWeight_def]; ring

lemma diffLaplacian_apply_not_edge (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) (h : s(i, j) ∉ T.edges) :
    diffLaplacian T v f i j = 0 := by
  simp [diffLaplacian_def, cotLaplacian_apply_not_edge _ _ hij h]

lemma diffLaplacian_isSymm (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    (diffLaplacian T v f).IsSymm := by
  rw [diffLaplacian_def, Matrix.IsSymm, Matrix.transpose_sub,
    (cotLaplacian_isSymm T v).eq, (cotLaplacian_isSymm T f).eq]

lemma diffLaplacian_mulVec_one (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    diffLaplacian T v f *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffLaplacian_def, Matrix.sub_mulVec, cotLaplacian_mulVec_one, cotLaplacian_mulVec_one,
    sub_zero]

/-- Representation of the discrete conformal energy via the difference Laplacian:
$E_C(f) = \frac{1}{2}\langle D(f)\mathbf{f}, \mathbf{f}\rangle$. -/
theorem discreteConformalEnergy_eq_diffLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) :
    discreteConformalEnergy T v f =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, diffLaplacian T v f i j * ⟪f i, f j⟫_ℝ := by
  rw [discreteConformalEnergy_def, surfaceArea_eq_dirichletEnergy T hf,
    discreteDirichletEnergy_def, discreteDirichletEnergy_def, diffLaplacian_def]
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

theorem discreteConformalEnergy_eq_diffLaplacian_frob
    (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) :
    discreteConformalEnergy T v f =
      (1 / 2 : ℝ) * ((diffLaplacian T v f * vertexMatrix f)ᵀ * vertexMatrix f).trace := by
  rw [discreteConformalEnergy_eq_diffLaplacian T v hf, trace_transpose_mul_vertexMatrix]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]

/-- Fréchet derivative of the discrete Dirichlet energy:
$\nabla_{\mathbf{f}} \left(\frac{1}{2}\langle L(v)\mathbf{f}, \mathbf{f}\rangle\right)
= L(v)\mathbf{f}$. -/
theorem hasFDerivAt_discreteDirichletEnergy (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (discreteDirichletEnergy T v)
      (vertexGradCLM (fun i ↦ ∑ j : V, cotLaplacian T v i j • f j)) f := by
  have hterm : ∀ i j : V,
      HasFDerivAt (fun x : V → EuclideanSpace ℝ (Fin 3) ↦ cotLaplacian T v i j * ⟪x i, x j⟫_ℝ)
        (cotLaplacian T v i j •
          ((fderivInnerCLM ℝ (f i, f j)).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) i).prod
              (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) j)))) f := fun i j ↦
    (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) i).hasFDerivAt).inner ℝ
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) j).hasFDerivAt)).const_mul
      (cotLaplacian T v i j)
  have hsum : HasFDerivAt (fun x : V → EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪x i, x j⟫_ℝ)
      ((1 / 2 : ℝ) • ∑ i : V, ∑ j : V, cotLaplacian T v i j •
        ((fderivInnerCLM ℝ (f i, f j)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) i).prod
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) j)))) f :=
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).const_mul (1 / 2 : ℝ)
  refine hsum.congr_fderiv ?_
  ext df
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, fderivInnerCLM_apply, smul_eq_mul, vertexGradCLM_apply]
  have hswap : ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪df i, f j⟫_ℝ =
      ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪f j, df i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  have hswap2 : ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪f i, df j⟫_ℝ =
      ∑ i : V, ∑ j : V, cotLaplacian T v i j * ⟪f j, df i⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : cotLaplacian T v j i = cotLaplacian T v i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (cotLaplacian_isSymm T v).eq i) j
    rw [hsymm]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hswap, hswap2]
  have hinner : ∀ i : V, ⟪∑ j : V, cotLaplacian T v i j • f j, df i⟫_ℝ =
      ∑ j : V, cotLaplacian T v i j * ⟪f j, df i⟫_ℝ := fun i ↦ by
    simp [sum_inner, inner_smul_left]
  simp_rw [hinner]; ring

/-- Fréchet derivative of the discrete conformal energy at a non-degenerate embedding $f$:
$\nabla_{\mathbf{f}} E_C(f) = D(f)\mathbf{f} = (L(v) - L(f))\mathbf{f}$. -/
theorem hasFDerivAt_discreteConformalEnergy (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) :
    HasFDerivAt (discreteConformalEnergy T v)
      (vertexGradCLM (fun i ↦ ∑ j : V, diffLaplacian T v f i j • f j)) f := by
  have h := (hasFDerivAt_discreteDirichletEnergy T v f).sub (hasFDerivAt_surfaceArea T hf)
  refine h.congr_fderiv ?_
  ext df
  simp only [sub_apply, vertexGradCLM_apply, diffLaplacian_def, Matrix.sub_apply, sub_smul,
    Finset.sum_sub_distrib, inner_sub_left]

lemma fderiv_discreteConformalEnergy_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) (df : V → EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (discreteConformalEnergy T v) f df =
      ∑ i : V, ⟪∑ j : V, diffLaplacian T v f i j • f j, df i⟫_ℝ := by
  rw [(hasFDerivAt_discreteConformalEnergy T v hf).fderiv, vertexGradCLM_apply]

/-- Global non-negativity of the discrete conformal energy $E_C(f) \ge 0$ for any
non-degenerate reference embedding $v$ and any target map $f$. -/
theorem discreteConformalEnergy_nonneg (T : DiscreteConformal.TriangulatedSurface V)
    {v : V → EuclideanSpace ℝ (Fin 3)} (hv : IsNonDegenerateEmbedding T v)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ discreteConformalEnergy T v f := by
  rw [discreteConformalEnergy_def, discreteDirichletEnergy_eq_sum_faces, surfaceArea_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun F _ ↦
    sub_nonneg.mpr (triArea_le_triDirichletEnergy (hv F.1 F.2) _ _ _)

/-- Conformal invariance remark: if `f` has the same edge cotangent weights as `v` and is
non-degenerate, then $D(f) = \mathbf{0}$ and $E_C(f) = 0$. -/
theorem discreteConformalEnergy_eq_zero_of_cotWeight_eq
    (T : DiscreteConformal.TriangulatedSurface V)
    {v f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (hcot : cotWeight T f = cotWeight T v) :
    diffLaplacian T v f = 0 ∧ discreteConformalEnergy T v f = 0 := by
  have hL : cotLaplacian T f = cotLaplacian T v := by
    ext i j; simp only [cotLaplacian_def, Matrix.of_apply, hcot]
  have hD : diffLaplacian T v f = 0 := by rw [diffLaplacian_def, hL, sub_self]
  refine ⟨hD, ?_⟩
  rw [discreteConformalEnergy_eq_diffLaplacian T v hf, hD]; simp

/-- Conversely, if both `v` and `f` are non-degenerate and $E_C(f) = 0$, then `f` and `v` have
identical corner cotangents on every face, hence identical edge cotangent weights and
$D(f) = \mathbf{0}$. -/
theorem cotWeight_eq_of_discreteConformalEnergy_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V)
    {v f : V → EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateEmbedding T v) (hf : IsNonDegenerateEmbedding T f)
    (hE : discreteConformalEnergy T v f = 0) :
    cotWeight T f = cotWeight T v ∧ diffLaplacian T v f = 0 := by
  rw [discreteConformalEnergy_def, discreteDirichletEnergy_eq_sum_faces, surfaceArea_def,
    ← Finset.sum_sub_distrib] at hE
  have hterm : ∀ F ∈ T.faces.attach,
      triDirichletEnergy (v (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 0))
          (v (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 1))
          (v (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 2))
          (f (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 0))
          (f (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 1))
          (f (DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2) 2)) -
        faceArea T f F.1 F.2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun F _ ↦
      sub_nonneg.mpr (triArea_le_triDirichletEnergy (hv F.1 F.2) _ _ _)).mp hE
  have hcot_triple : ∀ i j k : V, k ≠ i → k ≠ j → i ≠ j →
      ({i, j, k} : Finset V) ∈ T.faces →
      triCotOpp (f i) (f j) (f k) = triCotOpp (v i) (v j) (v k) := by
    intro i j k hki hkj hij hF
    let g : Fin 3 ↪ V :=
      ⟨![i, j, k], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [hki.symm, hkj.symm]⟩
    have hg : Finset.univ.image g = {i, j, k} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]
      tauto
    have hF0 := eq_of_sub_eq_zero (hterm ⟨{i, j, k}, hF⟩ (Finset.mem_attach _ _))
    obtain ⟨σ, hσ⟩ := DiscreteConformal.faceVerts_equiv_perm
      (DiscreteConformal.faceVerts {i, j, k} (T.face_card {i, j, k} hF)) g
      (DiscreteConformal.image_faceVerts {i, j, k} (T.face_card {i, j, k} hF)) hg
    have hperm := triDirichletEnergy_comp_perm v f
      (DiscreteConformal.faceVerts {i, j, k} (T.face_card {i, j, k} hF)) g σ hσ
    have h0 : g 0 = i := rfl; have h1 : g 1 = j := rfl; have h2 : g 2 = k := rfl
    have hA : faceArea T f {i, j, k} hF = triArea (f i) (f j) (f k) :=
      faceArea_triple T f hij hki.symm hkj.symm hF
    rw [hperm, h0, h1, h2, hA] at hF0
    exact ((triArea_eq_triDirichletEnergy_iff_cot (hv.tri hij hki.symm hkj.symm hF)
      (hf.tri hij hki.symm hkj.symm hF)).mp hF0.symm).2.2
  have hcot : cotWeight T f = cotWeight T v := by
    funext i j; rw [cotWeight_def, cotWeight_def]
    split_ifs with he
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hk
      obtain ⟨F, hFinc, hkF⟩ := hk
      have hFmem := (T.mem_incidentFaces_iff s(i, j) F).mp hFinc
      have hij : i ≠ j := T.ne_of_mem_edges he
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkF)
      have hkj : k ≠ j := Finset.ne_of_mem_erase hkF
      have hFeq := face_eq_triple_of_mem (T.face_card F hFmem.1) hij hki hkj
        (hFmem.2 i (Sym2.mem_mk_left i j)) (hFmem.2 j (Sym2.mem_mk_right i j))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkF))
      rw [hcot_triple i j k hki hkj hij (hFeq ▸ hFmem.1)]
    · rfl
  exact ⟨hcot, (discreteConformalEnergy_eq_zero_of_cotWeight_eq T hf hcot).1⟩

end SurfaceCotangentLaplacian

/-! ### Concrete Intended-Domain Witness: Regular Spherical Tetrahedron -/

section ConcreteWitness

/-- Regular tetrahedron inscribed in the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$
on the four vertices of `DiscreteConformal.tetrahedronSurface`. -/
noncomputable def regularSphericalTetrahedron : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  let s : ℝ := 1 / Real.sqrt 3
  ![WithLp.toLp 2 ![s, s, s],
    WithLp.toLp 2 ![s, -s, -s],
    WithLp.toLp 2 ![-s, s, -s],
    WithLp.toLp 2 ![-s, -s, s]]

/-- Every vertex of `regularSphericalTetrahedron` lies on the unit sphere $\mathbb{S}^2$. -/
theorem isUnitSphereMap_regularSphericalTetrahedron :
    IsUnitSphereMap regularSphericalTetrahedron := by
  intro i
  have h3sq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  fin_cases i <;>
    (simp [regularSphericalTetrahedron, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h3sq];
     norm_num)

private lemma triArea_regularSphericalTetrahedron {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
      (regularSphericalTetrahedron c) = 2 / Real.sqrt 3 := by
  have hsq_dist : ∀ i j : Fin 4, i ≠ j →
      ‖regularSphericalTetrahedron i - regularSphericalTetrahedron j‖ ^ 2 = 8 / 3 := by
    intro i j hij
    have hsq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [regularSphericalTetrahedron, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs];
         ring_nf; rw [hsq]; norm_num)
  have hinner_edge :
      ⟪regularSphericalTetrahedron a - regularSphericalTetrahedron b,
        regularSphericalTetrahedron b - regularSphericalTetrahedron c⟫_ℝ = -(4 / 3) := by
    have hpol : 2 * ⟪regularSphericalTetrahedron a - regularSphericalTetrahedron b,
          regularSphericalTetrahedron b - regularSphericalTetrahedron c⟫_ℝ =
        ‖regularSphericalTetrahedron a - regularSphericalTetrahedron c‖ ^ 2 -
          ‖regularSphericalTetrahedron a - regularSphericalTetrahedron b‖ ^ 2 -
          ‖regularSphericalTetrahedron b - regularSphericalTetrahedron c‖ ^ 2 := by
      have hsub : regularSphericalTetrahedron a - regularSphericalTetrahedron c =
          (regularSphericalTetrahedron a - regularSphericalTetrahedron b) +
            (regularSphericalTetrahedron b - regularSphericalTetrahedron c) := by abel
      rw [hsub, norm_add_sq_real]; ring
    rw [hsq_dist a c hac, hsq_dist a b hab, hsq_dist b c hbc] at hpol; linarith
  have hsq : (2 * triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
      (regularSphericalTetrahedron c)) ^ 2 = (4 / Real.sqrt 3) ^ 2 := by
    rw [triArea_sq_eq, hsq_dist a b hab, hsq_dist b c hbc, hinner_edge, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h2A : 2 * triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
      (regularSphericalTetrahedron c) = 4 / Real.sqrt 3 :=
    (sq_eq_sq₀ (mul_nonneg zero_le_two (triArea_nonneg _ _ _)) (by positivity)).mp hsq
  calc triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
        (regularSphericalTetrahedron c) =
        (2 * triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
          (regularSphericalTetrahedron c)) / 2 := by ring
    _ = (4 / Real.sqrt 3) / 2 := by rw [h2A]
    _ = 2 / Real.sqrt 3 := by ring

/-- `regularSphericalTetrahedron` is a non-degenerate embedding of
`DiscreteConformal.tetrahedronSurface`. -/
theorem isNonDegenerateEmbedding_regularSphericalTetrahedron :
    IsNonDegenerateEmbedding DiscreteConformal.tetrahedronSurface regularSphericalTetrahedron := by
  intro F hF
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    Finset.card_eq_three.mp (DiscreteConformal.tetrahedronSurface.face_card F hF)
  rw [faceArea_triple _ _ hab hac hbc hF, triArea_regularSphericalTetrahedron hab hac hbc]
  positivity

/-- The self-conformal energy of `regularSphericalTetrahedron` vanishes:
`discreteConformalEnergy DiscreteConformal.tetrahedronSurface regularSphericalTetrahedron
regularSphericalTetrahedron = 0`. -/
theorem discreteConformalEnergy_regularSphericalTetrahedron_self :
    discreteConformalEnergy DiscreteConformal.tetrahedronSurface
      regularSphericalTetrahedron regularSphericalTetrahedron = 0 :=
  (discreteConformalEnergy_eq_zero_of_cotWeight_eq DiscreteConformal.tetrahedronSurface
    isNonDegenerateEmbedding_regularSphericalTetrahedron rfl).2

end ConcreteWitness

end Papers.arxiv_2311_18474
