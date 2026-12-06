module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discrete Finite-Volume Divergence and Nested-Mesh Flux Cancellation

This module formalizes the lowest-order finite-volume discrete divergence operator, closed-domain
face pairing, dependent-subdivision wind restriction, and the nested-mesh interior face flux
cancellation theorem (Requirement 4) from Section 4.4 of Brown, Bendall, Boutle, Melvin, and
Shipway (`arXiv:2310.01255`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.discreteDiv`: Lowest-order finite-volume divergence operator
  $\bm{\nabla} \cdot : \mathbb{V}_u \to \mathbb{V}_\rho$.
- `Papers.arxiv_2310_01255.ClosedMeshPairing`,
  `Papers.arxiv_2310_01255.sum_discreteDiv_mul_volume_eq_zero`,
  `Papers.arxiv_2310_01255.periodicTwoCellMeshPairing`: Closed-domain discrete divergence theorem
  under antisymmetric shared-face fluxes and concrete two-cell witness.
- `Papers.arxiv_2310_01255.windRestrictionDep`,
  `Papers.arxiv_2310_01255.windRestrictionDep_prolongationDep`,
  `Papers.arxiv_2310_01255.windDep_varying_subdivision_witness`,
  `Papers.arxiv_2310_01255.NestedMeshFaces`,
  `Papers.arxiv_2310_01255.assembledFineArea`,
  `Papers.arxiv_2310_01255.assembledFineFlux`: Dependent-subdivision wind restriction,
  face-dependent wind reversibility (Property 1), and nested-mesh exterior/interior face partition.
- `Papers.arxiv_2310_01255.nestedMesh_interior_face_cancellation`,
  `Papers.arxiv_2310_01255.densityRestriction_fineDiv_eq_coarseDiv_windRestriction`: Commutation
  $\mathcal{A}_\rho[\bm{\nabla}\cdot\bm{F}_d] = \overline{\bm{\nabla}}\cdot\mathcal{A}_u[\bm{F}_d]$
  (Requirement 4) via pairwise cancellation of interior fine-face fluxes.
- `Papers.arxiv_2310_01255.unitSquareTwoByTwoMesh`,
  `Papers.arxiv_2310_01255.unitSquareTwoByTwoMesh_consistent_transport`: Concrete $2 \times 2$
  subdivided unit-square instantiation of Requirement 4.

## Source correspondence

- Section 4.3, Eq. (25) (`main.tex:544, 549`): Area-weighted wind restriction and prolongation
  with face-dependent subdivision counts $N_g$.
- Section 4.4, Eq. (31) and Requirement 4: Lowest-order divergence and interior-face cancellation.

## Formalization Notes

`windRestrictionDep` and `windProlongationDep` (from `ScalarAndWindOperators.lean`) jointly
formalize Section 4.3 with face-dependent subdivision counts $N_g(i, k, f)$ (`main.tex:544`).
-/

public section

namespace Papers.arxiv_2310_01255

section DiscreteDivergence

variable {α φ : Type*}

/-- Lowest-order finite-volume divergence operator $\bm{\nabla}\cdot : \mathbb{V}_u \to
\mathbb{V}_\rho$ (Section 4.4, Eq. (31)) dividing the sum of outward normal face fluxes over
faces `φ` of cell `c` by the cell volume `V c`. -/
@[expose]
noncomputable def discreteDiv [Fintype φ] (V : α → ℝ) (A : α → φ → ℝ) :
    (α → φ → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun u c := (1 / V c) * ∑ f : φ, u c f * A c f
  map_add' u v := by ext c; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r u := by ext c; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem discreteDiv_def [Fintype φ] (V : α → ℝ) (A : α → φ → ℝ) :
    (discreteDiv V A : (α → φ → ℝ) → (α → ℝ)) =
      fun u c => (1 / V c) * ∑ f : φ, u c f * A c f := rfl

@[simp]
theorem discreteDiv_apply [Fintype φ] (V : α → ℝ) (A : α → φ → ℝ)
    (u : α → φ → ℝ) (c : α) :
    discreteDiv V A u c = (V c)⁻¹ * ∑ f : φ, u c f * A c f := by
  simp [discreteDiv_def]

/-- Cell-integrated discrete divergence theorem (Section 4.4, Eq. (31)):
$(\bm{\nabla}\cdot\bm{u})|_c V_c = \sum_f u|_{c,f} A_{c,f}$ whenever `V c ≠ 0`. -/
theorem discreteDiv_mul_volume [Fintype φ] {V : α → ℝ} (A : α → φ → ℝ)
    (u : α → φ → ℝ) {c : α} (hV : V c ≠ 0) :
    discreteDiv V A u c * V c = ∑ f : φ, u c f * A c f := by
  simp only [discreteDiv_apply]
  field_simp [hV]

/-- Closed boundaryless finite-volume mesh face pairing:
every cell-face pair `(c, f) : α × φ` is paired with a distinct opposite cell-face `twin (c, f)`
via a fixed-point-free involution. -/
structure ClosedMeshPairing (α φ : Type*) where
  /-- Opposite cell-face sharing the same geometric interface. -/
  twin : α × φ → α × φ
  /-- Pairing is an involution (`twin (twin cf) = cf`). -/
  twin_involutive : Function.Involutive twin
  /-- No cell face is paired with itself (closed domain without boundary faces). -/
  twin_ne : ∀ cf : α × φ, twin cf ≠ cf

/-- Permutation of cell-face pairs induced by `ClosedMeshPairing.twin`. -/
@[expose]
def ClosedMeshPairing.twinEquiv (pairing : ClosedMeshPairing α φ) :
    (α × φ) ≃ (α × φ) :=
  pairing.twin_involutive.toPerm pairing.twin

@[simp]
theorem ClosedMeshPairing.twinEquiv_apply (pairing : ClosedMeshPairing α φ) (cf : α × φ) :
    pairing.twinEquiv cf = pairing.twin cf := rfl

/-- Discrete global divergence theorem on a closed domain: if shared faces have equal areas and
opposite outward normal wind components, the volume-weighted sum of `discreteDiv V A u` vanishes
identically. -/
theorem sum_discreteDiv_mul_volume_eq_zero [Fintype α] [Fintype φ]
    (pairing : ClosedMeshPairing α φ) {V : α → ℝ} (hV : ∀ c : α, V c ≠ 0)
    {A : α → φ → ℝ}
    (hA : ∀ cf : α × φ, A (pairing.twin cf).1 (pairing.twin cf).2 = A cf.1 cf.2)
    {u : α → φ → ℝ}
    (hu : ∀ cf : α × φ, u (pairing.twin cf).1 (pairing.twin cf).2 = -u cf.1 cf.2) :
    ∑ c : α, discreteDiv V A u c * V c = 0 := by
  have hcell :
      ∑ c : α, discreteDiv V A u c * V c = ∑ cf : α × φ, u cf.1 cf.2 * A cf.1 cf.2 := by
    simp_rw [fun c => discreteDiv_mul_volume A u (hV c)]
    exact (Fintype.sum_prod_type (fun cf : α × φ => u cf.1 cf.2 * A cf.1 cf.2)).symm
  rw [hcell]
  set S : ℝ := ∑ cf : α × φ, u cf.1 cf.2 * A cf.1 cf.2
  have hswap :
      ∑ cf : α × φ, u (pairing.twin cf).1 (pairing.twin cf).2 *
        A (pairing.twin cf).1 (pairing.twin cf).2 = S :=
    Equiv.sum_comp pairing.twinEquiv (fun cf : α × φ => u cf.1 cf.2 * A cf.1 cf.2)
  have hneg :
      ∑ cf : α × φ, u (pairing.twin cf).1 (pairing.twin cf).2 *
        A (pairing.twin cf).1 (pairing.twin cf).2 = -S := by
    simp_rw [hu, hA, neg_mul, Finset.sum_neg_distrib]
    rfl
  linarith

/-- Non-vacuous concrete `ClosedMeshPairing` on a two-cell periodic loop (`Fin 2` cells,
`Fin 2` faces per cell). -/
@[expose]
def periodicTwoCellMeshPairing : ClosedMeshPairing (Fin 2) (Fin 2) where
  twin cf := (cf.1 + 1, cf.2 + 1)
  twin_involutive := by
    intro ⟨c, f⟩
    fin_cases c <;> fin_cases f <;> rfl
  twin_ne := by
    intro ⟨c, f⟩
    fin_cases c <;> fin_cases f <;> decide

theorem periodicTwoCellMeshPairing_twin_ne (cf : Fin 2 × Fin 2) :
    periodicTwoCellMeshPairing.twin cf ≠ cf :=
  periodicTwoCellMeshPairing.twin_ne cf

end DiscreteDivergence

section NestedMeshConsistentTransport

variable {ι κ φ φ_f : Type*}

/-- Dependent-subdivision wind restriction operator $\mathcal{A}_u$ (Section 4.3, Eq. (25), and
Section 4.4) allowing each coarse face `(i, k, f)` to subdivide into `N_g i k f` exterior fine
faces while ignoring interior faces `ι_int`. -/
@[expose]
noncomputable def windRestrictionDep {N_g : ι → κ → φ → ℕ} {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) :
    (((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
      ((i : ι) → (k : κ) → ι_int i k → ℝ)) →ₗ[ℝ] (ι → κ → φ → ℝ) where
  toFun uHat i k f := (1 / Ac i k f) * ∑ g : Fin (N_g i k f), uHat.1 i k f g * Af i k f g
  map_add' uHat vHat := by ext i k f; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c uHat := by ext i k f; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem windRestrictionDep_def {N_g : ι → κ → φ → ℕ} {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) :
    (windRestrictionDep (ι_int := ι_int) Ac Af :
      (((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
        ((i : ι) → (k : κ) → ι_int i k → ℝ)) → (ι → κ → φ → ℝ)) =
      fun uHat i k f => (1 / Ac i k f) * ∑ g : Fin (N_g i k f), uHat.1 i k f g * Af i k f g := rfl

@[simp]
theorem windRestrictionDep_apply {N_g : ι → κ → φ → ℕ} {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (uHat : ((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
      ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (i : ι) (k : κ) (f : φ) :
    windRestrictionDep Ac Af uHat i k f =
      (Ac i k f)⁻¹ * ∑ g : Fin (N_g i k f), uHat.1 i k f g * Af i k f g := by
  simp [windRestrictionDep_def]

/-- Coarse face-flux conservation for `windRestrictionDep` when `Ac i k f ≠ 0`. -/
theorem windRestrictionDep_flux_conservation {N_g : ι → κ → φ → ℕ} {ι_int : ι → κ → Type*}
    {Ac : ι → κ → φ → ℝ} (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (uHat : ((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
      ((i : ι) → (k : κ) → ι_int i k → ℝ))
    {i : ι} {k : κ} {f : φ} (hAc : Ac i k f ≠ 0) :
    windRestrictionDep Ac Af uHat i k f * Ac i k f =
      ∑ g : Fin (N_g i k f), uHat.1 i k f g * Af i k f g := by
  simp only [windRestrictionDep_apply]
  field_simp [hAc]

/-- When `N_g` is uniform across all coarse faces, `windRestrictionDep` agrees with
`windRestriction`. -/
theorem windRestrictionDep_eq_windRestriction_of_const {N_g : ℕ}
    {ι_int : ι → κ → Type*} {ι_intFlat : Type*}
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (uExt : ι → κ → φ → Fin N_g → ℝ)
    (uInt : (i : ι) → (k : κ) → ι_int i k → ℝ)
    (uIntFlat : ι_intFlat → ℝ) :
    windRestrictionDep (N_g := fun _ _ _ => N_g) Ac Af (uExt, uInt) =
      windRestriction Ac Af (uExt, uIntFlat) := by
  ext i k f
  simp [windRestrictionDep_apply, windRestriction_apply]

/-- Property 1 (reversibility) for face-dependent wind mapping (Section 4.3, `main.tex:544, 566`):
`windRestrictionDep` is a left inverse to `windProlongationDep` for any interior interpolation
`interpInt` whenever `0 < N_g i k f` and face areas are nonzero. -/
theorem windRestrictionDep_prolongationDep {N_g : ι → κ → φ → ℕ} {ι_int : ι → κ → Type*}
    {Ac : ι → κ → φ → ℝ} {Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ}
    (hNg : ∀ i k f, 0 < N_g i k f)
    (hAc : ∀ i k f, Ac i k f ≠ 0)
    (hAf : ∀ i k f g, Af i k f g ≠ 0)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (u : ι → κ → φ → ℝ) :
    windRestrictionDep Ac Af (windProlongationDep N_g Ac Af interpInt u) = u := by
  ext i k f
  have hAcikf := hAc i k f
  simp only [windRestrictionDep_apply]
  rw [windProlongationDep_ext_flux_conservation Ac interpInt u (hNg i k f) (hAf i k f)]
  field_simp [hAcikf]

/-- Non-degenerate concrete instantiation of `windProlongationDep` and `windRestrictionDep` where
the exterior sub-face count `N_g i k f` varies across faces and horizontal columns (`Fin 2 × Fin 2`
cells, `Fin 4` faces). -/
theorem windDep_varying_subdivision_witness :
    let N_g : Fin 2 → Fin 2 → Fin 4 → ℕ := fun i _ f =>
      if f = 0 then 2 else if f = 1 then (if i = 0 then 3 else 4) else if f = 2 then 1 else 2
    let Ac : Fin 2 → Fin 2 → Fin 4 → ℝ := fun _ _ f => (f.val : ℝ) + 1
    let Af : (i : Fin 2) → (k : Fin 2) → (f : Fin 4) → Fin (N_g i k f) → ℝ :=
      fun i k f _ => Ac i k f / (N_g i k f : ℝ)
    let interpInt : (Fin 2 → Fin 2 → Fin 4 → ℝ) →ₗ[ℝ]
        ((i : Fin 2) → (k : Fin 2) → Fin 4 → ℝ) := quadCellInteriorWindInterp
    let u : Fin 2 → Fin 2 → Fin 4 → ℝ := fun i k f =>
      (i.val : ℝ) + 2 * (k.val : ℝ) + (f.val : ℝ) + 1
    N_g 0 0 0 ≠ N_g 0 0 1 ∧ N_g 0 0 1 ≠ N_g 1 0 1 ∧ N_g 0 0 2 ≠ N_g 0 0 0 ∧
      windRestrictionDep Ac Af (windProlongationDep N_g Ac Af interpInt u) = u ∧
      (∀ i k f, ∑ g : Fin (N_g i k f),
        (windProlongationDep N_g Ac Af interpInt u).1 i k f g * Af i k f g =
        u i k f * Ac i k f) := by
  intro N_g Ac Af interpInt u
  have hNg : ∀ i k f, 0 < N_g i k f := by
    intro i k f
    fin_cases i <;> fin_cases k <;> fin_cases f <;> decide
  have hAc : ∀ i k f, Ac i k f ≠ 0 := by
    intro i k f
    have : (0 : ℝ) < (f.val : ℝ) + 1 := by positivity
    exact this.ne'
  have hAf : ∀ i k f g, Af i k f g ≠ 0 := by
    intro i k f g
    have hNgPos : (0 : ℝ) < (N_g i k f : ℝ) := Nat.cast_pos.mpr (hNg i k f)
    have hAcPos : 0 < Ac i k f := by dsimp [Ac]; positivity
    exact (div_pos hAcPos hNgPos).ne'
  refine ⟨by decide, by decide, by decide,
    windRestrictionDep_prolongationDep hNg hAc hAf interpInt u,
    fun i k f => windProlongationDep_ext_flux_conservation Ac interpInt u (hNg i k f) (hAf i k f)⟩

/-- Nested fine-mesh geometry inside each coarse cell `(i, k)`
(Section 4.4, `main.tex:628-634`): each fine cell `j : Fin nJ` has local
faces `φ_f`, partitioned bijectively via `faceEquiv i k` into exterior fine faces
`⟨f, g⟩` lying on coarse face `f` and oriented interior fine faces `(e, side)` shared by two
nested fine cells inside `(i, k)`. -/
structure NestedMeshFaces (ι κ φ φ_f : Type*) where
  /-- Number of fine cells nested inside each coarse cell. -/
  nJ : ℕ
  /-- Every coarse cell contains at least one nested fine cell. -/
  hNj : 0 < nJ
  /-- Number of exterior fine faces subdividing coarse face `(i, k, f)`. -/
  nG : ι → κ → φ → ℕ
  /-- Every coarse face is subdivided into at least one exterior fine face. -/
  hNg : ∀ i k f, 0 < nG i k f
  /-- Index type of interior fine faces strictly inside coarse cell `(i, k)`. -/
  intFaces : ι → κ → Type*
  /-- Finiteness of interior fine faces inside each coarse cell `(i, k)`. -/
  instFintypeInt : ∀ i k, Fintype (intFaces i k)
  /-- Coarse cell volumes $\int_{e_i^k}\mathrm{d}V$. -/
  Vc : ι → κ → ℝ
  /-- Nested fine cell volumes $\int_{\widehat{e}_{i,j}^k}\mathrm{d}V$. -/
  Vf : ι → κ → Fin nJ → ℝ
  /-- Coarse cell face areas $\int_{\overline{\Gamma}_{i,f}^k}\mathrm{d}A$. -/
  Ac : ι → κ → φ → ℝ
  /-- Exterior fine cell face areas $\int_{\Gamma_{i,f}^{k,g}}\mathrm{d}A$. -/
  Af : (i : ι) → (k : κ) → (f : φ) → Fin (nG i k f) → ℝ
  /-- Interior fine cell face areas inside coarse cell `(i, k)`. -/
  Aint : (i : ι) → (k : κ) → intFaces i k → ℝ
  /-- Partition of all fine cell faces `(j, ff)` inside `(i, k)` into exterior fine faces
  `Σ f, Fin (nG i k f)` and two-sided oriented interior faces `intFaces i k × Bool`. -/
  faceEquiv : (i : ι) → (k : κ) →
    (Fin nJ × φ_f) ≃ ((Σ f : φ, Fin (nG i k f)) ⊕ (intFaces i k × Bool))

/-- Local `Fintype` instance on interior fine faces inside a `NestedMeshFaces` coarse cell. -/
local instance instNestedMeshFacesInt {mesh : NestedMeshFaces ι κ φ φ_f} {i : ι} {k : κ} :
    Fintype (mesh.intFaces i k) :=
  mesh.instFintypeInt i k

/-- Fine-cell face area field on `(j, ff)` assembled from exterior areas `mesh.Af` and interior
areas `mesh.Aint` via `mesh.faceEquiv`. -/
@[expose]
def assembledFineArea (mesh : NestedMeshFaces ι κ φ φ_f) :
    (i : ι) → (k : κ) → Fin mesh.nJ → φ_f → ℝ :=
  fun i k j ff =>
    match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => mesh.Af i k fg.1 fg.2
    | Sum.inr es => mesh.Aint i k es.1

theorem assembledFineArea_def (mesh : NestedMeshFaces ι κ φ φ_f) :
    assembledFineArea mesh = fun i k j ff =>
      match mesh.faceEquiv i k (j, ff) with
      | Sum.inl fg => mesh.Af i k fg.1 fg.2
      | Sum.inr es => mesh.Aint i k es.1 := rfl

@[simp]
theorem assembledFineArea_apply_inl
    (mesh : NestedMeshFaces ι κ φ φ_f) {i : ι} {k : κ} {j : Fin mesh.nJ} {ff : φ_f}
    {fg : Σ f : φ, Fin (mesh.nG i k f)} (h : mesh.faceEquiv i k (j, ff) = Sum.inl fg) :
    assembledFineArea mesh i k j ff = mesh.Af i k fg.1 fg.2 := by
  change (match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => mesh.Af i k fg.1 fg.2 | Sum.inr es => mesh.Aint i k es.1) = _
  rw [h]

@[simp]
theorem assembledFineArea_apply_inr
    (mesh : NestedMeshFaces ι κ φ φ_f) {i : ι} {k : κ} {j : Fin mesh.nJ} {ff : φ_f}
    {es : mesh.intFaces i k × Bool} (h : mesh.faceEquiv i k (j, ff) = Sum.inr es) :
    assembledFineArea mesh i k j ff = mesh.Aint i k es.1 := by
  change (match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => mesh.Af i k fg.1 fg.2 | Sum.inr es => mesh.Aint i k es.1) = _
  rw [h]

/-- Fine-cell outward normal wind field on `(j, ff)` assembled from exterior fine-face winds
`uExt` and oriented interior fine-face winds `uInt` (`+uInt` on `false`, `-uInt` on `true`). -/
@[expose]
def assembledFineFlux (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ) :
    (i : ι) → (k : κ) → Fin mesh.nJ → φ_f → ℝ :=
  fun i k j ff =>
    match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => uExt i k fg.1 fg.2
    | Sum.inr es => if es.2 then -uInt i k es.1 else uInt i k es.1

theorem assembledFineFlux_def (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ) :
    assembledFineFlux mesh uExt uInt = fun i k j ff =>
      match mesh.faceEquiv i k (j, ff) with
      | Sum.inl fg => uExt i k fg.1 fg.2
      | Sum.inr es => if es.2 then -uInt i k es.1 else uInt i k es.1 := rfl

@[simp]
theorem assembledFineFlux_apply_inl
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ)
    {i : ι} {k : κ} {j : Fin mesh.nJ} {ff : φ_f}
    {fg : Σ f : φ, Fin (mesh.nG i k f)} (h : mesh.faceEquiv i k (j, ff) = Sum.inl fg) :
    assembledFineFlux mesh uExt uInt i k j ff = uExt i k fg.1 fg.2 := by
  change (match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => uExt i k fg.1 fg.2
    | Sum.inr es => if es.2 then -uInt i k es.1 else uInt i k es.1) = _
  rw [h]

@[simp]
theorem assembledFineFlux_apply_inr_false
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ)
    {i : ι} {k : κ} {j : Fin mesh.nJ} {ff : φ_f}
    {e : mesh.intFaces i k} (h : mesh.faceEquiv i k (j, ff) = Sum.inr (e, false)) :
    assembledFineFlux mesh uExt uInt i k j ff = uInt i k e := by
  change (match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => uExt i k fg.1 fg.2
    | Sum.inr es => if es.2 then -uInt i k es.1 else uInt i k es.1) = _
  rw [h]; rfl

@[simp]
theorem assembledFineFlux_apply_inr_true
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ)
    {i : ι} {k : κ} {j : Fin mesh.nJ} {ff : φ_f}
    {e : mesh.intFaces i k} (h : mesh.faceEquiv i k (j, ff) = Sum.inr (e, true)) :
    assembledFineFlux mesh uExt uInt i k j ff = -uInt i k e := by
  change (match mesh.faceEquiv i k (j, ff) with
    | Sum.inl fg => uExt i k fg.1 fg.2
    | Sum.inr es => if es.2 then -uInt i k es.1 else uInt i k es.1) = _
  rw [h]; rfl

/-- Pairwise cancellation of opposite interior fine-face fluxes inside coarse cell `(i, k)`
(Section 4.4, `main.tex:631`). -/
theorem nestedMesh_interior_face_cancellation
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ) (i : ι) (k : κ) :
    ∑ es : mesh.intFaces i k × Bool,
      (if es.2 then -uInt i k es.1 else uInt i k es.1) * mesh.Aint i k es.1 = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [neg_add_cancel (uInt i k e * mesh.Aint i k e)]

/-- Volume-integrated fine divergence inside coarse cell `(i, k)` equals coarse face-flux sum
(Section 4.4, `main.tex:628-634`). -/
theorem nestedMesh_fineDiv_sum_eq_coarseDiv_mul_volume [Fintype φ] [Fintype φ_f]
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ)
    {i : ι} {k : κ} (hVf : ∀ j : Fin mesh.nJ, mesh.Vf i k j ≠ 0)
    (hAc : ∀ f : φ, mesh.Ac i k f ≠ 0) :
    ∑ j : Fin mesh.nJ,
      discreteDiv (mesh.Vf i k) (assembledFineArea mesh i k)
        (assembledFineFlux mesh uExt uInt i k) j * mesh.Vf i k j =
      ∑ f : φ, windRestrictionDep mesh.Ac mesh.Af (uExt, uInt) i k f * mesh.Ac i k f := by
  simp_rw [fun j => discreteDiv_mul_volume (assembledFineArea mesh i k)
    (assembledFineFlux mesh uExt uInt i k) (hVf j)]
  rw [← Fintype.sum_prod_type' (fun j ff =>
    assembledFineFlux mesh uExt uInt i k j ff * assembledFineArea mesh i k j ff)]
  let g : ((Σ f : φ, Fin (mesh.nG i k f)) ⊕ (mesh.intFaces i k × Bool)) → ℝ := fun s =>
    match s with
    | Sum.inl fg => uExt i k fg.1 fg.2 * mesh.Af i k fg.1 fg.2
    | Sum.inr es => (if es.2 then -uInt i k es.1 else uInt i k es.1) * mesh.Aint i k es.1
  have hreidx :
      ∑ jf : Fin mesh.nJ × φ_f,
        assembledFineFlux mesh uExt uInt i k jf.1 jf.2 *
          assembledFineArea mesh i k jf.1 jf.2 =
      ∑ jf : Fin mesh.nJ × φ_f, g (mesh.faceEquiv i k jf) := by
    refine Finset.sum_congr rfl (fun jf _ => ?_)
    dsimp only [g, assembledFineFlux_def, assembledFineArea_def]
    cases mesh.faceEquiv i k jf <;> rfl
  rw [hreidx, Equiv.sum_comp (mesh.faceEquiv i k) g, Fintype.sum_sum_type]
  dsimp only [g]
  rw [nestedMesh_interior_face_cancellation, add_zero, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  exact (windRestrictionDep_flux_conservation mesh.Af (uExt, uInt) (hAc f)).symm

/-- Requirement 4 (Section 4.4, Eq. (25) and `main.tex:619-636`): on any nested mesh decomposition
with nonzero fine cell volumes and coarse face areas, density restriction commutes with discrete
divergence: $\mathcal{A}_\rho[\bm{\nabla}\cdot\bm{F}_d] =
\overline{\bm{\nabla}}\cdot\mathcal{A}_u[\bm{F}_d]$. -/
theorem densityRestriction_fineDiv_eq_coarseDiv_windRestriction [Fintype φ] [Fintype φ_f]
    (mesh : NestedMeshFaces ι κ φ φ_f)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.nG i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.intFaces i k → ℝ)
    (hVf : ∀ i k j, mesh.Vf i k j ≠ 0)
    (hAc : ∀ i k f, mesh.Ac i k f ≠ 0)
    (i : ι) (k : κ) :
    densityRestriction mesh.Vc mesh.Vf
      (fun i' k' j => discreteDiv (mesh.Vf i' k') (assembledFineArea mesh i' k')
        (assembledFineFlux mesh uExt uInt i' k') j) i k =
      discreteDiv (fun ik : ι × κ => mesh.Vc ik.1 ik.2) (fun ik : ι × κ => mesh.Ac ik.1 ik.2)
        (fun ik : ι × κ =>
          windRestrictionDep mesh.Ac mesh.Af (uExt, uInt) ik.1 ik.2) (i, k) := by
  have hsum := nestedMesh_fineDiv_sum_eq_coarseDiv_mul_volume mesh uExt uInt (hVf i k) (hAc i k)
  have hterm :
      ∑ j : Fin mesh.nJ,
        discreteDiv (mesh.Vf i k) (assembledFineArea mesh i k)
          (assembledFineFlux mesh uExt uInt i k) j * mesh.Vf i k j =
        ∑ j : Fin mesh.nJ,
          (mesh.Vf i k j)⁻¹ *
            (∑ f : φ_f, assembledFineFlux mesh uExt uInt i k j f *
              assembledFineArea mesh i k j f) * mesh.Vf i k j := by
    simp only [discreteDiv_apply]
  simp only [densityRestriction_apply, discreteDiv_apply]
  rw [← hterm, hsum]

private def twoByTwoFaceToSum :
    Fin 4 × Fin 4 → (Σ _ : Fin 4, Fin 2) ⊕ (Fin 4 × Bool)
  | (0, 0) => Sum.inl ⟨0, 0⟩
  | (1, 0) => Sum.inl ⟨0, 1⟩
  | (1, 1) => Sum.inl ⟨1, 0⟩
  | (2, 1) => Sum.inl ⟨1, 1⟩
  | (3, 2) => Sum.inl ⟨2, 0⟩
  | (2, 2) => Sum.inl ⟨2, 1⟩
  | (0, 3) => Sum.inl ⟨3, 0⟩
  | (3, 3) => Sum.inl ⟨3, 1⟩
  | (0, 1) => Sum.inr (0, false)
  | (1, 3) => Sum.inr (0, true)
  | (3, 1) => Sum.inr (1, false)
  | (2, 3) => Sum.inr (1, true)
  | (0, 2) => Sum.inr (2, false)
  | (3, 0) => Sum.inr (2, true)
  | (1, 2) => Sum.inr (3, false)
  | (2, 0) => Sum.inr (3, true)

private def twoByTwoFaceOfSum :
    (Σ _ : Fin 4, Fin 2) ⊕ (Fin 4 × Bool) → Fin 4 × Fin 4
  | Sum.inl ⟨0, 0⟩ => (0, 0)
  | Sum.inl ⟨0, 1⟩ => (1, 0)
  | Sum.inl ⟨1, 0⟩ => (1, 1)
  | Sum.inl ⟨1, 1⟩ => (2, 1)
  | Sum.inl ⟨2, 0⟩ => (3, 2)
  | Sum.inl ⟨2, 1⟩ => (2, 2)
  | Sum.inl ⟨3, 0⟩ => (0, 3)
  | Sum.inl ⟨3, 1⟩ => (3, 3)
  | Sum.inr (0, false) => (0, 1)
  | Sum.inr (0, true) => (1, 3)
  | Sum.inr (1, false) => (3, 1)
  | Sum.inr (1, true) => (2, 3)
  | Sum.inr (2, false) => (0, 2)
  | Sum.inr (2, true) => (3, 0)
  | Sum.inr (3, false) => (1, 2)
  | Sum.inr (3, true) => (2, 0)

private def twoByTwoFaceEquiv :
    (Fin 4 × Fin 4) ≃ ((Σ _ : Fin 4, Fin 2) ⊕ (Fin 4 × Bool)) where
  toFun := twoByTwoFaceToSum
  invFun := twoByTwoFaceOfSum
  left_inv := by
    intro ⟨j, ff⟩
    fin_cases j <;> fin_cases ff <;> rfl
  right_inv := by
    intro s
    rcases s with ⟨f, g⟩ | ⟨e, side⟩
    · fin_cases f <;> fin_cases g <;> rfl
    · fin_cases e <;> fin_cases side <;> rfl

/-- Non-vacuous concrete `NestedMeshFaces` instance on a $2 \times 2$ subdivided unit square
($N_j = 4$ fine cells of area $1/4$, $N_g = 2$ exterior sub-faces of length $1/2$ per coarse edge,
and $4$ interior shared edges of length $1/2$). -/
noncomputable def unitSquareTwoByTwoMesh : NestedMeshFaces Unit Unit (Fin 4) (Fin 4) where
  nJ := 4
  hNj := by norm_num
  nG := fun _ _ _ => 2
  hNg := fun _ _ _ => by norm_num
  intFaces := fun _ _ => Fin 4
  instFintypeInt := fun _ _ => inferInstance
  Vc := fun _ _ => 1
  Vf := fun _ _ _ => 1 / 4
  Ac := fun _ _ _ => 1
  Af := fun _ _ _ _ => 1 / 2
  Aint := fun _ _ _ => 1 / 2
  faceEquiv := fun _ _ => twoByTwoFaceEquiv

/-- Fine-cell count of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_N_j : unitSquareTwoByTwoMesh.nJ = 4 := by rfl

/-- Exterior sub-face count of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_N_g (i k : Unit) (f : Fin 4) :
    unitSquareTwoByTwoMesh.nG i k f = 2 := by rfl

/-- Coarse-cell volume of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_Vc (i k : Unit) : unitSquareTwoByTwoMesh.Vc i k = 1 := by rfl

/-- Fine-cell volume of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_Vf (i k : Unit) (j : Fin unitSquareTwoByTwoMesh.nJ) :
    unitSquareTwoByTwoMesh.Vf i k j = 1 / 4 := by rfl

/-- Coarse-face area of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_Ac (i k : Unit) (f : Fin 4) :
    unitSquareTwoByTwoMesh.Ac i k f = 1 := by rfl

/-- Exterior fine-face area of `unitSquareTwoByTwoMesh`. -/
theorem unitSquareTwoByTwoMesh_Af (i k : Unit) (f : Fin 4)
    (g : Fin (unitSquareTwoByTwoMesh.nG i k f)) :
    unitSquareTwoByTwoMesh.Af i k f g = 1 / 2 := by rfl

/-- Verification of Requirement 4 on the concrete $2 \times 2$ unit square mesh. -/
theorem unitSquareTwoByTwoMesh_consistent_transport
    (uExt : (i k : Unit) → (f : Fin 4) → Fin (unitSquareTwoByTwoMesh.nG i k f) → ℝ)
    (uInt : (i k : Unit) → unitSquareTwoByTwoMesh.intFaces i k → ℝ) (i k : Unit) :
    densityRestriction unitSquareTwoByTwoMesh.Vc unitSquareTwoByTwoMesh.Vf
      (fun i' k' j => discreteDiv (unitSquareTwoByTwoMesh.Vf i' k')
        (assembledFineArea unitSquareTwoByTwoMesh i' k')
        (assembledFineFlux unitSquareTwoByTwoMesh uExt uInt i' k') j) i k =
      discreteDiv (fun ik : Unit × Unit => unitSquareTwoByTwoMesh.Vc ik.1 ik.2)
        (fun ik : Unit × Unit => unitSquareTwoByTwoMesh.Ac ik.1 ik.2)
        (fun ik : Unit × Unit => windRestrictionDep unitSquareTwoByTwoMesh.Ac
          unitSquareTwoByTwoMesh.Af (uExt, uInt) ik.1 ik.2) (i, k) :=
  densityRestriction_fineDiv_eq_coarseDiv_windRestriction unitSquareTwoByTwoMesh uExt uInt
    (fun _ _ _ => by dsimp [unitSquareTwoByTwoMesh]; norm_num)
    (fun _ _ _ => by dsimp [unitSquareTwoByTwoMesh]; norm_num) i k

end NestedMeshConsistentTransport

end Papers.arxiv_2310_01255
