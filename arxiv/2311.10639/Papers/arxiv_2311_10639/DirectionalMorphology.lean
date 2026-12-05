module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Hauch, Claudia Redenbach,
   "Mathematical morphology on directional data", arXiv:2311.10639 (v1),
   https://arxiv.org/abs/2311.10639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10639.DirectionalDepth
public import Papers.arxiv_2311_10639.GreyScaleMorphology
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Directional Mathematical Morphology Using Angular Projection Depth

Formalization of Section 3 (depth preorder, lexicographic total order, verbatim flat directional
operators, and general-$d$ implicit depth laws) of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms.
Variant B lexicographic total-order operators, morphological gradients/Laplacians, shock filters,
and Section 5.1 filtering results live in
`Papers.arxiv_2311_10639.DirectionalMorphologyFilters`.

## Main declarations

* **Depth preorder and lexicographic total order on $\mathcal{S}^2$**: `depthLe`, `depthEq`,
  `exists_ne_of_angularProjDepth_eq`, `rotatedLongitude`, `lexDepthCode`, `lexDepthLe`,
  `canonLexDepthLe`, `lexDepthLe_antisymm` (when `soSphereAct R μ = northPole3`).
* **Verbatim discrete flat directional operators (Variant A — smallest-longitude tie-breaking)**:
  `windowFinset`, `dirFlatErosion`, `dirFlatDilation`, `dirFlatOpening`, `dirFlatClosing`,
  window pixel-value selection, exact implicit depth identities, smallest-longitude tie optimality,
  and all nine morphological properties and the five-term ordering chain in the $h$-ordering
  (`depthLe` / `depthEq`).
* **General-$d$ implicit flat pair interface**: `IsDirectionalFlatPair`, inhabited for all
  `1 ≤ d` on finite windows and instantiated by Variant A on `UnitSphere 3`.

## Source correspondence

* Section 3 (`templateArxiv.tex`, lines 507–653, Figure 1): `depthLe`, `depthEq`,
  `exists_ne_of_angularProjDepth_eq`, `rotatedLongitude`, `lexDepthCode`, `lexDepthLe`,
  `dirFlatErosion`, `dirFlatDilation`, `dirFlatOpening`, `dirFlatClosing`,
  `dirFlatDilation_adjunction_depthLe`, `dirFlatOperators_order_chain`.

## Formalization Notes

* In `arXiv:2311.10639v1`, Section 3 (lines 609–612) resolves equal-depth ties by rotating `μ` to
  `(0, 0, 1)^T` and choosing the smallest longitude angle `φ_i` for both erosion and dilation
  (`dirFlatErosion`, `dirFlatDilation`), which satisfies all morphological properties in the
  $h$-preorder (`depthLe` / `depthEq`) on depth values. However, selecting the smallest longitude
  for dilation too violates strict vector-level extensivity in the lexicographic order
  `lexDepthLe` and violates strict vector-equality idempotence of opening on `UnitSphere 3`
  (`exists_dirFlatOpening_not_strictly_idempotent`). Using the dual largest-longitude tie-breaker
  for dilation (`dirLexDilation` in `DirectionalMorphologyFilters`) restores strict vector-level
  Galois adjunction and idempotence.
-/

public section

open Filter Matrix Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2311_10639

private theorem mem_zero_of_centered {α : Type*} [AddGroup α] {B : Set α}
    (hB : IsCenteredSymmetricSet B) : (0 : α) ∈ B :=
  ((isCenteredSymmetricSet_def B).mp hB).1

private theorem isSymmetricSet_of_centered {α : Type*} [AddGroup α] {B : Set α}
    (hB : IsCenteredSymmetricSet B) : IsSymmetricSet B :=
  ((isCenteredSymmetricSet_def B).mp hB).2

/-! ### 1. Depth Preorder ($h$-Ordering), Non-Injectivity & Lexicographic Order on $\mathcal{S}^2$
-/

/-- The $h$-preorder induced by angular projection depth `h = angularProjDepth μ` on
`UnitSphere d`. -/
@[expose] def depthLe {d : ℕ} (μ x y : UnitSphere d) : Prop :=
  angularProjDepth μ x ≤ angularProjDepth μ y

/-- Definitional unfolding lemma for `depthLe`. -/
theorem depthLe_def {d : ℕ} (μ x y : UnitSphere d) :
    depthLe μ x y ↔ angularProjDepth μ x ≤ angularProjDepth μ y := Iff.rfl

/-- Reflexivity of `depthLe μ`. -/
@[simp] theorem depthLe_refl {d : ℕ} (μ x : UnitSphere d) : depthLe μ x x := le_rfl

/-- Transitivity of `depthLe μ`. -/
theorem depthLe_trans {d : ℕ} {μ x y z : UnitSphere d}
    (hxy : depthLe μ x y) (hyz : depthLe μ y z) : depthLe μ x z := le_trans hxy hyz

/-- Totality of `depthLe μ`. -/
theorem depthLe_total {d : ℕ} (μ x y : UnitSphere d) : depthLe μ x y ∨ depthLe μ y x :=
  le_total _ _

/-- The antipode `-μ` is the bottom element in `depthLe μ`. -/
theorem depthLe_bot {d : ℕ} (μ x : UnitSphere d) : depthLe μ (-μ) x := by
  rw [depthLe_def, angularProjDepth_neg_self]; exact angularProjDepth_nonneg μ x

/-- The centre `μ` is the top element in `depthLe μ`. -/
theorem depthLe_top {d : ℕ} (μ x : UnitSphere d) : depthLe μ x μ := by
  rw [depthLe_def, angularProjDepth_self]; exact angularProjDepth_le_one μ x

/-- Antipodal negation reverses the depth preorder `depthLe μ`. -/
theorem depthLe_neg_iff {d : ℕ} (μ x y : UnitSphere d) :
    depthLe μ (-x) (-y) ↔ depthLe μ y x := by
  rw [depthLe_def, depthLe_def, angularProjDepth_neg_right, angularProjDepth_neg_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The equivalence relation induced by equal angular projection depth with centre `μ`. -/
@[expose] def depthEq {d : ℕ} (μ x y : UnitSphere d) : Prop :=
  angularProjDepth μ x = angularProjDepth μ y

/-- Definitional unfolding lemma for `depthEq`. -/
theorem depthEq_def {d : ℕ} (μ x y : UnitSphere d) :
    depthEq μ x y ↔ angularProjDepth μ x = angularProjDepth μ y := Iff.rfl

/-- Reflexivity of `depthEq μ`. -/
theorem depthEq_refl {d : ℕ} (μ x : UnitSphere d) : depthEq μ x x := rfl

/-- Symmetry of `depthEq μ`. -/
theorem depthEq_symm {d : ℕ} {μ x y : UnitSphere d} (h : depthEq μ x y) :
    depthEq μ y x := h.symm

/-- Transitivity of `depthEq μ`. -/
theorem depthEq_trans {d : ℕ} {μ x y z : UnitSphere d}
    (hxy : depthEq μ x y) (hyz : depthEq μ y z) : depthEq μ x z := hxy.trans hyz

/-- `depthEq μ x y` holds iff both `depthLe μ x y` and `depthLe μ y x` hold. -/
theorem depthEq_iff_depthLe_and_depthLe {d : ℕ} (μ x y : UnitSphere d) :
    depthEq μ x y ↔ depthLe μ x y ∧ depthLe μ y x := by
  rw [depthEq_def, depthLe_def, depthLe_def, le_antisymm_iff]

/-- Non-injectivity of `angularProjDepth μ` on `UnitSphere 3`: for every `μ : UnitSphere 3`,
there exist distinct `x₁, x₂ : UnitSphere 3` with equal angular projection depth relative to
`μ`. -/
theorem exists_ne_of_angularProjDepth_eq (μ : UnitSphere 3) :
    ∃ x₁ x₂ : UnitSphere 3, x₁ ≠ x₂ ∧ angularProjDepth μ x₁ = angularProjDepth μ x₂ := by
  let R := alignToNorthPole μ
  let e₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
  let e₂ : UnitSphere 3 := sphericalCoord (Real.pi / 2) (Real.pi / 2)
  let x₁ : UnitSphere 3 := soSphereAct R⁻¹ e₁
  let x₂ : UnitSphere 3 := soSphereAct R⁻¹ e₂
  have hθ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne_e : e₁ ≠ e₂ := fun h ↦ by
    have hl := congrArg longitude h
    rw [longitude_sphericalCoord ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ,
      longitude_sphericalCoord ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ] at hl
    linarith [Real.pi_pos]
  have hne_x : x₁ ≠ x₂ := fun h ↦ hne_e (by simpa [x₁, x₂] using congrArg (soSphereAct R) h)
  have hd_e : angularProjDepth northPole3 e₁ = angularProjDepth northPole3 e₂ := by
    rw [angularProjDepth_northPole3, angularProjDepth_northPole3]
    change (1 + Real.cos (Real.pi / 2)) / 2 = (1 + Real.cos (Real.pi / 2)) / 2
    rfl
  refine ⟨x₁, x₂, hne_x, ?_⟩
  rw [← soSphereAct_alignToNorthPole_inv μ,
    angularProjDepth_soSphereAct R⁻¹ northPole3 e₁,
    angularProjDepth_soSphereAct R⁻¹ northPole3 e₂]
  exact hd_e

/-- Rotated longitude `longitude (soSphereAct R x)` on `UnitSphere 3` after applying alignment
rotation `R ∈ SO(3)`. -/
@[expose] noncomputable def rotatedLongitude (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) : ℝ :=
  longitude (soSphereAct R x)

/-- Definitional unfolding lemma for `rotatedLongitude`. -/
theorem rotatedLongitude_def (R : specialOrthogonalGroup (Fin 3) ℝ) (x : UnitSphere 3) :
    rotatedLongitude R x = longitude (soSphereAct R x) := rfl

/-- `rotatedLongitude R x` always belongs to `[0, 2π)`. -/
theorem rotatedLongitude_mem_Ico (R : specialOrthogonalGroup (Fin 3) ℝ) (x : UnitSphere 3) :
    rotatedLongitude R x ∈ Ico 0 (2 * Real.pi) :=
  longitude_mem_Ico (soSphereAct R x)

/-- Two points on `UnitSphere 3` with equal `angularProjDepth μ` and equal `rotatedLongitude R`
are equal whenever `soSphereAct R μ = northPole3`. -/
theorem eq_of_angularProjDepth_eq_of_rotatedLongitude_eq {μ : UnitSphere 3}
    {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : soSphereAct R μ = northPole3)
    {x y : UnitSphere 3} (hd : angularProjDepth μ x = angularProjDepth μ y)
    (hl : rotatedLongitude R x = rotatedLongitude R y) : x = y := by
  have hd' : angularProjDepth northPole3 (soSphereAct R x) =
      angularProjDepth northPole3 (soSphereAct R y) := by
    rw [← hR, angularProjDepth_soSphereAct, angularProjDepth_soSphereAct]; exact hd
  rw [angularProjDepth_northPole3, angularProjDepth_northPole3] at hd'
  have hcolat : colatitude (soSphereAct R x) = colatitude (soSphereAct R y) := by
    rw [colatitude_def, colatitude_def]; exact congrArg Real.arccos (by linarith)
  have hrot := eq_of_colatitude_eq_of_longitude_eq hcolat hl
  rw [← soSphereAct_inv_soSphereAct R x, ← soSphereAct_inv_soSphereAct R y, hrot]

/-- Lexicographic encoding `(angularProjDepth μ x, rotatedLongitude R x)` in `ℝ ×ₗ ℝ`. -/
@[expose] noncomputable def lexDepthCode (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (x : UnitSphere 3) : ℝ ×ₗ ℝ :=
  toLex (angularProjDepth μ x, rotatedLongitude R x)

/-- Definitional unfolding lemma for `lexDepthCode`. -/
theorem lexDepthCode_def (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) :
    lexDepthCode μ R x = toLex (angularProjDepth μ x, rotatedLongitude R x) := rfl

/-- Injectivity of `lexDepthCode μ R` on `UnitSphere 3` whenever `soSphereAct R μ = northPole3`. -/
theorem lexDepthCode_injective {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) : Function.Injective (lexDepthCode μ R) := by
  intro x y hxy
  have hp : (angularProjDepth μ x, rotatedLongitude R x) =
      (angularProjDepth μ y, rotatedLongitude R y) := toLex.injective hxy
  exact eq_of_angularProjDepth_eq_of_rotatedLongitude_eq hR
    (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Injectivity of `lexDepthCode μ (alignToNorthPole μ)` on `UnitSphere 3`. -/
theorem lexDepthCode_alignToNorthPole_injective (μ : UnitSphere 3) :
    Function.Injective (lexDepthCode μ (alignToNorthPole μ)) :=
  lexDepthCode_injective (soSphereAct_alignToNorthPole μ)

/-- Lexicographic depth order `lexDepthCode μ R x ≤ lexDepthCode μ R y` on `UnitSphere 3`. -/
@[expose] def lexDepthLe (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) : Prop :=
  lexDepthCode μ R x ≤ lexDepthCode μ R y

/-- Canonical lexicographic depth order using `alignToNorthPole μ`. -/
@[expose] noncomputable def canonLexDepthLe (μ x y : UnitSphere 3) : Prop :=
  lexDepthLe μ (alignToNorthPole μ) x y

/-- Definitional unfolding lemma for `lexDepthLe`. -/
theorem lexDepthLe_def (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) :
    lexDepthLe μ R x y ↔ lexDepthCode μ R x ≤ lexDepthCode μ R y := Iff.rfl

/-- Classical decidability of `lexDepthLe μ R`, inherited from the linear order on `ℝ ×ₗ ℝ`. -/
noncomputable instance instDecidableRelLexDepthLe (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) : DecidableRel (lexDepthLe μ R) :=
  fun x y ↦ inferInstanceAs (Decidable (lexDepthCode μ R x ≤ lexDepthCode μ R y))

/-- Definitional unfolding lemma for `canonLexDepthLe`. -/
theorem canonLexDepthLe_def (μ x y : UnitSphere 3) :
    canonLexDepthLe μ x y ↔ lexDepthLe μ (alignToNorthPole μ) x y := Iff.rfl

/-- Componentwise characterization of `lexDepthLe`. -/
theorem lexDepthLe_iff (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) :
    lexDepthLe μ R x y ↔
      angularProjDepth μ x < angularProjDepth μ y ∨
        (angularProjDepth μ x = angularProjDepth μ y ∧
          rotatedLongitude R x ≤ rotatedLongitude R y) := by
  rw [lexDepthLe_def, lexDepthCode_def, lexDepthCode_def, Prod.Lex.toLex_le_toLex]

/-- Reflexivity of `lexDepthLe`. -/
@[simp] theorem lexDepthLe_refl (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) : lexDepthLe μ R x x := le_rfl

/-- Transitivity of `lexDepthLe`. -/
theorem lexDepthLe_trans {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    {x y z : UnitSphere 3} (hxy : lexDepthLe μ R x y) (hyz : lexDepthLe μ R y z) :
    lexDepthLe μ R x z := le_trans hxy hyz

/-- Totality of `lexDepthLe`. -/
theorem lexDepthLe_total (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) : lexDepthLe μ R x y ∨ lexDepthLe μ R y x :=
  le_total _ _

/-- Antisymmetry of `lexDepthLe μ R` whenever `soSphereAct R μ = northPole3`. -/
theorem lexDepthLe_antisymm {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) {x y : UnitSphere 3}
    (hxy : lexDepthLe μ R x y) (hyx : lexDepthLe μ R y x) : x = y :=
  lexDepthCode_injective hR (le_antisymm hxy hyx)

/-- Antisymmetry of `canonLexDepthLe μ`. -/
theorem canonLexDepthLe_antisymm {μ x y : UnitSphere 3}
    (hxy : canonLexDepthLe μ x y) (hyx : canonLexDepthLe μ y x) : x = y :=
  lexDepthLe_antisymm (soSphereAct_alignToNorthPole μ) hxy hyx

/-- Strict depth comparison implies `lexDepthLe μ R`. -/
theorem lexDepthLe_of_angularProjDepth_lt {μ : UnitSphere 3}
    (R : specialOrthogonalGroup (Fin 3) ℝ) {x y : UnitSphere 3}
    (hlt : angularProjDepth μ x < angularProjDepth μ y) : lexDepthLe μ R x y :=
  (lexDepthLe_iff μ R x y).mpr (Or.inl hlt)

/-- `lexDepthLe μ R` refines the depth preorder `depthLe μ`. -/
theorem depthLe_of_lexDepthLe {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    {x y : UnitSphere 3} (h : lexDepthLe μ R x y) : depthLe μ x y := by
  rcases (lexDepthLe_iff μ R x y).mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- `-μ` is the bottom element of `lexDepthLe μ R`. -/
theorem lexDepthLe_bot (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) : lexDepthLe μ R (-μ) x := by
  rcases eq_or_ne x (-μ) with rfl | hx
  · exact lexDepthLe_refl μ R _
  · refine lexDepthLe_of_angularProjDepth_lt R ?_
    rw [angularProjDepth_neg_self]
    exact lt_of_le_of_ne (angularProjDepth_nonneg μ x)
      (Ne.symm (mt (angularProjDepth_eq_zero_iff μ x).mp hx))

/-- `μ` is the top element of `lexDepthLe μ R`. -/
theorem lexDepthLe_top (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) : lexDepthLe μ R x μ := by
  rcases eq_or_ne x μ with rfl | hx
  · exact le_rfl
  · refine lexDepthLe_of_angularProjDepth_lt R ?_
    rw [angularProjDepth_self]
    exact lt_of_le_of_ne (angularProjDepth_le_one μ x)
      (mt (angularProjDepth_eq_one_iff μ x).mp hx)

/-! ### 2. Discrete Structuring Windows and Generic Extrema Helpers -/

/-- Discrete structuring window `W_B(i) = {j ∈ E | j - i ∈ B}` as a `Finset α` for a finite
domain `E : Finset α` and structuring element `B : Set α`. -/
noncomputable def windowFinset {α : Type*} [Sub α] (E : Finset α) (B : Set α)
    (i : α) : Finset α := by
  classical exact E.filter (fun j ↦ j - i ∈ B)

/-- Definitional unfolding lemma for `windowFinset`. -/
theorem windowFinset_def {α : Type*} [Sub α] (E : Finset α) (B : Set α) (i : α) :
    windowFinset E B i =
      @Finset.filter α (fun j ↦ j - i ∈ B) (Classical.decPred _) E := by
  classical exact Finset.filter_congr_decidable E (fun j ↦ j - i ∈ B) _

/-- Membership characterization for `windowFinset`. -/
@[simp, grind =] theorem mem_windowFinset {α : Type*} [Sub α] {E : Finset α} {B : Set α}
    {i j : α} : j ∈ windowFinset E B i ↔ j ∈ E ∧ j - i ∈ B := by
  classical simp [windowFinset]

/-- Coercion of `windowFinset E B i` to `Set α` agrees with `{j ∈ (E : Set α) | j - i ∈ B}`. -/
theorem coe_windowFinset {α : Type*} [Sub α] (E : Finset α) (B : Set α) (i : α) :
    (windowFinset E B i : Set α) = {j ∈ (E : Set α) | j - i ∈ B} := by
  ext j; simp

/-- Nonemptiness of `windowFinset E B i` whenever `i ∈ E` and `0 ∈ B`. -/
theorem windowFinset_nonempty {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) : (windowFinset E B i).Nonempty :=
  ⟨i, mem_windowFinset.mpr ⟨hi, by simpa using h0⟩⟩

/-- Symmetric window swap: `j ∈ windowFinset E B i ↔ i ∈ windowFinset E B j` when `i, j ∈ E` and
`B` is symmetric. -/
theorem mem_windowFinset_symm {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsSymmetricSet B) {i j : α} (hi : i ∈ E) (hj : j ∈ E) :
    j ∈ windowFinset E B i ↔ i ∈ windowFinset E B j := by
  simp only [mem_windowFinset, hi, hj, true_and]
  rw [← neg_sub j i]; exact (isSymmetricSet_iff.mp hB (j - i)).symm

/-- Negated-depth lexicographic encoding `(-angularProjDepth μ x, rotatedLongitude R x)` used by
smallest-longitude dilation tie-breaking. -/
@[expose] noncomputable def negLexDepthCode (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (x : UnitSphere 3) : ℝ ×ₗ ℝ :=
  toLex (-angularProjDepth μ x, rotatedLongitude R x)

/-- Definitional unfolding lemma for `negLexDepthCode`. -/
theorem negLexDepthCode_def (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : UnitSphere 3) :
    negLexDepthCode μ R x = toLex (-angularProjDepth μ x, rotatedLongitude R x) := rfl

/-- Minimum-code element selector on a finite set `s` for an image `I : α → β`, returning
`fallback` when `s` is empty. -/
@[expose] noncomputable def argminOf {α β γ : Type*} [LinearOrder γ] (s : Finset α)
    (I : α → β) (code : β → γ) (fallback : β) : β := by
  classical
  exact if hs : s.Nonempty then
    I (Classical.choose (Finset.exists_mem_eq_inf' hs (fun j ↦ code (I j))))
  else fallback

/-- Definitional unfolding lemma for `argminOf`. -/
theorem argminOf_def {α β γ : Type*} [LinearOrder γ] (s : Finset α)
    (I : α → β) (code : β → γ) (fallback : β) :
    argminOf s I code fallback =
      if hs : s.Nonempty then
        I (Classical.choose (Finset.exists_mem_eq_inf' hs (fun j ↦ code (I j))))
      else fallback := by
  classical exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Attainment and minimality specification for `argminOf` on nonempty finite sets. -/
theorem argminOf_spec {α β γ : Type*} [LinearOrder γ] {s : Finset α}
    (hs : s.Nonempty) (I : α → β) (code : β → γ) (fallback : β) :
    (∃ j ∈ s, argminOf s I code fallback = I j) ∧
      (∀ j ∈ s, code (argminOf s I code fallback) ≤ code (I j)) := by
  classical
  let p := Finset.exists_mem_eq_inf' hs (fun j ↦ code (I j))
  have hdef : argminOf s I code fallback = I (Classical.choose p) := dite_eq_left hs
  obtain ⟨hj₀, hval⟩ := Classical.choose_spec p
  refine ⟨⟨_, hj₀, hdef⟩, fun j hj ↦ ?_⟩
  rw [hdef]; exact le_trans (le_of_eq hval.symm) (Finset.inf'_le (fun k ↦ code (I k)) hj)

/-- Maximum-code element selector on a finite set `s` for an image `I : α → β`, returning
`fallback` when `s` is empty. -/
@[expose] noncomputable def argmaxOf {α β γ : Type*} [LinearOrder γ] (s : Finset α)
    (I : α → β) (code : β → γ) (fallback : β) : β := by
  classical
  exact if hs : s.Nonempty then
    I (Classical.choose (Finset.exists_mem_eq_sup' hs (fun j ↦ code (I j))))
  else fallback

/-- Definitional unfolding lemma for `argmaxOf`. -/
theorem argmaxOf_def {α β γ : Type*} [LinearOrder γ] (s : Finset α)
    (I : α → β) (code : β → γ) (fallback : β) :
    argmaxOf s I code fallback =
      if hs : s.Nonempty then
        I (Classical.choose (Finset.exists_mem_eq_sup' hs (fun j ↦ code (I j))))
      else fallback := by
  classical exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Attainment and maximality specification for `argmaxOf` on nonempty finite sets. -/
theorem argmaxOf_spec {α β γ : Type*} [LinearOrder γ] {s : Finset α}
    (hs : s.Nonempty) (I : α → β) (code : β → γ) (fallback : β) :
    (∃ j ∈ s, argmaxOf s I code fallback = I j) ∧
      (∀ j ∈ s, code (I j) ≤ code (argmaxOf s I code fallback)) := by
  classical
  let p := Finset.exists_mem_eq_sup' hs (fun j ↦ code (I j))
  have hdef : argmaxOf s I code fallback = I (Classical.choose p) := dite_eq_left hs
  obtain ⟨hj₀, hval⟩ := Classical.choose_spec p
  refine ⟨⟨_, hj₀, hdef⟩, fun j hj ↦ ?_⟩
  rw [hdef]; exact le_trans (Finset.le_sup' (fun k ↦ code (I k)) hj) (le_of_eq hval)

/-! ### 3. Variant A: Verbatim Flat Directional Operators (Smallest-Longitude Tie-Breaking) -/

/-- Flat directional erosion `ε_B(I)(i)` on `UnitSphere 3`-valued images over a finite domain `E`,
selecting the window pixel with smallest angular projection depth relative to `μ`, breaking depth
ties by minimal rotated longitude `rotatedLongitude R`. -/
@[expose] noncomputable def dirFlatErosion {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : UnitSphere 3 :=
  argminOf (windowFinset E B i) I (lexDepthCode μ R) (I i)

/-- Flat directional dilation `δ_B(I)(i)` on `UnitSphere 3`-valued images over a finite domain
`E`, selecting the window pixel with largest angular projection depth relative to `μ`, breaking
depth ties by minimal rotated longitude `rotatedLongitude R`. -/
@[expose] noncomputable def dirFlatDilation {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : UnitSphere 3 :=
  argminOf (windowFinset E B i) I (negLexDepthCode μ R) (I i)

/-- Flat directional opening `γ_B(I) = δ_B(ε_B(I))`. -/
@[expose] noncomputable def dirFlatOpening {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) : α → UnitSphere 3 :=
  dirFlatDilation E B μ R (dirFlatErosion E B μ R I)

/-- Flat directional closing `φ_B(I) = ε_B(δ_B(I))`. -/
@[expose] noncomputable def dirFlatClosing {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) : α → UnitSphere 3 :=
  dirFlatErosion E B μ R (dirFlatDilation E B μ R I)

/-- Definitional unfolding lemma for `dirFlatErosion`. -/
theorem dirFlatErosion_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirFlatErosion E B μ R I i =
      argminOf (windowFinset E B i) I (lexDepthCode μ R) (I i) := rfl

/-- Definitional unfolding lemma for `dirFlatDilation`. -/
theorem dirFlatDilation_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirFlatDilation E B μ R I i =
      argminOf (windowFinset E B i) I (negLexDepthCode μ R) (I i) := rfl

/-- Definitional unfolding lemma for `dirFlatOpening`. -/
theorem dirFlatOpening_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) :
    dirFlatOpening E B μ R I = dirFlatDilation E B μ R (dirFlatErosion E B μ R I) := by rfl

/-- Definitional unfolding lemma for `dirFlatClosing`. -/
theorem dirFlatClosing_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) :
    dirFlatClosing E B μ R I = dirFlatErosion E B μ R (dirFlatDilation E B μ R I) := by rfl

/-- Window pixel-value selection for `dirFlatErosion` whenever the local window is nonempty. -/
theorem dirFlatErosion_mem_of_nonempty {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin : (windowFinset E B i).Nonempty) :
    ∃ j ∈ E, j - i ∈ B ∧ dirFlatErosion E B μ R I i = I j := by
  obtain ⟨j, hj, hEq⟩ := (argminOf_spec hwin I (lexDepthCode μ R) (I i)).1
  rw [mem_windowFinset] at hj; exact ⟨j, hj.1, hj.2, hEq⟩

/-- Window pixel-value selection for `dirFlatErosion` at `i ∈ E` when `0 ∈ B`. -/
theorem dirFlatErosion_mem {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    ∃ j ∈ E, j - i ∈ B ∧ dirFlatErosion E B μ R I i = I j :=
  dirFlatErosion_mem_of_nonempty μ R I (windowFinset_nonempty hi h0)

/-- Window pixel-value selection for `dirFlatDilation` whenever the local window is nonempty. -/
theorem dirFlatDilation_mem_of_nonempty {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin : (windowFinset E B i).Nonempty) :
    ∃ j ∈ E, j - i ∈ B ∧ dirFlatDilation E B μ R I i = I j := by
  obtain ⟨j, hj, hEq⟩ := (argminOf_spec hwin I (negLexDepthCode μ R) (I i)).1
  rw [mem_windowFinset] at hj; exact ⟨j, hj.1, hj.2, hEq⟩

/-- Window pixel-value selection for `dirFlatDilation` at `i ∈ E` when `0 ∈ B`. -/
theorem dirFlatDilation_mem {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    ∃ j ∈ E, j - i ∈ B ∧ dirFlatDilation E B μ R I i = I j :=
  dirFlatDilation_mem_of_nonempty μ R I (windowFinset_nonempty hi h0)

/-- Every pixel in the window has `lexDepthLe` above `dirFlatErosion`. -/
theorem dirFlatErosion_lexDepthLe {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B) :
    lexDepthLe μ R (dirFlatErosion E B μ R I i) (I j) := by
  have hj : j ∈ windowFinset E B i := mem_windowFinset.mpr ⟨hjE, hjB⟩
  exact (argminOf_spec ⟨j, hj⟩ I (lexDepthCode μ R) (I i)).2 j hj

/-- Depth-minimality of `dirFlatErosion` on every window pixel `j ∈ E` with `j - i ∈ B`. -/
theorem angularProjDepth_dirFlatErosion_le {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B) :
    angularProjDepth μ (dirFlatErosion E B μ R I i) ≤ angularProjDepth μ (I j) :=
  depthLe_of_lexDepthLe (dirFlatErosion_lexDepthLe μ R I hjE hjB)

/-- Depth-maximality of `dirFlatDilation` on every window pixel `j ∈ E` with `j - i ∈ B`. -/
theorem le_angularProjDepth_dirFlatDilation {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B) :
    angularProjDepth μ (I j) ≤ angularProjDepth μ (dirFlatDilation E B μ R I i) := by
  have hj : j ∈ windowFinset E B i := mem_windowFinset.mpr ⟨hjE, hjB⟩
  have hle := (argminOf_spec ⟨j, hj⟩ I (negLexDepthCode μ R) (I i)).2 j hj
  have hfst : -angularProjDepth μ (dirFlatDilation E B μ R I i) ≤ -angularProjDepth μ (I j) :=
    Prod.Lex.monotone_fst _ _ hle
  linarith

/-- Smallest-longitude tie-breaking optimality for `dirFlatErosion`. -/
theorem rotatedLongitude_dirFlatErosion_le {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B)
    (heq : angularProjDepth μ (I j) = angularProjDepth μ (dirFlatErosion E B μ R I i)) :
    rotatedLongitude R (dirFlatErosion E B μ R I i) ≤ rotatedLongitude R (I j) := by
  rcases (lexDepthLe_iff μ R _ _).mp (dirFlatErosion_lexDepthLe μ R I hjE hjB) with hlt | ⟨_, hl⟩
  · linarith
  · exact hl

/-- Smallest-longitude tie-breaking optimality for `dirFlatDilation`. -/
theorem rotatedLongitude_dirFlatDilation_le {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B)
    (heq : angularProjDepth μ (I j) = angularProjDepth μ (dirFlatDilation E B μ R I i)) :
    rotatedLongitude R (dirFlatDilation E B μ R I i) ≤ rotatedLongitude R (I j) := by
  have hj : j ∈ windowFinset E B i := mem_windowFinset.mpr ⟨hjE, hjB⟩
  have hle := (argminOf_spec ⟨j, hj⟩ I (negLexDepthCode μ R) (I i)).2 j hj
  change Prod.Lex (· < ·) (· ≤ ·) (-angularProjDepth μ (dirFlatDilation E B μ R I i),
      rotatedLongitude R (dirFlatDilation E B μ R I i))
    (-angularProjDepth μ (I j), rotatedLongitude R (I j)) at hle
  rw [Prod.lex_def] at hle
  rcases hle with hlt | ⟨_, hl⟩
  · dsimp only at hlt; linarith
  · exact hl

/-- Implicit grey-scale depth identity for `dirFlatErosion` when the local window is nonempty. -/
theorem angularProjDepth_dirFlatErosion_of_nonempty {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hwin : (windowFinset E B i).Nonempty) :
    angularProjDepth μ (dirFlatErosion E B μ R I i) =
      flatRealErosionOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i := by
  obtain ⟨j₀, hj₀E, hj₀B, hj₀eq⟩ := dirFlatErosion_mem_of_nonempty μ R I hwin
  rw [flatRealErosionOn_def]
  have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}).Nonempty :=
    ⟨angularProjDepth μ (I j₀), j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; exact angularProjDepth_dirFlatErosion_le μ R I hjE hjB
  · have hbdd : BddBelow
        ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}) :=
      ⟨0, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg μ (I j)⟩
    rw [hj₀eq]; exact csInf_le hbdd ⟨j₀, ⟨hj₀E, hj₀B⟩, rfl⟩

/-- Implicit grey-scale depth identity for `dirFlatErosion` at `i ∈ E` when `0 ∈ B`. -/
theorem angularProjDepth_dirFlatErosion {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    angularProjDepth μ (dirFlatErosion E B μ R I i) =
      flatRealErosionOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i :=
  angularProjDepth_dirFlatErosion_of_nonempty μ R I (windowFinset_nonempty hi h0)

/-- Implicit grey-scale depth identity for `dirFlatDilation` when the local window is nonempty. -/
theorem angularProjDepth_dirFlatDilation_of_nonempty {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hwin : (windowFinset E B i).Nonempty) :
    angularProjDepth μ (dirFlatDilation E B μ R I i) =
      flatRealDilationOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i := by
  obtain ⟨j₀, hj₀E, hj₀B, hj₀eq⟩ := dirFlatDilation_mem_of_nonempty μ R I hwin
  rw [flatRealDilationOn_def]
  have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}).Nonempty :=
    ⟨angularProjDepth μ (I j₀), j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hbdd : BddAbove
        ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}) :=
      ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one μ (I j)⟩
    rw [hj₀eq]; exact le_csSup hbdd ⟨j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  · rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; exact le_angularProjDepth_dirFlatDilation μ R I hjE hjB

/-- Implicit grey-scale depth identity for `dirFlatDilation` at `i ∈ E` when `0 ∈ B`. -/
theorem angularProjDepth_dirFlatDilation {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    angularProjDepth μ (dirFlatDilation E B μ R I i) =
      flatRealDilationOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i :=
  angularProjDepth_dirFlatDilation_of_nonempty μ R I (windowFinset_nonempty hi h0)

/-- Preimage membership for `dirFlatErosion`. -/
theorem dirFlatErosion_mem_preimage {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    dirFlatErosion E B μ R I i ∈ (angularProjDepth μ) ⁻¹'
      {flatRealErosionOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i} :=
  angularProjDepth_dirFlatErosion μ R I hi h0

/-- Preimage membership for `dirFlatDilation`. -/
theorem dirFlatDilation_mem_preimage {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    dirFlatDilation E B μ R I i ∈ (angularProjDepth μ) ⁻¹'
      {flatRealDilationOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i} :=
  angularProjDepth_dirFlatDilation μ R I hi h0

/-! ### 4. General-$d$ Implicit Directional Operators & $h$-Ordering Laws -/

/-- General-$d$ implicit flat directional morphology pair `(ε, δ)` on `UnitSphere d`-valued
images: `D_μ^{proj}(ε I i) = ε̃_B(D_μ^{proj} ∘ I)(i)` and
`D_μ^{proj}(δ I i) = δ̃_B(D_μ^{proj} ∘ I)(i)` at every domain pixel `i ∈ E`. -/
@[expose] def IsDirectionalFlatPair {α : Type*} [AddGroup α] {d : ℕ} (E B : Set α)
    (μ : UnitSphere d) (ε δ : (α → UnitSphere d) → (α → UnitSphere d)) : Prop :=
  (∀ I : α → UnitSphere d, ∀ i ∈ E,
    angularProjDepth μ (ε I i) = flatRealErosionOn E B (fun j ↦ angularProjDepth μ (I j)) i) ∧
  (∀ I : α → UnitSphere d, ∀ i ∈ E,
    angularProjDepth μ (δ I i) = flatRealDilationOn E B (fun j ↦ angularProjDepth μ (I j)) i)

/-- Definitional unfolding lemma for `IsDirectionalFlatPair`. -/
theorem isDirectionalFlatPair_def {α : Type*} [AddGroup α] {d : ℕ} (E B : Set α)
    (μ : UnitSphere d) (ε δ : (α → UnitSphere d) → (α → UnitSphere d)) :
    IsDirectionalFlatPair E B μ ε δ ↔
      (∀ I : α → UnitSphere d, ∀ i ∈ E,
        angularProjDepth μ (ε I i) = flatRealErosionOn E B (fun j ↦ angularProjDepth μ (I j)) i) ∧
      (∀ I : α → UnitSphere d, ∀ i ∈ E,
        angularProjDepth μ (δ I i) =
          flatRealDilationOn E B (fun j ↦ angularProjDepth μ (I j)) i) := Iff.rfl

/-- Intended-domain inhabitation of `IsDirectionalFlatPair` at any given `μ : UnitSphere d` on any
finite window `E : Finset α` whenever `0 ∈ B`. -/
theorem exists_isDirectionalFlatPair_at {α : Type*} [AddGroup α] {d : ℕ}
    (E : Finset α) {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere d) :
    ∃ ε δ : (α → UnitSphere d) → (α → UnitSphere d),
      IsDirectionalFlatPair (E : Set α) B μ ε δ := by
  let ε : (α → UnitSphere d) → (α → UnitSphere d) := fun I i ↦
    argminOf (windowFinset E B i) I (angularProjDepth μ) (I i)
  let δ : (α → UnitSphere d) → (α → UnitSphere d) := fun I i ↦
    argmaxOf (windowFinset E B i) I (angularProjDepth μ) (I i)
  refine ⟨ε, δ, fun I i hi ↦ ?_, fun I i hi ↦ ?_⟩
  · obtain ⟨⟨j₀, hj₀, hEq⟩, hmin⟩ :=
      argminOf_spec (windowFinset_nonempty hi h0) I (angularProjDepth μ) (I i)
    rw [mem_windowFinset] at hj₀; rw [flatRealErosionOn_def]
    have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}).Nonempty :=
      ⟨angularProjDepth μ (I j₀), j₀, ⟨hj₀.1, hj₀.2⟩, rfl⟩
    have hbdd : BddBelow
        ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}) :=
      ⟨0, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg μ (I j)⟩
    refine le_antisymm (le_csInf hne ?_) ?_
    · rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; exact hmin j (mem_windowFinset.mpr ⟨hjE, hjB⟩)
    · change sInf _ ≤ angularProjDepth μ (argminOf _ I (angularProjDepth μ) (I i))
      rw [hEq]; exact csInf_le hbdd ⟨j₀, ⟨hj₀.1, hj₀.2⟩, rfl⟩
  · obtain ⟨⟨j₀, hj₀, hEq⟩, hmax⟩ :=
      argmaxOf_spec (windowFinset_nonempty hi h0) I (angularProjDepth μ) (I i)
    rw [mem_windowFinset] at hj₀; rw [flatRealDilationOn_def]
    have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}).Nonempty :=
      ⟨angularProjDepth μ (I j₀), j₀, ⟨hj₀.1, hj₀.2⟩, rfl⟩
    have hbdd : BddAbove
        ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}) :=
      ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one μ (I j)⟩
    refine le_antisymm ?_ (csSup_le hne ?_)
    · change angularProjDepth μ (argmaxOf _ I (angularProjDepth μ) (I i)) ≤ sSup _
      rw [hEq]; exact le_csSup hbdd ⟨j₀, ⟨hj₀.1, hj₀.2⟩, rfl⟩
    · rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; exact hmax j (mem_windowFinset.mpr ⟨hjE, hjB⟩)

/-- Intended-domain inhabitation of `IsDirectionalFlatPair` for ALL dimensions `1 ≤ d` on any
finite window `E : Finset α` whenever `0 ∈ B`. -/
theorem exists_isDirectionalFlatPair {α : Type*} [AddGroup α] {d : ℕ} (hd : 1 ≤ d)
    (E : Finset α) {B : Set α} (h0 : (0 : α) ∈ B) :
    ∃ (μ : UnitSphere d) (ε δ : (α → UnitSphere d) → (α → UnitSphere d)),
      IsDirectionalFlatPair (E : Set α) B μ ε δ := by
  obtain ⟨μ⟩ := nonempty_unitSphere hd
  obtain ⟨ε, δ, h⟩ := exists_isDirectionalFlatPair_at E h0 μ
  exact ⟨μ, ε, δ, h⟩

/-- `(dirFlatErosion, dirFlatDilation)` instantiates `IsDirectionalFlatPair` on `UnitSphere 3`. -/
theorem isDirectionalFlatPair_dirFlat {α : Type*} [AddGroup α] (E : Finset α) {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) :
    IsDirectionalFlatPair (E : Set α) B μ (dirFlatErosion E B μ R) (dirFlatDilation E B μ R) :=
  ⟨fun I _ hi ↦ angularProjDepth_dirFlatErosion μ R I hi h0,
   fun I _ hi ↦ angularProjDepth_dirFlatDilation μ R I hi h0⟩

private theorem depth_bds {α : Type*} {d : ℕ} (μ : UnitSphere d) (I : α → UnitSphere d) (j : α) :
    (0 : ℝ) ≤ angularProjDepth μ (I j) ∧ angularProjDepth μ (I j) ≤ 1 :=
  ⟨angularProjDepth_nonneg μ (I j), angularProjDepth_le_one μ (I j)⟩

private theorem flatRealErosionOn_congr_on {α : Type*} [AddGroup α] {E B : Set α}
    {f g : α → ℝ} (hfg : ∀ j ∈ E, f j = g j) (i : α) :
    flatRealErosionOn E B f i = flatRealErosionOn E B g i := by
  rw [flatRealErosionOn_def, flatRealErosionOn_def]
  congr 1; ext y; constructor <;> rintro ⟨j, hj, rfl⟩
  · exact ⟨j, hj, (hfg j hj.1).symm⟩
  · exact ⟨j, hj, hfg j hj.1⟩

private theorem flatRealDilationOn_congr_on {α : Type*} [AddGroup α] {E B : Set α}
    {f g : α → ℝ} (hfg : ∀ j ∈ E, f j = g j) (i : α) :
    flatRealDilationOn E B f i = flatRealDilationOn E B g i := by
  rw [flatRealDilationOn_def, flatRealDilationOn_def]
  congr 1; ext y; constructor <;> rintro ⟨j, hj, rfl⟩
  · exact ⟨j, hj, (hfg j hj.1).symm⟩
  · exact ⟨j, hj, hfg j hj.1⟩

private theorem isDirectionalFlatPair_opening_eq {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    angularProjDepth μ (δ (ε I) i) =
      flatRealOpeningOn E B (fun j ↦ angularProjDepth μ (I j)) i := by
  rw [hp.2 (ε I) i hi, flatRealOpeningOn_def]
  exact flatRealDilationOn_congr_on (fun j hj ↦ hp.1 I j hj) i

private theorem isDirectionalFlatPair_closing_eq {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    angularProjDepth μ (ε (δ I) i) =
      flatRealClosingOn E B (fun j ↦ angularProjDepth μ (I j)) i := by
  rw [hp.1 (δ I) i hi, flatRealClosingOn_def]
  exact flatRealErosionOn_congr_on (fun j hj ↦ hp.2 I j hj) i

/-- $h$-Galois adjunction for any `IsDirectionalFlatPair`:
`δ I ≤_h J ↔ I ≤_h ε J` on `E` when `0 ∈ B` and `B` is symmetric. -/
theorem IsDirectionalFlatPair.adjunction_depthLe {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (I J : α → UnitSphere d) :
    (∀ i ∈ E, depthLe μ (δ I i) (J i)) ↔ (∀ i ∈ E, depthLe μ (I i) (ε J i)) := by
  simp only [depthLe_def]
  have hL : ∀ i ∈ E, angularProjDepth μ (δ I i) ≤ angularProjDepth μ (J i) ↔
      ∀ j ∈ E, j - i ∈ B → angularProjDepth μ (I j) ≤ angularProjDepth μ (J i) := by
    intro i hi
    rw [hp.2 I i hi, flatRealDilationOn_def]
    have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ E | j - i ∈ B}).Nonempty :=
      ⟨angularProjDepth μ (I i), i, ⟨hi, by simpa using h0⟩, rfl⟩
    have hbdd : BddAbove ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ E | j - i ∈ B}) :=
      ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one μ (I j)⟩
    refine ⟨fun h j hjE hjB ↦ (le_csSup hbdd ⟨j, ⟨hjE, hjB⟩, rfl⟩).trans h, fun h ↦ ?_⟩
    exact csSup_le hne (by rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; exact h j hjE hjB)
  have hR : ∀ j ∈ E, angularProjDepth μ (I j) ≤ angularProjDepth μ (ε J j) ↔
      ∀ i ∈ E, i - j ∈ B → angularProjDepth μ (I j) ≤ angularProjDepth μ (J i) := by
    intro j hj
    rw [hp.1 J j hj, flatRealErosionOn_def]
    have hne : ((fun k ↦ angularProjDepth μ (J k)) '' {k ∈ E | k - j ∈ B}).Nonempty :=
      ⟨angularProjDepth μ (J j), j, ⟨hj, by simpa using h0⟩, rfl⟩
    have hbdd : BddBelow ((fun k ↦ angularProjDepth μ (J k)) '' {k ∈ E | k - j ∈ B}) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_nonneg μ (J k)⟩
    refine ⟨fun h i hiE hiB ↦ h.trans (csInf_le hbdd ⟨i, ⟨hiE, hiB⟩, rfl⟩), fun h ↦ ?_⟩
    exact le_csInf hne (by rintro _ ⟨i, ⟨hiE, hiB⟩, rfl⟩; exact h i hiE hiB)
  constructor
  · intro h j hj; rw [hR j hj]; intro i hi hij
    have hji : j - i ∈ B := by rw [← neg_sub i j]; exact hB.neg_mem hij
    exact (hL i hi).mp (h i hi) j hj hji
  · intro h i hi; rw [hL i hi]; intro j hj hji
    have hij : i - j ∈ B := by rw [← neg_sub j i]; exact hB.neg_mem hji
    exact (hR j hj).mp (h j hj) i hi hij

/-- Antipodal $h$-duality for any `IsDirectionalFlatPair`: `δ(I) =_h -ε(-I)` on `E` when `0 ∈ B`.
-/
theorem IsDirectionalFlatPair.dilation_depthEq_neg_erosion {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B)
    (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    depthEq μ (δ I i) (-(ε (fun j ↦ -I j) i)) := by
  rw [depthEq_def, angularProjDepth_neg_right, hp.2 I i hi, hp.1 (fun j ↦ -I j) i hi]
  simp_rw [angularProjDepth_neg_right]
  exact (flatRealDilationOn_eq_sub_flatRealErosionOn (M := 1) hi h0
    (fun j _ ↦ depth_bds μ I j)).symm

/-- Antipodal $h$-duality for opening and closing of any `IsDirectionalFlatPair`. -/
theorem IsDirectionalFlatPair.opening_depthEq_neg_closing {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B)
    (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    depthEq μ (δ (ε I) i) (-(ε (δ (fun j ↦ -I j)) i)) := by
  rw [depthEq_def, angularProjDepth_neg_right,
    isDirectionalFlatPair_opening_eq hp I hi, isDirectionalFlatPair_closing_eq hp (fun j ↦ -I j) hi,
    flatRealOpeningOn_def, flatRealClosingOn_def]
  have heq : ∀ j ∈ E, flatRealDilationOn E B (fun k ↦ angularProjDepth μ (-I k)) j =
      1 - flatRealErosionOn E B (fun k ↦ angularProjDepth μ (I k)) j := by
    intro j hj
    have hbds : ∀ k ∈ E, (0 : ℝ) ≤ 1 - angularProjDepth μ (I k) ∧
        1 - angularProjDepth μ (I k) ≤ 1 := fun k _ ↦
      ⟨by linarith [angularProjDepth_le_one μ (I k)], by linarith [angularProjDepth_nonneg μ (I k)]⟩
    have hdual := flatRealDilationOn_eq_sub_flatRealErosionOn (M := 1) hj h0 hbds
    have h1 : (fun k ↦ 1 - (1 - angularProjDepth μ (I k))) =
        fun k ↦ angularProjDepth μ (I k) := by funext k; ring
    have h2 : (fun k ↦ angularProjDepth μ (-I k)) =
        fun k ↦ 1 - angularProjDepth μ (I k) := by
      funext k; exact angularProjDepth_neg_right μ (I k)
    rw [h1] at hdual; rw [h2, hdual]
  rw [flatRealErosionOn_congr_on heq i]
  exact (flatRealDilationOn_eq_sub_flatRealErosionOn (M := 1) hi h0
    (fun k hk ↦ flatRealErosionOn_bounds hk h0 (fun j _ ↦ depth_bds μ I j))).symm

/-- $h$-idempotence of opening for any `IsDirectionalFlatPair`. -/
theorem IsDirectionalFlatPair.opening_depthEq_idempotent {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    depthEq μ (δ (ε (δ (ε I))) i) (δ (ε I) i) := by
  rw [depthEq_def, isDirectionalFlatPair_opening_eq hp (δ (ε I)) hi,
    isDirectionalFlatPair_opening_eq hp I hi, flatRealOpeningOn_def]
  rw [flatRealDilationOn_congr_on (fun j hj ↦ flatRealErosionOn_congr_on
    (fun k hk ↦ isDirectionalFlatPair_opening_eq hp I hk) j) i, ← flatRealOpeningOn_def]
  exact flatRealOpeningOn_idempotent hi h0 hB (fun j _ ↦ depth_bds μ I j)

/-- $h$-idempotence of closing for any `IsDirectionalFlatPair`. -/
theorem IsDirectionalFlatPair.closing_depthEq_idempotent {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    depthEq μ (ε (δ (ε (δ I))) i) (ε (δ I) i) := by
  rw [depthEq_def, isDirectionalFlatPair_closing_eq hp (ε (δ I)) hi,
    isDirectionalFlatPair_closing_eq hp I hi, flatRealClosingOn_def]
  rw [flatRealErosionOn_congr_on (fun j hj ↦ flatRealDilationOn_congr_on
    (fun k hk ↦ isDirectionalFlatPair_closing_eq hp I hk) j) i, ← flatRealClosingOn_def]
  exact flatRealClosingOn_idempotent hi h0 hB (fun j _ ↦ depth_bds μ I j)

/-- $h$-monotonicity of erosion and dilation for any `IsDirectionalFlatPair`. -/
theorem IsDirectionalFlatPair.erosion_dilation_mono_depthLe {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B)
    {I I' : α → UnitSphere d} (hle : ∀ j ∈ E, depthLe μ (I j) (I' j))
    {i : α} (hi : i ∈ E) :
    depthLe μ (ε I i) (ε I' i) ∧ depthLe μ (δ I i) (δ I' i) := by
  rw [depthLe_def, depthLe_def, hp.1 I i hi, hp.1 I' i hi, hp.2 I i hi, hp.2 I' i hi]
  exact ⟨flatRealErosionOn_mono hi h0 (fun j _ ↦ depth_bds μ I j)
      (fun j _ ↦ depth_bds μ I' j) hle,
    flatRealDilationOn_mono hi h0 (fun j _ ↦ depth_bds μ I j)
      (fun j _ ↦ depth_bds μ I' j) hle⟩

/-- Five-term morphological ordering chain `ε ≤_h γ ≤_h I ≤_h φ ≤_h δ` for any
`IsDirectionalFlatPair` when `0 ∈ B` and `B` is symmetric. -/
theorem IsDirectionalFlatPair.order_chain {α : Type*} [AddGroup α] {d : ℕ}
    {E B : Set α} {μ : UnitSphere d} {ε δ : (α → UnitSphere d) → (α → UnitSphere d)}
    (hp : IsDirectionalFlatPair E B μ ε δ) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (I : α → UnitSphere d) {i : α} (hi : i ∈ E) :
    depthLe μ (ε I i) (δ (ε I) i) ∧ depthLe μ (δ (ε I) i) (I i) ∧
      depthLe μ (I i) (ε (δ I) i) ∧ depthLe μ (ε (δ I) i) (δ I i) := by
  obtain ⟨h1, h2, h3, h4⟩ := flatRealOperatorsOn_order_chain hi h0 hB (fun j _ ↦ depth_bds μ I j)
  rw [depthLe_def, depthLe_def, depthLe_def, depthLe_def,
    hp.1 I i hi, hp.2 I i hi, isDirectionalFlatPair_opening_eq hp I hi,
    isDirectionalFlatPair_closing_eq hp I hi]
  exact ⟨h1, h2, h3, h4⟩

/-! ### 5. Specialized Variant A Laws & Tie-Breaking Non-Idempotence Counterexample -/

/-- Exact implicit depth identity for `dirFlatOpening` at `i ∈ E` when `0 ∈ B`. -/
theorem angularProjDepth_dirFlatOpening {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    angularProjDepth μ (dirFlatOpening E B μ R I i) =
      flatRealOpeningOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i :=
  isDirectionalFlatPair_opening_eq (isDirectionalFlatPair_dirFlat E h0 μ R) I hi

/-- Exact implicit depth identity for `dirFlatClosing` at `i ∈ E` when `0 ∈ B`. -/
theorem angularProjDepth_dirFlatClosing {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    angularProjDepth μ (dirFlatClosing E B μ R I i) =
      flatRealClosingOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i :=
  isDirectionalFlatPair_closing_eq (isDirectionalFlatPair_dirFlat E h0 μ R) I hi

/-- $h$-Galois adjunction between `dirFlatDilation` and `dirFlatErosion` on `E` when
`IsCenteredSymmetricSet B`. -/
theorem dirFlatDilation_adjunction_depthLe {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I J : α → UnitSphere 3) :
    (∀ i ∈ E, depthLe μ (dirFlatDilation E B μ R I i) (J i)) ↔
      (∀ i ∈ E, depthLe μ (I i) (dirFlatErosion E B μ R J i)) :=
  (isDirectionalFlatPair_dirFlat E (mem_zero_of_centered hB) μ R).adjunction_depthLe
    (mem_zero_of_centered hB) (isSymmetricSet_of_centered hB) I J

/-- Antipodal $h$-duality for `dirFlatDilation` and `dirFlatErosion`. -/
theorem dirFlatDilation_depthEq_neg_dirFlatErosion {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthEq μ (dirFlatDilation E B μ R I i)
      (-(dirFlatErosion E B μ R (fun j ↦ -I j) i)) :=
  (isDirectionalFlatPair_dirFlat E h0 μ R).dilation_depthEq_neg_erosion h0 I hi

/-- Antipodal $h$-duality for `dirFlatOpening` and `dirFlatClosing`. -/
theorem dirFlatOpening_depthEq_neg_dirFlatClosing {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthEq μ (dirFlatOpening E B μ R I i)
      (-(dirFlatClosing E B μ R (fun j ↦ -I j) i)) :=
  (isDirectionalFlatPair_dirFlat E h0 μ R).opening_depthEq_neg_closing h0 I hi

/-- $h$-idempotence of `dirFlatOpening` on `E` for `IsCenteredSymmetricSet B`. -/
theorem dirFlatOpening_depthEq_idempotent {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthEq μ (dirFlatOpening E B μ R (dirFlatOpening E B μ R I) i)
      (dirFlatOpening E B μ R I i) :=
  (isDirectionalFlatPair_dirFlat E (mem_zero_of_centered hB) μ R).opening_depthEq_idempotent
    (mem_zero_of_centered hB) (isSymmetricSet_of_centered hB) I hi

/-- $h$-idempotence of `dirFlatClosing` on `E` for `IsCenteredSymmetricSet B`. -/
theorem dirFlatClosing_depthEq_idempotent {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthEq μ (dirFlatClosing E B μ R (dirFlatClosing E B μ R I) i)
      (dirFlatClosing E B μ R I i) :=
  (isDirectionalFlatPair_dirFlat E (mem_zero_of_centered hB) μ R).closing_depthEq_idempotent
    (mem_zero_of_centered hB) (isSymmetricSet_of_centered hB) I hi

/-- $h$-monotonicity of all four flat directional operators on `E`. -/
theorem dirFlatOperators_mono_depthLe {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    {I I' : α → UnitSphere 3} (hle : ∀ j ∈ E, depthLe μ (I j) (I' j))
    {i : α} (hi : i ∈ E) :
    depthLe μ (dirFlatErosion E B μ R I i) (dirFlatErosion E B μ R I' i) ∧
      depthLe μ (dirFlatDilation E B μ R I i) (dirFlatDilation E B μ R I' i) ∧
      depthLe μ (dirFlatOpening E B μ R I i) (dirFlatOpening E B μ R I' i) ∧
      depthLe μ (dirFlatClosing E B μ R I i) (dirFlatClosing E B μ R I' i) := by
  have hp := isDirectionalFlatPair_dirFlat E h0 μ R
  have h1 : ∀ k ∈ E, depthLe μ (dirFlatErosion E B μ R I k) (dirFlatErosion E B μ R I' k) :=
    fun k hk ↦ (hp.erosion_dilation_mono_depthLe h0 hle hk).1
  have h2 : ∀ k ∈ E, depthLe μ (dirFlatDilation E B μ R I k) (dirFlatDilation E B μ R I' k) :=
    fun k hk ↦ (hp.erosion_dilation_mono_depthLe h0 hle hk).2
  exact ⟨h1 i hi, h2 i hi, (hp.erosion_dilation_mono_depthLe h0 h1 hi).2,
    (hp.erosion_dilation_mono_depthLe h0 h2 hi).1⟩

/-- Exact $h$-distributivity of `dirFlatDilation` and `dirFlatErosion` over pointwise depth
suprema and infima on `UnitSphere 3`. -/
theorem dirFlatDilation_erosion_distributive_depth {α : Type*} [AddGroup α] {ι : Type*}
    [Nonempty ι] {E : Finset α} {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (I : ι → α → UnitSphere 3)
    (I_sup I_inf : α → UnitSphere 3)
    (hsup : ∀ j ∈ E, angularProjDepth μ (I_sup j) = ⨆ l, angularProjDepth μ (I l j))
    (hinf : ∀ j ∈ E, angularProjDepth μ (I_inf j) = ⨅ l, angularProjDepth μ (I l j))
    {i : α} (hi : i ∈ E) :
    angularProjDepth μ (dirFlatDilation E B μ R I_sup i) =
        ⨆ l, angularProjDepth μ (dirFlatDilation E B μ R (I l) i) ∧
      angularProjDepth μ (dirFlatErosion E B μ R I_inf i) =
        ⨅ l, angularProjDepth μ (dirFlatErosion E B μ R (I l) i) := by
  have hbdd_sup : BddAbove (range fun m ↦ angularProjDepth μ (dirFlatDilation E B μ R (I m) i)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact angularProjDepth_le_one μ _⟩
  have hbdd_inf : BddBelow (range fun m ↦ angularProjDepth μ (dirFlatErosion E B μ R (I m) i)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact angularProjDepth_nonneg μ _⟩
  have h1 : angularProjDepth μ (dirFlatDilation E B μ R I_sup i) =
      ⨆ l, angularProjDepth μ (dirFlatDilation E B μ R (I l) i) := by
    refine le_antisymm ?_ (ciSup_le fun l ↦ ?_)
    · rw [angularProjDepth_dirFlatDilation μ R I_sup hi h0, flatRealDilationOn_def]
      refine csSup_le ⟨_, i, ⟨hi, by simpa using h0⟩, rfl⟩ ?_
      rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; dsimp only; rw [hsup j hjE]
      exact ciSup_le fun l ↦
        (le_angularProjDepth_dirFlatDilation μ R (I l) hjE hjB).trans (le_ciSup hbdd_sup l)
    · rw [angularProjDepth_dirFlatDilation μ R (I l) hi h0, flatRealDilationOn_def]
      refine csSup_le ⟨_, i, ⟨hi, by simpa using h0⟩, rfl⟩ ?_
      rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; dsimp only
      have hbd : BddAbove (range fun m ↦ angularProjDepth μ (I m j)) :=
        ⟨1, by rintro _ ⟨m, rfl⟩; exact angularProjDepth_le_one μ (I m j)⟩
      exact (le_ciSup hbd l).trans ((hsup j hjE) ▸
        le_angularProjDepth_dirFlatDilation μ R I_sup hjE hjB)
  refine ⟨h1, le_antisymm (le_ciInf fun l ↦ ?_) ?_⟩
  · rw [angularProjDepth_dirFlatErosion μ R (I l) hi h0, flatRealErosionOn_def]
    refine le_csInf ⟨_, i, ⟨hi, by simpa using h0⟩, rfl⟩ ?_
    rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; dsimp only
    have hbd : BddBelow (range fun m ↦ angularProjDepth μ (I m j)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact angularProjDepth_nonneg μ (I m j)⟩
    exact (angularProjDepth_dirFlatErosion_le μ R I_inf hjE hjB).trans
      ((hinf j hjE).symm ▸ ciInf_le hbd l)
  · rw [angularProjDepth_dirFlatErosion μ R I_inf hi h0, flatRealErosionOn_def]
    refine le_csInf ⟨_, i, ⟨hi, by simpa using h0⟩, rfl⟩ ?_
    rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩; dsimp only; rw [hinf j hjE]
    exact le_ciInf fun l ↦
      (ciInf_le hbdd_inf l).trans (angularProjDepth_dirFlatErosion_le μ R (I l) hjE hjB)

/-- Non-linearity of flat directional morphology in the $h$-order (`depthLe`). -/
theorem exists_nonlinear_dirFlatDilation :
    ∃ (E : Finset ℤ) (B : Set ℤ) (I₁ I₂ I_sum : ℤ → UnitSphere 3),
      IsCenteredSymmetricSet B ∧ (0 : ℤ) ∈ E ∧
      (∀ k ∈ E, angularProjDepth northPole3 (I_sum k) =
        (angularProjDepth northPole3 (I₁ k) + angularProjDepth northPole3 (I₂ k)) / 2) ∧
      angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I_sum 0) ≠
        (angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I₁ 0) +
          angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I₂ 0)) / 2 := by
  let E : Finset ℤ := {0, 1}
  let B : Set ℤ := {-1, 0, 1}
  let s : UnitSphere 3 := -northPole3
  let n : UnitSphere 3 := northPole3
  let e : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
  let I₁ : ℤ → UnitSphere 3 := fun k ↦ if k = 0 then n else s
  let I₂ : ℤ → UnitSphere 3 := fun k ↦ if k = 0 then s else n
  let I_sum : ℤ → UnitSphere 3 := fun _ ↦ e
  have hB : IsCenteredSymmetricSet B := by
    rw [isCenteredSymmetricSet_iff]; refine ⟨by simp [B], fun x ↦ ?_⟩
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have he : angularProjDepth northPole3 e = 1 / 2 := by
    rw [angularProjDepth_northPole3]; change (1 + Real.cos (Real.pi / 2)) / 2 = 1 / 2
    rw [Real.cos_pi_div_two]; norm_num
  refine ⟨E, B, I₁, I₂, I_sum, hB, by simp [E], fun k hk ↦ ?_, ?_⟩
  · fin_cases hk <;> simp [I_sum, I₁, I₂, n, s, he]
  · have h1 : angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I₁ 0) = 1 := by
      refine le_antisymm (angularProjDepth_le_one _ _) ?_
      simpa [I₁, n] using le_angularProjDepth_dirFlatDilation northPole3 1 I₁
        (show (0 : ℤ) ∈ E by simp [E]) (show (0 : ℤ) - 0 ∈ B by simp [B])
    have h2 : angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I₂ 0) = 1 := by
      refine le_antisymm (angularProjDepth_le_one _ _) ?_
      simpa [I₂, n] using le_angularProjDepth_dirFlatDilation northPole3 1 I₂
        (show (1 : ℤ) ∈ E by simp [E]) (show (1 : ℤ) - 0 ∈ B by simp [B])
    have hs_eq :
        angularProjDepth northPole3 (dirFlatDilation E B northPole3 1 I_sum 0) = 1 / 2 := by
      obtain ⟨j, _, _, hj⟩ := dirFlatDilation_mem northPole3 1 I_sum
        (show (0 : ℤ) ∈ E by simp [E]) (mem_zero_of_centered hB)
      rw [hj]; exact he
    rw [h1, h2, hs_eq]; norm_num

/-- Five-term $h$-ordering chain for Variant A: `ε_B(I) ≤_h γ_B(I) ≤_h I ≤_h φ_B(I) ≤_h δ_B(I)`
at every `i ∈ E` when `IsCenteredSymmetricSet B`. -/
theorem dirFlatOperators_order_chain {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthLe μ (dirFlatErosion E B μ R I i) (dirFlatOpening E B μ R I i) ∧
      depthLe μ (dirFlatOpening E B μ R I i) (I i) ∧
      depthLe μ (I i) (dirFlatClosing E B μ R I i) ∧
      depthLe μ (dirFlatClosing E B μ R I i) (dirFlatDilation E B μ R I i) :=
  (isDirectionalFlatPair_dirFlat E (mem_zero_of_centered hB) μ R).order_chain
    (mem_zero_of_centered hB) (isSymmetricSet_of_centered hB) I hi

/-- Source tie-breaking discrepancy on `UnitSphere 3`: using smallest longitude `rotatedLongitude R`
for both erosion and dilation (`dirFlatErosion`, `dirFlatDilation`) violates vector-level
extensivity of dilation in `lexDepthLe` and violates strict vector-equality idempotence of
`dirFlatOpening` (even though `depthEq` idempotence holds). -/
theorem exists_dirFlatOpening_not_strictly_idempotent :
    let E₂ : Finset ℤ := {0, 1}
    let B : Set ℤ := {-1, 0, 1}
    let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
    let x₂ : UnitSphere 3 := sphericalCoord (Real.pi / 2) (Real.pi / 2)
    let I₂ : ℤ → UnitSphere 3 := fun k ↦ if k = 0 then x₁ else x₂
    let E₅ : Finset ℤ := {0, 1, 2, 3, 4}
    let I₅ : ℤ → UnitSphere 3 := fun k ↦ if k ≤ 2 then x₂ else x₁
    IsCenteredSymmetricSet B ∧ x₁ ≠ x₂ ∧
      ¬ lexDepthLe northPole3 1 (I₂ 1) (dirFlatDilation E₂ B northPole3 1 I₂ 1) ∧
      dirFlatOpening E₅ B northPole3 1 (dirFlatOpening E₅ B northPole3 1 I₅) 0 ≠
        dirFlatOpening E₅ B northPole3 1 I₅ 0 := by
  dsimp only
  let E₂ : Finset ℤ := {0, 1}
  let B : Set ℤ := {-1, 0, 1}
  let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
  let x₂ : UnitSphere 3 := sphericalCoord (Real.pi / 2) (Real.pi / 2)
  let I₂ : ℤ → UnitSphere 3 := fun k ↦ if k = 0 then x₁ else x₂
  let E₅ : Finset ℤ := {0, 1, 2, 3, 4}
  let I₅ : ℤ → UnitSphere 3 := fun k ↦ if k ≤ 2 then x₂ else x₁
  have hB : IsCenteredSymmetricSet B := by
    rw [isCenteredSymmetricSet_iff]; refine ⟨by simp [B], fun x ↦ ?_⟩
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hθ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hl₁ : rotatedLongitude 1 x₁ = 0 := by
    rw [rotatedLongitude_def, soSphereAct_one]
    exact longitude_sphericalCoord ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ
  have hl₂ : rotatedLongitude 1 x₂ = Real.pi / 2 := by
    rw [rotatedLongitude_def, soSphereAct_one]
    exact longitude_sphericalCoord ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have hl := congrArg (rotatedLongitude 1) h; rw [hl₁, hl₂] at hl; linarith [Real.pi_pos]
  have hd₁ : angularProjDepth northPole3 x₁ = 1 / 2 := by
    rw [angularProjDepth_northPole3]; change (1 + Real.cos (Real.pi / 2)) / 2 = 1 / 2
    rw [Real.cos_pi_div_two]; norm_num
  have hd₂ : angularProjDepth northPole3 x₂ = 1 / 2 := by
    rw [angularProjDepth_northPole3]; change (1 + Real.cos (Real.pi / 2)) / 2 = 1 / 2
    rw [Real.cos_pi_div_two]; norm_num
  have hdil_eq : ∀ {E : Finset ℤ} {J : ℤ → UnitSphere 3} {i j₀ : ℤ},
      j₀ ∈ E → j₀ - i ∈ B → J j₀ = x₁ →
      (∀ j ∈ E, j - i ∈ B → J j = x₁ ∨ J j = x₂) →
      dirFlatDilation E B northPole3 1 J i = x₁ := by
    intro E J i j₀ hj₀E hj₀B hj₀val hrange
    obtain ⟨j, hjE, hjB, hjval⟩ :=
      dirFlatDilation_mem_of_nonempty northPole3 1 J ⟨j₀, mem_windowFinset.mpr ⟨hj₀E, hj₀B⟩⟩
    rcases hrange j hjE hjB with h1 | h2
    · exact hjval.trans h1
    · have hlon := rotatedLongitude_dirFlatDilation_le northPole3 1 J hj₀E hj₀B
        (by rw [hj₀val, hjval, h2, hd₁, hd₂])
      rw [hj₀val, hjval, h2, hl₁, hl₂] at hlon; linarith [Real.pi_pos]
  have hero_eq_x₁ : ∀ {E : Finset ℤ} {J : ℤ → UnitSphere 3} {i j₀ : ℤ},
      j₀ ∈ E → j₀ - i ∈ B → J j₀ = x₁ →
      (∀ j ∈ E, j - i ∈ B → J j = x₁ ∨ J j = x₂) →
      dirFlatErosion E B northPole3 1 J i = x₁ := by
    intro E J i j₀ hj₀E hj₀B hj₀val hrange
    obtain ⟨j, hjE, hjB, hjval⟩ :=
      dirFlatErosion_mem_of_nonempty northPole3 1 J ⟨j₀, mem_windowFinset.mpr ⟨hj₀E, hj₀B⟩⟩
    rcases hrange j hjE hjB with h1 | h2
    · exact hjval.trans h1
    · have hlon := rotatedLongitude_dirFlatErosion_le northPole3 1 J hj₀E hj₀B
        (by rw [hj₀val, hjval, h2, hd₁, hd₂])
      rw [hj₀val, hjval, h2, hl₁, hl₂] at hlon; linarith [Real.pi_pos]
  have hconst_x₂ : ∀ {E : Finset ℤ} {J : ℤ → UnitSphere 3} {i : ℤ},
      i ∈ E → (∀ j ∈ E, j - i ∈ B → J j = x₂) →
      dirFlatDilation E B northPole3 1 J i = x₂ ∧
      dirFlatErosion E B northPole3 1 J i = x₂ := by
    intro E J i hi hconst
    obtain ⟨j₁, hj₁E, hj₁B, hj₁val⟩ :=
      dirFlatDilation_mem northPole3 1 J hi (mem_zero_of_centered hB)
    obtain ⟨j₂, hj₂E, hj₂B, hj₂val⟩ :=
      dirFlatErosion_mem northPole3 1 J hi (mem_zero_of_centered hB)
    exact ⟨hj₁val.trans (hconst j₁ hj₁E hj₁B), hj₂val.trans (hconst j₂ hj₂E hj₂B)⟩
  have hnot_ext : ¬ lexDepthLe northPole3 1 (I₂ 1) (dirFlatDilation E₂ B northPole3 1 I₂ 1) := by
    have hdil1 : dirFlatDilation E₂ B northPole3 1 I₂ 1 = x₁ :=
      hdil_eq (j₀ := 0) (by simp [E₂]) (by simp [B]) (by simp [I₂]) fun j _ _ ↦ by
        dsimp only [I₂]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [hdil1, show I₂ 1 = x₂ by simp [I₂], lexDepthLe_iff, hd₂, hd₁, hl₂, hl₁]
    intro h; rcases h with hlt | ⟨_, hle⟩ <;> linarith [Real.pi_pos]
  have hBmem : ∀ j k : ℤ, j - k ∈ B → j = k - 1 ∨ j = k ∨ j = k + 1 := fun j k hjB ↦ by
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hjB; omega
  have hero5 : ∀ k ∈ E₅, dirFlatErosion E₅ B northPole3 1 I₅ k =
      if k ≤ 1 then x₂ else x₁ := by
    intro k hk
    have hr : ∀ j ∈ E₅, j - k ∈ B → I₅ j = x₁ ∨ I₅ j = x₂ := fun j _ _ ↦ by
      dsimp only [I₅]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    fin_cases hk
    · rw [ite_eq_left (by omega)]
      exact (hconst_x₂ (by simp [E₅]) fun j _ hB' ↦ by
        rcases hBmem j 0 hB' with rfl | rfl | rfl <;> simp [I₅]).2
    · rw [ite_eq_left (by omega)]
      exact (hconst_x₂ (by simp [E₅]) fun j _ hB' ↦ by
        rcases hBmem j 1 hB' with rfl | rfl | rfl <;> simp [I₅]).2
    · rw [ite_eq_right (by omega)]
      exact hero_eq_x₁ (j₀ := 3) (by simp [E₅]) (by simp [B]) (by simp [I₅]) hr
    · rw [ite_eq_right (by omega)]
      exact hero_eq_x₁ (j₀ := 3) (by simp [E₅]) (by simp [B]) (by simp [I₅]) hr
    · rw [ite_eq_right (by omega)]
      exact hero_eq_x₁ (j₀ := 4) (by simp [E₅]) (by simp [B]) (by simp [I₅]) hr
  have hopen5 : ∀ k ∈ E₅, dirFlatOpening E₅ B northPole3 1 I₅ k =
      if k = 0 then x₂ else x₁ := by
    intro k hk; rw [dirFlatOpening_def]
    have hr : ∀ j ∈ E₅, j - k ∈ B →
        dirFlatErosion E₅ B northPole3 1 I₅ j = x₁ ∨
        dirFlatErosion E₅ B northPole3 1 I₅ j = x₂ := fun j hj _ ↦ by
      rw [hero5 j hj]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    fin_cases hk
    · rw [ite_eq_left rfl]
      exact (hconst_x₂ (by simp [E₅]) fun j hj hB' ↦ by
        rw [hero5 j hj]; rcases hBmem j 0 hB' with rfl | rfl | rfl <;> simp).1
    · rw [ite_eq_right (by omega)]
      exact hdil_eq (j₀ := 2) (by simp [E₅]) (by simp [B]) (by simp [hero5 2 (by simp [E₅])]) hr
    · rw [ite_eq_right (by omega)]
      exact hdil_eq (j₀ := 2) (by simp [E₅]) (by simp [B]) (by simp [hero5 2 (by simp [E₅])]) hr
    · rw [ite_eq_right (by omega)]
      exact hdil_eq (j₀ := 3) (by simp [E₅]) (by simp [B]) (by simp [hero5 3 (by simp [E₅])]) hr
    · rw [ite_eq_right (by omega)]
      exact hdil_eq (j₀ := 4) (by simp [E₅]) (by simp [B]) (by simp [hero5 4 (by simp [E₅])]) hr
  have hero_open5 : ∀ k ∈ E₅,
      dirFlatErosion E₅ B northPole3 1 (dirFlatOpening E₅ B northPole3 1 I₅) k = x₁ := by
    intro k hk
    have hr : ∀ j ∈ E₅, j - k ∈ B →
        dirFlatOpening E₅ B northPole3 1 I₅ j = x₁ ∨
        dirFlatOpening E₅ B northPole3 1 I₅ j = x₂ := fun j hj _ ↦ by
      rw [hopen5 j hj]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    fin_cases hk
    · exact hero_eq_x₁ (j₀ := 1) (by simp [E₅]) (by simp [B])
        (by simp [hopen5 1 (by simp [E₅])]) hr
    · exact hero_eq_x₁ (j₀ := 1) (by simp [E₅]) (by simp [B])
        (by simp [hopen5 1 (by simp [E₅])]) hr
    · exact hero_eq_x₁ (j₀ := 2) (by simp [E₅]) (by simp [B])
        (by simp [hopen5 2 (by simp [E₅])]) hr
    · exact hero_eq_x₁ (j₀ := 3) (by simp [E₅]) (by simp [B])
        (by simp [hopen5 3 (by simp [E₅])]) hr
    · exact hero_eq_x₁ (j₀ := 4) (by simp [E₅]) (by simp [B])
        (by simp [hopen5 4 (by simp [E₅])]) hr
  have hopen_open5_0 :
      dirFlatOpening E₅ B northPole3 1 (dirFlatOpening E₅ B northPole3 1 I₅) 0 = x₁ := by
    rw [dirFlatOpening_def]
    exact hdil_eq (j₀ := 0) (by simp [E₅]) (by simp [B])
      (hero_open5 0 (by simp [E₅])) fun j hj _ ↦ Or.inl (hero_open5 j hj)
  have hopen5_0 : dirFlatOpening E₅ B northPole3 1 I₅ 0 = x₂ := by
    rw [hopen5 0 (by simp [E₅]), ite_eq_left rfl]
  refine ⟨hB, hne, hnot_ext, ?_⟩
  rw [hopen_open5_0, hopen5_0]; exact hne

end Papers.arxiv_2311_10639
end
