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

public import Papers.arxiv_2311_10639.DirectionalMorphology
import Mathlib.Data.Finset.Max

/-!
# Dual Lexicographic Directional Morphology, Gradient, Laplacian, and Shock Filters

This module complements `Papers.arxiv_2311_10639.DirectionalMorphology` with Section 3's
dual lexicographic total-order operators (Velasco-Forero & Angulo tie-breaking), morphological
gradient, morphological Laplacian, shock filter, and Section 5.1 filtering theorems for
Konstantin Hauch and Claudia Redenbach, *Mathematical morphology on directional data*,
`arXiv:2311.10639v1`, under standard Lean axioms.

## Main declarations

* **Dual lexicographic total-order operators (Variant B)**: `dirLexErosion`, `dirLexDilation`,
  `dirLexOpening`, `dirLexClosing`, strict `lexDepthLe` Galois adjunction, strict `UnitSphere 3`
  vector-equality idempotence of opening and closing (`dirLexOpening_idempotent`,
  `dirLexClosing_idempotent`), the 2D (`Fin 2 → ℤ`) $3 \times 3$-square non-extensivity and
  non-idempotence counterexample for smallest-longitude tie-breaking
  (`exists_dirFlatOpening_2d_square_not_strictly_idempotent`), five-term `lexDepthLe` ordering
  chain, binary `lexSup`/`lexInf` distributivity, full-grid and finite-grid $\mathbb{Z}^q$
  Minkowski sum chain rules (`dirLexDilation_eq_dirLexFullDilation`,
  `dirLexErosion_eq_dirLexFullErosion`, `dirLexDilation_comp_eq`, `dirLexErosion_comp_eq`,
  `dirLexDilation_comp_eq_on_finset`, `dirLexErosion_comp_eq_on_finset`), and $h$-ordering
  (`depthEq`) Minkowski sum chain rules (`dirFlatDilation_comp_depthEq`,
  `dirFlatErosion_comp_depthEq`).
* **Morphological gradient, Laplacian, shock filter, and Section 5.1 filtering theorems**:
  `dirMorphGradient`, `dirDilationDiff`, `dirErosionDiff`, `dirMorphLaplacian`, `dirShockFilter`,
  and object/hole removal guarantees (`dirFlatOpening_removes_small_foreground`,
  `dirFlatClosing_fills_small_hole`, `dirShockFilter_mem_window`).

## Source correspondence

* Section 3 (`templateArxiv.tex`, lines 580–653): `dirLexErosion`, `dirLexDilation`,
  `dirLexOpening`, `dirLexClosing`, `dirLexDilation_adjunction_lexDepthLe`,
  `dirLexOpening_idempotent`, `dirLexClosing_idempotent`, `dirLexDilation_eq_dirLexFullDilation`,
  `dirLexErosion_eq_dirLexFullErosion`, `dirLexDilation_comp_eq`, `dirLexErosion_comp_eq`,
  `dirLexDilation_comp_eq_on_finset`, `dirLexErosion_comp_eq_on_finset`,
  `dirFlatDilation_comp_depthEq`, `dirFlatErosion_comp_depthEq`,
  `exists_dirFlatOpening_2d_square_not_strictly_idempotent`, `dirMorphGradient`, `dirDilationDiff`,
  `dirErosionDiff`, `dirMorphLaplacian`, `dirShockFilter`.
* Section 5.1 (`templateArxiv.tex`, lines 1012–1030): `dirShockFilter_mem_window`,
  `dirFlatOpening_removes_small_foreground`, `dirFlatClosing_fills_small_hole`.

## Formalization Notes

* In `arXiv:2311.10639v1`, Section 3 (lines 609–612) breaks equal-depth ties by smallest rotated
  longitude for both erosion and dilation (`dirFlatErosion`, `dirFlatDilation`). Directly in the
  paper's primary 2D (`Fin 2 → ℤ`) setting on `UnitSphere 3` with the centered symmetric
  $3 \times 3$ square structuring element `B`, this tie-breaker violates strict `lexDepthLe`
  extensivity of dilation and strict vector-equality idempotence of opening on a `5 × 3` grid
  (`exists_dirFlatOpening_2d_square_not_strictly_idempotent`), whereas `dirLexOpening` is strictly
  idempotent (`dirLexOpening_idempotent`).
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

/-! ### 1. Variant B: Dual Lexicographic Total-Order Operators (Velasco-Forero & Angulo) -/

/-- Dual lexicographic erosion `ε_B^{lex}(I)(i)` minimizing `lexDepthCode μ R` over the window
`windowFinset E B i` (`= dirFlatErosion`). -/
@[expose] noncomputable def dirLexErosion {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : UnitSphere 3 :=
  argminOf (windowFinset E B i) I (lexDepthCode μ R) (I i)

/-- Dual lexicographic dilation `δ_B^{lex}(I)(i)` maximizing `lexDepthCode μ R` over the window
`windowFinset E B i` (largest rotated longitude on maximal-depth ties). -/
@[expose] noncomputable def dirLexDilation {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : UnitSphere 3 :=
  argmaxOf (windowFinset E B i) I (lexDepthCode μ R) (I i)

/-- Dual lexicographic opening `γ_B^{lex}(I) = δ_B^{lex}(ε_B^{lex}(I))`. -/
@[expose] noncomputable def dirLexOpening {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) : α → UnitSphere 3 :=
  dirLexDilation E B μ R (dirLexErosion E B μ R I)

/-- Dual lexicographic closing `φ_B^{lex}(I) = ε_B^{lex}(δ_B^{lex}(I))`. -/
@[expose] noncomputable def dirLexClosing {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) : α → UnitSphere 3 :=
  dirLexErosion E B μ R (dirLexDilation E B μ R I)

/-- `dirLexErosion` coincides identically with `dirFlatErosion`. -/
theorem dirLexErosion_eq_dirFlatErosion {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) :
    dirLexErosion E B μ R I = dirFlatErosion E B μ R I := by rfl

/-- Definitional unfolding lemma for `dirLexErosion`. -/
theorem dirLexErosion_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirLexErosion E B μ R I i =
      argminOf (windowFinset E B i) I (lexDepthCode μ R) (I i) := rfl

/-- Definitional unfolding lemma for `dirLexDilation`. -/
theorem dirLexDilation_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirLexDilation E B μ R I i =
      argmaxOf (windowFinset E B i) I (lexDepthCode μ R) (I i) := rfl

/-- Definitional unfolding lemma for `dirLexOpening`. -/
theorem dirLexOpening_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) :
    dirLexOpening E B μ R I = dirLexDilation E B μ R (dirLexErosion E B μ R I) := by rfl

/-- Definitional unfolding lemma for `dirLexClosing`. -/
theorem dirLexClosing_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) :
    dirLexClosing E B μ R I = dirLexErosion E B μ R (dirLexDilation E B μ R I) := by rfl

/-- Window pixel-value selection for `dirLexErosion` when the local window is nonempty. -/
theorem dirLexErosion_mem_of_nonempty {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin : (windowFinset E B i).Nonempty) :
    ∃ j ∈ E, j - i ∈ B ∧ dirLexErosion E B μ R I i = I j :=
  dirFlatErosion_mem_of_nonempty μ R I hwin

/-- Window pixel-value selection for `dirLexDilation` when the local window is nonempty. -/
theorem dirLexDilation_mem_of_nonempty {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin : (windowFinset E B i).Nonempty) :
    ∃ j ∈ E, j - i ∈ B ∧ dirLexDilation E B μ R I i = I j := by
  obtain ⟨j, hj, hEq⟩ := (argmaxOf_spec hwin I (lexDepthCode μ R) (I i)).1
  rw [mem_windowFinset] at hj; exact ⟨j, hj.1, hj.2, hEq⟩

/-- Lexicographic lower bound: `dirLexErosion E B μ R I i ≤_lex I j` for every window pixel. -/
theorem dirLexErosion_lexDepthLe {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B) :
    lexDepthLe μ R (dirLexErosion E B μ R I i) (I j) :=
  dirFlatErosion_lexDepthLe μ R I hjE hjB

/-- Lexicographic upper bound: `I j ≤_lex dirLexDilation E B μ R I i` for every window pixel. -/
theorem lexDepthLe_dirLexDilation {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i j : α} (hjE : j ∈ E) (hjB : j - i ∈ B) :
    lexDepthLe μ R (I j) (dirLexDilation E B μ R I i) := by
  have hj : j ∈ windowFinset E B i := mem_windowFinset.mpr ⟨hjE, hjB⟩
  exact (argmaxOf_spec ⟨j, hj⟩ I (lexDepthCode μ R) (I i)).2 j hj

/-- Exact `dirLexErosion` characterization via `lexDepthLe` lower bounds on the window. -/
theorem le_dirLexErosion_iff_forall {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hwin : (windowFinset E B i).Nonempty) (y : UnitSphere 3) :
    lexDepthLe μ R y (dirLexErosion E B μ R I i) ↔
      ∀ j ∈ E, j - i ∈ B → lexDepthLe μ R y (I j) := by
  refine ⟨fun hy j hjE hjB ↦ lexDepthLe_trans hy (dirLexErosion_lexDepthLe μ R I hjE hjB), ?_⟩
  intro h; obtain ⟨j₀, hj₀E, hj₀B, hj₀eq⟩ := dirLexErosion_mem_of_nonempty μ R I hwin
  rw [hj₀eq]; exact h j₀ hj₀E hj₀B

/-- Exact `dirLexDilation` characterization via `lexDepthLe` upper bounds on the window. -/
theorem dirLexDilation_le_iff_forall {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hwin : (windowFinset E B i).Nonempty) (y : UnitSphere 3) :
    lexDepthLe μ R (dirLexDilation E B μ R I i) y ↔
      ∀ j ∈ E, j - i ∈ B → lexDepthLe μ R (I j) y := by
  refine ⟨fun hy j hjE hjB ↦ lexDepthLe_trans (lexDepthLe_dirLexDilation μ R I hjE hjB) hy, ?_⟩
  intro h; obtain ⟨j₀, hj₀E, hj₀B, hj₀eq⟩ := dirLexDilation_mem_of_nonempty μ R I hwin
  rw [hj₀eq]; exact h j₀ hj₀E hj₀B

/-- Implicit depth identity for `dirLexDilation` at `i ∈ E` when `0 ∈ B`. -/
theorem angularProjDepth_dirLexDilation {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3)
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) :
    angularProjDepth μ (dirLexDilation E B μ R I i) =
      flatRealDilationOn (E : Set α) B (fun j ↦ angularProjDepth μ (I j)) i := by
  obtain ⟨j₀, hj₀E, hj₀B, hj₀eq⟩ := dirLexDilation_mem_of_nonempty μ R I
    (windowFinset_nonempty hi h0)
  rw [flatRealDilationOn_def]
  have hne : ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}).Nonempty :=
    ⟨angularProjDepth μ (I j₀), j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hbdd : BddAbove
        ((fun j ↦ angularProjDepth μ (I j)) '' {j ∈ (E : Set α) | j - i ∈ B}) :=
      ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one μ (I j)⟩
    rw [hj₀eq]; exact le_csSup hbdd ⟨j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  · rintro _ ⟨j, ⟨hjE, hjB⟩, rfl⟩
    exact depthLe_of_lexDepthLe (lexDepthLe_dirLexDilation μ R I hjE hjB)

/-- `(dirLexErosion, dirLexDilation)` instantiates `IsDirectionalFlatPair` on `UnitSphere 3`. -/
theorem isDirectionalFlatPair_dirLex {α : Type*} [AddGroup α] (E : Finset α) {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ) :
    IsDirectionalFlatPair (E : Set α) B μ (dirLexErosion E B μ R) (dirLexDilation E B μ R) :=
  ⟨fun I _ hi ↦ angularProjDepth_dirFlatErosion μ R I hi h0,
   fun I _ hi ↦ angularProjDepth_dirLexDilation μ R I hi h0⟩

/-- Strict vector-level Galois adjunction for `(dirLexDilation, dirLexErosion)` in `lexDepthLe`
whenever `IsCenteredSymmetricSet B`. -/
theorem dirLexDilation_adjunction_lexDepthLe {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I J : α → UnitSphere 3) :
    (∀ i ∈ E, lexDepthLe μ R (dirLexDilation E B μ R I i) (J i)) ↔
      (∀ i ∈ E, lexDepthLe μ R (I i) (dirLexErosion E B μ R J i)) := by
  refine ⟨fun h j hjE ↦ ?_, fun h i hiE ↦ ?_⟩
  · rw [le_dirLexErosion_iff_forall μ R J (windowFinset_nonempty hjE (mem_zero_of_centered hB))]
    intro i hiE hijB
    have hjiB : j - i ∈ B := by
      rw [← neg_sub i j]; exact (isSymmetricSet_of_centered hB).neg_mem hijB
    exact lexDepthLe_trans (lexDepthLe_dirLexDilation μ R I hjE hjiB) (h i hiE)
  · rw [dirLexDilation_le_iff_forall μ R I (windowFinset_nonempty hiE (mem_zero_of_centered hB))]
    intro j hjE hjiB
    have hijB : i - j ∈ B := by
      rw [← neg_sub j i]; exact (isSymmetricSet_of_centered hB).neg_mem hjiB
    exact lexDepthLe_trans (h j hjE) (dirLexErosion_lexDepthLe μ R J hiE hijB)

/-- Monotonicity of `dirLexErosion` and `dirLexDilation` in `lexDepthLe` when `0 ∈ B`. -/
theorem dirLexErosion_dilation_mono_lexDepthLe {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    {I I' : α → UnitSphere 3} (hle : ∀ j ∈ E, lexDepthLe μ R (I j) (I' j))
    {i : α} (hi : i ∈ E) :
    lexDepthLe μ R (dirLexErosion E B μ R I i) (dirLexErosion E B μ R I' i) ∧
      lexDepthLe μ R (dirLexDilation E B μ R I i) (dirLexDilation E B μ R I' i) := by
  have hwin := windowFinset_nonempty hi h0
  refine ⟨?_, ?_⟩
  · rw [le_dirLexErosion_iff_forall μ R I' hwin]
    exact fun j hjE hjB ↦ lexDepthLe_trans (dirLexErosion_lexDepthLe μ R I hjE hjB) (hle j hjE)
  · rw [dirLexDilation_le_iff_forall μ R I hwin]
    exact fun j hjE hjB ↦ lexDepthLe_trans (hle j hjE) (lexDepthLe_dirLexDilation μ R I' hjE hjB)

/-- Anti-extensivity of `dirLexOpening` in `lexDepthLe` on `E` for `IsCenteredSymmetricSet B`. -/
theorem dirLexOpening_lexDepthLe_self {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) :
    ∀ i ∈ E, lexDepthLe μ R (dirLexOpening E B μ R I i) (I i) :=
  (dirLexDilation_adjunction_lexDepthLe hB μ R (dirLexErosion E B μ R I) I).mpr
    (fun _ _ ↦ lexDepthLe_refl _ _ _)

/-- Extensivity of `dirLexClosing` in `lexDepthLe` on `E` for `IsCenteredSymmetricSet B`. -/
theorem self_lexDepthLe_dirLexClosing {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) :
    ∀ i ∈ E, lexDepthLe μ R (I i) (dirLexClosing E B μ R I i) :=
  (dirLexDilation_adjunction_lexDepthLe hB μ R I (dirLexDilation E B μ R I)).mp
    (fun _ _ ↦ lexDepthLe_refl _ _ _)

/-- Strict `UnitSphere 3` vector-equality idempotence of `dirLexOpening` for all `i ∈ E` when
`IsCenteredSymmetricSet B` and `soSphereAct R μ = northPole3`. -/
theorem dirLexOpening_idempotent {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    dirLexOpening E B μ R (dirLexOpening E B μ R I) i = dirLexOpening E B μ R I i := by
  refine lexDepthLe_antisymm hR
    (dirLexOpening_lexDepthLe_self hB μ R (dirLexOpening E B μ R I) i hi) ?_
  exact (dirLexErosion_dilation_mono_lexDepthLe (mem_zero_of_centered hB) μ R
    (self_lexDepthLe_dirLexClosing hB μ R (dirLexErosion E B μ R I)) hi).2

/-- Strict `UnitSphere 3` vector-equality idempotence of `dirLexClosing` for all `i ∈ E` when
`IsCenteredSymmetricSet B` and `soSphereAct R μ = northPole3`. -/
theorem dirLexClosing_idempotent {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    dirLexClosing E B μ R (dirLexClosing E B μ R I) i = dirLexClosing E B μ R I i := by
  refine lexDepthLe_antisymm hR ?_
    (self_lexDepthLe_dirLexClosing hB μ R (dirLexClosing E B μ R I) i hi)
  exact (dirLexErosion_dilation_mono_lexDepthLe (mem_zero_of_centered hB) μ R
    (dirLexOpening_lexDepthLe_self hB μ R (dirLexDilation E B μ R I)) hi).1

/-- Five-term ordering chain in the strict lexicographic order `lexDepthLe` for Variant B. -/
theorem dirLexOperators_order_chain {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (hB : IsCenteredSymmetricSet B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    lexDepthLe μ R (dirLexErosion E B μ R I i) (dirLexOpening E B μ R I i) ∧
      lexDepthLe μ R (dirLexOpening E B μ R I i) (I i) ∧
      lexDepthLe μ R (I i) (dirLexClosing E B μ R I i) ∧
      lexDepthLe μ R (dirLexClosing E B μ R I i) (dirLexDilation E B μ R I i) :=
  ⟨lexDepthLe_dirLexDilation μ R (dirLexErosion E B μ R I) hi
    (by simpa using mem_zero_of_centered hB),
   dirLexOpening_lexDepthLe_self hB μ R I i hi,
   self_lexDepthLe_dirLexClosing hB μ R I i hi,
   dirLexErosion_lexDepthLe μ R (dirLexDilation E B μ R I) hi
    (by simpa using mem_zero_of_centered hB)⟩

/-- Binary lexicographic supremum `sup_lex` on `UnitSphere 3`. -/
@[expose] noncomputable def lexSup (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) : UnitSphere 3 := by
  classical exact if lexDepthLe μ R x y then y else x

/-- Binary lexicographic infimum `inf_lex` on `UnitSphere 3`. -/
@[expose] noncomputable def lexInf (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) : UnitSphere 3 := by
  classical exact if lexDepthLe μ R x y then x else y

/-- Definitional unfolding lemma for `lexSup`. -/
theorem lexSup_def (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) :
    lexSup μ R x y = if lexDepthLe μ R x y then y else x := by
  classical exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Definitional unfolding lemma for `lexInf`. -/
theorem lexInf_def (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : UnitSphere 3) :
    lexInf μ R x y = if lexDepthLe μ R x y then x else y := by
  classical exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Binary `lexSup` distributivity of `dirLexDilation` on `UnitSphere 3` when `0 ∈ B` and
`soSphereAct R μ = northPole3`. -/
theorem dirLexDilation_lexSup {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) (I₁ I₂ : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    dirLexDilation E B μ R (fun j ↦ lexSup μ R (I₁ j) (I₂ j)) i =
      lexSup μ R (dirLexDilation E B μ R I₁ i) (dirLexDilation E B μ R I₂ i) := by
  classical
  have hle₁ : ∀ j ∈ E, lexDepthLe μ R (I₁ j) (lexSup μ R (I₁ j) (I₂ j)) := fun j _ ↦ by
    by_cases h : lexDepthLe μ R (I₁ j) (I₂ j)
    · simp [lexSup, h]
    · simp [lexSup, h]
  have hle₂ : ∀ j ∈ E, lexDepthLe μ R (I₂ j) (lexSup μ R (I₁ j) (I₂ j)) := fun j _ ↦ by
    by_cases h : lexDepthLe μ R (I₁ j) (I₂ j)
    · simp [lexSup, h]
    · simpa [lexSup, h] using (lexDepthLe_total μ R (I₁ j) (I₂ j)).resolve_left h
  have hmono₁ := (dirLexErosion_dilation_mono_lexDepthLe h0 μ R hle₁ hi).2
  have hmono₂ := (dirLexErosion_dilation_mono_lexDepthLe h0 μ R hle₂ hi).2
  refine lexDepthLe_antisymm hR ?_ ?_
  · rw [dirLexDilation_le_iff_forall μ R _ (windowFinset_nonempty hi h0)]
    intro j hjE hjB
    by_cases h₁₂ : lexDepthLe μ R (I₁ j) (I₂ j)
    · simp only [lexSup, ite_eq_left h₁₂]
      by_cases hD : lexDepthLe μ R (dirLexDilation E B μ R I₁ i) (dirLexDilation E B μ R I₂ i)
      · rw [ite_eq_left hD]; exact lexDepthLe_dirLexDilation μ R I₂ hjE hjB
      · rw [ite_eq_right hD]
        exact lexDepthLe_trans (lexDepthLe_dirLexDilation μ R I₂ hjE hjB)
          ((lexDepthLe_total μ R (dirLexDilation E B μ R I₁ i)
            (dirLexDilation E B μ R I₂ i)).resolve_left hD)
    · simp only [lexSup, ite_eq_right h₁₂]
      by_cases hD : lexDepthLe μ R (dirLexDilation E B μ R I₁ i) (dirLexDilation E B μ R I₂ i)
      · rw [ite_eq_left hD]
        exact lexDepthLe_trans (lexDepthLe_dirLexDilation μ R I₁ hjE hjB) hD
      · rw [ite_eq_right hD]; exact lexDepthLe_dirLexDilation μ R I₁ hjE hjB
  · by_cases hD : lexDepthLe μ R (dirLexDilation E B μ R I₁ i) (dirLexDilation E B μ R I₂ i)
    · simpa [lexSup, hD] using hmono₂
    · simpa [lexSup, hD] using hmono₁

/-- Binary `lexInf` distributivity of `dirLexErosion` on `UnitSphere 3` when `0 ∈ B` and
`soSphereAct R μ = northPole3`. -/
theorem dirLexErosion_lexInf {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) {μ : UnitSphere 3} {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : soSphereAct R μ = northPole3) (I₁ I₂ : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    dirLexErosion E B μ R (fun j ↦ lexInf μ R (I₁ j) (I₂ j)) i =
      lexInf μ R (dirLexErosion E B μ R I₁ i) (dirLexErosion E B μ R I₂ i) := by
  classical
  have hle₁ : ∀ j ∈ E, lexDepthLe μ R (lexInf μ R (I₁ j) (I₂ j)) (I₁ j) := fun j _ ↦ by
    by_cases h : lexDepthLe μ R (I₁ j) (I₂ j)
    · simp [lexInf, h]
    · simpa [lexInf, h] using (lexDepthLe_total μ R (I₁ j) (I₂ j)).resolve_left h
  have hle₂ : ∀ j ∈ E, lexDepthLe μ R (lexInf μ R (I₁ j) (I₂ j)) (I₂ j) := fun j _ ↦ by
    by_cases h : lexDepthLe μ R (I₁ j) (I₂ j)
    · simp [lexInf, h]
    · simp [lexInf, h]
  have hmono₁ := (dirLexErosion_dilation_mono_lexDepthLe h0 μ R hle₁ hi).1
  have hmono₂ := (dirLexErosion_dilation_mono_lexDepthLe h0 μ R hle₂ hi).1
  refine lexDepthLe_antisymm hR ?_ ?_
  · by_cases hE : lexDepthLe μ R (dirLexErosion E B μ R I₁ i) (dirLexErosion E B μ R I₂ i)
    · simpa [lexInf, hE] using hmono₁
    · simpa [lexInf, hE] using hmono₂
  · rw [le_dirLexErosion_iff_forall μ R _ (windowFinset_nonempty hi h0)]
    intro j hjE hjB
    by_cases hE : lexDepthLe μ R (dirLexErosion E B μ R I₁ i) (dirLexErosion E B μ R I₂ i)
    · rw [lexInf, ite_eq_left hE]
      by_cases h₁₂ : lexDepthLe μ R (I₁ j) (I₂ j)
      · rw [lexInf, ite_eq_left h₁₂]; exact dirLexErosion_lexDepthLe μ R I₁ hjE hjB
      · rw [lexInf, ite_eq_right h₁₂]
        exact lexDepthLe_trans hE (dirLexErosion_lexDepthLe μ R I₂ hjE hjB)
    · rw [lexInf, ite_eq_right hE]
      by_cases h₁₂ : lexDepthLe μ R (I₁ j) (I₂ j)
      · rw [lexInf, ite_eq_left h₁₂]
        exact lexDepthLe_trans ((lexDepthLe_total μ R (dirLexErosion E B μ R I₁ i)
          (dirLexErosion E B μ R I₂ i)).resolve_left hE)
          (dirLexErosion_lexDepthLe μ R I₁ hjE hjB)
      · rw [lexInf, ite_eq_right h₁₂]; exact dirLexErosion_lexDepthLe μ R I₂ hjE hjB

/-- Full-grid discrete dilation on `Fin q → ℤ` over a nonempty finite structuring element `B`. -/
@[expose] noncomputable def dirLexFullDilation (q : ℕ) (B : Finset (Fin q → ℤ))
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) : UnitSphere 3 :=
  argmaxOf (B.image (fun b ↦ i + b)) I (lexDepthCode μ R) (I i)

/-- Full-grid discrete erosion on `Fin q → ℤ` over a nonempty finite structuring element `B`. -/
@[expose] noncomputable def dirLexFullErosion (q : ℕ) (B : Finset (Fin q → ℤ))
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) : UnitSphere 3 :=
  argminOf (B.image (fun b ↦ i + b)) I (lexDepthCode μ R) (I i)

/-- Definitional unfolding lemma for `dirLexFullDilation`. -/
theorem dirLexFullDilation_def (q : ℕ) (B : Finset (Fin q → ℤ))
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) :
    dirLexFullDilation q B μ R I i =
      argmaxOf (B.image (fun b ↦ i + b)) I (lexDepthCode μ R) (I i) := rfl

/-- Definitional unfolding lemma for `dirLexFullErosion`. -/
theorem dirLexFullErosion_def (q : ℕ) (B : Finset (Fin q → ℤ))
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) :
    dirLexFullErosion q B μ R I i =
      argminOf (B.image (fun b ↦ i + b)) I (lexDepthCode μ R) (I i) := rfl

/-- Upper-bound characterization of `dirLexFullDilation` in `lexDepthLe` over a nonempty finite
structuring element `B`. -/
theorem dirLexFullDilation_le_iff {q : ℕ} {B : Finset (Fin q → ℤ)}
    (hB : B.Nonempty) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (J : (Fin q → ℤ) → UnitSphere 3) (k : Fin q → ℤ) (y : UnitSphere 3) :
    lexDepthLe μ R (dirLexFullDilation q B μ R J k) y ↔
      ∀ b ∈ B, lexDepthLe μ R (J (k + b)) y := by
  obtain ⟨⟨j₀, hj₀, hEq⟩, hmax⟩ :=
    argmaxOf_spec (hB.image (fun b ↦ k + b)) J (lexDepthCode μ R) (J k)
  rw [Finset.mem_image] at hj₀
  obtain ⟨b₀, hb₀, hb₀eq⟩ := hj₀
  refine ⟨fun hy b hb ↦ lexDepthLe_trans (hmax (k + b) (Finset.mem_image_of_mem _ hb)) hy,
    fun h ↦ ?_⟩
  change lexDepthLe μ R (argmaxOf (B.image (fun b ↦ k + b)) J (lexDepthCode μ R) (J k)) y
  rw [hEq, ← hb₀eq]; exact h b₀ hb₀

/-- Every translated pixel `J (k + b)` with `b ∈ B` lies below `dirLexFullDilation` in
`lexDepthLe`. -/
theorem le_dirLexFullDilation {q : ℕ} {B : Finset (Fin q → ℤ)}
    (hB : B.Nonempty) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (J : (Fin q → ℤ) → UnitSphere 3) (k : Fin q → ℤ) {b : Fin q → ℤ} (hb : b ∈ B) :
    lexDepthLe μ R (J (k + b)) (dirLexFullDilation q B μ R J k) :=
  (argmaxOf_spec (hB.image (fun c ↦ k + c)) J (lexDepthCode μ R) (J k)).2
    (k + b) (Finset.mem_image_of_mem _ hb)

/-- Lower-bound characterization of `dirLexFullErosion` in `lexDepthLe` over a nonempty finite
structuring element `B`. -/
theorem le_dirLexFullErosion_iff {q : ℕ} {B : Finset (Fin q → ℤ)}
    (hB : B.Nonempty) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (J : (Fin q → ℤ) → UnitSphere 3) (k : Fin q → ℤ) (y : UnitSphere 3) :
    lexDepthLe μ R y (dirLexFullErosion q B μ R J k) ↔
      ∀ b ∈ B, lexDepthLe μ R y (J (k + b)) := by
  obtain ⟨⟨j₀, hj₀, hEq⟩, hmin⟩ :=
    argminOf_spec (hB.image (fun b ↦ k + b)) J (lexDepthCode μ R) (J k)
  rw [Finset.mem_image] at hj₀
  obtain ⟨b₀, hb₀, hb₀eq⟩ := hj₀
  refine ⟨fun hy b hb ↦ lexDepthLe_trans hy (hmin (k + b) (Finset.mem_image_of_mem _ hb)),
    fun h ↦ ?_⟩
  change lexDepthLe μ R y (argminOf (B.image (fun b ↦ k + b)) J (lexDepthCode μ R) (J k))
  rw [hEq, ← hb₀eq]; exact h b₀ hb₀

/-- `dirLexFullErosion` lies below every translated pixel `J (k + b)` with `b ∈ B` in
`lexDepthLe`. -/
theorem dirLexFullErosion_le {q : ℕ} {B : Finset (Fin q → ℤ)}
    (hB : B.Nonempty) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (J : (Fin q → ℤ) → UnitSphere 3) (k : Fin q → ℤ) {b : Fin q → ℤ} (hb : b ∈ B) :
    lexDepthLe μ R (dirLexFullErosion q B μ R J k) (J (k + b)) :=
  (argminOf_spec (hB.image (fun c ↦ k + c)) J (lexDepthCode μ R) (J k)).2
    (k + b) (Finset.mem_image_of_mem _ hb)

private theorem windowFinset_coe_eq_image {q : ℕ} {E B : Finset (Fin q → ℤ)} {i : Fin q → ℤ}
    (hwin : ∀ b ∈ B, i + b ∈ E) :
    windowFinset E (B : Set (Fin q → ℤ)) i = B.image (fun b ↦ i + b) := by
  ext j
  simp only [mem_windowFinset, Finset.mem_coe, Finset.mem_image]
  refine ⟨fun ⟨_, hjB⟩ ↦ ⟨j - i, hjB, by rw [add_comm, sub_add_cancel]⟩, ?_⟩
  rintro ⟨b, hb, rfl⟩
  exact ⟨hwin b hb, by rw [add_sub_cancel_left]; exact hb⟩

/-- When the translated structuring element `i + B` lies inside the finite grid `E`,
`dirLexDilation` on `E` agrees with `dirLexFullDilation`. -/
theorem dirLexDilation_eq_dirLexFullDilation {q : ℕ} {E B : Finset (Fin q → ℤ)}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) {i : Fin q → ℤ} (hwin : ∀ b ∈ B, i + b ∈ E) :
    dirLexDilation E (B : Set (Fin q → ℤ)) μ R I i = dirLexFullDilation q B μ R I i := by
  rw [dirLexDilation_def, dirLexFullDilation_def, windowFinset_coe_eq_image hwin]

/-- When the translated structuring element `i + B` lies inside the finite grid `E`,
`dirLexErosion` on `E` agrees with `dirLexFullErosion`. -/
theorem dirLexErosion_eq_dirLexFullErosion {q : ℕ} {E B : Finset (Fin q → ℤ)}
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : (Fin q → ℤ) → UnitSphere 3) {i : Fin q → ℤ} (hwin : ∀ b ∈ B, i + b ∈ E) :
    dirLexErosion E (B : Set (Fin q → ℤ)) μ R I i = dirLexFullErosion q B μ R I i := by
  rw [dirLexErosion_def, dirLexFullErosion_def, windowFinset_coe_eq_image hwin]

/-- Chain rule / associativity for `dirLexFullDilation` on `Fin q → ℤ` with Minkowski sum
`B₁ + B₂`: `δ_{B₁}(δ_{B₂}(I)) = δ_{B₁ + B₂}(I)` when `B₁, B₂` are nonempty and
`soSphereAct R μ = northPole3`. -/
theorem dirLexDilation_comp_eq {q : ℕ} {B₁ B₂ : Finset (Fin q → ℤ)}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {μ : UnitSphere 3}
    {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : soSphereAct R μ = northPole3)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) :
    dirLexFullDilation q B₁ μ R (dirLexFullDilation q B₂ μ R I) i =
      dirLexFullDilation q (B₁ + B₂) μ R I i := by
  have h12 : (B₁ + B₂).Nonempty := hB₁.add hB₂
  refine lexDepthLe_antisymm hR ?_ ?_
  · rw [dirLexFullDilation_le_iff hB₁]; intro b₁ hb₁
    rw [dirLexFullDilation_le_iff hB₂]; intro b₂ hb₂
    rw [add_assoc]; exact le_dirLexFullDilation h12 μ R I i (Finset.add_mem_add hb₁ hb₂)
  · rw [dirLexFullDilation_le_iff h12]; intro b hb
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hb
    rw [← add_assoc]
    exact lexDepthLe_trans (le_dirLexFullDilation hB₂ μ R I (i + b₁) hb₂)
      (le_dirLexFullDilation hB₁ μ R (dirLexFullDilation q B₂ μ R I) i hb₁)

/-- Chain rule for `dirLexFullErosion` on `Fin q → ℤ` with Minkowski sum `B₁ + B₂`:
`ε_{B₁}(ε_{B₂}(I)) = ε_{B₁ + B₂}(I)` when `B₁, B₂` are nonempty and
`soSphereAct R μ = northPole3`. -/
theorem dirLexErosion_comp_eq {q : ℕ} {B₁ B₂ : Finset (Fin q → ℤ)}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {μ : UnitSphere 3}
    {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : soSphereAct R μ = northPole3)
    (I : (Fin q → ℤ) → UnitSphere 3) (i : Fin q → ℤ) :
    dirLexFullErosion q B₁ μ R (dirLexFullErosion q B₂ μ R I) i =
      dirLexFullErosion q (B₁ + B₂) μ R I i := by
  have h12 : (B₁ + B₂).Nonempty := hB₁.add hB₂
  refine lexDepthLe_antisymm hR ?_ ?_
  · rw [le_dirLexFullErosion_iff h12]; intro b hb
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hb
    rw [← add_assoc]
    exact lexDepthLe_trans
      (dirLexFullErosion_le hB₁ μ R (dirLexFullErosion q B₂ μ R I) i hb₁)
      (dirLexFullErosion_le hB₂ μ R I (i + b₁) hb₂)
  · rw [le_dirLexFullErosion_iff hB₁]; intro b₁ hb₁
    rw [le_dirLexFullErosion_iff hB₂]; intro b₂ hb₂
    rw [add_assoc]; exact dirLexFullErosion_le h12 μ R I i (Finset.add_mem_add hb₁ hb₂)

/-- Finite-grid Minkowski-sum chain rule for `dirLexDilation` on `Fin q → ℤ`: when `i + B₁ ⊆ E`
and `i + B₁ + B₂ ⊆ E`, `δ_{B₁}(δ_{B₂}(I))(i) = δ_{B₁ + B₂}(I)(i)`. -/
theorem dirLexDilation_comp_eq_on_finset {q : ℕ} {E B₁ B₂ : Finset (Fin q → ℤ)}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {μ : UnitSphere 3}
    {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : soSphereAct R μ = northPole3)
    (I : (Fin q → ℤ) → UnitSphere 3) {i : Fin q → ℤ}
    (hwin₁ : ∀ b₁ ∈ B₁, i + b₁ ∈ E)
    (hwin₂ : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, i + b₁ + b₂ ∈ E) :
    dirLexDilation E (B₁ : Set (Fin q → ℤ)) μ R
        (dirLexDilation E (B₂ : Set (Fin q → ℤ)) μ R I) i =
      dirLexDilation E ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) μ R I i := by
  obtain ⟨b₁₀, hb₁₀⟩ := hB₁
  obtain ⟨b₂₀, hb₂₀⟩ := hB₂
  have hne₁ : (windowFinset E (B₁ : Set (Fin q → ℤ)) i).Nonempty :=
    ⟨i + b₁₀, mem_windowFinset.mpr ⟨hwin₁ b₁₀ hb₁₀, by simpa [add_sub_cancel_left] using hb₁₀⟩⟩
  have hne₁₂ : (windowFinset E ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) i).Nonempty :=
    ⟨i + b₁₀ + b₂₀, mem_windowFinset.mpr ⟨hwin₂ b₁₀ hb₁₀ b₂₀ hb₂₀, by
      rw [add_assoc, add_sub_cancel_left, Finset.mem_coe]
      exact Finset.add_mem_add hb₁₀ hb₂₀⟩⟩
  refine lexDepthLe_antisymm hR ?_ ?_
  · rw [dirLexDilation_le_iff_forall μ R _ hne₁]
    intro j hjE hjB₁
    have hjb₁ : j = i + (j - i) := by rw [add_comm, sub_add_cancel]
    have hne₂ : (windowFinset E (B₂ : Set (Fin q → ℤ)) j).Nonempty :=
      ⟨j + b₂₀, mem_windowFinset.mpr ⟨by rw [hjb₁]; exact hwin₂ (j - i) hjB₁ b₂₀ hb₂₀,
        by simpa [add_sub_cancel_left] using hb₂₀⟩⟩
    rw [dirLexDilation_le_iff_forall μ R _ hne₂]
    intro k hkE hkB₂
    have hki : k - i ∈ ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) := by
      have heq : k - i = (j - i) + (k - j) := by rw [add_comm (j - i), sub_add_sub_cancel]
      rw [heq, Finset.mem_coe]
      exact Finset.add_mem_add hjB₁ hkB₂
    exact lexDepthLe_dirLexDilation μ R I hkE hki
  · rw [dirLexDilation_le_iff_forall μ R _ hne₁₂]
    intro k hkE hkB₁₂
    rw [Finset.mem_coe, Finset.mem_add] at hkB₁₂
    obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := hkB₁₂
    have hjE : i + b₁ ∈ E := hwin₁ b₁ hb₁
    have hjB₁ : (i + b₁) - i ∈ (B₁ : Set (Fin q → ℤ)) := by
      rw [add_sub_cancel_left]; exact hb₁
    have hkjB₂ : k - (i + b₁) ∈ (B₂ : Set (Fin q → ℤ)) := by
      rw [sub_add_eq_sub_sub, ← hsum, add_sub_cancel_left]; exact hb₂
    exact lexDepthLe_trans (lexDepthLe_dirLexDilation μ R I hkE hkjB₂)
      (lexDepthLe_dirLexDilation μ R _ hjE hjB₁)

/-- Finite-grid Minkowski-sum chain rule for `dirLexErosion` on `Fin q → ℤ`: when `i + B₁ ⊆ E`
and `i + B₁ + B₂ ⊆ E`, `ε_{B₁}(ε_{B₂}(I))(i) = ε_{B₁ + B₂}(I)(i)`. -/
theorem dirLexErosion_comp_eq_on_finset {q : ℕ} {E B₁ B₂ : Finset (Fin q → ℤ)}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {μ : UnitSphere 3}
    {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : soSphereAct R μ = northPole3)
    (I : (Fin q → ℤ) → UnitSphere 3) {i : Fin q → ℤ}
    (hwin₁ : ∀ b₁ ∈ B₁, i + b₁ ∈ E)
    (hwin₂ : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, i + b₁ + b₂ ∈ E) :
    dirLexErosion E (B₁ : Set (Fin q → ℤ)) μ R
        (dirLexErosion E (B₂ : Set (Fin q → ℤ)) μ R I) i =
      dirLexErosion E ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) μ R I i := by
  obtain ⟨b₁₀, hb₁₀⟩ := hB₁
  obtain ⟨b₂₀, hb₂₀⟩ := hB₂
  have hne₁ : (windowFinset E (B₁ : Set (Fin q → ℤ)) i).Nonempty :=
    ⟨i + b₁₀, mem_windowFinset.mpr ⟨hwin₁ b₁₀ hb₁₀, by simpa [add_sub_cancel_left] using hb₁₀⟩⟩
  have hne₁₂ : (windowFinset E ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) i).Nonempty :=
    ⟨i + b₁₀ + b₂₀, mem_windowFinset.mpr ⟨hwin₂ b₁₀ hb₁₀ b₂₀ hb₂₀, by
      rw [add_assoc, add_sub_cancel_left, Finset.mem_coe]
      exact Finset.add_mem_add hb₁₀ hb₂₀⟩⟩
  refine lexDepthLe_antisymm hR ?_ ?_
  · rw [le_dirLexErosion_iff_forall μ R _ hne₁₂]
    intro k hkE hkB₁₂
    rw [Finset.mem_coe, Finset.mem_add] at hkB₁₂
    obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := hkB₁₂
    have hjE : i + b₁ ∈ E := hwin₁ b₁ hb₁
    have hjB₁ : (i + b₁) - i ∈ (B₁ : Set (Fin q → ℤ)) := by
      rw [add_sub_cancel_left]; exact hb₁
    have hkjB₂ : k - (i + b₁) ∈ (B₂ : Set (Fin q → ℤ)) := by
      rw [sub_add_eq_sub_sub, ← hsum, add_sub_cancel_left]; exact hb₂
    exact lexDepthLe_trans (dirLexErosion_lexDepthLe μ R _ hjE hjB₁)
      (dirLexErosion_lexDepthLe μ R I hkE hkjB₂)
  · rw [le_dirLexErosion_iff_forall μ R _ hne₁]
    intro j hjE hjB₁
    have hjb₁ : j = i + (j - i) := by rw [add_comm, sub_add_cancel]
    have hne₂ : (windowFinset E (B₂ : Set (Fin q → ℤ)) j).Nonempty :=
      ⟨j + b₂₀, mem_windowFinset.mpr ⟨by rw [hjb₁]; exact hwin₂ (j - i) hjB₁ b₂₀ hb₂₀,
        by simpa [add_sub_cancel_left] using hb₂₀⟩⟩
    rw [le_dirLexErosion_iff_forall μ R _ hne₂]
    intro k hkE hkB₂
    have hki : k - i ∈ ((B₁ + B₂ : Finset (Fin q → ℤ)) : Set (Fin q → ℤ)) := by
      have heq : k - i = (j - i) + (k - j) := by rw [add_comm (j - i), sub_add_sub_cancel]
      rw [heq, Finset.mem_coe]
      exact Finset.add_mem_add hjB₁ hkB₂
    exact dirLexErosion_lexDepthLe μ R I hkE hki

/-- Minkowski-sum chain rule in the $h$-ordering (`depthEq`) for `dirFlatDilation`: when
`i + B₁ ⊆ E` and `i + B₁ + B₂ ⊆ E`, `δ_{B₁}(δ_{B₂}(I))(i) =_h δ_{B₁ + B₂}(I)(i)`. -/
theorem dirFlatDilation_comp_depthEq {α : Type*} [AddCommGroup α] {E : Finset α}
    {B₁ B₂ : Set α} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin₁ : ∀ b₁ ∈ B₁, i + b₁ ∈ E)
    (hwin₂ : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, i + b₁ + b₂ ∈ E) :
    depthEq μ (dirFlatDilation E B₁ μ R (dirFlatDilation E B₂ μ R I) i)
      (dirFlatDilation E (B₁ + B₂) μ R I i) := by
  obtain ⟨b₁₀, hb₁₀⟩ := hB₁
  obtain ⟨b₂₀, hb₂₀⟩ := hB₂
  have hne₁ : (windowFinset E B₁ i).Nonempty :=
    ⟨i + b₁₀, mem_windowFinset.mpr ⟨hwin₁ b₁₀ hb₁₀, by simpa [add_sub_cancel_left] using hb₁₀⟩⟩
  have hne₁₂ : (windowFinset E (B₁ + B₂) i).Nonempty :=
    ⟨i + b₁₀ + b₂₀, mem_windowFinset.mpr ⟨hwin₂ b₁₀ hb₁₀ b₂₀ hb₂₀, by
      rw [add_assoc, add_sub_cancel_left]; exact Set.add_mem_add hb₁₀ hb₂₀⟩⟩
  rw [depthEq_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, _, hjB₁, hjEq⟩ :=
      dirFlatDilation_mem_of_nonempty μ R (dirFlatDilation E B₂ μ R I) hne₁
    have hjb₁ : j = i + (j - i) := by rw [add_comm, sub_add_cancel]
    have hne₂ : (windowFinset E B₂ j).Nonempty :=
      ⟨j + b₂₀, mem_windowFinset.mpr ⟨by rw [hjb₁]; exact hwin₂ (j - i) hjB₁ b₂₀ hb₂₀,
        by simpa [add_sub_cancel_left] using hb₂₀⟩⟩
    obtain ⟨k, hkE, hkB₂, hkEq⟩ := dirFlatDilation_mem_of_nonempty μ R I hne₂
    have hki : k - i ∈ B₁ + B₂ := by
      have heq : k - i = (j - i) + (k - j) := by rw [add_comm (j - i), sub_add_sub_cancel]
      rw [heq]; exact Set.add_mem_add hjB₁ hkB₂
    rw [hjEq, hkEq]
    exact le_angularProjDepth_dirFlatDilation μ R I hkE hki
  · obtain ⟨k, hkE, hkB₁₂, hkEq⟩ := dirFlatDilation_mem_of_nonempty μ R I hne₁₂
    obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := Set.mem_add.mp hkB₁₂
    have hjE : i + b₁ ∈ E := hwin₁ b₁ hb₁
    have hjB₁ : (i + b₁) - i ∈ B₁ := by rw [add_sub_cancel_left]; exact hb₁
    have hkjB₂ : k - (i + b₁) ∈ B₂ := by
      rw [sub_add_eq_sub_sub, ← hsum, add_sub_cancel_left]; exact hb₂
    rw [hkEq]
    exact (le_angularProjDepth_dirFlatDilation μ R I hkE hkjB₂).trans
      (le_angularProjDepth_dirFlatDilation μ R (dirFlatDilation E B₂ μ R I) hjE hjB₁)

/-- Minkowski-sum chain rule in the $h$-ordering (`depthEq`) for `dirFlatErosion`: when
`i + B₁ ⊆ E` and `i + B₁ + B₂ ⊆ E`, `ε_{B₁}(ε_{B₂}(I))(i) =_h ε_{B₁ + B₂}(I)(i)`. -/
theorem dirFlatErosion_comp_depthEq {α : Type*} [AddCommGroup α] {E : Finset α}
    {B₁ B₂ : Set α} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (μ : UnitSphere 3)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (I : α → UnitSphere 3) {i : α}
    (hwin₁ : ∀ b₁ ∈ B₁, i + b₁ ∈ E)
    (hwin₂ : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, i + b₁ + b₂ ∈ E) :
    depthEq μ (dirFlatErosion E B₁ μ R (dirFlatErosion E B₂ μ R I) i)
      (dirFlatErosion E (B₁ + B₂) μ R I i) := by
  obtain ⟨b₁₀, hb₁₀⟩ := hB₁
  obtain ⟨b₂₀, hb₂₀⟩ := hB₂
  have hne₁ : (windowFinset E B₁ i).Nonempty :=
    ⟨i + b₁₀, mem_windowFinset.mpr ⟨hwin₁ b₁₀ hb₁₀, by simpa [add_sub_cancel_left] using hb₁₀⟩⟩
  have hne₁₂ : (windowFinset E (B₁ + B₂) i).Nonempty :=
    ⟨i + b₁₀ + b₂₀, mem_windowFinset.mpr ⟨hwin₂ b₁₀ hb₁₀ b₂₀ hb₂₀, by
      rw [add_assoc, add_sub_cancel_left]; exact Set.add_mem_add hb₁₀ hb₂₀⟩⟩
  rw [depthEq_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hkE, hkB₁₂, hkEq⟩ := dirFlatErosion_mem_of_nonempty μ R I hne₁₂
    obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := Set.mem_add.mp hkB₁₂
    have hjE : i + b₁ ∈ E := hwin₁ b₁ hb₁
    have hjB₁ : (i + b₁) - i ∈ B₁ := by rw [add_sub_cancel_left]; exact hb₁
    have hkjB₂ : k - (i + b₁) ∈ B₂ := by
      rw [sub_add_eq_sub_sub, ← hsum, add_sub_cancel_left]; exact hb₂
    rw [hkEq]
    exact (angularProjDepth_dirFlatErosion_le μ R (dirFlatErosion E B₂ μ R I) hjE hjB₁).trans
      (angularProjDepth_dirFlatErosion_le μ R I hkE hkjB₂)
  · obtain ⟨j, _, hjB₁, hjEq⟩ :=
      dirFlatErosion_mem_of_nonempty μ R (dirFlatErosion E B₂ μ R I) hne₁
    have hjb₁ : j = i + (j - i) := by rw [add_comm, sub_add_cancel]
    have hne₂ : (windowFinset E B₂ j).Nonempty :=
      ⟨j + b₂₀, mem_windowFinset.mpr ⟨by rw [hjb₁]; exact hwin₂ (j - i) hjB₁ b₂₀ hb₂₀,
        by simpa [add_sub_cancel_left] using hb₂₀⟩⟩
    obtain ⟨k, hkE, hkB₂, hkEq⟩ := dirFlatErosion_mem_of_nonempty μ R I hne₂
    have hki : k - i ∈ B₁ + B₂ := by
      have heq : k - i = (j - i) + (k - j) := by rw [add_comm (j - i), sub_add_sub_cancel]
      rw [heq]; exact Set.add_mem_add hjB₁ hkB₂
    rw [hjEq, hkEq]
    exact angularProjDepth_dirFlatErosion_le μ R I hkE hki

/-- Two-dimensional (`Fin 2 → ℤ`) $3 \times 3$-square counterexample on `UnitSphere 3`: on the
`5 × 3` discrete grid `E` with the centered symmetric $3 \times 3$ square structuring element `B`,
breaking equal-depth ties by smallest rotated longitude for both erosion and dilation
(`dirFlatErosion`, `dirFlatDilation`) violates `lexDepthLe` extensivity of dilation at `![2, 0]`
and violates strict vector-equality idempotence of `dirFlatOpening` at `![0, 0]` (whereas
`dirLexOpening` is strictly idempotent by `dirLexOpening_idempotent`). -/
theorem exists_dirFlatOpening_2d_square_not_strictly_idempotent :
    let E : Finset (Fin 2 → ℤ) :=
      Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2]) (Finset.Icc 0 4 ×ˢ Finset.Icc 0 2)
    let B : Set (Fin 2 → ℤ) :=
      {v | v 0 ∈ ({-1, 0, 1} : Set ℤ) ∧ v 1 ∈ ({-1, 0, 1} : Set ℤ)}
    let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
    let x₂ : UnitSphere 3 := sphericalCoord (Real.pi / 2) (Real.pi / 2)
    let I : (Fin 2 → ℤ) → UnitSphere 3 := fun p ↦ if p 0 ≤ 2 then x₂ else x₁
    IsCenteredSymmetricSet B ∧ x₁ ≠ x₂ ∧ ![0, 0] ∈ E ∧ ![2, 0] ∈ E ∧
      ¬ lexDepthLe northPole3 1 (I ![2, 0]) (dirFlatDilation E B northPole3 1 I ![2, 0]) ∧
      dirFlatOpening E B northPole3 1 (dirFlatOpening E B northPole3 1 I) ![0, 0] ≠
        dirFlatOpening E B northPole3 1 I ![0, 0] := by
  dsimp only
  let E : Finset (Fin 2 → ℤ) :=
    Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2]) (Finset.Icc 0 4 ×ˢ Finset.Icc 0 2)
  let B : Set (Fin 2 → ℤ) :=
    {v | v 0 ∈ ({-1, 0, 1} : Set ℤ) ∧ v 1 ∈ ({-1, 0, 1} : Set ℤ)}
  let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 2)
  let x₂ : UnitSphere 3 := sphericalCoord (Real.pi / 2) (Real.pi / 2)
  let I : (Fin 2 → ℤ) → UnitSphere 3 := fun p ↦ if p 0 ≤ 2 then x₂ else x₁
  have hmemE : ∀ q : Fin 2 → ℤ,
      q ∈ E ↔ (0 ≤ q 0 ∧ q 0 ≤ 4) ∧ (0 ≤ q 1 ∧ q 1 ≤ 2) := by
    intro q
    simp only [E, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    refine ⟨?_, fun h ↦ ⟨q 0, q 1, h, ?_⟩⟩
    · rintro ⟨a, b, hab, rfl⟩; simpa using hab
    · ext i; fin_cases i <;> simp
  have hmemB : ∀ v : Fin 2 → ℤ,
      v ∈ B ↔ (-1 ≤ v 0 ∧ v 0 ≤ 1) ∧ (-1 ≤ v 1 ∧ v 1 ≤ 1) := by
    intro v
    simp only [B, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hB : IsCenteredSymmetricSet B := by
    rw [isCenteredSymmetricSet_iff]
    refine ⟨(hmemB 0).mpr (by simp), fun v ↦ ?_⟩
    simp only [hmemB, Pi.neg_apply]; omega
  have hθ : Real.pi / 2 ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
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
  have hdil_eq : ∀ {J : (Fin 2 → ℤ) → UnitSphere 3} {i j₀ : Fin 2 → ℤ},
      j₀ ∈ E → j₀ - i ∈ B → J j₀ = x₁ →
      (∀ j ∈ E, j - i ∈ B → J j = x₁ ∨ J j = x₂) →
      dirFlatDilation E B northPole3 1 J i = x₁ := by
    intro J i j₀ hj₀E hj₀B hj₀val hrange
    obtain ⟨j, hjE, hjB, hjval⟩ :=
      dirFlatDilation_mem_of_nonempty northPole3 1 J ⟨j₀, mem_windowFinset.mpr ⟨hj₀E, hj₀B⟩⟩
    rcases hrange j hjE hjB with h1 | h2
    · exact hjval.trans h1
    · have hlon := rotatedLongitude_dirFlatDilation_le northPole3 1 J hj₀E hj₀B
        (by rw [hj₀val, hjval, h2, hd₁, hd₂])
      rw [hj₀val, hjval, h2, hl₁, hl₂] at hlon; linarith [Real.pi_pos]
  have hero_eq_x₁ : ∀ {J : (Fin 2 → ℤ) → UnitSphere 3} {i j₀ : Fin 2 → ℤ},
      j₀ ∈ E → j₀ - i ∈ B → J j₀ = x₁ →
      (∀ j ∈ E, j - i ∈ B → J j = x₁ ∨ J j = x₂) →
      dirFlatErosion E B northPole3 1 J i = x₁ := by
    intro J i j₀ hj₀E hj₀B hj₀val hrange
    obtain ⟨j, hjE, hjB, hjval⟩ :=
      dirFlatErosion_mem_of_nonempty northPole3 1 J ⟨j₀, mem_windowFinset.mpr ⟨hj₀E, hj₀B⟩⟩
    rcases hrange j hjE hjB with h1 | h2
    · exact hjval.trans h1
    · have hlon := rotatedLongitude_dirFlatErosion_le northPole3 1 J hj₀E hj₀B
        (by rw [hj₀val, hjval, h2, hd₁, hd₂])
      rw [hj₀val, hjval, h2, hl₁, hl₂] at hlon; linarith [Real.pi_pos]
  have hconst_x₂ : ∀ {J : (Fin 2 → ℤ) → UnitSphere 3} {i : Fin 2 → ℤ},
      i ∈ E → (∀ j ∈ E, j - i ∈ B → J j = x₂) →
      dirFlatDilation E B northPole3 1 J i = x₂ ∧
      dirFlatErosion E B northPole3 1 J i = x₂ := by
    intro J i hi hconst
    obtain ⟨j₁, hj₁E, hj₁B, hj₁val⟩ :=
      dirFlatDilation_mem northPole3 1 J hi (mem_zero_of_centered hB)
    obtain ⟨j₂, hj₂E, hj₂B, hj₂val⟩ :=
      dirFlatErosion_mem northPole3 1 J hi (mem_zero_of_centered hB)
    exact ⟨hj₁val.trans (hconst j₁ hj₁E hj₁B), hj₂val.trans (hconst j₂ hj₂E hj₂B)⟩
  let step : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun k ↦ ![min (k 0 + 1) 4, k 1]
  have hstepE : ∀ {k : Fin 2 → ℤ}, k ∈ E → step k ∈ E := by
    intro k hk; have hk' := (hmemE k).mp hk
    rw [hmemE]; simp only [step, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have hstepB : ∀ {k : Fin 2 → ℤ}, k ∈ E → step k - k ∈ B := by
    intro k hk; have hk' := (hmemE k).mp hk
    rw [hmemB]
    simp only [step, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have hp0 : ![0, 0] ∈ E := (hmemE ![0, 0]).mpr (by simp)
  have hp2 : ![2, 0] ∈ E := (hmemE ![2, 0]).mpr (by simp)
  have hnot_ext :
      ¬ lexDepthLe northPole3 1 (I ![2, 0]) (dirFlatDilation E B northPole3 1 I ![2, 0]) := by
    have hdil2 : dirFlatDilation E B northPole3 1 I ![2, 0] = x₁ :=
      hdil_eq (hstepE hp2) (hstepB hp2) (by simp [I, step]) fun j _ _ ↦ by
        dsimp only [I]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    rw [hdil2, show I ![2, 0] = x₂ by simp [I], lexDepthLe_iff, hd₂, hd₁, hl₂, hl₁]
    intro h; rcases h with hlt | ⟨_, hle⟩ <;> linarith [Real.pi_pos]
  have hero : ∀ k ∈ E, dirFlatErosion E B northPole3 1 I k =
      if k 0 ≤ 1 then x₂ else x₁ := by
    intro k hk
    have hr : ∀ j ∈ E, j - k ∈ B → I j = x₁ ∨ I j = x₂ := fun j _ _ ↦ by
      dsimp only [I]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    by_cases hk0 : k 0 ≤ 1
    · rw [ite_eq_left hk0]
      exact (hconst_x₂ hk fun j _ hjB ↦ by
        have hb := (hmemB (j - k)).mp hjB
        simp only [Pi.sub_apply] at hb
        dsimp only [I]; exact ite_eq_left (by omega)).2
    · rw [ite_eq_right hk0]
      have hk' := (hmemE k).mp hk
      exact hero_eq_x₁ (hstepE hk) (hstepB hk)
        (by dsimp only [I, step]; simp only [Matrix.cons_val_zero]; exact ite_eq_right (by omega))
        hr
  have hopen : ∀ k ∈ E, dirFlatOpening E B northPole3 1 I k =
      if k 0 = 0 then x₂ else x₁ := by
    intro k hk; rw [dirFlatOpening_def]
    have hr : ∀ j ∈ E, j - k ∈ B →
        dirFlatErosion E B northPole3 1 I j = x₁ ∨
        dirFlatErosion E B northPole3 1 I j = x₂ := fun j hj _ ↦ by
      rw [hero j hj]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    by_cases hk0 : k 0 = 0
    · rw [ite_eq_left hk0]
      exact (hconst_x₂ hk fun j hj hjB ↦ by
        have hb := (hmemB (j - k)).mp hjB
        simp only [Pi.sub_apply] at hb
        rw [hero j hj]; exact ite_eq_left (by omega)).1
    · rw [ite_eq_right hk0]
      have hk' := (hmemE k).mp hk
      have hval : dirFlatErosion E B northPole3 1 I (step k) = x₁ := by
        rw [hero (step k) (hstepE hk)]
        dsimp only [step]; simp only [Matrix.cons_val_zero]; exact ite_eq_right (by omega)
      exact hdil_eq (hstepE hk) (hstepB hk) hval hr
  have hero_open : ∀ k ∈ E,
      dirFlatErosion E B northPole3 1 (dirFlatOpening E B northPole3 1 I) k = x₁ := by
    intro k hk
    have hr : ∀ j ∈ E, j - k ∈ B →
        dirFlatOpening E B northPole3 1 I j = x₁ ∨
        dirFlatOpening E B northPole3 1 I j = x₂ := fun j hj _ ↦ by
      rw [hopen j hj]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hk' := (hmemE k).mp hk
    have hval : dirFlatOpening E B northPole3 1 I (step k) = x₁ := by
      rw [hopen (step k) (hstepE hk)]
      dsimp only [step]; simp only [Matrix.cons_val_zero]; exact ite_eq_right (by omega)
    exact hero_eq_x₁ (hstepE hk) (hstepB hk) hval hr
  have hopen_open_p0 :
      dirFlatOpening E B northPole3 1 (dirFlatOpening E B northPole3 1 I) ![0, 0] = x₁ := by
    rw [dirFlatOpening_def]
    exact hdil_eq hp0 (by simpa using mem_zero_of_centered hB) (hero_open ![0, 0] hp0)
      fun j hj _ ↦ Or.inl (hero_open j hj)
  have hopen_p0 : dirFlatOpening E B northPole3 1 I ![0, 0] = x₂ := by
    rw [hopen ![0, 0] hp0]; simp
  refine ⟨hB, hne, hp0, hp2, hnot_ext, ?_⟩
  rw [hopen_open_p0, hopen_p0]; exact hne

/-! ### 2. Morphological Gradient, Morphological Laplacian, Shock Filter & Section 5.1 Filtering -/

/-- Directional morphological gradient `g_{D_μ^{proj}, B}(I)(i) = D_μ(δ_B I i) - D_μ(ε_B I i)`.
-/
@[expose] noncomputable def dirMorphGradient {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : ℝ :=
  angularProjDepth μ (dirFlatDilation E B μ R I i) -
    angularProjDepth μ (dirFlatErosion E B μ R I i)

/-- Definitional unfolding lemma for `dirMorphGradient`. -/
theorem dirMorphGradient_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirMorphGradient E B μ R I i =
      angularProjDepth μ (dirFlatDilation E B μ R I i) -
        angularProjDepth μ (dirFlatErosion E B μ R I i) := rfl

/-- Dilation depth increment `Δ_δ(i) = D_μ(δ_B I i) - D_μ(I i)`. -/
@[expose] noncomputable def dirDilationDiff {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : ℝ :=
  angularProjDepth μ (dirFlatDilation E B μ R I i) - angularProjDepth μ (I i)

/-- Definitional unfolding lemma for `dirDilationDiff`. -/
theorem dirDilationDiff_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirDilationDiff E B μ R I i =
      angularProjDepth μ (dirFlatDilation E B μ R I i) - angularProjDepth μ (I i) := rfl

/-- Erosion depth decrement `Δ_ε(i) = D_μ(I i) - D_μ(ε_B I i)`. -/
@[expose] noncomputable def dirErosionDiff {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : ℝ :=
  angularProjDepth μ (I i) - angularProjDepth μ (dirFlatErosion E B μ R I i)

/-- Definitional unfolding lemma for `dirErosionDiff`. -/
theorem dirErosionDiff_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirErosionDiff E B μ R I i =
      angularProjDepth μ (I i) - angularProjDepth μ (dirFlatErosion E B μ R I i) := rfl

/-- Directional morphological Laplacian `Δ_{D_μ^{proj}, B}(I)(i) = Δ_δ(i) - Δ_ε(i)`. -/
@[expose] noncomputable def dirMorphLaplacian {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : ℝ :=
  dirDilationDiff E B μ R I i - dirErosionDiff E B μ R I i

/-- Definitional unfolding lemma for `dirMorphLaplacian`. -/
theorem dirMorphLaplacian_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirMorphLaplacian E B μ R I i =
      dirDilationDiff E B μ R I i - dirErosionDiff E B μ R I i := rfl

/-- Directional morphological shock filter `sh_{D_μ^{proj}, B}(I)(i)`: erodes where the Laplacian
is negative, dilates where positive, and preserves `I i` where zero. -/
@[expose] noncomputable def dirShockFilter {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) : UnitSphere 3 :=
  let Δ := dirMorphLaplacian E B μ R I i
  if Δ < 0 then dirFlatErosion E B μ R I i
  else if 0 < Δ then dirFlatDilation E B μ R I i
  else I i

/-- Definitional unfolding lemma for `dirShockFilter`. -/
theorem dirShockFilter_def {α : Type*} [AddGroup α] (E : Finset α) (B : Set α)
    (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (i : α) :
    dirShockFilter E B μ R I i =
      if dirMorphLaplacian E B μ R I i < 0 then dirFlatErosion E B μ R I i
      else if 0 < dirMorphLaplacian E B μ R I i then dirFlatDilation E B μ R I i
      else I i := rfl

/-- `dirMorphGradient` takes values in `[0, 1]` at `i ∈ E` when `0 ∈ B`. -/
theorem dirMorphGradient_bounds {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    0 ≤ dirMorphGradient E B μ R I i ∧ dirMorphGradient E B μ R I i ≤ 1 := by
  have h1 : angularProjDepth μ (dirFlatErosion E B μ R I i) ≤ angularProjDepth μ (I i) :=
    angularProjDepth_dirFlatErosion_le μ R I hi (by simpa using h0)
  have h2 : angularProjDepth μ (I i) ≤ angularProjDepth μ (dirFlatDilation E B μ R I i) :=
    le_angularProjDepth_dirFlatDilation μ R I hi (by simpa using h0)
  refine ⟨by rw [dirMorphGradient]; linarith, ?_⟩
  rw [dirMorphGradient]
  linarith [angularProjDepth_nonneg μ (dirFlatErosion E B μ R I i),
    angularProjDepth_le_one μ (dirFlatDilation E B μ R I i)]

/-- Non-negativity of `dirDilationDiff` and `dirErosionDiff` at `i ∈ E` when `0 ∈ B`. -/
theorem dirDilationDiff_erosionDiff_nonneg {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    0 ≤ dirDilationDiff E B μ R I i ∧ 0 ≤ dirErosionDiff E B μ R I i := by
  have h1 : angularProjDepth μ (dirFlatErosion E B μ R I i) ≤ angularProjDepth μ (I i) :=
    angularProjDepth_dirFlatErosion_le μ R I hi (by simpa using h0)
  have h2 : angularProjDepth μ (I i) ≤ angularProjDepth μ (dirFlatDilation E B μ R I i) :=
    le_angularProjDepth_dirFlatDilation μ R I hi (by simpa using h0)
  exact ⟨by rw [dirDilationDiff]; linarith, by rw [dirErosionDiff]; linarith⟩

/-- On constant images `fun _ ↦ c`, `dirMorphGradient` and `dirMorphLaplacian` vanish and
`dirShockFilter` acts as the identity at every `i ∈ E` when `0 ∈ B`. -/
theorem dirMorphOperators_const {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (c : UnitSphere 3) {i : α} (hi : i ∈ E) :
    dirMorphGradient E B μ R (fun _ ↦ c) i = 0 ∧
      dirMorphLaplacian E B μ R (fun _ ↦ c) i = 0 ∧
      dirShockFilter E B μ R (fun _ ↦ c) i = c := by
  obtain ⟨_, _, _, he⟩ := dirFlatErosion_mem μ R (fun _ ↦ c) hi h0
  obtain ⟨_, _, _, hd⟩ := dirFlatDilation_mem μ R (fun _ ↦ c) hi h0
  have hg : dirMorphGradient E B μ R (fun _ ↦ c) i = 0 := by
    rw [dirMorphGradient, he, hd, sub_self]
  have hl : dirMorphLaplacian E B μ R (fun _ ↦ c) i = 0 := by
    simp [dirMorphLaplacian, dirDilationDiff, dirErosionDiff, he, hd]
  exact ⟨hg, hl, by simp [dirShockFilter, hl]⟩

/-- Depth sandwich for `dirShockFilter`: `ε_B(I)(i) ≤_h sh_B(I)(i) ≤_h δ_B(I)(i)` at `i ∈ E`
when `0 ∈ B`. -/
theorem dirShockFilter_depth_sandwich {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    depthLe μ (dirFlatErosion E B μ R I i) (dirShockFilter E B μ R I i) ∧
      depthLe μ (dirShockFilter E B μ R I i) (dirFlatDilation E B μ R I i) := by
  have h1 : angularProjDepth μ (dirFlatErosion E B μ R I i) ≤ angularProjDepth μ (I i) :=
    angularProjDepth_dirFlatErosion_le μ R I hi (by simpa using h0)
  have h2 : angularProjDepth μ (I i) ≤ angularProjDepth μ (dirFlatDilation E B μ R I i) :=
    le_angularProjDepth_dirFlatDilation μ R I hi (by simpa using h0)
  dsimp only [dirShockFilter]; split_ifs
  · exact ⟨depthLe_refl _ _, h1.trans h2⟩
  · exact ⟨h1.trans h2, depthLe_refl _ _⟩
  · exact ⟨h1, h2⟩

/-- Window pixel-value selection for `dirShockFilter`: `dirShockFilter E B μ R I i` is always a
pixel value present in the structuring window around `i ∈ E` when `0 ∈ B`. -/
theorem dirShockFilter_mem_window {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) {i : α} (hi : i ∈ E) :
    ∃ j ∈ E, j - i ∈ B ∧ dirShockFilter E B μ R I i = I j := by
  dsimp only [dirShockFilter]; split_ifs
  · exact dirFlatErosion_mem μ R I hi h0
  · exact dirFlatDilation_mem μ R I hi h0
  · exact ⟨i, hi, by simpa using h0, rfl⟩

/-- Small foreground object removal by flat directional opening: if every structuring window around
every domain pixel meets the low-depth background `E \ F` (`angularProjDepth μ (I j) ≤ d_bg`
outside `F`), then `dirFlatOpening` bounds the angular projection depth by `d_bg` everywhere on
`E`. -/
theorem dirFlatOpening_removes_small_foreground {α : Type*} [AddGroup α] {E : Finset α}
    {B : Set α} (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (F : Set α) (d_bg : ℝ)
    (hbg : ∀ j ∈ E, j ∉ F → angularProjDepth μ (I j) ≤ d_bg)
    (hsmall : ∀ k ∈ E, ∃ j ∈ E, j - k ∈ B ∧ j ∉ F)
    {i : α} (hi : i ∈ E) :
    angularProjDepth μ (dirFlatOpening E B μ R I i) ≤ d_bg := by
  obtain ⟨k, hkE, _, hk_eq⟩ := dirFlatDilation_mem μ R (dirFlatErosion E B μ R I) hi h0
  rw [dirFlatOpening_def, hk_eq]
  obtain ⟨j, hjE, hjB, hjF⟩ := hsmall k hkE
  exact (angularProjDepth_dirFlatErosion_le μ R I hjE hjB).trans (hbg j hjE hjF)

/-- Small background hole filling by flat directional closing: if every structuring window around
every domain pixel meets the high-depth foreground `E \ H` (`d_fg ≤ angularProjDepth μ (I j)`
outside `H`), then `dirFlatClosing` maintains angular projection depth at least `d_fg` everywhere on
`E`. -/
theorem dirFlatClosing_fills_small_hole {α : Type*} [AddGroup α] {E : Finset α} {B : Set α}
    (h0 : (0 : α) ∈ B) (μ : UnitSphere 3) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (I : α → UnitSphere 3) (H : Set α) (d_fg : ℝ)
    (hfg : ∀ j ∈ E, j ∉ H → d_fg ≤ angularProjDepth μ (I j))
    (hsmall : ∀ k ∈ E, ∃ j ∈ E, j - k ∈ B ∧ j ∉ H)
    {i : α} (hi : i ∈ E) :
    d_fg ≤ angularProjDepth μ (dirFlatClosing E B μ R I i) := by
  obtain ⟨k, hkE, _, hk_eq⟩ := dirFlatErosion_mem μ R (dirFlatDilation E B μ R I) hi h0
  rw [dirFlatClosing_def, hk_eq]
  obtain ⟨j, hjE, hjB, hjH⟩ := hsmall k hkE
  exact (hfg j hjE hjH).trans (le_angularProjDepth_dirFlatDilation μ R I hjE hjB)

end Papers.arxiv_2311_10639
end
