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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.GaloisConnection.Defs

/-!
# Grey-Scale Mathematical Morphology: Operators, Flat & Non-Flat Bridges, and Laws

This module formalizes Sections 2.1--2.2 of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms.
Scale-space supremal convolution and Poweroid structuring functions (Section 2.3) live in
`Papers/arxiv_2311_10639/ScaleSpace.lean`.

## Main declarations

* `Papers.arxiv_2311_10639.funReflect`, `Papers.arxiv_2311_10639.IsSymmetricFun`,
  `Papers.arxiv_2311_10639.setReflect`, `Papers.arxiv_2311_10639.IsSymmetricSet`,
  `Papers.arxiv_2311_10639.IsCenteredSymmetricSet`: reflection and symmetry for structuring
  functions and structuring elements.
* `Papers.arxiv_2311_10639.upperSub`: Moreau--Heijmans upper subtraction on `EReal`, right
  adjoint to lower addition (`add_le_iff_le_upperSub`).
* `Papers.arxiv_2311_10639.greyErosionOn`, `Papers.arxiv_2311_10639.greyDilationOn`,
  `Papers.arxiv_2311_10639.greyOpeningOn`, `Papers.arxiv_2311_10639.greyClosingOn` and their
  full-space counterparts `greyErosion`, `greyDilation`, `greyOpening`, `greyClosing`, together
  with finite-domain attainment via `Finset.inf'` and `Finset.sup'`.
* `Papers.arxiv_2311_10639.flatStructuringFun`, `Papers.arxiv_2311_10639.flatGreyErosionOn`,
  `Papers.arxiv_2311_10639.flatGreyDilationOn`, `Papers.arxiv_2311_10639.flatRealErosionOn`,
  `Papers.arxiv_2311_10639.flatRealDilationOn`, `Papers.arxiv_2311_10639.flatRealOpeningOn`,
  `Papers.arxiv_2311_10639.flatRealClosingOn`, and `parabolicStructuringFun`: flat and non-flat
  structuring functions, exact `EReal` bridges, range preservation, flat real morphological laws,
  and unbounded/negative-pixel witnesses for non-flat operators.
* `Papers.arxiv_2311_10639.greyComplement`, Galois adjunctions, and all nine algebraic and
  order-theoretic morphological laws (non-linearity, complementation dualities, idempotence of
  opening and closing, complete-lattice distributivity, dilation associativity and erosion chain
  rule, monotonicity, extensivity/anti-extensivity, and the five-term ordering chain).

## Source correspondence

* Section 2.1 (reflections and symmetry): `funReflect`, `IsSymmetricFun`, `setReflect`,
  `IsSymmetricSet`, `IsCenteredSymmetricSet`.
* Section 2.2 (grey-scale morphology, flat/non-flat structuring functions, and morphological
  laws): `upperSub`, `greyErosionOn`, `greyDilationOn`, `greyOpeningOn`, `greyClosingOn`,
  `flatStructuringFun`, `flatRealErosionOn`, `flatRealDilationOn`, `parabolicStructuringFun`,
  `greyComplement`, `exists_nonlinear_greyOperators`,
  `greyDilationOn_eq_greyComplement_greyErosionOn`,
  `greyOpeningOn_eq_greyComplement_greyClosingOn`, `greyOpeningOn_idempotent`,
  `greyClosingOn_idempotent`, `greyDilationOn_iSup`, `greyErosionOn_iInf`,
  `greyDilation_greyDilation`, `greyErosion_greyErosion`, `greyOperatorsOn_order_chain`,
  `greyOperators_order_chain`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2311_10639

/-! ### Section 2.1: Reflections and Symmetry -/

/-- Reflection `b̌(i) = b(-i)` of a function on a domain with negation. -/
def funReflect {α β : Type*} [Neg α] (b : α → β) (i : α) : β := b (-i)

/-- Unfolding lemma for `funReflect`. -/
theorem funReflect_def {α β : Type*} [Neg α] (b : α → β) :
    funReflect b = fun i ↦ b (-i) := by rfl

/-- Pointwise evaluation of `funReflect`. -/
@[simp, grind =]
theorem funReflect_apply {α β : Type*} [Neg α] (b : α → β) (i : α) :
    funReflect b i = b (-i) := by rfl

/-- Double reflection is the identity on a domain with involutive negation. -/
@[simp]
theorem funReflect_funReflect {α β : Type*} [InvolutiveNeg α] (b : α → β) :
    funReflect (funReflect b) = b := by ext i; simp

/-- Symmetry predicate `b̌ = b` for a structuring function. -/
def IsSymmetricFun {α β : Type*} [Neg α] (b : α → β) : Prop := funReflect b = b

/-- Unfolding lemma for `IsSymmetricFun`. -/
theorem isSymmetricFun_def {α β : Type*} [Neg α] (b : α → β) :
    IsSymmetricFun b ↔ funReflect b = b := by rfl

/-- Pointwise characterization of `IsSymmetricFun`. -/
theorem isSymmetricFun_iff {α β : Type*} [Neg α] {b : α → β} :
    IsSymmetricFun b ↔ ∀ i, b (-i) = b i := by rw [IsSymmetricFun, funext_iff]; simp

/-- Reflection `B̌ = -B` of a subset of a domain with negation. -/
def setReflect {α : Type*} [Neg α] (B : Set α) : Set α := -B

/-- Unfolding lemma for `setReflect`. -/
theorem setReflect_def {α : Type*} [Neg α] (B : Set α) : setReflect B = -B := by rfl

/-- Membership characterization for `setReflect` under involutive negation. -/
@[simp, grind =]
theorem mem_setReflect_iff {α : Type*} [InvolutiveNeg α] {B : Set α} {x : α} :
    x ∈ setReflect B ↔ -x ∈ B := by exact Set.mem_neg

/-- Double set reflection is the identity under involutive negation. -/
@[simp]
theorem setReflect_setReflect {α : Type*} [InvolutiveNeg α] (B : Set α) :
    setReflect (setReflect B) = B := by exact neg_neg B

/-- Symmetry predicate `B̌ = B` for a structuring element `B`. -/
def IsSymmetricSet {α : Type*} [Neg α] (B : Set α) : Prop := setReflect B = B

/-- Unfolding lemma for `IsSymmetricSet`. -/
theorem isSymmetricSet_def {α : Type*} [Neg α] (B : Set α) :
    IsSymmetricSet B ↔ setReflect B = B := by rfl

/-- Membership characterization of `IsSymmetricSet` under involutive negation. -/
theorem isSymmetricSet_iff {α : Type*} [InvolutiveNeg α] {B : Set α} :
    IsSymmetricSet B ↔ ∀ x, -x ∈ B ↔ x ∈ B := by simp [IsSymmetricSet, Set.ext_iff]

/-- If `B` is symmetric and `x ∈ B`, then `-x ∈ B`. -/
theorem IsSymmetricSet.neg_mem {α : Type*} [InvolutiveNeg α] {B : Set α}
    (hB : IsSymmetricSet B) {x : α} (hx : x ∈ B) : -x ∈ B :=
  (isSymmetricSet_iff.mp hB x).mpr hx

/-- Structuring element centered at the origin (`0 ∈ B`) and symmetric (`-B = B`). -/
def IsCenteredSymmetricSet {α : Type*} [AddGroup α] (B : Set α) : Prop :=
  (0 : α) ∈ B ∧ IsSymmetricSet B

/-- Unfolding lemma for `IsCenteredSymmetricSet`. -/
theorem isCenteredSymmetricSet_def {α : Type*} [AddGroup α] (B : Set α) :
    IsCenteredSymmetricSet B ↔ (0 : α) ∈ B ∧ IsSymmetricSet B := by rfl

/-- Pointwise characterization of `IsCenteredSymmetricSet`. -/
theorem isCenteredSymmetricSet_iff {α : Type*} [AddGroup α] {B : Set α} :
    IsCenteredSymmetricSet B ↔ (0 : α) ∈ B ∧ ∀ x, -x ∈ B ↔ x ∈ B := by
  rw [IsCenteredSymmetricSet, isSymmetricSet_iff]

/-! ### Section 2.2: Moreau--Heijmans Upper Subtraction & Grey-Scale Operators -/

/-- Moreau--Heijmans upper subtraction `y ∸ w = -((-y) + w)` on `EReal`, right adjoint to lower
addition `x + w` (`x + w ≤ y ↔ x ≤ upperSub y w`) on the complete lattice `[-∞, +∞]`. -/
noncomputable def upperSub (y w : EReal) : EReal := -((-y) + w)

/-- Unfolding lemma for `upperSub`. -/
theorem upperSub_def (y w : EReal) : upperSub y w = -((-y) + w) := by rfl

/-- Exact residuation (Galois adjunction) between lower addition and `upperSub` on `EReal`. -/
theorem add_le_iff_le_upperSub {x y w : EReal} :
    x + w ≤ y ↔ x ≤ upperSub y w := by
  rw [upperSub]
  cases x with
  | bot => simp
  | top => cases y <;> cases w <;> simp
  | coe x₀ =>
    cases y with
    | bot => cases w <;> simp [← EReal.coe_add]
    | coe y₀ =>
      cases w with
      | bot => simp
      | coe w₀ =>
        simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      | top => simp
    | top => cases w <;> simp

/-- Subtracting `⊥` (`-∞`) via `upperSub` always yields `⊤` (`+∞`), even when `y = ⊥`. -/
@[simp] theorem upperSub_bot (y : EReal) : upperSub y ⊥ = ⊤ := by simp [upperSub]

/-- Subtracting `0` via `upperSub` leaves `y` unchanged. -/
@[simp] theorem upperSub_zero (y : EReal) : upperSub y 0 = y := by simp [upperSub]

/-- Subtracting `⊤` via `upperSub` from any `y ≠ ⊤` yields `⊥`. -/
theorem upperSub_top_of_ne_top {y : EReal} (hy : y ≠ ⊤) : upperSub y ⊤ = ⊥ := by
  cases y <;> simp_all [upperSub]

/-- `upperSub ⊤ w = ⊤` for all `w : EReal`. -/
@[simp] theorem top_upperSub (w : EReal) : upperSub ⊤ w = ⊤ := by simp [upperSub]

/-- On finite real numbers, `upperSub` agrees with ordinary subtraction. -/
@[simp] theorem upperSub_coe (y w : ℝ) :
    upperSub (y : EReal) (w : EReal) = ((y - w : ℝ) : EReal) := by
  simp only [upperSub, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring

/-- For any `y : EReal` and finite real weight `w : ℝ`, `upperSub y w = y - w`. -/
theorem upperSub_coe_right (y : EReal) (w : ℝ) : upperSub y (w : EReal) = y - (w : EReal) := by
  cases y with
  | bot => simp [upperSub]
  | coe _ => rw [upperSub_coe, EReal.coe_sub]
  | top => simp [upperSub]

/-- `upperSub y w` is monotone in its first argument `y`. -/
theorem upperSub_mono_left {y₁ y₂ : EReal} (hy : y₁ ≤ y₂) (w : EReal) :
    upperSub y₁ w ≤ upperSub y₂ w := by
  rw [upperSub, upperSub, EReal.neg_le_neg_iff]
  exact add_le_add (EReal.neg_le_neg_iff.mpr hy) le_rfl

/-- `upperSub y w` is antitone in its second argument `w`. -/
theorem upperSub_anti_right (y : EReal) {w₁ w₂ : EReal} (hw : w₁ ≤ w₂) :
    upperSub y w₂ ≤ upperSub y w₁ := by
  rw [upperSub, upperSub, EReal.neg_le_neg_iff]; exact add_le_add le_rfl hw

/-- Combined monotonicity/antitonicity of `upperSub`. -/
theorem upperSub_le_upperSub {y₁ y₂ w₁ w₂ : EReal} (hy : y₁ ≤ y₂) (hw : w₂ ≤ w₁) :
    upperSub y₁ w₁ ≤ upperSub y₂ w₂ :=
  (upperSub_mono_left hy w₁).trans (upperSub_anti_right y₂ hw)

/-- `upperSub` distributes over arbitrary infima in its first argument. -/
theorem upperSub_iInf {ι : Sort*} (f : ι → EReal) (w : EReal) :
    upperSub (⨅ k, f k) w = ⨅ k, upperSub (f k) w := by
  refine le_antisymm (le_iInf fun k ↦ upperSub_mono_left (iInf_le f k) w) ?_
  rw [← add_le_iff_le_upperSub]
  exact le_iInf fun k ↦ add_le_iff_le_upperSub.mpr (iInf_le (fun k ↦ upperSub (f k) w) k)

/-- Domain-relative grey-scale erosion `(ε̃_b I)(i) = inf_{j ∈ E} upperSub (I j) (b (j - i))`. -/
noncomputable def greyErosionOn {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) (i : α) : EReal := ⨅ j ∈ E, upperSub (I j) (b (j - i))

/-- Unfolding lemma for `greyErosionOn`. -/
theorem greyErosionOn_def {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : greyErosionOn E b I = fun i ↦ ⨅ j ∈ E, upperSub (I j) (b (j - i)) := by rfl

/-- Pointwise evaluation of `greyErosionOn`. -/
@[simp] theorem greyErosionOn_apply {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) (i : α) : greyErosionOn E b I i = ⨅ j ∈ E, upperSub (I j) (b (j - i)) := by rfl

/-- Domain-relative grey-scale dilation `(δ̃_b I)(i) = sup_{j ∈ E} (I j + b (j - i))`. -/
noncomputable def greyDilationOn {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) (i : α) : EReal := ⨆ j ∈ E, (I j + b (j - i))

/-- Unfolding lemma for `greyDilationOn`. -/
theorem greyDilationOn_def {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : greyDilationOn E b I = fun i ↦ ⨆ j ∈ E, (I j + b (j - i)) := by rfl

/-- Pointwise evaluation of `greyDilationOn`. -/
@[simp] theorem greyDilationOn_apply {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) (i : α) : greyDilationOn E b I i = ⨆ j ∈ E, (I j + b (j - i)) := by rfl

/-- Domain-relative grey-scale morphological opening `γ̃_b(I) = δ̃_b(ε̃_b(I))`. -/
noncomputable def greyOpeningOn {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : α → EReal := greyDilationOn E b (greyErosionOn E b I)

/-- Unfolding lemma for `greyOpeningOn`. -/
theorem greyOpeningOn_def {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : greyOpeningOn E b I = greyDilationOn E b (greyErosionOn E b I) := by rfl

/-- Domain-relative grey-scale morphological closing `φ̃_b(I) = ε̃_b(δ̃_b(I))`. -/
noncomputable def greyClosingOn {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : α → EReal := greyErosionOn E b (greyDilationOn E b I)

/-- Unfolding lemma for `greyClosingOn`. -/
theorem greyClosingOn_def {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : α → EReal) : greyClosingOn E b I = greyErosionOn E b (greyDilationOn E b I) := by rfl

/-- Full-space grey-scale erosion `(ε̃_b I)(i) = inf_j upperSub (I j) (b (j - i))`. -/
noncomputable def greyErosion {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) (i : α) : EReal := ⨅ j : α, upperSub (I j) (b (j - i))

/-- Unfolding lemma for `greyErosion`. -/
theorem greyErosion_def {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyErosion b I = fun i ↦ ⨅ j : α, upperSub (I j) (b (j - i)) := by rfl

/-- Pointwise evaluation of `greyErosion`. -/
@[simp] theorem greyErosion_apply {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) (i : α) : greyErosion b I i = ⨅ j : α, upperSub (I j) (b (j - i)) := by rfl

/-- Full-space grey-scale dilation `(δ̃_b I)(i) = sup_j (I j + b (j - i))`. -/
noncomputable def greyDilation {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) (i : α) : EReal := ⨆ j : α, (I j + b (j - i))

/-- Unfolding lemma for `greyDilation`. -/
theorem greyDilation_def {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyDilation b I = fun i ↦ ⨆ j : α, (I j + b (j - i)) := by rfl

/-- Pointwise evaluation of `greyDilation`. -/
@[simp] theorem greyDilation_apply {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) (i : α) : greyDilation b I i = ⨆ j : α, (I j + b (j - i)) := by rfl

/-- Full-space grey-scale morphological opening `γ̃_b(I) = δ̃_b(ε̃_b(I))`. -/
noncomputable def greyOpening {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) : α → EReal := greyDilation b (greyErosion b I)

/-- Unfolding lemma for `greyOpening`. -/
theorem greyOpening_def {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyOpening b I = greyDilation b (greyErosion b I) := by rfl

/-- Full-space grey-scale morphological closing `φ̃_b(I) = ε̃_b(δ̃_b(I))`. -/
noncomputable def greyClosing {α : Type*} [AddGroup α] (b : α → EReal)
    (I : α → EReal) : α → EReal := greyErosion b (greyDilation b I)

/-- Unfolding lemma for `greyClosing`. -/
theorem greyClosing_def {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyClosing b I = greyErosion b (greyDilation b I) := by rfl

/-- `greyErosionOn Set.univ` coincides with full-space `greyErosion`. -/
@[simp] theorem greyErosionOn_univ {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyErosionOn Set.univ b I = greyErosion b I := by ext i; simp [greyErosionOn, greyErosion]

/-- `greyDilationOn Set.univ` coincides with full-space `greyDilation`. -/
@[simp] theorem greyDilationOn_univ {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyDilationOn Set.univ b I = greyDilation b I := by ext i; simp [greyDilationOn, greyDilation]

/-- `greyOpeningOn Set.univ` coincides with full-space `greyOpening`. -/
@[simp] theorem greyOpeningOn_univ {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyOpeningOn Set.univ b I = greyOpening b I := by simp [greyOpeningOn, greyOpening]

/-- `greyClosingOn Set.univ` coincides with full-space `greyClosing`. -/
@[simp] theorem greyClosingOn_univ {α : Type*} [AddGroup α] (b : α → EReal) (I : α → EReal) :
    greyClosingOn Set.univ b I = greyClosing b I := by simp [greyClosingOn, greyClosing]

/-- On a finite nonempty discrete domain `E`, grey-scale erosion equals `Finset.inf'`. -/
theorem greyErosionOn_finset_eq_inf' {α : Type*} [AddGroup α] (E : Finset α) (hE : E.Nonempty)
    (b : α → EReal) (I : α → EReal) (i : α) :
    greyErosionOn (E : Set α) b I i = E.inf' hE (fun j ↦ upperSub (I j) (b (j - i))) := by
  rw [greyErosionOn_apply, Finset.inf'_eq_inf, Finset.inf_eq_iInf]; simp

/-- On a finite nonempty discrete domain `E`, grey-scale dilation equals `Finset.sup'`. -/
theorem greyDilationOn_finset_eq_sup' {α : Type*} [AddGroup α] (E : Finset α) (hE : E.Nonempty)
    (b : α → EReal) (I : α → EReal) (i : α) :
    greyDilationOn (E : Set α) b I i = E.sup' hE (fun j ↦ I j + b (j - i)) := by
  rw [greyDilationOn_apply, Finset.sup'_eq_sup, Finset.sup_eq_iSup]; simp

/-- On a finite nonempty discrete domain `E`, the infimum in `greyErosionOn` is attained in `E`. -/
theorem exists_mem_eq_greyErosionOn {α : Type*} [AddGroup α] (E : Finset α) (hE : E.Nonempty)
    (b : α → EReal) (I : α → EReal) (i : α) :
    ∃ j ∈ E, upperSub (I j) (b (j - i)) = greyErosionOn (E : Set α) b I i := by
  rw [greyErosionOn_finset_eq_inf' E hE]
  obtain ⟨j, hj, hval⟩ := Finset.exists_mem_eq_inf' hE (fun j ↦ upperSub (I j) (b (j - i)))
  exact ⟨j, hj, hval.symm⟩

/-- On a finite nonempty discrete domain `E`, the supremum in `greyDilationOn` is attained. -/
theorem exists_mem_eq_greyDilationOn {α : Type*} [AddGroup α] (E : Finset α) (hE : E.Nonempty)
    (b : α → EReal) (I : α → EReal) (i : α) :
    ∃ j ∈ E, I j + b (j - i) = greyDilationOn (E : Set α) b I i := by
  rw [greyDilationOn_finset_eq_sup' E hE]
  obtain ⟨j, hj, hval⟩ := Finset.exists_mem_eq_sup' hE (fun j ↦ I j + b (j - i))
  exact ⟨j, hj, hval.symm⟩

/-! ### Flat & Non-Flat Structuring Functions + Real-Valued Flat Operators -/

/-- Flat structuring function associated with `B`: `0` on `B` and `⊥` (`-∞`) outside `B`. -/
noncomputable def flatStructuringFun {α : Type*} (B : Set α) (i : α) : EReal := by
  classical exact if i ∈ B then 0 else ⊥

/-- Unfolding lemma for `flatStructuringFun`. -/
theorem flatStructuringFun_def {α : Type*} (B : Set α) [DecidablePred (· ∈ B)] (i : α) :
    flatStructuringFun B i = if i ∈ B then 0 else ⊥ := by unfold flatStructuringFun; congr

/-- Value of `flatStructuringFun B` at an element of `B`. -/
@[simp, grind =] theorem flatStructuringFun_of_mem {α : Type*} {B : Set α} {i : α}
    (hi : i ∈ B) : flatStructuringFun B i = 0 := by
  classical rw [flatStructuringFun_def, ite_eq_left hi]

/-- Value of `flatStructuringFun B` outside `B`. -/
@[simp, grind =] theorem flatStructuringFun_of_notMem {α : Type*} {B : Set α} {i : α}
    (hi : i ∉ B) : flatStructuringFun B i = ⊥ := by
  classical rw [flatStructuringFun_def, ite_eq_right hi]

/-- A flat structuring function is symmetric if and only if its structuring set is symmetric. -/
theorem isSymmetricFun_flatStructuringFun_iff {α : Type*} [InvolutiveNeg α] {B : Set α} :
    IsSymmetricFun (flatStructuringFun B) ↔ IsSymmetricSet B := by
  rw [isSymmetricFun_iff, isSymmetricSet_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · specialize h x; by_cases hx : x ∈ B <;> by_cases hnx : -x ∈ B <;> simp_all
  · by_cases hx : x ∈ B
    · simp [hx, (h x).mpr hx]
    · have hnx : -x ∉ B := fun hm ↦ hx ((h x).mp hm); simp [hx, hnx]

/-- If `0 ∈ B`, then `0 ≤ flatStructuringFun B 0`. -/
theorem flatStructuringFun_zero_nonneg_of_mem {α : Type*} [Zero α] {B : Set α}
    (h0 : (0 : α) ∈ B) : (0 : EReal) ≤ flatStructuringFun B 0 := by simp [h0]

/-- Domain-relative flat grey-scale erosion `ε̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyErosionOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) : α → EReal := greyErosionOn E (flatStructuringFun B) I

/-- Domain-relative flat grey-scale dilation `δ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyDilationOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) : α → EReal := greyDilationOn E (flatStructuringFun B) I

/-- Domain-relative flat grey-scale opening `γ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyOpeningOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) : α → EReal := greyOpeningOn E (flatStructuringFun B) I

/-- Domain-relative flat grey-scale closing `φ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyClosingOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) : α → EReal := greyClosingOn E (flatStructuringFun B) I

/-- Full-space flat grey-scale erosion `ε̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyErosion {α : Type*} [AddGroup α] (B : Set α)
    (I : α → EReal) : α → EReal := greyErosion (flatStructuringFun B) I

/-- Full-space flat grey-scale dilation `δ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyDilation {α : Type*} [AddGroup α] (B : Set α)
    (I : α → EReal) : α → EReal := greyDilation (flatStructuringFun B) I

/-- Full-space flat grey-scale opening `γ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyOpening {α : Type*} [AddGroup α] (B : Set α)
    (I : α → EReal) : α → EReal := greyOpening (flatStructuringFun B) I

/-- Full-space flat grey-scale closing `φ̃_B` on `EReal`-valued images. -/
noncomputable def flatGreyClosing {α : Type*} [AddGroup α] (B : Set α)
    (I : α → EReal) : α → EReal := greyClosing (flatStructuringFun B) I

/-- Definitional unfolding of `flatGreyErosionOn`. -/
theorem flatGreyErosionOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → EReal) :
    flatGreyErosionOn E B I = greyErosionOn E (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyDilationOn`. -/
theorem flatGreyDilationOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → EReal) :
    flatGreyDilationOn E B I = greyDilationOn E (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyOpeningOn`. -/
theorem flatGreyOpeningOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → EReal) :
    flatGreyOpeningOn E B I = greyOpeningOn E (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyClosingOn`. -/
theorem flatGreyClosingOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → EReal) :
    flatGreyClosingOn E B I = greyClosingOn E (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyErosion`. -/
theorem flatGreyErosion_def {α : Type*} [AddGroup α] (B : Set α) (I : α → EReal) :
    flatGreyErosion B I = greyErosion (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyDilation`. -/
theorem flatGreyDilation_def {α : Type*} [AddGroup α] (B : Set α) (I : α → EReal) :
    flatGreyDilation B I = greyDilation (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyOpening`. -/
theorem flatGreyOpening_def {α : Type*} [AddGroup α] (B : Set α) (I : α → EReal) :
    flatGreyOpening B I = greyOpening (flatStructuringFun B) I := by rfl

/-- Definitional unfolding of `flatGreyClosing`. -/
theorem flatGreyClosing_def {α : Type*} [AddGroup α] (B : Set α) (I : α → EReal) :
    flatGreyClosing B I = greyClosing (flatStructuringFun B) I := by rfl

/-- Window formula for flat grey-scale erosion: infimum of `I j` over `{j ∈ E | j - i ∈ B}`. -/
theorem flatGreyErosionOn_eq_biInf {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) (i : α) :
    flatGreyErosionOn E B I i = ⨅ j ∈ {j ∈ E | j - i ∈ B}, I j := by
  rw [flatGreyErosionOn, greyErosionOn_apply]
  refine le_antisymm (le_iInf fun j ↦ le_iInf fun hj ↦ (iInf₂_le j hj.1).trans_eq
    (by simp [hj.2])) (le_iInf fun j ↦ le_iInf fun hjE ↦ ?_)
  by_cases hjB : j - i ∈ B
  · simp only [flatStructuringFun_of_mem hjB, upperSub_zero]; exact iInf₂_le j ⟨hjE, hjB⟩
  · simp [hjB]

/-- Window formula for flat grey-scale dilation: supremum of `I j` over `{j ∈ E | j - i ∈ B}`. -/
theorem flatGreyDilationOn_eq_biSup {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → EReal) (i : α) :
    flatGreyDilationOn E B I i = ⨆ j ∈ {j ∈ E | j - i ∈ B}, I j := by
  rw [flatGreyDilationOn, greyDilationOn_apply]
  refine le_antisymm (iSup_le fun j ↦ iSup_le fun hjE ↦ ?_) (iSup_le fun j ↦ iSup_le fun hj ↦
    (by simp [hj.2] : I j + flatStructuringFun B (j - i) = I j).symm.trans_le
      (le_iSup₂ (f := fun j (_ : j ∈ E) ↦ I j + flatStructuringFun B (j - i)) j hj.1))
  by_cases hjB : j - i ∈ B
  · simp only [flatStructuringFun_of_mem hjB, add_zero]
    exact le_iSup₂ (f := fun j (_ : j ∈ {j ∈ E | j - i ∈ B}) ↦ I j) j ⟨hjE, hjB⟩
  · simp [hjB]

/-- Domain-relative real-valued flat erosion `sInf (I '' {j ∈ E | j - i ∈ B})`. -/
noncomputable def flatRealErosionOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → ℝ) (i : α) : ℝ := sInf (I '' {j ∈ E | j - i ∈ B})

/-- Unfolding lemma for `flatRealErosionOn`. -/
theorem flatRealErosionOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → ℝ) (i : α) :
    flatRealErosionOn E B I i = sInf (I '' {j ∈ E | j - i ∈ B}) := by rfl

/-- Domain-relative real-valued flat dilation `sSup (I '' {j ∈ E | j - i ∈ B})`. -/
noncomputable def flatRealDilationOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → ℝ) (i : α) : ℝ := sSup (I '' {j ∈ E | j - i ∈ B})

/-- Unfolding lemma for `flatRealDilationOn`. -/
theorem flatRealDilationOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → ℝ) (i : α) :
    flatRealDilationOn E B I i = sSup (I '' {j ∈ E | j - i ∈ B}) := by rfl

/-- Domain-relative real-valued flat opening `δ̃_B(ε̃_B(I))`. -/
noncomputable def flatRealOpeningOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → ℝ) : α → ℝ := flatRealDilationOn E B (flatRealErosionOn E B I)

/-- Unfolding lemma for `flatRealOpeningOn`. -/
theorem flatRealOpeningOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → ℝ) :
    flatRealOpeningOn E B I = flatRealDilationOn E B (flatRealErosionOn E B I) := by rfl

/-- Domain-relative real-valued flat closing `ε̃_B(δ̃_B(I))`. -/
noncomputable def flatRealClosingOn {α : Type*} [AddGroup α] (E B : Set α)
    (I : α → ℝ) : α → ℝ := flatRealErosionOn E B (flatRealDilationOn E B I)

/-- Unfolding lemma for `flatRealClosingOn`. -/
theorem flatRealClosingOn_def {α : Type*} [AddGroup α] (E B : Set α) (I : α → ℝ) :
    flatRealClosingOn E B I = flatRealErosionOn E B (flatRealDilationOn E B I) := by rfl

private theorem window_nonempty_of_mem {α : Type*} [AddGroup α] {E B : Set α} {i : α}
    (hi : i ∈ E) (h0 : (0 : α) ∈ B) : {j ∈ E | j - i ∈ B}.Nonempty :=
  ⟨i, hi, by simpa using h0⟩

/-- Flat real erosion preserves lower and upper grey-scale bounds `[m, M]` whenever the local
structuring window is nonempty. -/
theorem flatRealErosionOn_bounds_of_nonempty {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hwin : {j ∈ E | j - i ∈ B}.Nonempty)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    m ≤ flatRealErosionOn E B I i ∧ flatRealErosionOn E B I i ≤ M := by
  obtain ⟨j₀, hj₀E, hj₀B⟩ := hwin
  have hne : (I '' {j ∈ E | j - i ∈ B}).Nonempty := ⟨I j₀, j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  have hbdd : BddBelow (I '' {j ∈ E | j - i ∈ B}) :=
    ⟨m, by rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).1⟩
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨j₀, ⟨hj₀E, hj₀B⟩, rfl⟩).trans (hI j₀ hj₀E).2⟩
  rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).1

/-- Flat real dilation preserves lower and upper grey-scale bounds `[m, M]` whenever the local
structuring window is nonempty. -/
theorem flatRealDilationOn_bounds_of_nonempty {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hwin : {j ∈ E | j - i ∈ B}.Nonempty)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    m ≤ flatRealDilationOn E B I i ∧ flatRealDilationOn E B I i ≤ M := by
  obtain ⟨j₀, hj₀E, hj₀B⟩ := hwin
  have hne : (I '' {j ∈ E | j - i ∈ B}).Nonempty := ⟨I j₀, j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  have hbdd : BddAbove (I '' {j ∈ E | j - i ∈ B}) :=
    ⟨M, by rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).2⟩
  refine ⟨(hI j₀ hj₀E).1.trans (le_csSup hbdd ⟨j₀, ⟨hj₀E, hj₀B⟩, rfl⟩), csSup_le hne ?_⟩
  rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).2

/-- Flat real erosion preserves `[m, M]` at `i ∈ E` when `0 ∈ B`. -/
theorem flatRealErosionOn_bounds {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    m ≤ flatRealErosionOn E B I i ∧ flatRealErosionOn E B I i ≤ M :=
  flatRealErosionOn_bounds_of_nonempty (window_nonempty_of_mem hi h0) hI

/-- Flat real dilation preserves `[m, M]` at `i ∈ E` when `0 ∈ B`. -/
theorem flatRealDilationOn_bounds {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    m ≤ flatRealDilationOn E B I i ∧ flatRealDilationOn E B I i ≤ M :=
  flatRealDilationOn_bounds_of_nonempty (window_nonempty_of_mem hi h0) hI

/-- Exact `EReal` coercion bridge for `flatRealErosionOn` on bounded real images when the local
window is nonempty. -/
theorem coe_flatRealErosionOn_of_nonempty {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hwin : {j ∈ E | j - i ∈ B}.Nonempty)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    (flatRealErosionOn E B I i : EReal) = flatGreyErosionOn E B (fun j ↦ (I j : EReal)) i := by
  rw [flatGreyErosionOn_eq_biInf]
  obtain ⟨j₀, hj₀E, hj₀B⟩ := hwin
  let S : Set ℝ := I '' {j ∈ E | j - i ∈ B}
  have hr : flatRealErosionOn E B I i = sInf S := rfl; rw [hr]
  have hne : S.Nonempty := ⟨I j₀, j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  have hbdd : BddBelow S := ⟨m, by rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).1⟩
  refine le_antisymm (le_iInf fun j ↦ le_iInf fun hj ↦ EReal.coe_le_coe_iff.mpr
    (csInf_le hbdd ⟨j, hj, rfl⟩)) ?_
  let x : EReal := ⨅ j ∈ {j ∈ E | j - i ∈ B}, (I j : EReal)
  have hxm : (m : EReal) ≤ x :=
    le_iInf fun j ↦ le_iInf fun hj ↦ EReal.coe_le_coe_iff.mpr (hI j hj.1).1
  have hxM : x ≤ (M : EReal) :=
    (iInf₂_le j₀ ⟨hj₀E, hj₀B⟩).trans (EReal.coe_le_coe_iff.mpr (hI j₀ hj₀E).2)
  have hx_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hxm
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hxM
  change x ≤ Real.toEReal (sInf S)
  rw [← EReal.coe_toReal hx_top hx_bot]
  refine EReal.coe_le_coe_iff.mpr (le_csInf hne ?_)
  rintro _ ⟨j, hj, rfl⟩; exact EReal.toReal_le_toReal (iInf₂_le j hj) hx_bot (EReal.coe_ne_top _)

/-- Exact `EReal` coercion bridge for `flatRealDilationOn` on bounded real images when the local
window is nonempty. -/
theorem coe_flatRealDilationOn_of_nonempty {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hwin : {j ∈ E | j - i ∈ B}.Nonempty)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    (flatRealDilationOn E B I i : EReal) = flatGreyDilationOn E B (fun j ↦ (I j : EReal)) i := by
  rw [flatGreyDilationOn_eq_biSup]
  obtain ⟨j₀, hj₀E, hj₀B⟩ := hwin
  let S : Set ℝ := I '' {j ∈ E | j - i ∈ B}
  have hr : flatRealDilationOn E B I i = sSup S := rfl; rw [hr]
  have hne : S.Nonempty := ⟨I j₀, j₀, ⟨hj₀E, hj₀B⟩, rfl⟩
  have hbdd : BddAbove S := ⟨M, by rintro _ ⟨j, hj, rfl⟩; exact (hI j hj.1).2⟩
  refine le_antisymm ?_ (iSup_le fun j ↦ iSup_le fun hj ↦ EReal.coe_le_coe_iff.mpr
    (le_csSup hbdd ⟨j, hj, rfl⟩))
  let x : EReal := ⨆ j ∈ {j ∈ E | j - i ∈ B}, (I j : EReal)
  have hxm : (m : EReal) ≤ x := (EReal.coe_le_coe_iff.mpr (hI j₀ hj₀E).1).trans
    (le_iSup₂ (f := fun j (_ : j ∈ {j ∈ E | j - i ∈ B}) ↦ (I j : EReal)) j₀ ⟨hj₀E, hj₀B⟩)
  have hxM : x ≤ (M : EReal) :=
    iSup_le fun j ↦ iSup_le fun hj ↦ EReal.coe_le_coe_iff.mpr (hI j hj.1).2
  have hx_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hxm
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hxM
  change Real.toEReal (sSup S) ≤ x
  rw [← EReal.coe_toReal hx_top hx_bot]
  refine EReal.coe_le_coe_iff.mpr (csSup_le hne ?_)
  rintro _ ⟨j, hj, rfl⟩
  exact EReal.toReal_le_toReal
    (le_iSup₂ (f := fun j (_ : j ∈ {j ∈ E | j - i ∈ B}) ↦ (I j : EReal)) j hj)
    (EReal.coe_ne_bot _) hx_top

/-- Parabolic non-flat (volumic) structuring function `b(i) = -(‖i‖ / 2)^2` on `ℝ^q`. -/
noncomputable def parabolicStructuringFun (q : ℕ) (i : EuclideanSpace ℝ (Fin q)) : EReal :=
  ((-((‖i‖ / 2) ^ 2) : ℝ) : EReal)

/-- Unfolding lemma for `parabolicStructuringFun`. -/
theorem parabolicStructuringFun_def (q : ℕ) (i : EuclideanSpace ℝ (Fin q)) :
    parabolicStructuringFun q i = ((-((‖i‖ / 2) ^ 2) : ℝ) : EReal) := by rfl

/-- The parabolic structuring function is symmetric on `ℝ^q`. -/
theorem isSymmetricFun_parabolicStructuringFun (q : ℕ) :
    IsSymmetricFun (parabolicStructuringFun q) := by
  rw [isSymmetricFun_iff]; intro i; simp [parabolicStructuringFun]

/-- Non-flat erosion and dilation with `parabolicStructuringFun 1` are not bounded by the pixel
range `[0, 0]` of a constant non-negative image on a translated domain, and on full space `ℝ^1`
a non-negative quadratic image has infinite dilation `+∞`. -/
theorem parabolicStructuringFun_range_unbounded :
    (let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
     greyErosionOn {v} (parabolicStructuringFun 1) (fun _ ↦ (0 : EReal)) 0 = 1 ∧
     greyDilationOn {v} (parabolicStructuringFun 1) (fun _ ↦ (0 : EReal)) 0 = -1) ∧
    greyDilation (parabolicStructuringFun 1) (fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) 0 = ⊤ := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    have hv : ‖v‖ = 2 := by rw [PiLp.norm_single]; norm_num
    have hb : parabolicStructuringFun 1 (v - 0) = ((-1 : ℝ) : EReal) := by
      rw [sub_zero, parabolicStructuringFun, hv]; norm_num
    refine ⟨?_, by simp only [greyDilationOn_apply, iSup_singleton, hb, zero_add]; rfl⟩
    simp only [greyErosionOn_apply, iInf_singleton, hb]
    change upperSub ((0 : ℝ) : EReal) ((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal)
    rw [upperSub_coe]; norm_num
  · rw [greyDilation_apply, EReal.eq_top_iff_forall_lt]
    intro y; set r : ℝ := max (|y| + 2) 2
    have hr2 : 2 ≤ r := le_max_right _ _
    have hr0 : 0 ≤ r := by linarith
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    have hx : ‖x‖ = r := by rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hval : (y : EReal) < ((‖x‖ ^ 2 : ℝ) : EReal) + parabolicStructuringFun 1 (x - 0) := by
      rw [sub_zero, parabolicStructuringFun, hx, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hy : y ≤ |y| := le_abs_self y
      have hlin : |y| + 2 ≤ r := le_max_left _ _
      nlinarith
    exact hval.trans_le (le_iSup (fun j ↦ ((‖j‖ ^ 2 : ℝ) : EReal) +
      parabolicStructuringFun 1 (j - 0)) x)

/-- On full space `ℝ^1`, eroding a non-negative grey-scale image by a symmetric non-flat
real-valued structuring function with `0 ≤ b 0` can produce strictly negative pixel values. -/
theorem exists_nonflat_erosion_neg_of_nonneg :
    ∃ (b : EuclideanSpace ℝ (Fin 1) → EReal) (I : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsSymmetricFun b ∧ (0 : EReal) ≤ b 0 ∧ (∃ x y, b x ≠ b y) ∧
      (∀ x, 0 ≤ I x) ∧ greyErosion b (fun x ↦ (I x : EReal)) 0 < 0 := by
  let b : EuclideanSpace ℝ (Fin 1) → EReal := fun i ↦ ((1 - (‖i‖ / 2) ^ 2 : ℝ) : EReal)
  let I : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  refine ⟨b, I, ?_, by simp [b], ?_, fun _ ↦ le_rfl, ?_⟩
  · rw [isSymmetricFun_iff]; intro i; simp [b]
  · refine ⟨0, EuclideanSpace.single 0 2, ?_⟩
    have hn : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
      rw [PiLp.norm_single]; norm_num
    have hb0 : b 0 = ((1 : ℝ) : EReal) := by simp [b]
    have hb2 : b (EuclideanSpace.single 0 2) = ((0 : ℝ) : EReal) := by simp only [b, hn]; norm_num
    rw [hb0, hb2]; exact EReal.coe_ne_coe_iff.mpr (by norm_num)
  · have hle : greyErosion b (fun x ↦ (I x : EReal)) 0 ≤
        upperSub ((I 0 : ℝ) : EReal) (b (0 - 0)) :=
      iInf_le (fun j ↦ upperSub ((I j : ℝ) : EReal) (b (j - 0))) 0
    have hb0 : b (0 - 0) = ((1 : ℝ) : EReal) := by simp [b]
    have hval : upperSub ((I 0 : ℝ) : EReal) (b (0 - 0)) = ((-1 : ℝ) : EReal) := by
      rw [hb0]; change upperSub ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal)
      rw [upperSub_coe]; norm_num
    exact hle.trans_lt (hval ▸ EReal.coe_lt_coe_iff.mpr (by norm_num))

/-! ### All Nine Grey-Scale Morphological Properties + Ordering Chain -/

/-- Grey-scale image complement `(C̃_M I)(i) = M - I(i)` with respect to `M : ℝ`. -/
noncomputable def greyComplement {α : Type*} (M : ℝ) (I : α → EReal) (i : α) : EReal :=
  (M : EReal) - I i

/-- Unfolding lemma for `greyComplement`. -/
theorem greyComplement_def {α : Type*} (M : ℝ) (I : α → EReal) :
    greyComplement M I = fun i ↦ (M : EReal) - I i := by rfl

/-- Pointwise evaluation of `greyComplement`. -/
@[simp] theorem greyComplement_apply {α : Type*} (M : ℝ) (I : α → EReal) (i : α) :
    greyComplement M I i = (M : EReal) - I i := by rfl

private theorem ereal_sub_involutive (M : ℝ) (x : EReal) :
    (M : EReal) - ((M : EReal) - x) = x := by
  cases x with
  | bot => simp
  | coe _ => simp only [← EReal.coe_sub]; congr 1; ring
  | top => simp

/-- `greyComplement M` is an involution on `EReal`-valued images. -/
@[simp] theorem greyComplement_greyComplement {α : Type*} (M : ℝ) (I : α → EReal) :
    greyComplement M (greyComplement M I) = I := by ext i; exact ereal_sub_involutive M (I i)

private theorem ereal_sub_strictAnti (M : ℝ) :
    StrictAnti (fun x : EReal ↦ (M : EReal) - x) := by
  intro x y hxy
  cases x with
  | bot =>
    cases y with
    | bot => exact (lt_irrefl _ hxy).elim
    | coe _ => simp [← EReal.coe_sub]
    | top => simp
  | coe _ =>
    cases y with
    | bot => exact (not_lt_bot hxy).elim
    | coe _ => simp only [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hxy ⊢; linarith
    | top => simp [← EReal.coe_sub]
  | top => exact (not_top_lt hxy).elim

private theorem ereal_sub_iInf {ι : Sort*} (M : ℝ) (f : ι → EReal) :
    (M : EReal) - (⨅ k, f k) = ⨆ k, ((M : EReal) - f k) := by
  let iso : EReal ≃o ERealᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ((M : EReal) - x)
      invFun := fun x ↦ (M : EReal) - OrderDual.ofDual x
      left_inv := ereal_sub_involutive M
      right_inv := fun x ↦ OrderDual.toDual_inj.mpr (ereal_sub_involutive M (OrderDual.ofDual x))
      map_rel_iff' := (ereal_sub_strictAnti M).le_iff_ge }
  exact OrderDual.toDual_inj.mp (iso.map_iInf f)

private theorem ereal_sub_upperSub_sub (M : ℝ) (x w : EReal) :
    (M : EReal) - upperSub ((M : EReal) - x) w = x + w := by
  cases x with
  | bot => cases w <;> simp [upperSub]
  | coe x₀ =>
    cases w with
    | bot => simp [upperSub]
    | coe _ => simp only [← EReal.coe_sub, upperSub_coe, ← EReal.coe_add]; congr 1; ring
    | top => rw [← EReal.coe_sub, upperSub_top_of_ne_top (EReal.coe_ne_top (M - x₀))]; simp
  | top => cases w <;> simp [upperSub]

/-- Domain-relative Galois adjunction between `greyDilationOn E b` and
`greyErosionOn E (funReflect b)`. -/
theorem greyDilationOn_le_iff_le_greyErosionOn_reflect {α : Type*} [AddGroup α]
    (E : Set α) (b : α → EReal) (I J : α → EReal) :
    (∀ i ∈ E, greyDilationOn E b I i ≤ J i) ↔
      (∀ i ∈ E, I i ≤ greyErosionOn E (funReflect b) J i) := by
  refine ⟨fun h i hiE ↦ ?_, fun h i hiE ↦ ?_⟩
  · rw [greyErosionOn_apply]
    refine le_iInf fun j ↦ le_iInf fun hjE ↦ ?_
    rw [funReflect_apply, neg_sub, ← add_le_iff_le_upperSub]
    exact (le_iSup₂ (f := fun k (_ : k ∈ E) ↦ I k + b (k - j)) i hiE).trans (h j hjE)
  · rw [greyDilationOn_apply]
    refine iSup_le fun j ↦ iSup_le fun hjE ↦ ?_
    rw [add_le_iff_le_upperSub]
    simpa [funReflect_apply, neg_sub] using (h j hjE).trans (iInf₂_le i hiE)

/-- Domain-relative Galois adjunction between `greyDilationOn E b` and `greyErosionOn E b`
for symmetric `b`. -/
theorem greyDilationOn_le_iff_le_greyErosionOn {α : Type*} [AddGroup α]
    (E : Set α) {b : α → EReal} (hb : IsSymmetricFun b) (I J : α → EReal) :
    (∀ i ∈ E, greyDilationOn E b I i ≤ J i) ↔
      (∀ i ∈ E, I i ≤ greyErosionOn E b J i) := by
  have href := greyDilationOn_le_iff_le_greyErosionOn_reflect E b I J; rwa [hb] at href

/-- Full-space Galois connection between `greyDilation b` and `greyErosion (funReflect b)`. -/
theorem galoisConnection_greyDilation_greyErosion_reflect {α : Type*} [AddGroup α]
    (b : α → EReal) : GaloisConnection (greyDilation b) (greyErosion (funReflect b)) :=
  fun I J ↦ by simpa [Pi.le_def] using greyDilationOn_le_iff_le_greyErosionOn_reflect Set.univ b I J

/-- Full-space Galois connection between `greyDilation b` and `greyErosion b` when `b` is
symmetric. -/
theorem galoisConnection_greyDilation_greyErosion {α : Type*} [AddGroup α]
    {b : α → EReal} (hb : IsSymmetricFun b) :
    GaloisConnection (greyDilation b) (greyErosion b) := by
  have hgc := galoisConnection_greyDilation_greyErosion_reflect b; rwa [hb] at hgc

/-- Non-linearity of grey-scale morphological operators: there exist a centered symmetric flat
structuring element `B` on `ℤ`, bounded real images `I, I' : ℤ → ℝ`, and scalars `a, c : ℝ`
for which dilation, erosion, opening, and closing all fail linearity simultaneously. -/
theorem exists_nonlinear_greyOperators :
    ∃ (B : Set ℤ) (I I' : ℤ → ℝ) (a c : ℝ),
      IsCenteredSymmetricSet B ∧
      let b := flatStructuringFun B
      let lift (f : ℤ → ℝ) : ℤ → EReal := fun k ↦ (f k : EReal)
      let linComb : ℤ → ℝ := fun k ↦ a * I k + c * I' k
      greyDilation b (lift linComb) 0 ≠
        ((a : EReal) * greyDilation b (lift I) 0 + (c : EReal) * greyDilation b (lift I') 0) ∧
      greyErosion b (lift linComb) 0 ≠
        ((a : EReal) * greyErosion b (lift I) 0 + (c : EReal) * greyErosion b (lift I') 0) ∧
      greyOpening b (lift linComb) 0 ≠
        ((a : EReal) * greyOpening b (lift I) 0 + (c : EReal) * greyOpening b (lift I') 0) ∧
      greyClosing b (lift linComb) 0 ≠
        ((a : EReal) * greyClosing b (lift I) 0 + (c : EReal) * greyClosing b (lift I') 0) := by
  let B : Set ℤ := {-1, 0, 1}
  let I : ℤ → ℝ := fun k ↦ if k = 1 then 1 else 0
  let I' : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = 1 then 1 else 0
  refine ⟨B, I, I', -1, -1, ?_, ?_⟩
  · rw [isCenteredSymmetricSet_iff]; refine ⟨by simp [B], fun x ↦ ?_⟩
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · dsimp only
    set b := flatStructuringFun B
    let lift (f : ℤ → ℝ) : ℤ → EReal := fun k ↦ (f k : EReal)
    let linComb : ℤ → ℝ := fun k ↦ (-1) * I k + (-1) * I' k
    have hdil_eq : ∀ (f : ℤ → ℝ) (i : ℤ) (m : ℝ),
        (∀ j ∈ B, f (j + i) ≤ m) → (∃ j ∈ B, f (j + i) = m) →
        greyDilation b (lift f) i = (m : EReal) := by
      intro f i m hle ⟨j₀, hj₀B, hj₀eq⟩
      rw [← greyDilationOn_univ, ← flatGreyDilationOn, flatGreyDilationOn_eq_biSup]
      refine le_antisymm (iSup_le fun j ↦ iSup_le fun hj ↦ EReal.coe_le_coe_iff.mpr
        (by simpa [sub_add_cancel] using hle (j - i) hj.2)) ?_
      exact (EReal.coe_eq_coe_iff.mpr hj₀eq).symm.trans_le
        (le_iSup₂ (f := fun j (_ : j ∈ {j ∈ (Set.univ : Set ℤ) | j - i ∈ B}) ↦
          (f j : EReal)) (j₀ + i) ⟨trivial, by simpa using hj₀B⟩)
    have hero_eq : ∀ (f : ℤ → ℝ) (i : ℤ) (m : ℝ),
        (∀ j ∈ B, m ≤ f (j + i)) → (∃ j ∈ B, f (j + i) = m) →
        greyErosion b (lift f) i = (m : EReal) := by
      intro f i m hge ⟨j₀, hj₀B, hj₀eq⟩
      rw [← greyErosionOn_univ, ← flatGreyErosionOn, flatGreyErosionOn_eq_biInf]
      refine le_antisymm ((iInf₂_le (j₀ + i) ⟨trivial, by simpa using hj₀B⟩).trans_eq
        (EReal.coe_eq_coe_iff.mpr hj₀eq)) ?_
      exact le_iInf fun j ↦ le_iInf fun hj ↦ EReal.coe_le_coe_iff.mpr
        (by simpa [sub_add_cancel] using hge (j - i) hj.2)
    have hconst_dil : ∀ c : ℝ, greyDilation b (lift fun _ ↦ c) = lift fun _ ↦ c :=
      fun c ↦ funext fun i ↦ hdil_eq (fun _ ↦ c) i c (fun _ _ ↦ le_rfl) ⟨0, by simp [B], rfl⟩
    have hconst_ero : ∀ c : ℝ, greyErosion b (lift fun _ ↦ c) = lift fun _ ↦ c :=
      fun c ↦ funext fun i ↦ hero_eq (fun _ ↦ c) i c (fun _ _ ↦ le_rfl) ⟨0, by simp [B], rfl⟩
    have hdil_I : greyDilation b (lift I) 0 = ((1 : ℝ) : EReal) :=
      hdil_eq I 0 1 (fun _ _ ↦ by simp only [I]; split_ifs <;> norm_num) ⟨1, by simp [B, I]⟩
    have hdil_I' : greyDilation b (lift I') 0 = ((1 : ℝ) : EReal) :=
      hdil_eq I' 0 1 (fun _ _ ↦ by simp only [I']; split_ifs <;> norm_num) ⟨0, by simp [B, I']⟩
    have hdil_sum : greyDilation b (lift linComb) 0 = ((0 : ℝ) : EReal) :=
      hdil_eq linComb 0 0 (fun _ _ ↦ by simp only [linComb, I, I']; split_ifs <;> norm_num)
        ⟨-1, by simp [B, linComb, I, I']⟩
    have hero_I_all : greyErosion b (lift I) = lift fun _ ↦ 0 := funext fun k ↦
      hero_eq I k 0 (fun _ _ ↦ by simp only [I]; split_ifs <;> norm_num)
        (if hk : k = 1 then ⟨1, by simp [B], by subst hk; simp [I]⟩
         else ⟨0, by simp [B], by simp [I, hk]⟩)
    have hero_I'_all : greyErosion b (lift I') = lift fun _ ↦ 0 := funext fun k ↦
      hero_eq I' k 0 (fun _ _ ↦ by simp only [I']; split_ifs <;> norm_num)
        (if hk0 : k = 0 then ⟨-1, by simp [B], by subst hk0; simp [I']⟩
         else if hk1 : k = 1 then ⟨1, by simp [B], by subst hk1; simp [I']⟩
         else ⟨0, by simp [B], by simp [I', hk0, hk1]⟩)
    have hero_sum : greyErosion b (lift linComb) 0 = ((-2 : ℝ) : EReal) :=
      hero_eq linComb 0 (-2) (fun _ _ ↦ by simp only [linComb, I, I']; split_ifs <;> norm_num)
        ⟨1, by simp [B], by simp [linComb, I, I']; norm_num⟩
    have hopen_I : greyOpening b (lift I) 0 = ((0 : ℝ) : EReal) := by
      rw [greyOpening, hero_I_all, hconst_dil]
    have hopen_I' : greyOpening b (lift I') 0 = ((0 : ℝ) : EReal) := by
      rw [greyOpening, hero_I'_all, hconst_dil]
    have hero_sum_ext : greyErosion b (lift linComb) =
        lift fun k ↦ if k = 0 ∨ k = 1 ∨ k = 2 then -2 else if k = -1 then -1 else 0 := by
      ext k; by_cases hk2 : k = 0 ∨ k = 1 ∨ k = 2
      · rw [hero_eq linComb k (-2)
          (fun _ _ ↦ by simp only [linComb, I, I']; split_ifs <;> norm_num)]
        · simp [lift, hk2]
        · rcases hk2 with rfl | rfl | rfl
          · exact ⟨1, by simp [B], by simp [linComb, I, I']; norm_num⟩
          · exact ⟨0, by simp [B], by simp [linComb, I, I']; norm_num⟩
          · exact ⟨-1, by simp [B], by simp [linComb, I, I']; norm_num⟩
      · by_cases hk1 : k = -1
        · subst hk1; rw [hero_eq linComb (-1) (-1)]
          · simp [lift]
          · intro j hj; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
            rcases hj with rfl | rfl | rfl <;> simp [linComb, I, I']
          · exact ⟨1, by simp [B, linComb, I, I']⟩
        · rw [hero_eq linComb k 0]
          · simp [lift, hk2, hk1]
          · intro j hj; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
            have h1 : j + k ≠ 1 := by omega
            have h0 : j + k ≠ 0 := by omega
            simp [linComb, I, I', h1, h0]
          · have h1 : k ≠ 1 := by omega
            have h0 : k ≠ 0 := by omega
            exact ⟨0, by simp [B], by simp [linComb, I, I', h1, h0]⟩
    have hopen_sum : greyOpening b (lift linComb) 0 = ((-1 : ℝ) : EReal) := by
      rw [greyOpening, hero_sum_ext]
      refine hdil_eq _ 0 (-1) (fun j hj ↦ ?_) ⟨-1, by simp [B]⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl <;> simp
    have hdil_I_ext : greyDilation b (lift I) =
        lift fun k ↦ if k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0 := by
      ext k; by_cases hk : k = 0 ∨ k = 1 ∨ k = 2
      · rw [hdil_eq I k 1 (fun _ _ ↦ by simp only [I]; split_ifs <;> norm_num)]
        · simp [lift, hk]
        · rcases hk with rfl | rfl | rfl
          · exact ⟨1, by simp [B, I]⟩
          · exact ⟨0, by simp [B, I]⟩
          · exact ⟨-1, by simp [B, I]⟩
      · rw [hdil_eq I k 0]
        · simp [lift, hk]
        · intro j hj; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          have hne : j + k ≠ 1 := by omega
          simp [I, hne]
        · have hne : k ≠ 1 := by omega
          exact ⟨0, by simp [B], by simp [I, hne]⟩
    have hclose_I : greyClosing b (lift I) 0 = ((0 : ℝ) : EReal) := by
      rw [greyClosing, hdil_I_ext]
      exact hero_eq _ 0 0 (fun _ _ ↦ by split_ifs <;> norm_num) ⟨-1, by simp [B]⟩
    have hdil_I'_ext : greyDilation b (lift I') =
        lift fun k ↦ if k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0 := by
      ext k; by_cases hk : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2
      · rw [hdil_eq I' k 1 (fun _ _ ↦ by simp only [I']; split_ifs <;> norm_num)]
        · simp [lift, hk]
        · rcases hk with rfl | rfl | rfl | rfl
          · exact ⟨1, by simp [B, I']⟩
          · exact ⟨0, by simp [B, I']⟩
          · exact ⟨0, by simp [B, I']⟩
          · exact ⟨-1, by simp [B, I']⟩
      · rw [hdil_eq I' k 0]
        · simp [lift, hk]
        · intro j hj; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          have h0 : j + k ≠ 0 := by omega
          have h1 : j + k ≠ 1 := by omega
          simp [I', h0, h1]
        · have h0 : k ≠ 0 := by omega
          have h1 : k ≠ 1 := by omega
          exact ⟨0, by simp [B], by simp [I', h0, h1]⟩
    have hclose_I' : greyClosing b (lift I') 0 = ((1 : ℝ) : EReal) := by
      rw [greyClosing, hdil_I'_ext]
      refine hero_eq _ 0 1 (fun j hj ↦ ?_) ⟨0, by simp [B]⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl <;> simp
    have hdil_sum_all : greyDilation b (lift linComb) = lift fun _ ↦ 0 := funext fun k ↦
      hdil_eq linComb k 0 (fun _ _ ↦ by simp only [linComb, I, I']; split_ifs <;> norm_num)
        (if hk0 : k = 0 then ⟨-1, by simp [B], by subst hk0; simp [linComb, I, I']⟩
         else if hk1 : k = 1 then ⟨1, by simp [B], by subst hk1; simp [linComb, I, I']⟩
         else ⟨0, by simp [B], by simp [linComb, I, I', hk0, hk1]⟩)
    have hclose_sum : greyClosing b (lift linComb) 0 = ((0 : ℝ) : EReal) := by
      rw [greyClosing, hdil_sum_all, hconst_ero]
    refine ⟨by rw [hdil_sum, hdil_I, hdil_I']; norm_cast,
      by rw [hero_sum, hero_I_all, hero_I'_all]; dsimp only [lift]; norm_cast,
      by rw [hopen_sum, hopen_I, hopen_I']; norm_cast,
      by rw [hclose_sum, hclose_I, hclose_I']; norm_cast⟩

/-- Duality of domain-relative dilation and erosion under `greyComplement M`. -/
theorem greyDilationOn_eq_greyComplement_greyErosionOn {α : Type*} [AddGroup α]
    (E : Set α) (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyDilationOn E b I = greyComplement M (greyErosionOn E b (greyComplement M I)) := by
  ext i; rw [greyComplement_apply, greyErosionOn_apply, ereal_sub_iInf, greyDilationOn_apply]
  refine iSup_congr fun j ↦ ?_
  by_cases hj : j ∈ E
  · simp only [iInf_pos hj, iSup_pos hj, greyComplement_apply]
    exact (ereal_sub_upperSub_sub M (I j) (b (j - i))).symm
  · simp [hj]

/-- Duality of domain-relative dilation and erosion with `funReflect b` when `b` is symmetric. -/
theorem greyDilationOn_eq_greyComplement_greyErosionOn_reflect {α : Type*} [AddGroup α]
    (E : Set α) {b : α → EReal} (hb : IsSymmetricFun b) (M : ℝ) (I : α → EReal) :
    greyDilationOn E b I =
      greyComplement M (greyErosionOn E (funReflect b) (greyComplement M I)) := by
  rw [hb]; exact greyDilationOn_eq_greyComplement_greyErosionOn E b M I

/-- Duality of domain-relative erosion and dilation under `greyComplement M`. -/
theorem greyErosionOn_eq_greyComplement_greyDilationOn {α : Type*} [AddGroup α]
    (E : Set α) (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyErosionOn E b I = greyComplement M (greyDilationOn E b (greyComplement M I)) := by
  have h := greyDilationOn_eq_greyComplement_greyErosionOn E b M (greyComplement M I)
  rw [greyComplement_greyComplement] at h; rw [h, greyComplement_greyComplement]

/-- Full-space duality of dilation and erosion under `greyComplement M`. -/
theorem greyDilation_eq_greyComplement_greyErosion {α : Type*} [AddGroup α]
    (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyDilation b I = greyComplement M (greyErosion b (greyComplement M I)) := by
  rw [← greyDilationOn_univ, ← greyErosionOn_univ]
  exact greyDilationOn_eq_greyComplement_greyErosionOn Set.univ b M I

/-- Full-space duality of erosion and dilation under `greyComplement M`. -/
theorem greyErosion_eq_greyComplement_greyDilation {α : Type*} [AddGroup α]
    (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyErosion b I = greyComplement M (greyDilation b (greyComplement M I)) := by
  rw [← greyErosionOn_univ, ← greyDilationOn_univ]
  exact greyErosionOn_eq_greyComplement_greyDilationOn Set.univ b M I

/-- Duality of domain-relative opening and closing under `greyComplement M`. -/
theorem greyOpeningOn_eq_greyComplement_greyClosingOn {α : Type*} [AddGroup α]
    (E : Set α) (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyOpeningOn E b I = greyComplement M (greyClosingOn E b (greyComplement M I)) := by
  rw [greyOpeningOn, greyClosingOn, greyDilationOn_eq_greyComplement_greyErosionOn E b M,
    greyErosionOn_eq_greyComplement_greyDilationOn E b M I, greyComplement_greyComplement]

/-- Full-space duality of opening and closing under `greyComplement M`. -/
theorem greyOpening_eq_greyComplement_greyClosing {α : Type*} [AddGroup α]
    (b : α → EReal) (M : ℝ) (I : α → EReal) :
    greyOpening b I = greyComplement M (greyClosing b (greyComplement M I)) := by
  rw [← greyOpeningOn_univ, ← greyClosingOn_univ]
  exact greyOpeningOn_eq_greyComplement_greyClosingOn Set.univ b M I

/-- Domain-relative dilation is increasing (monotone) with respect to pointwise order on `E`. -/
theorem greyDilationOn_mono {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    {I I' : α → EReal} (hII' : ∀ j ∈ E, I j ≤ I' j) :
    ∀ i, greyDilationOn E b I i ≤ greyDilationOn E b I' i := fun i ↦
  iSup_le fun j ↦ iSup_le fun hj ↦
    (add_le_add (hII' j hj) le_rfl).trans
      (le_iSup₂ (f := fun k (_ : k ∈ E) ↦ I' k + b (k - i)) j hj)

/-- Domain-relative erosion is increasing (monotone) with respect to pointwise order on `E`. -/
theorem greyErosionOn_mono {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    {I I' : α → EReal} (hII' : ∀ j ∈ E, I j ≤ I' j) :
    ∀ i, greyErosionOn E b I i ≤ greyErosionOn E b I' i := fun i ↦
  le_iInf fun j ↦ le_iInf fun hj ↦
    (iInf₂_le j hj).trans (upperSub_mono_left (hII' j hj) (b (j - i)))

/-- Domain-relative opening is increasing with respect to pointwise order on `E`. -/
theorem greyOpeningOn_mono {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    {I I' : α → EReal} (hII' : ∀ j ∈ E, I j ≤ I' j) :
    ∀ i, greyOpeningOn E b I i ≤ greyOpeningOn E b I' i :=
  greyDilationOn_mono E b fun j _ ↦ greyErosionOn_mono E b hII' j

/-- Domain-relative closing is increasing with respect to pointwise order on `E`. -/
theorem greyClosingOn_mono {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    {I I' : α → EReal} (hII' : ∀ j ∈ E, I j ≤ I' j) :
    ∀ i, greyClosingOn E b I i ≤ greyClosingOn E b I' i :=
  greyErosionOn_mono E b fun j _ ↦ greyDilationOn_mono E b hII' j

/-- Full-space dilation is monotone. -/
theorem greyDilation_mono {α : Type*} [AddGroup α] (b : α → EReal) :
    Monotone (greyDilation b) := fun _ _ h i ↦ by
  rw [← greyDilationOn_univ, ← greyDilationOn_univ]
  exact greyDilationOn_mono Set.univ b (fun j _ ↦ h j) i

/-- Full-space erosion is monotone. -/
theorem greyErosion_mono {α : Type*} [AddGroup α] (b : α → EReal) :
    Monotone (greyErosion b) := fun _ _ h i ↦ by
  rw [← greyErosionOn_univ, ← greyErosionOn_univ]
  exact greyErosionOn_mono Set.univ b (fun j _ ↦ h j) i

/-- Full-space opening is monotone. -/
theorem greyOpening_mono {α : Type*} [AddGroup α] (b : α → EReal) :
    Monotone (greyOpening b) := (greyDilation_mono b).comp (greyErosion_mono b)

/-- Full-space closing is monotone. -/
theorem greyClosing_mono {α : Type*} [AddGroup α] (b : α → EReal) :
    Monotone (greyClosing b) := (greyErosion_mono b).comp (greyDilation_mono b)

/-- Anti-extensivity of domain-relative opening for `i ∈ E` under symmetric `b`. -/
theorem greyOpeningOn_le_self {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) :
    ∀ i ∈ E, greyOpeningOn E b I i ≤ I i := by
  rw [greyOpeningOn, greyDilationOn_le_iff_le_greyErosionOn E hb]; exact fun _ _ ↦ le_rfl

/-- Extensivity of domain-relative closing for `i ∈ E` under symmetric `b`. -/
theorem self_le_greyClosingOn {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) :
    ∀ i ∈ E, I i ≤ greyClosingOn E b I i := by
  rw [greyClosingOn, ← greyDilationOn_le_iff_le_greyErosionOn E hb]; exact fun _ _ ↦ le_rfl

/-- Full-space anti-extensivity of opening under symmetric `b`. -/
theorem greyOpening_le_self {α : Type*} [AddGroup α] {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) : greyOpening b I ≤ I :=
  (galoisConnection_greyDilation_greyErosion hb).l_u_le I

/-- Full-space extensivity of closing under symmetric `b`. -/
theorem self_le_greyClosing {α : Type*} [AddGroup α] {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) : I ≤ greyClosing b I :=
  (galoisConnection_greyDilation_greyErosion hb).le_u_l I

/-- Idempotence of domain-relative opening on `E` under symmetric `b`. -/
theorem greyOpeningOn_idempotent {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) {i : α} (hi : i ∈ E) :
    greyOpeningOn E b (greyOpeningOn E b I) i = greyOpeningOn E b I i :=
  le_antisymm (greyOpeningOn_le_self E hb (greyOpeningOn E b I) i hi)
    (greyDilationOn_mono E b (self_le_greyClosingOn E hb (greyErosionOn E b I)) i)

/-- Idempotence of domain-relative closing on `E` under symmetric `b`. -/
theorem greyClosingOn_idempotent {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) {i : α} (hi : i ∈ E) :
    greyClosingOn E b (greyClosingOn E b I) i = greyClosingOn E b I i :=
  le_antisymm (greyErosionOn_mono E b (greyOpeningOn_le_self E hb (greyDilationOn E b I)) i)
    (self_le_greyClosingOn E hb (greyClosingOn E b I) i hi)

/-- Full-space idempotence of opening under symmetric `b`. -/
@[simp] theorem greyOpening_greyOpening {α : Type*} [AddGroup α] {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) :
    greyOpening b (greyOpening b I) = greyOpening b I := by
  ext i; rw [← greyOpeningOn_univ, ← greyOpeningOn_univ]
  exact greyOpeningOn_idempotent Set.univ hb I trivial

/-- Full-space idempotence of closing under symmetric `b`. -/
@[simp] theorem greyClosing_greyClosing {α : Type*} [AddGroup α] {b : α → EReal}
    (hb : IsSymmetricFun b) (I : α → EReal) :
    greyClosing b (greyClosing b I) = greyClosing b I := by
  ext i; rw [← greyClosingOn_univ, ← greyClosingOn_univ]
  exact greyClosingOn_idempotent Set.univ hb I trivial

private theorem iSup_add_ereal {ι : Sort*} (f : ι → EReal) (w : EReal) :
    (⨆ l, f l) + w = ⨆ l, (f l + w) := by
  refine le_antisymm ?_ (iSup_le fun l ↦ add_le_add (le_iSup f l) le_rfl)
  rw [add_le_iff_le_upperSub]
  exact iSup_le fun l ↦ add_le_iff_le_upperSub.mp (le_iSup (fun k ↦ f k + w) l)

/-- Complete-lattice distribution law: domain-relative dilation distributes over arbitrary
pointwise suprema. -/
theorem greyDilationOn_iSup {α : Type*} [AddGroup α] {ι : Sort*} (E : Set α) (b : α → EReal)
    (I : ι → α → EReal) : greyDilationOn E b (⨆ l, I l) = ⨆ l, greyDilationOn E b (I l) := by
  ext i; simp only [greyDilationOn_apply, iSup_apply]
  refine le_antisymm ?_ (iSup_le fun l ↦ iSup_le fun j ↦ iSup_le fun hj ↦
    (add_le_add (le_iSup (fun m ↦ I m j) l) le_rfl).trans
      (le_iSup₂ (f := fun k (_ : k ∈ E) ↦ (⨆ m, I m k) + b (k - i)) j hj))
  refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
  rw [iSup_add_ereal]
  exact iSup_le fun l ↦ (le_iSup₂ (f := fun k (_ : k ∈ E) ↦ I l k + b (k - i)) j hj).trans
    (le_iSup (fun m ↦ ⨆ k ∈ E, (I m k + b (k - i))) l)

/-- Complete-lattice distribution law: domain-relative erosion distributes over arbitrary
pointwise infima. -/
theorem greyErosionOn_iInf {α : Type*} [AddGroup α] {ι : Sort*} (E : Set α) (b : α → EReal)
    (I : ι → α → EReal) : greyErosionOn E b (⨅ l, I l) = ⨅ l, greyErosionOn E b (I l) := by
  ext i; simp only [greyErosionOn_apply, iInf_apply]
  refine le_antisymm (le_iInf fun l ↦ le_iInf fun j ↦ le_iInf fun hj ↦
    (iInf₂_le j hj).trans (upperSub_mono_left (iInf_le (fun m ↦ I m j) l) _)) ?_
  refine le_iInf fun j ↦ le_iInf fun hj ↦ ?_
  rw [upperSub_iInf]
  exact le_iInf fun l ↦
    (iInf_le (fun m ↦ ⨅ k ∈ E, upperSub (I m k) (b (k - i))) l).trans (iInf₂_le j hj)

/-- Countable (`ℕ`-indexed) distribution law for `greyDilationOn`. -/
theorem greyDilationOn_iSup_nat {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : ℕ → α → EReal) :
    greyDilationOn E b (⨆ l : ℕ, I l) = ⨆ l : ℕ, greyDilationOn E b (I l) :=
  greyDilationOn_iSup E b I

/-- Countable (`ℕ`-indexed) distribution law for `greyErosionOn`. -/
theorem greyErosionOn_iInf_nat {α : Type*} [AddGroup α] (E : Set α) (b : α → EReal)
    (I : ℕ → α → EReal) :
    greyErosionOn E b (⨅ l : ℕ, I l) = ⨅ l : ℕ, greyErosionOn E b (I l) :=
  greyErosionOn_iInf E b I

/-- Full-space dilation distributes over arbitrary suprema. -/
theorem greyDilation_iSup {α : Type*} [AddGroup α] {ι : Sort*} (b : α → EReal)
    (I : ι → α → EReal) : greyDilation b (⨆ l, I l) = ⨆ l, greyDilation b (I l) :=
  (galoisConnection_greyDilation_greyErosion_reflect b).l_iSup

/-- Full-space erosion distributes over arbitrary infima. -/
theorem greyErosion_iInf {α : Type*} [AddGroup α] {ι : Sort*} (b : α → EReal)
    (I : ι → α → EReal) : greyErosion b (⨅ l, I l) = ⨅ l, greyErosion b (I l) := by
  have hgc := galoisConnection_greyDilation_greyErosion_reflect (funReflect b)
  rw [funReflect_funReflect] at hgc; exact hgc.u_iInf

/-- Commutativity of full-space dilation on structuring functions when both are symmetric. -/
theorem greyDilation_comm {α : Type*} [AddCommGroup α] {b b' : α → EReal}
    (hb : IsSymmetricFun b) (hb' : IsSymmetricFun b') :
    greyDilation b b' = greyDilation b' b := by
  ext i; simp only [greyDilation_apply]
  refine Equiv.iSup_congr (Equiv.subLeft i) fun j ↦ ?_
  simp only [Equiv.subLeft_apply]
  have h1 : (i - j) - i = -j := by abel
  have h2 : j - i = -(i - j) := by abel
  rw [h1, isSymmetricFun_iff.mp hb' j, h2, isSymmetricFun_iff.mp hb (i - j), add_comm]

/-- Associativity of full-space dilation on an additive commutative group under symmetric
structuring functions `b` and `b'`. -/
theorem greyDilation_greyDilation {α : Type*} [AddCommGroup α] {b b' : α → EReal}
    (hb : IsSymmetricFun b) (hb' : IsSymmetricFun b') (I : α → EReal) :
    greyDilation b (greyDilation b' I) = greyDilation (greyDilation b b') I := by
  rw [greyDilation_comm hb hb']
  have hsym' : ∀ x : α, b' (-x) = b' x := isSymmetricFun_iff.mp hb'
  ext i; simp only [greyDilation_apply]
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    rw [iSup_add_ereal]
    refine iSup_le fun k ↦ ?_
    rw [add_assoc]
    have heq : (j - i) - (k - i) = -(k - j) := by abel
    have hidx : b' (k - j) + b (j - i) ≤ ⨆ m : α, (b m + b' (m - (k - i))) := by
      have hterm : b' (k - j) + b (j - i) = b (j - i) + b' ((j - i) - (k - i)) := by
        rw [heq, hsym', add_comm]
      exact hterm.trans_le (le_iSup (fun m : α ↦ b m + b' (m - (k - i))) (j - i))
    exact (add_le_add le_rfl hidx).trans
      (le_iSup (fun k : α ↦ I k + ⨆ m : α, (b m + b' (m - (k - i)))) k)
  · refine iSup_le fun k ↦ ?_
    rw [add_comm (I k), iSup_add_ereal]
    refine iSup_le fun m ↦ ?_
    rw [add_comm _ (I k), ← add_assoc]
    have hkm : k - (i + m) = -(m - (k - i)) := by abel
    have hmi : (i + m) - i = m := by abel
    have h1 : I k + b' (m - (k - i)) ≤ ⨆ l : α, (I l + b' (l - (i + m))) := by
      have hterm : I k + b' (m - (k - i)) = I k + b' (k - (i + m)) := by rw [hkm, hsym']
      exact hterm.trans_le (le_iSup (fun l : α ↦ I l + b' (l - (i + m))) k)
    have h2 : I k + b m + b' (m - (k - i)) = I k + b' (m - (k - i)) + b ((i + m) - i) := by
      rw [hmi, add_right_comm]
    rw [h2]
    exact (add_le_add h1 le_rfl).trans
      (le_iSup (fun j : α ↦ (⨆ l : α, (I l + b' (l - j))) + b (j - i)) (i + m))

/-- Chain rule for full-space erosion on an additive commutative group under symmetric structuring
functions `b` and `b'`: `ε̃_b(ε̃_{b'}(I)) = ε̃_{δ̃_b(b')}(I)`. -/
theorem greyErosion_greyErosion {α : Type*} [AddCommGroup α] {b b' : α → EReal}
    (hb : IsSymmetricFun b) (hb' : IsSymmetricFun b') (I : α → EReal) :
    greyErosion b (greyErosion b' I) = greyErosion (greyDilation b b') I := by
  have hsym_dil : IsSymmetricFun (greyDilation b b') := by
    rw [isSymmetricFun_iff]; intro i; simp only [greyDilation_apply]
    exact (Equiv.iSup_congr (Equiv.neg α) fun j ↦ by
      simp only [Equiv.neg_apply, isSymmetricFun_iff.mp hb' j]
      have hidx : -j - -i = -(j - i) := by abel
      rw [hidx, isSymmetricFun_iff.mp hb (j - i)]).symm
  have hassoc : ∀ J, greyDilation b' (greyDilation b J) = greyDilation (greyDilation b b') J :=
    fun J ↦ by rw [greyDilation_greyDilation hb' hb J, greyDilation_comm hb' hb]
  apply le_antisymm
  · rw [← (galoisConnection_greyDilation_greyErosion hsym_dil).le_iff_le, ← hassoc,
      (galoisConnection_greyDilation_greyErosion hb').le_iff_le,
      (galoisConnection_greyDilation_greyErosion hb).le_iff_le]
  · rw [← (galoisConnection_greyDilation_greyErosion hb).le_iff_le,
      ← (galoisConnection_greyDilation_greyErosion hb').le_iff_le, hassoc,
      (galoisConnection_greyDilation_greyErosion hsym_dil).le_iff_le]

/-- Anti-extensivity of domain-relative erosion for `i ∈ E` when `0 ≤ b 0`. -/
theorem greyErosionOn_le_self {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) {i : α} (hi : i ∈ E) :
    greyErosionOn E b I i ≤ I i := by
  refine (iInf₂_le i hi).trans ?_
  rw [sub_self]; exact (upperSub_anti_right (I i) hb0).trans_eq (upperSub_zero (I i))

/-- Extensivity of domain-relative dilation for `i ∈ E` when `0 ≤ b 0`. -/
theorem self_le_greyDilationOn {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) {i : α} (hi : i ∈ E) :
    I i ≤ greyDilationOn E b I i := by
  have h0 : I i ≤ I i + b (i - i) := by
    rw [sub_self]; simpa using add_le_add (le_refl (I i)) hb0
  exact h0.trans (le_iSup₂ (f := fun j (_ : j ∈ E) ↦ I j + b (j - i)) i hi)

/-- Full-space anti-extensivity of erosion when `0 ≤ b 0`. -/
theorem greyErosion_le_self {α : Type*} [AddGroup α] {b : α → EReal}
    (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) : greyErosion b I ≤ I := fun i ↦ by
  rw [← greyErosionOn_univ]; exact greyErosionOn_le_self Set.univ hb0 I trivial

/-- Full-space extensivity of dilation when `0 ≤ b 0`. -/
theorem self_le_greyDilation {α : Type*} [AddGroup α] {b : α → EReal}
    (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) : I ≤ greyDilation b I := fun i ↦ by
  rw [← greyDilationOn_univ]; exact self_le_greyDilationOn Set.univ hb0 I trivial

/-- Five-term morphological ordering chain on `E` under `IsSymmetricFun b` and `0 ≤ b 0`:
`ε̃_b(I) ≤ γ̃_b(I) ≤ I ≤ φ̃_b(I) ≤ δ̃_b(I)`. -/
theorem greyOperatorsOn_order_chain {α : Type*} [AddGroup α] (E : Set α) {b : α → EReal}
    (hb : IsSymmetricFun b) (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) {i : α} (hi : i ∈ E) :
    greyErosionOn E b I i ≤ greyOpeningOn E b I i ∧
      greyOpeningOn E b I i ≤ I i ∧
      I i ≤ greyClosingOn E b I i ∧
      greyClosingOn E b I i ≤ greyDilationOn E b I i :=
  ⟨self_le_greyDilationOn E hb0 (greyErosionOn E b I) hi,
   greyOpeningOn_le_self E hb I i hi,
   self_le_greyClosingOn E hb I i hi,
   greyErosionOn_le_self E hb0 (greyDilationOn E b I) hi⟩

/-- Full-space five-term morphological ordering chain under `IsSymmetricFun b` and `0 ≤ b 0`. -/
theorem greyOperators_order_chain {α : Type*} [AddGroup α] {b : α → EReal}
    (hb : IsSymmetricFun b) (hb0 : (0 : EReal) ≤ b 0) (I : α → EReal) (i : α) :
    greyErosion b I i ≤ greyOpening b I i ∧
      greyOpening b I i ≤ I i ∧
      I i ≤ greyClosing b I i ∧
      greyClosing b I i ≤ greyDilation b I i := by
  simpa using greyOperatorsOn_order_chain Set.univ hb hb0 I (i := i) trivial

/-! ### Flat Real Morphological Laws on Bounded Images -/

/-- Exact `EReal` bridge for `flatRealOpeningOn` at `i ∈ E` when `0 ∈ B` and `I` is bounded on
`E`. -/
theorem coe_flatRealOpeningOn {α : Type*} [AddGroup α] {E B : Set α} {I : α → ℝ} {m M : ℝ}
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    (flatRealOpeningOn E B I i : EReal) = flatGreyOpeningOn E B (fun j ↦ (I j : EReal)) i := by
  have hero_bds : ∀ k ∈ E, m ≤ flatRealErosionOn E B I k ∧ flatRealErosionOn E B I k ≤ M :=
    fun k hk ↦ flatRealErosionOn_bounds hk h0 hI
  rw [flatRealOpeningOn, coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hi h0) hero_bds,
    flatGreyOpeningOn, greyOpeningOn, flatGreyDilationOn_eq_biSup,
    ← flatGreyDilationOn, flatGreyDilationOn_eq_biSup]
  exact iSup_congr fun k ↦ iSup_congr fun hk ↦
    coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hk.1 h0) hI

/-- Exact `EReal` bridge for `flatRealClosingOn` at `i ∈ E` when `0 ∈ B` and `I` is bounded on
`E`. -/
theorem coe_flatRealClosingOn {α : Type*} [AddGroup α] {E B : Set α} {I : α → ℝ} {m M : ℝ}
    {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    (flatRealClosingOn E B I i : EReal) = flatGreyClosingOn E B (fun j ↦ (I j : EReal)) i := by
  have hdil_bds : ∀ k ∈ E, m ≤ flatRealDilationOn E B I k ∧ flatRealDilationOn E B I k ≤ M :=
    fun k hk ↦ flatRealDilationOn_bounds hk h0 hI
  rw [flatRealClosingOn, coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hi h0) hdil_bds,
    flatGreyClosingOn, greyClosingOn, flatGreyErosionOn_eq_biInf,
    ← flatGreyErosionOn, flatGreyErosionOn_eq_biInf]
  exact iInf_congr fun k ↦ iInf_congr fun hk ↦
    coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hk.1 h0) hI

/-- Complementation duality for real-valued flat dilation and erosion on bounded images. -/
theorem flatRealDilationOn_eq_sub_flatRealErosionOn {α : Type*} [AddGroup α] {E B : Set α}
    {I : α → ℝ} {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    M - flatRealErosionOn E B (fun j ↦ M - I j) i = flatRealDilationOn E B I i := by
  have hcomp_bds : ∀ j ∈ E, (M - M) ≤ M - I j ∧ M - I j ≤ M - m := fun j hj ↦
    ⟨by linarith [(hI j hj).2], by linarith [(hI j hj).1]⟩
  rw [← EReal.coe_eq_coe_iff, EReal.coe_sub,
    coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hi h0) hcomp_bds,
    coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hi h0) hI]
  have hdual := congrFun
    (greyDilationOn_eq_greyComplement_greyErosionOn E (flatStructuringFun B) M
      (fun j ↦ (I j : EReal))) i
  simpa [flatGreyDilationOn, flatGreyErosionOn, greyComplement, EReal.coe_sub] using hdual.symm

/-- Idempotence of `flatRealOpeningOn` on `E` for bounded real images when `0 ∈ B` and `B` is
symmetric. -/
theorem flatRealOpeningOn_idempotent {α : Type*} [AddGroup α] {E B : Set α} {I : α → ℝ}
    {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    flatRealOpeningOn E B (flatRealOpeningOn E B I) i = flatRealOpeningOn E B I i := by
  have hero_bds : ∀ k ∈ E, m ≤ flatRealErosionOn E B I k ∧ flatRealErosionOn E B I k ≤ M :=
    fun k hk ↦ flatRealErosionOn_bounds hk h0 hI
  have hopen_bds : ∀ k ∈ E, m ≤ flatRealOpeningOn E B I k ∧ flatRealOpeningOn E B I k ≤ M :=
    fun k hk ↦ flatRealDilationOn_bounds hk h0 hero_bds
  rw [← EReal.coe_eq_coe_iff, coe_flatRealOpeningOn hi h0 hopen_bds,
    coe_flatRealOpeningOn hi h0 hI]
  have heq_on : ∀ j ∈ E, (flatRealOpeningOn E B I j : EReal) =
      flatGreyOpeningOn E B (fun k ↦ (I k : EReal)) j :=
    fun j hj ↦ coe_flatRealOpeningOn hj h0 hI
  have hcong : flatGreyOpeningOn E B (fun j ↦ (flatRealOpeningOn E B I j : EReal)) i =
      flatGreyOpeningOn E B (flatGreyOpeningOn E B (fun j ↦ (I j : EReal))) i :=
    le_antisymm
      (greyOpeningOn_mono E (flatStructuringFun B) (fun j hj ↦ (heq_on j hj).le) i)
      (greyOpeningOn_mono E (flatStructuringFun B) (fun j hj ↦ (heq_on j hj).ge) i)
  rw [hcong]
  exact greyOpeningOn_idempotent E (isSymmetricFun_flatStructuringFun_iff.mpr hB)
    (fun j ↦ (I j : EReal)) hi

/-- Idempotence of `flatRealClosingOn` on `E` for bounded real images when `0 ∈ B` and `B` is
symmetric. -/
theorem flatRealClosingOn_idempotent {α : Type*} [AddGroup α] {E B : Set α} {I : α → ℝ}
    {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    flatRealClosingOn E B (flatRealClosingOn E B I) i = flatRealClosingOn E B I i := by
  have hdil_bds : ∀ k ∈ E, m ≤ flatRealDilationOn E B I k ∧ flatRealDilationOn E B I k ≤ M :=
    fun k hk ↦ flatRealDilationOn_bounds hk h0 hI
  have hclose_bds : ∀ k ∈ E, m ≤ flatRealClosingOn E B I k ∧ flatRealClosingOn E B I k ≤ M :=
    fun k hk ↦ flatRealErosionOn_bounds hk h0 hdil_bds
  rw [← EReal.coe_eq_coe_iff, coe_flatRealClosingOn hi h0 hclose_bds,
    coe_flatRealClosingOn hi h0 hI]
  have heq_on : ∀ j ∈ E, (flatRealClosingOn E B I j : EReal) =
      flatGreyClosingOn E B (fun k ↦ (I k : EReal)) j :=
    fun j hj ↦ coe_flatRealClosingOn hj h0 hI
  have hcong : flatGreyClosingOn E B (fun j ↦ (flatRealClosingOn E B I j : EReal)) i =
      flatGreyClosingOn E B (flatGreyClosingOn E B (fun j ↦ (I j : EReal))) i :=
    le_antisymm
      (greyClosingOn_mono E (flatStructuringFun B) (fun j hj ↦ (heq_on j hj).le) i)
      (greyClosingOn_mono E (flatStructuringFun B) (fun j hj ↦ (heq_on j hj).ge) i)
  rw [hcong]
  exact greyClosingOn_idempotent E (isSymmetricFun_flatStructuringFun_iff.mpr hB)
    (fun j ↦ (I j : EReal)) hi

/-- Monotonicity of `flatRealErosionOn` on bounded real images when `0 ∈ B`. -/
theorem flatRealErosionOn_mono {α : Type*} [AddGroup α] {E B : Set α} {I I' : α → ℝ}
    {m M m' M' : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) (hI' : ∀ j ∈ E, m' ≤ I' j ∧ I' j ≤ M')
    (hle : ∀ j ∈ E, I j ≤ I' j) :
    flatRealErosionOn E B I i ≤ flatRealErosionOn E B I' i := by
  rw [← EReal.coe_le_coe_iff,
    coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hi h0) hI,
    coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hi h0) hI']
  exact greyErosionOn_mono E (flatStructuringFun B)
    (fun j hj ↦ EReal.coe_le_coe_iff.mpr (hle j hj)) i

/-- Monotonicity of `flatRealDilationOn` on bounded real images when `0 ∈ B`. -/
theorem flatRealDilationOn_mono {α : Type*} [AddGroup α] {E B : Set α} {I I' : α → ℝ}
    {m M m' M' : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) (hI' : ∀ j ∈ E, m' ≤ I' j ∧ I' j ≤ M')
    (hle : ∀ j ∈ E, I j ≤ I' j) :
    flatRealDilationOn E B I i ≤ flatRealDilationOn E B I' i := by
  rw [← EReal.coe_le_coe_iff,
    coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hi h0) hI,
    coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hi h0) hI']
  exact greyDilationOn_mono E (flatStructuringFun B)
    (fun j hj ↦ EReal.coe_le_coe_iff.mpr (hle j hj)) i

/-- Five-term ordering chain for real-valued flat morphological operators on bounded images when
`0 ∈ B` and `B` is symmetric. -/
theorem flatRealOperatorsOn_order_chain {α : Type*} [AddGroup α] {E B : Set α} {I : α → ℝ}
    {m M : ℝ} {i : α} (hi : i ∈ E) (h0 : (0 : α) ∈ B) (hB : IsSymmetricSet B)
    (hI : ∀ j ∈ E, m ≤ I j ∧ I j ≤ M) :
    flatRealErosionOn E B I i ≤ flatRealOpeningOn E B I i ∧
      flatRealOpeningOn E B I i ≤ I i ∧
      I i ≤ flatRealClosingOn E B I i ∧
      flatRealClosingOn E B I i ≤ flatRealDilationOn E B I i := by
  obtain ⟨h1, h2, h3, h4⟩ := greyOperatorsOn_order_chain E
    (isSymmetricFun_flatStructuringFun_iff.mpr hB)
    (flatStructuringFun_zero_nonneg_of_mem h0) (fun j ↦ (I j : EReal)) hi
  have he := coe_flatRealErosionOn_of_nonempty (window_nonempty_of_mem hi h0) hI
  have hd := coe_flatRealDilationOn_of_nonempty (window_nonempty_of_mem hi h0) hI
  have ho := coe_flatRealOpeningOn hi h0 hI
  have hc := coe_flatRealClosingOn hi h0 hI
  change flatGreyErosionOn E B _ i ≤ flatGreyOpeningOn E B _ i at h1
  change flatGreyOpeningOn E B _ i ≤ (I i : EReal) at h2
  change (I i : EReal) ≤ flatGreyClosingOn E B _ i at h3
  change flatGreyClosingOn E B _ i ≤ flatGreyDilationOn E B _ i at h4
  rw [← he, ← ho, EReal.coe_le_coe_iff] at h1; rw [← ho, EReal.coe_le_coe_iff] at h2
  rw [← hc, EReal.coe_le_coe_iff] at h3; rw [← hc, ← hd, EReal.coe_le_coe_iff] at h4
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2311_10639
