module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno da Ré, Damian Szmuc, Emmanuel Chemla,
   Paul Égré, "On three-valued presentations of classical logic", arXiv:2312.16035,
   https://arxiv.org/abs/2312.16035, DOI: https://doi.org/10.1017/S1755020323000114. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.ThreeValued

/-!
# Hyper-Classicality, Truth-Table Cells, and Monotonic Matrix Characterization

Formalization of three-valued hyper-classicality, exact cellwise truth-table classifications of
Boolean-normal monotonic and $\alpha$-collapsible valuation schemes, and matrix characterizations
of monotonic unary and binary operators over `KleeneThreeChain`.

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- Hyper-classical operations: `IsHyperClassicalNary`, `IsHyperClassicalUnary`,
  `IsHyperClassicalBinary` (with `Decidable`, `_iff`, and
  `isHyperClassical*_of_isBooleanNormal*`).
- Matrix adjacency and monotonicity: `TruthAdjacent`, `BinaryTableAdjacent`,
  `IsOppositeClassicalPair`, `UnaryNoAdjacentOneZero`, `BinaryNoAdjacentOneZero`,
  `unaryNoAdjacentOneZero_of_isInfoMonotonicUnary`,
  `binaryNoAdjacentOneZero_of_isInfoMonotonicBinary`,
  `exists_unaryNoAdjacentOneZero_not_isInfoMonotonicUnary`, `fittingLE_iff_not_gt_and_comparable`,
  `isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary`,
  `exists_noAdjacentOneZero_mid_bottom_not_isInfoMonotonicBinary`, and non-vacuity witnesses
  `inf_isBooleanNormalBinary_and_matrix`, `sup_isBooleanNormalBinary_and_matrix`,
  `lispConj_isBooleanNormalBinary_and_matrix`.
- Hyper-classical schemes and 21-cell equivalences: `IsHyperClassical`, `isHyperClassical_iff`,
  `isHyperClassical_of_isBooleanNormal`, `exists_isHyperClassical_not_isBooleanNormal`,
  `isBooleanNormal_and_isMonotonic_iff_cells`, `isTruthCollapsible_iff_cells`,
  `isFalsityCollapsible_iff_cells`, `isBooleanNormal_and_isTruthCollapsible_iff_cells`,
  `isBooleanNormal_and_isFalsityCollapsible_iff_cells`.

## Source correspondence

All declarations correspond to `revised_version.tex`:

- Hyper-classicality footnote (line 320): `IsHyperClassical*`, `IsHyperClassical`,
  `isHyperClassical_of_isBooleanNormal`, `exists_isHyperClassical_not_isBooleanNormal`.
- Truth-table cell figures (`\label{boolean-normal-monotonic}`, lines 368–409;
  `\label{truth-collapsible}`, lines 422–448; `\label{falsity-collapsible}`, lines 451–476;
  `\label{boolean-normal-truth-collapsible}`, lines 479–505;
  `\label{boolean-normal-falsity-collapsible}`, lines 508–534): `*_iff_cells`.
- Monotonic matrix appendix (`\label{app:mon}`, lines 1315–1338):
  `TruthAdjacent`, `BinaryTableAdjacent`, `IsOppositeClassicalPair`, `UnaryNoAdjacentOneZero`,
  `BinaryNoAdjacentOneZero`, `unaryNoAdjacentOneZero_of_isInfoMonotonicUnary`,
  `binaryNoAdjacentOneZero_of_isInfoMonotonicBinary`,
  `exists_unaryNoAdjacentOneZero_not_isInfoMonotonicUnary`, `fittingLE_iff_not_gt_and_comparable`,
  `isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary`,
  `exists_noAdjacentOneZero_mid_bottom_not_isInfoMonotonicBinary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16035

open KleeneThreeChain PaperLib PaperLib.KleeneThreeChain PaperLib.ThreeValuedLogic
  PaperLib.ThreeValuedLogic.ThreeValuedScheme

/-! ### Part 1: Hyper-Classical Operations -/

/-- Hyper-classicality of an $n$-ary operation: classical inputs map into `IsBooleanVal`. -/
def IsHyperClassicalNary {n : ℕ} (f : (Fin n → KleeneThreeChain) → KleeneThreeChain) : Prop :=
  ∀ x : Fin n → Bool, (f (fun i ↦ fromBool (x i))).IsBooleanVal

/-- Decidability of `IsHyperClassicalNary`. -/
instance instDecidableIsHyperClassicalNary {n : ℕ}
    (f : (Fin n → KleeneThreeChain) → KleeneThreeChain) : Decidable (IsHyperClassicalNary f) :=
  Fintype.decidableForallFintype

/-- Definitional characterization of `IsHyperClassicalNary`. -/
@[simp, grind =]
theorem isHyperClassicalNary_iff {n : ℕ} (f : (Fin n → KleeneThreeChain) → KleeneThreeChain) :
    IsHyperClassicalNary f ↔ ∀ x : Fin n → Bool, (f (fun i ↦ fromBool (x i))).IsBooleanVal :=
  Iff.rfl

/-- Every Boolean-normal $n$-ary operation on `KleeneThreeChain` is hyper-classical. -/
theorem isHyperClassicalNary_of_isBooleanNormalNary {n : ℕ}
    {f : (Fin n → KleeneThreeChain) → KleeneThreeChain} {g : (Fin n → Bool) → Bool}
    (hf : IsBooleanNormalNary f g) : IsHyperClassicalNary f :=
  fun x ↦ (isBooleanNormalNary_iff f g).mp hf x ▸ isBooleanVal_fromBool (g x)

/-- Hyper-classicality of a unary operation: classical inputs map into `IsBooleanVal`. -/
def IsHyperClassicalUnary (f : KleeneThreeChain → KleeneThreeChain) : Prop :=
  ∀ b : Bool, (f (fromBool b)).IsBooleanVal

/-- Decidability of `IsHyperClassicalUnary`. -/
instance instDecidableIsHyperClassicalUnary (f : KleeneThreeChain → KleeneThreeChain) :
    Decidable (IsHyperClassicalUnary f) :=
  Fintype.decidableForallFintype

/-- Definitional characterization of `IsHyperClassicalUnary`. -/
@[simp, grind =]
theorem isHyperClassicalUnary_iff (f : KleeneThreeChain → KleeneThreeChain) :
    IsHyperClassicalUnary f ↔ ∀ b : Bool, (f (fromBool b)).IsBooleanVal :=
  Iff.rfl

/-- Every Boolean-normal unary operation on `KleeneThreeChain` is hyper-classical. -/
theorem isHyperClassicalUnary_of_isBooleanNormalUnary {f : KleeneThreeChain → KleeneThreeChain}
    {g : Bool → Bool} (hf : IsBooleanNormalUnary f g) : IsHyperClassicalUnary f :=
  fun b ↦ (isBooleanNormalUnary_iff f g).mp hf b ▸ isBooleanVal_fromBool (g b)

/-- Hyper-classicality of a binary operation: classical input pairs map into `IsBooleanVal`. -/
def IsHyperClassicalBinary (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) : Prop :=
  ∀ a b : Bool, (f (fromBool a) (fromBool b)).IsBooleanVal

/-- Decidability of `IsHyperClassicalBinary`. -/
instance instDecidableIsHyperClassicalBinary
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    Decidable (IsHyperClassicalBinary f) :=
  Fintype.decidableForallFintype

/-- Definitional characterization of `IsHyperClassicalBinary`. -/
@[simp, grind =]
theorem isHyperClassicalBinary_iff (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    IsHyperClassicalBinary f ↔ ∀ a b : Bool, (f (fromBool a) (fromBool b)).IsBooleanVal :=
  Iff.rfl

/-- Every Boolean-normal binary operation on `KleeneThreeChain` is hyper-classical. -/
theorem isHyperClassicalBinary_of_isBooleanNormalBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain} {g : Bool → Bool → Bool}
    (hf : IsBooleanNormalBinary f g) : IsHyperClassicalBinary f :=
  fun a b ↦ (isBooleanNormalBinary_iff f g).mp hf a b ▸ isBooleanVal_fromBool (g a b)

/-! ### Part 2: Matrix Adjacency and Information-Monotonic Operators -/

/-- Truth-order adjacency in the three-element table ordering `.top, .mid, .bot`. -/
def TruthAdjacent (a b : KleeneThreeChain) : Prop :=
  (a = .top ∧ b = .mid) ∨ (a = .mid ∧ b = .top) ∨ (a = .mid ∧ b = .bot) ∨ (a = .bot ∧ b = .mid)

/-- Decidability of `TruthAdjacent`. -/
instance instDecidableRelTruthAdjacent : DecidableRel TruthAdjacent := fun a b ↦
  inferInstanceAs (Decidable
    ((a = .top ∧ b = .mid) ∨ (a = .mid ∧ b = .top) ∨ (a = .mid ∧ b = .bot) ∨
      (a = .bot ∧ b = .mid)))

/-- Definitional characterization of `TruthAdjacent`. -/
@[simp, grind =]
theorem truthAdjacent_iff (a b : KleeneThreeChain) :
    TruthAdjacent a b ↔
      (a = .top ∧ b = .mid) ∨ (a = .mid ∧ b = .top) ∨
        (a = .mid ∧ b = .bot) ∨ (a = .bot ∧ b = .mid) :=
  Iff.rfl

/-- Symmetry of `TruthAdjacent`. -/
theorem truthAdjacent_symm {a b : KleeneThreeChain} (h : TruthAdjacent a b) :
    TruthAdjacent b a := by
  cases a <;> cases b <;> simp_all

/-- Horizontal or vertical adjacency of two cells in a $3 \times 3$ truth-table matrix. -/
def BinaryTableAdjacent (p q : KleeneThreeChain × KleeneThreeChain) : Prop :=
  (TruthAdjacent p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ TruthAdjacent p.2 q.2)

/-- Decidability of `BinaryTableAdjacent`. -/
instance instDecidableRelBinaryTableAdjacent : DecidableRel BinaryTableAdjacent := fun p q ↦
  inferInstanceAs (Decidable
    ((TruthAdjacent p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ TruthAdjacent p.2 q.2)))

/-- Definitional characterization of `BinaryTableAdjacent`. -/
@[simp, grind =]
theorem binaryTableAdjacent_iff (p q : KleeneThreeChain × KleeneThreeChain) :
    BinaryTableAdjacent p q ↔
      (TruthAdjacent p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ TruthAdjacent p.2 q.2) :=
  Iff.rfl

/-- Predicate asserting that two truth values are opposite classical values `.top` and `.bot`. -/
def IsOppositeClassicalPair (x y : KleeneThreeChain) : Prop :=
  (x = .top ∧ y = .bot) ∨ (x = .bot ∧ y = .top)

/-- Decidability of `IsOppositeClassicalPair`. -/
instance instDecidableRelIsOppositeClassicalPair : DecidableRel IsOppositeClassicalPair :=
  fun x y ↦ inferInstanceAs (Decidable ((x = .top ∧ y = .bot) ∨ (x = .bot ∧ y = .top)))

/-- Definitional characterization of `IsOppositeClassicalPair`. -/
@[simp, grind =]
theorem isOppositeClassicalPair_iff (x y : KleeneThreeChain) :
    IsOppositeClassicalPair x y ↔ (x = .top ∧ y = .bot) ∨ (x = .bot ∧ y = .top) :=
  Iff.rfl

/-- No two adjacent entries of a unary truth table contain `.top` and `.bot`. -/
def UnaryNoAdjacentOneZero (f : KleeneThreeChain → KleeneThreeChain) : Prop :=
  ∀ a b : KleeneThreeChain, TruthAdjacent a b → ¬IsOppositeClassicalPair (f a) (f b)

/-- Decidability of `UnaryNoAdjacentOneZero`. -/
instance instDecidableUnaryNoAdjacentOneZero (f : KleeneThreeChain → KleeneThreeChain) :
    Decidable (UnaryNoAdjacentOneZero f) :=
  Fintype.decidableForallFintype

/-- Definitional characterization of `UnaryNoAdjacentOneZero`. -/
@[simp, grind =]
theorem unaryNoAdjacentOneZero_iff (f : KleeneThreeChain → KleeneThreeChain) :
    UnaryNoAdjacentOneZero f ↔
      ∀ a b : KleeneThreeChain, TruthAdjacent a b → ¬IsOppositeClassicalPair (f a) (f b) :=
  Iff.rfl

/-- No two horizontally or vertically adjacent cells of a binary table hold `.top` and `.bot`. -/
def BinaryNoAdjacentOneZero (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) : Prop :=
  ∀ p q : KleeneThreeChain × KleeneThreeChain,
    BinaryTableAdjacent p q → ¬IsOppositeClassicalPair (f p.1 p.2) (f q.1 q.2)

/-- Decidability of `BinaryNoAdjacentOneZero`. -/
instance instDecidableBinaryNoAdjacentOneZero
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    Decidable (BinaryNoAdjacentOneZero f) :=
  Fintype.decidableForallFintype

/-- Definitional characterization of `BinaryNoAdjacentOneZero`. -/
@[simp, grind =]
theorem binaryNoAdjacentOneZero_iff
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    BinaryNoAdjacentOneZero f ↔
      ∀ p q : KleeneThreeChain × KleeneThreeChain,
        BinaryTableAdjacent p q → ¬IsOppositeClassicalPair (f p.1 p.2) (f q.1 q.2) :=
  Iff.rfl

private lemma fittingLE_comparable_of_truthAdjacent {a b : KleeneThreeChain}
    (h : TruthAdjacent a b) : fittingLE a b ∨ fittingLE b a := by
  cases a <;> cases b <;> simp_all [fittingLE_iff]

private lemma not_isOppositeClassicalPair_of_fittingLE {u v : KleeneThreeChain}
    (h : fittingLE u v ∨ fittingLE v u) : ¬IsOppositeClassicalPair u v := by
  cases u <;> cases v <;> simp_all [fittingLE_iff]

/-- Any information-monotonic unary operator has no adjacent `.top` and `.bot` entries. -/
theorem unaryNoAdjacentOneZero_of_isInfoMonotonicUnary {f : KleeneThreeChain → KleeneThreeChain}
    (hf : IsInfoMonotonicUnary f) : UnaryNoAdjacentOneZero f := by
  rw [unaryNoAdjacentOneZero_iff]; intro a b hab
  have hcomp := fittingLE_comparable_of_truthAdjacent hab
  have hmon := (isInfoMonotonicUnary_iff f).mp hf
  exact not_isOppositeClassicalPair_of_fittingLE
    (hcomp.elim (fun h ↦ Or.inl (hmon _ _ h)) (fun h ↦ Or.inr (hmon _ _ h)))

/-- Any information-monotonic binary operator has no horizontally or vertically adjacent `.top` and
`.bot` cells. -/
theorem binaryNoAdjacentOneZero_of_isInfoMonotonicBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain}
    (hf : IsInfoMonotonicBinary f) : BinaryNoAdjacentOneZero f := by
  rw [binaryNoAdjacentOneZero_iff]; intro p q hpq
  have hmon := (isInfoMonotonicBinary_iff f).mp hf
  rcases (binaryTableAdjacent_iff p q).mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_isOppositeClassicalPair_of_fittingLE ((fittingLE_comparable_of_truthAdjacent h1).elim
      (fun h ↦ Or.inl (hmon _ _ _ _ h (h2 ▸ fittingLE_refl p.2)))
      (fun h ↦ Or.inr (hmon _ _ _ _ h (h2 ▸ fittingLE_refl q.2))))
  · exact not_isOppositeClassicalPair_of_fittingLE ((fittingLE_comparable_of_truthAdjacent h2).elim
      (fun h ↦ Or.inl (hmon _ _ _ _ (h1 ▸ fittingLE_refl p.1) h))
      (fun h ↦ Or.inr (hmon _ _ _ _ (h1 ▸ fittingLE_refl q.1) h)))

/-- Having no adjacent `.top` and `.bot` entries is strictly weaker than information monotonicity
for unary operators. -/
theorem exists_unaryNoAdjacentOneZero_not_isInfoMonotonicUnary :
    ∃ f : KleeneThreeChain → KleeneThreeChain,
      UnaryNoAdjacentOneZero f ∧ ¬IsInfoMonotonicUnary f :=
  ⟨fun x ↦ match x with | .mid => .top | _ => .mid, by decide, by decide⟩

/-- Equivalence between `fittingLE a b` and being neither strictly below in the reverse direction
nor incomparable with respect to `infoPartialOrder`. -/
theorem fittingLE_iff_not_gt_and_comparable (a b : KleeneThreeChain) :
    fittingLE a b ↔ ¬(infoPartialOrder.lt b a) ∧ (fittingLE a b ∨ fittingLE b a) := by
  have hlt := infoPartialOrder.lt_iff_le_not_ge b a
  rw [infoPartialOrder_le_iff, infoPartialOrder_le_iff] at hlt; rw [hlt]
  exact ⟨fun h ↦ ⟨fun ⟨_, hna⟩ ↦ hna h, Or.inl h⟩,
    fun ⟨hn, hc⟩ ↦ hc.elim id fun hba ↦ by_contra fun hnab ↦ hn ⟨hba, hnab⟩⟩

private lemma fittingLE_of_not_isOppositeClassicalPair_of_isBooleanVal {u v : KleeneThreeChain}
    (hv : v.IsBooleanVal) (h : ¬IsOppositeClassicalPair u v) : fittingLE u v := by
  rcases (isBooleanVal_iff v).mp hv with rfl | rfl <;> cases u <;> simp_all [fittingLE_iff]

private lemma isBooleanVal_of_isBooleanNormalBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain} {g : Bool → Bool → Bool}
    (hbn : IsBooleanNormalBinary f g) {x y : KleeneThreeChain} (hx : x ≠ .mid) (hy : y ≠ .mid) :
    (f x y).IsBooleanVal := by
  have hhc := (isHyperClassicalBinary_iff f).mp
    (isHyperClassicalBinary_of_isBooleanNormalBinary hbn)
  cases x <;> cases y <;> first
    | exact absurd rfl hx | exact absurd rfl hy
    | exact fromBool_true ▸ hhc true true | exact fromBool_true ▸ fromBool_false ▸ hhc true false
    | exact fromBool_false ▸ fromBool_true ▸ hhc false true | exact fromBool_false ▸ hhc false false

private lemma fittingLE_left_slice_of_isBooleanNormalBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain} {g : Bool → Bool → Bool}
    (hbn : IsBooleanNormalBinary f g) (hadj : BinaryNoAdjacentOneZero f)
    (hmid : ∀ x y : KleeneThreeChain, fittingLE (f .mid .mid) (f x y))
    (x y : KleeneThreeChain) : fittingLE (f .mid y) (f x y) := by
  cases x with
  | mid => exact fittingLE_refl _
  | top | bot =>
    cases y with
    | mid => exact hmid _ .mid
    | top | bot =>
      refine fittingLE_of_not_isOppositeClassicalPair_of_isBooleanVal
        (isBooleanVal_of_isBooleanNormalBinary hbn (by decide) (by decide)) ?_
      exact (binaryNoAdjacentOneZero_iff f).mp hadj (.mid, _) (_, _) (Or.inl ⟨by simp, rfl⟩)

private lemma fittingLE_right_slice_of_isBooleanNormalBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain} {g : Bool → Bool → Bool}
    (hbn : IsBooleanNormalBinary f g) (hadj : BinaryNoAdjacentOneZero f)
    (hmid : ∀ x y : KleeneThreeChain, fittingLE (f .mid .mid) (f x y))
    (x y : KleeneThreeChain) : fittingLE (f x .mid) (f x y) := by
  cases y with
  | mid => exact fittingLE_refl _
  | top | bot =>
    cases x with
    | mid => exact hmid .mid _
    | top | bot =>
      refine fittingLE_of_not_isOppositeClassicalPair_of_isBooleanVal
        (isBooleanVal_of_isBooleanNormalBinary hbn (by decide) (by decide)) ?_
      exact (binaryNoAdjacentOneZero_iff f).mp hadj (_, .mid) (_, _) (Or.inr ⟨rfl, by simp⟩)

/-- A Boolean-normal binary operator (relative to any classical binary operator `g`) is
information-monotonic if and only if no two adjacent matrix cells are `.top` and `.bot` and
`f .mid .mid` lies info-below every cell. -/
theorem isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain} {g : Bool → Bool → Bool}
    (hbn : IsBooleanNormalBinary f g) :
    IsInfoMonotonicBinary f ↔
      BinaryNoAdjacentOneZero f ∧ ∀ x y : KleeneThreeChain, fittingLE (f .mid .mid) (f x y) := by
  refine ⟨fun hm ↦ ⟨binaryNoAdjacentOneZero_of_isInfoMonotonicBinary hm, fun x y ↦
      (isInfoMonotonicBinary_iff f).mp hm .mid x .mid y (mid_fittingLE x) (mid_fittingLE y)⟩,
    fun ⟨hadj, hmid⟩ ↦ (isInfoMonotonicBinary_iff f).mpr fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  rcases (fittingLE_iff x₁ x₂).mp hx with rfl | rfl <;>
    rcases (fittingLE_iff y₁ y₂).mp hy with rfl | rfl
  · exact hmid _ _
  · exact fittingLE_left_slice_of_isBooleanNormalBinary hbn hadj hmid _ _
  · exact fittingLE_right_slice_of_isBooleanNormalBinary hbn hadj hmid _ _
  · exact fittingLE_refl _

/-- Without Boolean normality, the two matrix conditions of
`isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary` do not imply information
monotonicity. -/
theorem exists_noAdjacentOneZero_mid_bottom_not_isInfoMonotonicBinary :
    ∃ f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain,
      BinaryNoAdjacentOneZero f ∧ (∀ x y : KleeneThreeChain, fittingLE (f .mid .mid) (f x y)) ∧
        ¬IsInfoMonotonicBinary f :=
  ⟨fun x y ↦ if x = .mid ∧ y = .top then .top else .mid, by decide, by decide, by decide⟩

/-- Non-vacuity witness: Strong Kleene conjunction `(· ⊓ ·)` satisfies Boolean normality,
information monotonicity, and both matrix conditions. -/
theorem inf_isBooleanNormalBinary_and_matrix :
    IsBooleanNormalBinary (· ⊓ ·) (· && ·) ∧ IsInfoMonotonicBinary (· ⊓ ·) ∧
      BinaryNoAdjacentOneZero (· ⊓ ·) ∧
      ∀ x y : KleeneThreeChain, fittingLE ((.mid : KleeneThreeChain) ⊓ .mid) (x ⊓ y) := by
  have hbn : IsBooleanNormalBinary (· ⊓ ·) (· && ·) := by decide
  have hm : IsInfoMonotonicBinary (· ⊓ ·) := by decide
  exact ⟨hbn, hm, (isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary hbn).mp hm⟩

/-- Non-vacuity witness: Strong Kleene disjunction `(· ⊔ ·)` satisfies Boolean normality,
information monotonicity, and both matrix conditions. -/
theorem sup_isBooleanNormalBinary_and_matrix :
    IsBooleanNormalBinary (· ⊔ ·) (· || ·) ∧ IsInfoMonotonicBinary (· ⊔ ·) ∧
      BinaryNoAdjacentOneZero (· ⊔ ·) ∧
      ∀ x y : KleeneThreeChain, fittingLE ((.mid : KleeneThreeChain) ⊔ .mid) (x ⊔ y) := by
  have hbn : IsBooleanNormalBinary (· ⊔ ·) (· || ·) := by decide
  have hm : IsInfoMonotonicBinary (· ⊔ ·) := by decide
  exact ⟨hbn, hm, (isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary hbn).mp hm⟩

/-- Asymmetric non-vacuity witness: McCarthy sequential conjunction `lispConj` satisfies Boolean
normality, information monotonicity, and both matrix conditions. -/
theorem lispConj_isBooleanNormalBinary_and_matrix :
    KleeneThreeChain.IsBooleanNormalBinary lispConj (· && ·) ∧
      KleeneThreeChain.IsInfoMonotonicBinary lispConj ∧
      BinaryNoAdjacentOneZero lispConj ∧
      ∀ x y : KleeneThreeChain, KleeneThreeChain.fittingLE (lispConj .mid .mid) (lispConj x y) := by
  have hbn : KleeneThreeChain.IsBooleanNormalBinary lispConj (· && ·) := by decide
  have hm : KleeneThreeChain.IsInfoMonotonicBinary lispConj := by decide
  exact ⟨hbn, hm,
    (isInfoMonotonicBinary_iff_noAdjacentOneZero_of_isBooleanNormalBinary hbn).mp hm⟩

/-! ### Part 3: Hyper-Classical Valuation Schemes and Cellwise Truth-Table Equivalences -/

/-- Hyper-classicality of a valuation scheme: all connectives map classical inputs into
`KleeneThreeChain.IsBooleanVal`. -/
def IsHyperClassical (X : ThreeValuedScheme) : Prop :=
  IsHyperClassicalUnary X.negOp ∧ IsHyperClassicalBinary X.conjOp ∧ IsHyperClassicalBinary X.disjOp

/-- Decidability of `IsHyperClassical`. -/
instance instDecidablePredIsHyperClassical : DecidablePred IsHyperClassical := fun Y ↦
  inferInstanceAs (Decidable
    (IsHyperClassicalUnary Y.negOp ∧ IsHyperClassicalBinary Y.conjOp ∧
      IsHyperClassicalBinary Y.disjOp))

/-- Definitional characterization of `IsHyperClassical`. -/
@[simp, grind =]
theorem isHyperClassical_iff (X : ThreeValuedScheme) :
    IsHyperClassical X ↔
      IsHyperClassicalUnary X.negOp ∧ IsHyperClassicalBinary X.conjOp ∧
        IsHyperClassicalBinary X.disjOp :=
  Iff.rfl

/-- Every Boolean-normal three-valued valuation scheme is hyper-classical. -/
theorem isHyperClassical_of_isBooleanNormal {X : ThreeValuedScheme} (hX : X.IsBooleanNormal) :
    IsHyperClassical X := by
  have h := (isBooleanNormal_iff X).mp hX
  exact ⟨isHyperClassicalUnary_of_isBooleanNormalUnary h.1,
    isHyperClassicalBinary_of_isBooleanNormalBinary h.2.1,
    isHyperClassicalBinary_of_isBooleanNormalBinary h.2.2⟩

/-- Hyper-classicality is strictly weaker than Boolean normality for valuation schemes. -/
theorem exists_isHyperClassical_not_isBooleanNormal :
    ∃ X : ThreeValuedScheme, IsHyperClassical X ∧ ¬X.IsBooleanNormal :=
  ⟨⟨id, (· ⊓ ·), (· ⊔ ·)⟩, by decide, by decide⟩

private lemma forall_bool_iff (P : Bool → Prop) : (∀ b : Bool, P b) ↔ P true ∧ P false :=
  ⟨fun h ↦ ⟨h true, h false⟩, fun ⟨ht, hf⟩ b ↦ by cases b <;> assumption⟩

private lemma forall_kleene_iff (P : KleeneThreeChain → Prop) :
    (∀ x : KleeneThreeChain, P x) ↔ P .top ∧ P .mid ∧ P .bot :=
  ⟨fun h ↦ ⟨h .top, h .mid, h .bot⟩, fun ⟨ht, hm, hb⟩ x ↦ by cases x <;> assumption⟩

private lemma collapser_true_eq_true (y : KleeneThreeChain) :
    collapser true y = true ↔ y = .top ∨ y = .mid := by
  rw [collapser_true_eq_true_iff, isDesignated_iff]

private lemma collapser_true_eq_false (y : KleeneThreeChain) :
    collapser true y = false ↔ y = .bot := by cases y <;> decide

private lemma collapser_false_eq_false (y : KleeneThreeChain) :
    collapser false y = false ↔ y = .mid ∨ y = .bot := by cases y <;> decide

private lemma isBooleanNormalUnary_not_iff (f : KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalUnary f (!·) ↔ f .top = .bot ∧ f .bot = .top := by
  simp only [isBooleanNormalUnary_iff, forall_bool_iff, fromBool_true, fromBool_false,
    Bool.not_true, Bool.not_false]

private lemma isBooleanNormalBinary_and_iff
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalBinary f (· && ·) ↔
      f .top .top = .top ∧ f .top .bot = .bot ∧ f .bot .top = .bot ∧ f .bot .bot = .bot := by
  simp only [isBooleanNormalBinary_iff, forall_bool_iff, fromBool_true, fromBool_false,
    Bool.and_true, Bool.and_false, and_assoc]

private lemma isBooleanNormalBinary_or_iff
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalBinary f (· || ·) ↔
      f .top .top = .top ∧ f .top .bot = .top ∧ f .bot .top = .top ∧ f .bot .bot = .bot := by
  simp only [isBooleanNormalBinary_iff, forall_bool_iff, fromBool_true, fromBool_false,
    Bool.or_true, Bool.or_false, and_assoc]

private lemma isInfoMonotonicBinary_of_slices
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (hmm : f .mid .mid = .mid)
    (hL : ∀ y : KleeneThreeChain,
      fittingLE (f .mid y) (f .top y) ∧ fittingLE (f .mid y) (f .bot y))
    (hR : ∀ x : KleeneThreeChain,
      fittingLE (f x .mid) (f x .top) ∧ fittingLE (f x .mid) (f x .bot)) :
    IsInfoMonotonicBinary f := by
  rw [isInfoMonotonicBinary_iff]
  intro x₁ x₂ y₁ y₂ hx hy
  rcases (fittingLE_iff x₁ x₂).mp hx with rfl | rfl <;>
    rcases (fittingLE_iff y₁ y₂).mp hy with rfl | rfl
  · exact (fittingLE_iff _ _).mpr (Or.inl hmm)
  · cases x₂ with | mid => exact fittingLE_refl _ | top => exact (hL _).1 | bot => exact (hL _).2
  · cases y₂ with | mid => exact fittingLE_refl _ | top => exact (hR _).1 | bot => exact (hR _).2
  · exact fittingLE_refl _

private lemma eq_mid_of_fittingLE_top_and_bot {x : KleeneThreeChain}
    (ht : fittingLE x .top) (hb : fittingLE x .bot) : x = .mid := by
  cases x <;> simp_all [fittingLE_iff]

private lemma isBooleanNormalUnary_and_isInfoMonotonicUnary_not_iff
    (f : KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalUnary f (!·) ∧ IsInfoMonotonicUnary f ↔
      f .top = .bot ∧ f .mid = .mid ∧ f .bot = .top := by
  refine ⟨fun ⟨hbn, hm⟩ ↦ ?_, fun ⟨ht, hm, hb⟩ ↦ ⟨(isBooleanNormalUnary_not_iff f).mpr ⟨ht, hb⟩,
    (isInfoMonotonicUnary_iff f).mpr fun x y hxy ↦ ?_⟩⟩
  · have ⟨h1, h0⟩ := (isBooleanNormalUnary_not_iff f).mp hbn
    have hmon := (isInfoMonotonicUnary_iff f).mp hm
    refine ⟨h1, eq_mid_of_fittingLE_top_and_bot ?_ ?_, h0⟩
    · simpa [h0] using hmon .mid .bot (mid_fittingLE .bot)
    · simpa [h1] using hmon .mid .top (mid_fittingLE .top)
  · rcases (fittingLE_iff x y).mp hxy with rfl | rfl
    · exact (fittingLE_iff _ _).mpr (Or.inl hm)
    · exact fittingLE_refl _

private lemma isBooleanNormalBinary_and_isInfoMonotonicBinary_and_iff
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalBinary f (· && ·) ∧ IsInfoMonotonicBinary f ↔
      f .top .top = .top ∧ f .top .mid = .mid ∧ f .top .bot = .bot ∧
      f .mid .top = .mid ∧ f .mid .mid = .mid ∧ (f .mid .bot = .mid ∨ f .mid .bot = .bot) ∧
      f .bot .top = .bot ∧ (f .bot .mid = .mid ∨ f .bot .mid = .bot) ∧ f .bot .bot = .bot := by
  refine ⟨fun ⟨hbn, hm⟩ ↦ ?_, fun ⟨h11, h1m, h10, hm1, hmm, hm0, h01, h0m, h00⟩ ↦
      ⟨(isBooleanNormalBinary_and_iff f).mpr ⟨h11, h10, h01, h00⟩,
       isInfoMonotonicBinary_of_slices f hmm
         (fun y ↦ by cases y <;> simp_all [fittingLE_iff])
         (fun x ↦ by cases x <;> simp_all [fittingLE_iff])⟩⟩
  have ⟨h11, h10, h01, h00⟩ := (isBooleanNormalBinary_and_iff f).mp hbn
  have hmon := (isInfoMonotonicBinary_iff f).mp hm
  refine ⟨h11, eq_mid_of_fittingLE_top_and_bot ?_ ?_, h10, eq_mid_of_fittingLE_top_and_bot ?_ ?_,
    eq_mid_of_fittingLE_top_and_bot ?_ ?_, ?_, h01, ?_, h00⟩
  · simpa [h11] using hmon .top .top .mid .top (fittingLE_refl .top) (mid_fittingLE .top)
  · simpa [h10] using hmon .top .top .mid .bot (fittingLE_refl .top) (mid_fittingLE .bot)
  · simpa [h11] using hmon .mid .top .top .top (mid_fittingLE .top) (fittingLE_refl .top)
  · simpa [h01] using hmon .mid .bot .top .top (mid_fittingLE .bot) (fittingLE_refl .top)
  · simpa [h11] using hmon .mid .top .mid .top (mid_fittingLE .top) (mid_fittingLE .top)
  · simpa [h00] using hmon .mid .bot .mid .bot (mid_fittingLE .bot) (mid_fittingLE .bot)
  · simpa [h00] using
      (fittingLE_iff _ _).mp (hmon .mid .bot .bot .bot (mid_fittingLE .bot) (fittingLE_refl .bot))
  · simpa [h00] using
      (fittingLE_iff _ _).mp (hmon .bot .bot .mid .bot (fittingLE_refl .bot) (mid_fittingLE .bot))

private lemma isBooleanNormalBinary_and_isInfoMonotonicBinary_or_iff
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) :
    IsBooleanNormalBinary f (· || ·) ∧ IsInfoMonotonicBinary f ↔
      f .top .top = .top ∧ (f .top .mid = .top ∨ f .top .mid = .mid) ∧ f .top .bot = .top ∧
      (f .mid .top = .top ∨ f .mid .top = .mid) ∧ f .mid .mid = .mid ∧ f .mid .bot = .mid ∧
      f .bot .top = .top ∧ f .bot .mid = .mid ∧ f .bot .bot = .bot := by
  refine ⟨fun ⟨hbn, hm⟩ ↦ ?_, fun ⟨h11, h1m, h10, hm1, hmm, hm0, h01, h0m, h00⟩ ↦
      ⟨(isBooleanNormalBinary_or_iff f).mpr ⟨h11, h10, h01, h00⟩,
       isInfoMonotonicBinary_of_slices f hmm
         (fun y ↦ by
           cases y <;> rcases h1m with h | h <;> rcases hm1 with k | k <;>
             simp_all [fittingLE_iff])
         (fun x ↦ by
           cases x <;> rcases h1m with h | h <;> rcases hm1 with k | k <;>
             simp_all [fittingLE_iff])⟩⟩
  have ⟨h11, h10, h01, h00⟩ := (isBooleanNormalBinary_or_iff f).mp hbn
  have hmon := (isInfoMonotonicBinary_iff f).mp hm
  refine ⟨h11, ?_, h10, ?_, eq_mid_of_fittingLE_top_and_bot ?_ ?_,
    eq_mid_of_fittingLE_top_and_bot ?_ ?_, h01, eq_mid_of_fittingLE_top_and_bot ?_ ?_, h00⟩
  · simpa [h11, or_comm] using
      (fittingLE_iff _ _).mp (hmon .top .top .mid .top (fittingLE_refl .top) (mid_fittingLE .top))
  · simpa [h11, or_comm] using
      (fittingLE_iff _ _).mp (hmon .mid .top .top .top (mid_fittingLE .top) (fittingLE_refl .top))
  · simpa [h11] using hmon .mid .top .mid .top (mid_fittingLE .top) (mid_fittingLE .top)
  · simpa [h00] using hmon .mid .bot .mid .bot (mid_fittingLE .bot) (mid_fittingLE .bot)
  · simpa [h10] using hmon .mid .top .bot .bot (mid_fittingLE .top) (fittingLE_refl .bot)
  · simpa [h00] using hmon .mid .bot .bot .bot (mid_fittingLE .bot) (fittingLE_refl .bot)
  · simpa [h01] using hmon .bot .bot .mid .top (fittingLE_refl .bot) (mid_fittingLE .top)
  · simpa [h00] using hmon .bot .bot .mid .bot (fittingLE_refl .bot) (mid_fittingLE .bot)

/-- Exact 21-cell truth-table characterization of Boolean-normal monotonic valuation schemes. -/
theorem isBooleanNormal_and_isMonotonic_iff_cells (X : ThreeValuedScheme) :
    X.IsBooleanNormal ∧ X.IsMonotonic ↔
      (X.negOp .top = .bot ∧ X.negOp .mid = .mid ∧ X.negOp .bot = .top) ∧
      (X.conjOp .top .top = .top ∧ X.conjOp .top .mid = .mid ∧ X.conjOp .top .bot = .bot ∧
       X.conjOp .mid .top = .mid ∧ X.conjOp .mid .mid = .mid ∧
         (X.conjOp .mid .bot = .mid ∨ X.conjOp .mid .bot = .bot) ∧
       X.conjOp .bot .top = .bot ∧
         (X.conjOp .bot .mid = .mid ∨ X.conjOp .bot .mid = .bot) ∧
       X.conjOp .bot .bot = .bot) ∧
      (X.disjOp .top .top = .top ∧ (X.disjOp .top .mid = .top ∨ X.disjOp .top .mid = .mid) ∧
       X.disjOp .top .bot = .top ∧ (X.disjOp .mid .top = .top ∨ X.disjOp .mid .top = .mid) ∧
       X.disjOp .mid .mid = .mid ∧ X.disjOp .mid .bot = .mid ∧
       X.disjOp .bot .top = .top ∧ X.disjOp .bot .mid = .mid ∧ X.disjOp .bot .bot = .bot) := by
  rw [isBooleanNormal_iff, isMonotonic_iff]
  have h1 : (IsBooleanNormalUnary X.negOp (!·) ∧ IsInfoMonotonicUnary X.negOp) ∧
      (IsBooleanNormalBinary X.conjOp (· && ·) ∧ IsInfoMonotonicBinary X.conjOp) ∧
      (IsBooleanNormalBinary X.disjOp (· || ·) ∧ IsInfoMonotonicBinary X.disjOp) ↔
      (IsBooleanNormalUnary X.negOp (!·) ∧ IsBooleanNormalBinary X.conjOp (· && ·) ∧
        IsBooleanNormalBinary X.disjOp (· || ·)) ∧
      (IsInfoMonotonicUnary X.negOp ∧ IsInfoMonotonicBinary X.conjOp ∧
        IsInfoMonotonicBinary X.disjOp) :=
    ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a.1, b.1, c.1⟩, ⟨a.2, b.2, c.2⟩⟩,
     fun ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩ ↦ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩⟩
  rw [← h1, isBooleanNormalUnary_and_isInfoMonotonicUnary_not_iff,
    isBooleanNormalBinary_and_isInfoMonotonicBinary_and_iff,
    isBooleanNormalBinary_and_isInfoMonotonicBinary_or_iff]

/-- Exact 21-cell truth-table characterization of truth-collapsible valuation schemes. -/
theorem isTruthCollapsible_iff_cells (X : ThreeValuedScheme) :
    X.IsTruthCollapsible ↔
      (X.negOp .top = .bot ∧ X.negOp .mid = .bot ∧
        (X.negOp .bot = .top ∨ X.negOp .bot = .mid)) ∧
      ((X.conjOp .top .top = .top ∨ X.conjOp .top .top = .mid) ∧
       (X.conjOp .top .mid = .top ∨ X.conjOp .top .mid = .mid) ∧ X.conjOp .top .bot = .bot ∧
       (X.conjOp .mid .top = .top ∨ X.conjOp .mid .top = .mid) ∧
       (X.conjOp .mid .mid = .top ∨ X.conjOp .mid .mid = .mid) ∧ X.conjOp .mid .bot = .bot ∧
       X.conjOp .bot .top = .bot ∧ X.conjOp .bot .mid = .bot ∧ X.conjOp .bot .bot = .bot) ∧
      ((X.disjOp .top .top = .top ∨ X.disjOp .top .top = .mid) ∧
       (X.disjOp .top .mid = .top ∨ X.disjOp .top .mid = .mid) ∧
       (X.disjOp .top .bot = .top ∨ X.disjOp .top .bot = .mid) ∧
       (X.disjOp .mid .top = .top ∨ X.disjOp .mid .top = .mid) ∧
       (X.disjOp .mid .mid = .top ∨ X.disjOp .mid .mid = .mid) ∧
       (X.disjOp .mid .bot = .top ∨ X.disjOp .mid .bot = .mid) ∧
       (X.disjOp .bot .top = .top ∨ X.disjOp .bot .top = .mid) ∧
       (X.disjOp .bot .mid = .top ∨ X.disjOp .bot .mid = .mid) ∧ X.disjOp .bot .bot = .bot) := by
  rw [isTruthCollapsible_iff]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    simp only [isCollapsibleUnary_iff, isCollapsibleBinary_iff, forall_kleene_iff, collapser_top,
      collapser_mid, collapser_bot, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.or_true, Bool.or_false, collapser_true_eq_true, collapser_true_eq_false, and_assoc]

/-- Exact 21-cell truth-table characterization of falsity-collapsible valuation schemes. -/
theorem isFalsityCollapsible_iff_cells (X : ThreeValuedScheme) :
    X.IsFalsityCollapsible ↔
      ((X.negOp .top = .mid ∨ X.negOp .top = .bot) ∧ X.negOp .mid = .top ∧ X.negOp .bot = .top) ∧
      (X.conjOp .top .top = .top ∧
       (X.conjOp .top .mid = .mid ∨ X.conjOp .top .mid = .bot) ∧
       (X.conjOp .top .bot = .mid ∨ X.conjOp .top .bot = .bot) ∧
       (X.conjOp .mid .top = .mid ∨ X.conjOp .mid .top = .bot) ∧
       (X.conjOp .mid .mid = .mid ∨ X.conjOp .mid .mid = .bot) ∧
       (X.conjOp .mid .bot = .mid ∨ X.conjOp .mid .bot = .bot) ∧
       (X.conjOp .bot .top = .mid ∨ X.conjOp .bot .top = .bot) ∧
       (X.conjOp .bot .mid = .mid ∨ X.conjOp .bot .mid = .bot) ∧
       (X.conjOp .bot .bot = .mid ∨ X.conjOp .bot .bot = .bot)) ∧
      (X.disjOp .top .top = .top ∧ X.disjOp .top .mid = .top ∧ X.disjOp .top .bot = .top ∧
       X.disjOp .mid .top = .top ∧
       (X.disjOp .mid .mid = .mid ∨ X.disjOp .mid .mid = .bot) ∧
       (X.disjOp .mid .bot = .mid ∨ X.disjOp .mid .bot = .bot) ∧ X.disjOp .bot .top = .top ∧
       (X.disjOp .bot .mid = .mid ∨ X.disjOp .bot .mid = .bot) ∧
       (X.disjOp .bot .bot = .mid ∨ X.disjOp .bot .bot = .bot)) := by
  rw [isFalsityCollapsible_iff]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    simp only [isCollapsibleUnary_iff, isCollapsibleBinary_iff, forall_kleene_iff, collapser_top,
      collapser_mid, collapser_bot, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.or_true, Bool.or_false, collapser_false_eq_true_iff, collapser_false_eq_false, and_assoc]

/-- Exact 21-cell truth-table characterization of Boolean-normal truth-collapsible valuation
schemes. -/
theorem isBooleanNormal_and_isTruthCollapsible_iff_cells (X : ThreeValuedScheme) :
    X.IsBooleanNormal ∧ X.IsTruthCollapsible ↔
      (X.negOp .top = .bot ∧ X.negOp .mid = .bot ∧ X.negOp .bot = .top) ∧
      (X.conjOp .top .top = .top ∧
       (X.conjOp .top .mid = .top ∨ X.conjOp .top .mid = .mid) ∧ X.conjOp .top .bot = .bot ∧
       (X.conjOp .mid .top = .top ∨ X.conjOp .mid .top = .mid) ∧
       (X.conjOp .mid .mid = .top ∨ X.conjOp .mid .mid = .mid) ∧ X.conjOp .mid .bot = .bot ∧
       X.conjOp .bot .top = .bot ∧ X.conjOp .bot .mid = .bot ∧ X.conjOp .bot .bot = .bot) ∧
      (X.disjOp .top .top = .top ∧
       (X.disjOp .top .mid = .top ∨ X.disjOp .top .mid = .mid) ∧ X.disjOp .top .bot = .top ∧
       (X.disjOp .mid .top = .top ∨ X.disjOp .mid .top = .mid) ∧
       (X.disjOp .mid .mid = .top ∨ X.disjOp .mid .mid = .mid) ∧
       (X.disjOp .mid .bot = .top ∨ X.disjOp .mid .bot = .mid) ∧ X.disjOp .bot .top = .top ∧
       (X.disjOp .bot .mid = .top ∨ X.disjOp .bot .mid = .mid) ∧ X.disjOp .bot .bot = .bot) := by
  rw [isBooleanNormal_iff, isTruthCollapsible_iff_cells,
    isBooleanNormalUnary_not_iff, isBooleanNormalBinary_and_iff, isBooleanNormalBinary_or_iff]
  refine ⟨fun ⟨⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩,
      ⟨⟨_, hnm, _⟩, ⟨_, hc1m, _, hcm1, hcmm, hcm0, _, hc0m, _⟩,
       ⟨_, hd1m, _, hdm1, hdmm, hdm0, _, hd0m, _⟩⟩⟩ ↦
      ⟨⟨hn1, hnm, hn0⟩, ⟨hc11, hc1m, hc10, hcm1, hcmm, hcm0, hc01, hc0m, hc00⟩,
       ⟨hd11, hd1m, hd10, hdm1, hdmm, hdm0, hd01, hd0m, hd00⟩⟩,
    fun ⟨⟨hn1, hnm, hn0⟩, ⟨hc11, hc1m, hc10, hcm1, hcmm, hcm0, hc01, hc0m, hc00⟩,
      ⟨hd11, hd1m, hd10, hdm1, hdmm, hdm0, hd01, hd0m, hd00⟩⟩ ↦
      ⟨⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩,
       ⟨⟨hn1, hnm, Or.inl hn0⟩,
        ⟨Or.inl hc11, hc1m, hc10, hcm1, hcmm, hcm0, hc01, hc0m, hc00⟩,
        ⟨Or.inl hd11, hd1m, Or.inl hd10, hdm1, hdmm, hdm0, Or.inl hd01, hd0m, hd00⟩⟩⟩⟩

/-- Exact 21-cell truth-table characterization of Boolean-normal falsity-collapsible valuation
schemes. -/
theorem isBooleanNormal_and_isFalsityCollapsible_iff_cells (X : ThreeValuedScheme) :
    X.IsBooleanNormal ∧ X.IsFalsityCollapsible ↔
      (X.negOp .top = .bot ∧ X.negOp .mid = .top ∧ X.negOp .bot = .top) ∧
      (X.conjOp .top .top = .top ∧
       (X.conjOp .top .mid = .mid ∨ X.conjOp .top .mid = .bot) ∧ X.conjOp .top .bot = .bot ∧
       (X.conjOp .mid .top = .mid ∨ X.conjOp .mid .top = .bot) ∧
       (X.conjOp .mid .mid = .mid ∨ X.conjOp .mid .mid = .bot) ∧
       (X.conjOp .mid .bot = .mid ∨ X.conjOp .mid .bot = .bot) ∧ X.conjOp .bot .top = .bot ∧
       (X.conjOp .bot .mid = .mid ∨ X.conjOp .bot .mid = .bot) ∧ X.conjOp .bot .bot = .bot) ∧
      (X.disjOp .top .top = .top ∧ X.disjOp .top .mid = .top ∧ X.disjOp .top .bot = .top ∧
       X.disjOp .mid .top = .top ∧
       (X.disjOp .mid .mid = .mid ∨ X.disjOp .mid .mid = .bot) ∧
       (X.disjOp .mid .bot = .mid ∨ X.disjOp .mid .bot = .bot) ∧ X.disjOp .bot .top = .top ∧
       (X.disjOp .bot .mid = .mid ∨ X.disjOp .bot .mid = .bot) ∧ X.disjOp .bot .bot = .bot) := by
  rw [isBooleanNormal_iff, isFalsityCollapsible_iff_cells,
    isBooleanNormalUnary_not_iff, isBooleanNormalBinary_and_iff, isBooleanNormalBinary_or_iff]
  refine ⟨fun ⟨⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩,
      ⟨⟨_, hnm, _⟩, ⟨_, hc1m, _, hcm1, hcmm, hcm0, _, hc0m, _⟩,
       ⟨_, hd1m, _, hdm1, hdmm, hdm0, _, hd0m, _⟩⟩⟩ ↦
      ⟨⟨hn1, hnm, hn0⟩, ⟨hc11, hc1m, hc10, hcm1, hcmm, hcm0, hc01, hc0m, hc00⟩,
       ⟨hd11, hd1m, hd10, hdm1, hdmm, hdm0, hd01, hd0m, hd00⟩⟩,
    fun ⟨⟨hn1, hnm, hn0⟩, ⟨hc11, hc1m, hc10, hcm1, hcmm, hcm0, hc01, hc0m, hc00⟩,
      ⟨hd11, hd1m, hd10, hdm1, hdmm, hdm0, hd01, hd0m, hd00⟩⟩ ↦
      ⟨⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩,
       ⟨⟨Or.inr hn1, hnm, hn0⟩,
        ⟨hc11, hc1m, Or.inr hc10, hcm1, hcmm, hcm0, Or.inr hc01, hc0m, Or.inr hc00⟩,
        ⟨hd11, hd1m, hd10, hdm1, hdmm, hdm0, hd01, hd0m, Or.inr hd00⟩⟩⟩⟩

end Papers.arxiv_2312_16035
