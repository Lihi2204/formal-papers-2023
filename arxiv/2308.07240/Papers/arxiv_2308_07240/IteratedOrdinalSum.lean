module
/- Source paper attribution (adapted work):
   Original source: Son Nguyen, "The Cactus Group Property for Ordinal Sums of Disjoint Unions
   of Chains", arXiv:2308.07240 (v1), https://arxiv.org/abs/2308.07240v1.
   Copyright © 2023 Son Nguyen, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source
   preprint; nothing herein implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2308_07240.ChainUnion

/-!
# Iterated Ordinal Sums, Right-Summand Cactus Preservation, and Sufficiency

This module formalizes iterated finite ordinal sums `Σₗ r : Fin ℓ, D r`, canonical triple cut
splittings at any layer `i : Fin ℓ`, unconditional right-summand LE-cactus preservation on binary
ordinal sums `A ⊕ₗ P`, the sufficiency (`←`) directions of the main characterization theorems for
iterated ordinal sums of disjoint unions of chains, and the minimal four-element non-LE-cactus
poset `AntichainPoset (Fin 3) ⊕ₗ Fin 1` from Son Nguyen, *"The Cactus Group Property for Ordinal
Sums of Disjoint Unions of Chains"* (`arXiv:2308.07240v1`), inside
`namespace Papers.arxiv_2308_07240`:

1. **Iterated ordinal sums and structural order isomorphisms**: cardinality formulas
   `natCard_sigmaLex` and `natCard_sigmaLex_fin`, binary ordinal-sum associativity
   `sumLexAssocOrderIso`, and finite-index bridges `sigmaLexFinOneOrderIso`,
   `sigmaLexFinTwoOrderIso`, and `sigmaLexFinSuccOrderIso`.
2. **Canonical triple cut splittings at layer `i : Fin ℓ`**: `sigmaLexSplitOrderIso`
   identifying `Σₗ r : Fin ℓ, D r` with `((< i) ⊕ₗ D i) ⊕ₗ (> i)`, prefix and suffix cardinality
   formulas `natCard_sigmaLex_lt` and `natCard_sigmaLex_gt`, and the top-extended splitting
   `sigmaLexTopSplitOrderIso` on `(Σₗ r : Fin ℓ, D r) ⊕ₗ P`.
3. **Right-summand LE-cactus preservation on `A ⊕ₗ P`**: unconditional shifted action formulas
   `lexSumSnd_benderKnuth`, `lexSumSnd_evacuation`, and `lexSumSnd_intervalEvacuation`, invariance
   of `lexSumSnd` under all cactus squares when `P` is LE-cactus
   (`lexSumSnd_cactusSq_eq_of_isLECactus`), and reduction of `IsLECactus (A ⊕ₗ P)` to fixing
   `lexSumFst` (`isLECactus_lexSum_iff_fixes_lexSumFst`).
4. **Sufficiency (`←`) for iterated ordinal sums**: `isLECactus_sigmaLex_of_forall_compatible` and
   `isLECactus_sigmaLex_lexSum_of_forall_compatible`.
5. **Minimal four-element non-LE-cactus poset**: direct proof that `(t_1 * q_{3,4}) ^ 2 ≠ 1` on
   `AntichainPoset (Fin 3) ⊕ₗ Fin 1`
   (`benderKnuth_one_mul_intervalEvacuation_three_four_sq_ne_one`) and
   `not_isLECactus_antichainPoset_three_lexSum_fin_one`.

## Main declarations

- `natCard_sigmaLex`, `natCard_sigmaLex_fin`, `sumLexAssocOrderIso`, `sigmaLexFinOneOrderIso`,
  `sigmaLexFinTwoOrderIso`, `sigmaLexFinSuccOrderIso`
- `sigmaLexSplitOrderIso`, `natCard_sigmaLex_lt`, `natCard_sigmaLex_gt`,
  `sigmaLexTopSplitOrderIso`, `natCard_sigmaLex_gt_lexSum`
- `lexSumSnd_benderKnuth`, `lexSumSnd_evacuation`, `lexSumSnd_intervalEvacuation`,
  `lexSumSnd_cactusSq_eq_of_isLECactus`, `isLECactus_lexSum_iff_fixes_lexSumFst`
- `isLECactus_sigmaLex_of_forall_compatible`, `isLECactus_sigmaLex_lexSum_of_forall_compatible`
- `benderKnuth_one_mul_intervalEvacuation_three_four_sq_ne_one`,
  `not_isLECactus_antichainPoset_three_lexSum_fin_one`

## Source correspondence

Citing `main.tex` (`arXiv:2308.07240v1`):
- `\label{subsec:poset-ops}`, `\label{thm:char}` (iterated ordinal sums and triple cut splitting):
  `natCard_sigmaLex`, `natCard_sigmaLex_fin`, `sumLexAssocOrderIso`, `sigmaLexFinOneOrderIso`,
  `sigmaLexFinTwoOrderIso`, `sigmaLexFinSuccOrderIso`, `sigmaLexSplitOrderIso`,
  `natCard_sigmaLex_lt`, `natCard_sigmaLex_gt`, `sigmaLexTopSplitOrderIso`,
  `natCard_sigmaLex_gt_lexSum`
- `\label{fig:min-non-cactus}` (`main.tex` lines 261–272, `Fig/min-non-cactus.pdf`):
  `benderKnuth_one_mul_intervalEvacuation_three_four_sq_ne_one`,
  `not_isLECactus_antichainPoset_three_lexSum_fin_one`
- `\label{thm:char}` (sufficiency direction `←`):
  `isLECactus_sigmaLex_of_forall_compatible`
- `\label{sec:discussion}` (`main.tex` lines 872–884, right-summand LE-cactus preservation and
  sufficiency direction `←`): `lexSumSnd_benderKnuth`, `lexSumSnd_evacuation`,
  `lexSumSnd_intervalEvacuation`, `lexSumSnd_cactusSq_eq_of_isLECactus`,
  `isLECactus_lexSum_iff_fixes_lexSumFst`, `isLECactus_sigmaLex_lexSum_of_forall_compatible`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07240

open PaperLib PaperLib.Order

/-! ### 1. Iterated Ordinal Sums and Structural Order Isomorphisms -/

section StructuralIsos

private lemma sigmaLex_mk_le_mk_same {ι : Type*} [Preorder ι] {D : ι → Type*} [∀ r, LE (D r)]
    {r : ι} {x y : D r} :
    (toLex ⟨r, x⟩ : Σₗ i, D i) ≤ toLex ⟨r, y⟩ ↔ x ≤ y := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl r hlt).elim)
      (fun ⟨heq, hle⟩ ↦ by cases heq; exact hle),
    fun hle ↦ Or.inr ⟨rfl, hle⟩⟩

private lemma sigmaLex_mk_le_mk_of_ne {ι : Type*} [LT ι] {D : ι → Type*} [∀ r, LE (D r)]
    {r₁ r₂ : ι} (hne : r₁ ≠ r₂) {x : D r₁} {y : D r₂} :
    (toLex ⟨r₁, x⟩ : Σₗ i, D i) ≤ toLex ⟨r₂, y⟩ ↔ r₁ < r₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.elim id (fun ⟨heq, _⟩ ↦ (hne heq).elim), Or.inl⟩

/-- Cardinality of a finite indexed lexicographic (ordinal) sum `Σₗ r : ι, D r`. -/
theorem natCard_sigmaLex {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ r, Finite (D r)] :
    Nat.card (Σₗ r : ι, D r) = ∑ r : ι, Nat.card (D r) := by
  let _ : ∀ r, Fintype (D r) := fun r ↦ Fintype.ofFinite (D r)
  calc Nat.card (Σₗ r : ι, D r)
      = Nat.card (Σ r : ι, D r) := Nat.card_congr toLex.symm
    _ = Fintype.card (Σ r : ι, D r) := Nat.card_eq_fintype_card
    _ = ∑ r : ι, Fintype.card (D r) := Fintype.card_sigma
    _ = ∑ r : ι, Nat.card (D r) := Finset.sum_congr rfl fun r _ ↦ Nat.card_eq_fintype_card.symm

/-- Cardinality of an `ℓ`-fold iterated ordinal sum `Σₗ r : Fin ℓ, D r`. -/
theorem natCard_sigmaLex_fin {ℓ : ℕ} (D : Fin ℓ → Type*) [∀ r, Finite (D r)] :
    Nat.card (Σₗ r : Fin ℓ, D r) = ∑ r : Fin ℓ, Nat.card (D r) :=
  natCard_sigmaLex D

/-- Canonical associativity order isomorphism `((A ⊕ₗ B) ⊕ₗ C) ≃o A ⊕ₗ (B ⊕ₗ C)` for binary
ordinal sums. -/
def sumLexAssocOrderIso (A B C : Type*) [PartialOrder A] [PartialOrder B] [PartialOrder C] :
    ((A ⊕ₗ B) ⊕ₗ C) ≃o A ⊕ₗ (B ⊕ₗ C) where
  toFun z := match ofLex z with
    | Sum.inl ab => match ofLex ab with
      | Sum.inl a => toLex (Sum.inl a)
      | Sum.inr b => toLex (Sum.inr (toLex (Sum.inl b)))
    | Sum.inr c => toLex (Sum.inr (toLex (Sum.inr c)))
  invFun w := match ofLex w with
    | Sum.inl a => toLex (Sum.inl (toLex (Sum.inl a)))
    | Sum.inr bc => match ofLex bc with
      | Sum.inl b => toLex (Sum.inl (toLex (Sum.inr b)))
      | Sum.inr c => toLex (Sum.inr c)
  left_inv z := by
    obtain ⟨ab | c, rfl⟩ := toLex.surjective z
    · obtain ⟨a | b, rfl⟩ := toLex.surjective ab <;> rfl
    · rfl
  right_inv w := by
    obtain ⟨a | bc, rfl⟩ := toLex.surjective w
    · rfl
    · obtain ⟨b | c, rfl⟩ := toLex.surjective bc <;> rfl
  map_rel_iff' := by
    intro z₁ z₂
    obtain ⟨ab₁ | c₁, rfl⟩ := toLex.surjective z₁ <;>
      obtain ⟨ab₂ | c₂, rfl⟩ := toLex.surjective z₂
    · obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective ab₁ <;>
        obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective ab₂ <;> simp
    · obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective ab₁ <;> simp
    · obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective ab₂ <;> simp
    · simp

/-- Pointwise formula for `sumLexAssocOrderIso`. -/
lemma sumLexAssocOrderIso_def (A B C : Type*) [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (z : (A ⊕ₗ B) ⊕ₗ C) :
    sumLexAssocOrderIso A B C z =
      match ofLex z with
      | Sum.inl ab => match ofLex ab with
        | Sum.inl a => toLex (Sum.inl a)
        | Sum.inr b => toLex (Sum.inr (toLex (Sum.inl b)))
      | Sum.inr c => toLex (Sum.inr (toLex (Sum.inr c))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_inl_inl (A B C : Type*) [PartialOrder A] [PartialOrder B]
    [PartialOrder C] (a : A) :
    sumLexAssocOrderIso A B C (toLex (Sum.inl (toLex (Sum.inl a)))) = toLex (Sum.inl a) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_inl_inr (A B C : Type*) [PartialOrder A] [PartialOrder B]
    [PartialOrder C] (b : B) :
    sumLexAssocOrderIso A B C (toLex (Sum.inl (toLex (Sum.inr b)))) =
      toLex (Sum.inr (toLex (Sum.inl b))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_tripleMidInl (A B C : Type*) [PartialOrder A]
    [PartialOrder B] [PartialOrder C] (b : B) :
    sumLexAssocOrderIso A B C (tripleMidInl b) = toLex (Sum.inr (toLex (Sum.inl b))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_inr (A B C : Type*) [PartialOrder A] [PartialOrder B]
    [PartialOrder C] (c : C) :
    sumLexAssocOrderIso A B C (toLex (Sum.inr c)) = toLex (Sum.inr (toLex (Sum.inr c))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_symm_inl (A B C : Type*) [PartialOrder A]
    [PartialOrder B] [PartialOrder C] (a : A) :
    (sumLexAssocOrderIso A B C).symm (toLex (Sum.inl a)) =
      toLex (Sum.inl (toLex (Sum.inl a))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_symm_inr_inl (A B C : Type*) [PartialOrder A]
    [PartialOrder B] [PartialOrder C] (b : B) :
    (sumLexAssocOrderIso A B C).symm (toLex (Sum.inr (toLex (Sum.inl b)))) =
      toLex (Sum.inl (toLex (Sum.inr b))) := rfl

@[simp, grind =] lemma sumLexAssocOrderIso_symm_inr_inr (A B C : Type*) [PartialOrder A]
    [PartialOrder B] [PartialOrder C] (c : C) :
    (sumLexAssocOrderIso A B C).symm (toLex (Sum.inr (toLex (Sum.inr c)))) =
      toLex (Sum.inr c) := rfl

/-- Canonical order isomorphism `(Σₗ r : Fin 1, D r) ≃o D 0` for a single-layer ordinal sum. -/
def sigmaLexFinOneOrderIso (D : Fin 1 → Type*) [∀ r, PartialOrder (D r)] :
    (Σₗ r : Fin 1, D r) ≃o D 0 where
  toFun p := Fin.cases (motive := fun r : Fin 1 ↦ D r → D 0) id (fun i ↦ i.elim0)
    (ofLex p).1 (ofLex p).2
  invFun x := toLex ⟨0, x⟩
  left_inv p := by
    obtain ⟨⟨r, x⟩, rfl⟩ := toLex.surjective p
    cases r using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0
  right_inv _ := rfl
  map_rel_iff' := by
    intro p₁ p₂
    obtain ⟨⟨r₁, x₁⟩, rfl⟩ := toLex.surjective p₁
    obtain ⟨⟨r₂, x₂⟩, rfl⟩ := toLex.surjective p₂
    cases r₁ using Fin.cases with
    | zero =>
      cases r₂ using Fin.cases with
      | zero => exact sigmaLex_mk_le_mk_same.symm
      | succ i => exact i.elim0
    | succ i => exact i.elim0

/-- Pointwise formula for `sigmaLexFinOneOrderIso`. -/
lemma sigmaLexFinOneOrderIso_def (D : Fin 1 → Type*) [∀ r, PartialOrder (D r)]
    (p : Σₗ r : Fin 1, D r) :
    sigmaLexFinOneOrderIso D p =
      Fin.cases (motive := fun r : Fin 1 ↦ D r → D 0) id (fun i ↦ i.elim0)
        (ofLex p).1 (ofLex p).2 := rfl

@[simp, grind =] lemma sigmaLexFinOneOrderIso_toLex_zero (D : Fin 1 → Type*)
    [∀ r, PartialOrder (D r)] (x : D 0) :
    sigmaLexFinOneOrderIso D (toLex ⟨0, x⟩) = x := rfl

@[simp, grind =] lemma sigmaLexFinOneOrderIso_symm_apply (D : Fin 1 → Type*)
    [∀ r, PartialOrder (D r)] (x : D 0) :
    (sigmaLexFinOneOrderIso D).symm x = toLex ⟨0, x⟩ := rfl

/-- Canonical order isomorphism `(Σₗ r : Fin 2, D r) ≃o D 0 ⊕ₗ D 1` for a two-layer ordinal sum. -/
def sigmaLexFinTwoOrderIso (D : Fin 2 → Type*) [∀ r, PartialOrder (D r)] :
    (Σₗ r : Fin 2, D r) ≃o D 0 ⊕ₗ D 1 where
  toFun p := Fin.cases (motive := fun r : Fin 2 ↦ D r → D 0 ⊕ₗ D 1)
    (fun x ↦ toLex (Sum.inl x))
    (fun i ↦ Fin.cases (motive := fun i : Fin 1 ↦ D i.succ → D 0 ⊕ₗ D 1)
      (fun y ↦ toLex (Sum.inr y)) (fun j ↦ j.elim0) i)
    (ofLex p).1 (ofLex p).2
  invFun z := match ofLex z with
    | Sum.inl x => toLex ⟨0, x⟩
    | Sum.inr y => toLex ⟨1, y⟩
  left_inv p := by
    obtain ⟨⟨r, x⟩, rfl⟩ := toLex.surjective p
    cases r using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  right_inv z := by
    obtain ⟨x | y, rfl⟩ := toLex.surjective z <;> rfl
  map_rel_iff' := by
    intro p₁ p₂
    obtain ⟨⟨r₁, x₁⟩, rfl⟩ := toLex.surjective p₁
    obtain ⟨⟨r₂, x₂⟩, rfl⟩ := toLex.surjective p₂
    cases r₁ using Fin.cases with
    | zero =>
      cases r₂ using Fin.cases with
      | zero => simp [sigmaLex_mk_le_mk_same]
      | succ i₂ =>
        cases i₂ using Fin.cases with
        | zero =>
          change toLex (Sum.inl x₁) ≤ toLex (Sum.inr x₂) ↔
            (toLex ⟨(0 : Fin 2), x₁⟩ : Σₗ r, D r) ≤ toLex ⟨1, x₂⟩
          exact iff_of_true (Sum.Lex.inl_le_inr _ _)
            ((sigmaLex_mk_le_mk_of_ne (by decide)).mpr (by decide))
        | succ j => exact j.elim0
    | succ i₁ =>
      cases i₁ using Fin.cases with
      | zero =>
        cases r₂ using Fin.cases with
        | zero =>
          change toLex (Sum.inr x₁) ≤ toLex (Sum.inl x₂) ↔
            (toLex ⟨(1 : Fin 2), x₁⟩ : Σₗ r, D r) ≤ toLex ⟨0, x₂⟩
          exact iff_of_false Sum.Lex.not_inr_le_inl
            (mt (sigmaLex_mk_le_mk_of_ne (by decide)).mp (by decide))
        | succ i₂ =>
          cases i₂ using Fin.cases with
          | zero =>
            change toLex (Sum.inr x₁) ≤ toLex (Sum.inr x₂) ↔
              (toLex ⟨(1 : Fin 2), x₁⟩ : Σₗ r, D r) ≤ toLex ⟨1, x₂⟩
            simp [sigmaLex_mk_le_mk_same]
          | succ j => exact j.elim0
      | succ j => exact j.elim0

/-- Pointwise formula for `sigmaLexFinTwoOrderIso`. -/
lemma sigmaLexFinTwoOrderIso_def (D : Fin 2 → Type*) [∀ r, PartialOrder (D r)]
    (p : Σₗ r : Fin 2, D r) :
    sigmaLexFinTwoOrderIso D p =
      Fin.cases (motive := fun r : Fin 2 ↦ D r → D 0 ⊕ₗ D 1)
        (fun x ↦ toLex (Sum.inl x))
        (fun i ↦ Fin.cases (motive := fun i : Fin 1 ↦ D i.succ → D 0 ⊕ₗ D 1)
          (fun y ↦ toLex (Sum.inr y)) (fun j ↦ j.elim0) i)
        (ofLex p).1 (ofLex p).2 := rfl

@[simp, grind =] lemma sigmaLexFinTwoOrderIso_toLex_zero (D : Fin 2 → Type*)
    [∀ r, PartialOrder (D r)] (x : D 0) :
    sigmaLexFinTwoOrderIso D (toLex ⟨0, x⟩) = toLex (Sum.inl x) := rfl

@[simp, grind =] lemma sigmaLexFinTwoOrderIso_toLex_one (D : Fin 2 → Type*)
    [∀ r, PartialOrder (D r)] (y : D 1) :
    sigmaLexFinTwoOrderIso D (toLex ⟨1, y⟩) = toLex (Sum.inr y) := rfl

@[simp, grind =] lemma sigmaLexFinTwoOrderIso_symm_inl (D : Fin 2 → Type*)
    [∀ r, PartialOrder (D r)] (x : D 0) :
    (sigmaLexFinTwoOrderIso D).symm (toLex (Sum.inl x)) = toLex ⟨0, x⟩ := rfl

@[simp, grind =] lemma sigmaLexFinTwoOrderIso_symm_inr (D : Fin 2 → Type*)
    [∀ r, PartialOrder (D r)] (y : D 1) :
    (sigmaLexFinTwoOrderIso D).symm (toLex (Sum.inr y)) = toLex ⟨1, y⟩ := rfl

/-- Canonical successor-peeling order isomorphism splitting off the top summand `D (Fin.last ℓ)`
from `Σₗ r : Fin (ℓ + 1), D r`. -/
def sigmaLexFinSuccOrderIso {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*) [∀ r, PartialOrder (D r)] :
    (Σₗ r : Fin (ℓ + 1), D r) ≃o (Σₗ r : Fin ℓ, D r.castSucc) ⊕ₗ D (Fin.last ℓ) where
  toFun p := Fin.lastCases
    (motive := fun r : Fin (ℓ + 1) ↦ D r → (Σₗ r : Fin ℓ, D r.castSucc) ⊕ₗ D (Fin.last ℓ))
    (fun y ↦ toLex (Sum.inr y))
    (fun r₀ x ↦ toLex (Sum.inl (toLex ⟨r₀, x⟩)))
    (ofLex p).1 (ofLex p).2
  invFun z := match ofLex z with
    | Sum.inl q => toLex ⟨(ofLex q).1.castSucc, (ofLex q).2⟩
    | Sum.inr y => toLex ⟨Fin.last ℓ, y⟩
  left_inv p := by
    dsimp only
    obtain ⟨⟨r, x⟩, rfl⟩ := toLex.surjective p
    cases r using Fin.lastCases with
    | last => simp
    | cast r₀ => simp
  right_inv z := by
    dsimp only
    obtain ⟨q | y, rfl⟩ := toLex.surjective z
    · obtain ⟨⟨r₀, x⟩, rfl⟩ := toLex.surjective q; simp
    · simp
  map_rel_iff' := by
    intro p₁ p₂
    let fn := Fin.lastCases
      (motive := fun r : Fin (ℓ + 1) ↦ D r → (Σₗ r : Fin ℓ, D r.castSucc) ⊕ₗ D (Fin.last ℓ))
      (fun y ↦ toLex (Sum.inr y))
      (fun r₀ x ↦ toLex (Sum.inl (toLex ⟨r₀, x⟩)))
    obtain ⟨⟨r₁, x₁⟩, rfl⟩ := toLex.surjective p₁
    obtain ⟨⟨r₂, x₂⟩, rfl⟩ := toLex.surjective p₂
    change fn r₁ x₁ ≤ fn r₂ x₂ ↔ _
    cases r₁ using Fin.lastCases with
    | last =>
      cases r₂ using Fin.lastCases with
      | last => simp [fn, sigmaLex_mk_le_mk_same]
      | cast b =>
        dsimp only [fn]
        rw [Fin.lastCases_last, Fin.lastCases_castSucc,
          sigmaLex_mk_le_mk_of_ne (Fin.castSucc_lt_last b).ne']
        exact iff_of_false Sum.Lex.not_inr_le_inl (not_lt_of_gt (Fin.castSucc_lt_last b))
    | cast a =>
      cases r₂ using Fin.lastCases with
      | last =>
        dsimp only [fn]
        rw [Fin.lastCases_castSucc, Fin.lastCases_last,
          sigmaLex_mk_le_mk_of_ne (Fin.castSucc_lt_last a).ne]
        exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Fin.castSucc_lt_last a)
      | cast b =>
        dsimp only [fn]
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Sum.Lex.inl_le_inl_iff]
        by_cases hab : a = b
        · subst hab; simp [sigmaLex_mk_le_mk_same]
        · rw [sigmaLex_mk_le_mk_of_ne hab,
            sigmaLex_mk_le_mk_of_ne (Fin.castSucc_inj.not.mpr hab), Fin.castSucc_lt_castSucc_iff]

/-- Pointwise formula for `sigmaLexFinSuccOrderIso`. -/
lemma sigmaLexFinSuccOrderIso_def {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*) [∀ r, PartialOrder (D r)]
    (p : Σₗ r : Fin (ℓ + 1), D r) :
    sigmaLexFinSuccOrderIso D p =
      Fin.lastCases
        (motive := fun r : Fin (ℓ + 1) ↦ D r → (Σₗ r : Fin ℓ, D r.castSucc) ⊕ₗ D (Fin.last ℓ))
        (fun y ↦ toLex (Sum.inr y))
        (fun r₀ x ↦ toLex (Sum.inl (toLex ⟨r₀, x⟩)))
        (ofLex p).1 (ofLex p).2 := rfl

@[simp, grind =] lemma sigmaLexFinSuccOrderIso_toLex_castSucc {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*)
    [∀ r, PartialOrder (D r)] (r : Fin ℓ) (x : D r.castSucc) :
    sigmaLexFinSuccOrderIso D (toLex ⟨r.castSucc, x⟩) = toLex (Sum.inl (toLex ⟨r, x⟩)) := by
  simp [sigmaLexFinSuccOrderIso_def]

@[simp, grind =] lemma sigmaLexFinSuccOrderIso_toLex_last {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*)
    [∀ r, PartialOrder (D r)] (y : D (Fin.last ℓ)) :
    sigmaLexFinSuccOrderIso D (toLex ⟨Fin.last ℓ, y⟩) = toLex (Sum.inr y) := by
  simp [sigmaLexFinSuccOrderIso_def]

@[simp, grind =] lemma sigmaLexFinSuccOrderIso_symm_inl {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*)
    [∀ r, PartialOrder (D r)] (r : Fin ℓ) (x : D r.castSucc) :
    (sigmaLexFinSuccOrderIso D).symm (toLex (Sum.inl (toLex ⟨r, x⟩))) =
      toLex ⟨r.castSucc, x⟩ := rfl

@[simp, grind =] lemma sigmaLexFinSuccOrderIso_symm_inr {ℓ : ℕ} (D : Fin (ℓ + 1) → Type*)
    [∀ r, PartialOrder (D r)] (y : D (Fin.last ℓ)) :
    (sigmaLexFinSuccOrderIso D).symm (toLex (Sum.inr y)) = toLex ⟨Fin.last ℓ, y⟩ := rfl

end StructuralIsos

/-! ### 2. Canonical Triple Cut Splitting at Any Layer `i : Fin ℓ` -/

section TripleCutSplit

/-- Canonical triple cut splitting at layer `i : Fin ℓ`, decomposing `Σₗ r : Fin ℓ, D r` into the
prefix below `i`, the layer `D i`, and the suffix above `i`. -/
def sigmaLexSplitOrderIso {ℓ : ℕ} (D : Fin ℓ → Type*) [∀ r, PartialOrder (D r)] (i : Fin ℓ) :
    (Σₗ r : Fin ℓ, D r) ≃o
      ((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ (Σₗ r : {r : Fin ℓ // i < r}, D r.1) :=
  let toF : (Σₗ r : Fin ℓ, D r) →
      ((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ (Σₗ r : {r : Fin ℓ // i < r}, D r.1) :=
    fun p ↦ match ofLex p with
      | ⟨r, x⟩ =>
        if hlt : r < i then
          toLex (Sum.inl (toLex (Sum.inl (toLex ⟨⟨r, hlt⟩, x⟩))))
        else if heq : r = i then
          tripleMidInl (heq ▸ x)
        else
          toLex (Sum.inr (toLex
            ⟨⟨r, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩, x⟩))
  let invF :
      ((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ (Σₗ r : {r : Fin ℓ // i < r}, D r.1) →
        (Σₗ r : Fin ℓ, D r) :=
    fun z ↦ match ofLex z with
      | Sum.inl w => match ofLex w with
        | Sum.inl q => toLex ⟨(ofLex q).1.1, (ofLex q).2⟩
        | Sum.inr x => toLex ⟨i, x⟩
      | Sum.inr q => toLex ⟨(ofLex q).1.1, (ofLex q).2⟩
  have hleft : Function.LeftInverse invF toF := fun p ↦ by
    obtain ⟨⟨r, x⟩, rfl⟩ := toLex.surjective p
    change invF (if hlt : r < i then _ else if heq : r = i then _ else _) = toLex ⟨r, x⟩
    by_cases hlt : r < i
    · rw [dite_eq_left hlt]; rfl
    · rw [dite_eq_right hlt]
      by_cases heq : r = i
      · subst heq; rw [dite_eq_left rfl]; rfl
      · rw [dite_eq_right heq]; rfl
  have htoF : ∀ (r : Fin ℓ) (x : D r), toF (toLex ⟨r, x⟩) =
      if hlt : r < i then
        toLex (Sum.inl (toLex (Sum.inl (toLex ⟨⟨r, hlt⟩, x⟩))))
      else if heq : r = i then
        tripleMidInl (heq ▸ x)
      else
        toLex (Sum.inr (toLex
          ⟨⟨r, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩, x⟩)) := fun _ _ ↦ rfl
  have hright : Function.RightInverse invF toF := fun z ↦ by
    obtain ⟨w | q, rfl⟩ := toLex.surjective z
    · obtain ⟨q | x, rfl⟩ := toLex.surjective w
      · obtain ⟨⟨⟨r, hlt⟩, x⟩, rfl⟩ := toLex.surjective q
        change toF (toLex ⟨r, x⟩) = _
        rw [htoF, dite_eq_left hlt]
      · change toF (toLex ⟨i, x⟩) = _
        rw [htoF, dite_eq_right (lt_irrefl i), dite_eq_left rfl, tripleMidInl_def]
    · obtain ⟨⟨⟨r, hgt⟩, x⟩, rfl⟩ := toLex.surjective q
      change toF (toLex ⟨r, x⟩) = _
      rw [htoF, dite_eq_right (not_lt_of_gt hgt), dite_eq_right hgt.ne']
  have hinv_rel : ∀ z₁ z₂, z₁ ≤ z₂ ↔ invF z₁ ≤ invF z₂ := by
    intro z₁ z₂
    obtain ⟨w₁ | q₁, rfl⟩ := toLex.surjective z₁ <;>
      obtain ⟨w₂ | q₂, rfl⟩ := toLex.surjective z₂
    · obtain ⟨q₁ | x₁, rfl⟩ := toLex.surjective w₁ <;>
        obtain ⟨q₂ | x₂, rfl⟩ := toLex.surjective w₂
      · obtain ⟨⟨⟨r₁, h₁⟩, y₁⟩, rfl⟩ := toLex.surjective q₁
        obtain ⟨⟨⟨r₂, h₂⟩, y₂⟩, rfl⟩ := toLex.surjective q₂
        simp only [Sum.Lex.inl_le_inl_iff]
        by_cases hr : r₁ = r₂
        · subst hr
          exact sigmaLex_mk_le_mk_same.trans sigmaLex_mk_le_mk_same.symm
        · have hne : (⟨r₁, h₁⟩ : {r : Fin ℓ // r < i}) ≠ ⟨r₂, h₂⟩ := fun h ↦
            hr (congr_arg Subtype.val h)
          exact (sigmaLex_mk_le_mk_of_ne hne).trans (sigmaLex_mk_le_mk_of_ne hr).symm
      · obtain ⟨⟨⟨r₁, h₁⟩, y₁⟩, rfl⟩ := toLex.surjective q₁
        simp only [Sum.Lex.inl_le_inl_iff]
        exact iff_of_true (Sum.Lex.inl_le_inr _ _) ((sigmaLex_mk_le_mk_of_ne h₁.ne).mpr h₁)
      · obtain ⟨⟨⟨r₂, h₂⟩, y₂⟩, rfl⟩ := toLex.surjective q₂
        simp only [Sum.Lex.inl_le_inl_iff]
        exact iff_of_false Sum.Lex.not_inr_le_inl
          (mt (sigmaLex_mk_le_mk_of_ne h₂.ne').mp (not_lt_of_gt h₂))
      · simp only [Sum.Lex.inl_le_inl_iff, Sum.Lex.inr_le_inr_iff]
        exact sigmaLex_mk_le_mk_same.symm
    · obtain ⟨⟨⟨r₂, h₂⟩, y₂⟩, rfl⟩ := toLex.surjective q₂
      obtain ⟨q₁ | x₁, rfl⟩ := toLex.surjective w₁
      · obtain ⟨⟨⟨r₁, h₁⟩, y₁⟩, rfl⟩ := toLex.surjective q₁
        have hlt : r₁ < r₂ := h₁.trans h₂
        exact iff_of_true (Sum.Lex.inl_le_inr _ _) ((sigmaLex_mk_le_mk_of_ne hlt.ne).mpr hlt)
      · exact iff_of_true (Sum.Lex.inl_le_inr _ _) ((sigmaLex_mk_le_mk_of_ne h₂.ne).mpr h₂)
    · obtain ⟨⟨⟨r₁, h₁⟩, y₁⟩, rfl⟩ := toLex.surjective q₁
      obtain ⟨q₂ | x₂, rfl⟩ := toLex.surjective w₂
      · obtain ⟨⟨⟨r₂, h₂⟩, y₂⟩, rfl⟩ := toLex.surjective q₂
        have hgt : r₂ < r₁ := h₂.trans h₁
        exact iff_of_false Sum.Lex.not_inr_le_inl
          (mt (sigmaLex_mk_le_mk_of_ne hgt.ne').mp (not_lt_of_gt hgt))
      · exact iff_of_false Sum.Lex.not_inr_le_inl
          (mt (sigmaLex_mk_le_mk_of_ne h₁.ne').mp (not_lt_of_gt h₁))
    · obtain ⟨⟨⟨r₁, h₁⟩, y₁⟩, rfl⟩ := toLex.surjective q₁
      obtain ⟨⟨⟨r₂, h₂⟩, y₂⟩, rfl⟩ := toLex.surjective q₂
      simp only [Sum.Lex.inr_le_inr_iff]
      by_cases hr : r₁ = r₂
      · subst hr
        exact sigmaLex_mk_le_mk_same.trans sigmaLex_mk_le_mk_same.symm
      · have hne : (⟨r₁, h₁⟩ : {r : Fin ℓ // i < r}) ≠ ⟨r₂, h₂⟩ := fun h ↦
          hr (congr_arg Subtype.val h)
        exact (sigmaLex_mk_le_mk_of_ne hne).trans (sigmaLex_mk_le_mk_of_ne hr).symm
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {p₁ p₂} ↦ by
      refine (hinv_rel (toF p₁) (toF p₂)).trans ?_
      rw [hleft p₁, hleft p₂] }

/-- Pointwise formula for `sigmaLexSplitOrderIso`. -/
lemma sigmaLexSplitOrderIso_def {ℓ : ℕ} (D : Fin ℓ → Type*) [∀ r, PartialOrder (D r)] (i : Fin ℓ)
    (p : Σₗ r : Fin ℓ, D r) :
    sigmaLexSplitOrderIso D i p =
      match ofLex p with
      | ⟨r, x⟩ =>
        if hlt : r < i then
          toLex (Sum.inl (toLex (Sum.inl (toLex ⟨⟨r, hlt⟩, x⟩))))
        else if heq : r = i then
          tripleMidInl (heq ▸ x)
        else
          toLex (Sum.inr (toLex
            ⟨⟨r, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩, x⟩)) := rfl

@[simp, grind =] lemma sigmaLexSplitOrderIso_toLex_lt {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) {r : Fin ℓ} (hr : r < i) (x : D r) :
    sigmaLexSplitOrderIso D i (toLex ⟨r, x⟩) =
      toLex (Sum.inl (toLex (Sum.inl (toLex ⟨⟨r, hr⟩, x⟩)))) := by
  rw [sigmaLexSplitOrderIso_def]; dsimp only [ofLex_toLex]; exact dite_eq_left hr

@[simp, grind =] lemma sigmaLexSplitOrderIso_toLex_eq {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) (x : D i) :
    sigmaLexSplitOrderIso D i (toLex ⟨i, x⟩) = tripleMidInl x := by
  rw [sigmaLexSplitOrderIso_def]; dsimp only [ofLex_toLex]
  rw [dite_eq_right (lt_irrefl i), dite_eq_left rfl]

@[simp, grind =] lemma sigmaLexSplitOrderIso_toLex_gt {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) {r : Fin ℓ} (hr : i < r) (x : D r) :
    sigmaLexSplitOrderIso D i (toLex ⟨r, x⟩) =
      toLex (Sum.inr (toLex ⟨⟨r, hr⟩, x⟩)) := by
  rw [sigmaLexSplitOrderIso_def]; dsimp only [ofLex_toLex]
  rw [dite_eq_right (not_lt_of_gt hr), dite_eq_right hr.ne']

@[simp, grind =] lemma sigmaLexSplitOrderIso_symm_inl_inl {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) (r : {r : Fin ℓ // r < i}) (x : D r.1) :
    (sigmaLexSplitOrderIso D i).symm (toLex (Sum.inl (toLex (Sum.inl (toLex ⟨r, x⟩))))) =
      toLex ⟨r.1, x⟩ := rfl

@[simp, grind =] lemma sigmaLexSplitOrderIso_symm_inl_inr {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) (x : D i) :
    (sigmaLexSplitOrderIso D i).symm (toLex (Sum.inl (toLex (Sum.inr x)))) =
      toLex ⟨i, x⟩ := rfl

@[simp, grind =] lemma sigmaLexSplitOrderIso_symm_tripleMidInl {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) (x : D i) :
    (sigmaLexSplitOrderIso D i).symm (tripleMidInl x) = toLex ⟨i, x⟩ := rfl

@[simp, grind =] lemma sigmaLexSplitOrderIso_symm_inr {ℓ : ℕ} (D : Fin ℓ → Type*)
    [∀ r, PartialOrder (D r)] (i : Fin ℓ) (r : {r : Fin ℓ // i < r}) (x : D r.1) :
    (sigmaLexSplitOrderIso D i).symm (toLex (Sum.inr (toLex ⟨r, x⟩))) =
      toLex ⟨r.1, x⟩ := rfl

/-- Cardinality of the strict prefix ordinal sum `Σₗ r : {r : Fin ℓ // r < i}, D r.1`. -/
theorem natCard_sigmaLex_lt {ℓ : ℕ} (D : Fin ℓ → Type*) [∀ r, Finite (D r)] (i : Fin ℓ) :
    Nat.card (Σₗ r : {r : Fin ℓ // r < i}, D r.1) = ∑ r ∈ Finset.Iio i, Nat.card (D r) := by
  rw [natCard_sigmaLex]
  let e : {r : Fin ℓ // r < i} ≃ {r : Fin ℓ // r ∈ Finset.Iio i} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Iio.symm
  exact (Fintype.sum_equiv e _ (fun r ↦ Nat.card (D r.1)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort (Finset.Iio i) fun r ↦ Nat.card (D r))

/-- Cardinality of the strict suffix ordinal sum `Σₗ r : {r : Fin ℓ // i < r}, D r.1`. -/
theorem natCard_sigmaLex_gt {ℓ : ℕ} (D : Fin ℓ → Type*) [∀ r, Finite (D r)] (i : Fin ℓ) :
    Nat.card (Σₗ r : {r : Fin ℓ // i < r}, D r.1) = ∑ r ∈ Finset.Ioi i, Nat.card (D r) := by
  rw [natCard_sigmaLex]
  let e : {r : Fin ℓ // i < r} ≃ {r : Fin ℓ // r ∈ Finset.Ioi i} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Ioi.symm
  exact (Fintype.sum_equiv e _ (fun r ↦ Nat.card (D r.1)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort (Finset.Ioi i) fun r ↦ Nat.card (D r))

/-- Top-extended triple cut splitting at layer `i : Fin ℓ` on `(Σₗ r : Fin ℓ, D r) ⊕ₗ P`,
isolating `D i` between `Σₗ r : {r : Fin ℓ // r < i}, D r.1` and
`(Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P`. -/
def sigmaLexTopSplitOrderIso {ℓ : ℕ} (D : Fin ℓ → Type*) (P : Type*)
    [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) :
    ((Σₗ r : Fin ℓ, D r) ⊕ₗ P) ≃o
      ((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ
        ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P) where
  toFun z := sumLexAssocOrderIso _ _ P <|
    match ofLex z with
    | Sum.inl p => toLex (Sum.inl (sigmaLexSplitOrderIso D i p))
    | Sum.inr y => toLex (Sum.inr y)
  invFun w :=
    match ofLex ((sumLexAssocOrderIso _ _ P).symm w) with
    | Sum.inl ab => toLex (Sum.inl ((sigmaLexSplitOrderIso D i).symm ab))
    | Sum.inr y => toLex (Sum.inr y)
  left_inv z := by
    dsimp only; rw [(sumLexAssocOrderIso _ _ P).symm_apply_apply]
    obtain ⟨p | y, rfl⟩ := toLex.surjective z
    · simp
    · rfl
  right_inv w := by
    dsimp only; obtain ⟨u, rfl⟩ := (sumLexAssocOrderIso _ _ P).surjective w
    rw [(sumLexAssocOrderIso _ _ P).symm_apply_apply]
    obtain ⟨ab | y, rfl⟩ := toLex.surjective u <;> simp
  map_rel_iff' := by
    intro z₁ z₂
    change sumLexAssocOrderIso _ _ P _ ≤ sumLexAssocOrderIso _ _ P _ ↔ z₁ ≤ z₂
    rw [(sumLexAssocOrderIso _ _ P).le_iff_le]
    obtain ⟨p₁ | y₁, rfl⟩ := toLex.surjective z₁ <;>
      obtain ⟨p₂ | y₂, rfl⟩ := toLex.surjective z₂ <;> simp

/-- Pointwise formula for `sigmaLexTopSplitOrderIso`. -/
lemma sigmaLexTopSplitOrderIso_def {ℓ : ℕ} (D : Fin ℓ → Type*) (P : Type*)
    [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ)
    (z : (Σₗ r : Fin ℓ, D r) ⊕ₗ P) :
    sigmaLexTopSplitOrderIso D P i z =
      sumLexAssocOrderIso _ _ P
        (match ofLex z with
        | Sum.inl p => toLex (Sum.inl (sigmaLexSplitOrderIso D i p))
        | Sum.inr y => toLex (Sum.inr y)) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_inl_toLex_lt {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) {r : Fin ℓ} (hr : r < i)
    (x : D r) :
    sigmaLexTopSplitOrderIso D P i (toLex (Sum.inl (toLex ⟨r, x⟩))) =
      toLex (Sum.inl (toLex (Sum.inl (toLex ⟨⟨r, hr⟩, x⟩)))) := by
  rw [sigmaLexTopSplitOrderIso_def]; simp [sigmaLexSplitOrderIso_toLex_lt D i hr]

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_inl_toLex_eq {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) (x : D i) :
    sigmaLexTopSplitOrderIso D P i (toLex (Sum.inl (toLex ⟨i, x⟩))) = tripleMidInl x := by
  rw [sigmaLexTopSplitOrderIso_def]; simp [tripleMidInl_def]

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_inl_toLex_gt {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) {r : Fin ℓ} (hr : i < r)
    (x : D r) :
    sigmaLexTopSplitOrderIso D P i (toLex (Sum.inl (toLex ⟨r, x⟩))) =
      toLex (Sum.inr (toLex (Sum.inl (toLex ⟨⟨r, hr⟩, x⟩)))) := by
  rw [sigmaLexTopSplitOrderIso_def]; simp [sigmaLexSplitOrderIso_toLex_gt D i hr]

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_inr {ℓ : ℕ} (D : Fin ℓ → Type*) (P : Type*)
    [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) (y : P) :
    sigmaLexTopSplitOrderIso D P i (toLex (Sum.inr y)) =
      toLex (Sum.inr (toLex (Sum.inr y))) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_symm_inl_inl {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ)
    (r : {r : Fin ℓ // r < i}) (x : D r.1) :
    (sigmaLexTopSplitOrderIso D P i).symm
      (toLex (Sum.inl (toLex (Sum.inl (toLex ⟨r, x⟩))))) =
      toLex (Sum.inl (toLex ⟨r.1, x⟩)) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_symm_inl_inr {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) (x : D i) :
    (sigmaLexTopSplitOrderIso D P i).symm (toLex (Sum.inl (toLex (Sum.inr x)))) =
      toLex (Sum.inl (toLex ⟨i, x⟩)) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_symm_tripleMidInl {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) (x : D i) :
    (sigmaLexTopSplitOrderIso D P i).symm (tripleMidInl x) =
      toLex (Sum.inl (toLex ⟨i, x⟩)) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_symm_inr_inl {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ)
    (r : {r : Fin ℓ // i < r}) (x : D r.1) :
    (sigmaLexTopSplitOrderIso D P i).symm
      (toLex (Sum.inr (toLex (Sum.inl (toLex ⟨r, x⟩))))) =
      toLex (Sum.inl (toLex ⟨r.1, x⟩)) := rfl

@[simp, grind =] lemma sigmaLexTopSplitOrderIso_symm_inr_inr {ℓ : ℕ} (D : Fin ℓ → Type*)
    (P : Type*) [∀ r, PartialOrder (D r)] [PartialOrder P] (i : Fin ℓ) (y : P) :
    (sigmaLexTopSplitOrderIso D P i).symm (toLex (Sum.inr (toLex (Sum.inr y)))) =
      toLex (Sum.inr y) := rfl

/-- Cardinality of the right summand `(Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P` in
`sigmaLexTopSplitOrderIso`. -/
theorem natCard_sigmaLex_gt_lexSum {ℓ : ℕ} (D : Fin ℓ → Type*) (P : Type*)
    [∀ r, Finite (D r)] [Finite P] (i : Fin ℓ) :
    Nat.card ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P) =
      (∑ r ∈ Finset.Ioi i, Nat.card (D r)) + Nat.card P := by
  rw [LinearExtension.natCard_lexSum, natCard_sigmaLex_gt]

end TripleCutSplit

/-! ### 3. Right-Summand LE-Cactus Preservation on `A ⊕ₗ P` -/

section RightSummandCactus

variable {A P : Type*} [PartialOrder A] [PartialOrder P] [Finite A] [Finite P]

/-- Unconditional action of `benderKnuth i` on the right-summand linear extension `f.lexSumSnd` of
`A ⊕ₗ P`: `(benderKnuth i f).lexSumSnd = benderKnuth (i - Nat.card A) f.lexSumSnd`. -/
@[simp, grind =] theorem lexSumSnd_benderKnuth (i : ℕ)
    (f : LinearExtension (A ⊕ₗ P)) :
    (LinearExtension.benderKnuth i f).lexSumSnd =
      LinearExtension.benderKnuth (i - Nat.card A) f.lexSumSnd := by
  rcases le_or_gt i (Nat.card A) with hi | hi
  · rw [LinearExtension.lexSumSnd_benderKnuth_of_le hi, Nat.sub_eq_zero_of_le hi,
      LinearExtension.benderKnuth_of_zero, Equiv.Perm.one_apply]
  · exact LinearExtension.lexSumSnd_benderKnuth_of_gt hi f

/-- Unconditional action of `evacuation m` on the right-summand linear extension `f.lexSumSnd` of
`A ⊕ₗ P`: `(evacuation m f).lexSumSnd = evacuation (m - Nat.card A) f.lexSumSnd`. -/
@[simp, grind =] theorem lexSumSnd_evacuation (m : ℕ)
    (f : LinearExtension (A ⊕ₗ P)) :
    (LinearExtension.evacuation m f).lexSumSnd =
      LinearExtension.evacuation (m - Nat.card A) f.lexSumSnd := by
  rcases le_or_gt m (Nat.card A) with hm | hm
  · rw [LinearExtension.lexSumSnd_evacuation_of_le hm, Nat.sub_eq_zero_of_le hm,
      LinearExtension.evacuation_zero, Equiv.Perm.one_apply]
  · exact LinearExtension.lexSumSnd_evacuation_of_gt hm f

/-- Unconditional action of `intervalEvacuation j k` on the right-summand linear extension
`f.lexSumSnd` of `A ⊕ₗ P`. -/
@[simp, grind =] theorem lexSumSnd_intervalEvacuation (j k : ℕ)
    (f : LinearExtension (A ⊕ₗ P)) :
    (LinearExtension.intervalEvacuation j k f).lexSumSnd =
      LinearExtension.intervalEvacuation j (k - Nat.card A) f.lexSumSnd := by
  rw [LinearExtension.intervalEvacuation_def, LinearExtension.intervalEvacuation_def]
  change (LinearExtension.evacuation (k - 1)
      (LinearExtension.evacuation (k - j) (LinearExtension.evacuation (k - 1) f))).lexSumSnd =
    LinearExtension.evacuation (k - Nat.card A - 1)
      (LinearExtension.evacuation (k - Nat.card A - j)
        (LinearExtension.evacuation (k - Nat.card A - 1) f.lexSumSnd))
  rw [lexSumSnd_evacuation, lexSumSnd_evacuation, lexSumSnd_evacuation,
    Nat.sub_right_comm k 1 (Nat.card A), Nat.sub_right_comm k j (Nat.card A)]

/-- Whenever `P` is LE-cactus, every cactus square `(t_i * q_{j,k}) ^ 2` on `A ⊕ₗ P` fixes the
right-summand linear extension `f.lexSumSnd`. -/
theorem lexSumSnd_cactusSq_eq_of_isLECactus (hP : IsLECactus P)
    (f : LinearExtension (A ⊕ₗ P)) {i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hk : k ≤ Nat.card (A ⊕ₗ P)) :
    ((((LinearExtension.benderKnuth (P := A ⊕ₗ P) i *
      LinearExtension.intervalEvacuation j k) ^ 2 :
        Equiv.Perm (LinearExtension (A ⊕ₗ P))) f)).lexSumSnd = f.lexSumSnd := by
  rw [sq]
  change (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
    (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k f)))).lexSumSnd = _
  simp only [lexSumSnd_benderKnuth, lexSumSnd_intervalEvacuation]
  set m := Nat.card A
  by_cases him : i - m = 0
  · rw [him, LinearExtension.benderKnuth_of_zero, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply, LinearExtension.intervalEvacuation_apply_apply]
  · by_cases hkjm : k - j ≤ m
    · have hint : LinearExtension.intervalEvacuation (P := P) j (k - m) = 1 := by
        rw [LinearExtension.intervalEvacuation_def, show k - m - j = 0 by omega,
          LinearExtension.evacuation_zero, mul_one, LinearExtension.evacuation_mul_self]
      rw [hint, Equiv.Perm.one_apply, Equiv.Perm.one_apply, LinearExtension.benderKnuth_apply_apply]
    · rw [LinearExtension.natCard_lexSum] at hk
      have happ := congr_arg (fun σ : Equiv.Perm (LinearExtension P) ↦ σ f.lexSumSnd)
        (hP (i := i - m) (j := j) (k := k - m) (by omega) (by omega) (by omega) (by omega))
      rwa [sq] at happ

/-- When the top summand `P` is LE-cactus, the ordinal sum `A ⊕ₗ P` is LE-cactus if and only if
every cactus square `(t_i * q_{j,k}) ^ 2` fixes the left-summand linear extension `f.lexSumFst`. -/
theorem isLECactus_lexSum_iff_fixes_lexSumFst (hP : IsLECactus P) :
    IsLECactus (A ⊕ₗ P) ↔
      ∀ (f : LinearExtension (A ⊕ₗ P)) ⦃i j k : ℕ⦄,
        1 ≤ i → i + 1 < j → j < k → k ≤ Nat.card (A ⊕ₗ P) →
        ((((LinearExtension.benderKnuth (P := A ⊕ₗ P) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension (A ⊕ₗ P))) f)).lexSumFst = f.lexSumFst := by
  refine ⟨fun hAP f i j k hi hij hjk hk ↦ ?_, fun hFst i j k hi hij hjk hk ↦ ?_⟩
  · rw [hAP hi hij hjk hk, Equiv.Perm.one_apply]
  · ext f u
    let g := (((LinearExtension.benderKnuth (P := A ⊕ₗ P) i *
      LinearExtension.intervalEvacuation j k) ^ 2 : Equiv.Perm (LinearExtension (A ⊕ₗ P))) f)
    suffices g = f from congr_arg (fun h ↦ h.toEquiv u) this
    apply LinearExtension.lexSumEquiv.injective
    exact Prod.ext (hFst f hi hij hjk hk)
      (lexSumSnd_cactusSq_eq_of_isLECactus hP f hi hij hjk hk)

end RightSummandCactus

/-! ### 4. Sufficiency Directions for Iterated Ordinal Sums -/

section Sufficiency

private lemma linearExtensionCongr_cactusSq {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    [Finite X] [Finite Y] (e : X ≃o Y) (m j k : ℕ) (f : LinearExtension X) :
    e.linearExtensionCongr
      ((((LinearExtension.benderKnuth (P := X) m *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension X)) f)) =
      (((LinearExtension.benderKnuth (P := Y) m *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension Y)) (e.linearExtensionCongr f)) := by
  rw [sq, sq]
  change e.linearExtensionCongr
      (LinearExtension.benderKnuth m (LinearExtension.intervalEvacuation j k
        (LinearExtension.benderKnuth m (LinearExtension.intervalEvacuation j k f)))) =
    LinearExtension.benderKnuth m (LinearExtension.intervalEvacuation j k
      (LinearExtension.benderKnuth m
        (LinearExtension.intervalEvacuation j k (e.linearExtensionCongr f))))
  simp only [LinearExtension.linearExtensionCongr_benderKnuth,
    LinearExtension.linearExtensionCongr_intervalEvacuation]

/-- If `D i` belongs to $\mathfrak{D}_{a_i}$ for every `i : Fin ℓ` and every layer triple
`(∑ r ∈ Finset.Iio i, a r, a i, ∑ r ∈ Finset.Ioi i, a r)` is cactus-compatible, then the iterated
ordinal sum `Σₗ i : Fin ℓ, D i` is LE-cactus. -/
theorem isLECactus_sigmaLex_of_forall_compatible {ℓ : ℕ} {a : Fin ℓ → ℕ} {D : Fin ℓ → Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (hD : ∀ i, IsDisjointChainUnion (a i) (D i))
    (hcomp : ∀ i : Fin ℓ,
      IsCactusCompatible (∑ r ∈ Finset.Iio i, a r) (a i) (∑ r ∈ Finset.Ioi i, a r)) :
    IsLECactus (Σₗ i : Fin ℓ, D i) := by
  intro m j k hm hmj hjk hk; ext f u
  let g := (((LinearExtension.benderKnuth (P := Σₗ i : Fin ℓ, D i) m *
    LinearExtension.intervalEvacuation j k) ^ 2 :
      Equiv.Perm (LinearExtension (Σₗ i : Fin ℓ, D i))) f)
  suffices g = f from congr_arg (fun h ↦ h.toEquiv u) this
  refine LinearExtension.ext_label fun z ↦ ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := toLex.surjective z
  let e := sigmaLexSplitOrderIso D i
  have hcardD : ∀ r : Fin ℓ, Nat.card (D r) = a r := fun r ↦ (hD r).natCard_eq
  have hPi : Nat.card (Σₗ r : {r : Fin ℓ // r < i}, D r.1) = ∑ r ∈ Finset.Iio i, a r := by
    rw [natCard_sigmaLex_lt]; exact Finset.sum_congr rfl fun r _ ↦ hcardD r
  have hQi : Nat.card (Σₗ r : {r : Fin ℓ // i < r}, D r.1) = ∑ r ∈ Finset.Ioi i, a r := by
    rw [natCard_sigmaLex_gt]; exact Finset.sum_congr rfl fun r _ ↦ hcardD r
  have hk' : k ≤ (∑ r ∈ Finset.Iio i, a r) + a i + (∑ r ∈ Finset.Ioi i, a r) := by
    rwa [Nat.card_congr e.toEquiv, LinearExtension.natCard_lexSum,
      LinearExtension.natCard_lexSum, hPi, hcardD i, hQi] at hk
  rw [← e.linearExtensionCongr_label_apply g (toLex ⟨i, x⟩),
    ← e.linearExtensionCongr_label_apply f (toLex ⟨i, x⟩),
    sigmaLexSplitOrderIso_toLex_eq, linearExtensionCongr_cactusSq e m j k f]
  exact (hcomp i).fixes_labels_univ hPi (hD i) hQi (e.linearExtensionCongr f) hm hmj hjk hk' x

/-- If `P` is a finite LE-cactus poset, `D i` belongs to $\mathfrak{D}_{a_i}$ for every
`i : Fin ℓ`, and every layer triple
`(∑ r ∈ Finset.Iio i, a r, a i, (∑ r ∈ Finset.Ioi i, a r) + Nat.card P)` is cactus-compatible,
then `(Σₗ i : Fin ℓ, D i) ⊕ₗ P` is LE-cactus. -/
theorem isLECactus_sigmaLex_lexSum_of_forall_compatible {ℓ : ℕ} {a : Fin ℓ → ℕ}
    {D : Fin ℓ → Type*} {P : Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)] [PartialOrder P] [Finite P]
    (hP : IsLECactus P) (hD : ∀ i, IsDisjointChainUnion (a i) (D i))
    (hcomp : ∀ i : Fin ℓ,
      IsCactusCompatible (∑ r ∈ Finset.Iio i, a r) (a i)
        ((∑ r ∈ Finset.Ioi i, a r) + Nat.card P)) :
    IsLECactus ((Σₗ i : Fin ℓ, D i) ⊕ₗ P) := by
  refine (isLECactus_lexSum_iff_fixes_lexSumFst hP).mpr fun f m j k hm hmj hjk hk ↦ ?_
  let g := (((LinearExtension.benderKnuth (P := (Σₗ i : Fin ℓ, D i) ⊕ₗ P) m *
    LinearExtension.intervalEvacuation j k) ^ 2 :
      Equiv.Perm (LinearExtension ((Σₗ i : Fin ℓ, D i) ⊕ₗ P))) f)
  refine LinearExtension.ext_label fun z ↦ ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := toLex.surjective z
  rw [LinearExtension.label_lexSumFst, LinearExtension.label_lexSumFst]
  let e := sigmaLexTopSplitOrderIso D P i
  have hcardD : ∀ r : Fin ℓ, Nat.card (D r) = a r := fun r ↦ (hD r).natCard_eq
  have hPi : Nat.card (Σₗ r : {r : Fin ℓ // r < i}, D r.1) = ∑ r ∈ Finset.Iio i, a r := by
    rw [natCard_sigmaLex_lt]; exact Finset.sum_congr rfl fun r _ ↦ hcardD r
  have hQiP : Nat.card ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P) =
      (∑ r ∈ Finset.Ioi i, a r) + Nat.card P := by
    rw [natCard_sigmaLex_gt_lexSum]
    exact congr_arg (· + Nat.card P) (Finset.sum_congr rfl fun r _ ↦ hcardD r)
  have hk' : k ≤ (∑ r ∈ Finset.Iio i, a r) + a i +
      ((∑ r ∈ Finset.Ioi i, a r) + Nat.card P) := by
    rwa [Nat.card_congr e.toEquiv, LinearExtension.natCard_lexSum,
      LinearExtension.natCard_lexSum, hPi, hcardD i, hQiP] at hk
  change g.label (toLex (Sum.inl (toLex ⟨i, x⟩))) = f.label (toLex (Sum.inl (toLex ⟨i, x⟩)))
  rw [← e.linearExtensionCongr_label_apply g (toLex (Sum.inl (toLex ⟨i, x⟩))),
    ← e.linearExtensionCongr_label_apply f (toLex (Sum.inl (toLex ⟨i, x⟩))),
    sigmaLexTopSplitOrderIso_inl_toLex_eq, linearExtensionCongr_cactusSq e m j k f]
  exact (hcomp i).fixes_labels_univ hPi (hD i) hQiP (e.linearExtensionCongr f) hm hmj hjk hk' x

end Sufficiency

/-! ### 5. Minimal Four-Element Non-LE-Cactus Poset `AntichainPoset (Fin 3) ⊕ₗ Fin 1` -/

section MinNonCactus

private lemma natCard_antichainThree : Nat.card (AntichainPoset (Fin 3)) = 3 := by
  rw [Nat.card_congr (AntichainPoset.equiv (Fin 3)), Nat.card_fin]

private lemma natCard_antichainThree_lexSum_finOne :
    Nat.card (AntichainPoset (Fin 3) ⊕ₗ Fin 1) = 4 := by
  rw [LinearExtension.natCard_lexSum, natCard_antichainThree, Nat.card_fin]

private lemma toEquiv_benderKnuth_antichainThree {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 3)
    (g : LinearExtension (AntichainPoset (Fin 3))) :
    (LinearExtension.benderKnuth r g).toEquiv =
      (Equiv.swap ⟨r - 1, by rw [natCard_antichainThree]; omega⟩
        ⟨r, natCard_antichainThree.symm ▸ hr2⟩).trans g.toEquiv := by
  refine LinearExtension.benderKnuth_apply_of_incomparable hr1
    (natCard_antichainThree.symm ▸ hr2) g fun hle ↦ ?_
  have hval := congr_arg Fin.val (g.toEquiv.injective (AntichainPoset.le_iff.mp hle))
  dsimp only at hval; omega

private noncomputable def word3 (g : LinearExtension (AntichainPoset (Fin 3))) : Fin 3 → Fin 3 :=
  fun u ↦ (g.toEquiv (finCongr natCard_antichainThree.symm u)).toDiscrete

private lemma word3_injective : Function.Injective word3 := fun g₁ g₂ h ↦
  LinearExtension.ext_toEquiv fun v ↦ AntichainPoset.ext <| by
    simpa [word3] using congr_fun h (finCongr natCard_antichainThree v)

private lemma word3_benderKnuth {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 3)
    (g : LinearExtension (AntichainPoset (Fin 3))) :
    word3 (LinearExtension.benderKnuth r g) =
      word3 g ∘ Equiv.swap ⟨r - 1, by omega⟩ ⟨r, hr2⟩ := by
  funext u; dsimp only [word3, Function.comp_apply]
  rw [toEquiv_benderKnuth_antichainThree hr1 hr2 g, Equiv.trans_apply]
  congr 2; apply Fin.ext
  let a : Fin (Nat.card (AntichainPoset (Fin 3))) :=
    ⟨r - 1, by rw [natCard_antichainThree]; omega⟩
  let b : Fin (Nat.card (AntichainPoset (Fin 3))) := ⟨r, natCard_antichainThree.symm ▸ hr2⟩
  let v := finCongr natCard_antichainThree.symm u
  let a₀ : Fin 3 := ⟨r - 1, by omega⟩
  let b₀ : Fin 3 := ⟨r, hr2⟩
  change (Equiv.swap a b v).val = (Equiv.swap a₀ b₀ u).val
  by_cases ha : u = a₀
  · subst ha; rw [show v = a from Fin.ext rfl, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hb : u = b₀
    · subst hb
      rw [show v = b from Fin.ext rfl, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hva : v ≠ a := fun h ↦ ha (Fin.ext (by simpa [v, a, a₀] using congr_arg Fin.val h))
      have hvb : v ≠ b := fun h ↦ hb (Fin.ext (by simpa [v, b, b₀] using congr_arg Fin.val h))
      rw [Equiv.swap_apply_of_ne_of_ne hva hvb, Equiv.swap_apply_of_ne_of_ne ha hb]; rfl

private lemma lexSumFst_evacuation_three_antichainThree
    (f : LinearExtension (AntichainPoset (Fin 3) ⊕ₗ Fin 1)) :
    (LinearExtension.evacuation 3 f).lexSumFst = LinearExtension.benderKnuth 2 f.lexSumFst := by
  have hpos : 0 < Nat.card (AntichainPoset (Fin 3)) := by rw [natCard_antichainThree]; decide
  have hge : Nat.card (AntichainPoset (Fin 3)) - 1 ≤ 3 := by rw [natCard_antichainThree]; decide
  rw [LinearExtension.lexSumFst_evacuation_of_ge hpos hge f, natCard_antichainThree]
  change LinearExtension.benderKnuth 1 (LinearExtension.benderKnuth 2
      (LinearExtension.benderKnuth 1 (LinearExtension.benderKnuth 2
        (LinearExtension.benderKnuth 1 f.lexSumFst)))) =
    LinearExtension.benderKnuth 2 f.lexSumFst
  apply word3_injective; funext u
  simp only [word3_benderKnuth (r := 1) le_rfl (by decide),
    word3_benderKnuth (r := 2) (by decide) (by decide), Function.comp_apply]
  congr 1; revert u; decide

private lemma lexSumFst_intervalEvacuation_three_four_antichainThree
    (f : LinearExtension (AntichainPoset (Fin 3) ⊕ₗ Fin 1)) :
    (LinearExtension.intervalEvacuation 3 4 f).lexSumFst =
      LinearExtension.benderKnuth 2 (LinearExtension.benderKnuth 1
        (LinearExtension.benderKnuth 2 f.lexSumFst)) := by
  rw [LinearExtension.intervalEvacuation_def]
  change (LinearExtension.evacuation 3
      (LinearExtension.evacuation 1 (LinearExtension.evacuation 3 f))).lexSumFst = _
  rw [lexSumFst_evacuation_three_antichainThree,
    LinearExtension.lexSumFst_evacuation_of_lt (by rw [natCard_antichainThree]; decide),
    LinearExtension.evacuation_one, lexSumFst_evacuation_three_antichainThree]

/-- On the four-element ordinal sum `AntichainPoset (Fin 3) ⊕ₗ Fin 1`, the cactus element
`(t_1 * q_{3,4}) ^ 2` is not the identity permutation: it cyclically permutes the three bottom
antichain elements rather than fixing them. -/
theorem benderKnuth_one_mul_intervalEvacuation_three_four_sq_ne_one :
    (LinearExtension.benderKnuth (P := AntichainPoset (Fin 3) ⊕ₗ Fin 1) 1 *
      LinearExtension.intervalEvacuation 3 4) ^ 2 ≠ 1 := by
  intro hsq
  let g₀ : LinearExtension (AntichainPoset (Fin 3)) :=
    ⟨(finCongr natCard_antichainThree).trans (AntichainPoset.equiv (Fin 3)).symm,
      fun _ _ h ↦ (finCongr natCard_antichainThree).injective
        ((AntichainPoset.equiv (Fin 3)).symm.injective (AntichainPoset.le_iff.mp h)) ▸ le_rfl⟩
  let f₀ : LinearExtension (AntichainPoset (Fin 3) ⊕ₗ Fin 1) :=
    LinearExtension.lexSumEquiv.symm (g₀, default)
  have hlt1 : 1 < Nat.card (AntichainPoset (Fin 3)) := by rw [natCard_antichainThree]; decide
  have happ := congr_arg
    (fun σ : Equiv.Perm (LinearExtension (AntichainPoset (Fin 3) ⊕ₗ Fin 1)) ↦ (σ f₀).lexSumFst)
    hsq
  rw [sq] at happ
  change (LinearExtension.benderKnuth 1 (LinearExtension.intervalEvacuation 3 4
      (LinearExtension.benderKnuth 1 (LinearExtension.intervalEvacuation 3 4 f₀)))).lexSumFst =
    f₀.lexSumFst at happ
  rw [LinearExtension.lexSumFst_benderKnuth_of_lt hlt1,
    lexSumFst_intervalEvacuation_three_four_antichainThree,
    LinearExtension.lexSumFst_benderKnuth_of_lt hlt1,
    lexSumFst_intervalEvacuation_three_four_antichainThree,
    LinearExtension.lexSumFst_lexSumEquiv_symm] at happ
  have hw0 : ∀ u : Fin 3, word3 g₀ u = u := fun u ↦ by simp [word3, g₀]
  have hu0 := congr_fun (congr_arg word3 happ) 0
  simp only [word3_benderKnuth (r := 1) le_rfl (by decide),
    word3_benderKnuth (r := 2) (by decide) (by decide), Function.comp_apply, hw0] at hu0
  exact absurd hu0 (by decide)

/-- The four-element poset `AntichainPoset (Fin 3) ⊕ₗ Fin 1` ($A_3 \oplus C_1$) is not LE-cactus. -/
theorem not_isLECactus_antichainPoset_three_lexSum_fin_one :
    ¬ IsLECactus (AntichainPoset (Fin 3) ⊕ₗ Fin 1) := fun h ↦
  benderKnuth_one_mul_intervalEvacuation_three_four_sq_ne_one
    (h (i := 1) (j := 3) (k := 4) le_rfl (by decide) (by decide)
      (by rw [natCard_antichainThree_lexSum_finOne]))

end MinNonCactus

end Papers.arxiv_2308_07240
