module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.OperatorDuality
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Possibility–Sufficiency Algebras, Betweenness Frames, and Core Betweenness Algebra Carriers

This module formalizes Sections 2 and 3 of Ivo Düntsch, Rafał Gruszczyński, and Paula Menchón,
*Betweenness algebras* (`arXiv:2309.00159v1`), together with the core complex-algebra, abstract
betweenness-algebra, canonical-extension, and representability definitions and foundational
implications used across Sections 5–8 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.thm_repP`, `Papers.arxiv_2309_00159.thm_appFrameRep`,
  `Papers.arxiv_2309_00159.thm_repS_algebra`, `Papers.arxiv_2309_00159.thm_repS_frame`:
  Stone and principal-ultrafilter representation for $n$-ary operators and frames.
- `Papers.arxiv_2309_00159.IsNaryPSAlgebra`, `Papers.arxiv_2309_00159.IsNaryMIA`,
  `Papers.arxiv_2309_00159.IsUnaryWeakMIA`, `Papers.arxiv_2309_00159.IsBinaryPossibilityOp`,
  `Papers.arxiv_2309_00159.IsBinarySufficiencyOp`, `Papers.arxiv_2309_00159.PSAlgebra`,
  `Papers.arxiv_2309_00159.PSHom`, `Papers.arxiv_2309_00159.PSEquiv`,
  `Papers.arxiv_2309_00159.PSSubalgebra`: PS-algebras, morphisms, equivalences, subalgebras,
  and direct products.
- `Papers.arxiv_2309_00159.BT0`, `Papers.arxiv_2309_00159.BT1`,
  `Papers.arxiv_2309_00159.BT2`, `Papers.arxiv_2309_00159.BT3`,
  `Papers.arxiv_2309_00159.BTW`, `Papers.arxiv_2309_00159.BT2s`,
  `Papers.arxiv_2309_00159.CondC`, `Papers.arxiv_2309_00159.IsBetweennessRel`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessRel`,
  `Papers.arxiv_2309_00159.IsStrongBetweennessRel`, `Papers.arxiv_2309_00159.exWnot3Rel`,
  `Papers.arxiv_2309_00159.prop_B_is_weak_B`: ternary betweenness relations, the `Fin 3`
  separation witness, and the `(BTW) ∧ (C)` characterization of `(BT3)` under `(BT2)`.
- `Papers.arxiv_2309_00159.possBetw`, `Papers.arxiv_2309_00159.suffBetw`,
  `Papers.arxiv_2309_00159.twoRelComplexPS`, `Papers.arxiv_2309_00159.fullComplexPS`,
  `Papers.arxiv_2309_00159.IsBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.IsStrongBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.IsLiteralStrongBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.prop_b_algebra_is_weak_b`,
  `Papers.arxiv_2309_00159.prop_strong_b_algebra_is_b_algebra`,
  `Papers.arxiv_2309_00159.canonQ`, `Papers.arxiv_2309_00159.canonS`,
  `Papers.arxiv_2309_00159.canonicalExtPS`, `Papers.arxiv_2309_00159.stonePSHom`,
  `Papers.arxiv_2309_00159.IsRepresentableBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.IsFullComplexBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.IsBinaryMIA`: middle-slot complex/canonical algebras, abstract
  betweenness axioms, Stone PS-embeddings, and representability classes.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`):
  - Section 2: Definitions `\label{def: modop}` & `\label{def: suffop}`,
    Theorems `\label{thm:repP}`, equations
    `\label{MIA}` & `\label{wMIA}` (`thm_repP`, `thm_appFrameRep`, `thm_repS_algebra`,
    `thm_repS_frame`, `IsNaryPSAlgebra`, `IsNaryMIA`, `isNaryMIA_fin1_iff`, `IsUnaryWeakMIA`,
    `isUnaryWeakMIA_iff_suffCanonicalRel_le_possCanonicalRel`, `PSAlgebra`).
  - Section 3: `\label{BT0}`–`\label{BT3}`, `\label{BT2s}` (`BT0`–`BT2s`,
    `IsBetweennessRel`, `IsWeakBetweennessRel`, `IsStrongBetweennessRel`, `exWnot3Rel`,
    `exWnot3Rel_isWeakBetweennessRel`, `exWnot3Rel_not_BT3`, `ncard_triple_eq_three_iff`,
    `prop_B_is_weak_B`).
  - Sections 5–8: `possBetw`, `suffBetw`, `twoRelComplexPS`, `fullComplexPS`,
    `ABT0`–`ABT2s`, `cond5ForD`, `prop_b_algebra_is_weak_b`, `prop_strong_b_algebra_is_b_algebra`,
    `canonQ`, `canonS`, `canonicalExtPS`, `stonePSHom`, `IsRepresentableBetweennessAlgebra`,
    `IsFullComplexBetweennessAlgebra`, `IsBinaryMIA`.

## Formalization Notes

- Definition 6.3 (`part_1.tex:759`) omits `(ABT1_g)` from strong betweenness algebras, under which
  Proposition 6.5 (`part_1.tex:778-780`) fails (`\mathfrak{A}_1` of Example 6.2). Both repaired
  `IsStrongBetweennessAlgebra` (with `ABT1g`) and literal `IsLiteralStrongBetweennessAlgebra` are
  provided; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_00159

universe u

private lemma le_of_inf_compl_eq_bot {A : Type*} [BooleanAlgebra A] {x y : A} (h : x ⊓ yᶜ = ⊥) :
    x ≤ y := by
  calc
    x = x ⊓ (y ⊔ yᶜ) := by simp
    _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
    _ = x ⊓ y := by rw [h, sup_bot_eq]
    _ ≤ y := inf_le_right

private lemma inf_compl_eq_bot_of_le {A : Type*} [BooleanAlgebra A] {x y : A} (h : x ≤ y) :
    x ⊓ yᶜ = ⊥ :=
  le_bot_iff.mp ((inf_le_inf_right yᶜ h).trans inf_compl_eq_bot.le)

/-! ### Section 2: Boolean algebras with possibility and sufficiency operators -/

section NaryBAO

variable {A : Type*} [BooleanAlgebra A]

/-- Every nonzero element of a Boolean algebra belongs to an ultrafilter in `StoneSpectrum A`. -/
theorem exists_stoneSpectrum_mem_of_ne_bot {a : A} (ha : a ≠ ⊥) :
    ∃ U : StoneSpectrum A, a ∈ U := by
  by_contra h; push Not at h
  exact ha (StoneSpectrum.basicSet_injective (by ext U; simp [h U]))

/-- Jónsson–Tarski Stone representation for $n$-ary possibility operators:
`StoneSpectrum.setEmbedding A` is injective and intertwines `f` with `possComplexOp`. -/
theorem thm_repP {n : ℕ} {f : (Fin n → A) → A} (hf : BooleanAlgebra.IsPossibilityOp f) :
    Function.Injective (StoneSpectrum.setEmbedding A) ∧
      ∀ x : Fin n → A, StoneSpectrum.setEmbedding A (f x) =
        BooleanAlgebra.possComplexOp (StoneSpectrum.possCanonicalRel f)
          (fun i ↦ StoneSpectrum.setEmbedding A (x i)) :=
  ⟨StoneSpectrum.setEmbedding_injective, StoneSpectrum.setEmbedding_apply_of_isPossibilityOp hf⟩

/-- Frame embedding into the canonical frame of the full possibility complex algebra. -/
theorem thm_appFrameRep {U : Type*} {n : ℕ} (R : (Fin n → U) → U → Prop) :
    Function.Injective (StoneSpectrum.principalPoint (W := U)) ∧
      ∀ (x : Fin n → U) (u : U),
        StoneSpectrum.possCanonicalRel (BooleanAlgebra.possComplexOp R)
          (fun i ↦ StoneSpectrum.principalPoint (x i))
          (StoneSpectrum.principalPoint u) ↔ R x u :=
  ⟨StoneSpectrum.principalPoint_injective U,
    StoneSpectrum.possCanonicalRel_possComplexOp_principalPoint_iff R⟩

/-- Stone representation for $n$-ary sufficiency operators via `StoneSpectrum.setEmbedding A` and
`suffComplexOp`. -/
theorem thm_repS_algebra {n : ℕ} {g : (Fin n → A) → A} (hg : BooleanAlgebra.IsSufficiencyOp g) :
    Function.Injective (StoneSpectrum.setEmbedding A) ∧
      ∀ x : Fin n → A, StoneSpectrum.setEmbedding A (g x) =
        BooleanAlgebra.suffComplexOp (StoneSpectrum.suffCanonicalRel g)
          (fun i ↦ StoneSpectrum.setEmbedding A (x i)) :=
  ⟨StoneSpectrum.setEmbedding_injective, StoneSpectrum.setEmbedding_apply_of_isSufficiencyOp hg⟩

/-- Relational frame embedding into the canonical sufficiency frame of the full sufficiency
complex algebra. -/
theorem thm_repS_frame {U : Type*} {n : ℕ} (S : (Fin n → U) → U → Prop) :
    Function.Injective (StoneSpectrum.principalPoint (W := U)) ∧
      ∀ (x : Fin n → U) (u : U),
        StoneSpectrum.suffCanonicalRel (BooleanAlgebra.suffComplexOp S)
          (fun i ↦ StoneSpectrum.principalPoint (x i))
          (StoneSpectrum.principalPoint u) ↔ S x u :=
  ⟨StoneSpectrum.principalPoint_injective U,
    StoneSpectrum.suffCanonicalRel_suffComplexOp_principalPoint_iff S⟩

/-- Predicate asserting that $n$-ary operators `f, g` on `A` form a possibility–sufficiency
algebra. -/
def IsNaryPSAlgebra {n : ℕ} (f g : (Fin n → A) → A) : Prop :=
  BooleanAlgebra.IsPossibilityOp f ∧ BooleanAlgebra.IsSufficiencyOp g

lemma isNaryPSAlgebra_def {n : ℕ} (f g : (Fin n → A) → A) :
    IsNaryPSAlgebra f g =
      (BooleanAlgebra.IsPossibilityOp f ∧ BooleanAlgebra.IsSufficiencyOp g) := Eq.refl _

@[simp, grind =] theorem isNaryPSAlgebra_iff {n : ℕ} {f g : (Fin n → A) → A} :
    IsNaryPSAlgebra f g ↔
      BooleanAlgebra.IsPossibilityOp f ∧ BooleanAlgebra.IsSufficiencyOp g := Iff.rfl

/-- Predicate asserting that `(f, g)` satisfies the $n$-ary mixed algebra condition
`possCanonicalRel f = suffCanonicalRel g`. -/
def IsNaryMIA {n : ℕ} (f g : (Fin n → A) → A) : Prop :=
  StoneSpectrum.possCanonicalRel f = StoneSpectrum.suffCanonicalRel g

lemma isNaryMIA_def {n : ℕ} (f g : (Fin n → A) → A) :
    IsNaryMIA f g = (StoneSpectrum.possCanonicalRel f = StoneSpectrum.suffCanonicalRel g) :=
  Eq.refl _

@[simp, grind =] theorem isNaryMIA_iff {n : ℕ} {f g : (Fin n → A) → A} :
    IsNaryMIA f g ↔ StoneSpectrum.possCanonicalRel f = StoneSpectrum.suffCanonicalRel g := Iff.rfl

/-- Pointwise ultrafilter characterization of unary mixed algebras (`n = 1`): `f[U₁] ⊆ U₂` iff
`g[U₁] ∩ U₂ ≠ ∅` for all `U₁, U₂ : StoneSpectrum A`. -/
theorem isNaryMIA_fin1_iff {f g : (Fin 1 → A) → A} :
    IsNaryMIA f g ↔
      ∀ U₁ U₂ : StoneSpectrum A,
        (∀ a ∈ U₁, f (fun _ ↦ a) ∈ U₂) ↔ ∃ a ∈ U₁, g (fun _ ↦ a) ∈ U₂ := by
  rw [isNaryMIA_iff]
  refine ⟨fun h U₁ U₂ ↦ ?_, fun h ↦ funext fun U ↦ funext fun U₂ ↦ propext ?_⟩
  · have hrel := congrFun (congrFun h (fun _ ↦ U₁)) U₂
    simp only [eq_iff_iff, StoneSpectrum.possCanonicalRel_iff,
      StoneSpectrum.suffCanonicalRel_iff] at hrel
    refine ⟨fun hf ↦ ?_, fun ⟨a, ha, hga⟩ b hb ↦
      hrel.mpr ⟨fun _ ↦ a, fun _ ↦ ha, hga⟩ (fun _ ↦ b) (fun _ ↦ hb)⟩
    obtain ⟨x, hx, hgx⟩ := hrel.mp fun x hx ↦
      (congrArg f (funext fun i ↦ congrArg x (Subsingleton.elim i 0))) ▸ hf (x 0) (hx 0)
    exact ⟨x 0, hx 0, (congrArg g (funext fun i ↦ congrArg x (Subsingleton.elim i 0))) ▸ hgx⟩
  · rw [StoneSpectrum.possCanonicalRel_iff, StoneSpectrum.suffCanonicalRel_iff]
    refine ⟨fun hf ↦ ?_, fun ⟨x, hx, hgx⟩ y hy ↦ ?_⟩
    · obtain ⟨a, ha, hga⟩ := (h (U 0) U₂).mp fun a ha ↦
        hf (fun _ ↦ a) fun i ↦ (Subsingleton.elim i 0) ▸ ha
      exact ⟨fun _ ↦ a, fun i ↦ (Subsingleton.elim i 0) ▸ ha, hga⟩
    · have hga : g (fun _ ↦ x 0) ∈ U₂ :=
        (congrArg g (funext fun i ↦ congrArg x (Subsingleton.elim i 0))) ▸ hgx
      have hfy := (h (U 0) U₂).mpr ⟨x 0, hx 0, hga⟩ (y 0) (hy 0)
      exact (congrArg f (funext fun i ↦ congrArg y (Subsingleton.elim i 0))).symm ▸ hfy

/-- Unary weak mixed algebra condition: `g(a) ≤ f(a)` for every nonzero `a : A`. -/
def IsUnaryWeakMIA (f g : (Fin 1 → A) → A) : Prop :=
  ∀ a : A, a ≠ ⊥ → g (fun _ ↦ a) ≤ f (fun _ ↦ a)

lemma isUnaryWeakMIA_def (f g : (Fin 1 → A) → A) :
    IsUnaryWeakMIA f g = (∀ a : A, a ≠ ⊥ → g (fun _ ↦ a) ≤ f (fun _ ↦ a)) := Eq.refl _

@[simp, grind =] theorem isUnaryWeakMIA_iff {f g : (Fin 1 → A) → A} :
    IsUnaryWeakMIA f g ↔ ∀ a : A, a ≠ ⊥ → g (fun _ ↦ a) ≤ f (fun _ ↦ a) := Iff.rfl

/-- For unary possibility `f` and sufficiency `g`, `IsUnaryWeakMIA f g` holds iff
`suffCanonicalRel g ≤ possCanonicalRel f`. -/
theorem isUnaryWeakMIA_iff_suffCanonicalRel_le_possCanonicalRel {f g : (Fin 1 → A) → A}
    (hf : BooleanAlgebra.IsPossibilityOp f) (hg : BooleanAlgebra.IsSufficiencyOp g) :
    IsUnaryWeakMIA f g ↔ StoneSpectrum.suffCanonicalRel g ≤ StoneSpectrum.possCanonicalRel f := by
  refine ⟨fun hw U V hS ↦ ?_, fun hle a ha ↦ ?_⟩
  · rw [StoneSpectrum.possCanonicalRel_iff]
    intro y hy
    obtain ⟨x, hx, hgx⟩ := StoneSpectrum.suffCanonicalRel_iff.mp hS
    have hmem : x 0 ⊓ y 0 ∈ U 0 := (U 0).inf_mem_iff.mpr ⟨hx 0, hy 0⟩
    have hne : x 0 ⊓ y 0 ≠ ⊥ := fun hbot ↦ (U 0).bot_notMem (hbot ▸ hmem)
    have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
    have hy_eq : y = fun _ ↦ y 0 := funext fun i ↦ congrArg y (Subsingleton.elim i 0)
    have hfg : g x ≤ f y := by
      rw [hx_eq, hy_eq]
      exact (hg.anti fun _ ↦ inf_le_left).trans
        ((hw (x 0 ⊓ y 0) hne).trans (hf.mono fun _ ↦ inf_le_right))
    exact V.mem_of_le hfg hgx
  · by_contra hnot
    have hne : g (fun _ ↦ a) ⊓ (f (fun _ ↦ a))ᶜ ≠ ⊥ :=
      fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
    obtain ⟨U₁, haU₁⟩ := exists_stoneSpectrum_mem_of_ne_bot ha
    obtain ⟨U₂, hU₂⟩ := exists_stoneSpectrum_mem_of_ne_bot hne
    obtain ⟨hgU₂, hfcU₂⟩ := U₂.inf_mem_iff.mp hU₂
    have hS : StoneSpectrum.suffCanonicalRel g (fun _ ↦ U₁) U₂ :=
      StoneSpectrum.suffCanonicalRel_iff.mpr ⟨fun _ ↦ a, fun _ ↦ haU₁, hgU₂⟩
    have hfU₂ : f (fun _ ↦ a) ∈ U₂ :=
      StoneSpectrum.possCanonicalRel_iff.mp (hle (fun _ ↦ U₁) U₂ hS) (fun _ ↦ a) (fun _ ↦ haU₁)
    exact (StoneSpectrum.compl_mem_iff.mp hfcU₂) hfU₂

end NaryBAO

/-! ### Curried binary possibility and sufficiency operators and PS-algebras -/

section BinaryPSAlgebra

private def fin2Pair {α : Type*} (x y : α) : Fin 2 → α := fun i ↦ if i = 0 then x else y

private lemma update_fin2Pair_zero {α : Type*} (x y a : α) :
    Function.update (fin2Pair x y) 0 a = fin2Pair a y := by
  ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i

private lemma update_fin2Pair_one {α : Type*} (x y b : α) :
    Function.update (fin2Pair x y) 1 b = fin2Pair x b := by
  ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i

section BinaryOps

variable {A : Type*} [BooleanAlgebra A]

/-- Curried binary possibility operator on `A`: normal and join-preserving in each argument. -/
def IsBinaryPossibilityOp (f : A → A → A) : Prop :=
  (∀ y, f ⊥ y = ⊥) ∧ (∀ x, f x ⊥ = ⊥) ∧
    (∀ x₁ x₂ y, f (x₁ ⊔ x₂) y = f x₁ y ⊔ f x₂ y) ∧
    (∀ x y₁ y₂, f x (y₁ ⊔ y₂) = f x y₁ ⊔ f x y₂)

lemma isBinaryPossibilityOp_def (f : A → A → A) :
    IsBinaryPossibilityOp f =
      ((∀ y, f ⊥ y = ⊥) ∧ (∀ x, f x ⊥ = ⊥) ∧
        (∀ x₁ x₂ y, f (x₁ ⊔ x₂) y = f x₁ y ⊔ f x₂ y) ∧
        (∀ x y₁ y₂, f x (y₁ ⊔ y₂) = f x y₁ ⊔ f x y₂)) := Eq.refl _

@[grind =] theorem isBinaryPossibilityOp_iff {f : A → A → A} :
    IsBinaryPossibilityOp f ↔
      (∀ y, f ⊥ y = ⊥) ∧ (∀ x, f x ⊥ = ⊥) ∧
        (∀ x₁ x₂ y, f (x₁ ⊔ x₂) y = f x₁ y ⊔ f x₂ y) ∧
        (∀ x y₁ y₂, f x (y₁ ⊔ y₂) = f x y₁ ⊔ f x y₂) := Iff.rfl

/-- Equivalence between `IsBinaryPossibilityOp f` and `BooleanAlgebra.IsPossibilityOp` on
`Fin 2 → A`. -/
@[simp] theorem isBinaryPossibilityOp_iff_fin2 {f : A → A → A} :
    IsBinaryPossibilityOp f ↔
      BooleanAlgebra.IsPossibilityOp (fun x : Fin 2 → A ↦ f (x 0) (x 1)) := by
  rw [isBinaryPossibilityOp_iff, BooleanAlgebra.isPossibilityOp_iff]
  refine ⟨fun ⟨hbL, hbR, hsL, hsR⟩ ↦ ⟨fun x i hx ↦ ?_, fun x i a b ↦ ?_⟩,
    fun ⟨hbot, hsup⟩ ↦ ⟨fun y ↦ hbot (fin2Pair ⊥ y) 0 rfl,
      fun x ↦ hbot (fin2Pair x ⊥) 1 rfl, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩⟩
  · refine Fin.cases (fun h0 ↦ ?_) (fun j ↦ Fin.cases (fun h1 ↦ ?_) (fun k ↦ k.elim0) j) i hx
    · rw [h0, hbL]
    · change x 1 = ⊥ at h1; rw [h1, hbR]
  · refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
    · simpa using hsL a b (x 1)
    · simpa using hsR (x 0) a b
  · have h := hsup (fin2Pair ⊥ y) 0 x₁ x₂
    rwa [update_fin2Pair_zero, update_fin2Pair_zero, update_fin2Pair_zero] at h
  · have h := hsup (fin2Pair x ⊥) 1 y₁ y₂
    rwa [update_fin2Pair_one, update_fin2Pair_one, update_fin2Pair_one] at h

theorem IsBinaryPossibilityOp.map_bot_left {f : A → A → A} (hf : IsBinaryPossibilityOp f)
    (y : A) : f ⊥ y = ⊥ := hf.1 y
theorem IsBinaryPossibilityOp.map_bot_right {f : A → A → A} (hf : IsBinaryPossibilityOp f)
    (x : A) : f x ⊥ = ⊥ := hf.2.1 x
theorem IsBinaryPossibilityOp.map_sup_left {f : A → A → A} (hf : IsBinaryPossibilityOp f)
    (x₁ x₂ y : A) : f (x₁ ⊔ x₂) y = f x₁ y ⊔ f x₂ y := hf.2.2.1 x₁ x₂ y
theorem IsBinaryPossibilityOp.map_sup_right {f : A → A → A} (hf : IsBinaryPossibilityOp f)
    (x y₁ y₂ : A) : f x (y₁ ⊔ y₂) = f x y₁ ⊔ f x y₂ := hf.2.2.2 x y₁ y₂

/-- Joint monotonicity of a binary possibility operator. -/
theorem IsBinaryPossibilityOp.mono {f : A → A → A} (hf : IsBinaryPossibilityOp f)
    {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : f x₁ y₁ ≤ f x₂ y₂ := by
  have h₁ : f x₁ y₁ ≤ f x₂ y₁ := by
    have h := hf.map_sup_left x₁ x₂ y₁; rw [sup_eq_right.mpr hx] at h; exact h ▸ le_sup_left
  have h₂ : f x₂ y₁ ≤ f x₂ y₂ := by
    have h := hf.map_sup_right x₂ y₁ y₂; rw [sup_eq_right.mpr hy] at h; exact h ▸ le_sup_left
  exact h₁.trans h₂

/-- Curried binary sufficiency operator on `A`: co-normal and converting binary joins to meets. -/
def IsBinarySufficiencyOp (g : A → A → A) : Prop :=
  (∀ y, g ⊥ y = ⊤) ∧ (∀ x, g x ⊥ = ⊤) ∧
    (∀ x₁ x₂ y, g (x₁ ⊔ x₂) y = g x₁ y ⊓ g x₂ y) ∧
    (∀ x y₁ y₂, g x (y₁ ⊔ y₂) = g x y₁ ⊓ g x y₂)
lemma isBinarySufficiencyOp_def (g : A → A → A) :
    IsBinarySufficiencyOp g =
      ((∀ y, g ⊥ y = ⊤) ∧ (∀ x, g x ⊥ = ⊤) ∧
        (∀ x₁ x₂ y, g (x₁ ⊔ x₂) y = g x₁ y ⊓ g x₂ y) ∧
        (∀ x y₁ y₂, g x (y₁ ⊔ y₂) = g x y₁ ⊓ g x y₂)) := Eq.refl _
@[grind =] theorem isBinarySufficiencyOp_iff {g : A → A → A} :
    IsBinarySufficiencyOp g ↔
      (∀ y, g ⊥ y = ⊤) ∧ (∀ x, g x ⊥ = ⊤) ∧
        (∀ x₁ x₂ y, g (x₁ ⊔ x₂) y = g x₁ y ⊓ g x₂ y) ∧
        (∀ x y₁ y₂, g x (y₁ ⊔ y₂) = g x y₁ ⊓ g x y₂) := Iff.rfl

/-- Equivalence between `IsBinarySufficiencyOp g` and `BooleanAlgebra.IsSufficiencyOp` on
`Fin 2 → A`. -/
@[simp] theorem isBinarySufficiencyOp_iff_fin2 {g : A → A → A} :
    IsBinarySufficiencyOp g ↔
      BooleanAlgebra.IsSufficiencyOp (fun x : Fin 2 → A ↦ g (x 0) (x 1)) := by
  rw [← BooleanAlgebra.isPossibilityOp_compl_iff,
    ← isBinaryPossibilityOp_iff_fin2 (f := fun a b ↦ (g a b)ᶜ),
    isBinarySufficiencyOp_iff, isBinaryPossibilityOp_iff]
  refine and_congr (forall_congr' fun _ ↦ compl_eq_bot.symm)
    (and_congr (forall_congr' fun _ ↦ compl_eq_bot.symm)
      (and_congr
        (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
          rw [← compl_inf, compl_inj_iff])
        (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
          rw [← compl_inf, compl_inj_iff])))

theorem IsBinarySufficiencyOp.map_bot_left {g : A → A → A} (hg : IsBinarySufficiencyOp g)
    (y : A) : g ⊥ y = ⊤ := hg.1 y
theorem IsBinarySufficiencyOp.map_bot_right {g : A → A → A} (hg : IsBinarySufficiencyOp g)
    (x : A) : g x ⊥ = ⊤ := hg.2.1 x
theorem IsBinarySufficiencyOp.map_sup_left {g : A → A → A} (hg : IsBinarySufficiencyOp g)
    (x₁ x₂ y : A) : g (x₁ ⊔ x₂) y = g x₁ y ⊓ g x₂ y := hg.2.2.1 x₁ x₂ y
theorem IsBinarySufficiencyOp.map_sup_right {g : A → A → A} (hg : IsBinarySufficiencyOp g)
    (x y₁ y₂ : A) : g x (y₁ ⊔ y₂) = g x y₁ ⊓ g x y₂ := hg.2.2.2 x y₁ y₂

/-- Joint antitonicity of a binary sufficiency operator. -/
theorem IsBinarySufficiencyOp.anti {g : A → A → A} (hg : IsBinarySufficiencyOp g)
    {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : g x₂ y₂ ≤ g x₁ y₁ := by
  have h₁ : g x₂ y₂ ≤ g x₁ y₂ := by
    have h := hg.map_sup_left x₁ x₂ y₂; rw [sup_eq_right.mpr hx] at h; exact h ▸ inf_le_left
  have h₂ : g x₁ y₂ ≤ g x₁ y₁ := by
    have h := hg.map_sup_right x₁ y₁ y₂; rw [sup_eq_right.mpr hy] at h; exact h ▸ inf_le_left
  exact h₁.trans h₂

end BinaryOps

/-- Binary possibility–sufficiency algebra (PS-algebra) structure on a Boolean algebra `A`. -/
@[ext]
structure PSAlgebra (A : Type*) [BooleanAlgebra A] where
  /-- The binary possibility operator $f : A \times A \to A$. -/
  poss : A → A → A
  /-- The binary sufficiency operator $g : A \times A \to A$. -/
  suff : A → A → A
  /-- Normality and binary additivity of `poss`. -/
  isPoss : IsBinaryPossibilityOp poss
  /-- Co-normality and binary co-additivity of `suff`. -/
  isSuff : IsBinarySufficiencyOp suff

section PSAlgebraAPI

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B] (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B)

@[simp, grind =] theorem PSAlgebra.poss_bot_left (y : A) : 𝔄.poss ⊥ y = ⊥ :=
  𝔄.isPoss.map_bot_left y
@[simp, grind =] theorem PSAlgebra.poss_bot_right (x : A) : 𝔄.poss x ⊥ = ⊥ :=
  𝔄.isPoss.map_bot_right x
@[simp, grind =] theorem PSAlgebra.poss_sup_left (x₁ x₂ y : A) :
    𝔄.poss (x₁ ⊔ x₂) y = 𝔄.poss x₁ y ⊔ 𝔄.poss x₂ y := 𝔄.isPoss.map_sup_left x₁ x₂ y
@[simp, grind =] theorem PSAlgebra.poss_sup_right (x y₁ y₂ : A) :
    𝔄.poss x (y₁ ⊔ y₂) = 𝔄.poss x y₁ ⊔ 𝔄.poss x y₂ := 𝔄.isPoss.map_sup_right x y₁ y₂

/-- Joint monotonicity of `PSAlgebra.poss`. -/
theorem PSAlgebra.poss_mono {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    𝔄.poss x₁ y₁ ≤ 𝔄.poss x₂ y₂ := 𝔄.isPoss.mono hx hy

@[simp, grind =] theorem PSAlgebra.suff_bot_left (y : A) : 𝔄.suff ⊥ y = ⊤ :=
  𝔄.isSuff.map_bot_left y
@[simp, grind =] theorem PSAlgebra.suff_bot_right (x : A) : 𝔄.suff x ⊥ = ⊤ :=
  𝔄.isSuff.map_bot_right x
@[simp, grind =] theorem PSAlgebra.suff_sup_left (x₁ x₂ y : A) :
    𝔄.suff (x₁ ⊔ x₂) y = 𝔄.suff x₁ y ⊓ 𝔄.suff x₂ y := 𝔄.isSuff.map_sup_left x₁ x₂ y
@[simp, grind =] theorem PSAlgebra.suff_sup_right (x y₁ y₂ : A) :
    𝔄.suff x (y₁ ⊔ y₂) = 𝔄.suff x y₁ ⊓ 𝔄.suff x y₂ := 𝔄.isSuff.map_sup_right x y₁ y₂

/-- Joint antitonicity of `PSAlgebra.suff`. -/
theorem PSAlgebra.suff_anti {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    𝔄.suff x₂ y₂ ≤ 𝔄.suff x₁ y₁ := 𝔄.isSuff.anti hx hy

/-- Direct product of two binary PS-algebras on `A × B`. -/
def PSAlgebra.prod : PSAlgebra (A × B) where
  poss p q := (𝔄.poss p.1 q.1, 𝔅.poss p.2 q.2)
  suff p q := (𝔄.suff p.1 q.1, 𝔅.suff p.2 q.2)
  isPoss := ⟨fun _ ↦ Prod.ext (by simp) (by simp), fun _ ↦ Prod.ext (by simp) (by simp),
    fun _ _ _ ↦ Prod.ext (by simp) (by simp), fun _ _ _ ↦ Prod.ext (by simp) (by simp)⟩
  isSuff := ⟨fun _ ↦ Prod.ext (by simp) (by simp), fun _ ↦ Prod.ext (by simp) (by simp),
    fun _ _ _ ↦ Prod.ext (by simp) (by simp), fun _ _ _ ↦ Prod.ext (by simp) (by simp)⟩

lemma PSAlgebra.prod_poss_def :
    (𝔄.prod 𝔅).poss = fun p q ↦ (𝔄.poss p.1 q.1, 𝔅.poss p.2 q.2) := Eq.refl _
lemma PSAlgebra.prod_suff_def :
    (𝔄.prod 𝔅).suff = fun p q ↦ (𝔄.suff p.1 q.1, 𝔅.suff p.2 q.2) := Eq.refl _
@[simp, grind =] theorem PSAlgebra.prod_poss_apply (p q : A × B) :
    (𝔄.prod 𝔅).poss p q = (𝔄.poss p.1 q.1, 𝔅.poss p.2 q.2) := Eq.refl _
@[simp, grind =] theorem PSAlgebra.prod_suff_apply (p q : A × B) :
    (𝔄.prod 𝔅).suff p q = (𝔄.suff p.1 q.1, 𝔅.suff p.2 q.2) := Eq.refl _

end PSAlgebraAPI

/-- Homomorphism of binary PS-algebras preserving Boolean operations, `poss`, and `suff`. -/
structure PSHom {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) extends BoundedLatticeHom A B where
  /-- Preservation of `poss`. -/
  map_poss' : ∀ x y : A, toFun (𝔄.poss x y) = 𝔅.poss (toFun x) (toFun y)
  /-- Preservation of `suff`. -/
  map_suff' : ∀ x y : A, toFun (𝔄.suff x y) = 𝔅.suff (toFun x) (toFun y)

section PSHomAPI

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
  {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} {ℭ : PSAlgebra C}

/-- `FunLike` coercion for PS-algebra homomorphisms. -/
instance PSHom.instFunLike : FunLike (PSHom 𝔄 𝔅) A B where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ with | mk f _ _ => cases ψ with | mk g _ _ => congr; exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance for PS-algebra homomorphisms. -/
instance PSHom.instBoundedLatticeHomClass : BoundedLatticeHomClass (PSHom 𝔄 𝔅) A B where
  map_sup φ := φ.map_sup'
  map_inf φ := φ.map_inf'
  map_top φ := φ.map_top'
  map_bot φ := φ.map_bot'

@[ext] theorem PSHom.ext {φ ψ : PSHom 𝔄 𝔅} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

@[simp] theorem PSHom.coe_toBoundedLatticeHom (φ : PSHom 𝔄 𝔅) : ⇑φ.toBoundedLatticeHom = φ :=
  Eq.refl _

theorem PSHom.map_bot (φ : PSHom 𝔄 𝔅) : φ ⊥ = ⊥ := φ.map_bot'
theorem PSHom.map_top (φ : PSHom 𝔄 𝔅) : φ ⊤ = ⊤ := φ.map_top'
theorem PSHom.map_sup (φ : PSHom 𝔄 𝔅) (x y : A) : φ (x ⊔ y) = φ x ⊔ φ y := φ.map_sup' x y
theorem PSHom.map_inf (φ : PSHom 𝔄 𝔅) (x y : A) : φ (x ⊓ y) = φ x ⊓ φ y := φ.map_inf' x y

/-- Every PS-algebra homomorphism preserves Boolean complements. -/
theorem PSHom.map_compl (φ : PSHom 𝔄 𝔅) (x : A) : φ xᶜ = (φ x)ᶜ := _root_.map_compl φ x

@[simp, grind =] theorem PSHom.map_poss (φ : PSHom 𝔄 𝔅) (x y : A) :
    φ (𝔄.poss x y) = 𝔅.poss (φ x) (φ y) := φ.map_poss' x y

@[simp, grind =] theorem PSHom.map_suff (φ : PSHom 𝔄 𝔅) (x y : A) :
    φ (𝔄.suff x y) = 𝔅.suff (φ x) (φ y) := φ.map_suff' x y

/-- Every injective PS-algebra homomorphism reflects and preserves the Boolean order. -/
theorem PSHom.map_le_map_iff_of_injective (φ : PSHom 𝔄 𝔅) (hφ : Function.Injective φ)
    {x y : A} : φ x ≤ φ y ↔ x ≤ y := by
  refine ⟨fun h ↦ le_of_inf_compl_eq_bot (hφ ?_), fun h ↦ OrderHomClass.mono φ h⟩
  rw [φ.map_inf, φ.map_compl, φ.map_bot]
  exact inf_compl_eq_bot_of_le h

/-- Identity homomorphism on a binary PS-algebra. -/
def PSHom.id (𝔄 : PSAlgebra A) : PSHom 𝔄 𝔄 where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_poss' _ _ := rfl
  map_suff' _ _ := rfl

@[simp, grind =] theorem PSHom.id_apply (𝔄 : PSAlgebra A) (x : A) : PSHom.id 𝔄 x = x := Eq.refl _

/-- Composition of binary PS-algebra homomorphisms. -/
def PSHom.comp (ψ : PSHom 𝔅 ℭ) (φ : PSHom 𝔄 𝔅) : PSHom 𝔄 ℭ where
  toBoundedLatticeHom := ψ.toBoundedLatticeHom.comp φ.toBoundedLatticeHom
  map_poss' x y := by simp
  map_suff' x y := by simp

@[simp, grind =] theorem PSHom.comp_apply (ψ : PSHom 𝔅 ℭ) (φ : PSHom 𝔄 𝔅) (x : A) :
    ψ.comp φ x = ψ (φ x) := Eq.refl _

end PSHomAPI

/-- Isomorphism of binary PS-algebras: an order isomorphism of Boolean algebras preserving
`poss` and `suff`. -/
structure PSEquiv {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) extends A ≃o B where
  /-- Preservation of `poss`. -/
  map_poss' : ∀ x y : A, toFun (𝔄.poss x y) = 𝔅.poss (toFun x) (toFun y)
  /-- Preservation of `suff`. -/
  map_suff' : ∀ x y : A, toFun (𝔄.suff x y) = 𝔅.suff (toFun x) (toFun y)

section PSEquivAPI

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
  {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} {ℭ : PSAlgebra C}

/-- `EquivLike` coercion for PS-algebra isomorphisms. -/
instance PSEquiv.instEquivLike : EquivLike (PSEquiv 𝔄 𝔅) A B where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁ with | mk f _ _ => cases e₂ with | mk g _ _ => congr; exact DFunLike.coe_injective h

/-- `OrderIsoClass` instance for PS-algebra isomorphisms. -/
instance PSEquiv.instOrderIsoClass : OrderIsoClass (PSEquiv 𝔄 𝔅) A B where
  map_le_map_iff e := e.toRelIso.map_rel_iff'

@[ext] theorem PSEquiv.ext {e₁ e₂ : PSEquiv 𝔄 𝔅} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `PSHom` of a PS-algebra isomorphism. -/
def PSEquiv.toPSHom (e : PSEquiv 𝔄 𝔅) : PSHom 𝔄 𝔅 where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_poss' := e.map_poss'
  map_suff' := e.map_suff'

@[simp] theorem PSEquiv.coe_toPSHom (e : PSEquiv 𝔄 𝔅) : ⇑e.toPSHom = ⇑e := Eq.refl _
@[simp, grind =] theorem PSEquiv.toPSHom_apply (e : PSEquiv 𝔄 𝔅) (x : A) :
    e.toPSHom x = e x := Eq.refl _
@[simp, grind =] theorem PSEquiv.map_poss (e : PSEquiv 𝔄 𝔅) (x y : A) :
    e (𝔄.poss x y) = 𝔅.poss (e x) (e y) := e.map_poss' x y
@[simp, grind =] theorem PSEquiv.map_suff (e : PSEquiv 𝔄 𝔅) (x y : A) :
    e (𝔄.suff x y) = 𝔅.suff (e x) (e y) := e.map_suff' x y

/-- Every PS-algebra isomorphism preserves Boolean complements. -/
theorem PSEquiv.map_compl (e : PSEquiv 𝔄 𝔅) (x : A) : e xᶜ = (e x)ᶜ := _root_.map_compl e x

theorem PSEquiv.injective (e : PSEquiv 𝔄 𝔅) : Function.Injective e := EquivLike.injective e
theorem PSEquiv.surjective (e : PSEquiv 𝔄 𝔅) : Function.Surjective e := EquivLike.surjective e
theorem PSEquiv.bijective (e : PSEquiv 𝔄 𝔅) : Function.Bijective e := EquivLike.bijective e
theorem PSEquiv.toPSHom_injective (e : PSEquiv 𝔄 𝔅) : Function.Injective e.toPSHom := e.injective

/-- Identity isomorphism of a binary PS-algebra. -/
def PSEquiv.refl (𝔄 : PSAlgebra A) : PSEquiv 𝔄 𝔄 where
  toRelIso := OrderIso.refl A
  map_poss' _ _ := rfl
  map_suff' _ _ := rfl

@[simp, grind =] theorem PSEquiv.refl_apply (𝔄 : PSAlgebra A) (x : A) :
    PSEquiv.refl 𝔄 x = x := Eq.refl _

/-- Inverse isomorphism of a PS-algebra isomorphism. -/
def PSEquiv.symm (e : PSEquiv 𝔄 𝔅) : PSEquiv 𝔅 𝔄 where
  toRelIso := e.toRelIso.symm
  map_poss' x y := e.injective <| by
    change e (e.toRelIso.symm (𝔅.poss x y)) = e (𝔄.poss (e.toRelIso.symm x) (e.toRelIso.symm y))
    rw [e.map_poss]
    exact (e.toRelIso.apply_symm_apply _).trans
      (congrArg₂ 𝔅.poss (e.toRelIso.apply_symm_apply x).symm (e.toRelIso.apply_symm_apply y).symm)
  map_suff' x y := e.injective <| by
    change e (e.toRelIso.symm (𝔅.suff x y)) = e (𝔄.suff (e.toRelIso.symm x) (e.toRelIso.symm y))
    rw [e.map_suff]
    exact (e.toRelIso.apply_symm_apply _).trans
      (congrArg₂ 𝔅.suff (e.toRelIso.apply_symm_apply x).symm (e.toRelIso.apply_symm_apply y).symm)

@[simp, grind =] theorem PSEquiv.symm_apply_apply (e : PSEquiv 𝔄 𝔅) (x : A) :
    e.symm (e x) = x := e.toRelIso.symm_apply_apply x

@[simp, grind =] theorem PSEquiv.apply_symm_apply (e : PSEquiv 𝔄 𝔅) (y : B) :
    e (e.symm y) = y := e.toRelIso.apply_symm_apply y

/-- Composition of PS-algebra isomorphisms. -/
def PSEquiv.trans (e₁ : PSEquiv 𝔄 𝔅) (e₂ : PSEquiv 𝔅 ℭ) : PSEquiv 𝔄 ℭ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_poss' x y := by change e₂ (e₁ (𝔄.poss x y)) = ℭ.poss (e₂ (e₁ x)) (e₂ (e₁ y)); simp
  map_suff' x y := by change e₂ (e₁ (𝔄.suff x y)) = ℭ.suff (e₂ (e₁ x)) (e₂ (e₁ y)); simp

@[simp, grind =] theorem PSEquiv.trans_apply (e₁ : PSEquiv 𝔄 𝔅) (e₂ : PSEquiv 𝔅 ℭ) (x : A) :
    e₁.trans e₂ x = e₂ (e₁ x) := Eq.refl _

/-- Any bijective PS-algebra homomorphism upgrades to a PS-algebra isomorphism. -/
noncomputable def PSEquiv.ofBijective (φ : PSHom 𝔄 𝔅) (hφ : Function.Bijective φ) :
    PSEquiv 𝔄 𝔅 where
  toRelIso :=
    { toEquiv := Equiv.ofBijective φ hφ
      map_rel_iff' := φ.map_le_map_iff_of_injective hφ.1 }
  map_poss' := φ.map_poss
  map_suff' := φ.map_suff

@[simp, grind =] theorem PSEquiv.ofBijective_apply (φ : PSHom 𝔄 𝔅) (hφ : Function.Bijective φ)
    (x : A) : PSEquiv.ofBijective φ hφ x = φ x := Eq.refl _

end PSEquivAPI

/-- Subalgebra of a binary PS-algebra `𝔄`: a Boolean subalgebra closed under `poss` and `suff`. -/
structure PSSubalgebra {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    extends BooleanSubalgebra A where
  /-- Closure of `carrier` under `𝔄.poss`. -/
  poss_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → 𝔄.poss x y ∈ carrier
  /-- Closure of `carrier` under `𝔄.suff`. -/
  suff_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → 𝔄.suff x y ∈ carrier

section PSSubalgebraAPI

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
  {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B}

/-- `SetLike` instance for PS-subalgebras. -/
instance PSSubalgebra.instSetLike : SetLike (PSSubalgebra 𝔄) A where
  coe S := S.toBooleanSubalgebra
  coe_injective S₁ S₂ h := by
    cases S₁ with | mk B₁ _ _ => cases S₂ with | mk B₂ _ _ => congr; exact SetLike.coe_injective h

@[ext] theorem PSSubalgebra.ext {S₁ S₂ : PSSubalgebra 𝔄} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp] theorem PSSubalgebra.mem_toBooleanSubalgebra (S : PSSubalgebra 𝔄) {x : A} :
    x ∈ S.toBooleanSubalgebra ↔ x ∈ S := Iff.rfl

theorem PSSubalgebra.poss_mem (S : PSSubalgebra 𝔄) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    𝔄.poss x y ∈ S := S.poss_mem' hx hy

theorem PSSubalgebra.suff_mem (S : PSSubalgebra 𝔄) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    𝔄.suff x y ∈ S := S.suff_mem' hx hy

theorem PSSubalgebra.bot_mem (S : PSSubalgebra 𝔄) : (⊥ : A) ∈ S := S.toBooleanSubalgebra.bot_mem
theorem PSSubalgebra.top_mem (S : PSSubalgebra 𝔄) : (⊤ : A) ∈ S := S.toBooleanSubalgebra.top_mem

theorem PSSubalgebra.sup_mem (S : PSSubalgebra 𝔄) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S := S.toBooleanSubalgebra.sup_mem hx hy

theorem PSSubalgebra.inf_mem (S : PSSubalgebra 𝔄) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊓ y ∈ S := S.toBooleanSubalgebra.inf_mem hx hy

theorem PSSubalgebra.compl_mem (S : PSSubalgebra 𝔄) {x : A} (hx : x ∈ S) : xᶜ ∈ S :=
  S.toBooleanSubalgebra.compl_mem hx

/-- Inherited Boolean algebra structure on the subtype of a `PSSubalgebra`. -/
instance PSSubalgebra.instBooleanAlgebra (S : PSSubalgebra 𝔄) : BooleanAlgebra S :=
  BooleanSubalgebra.instBooleanAlgebraCoe S.toBooleanSubalgebra

@[simp] theorem PSSubalgebra.coe_bot (S : PSSubalgebra 𝔄) : (↑(⊥ : ↥S) : A) = ⊥ := Eq.refl _
@[simp] theorem PSSubalgebra.coe_top (S : PSSubalgebra 𝔄) : (↑(⊤ : ↥S) : A) = ⊤ := Eq.refl _
@[simp] theorem PSSubalgebra.coe_sup (S : PSSubalgebra 𝔄) (x y : ↥S) :
    (↑(x ⊔ y) : A) = ↑x ⊔ ↑y := Eq.refl _
@[simp] theorem PSSubalgebra.coe_inf (S : PSSubalgebra 𝔄) (x y : ↥S) :
    (↑(x ⊓ y) : A) = ↑x ⊓ ↑y := Eq.refl _
@[simp] theorem PSSubalgebra.coe_compl (S : PSSubalgebra 𝔄) (x : ↥S) :
    (↑xᶜ : A) = (↑x : A)ᶜ := Eq.refl _

/-- Every PS-subalgebra of a nontrivial Boolean algebra is nontrivial. -/
instance PSSubalgebra.instNontrivial [Nontrivial A] (S : PSSubalgebra 𝔄) : Nontrivial S :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subtype.val h)⟩⟩

/-- Inherited binary PS-algebra structure on a `PSSubalgebra`. -/
def PSSubalgebra.toPSAlgebra (S : PSSubalgebra 𝔄) : PSAlgebra S where
  poss x y := ⟨𝔄.poss x.1 y.1, S.poss_mem x.2 y.2⟩
  suff x y := ⟨𝔄.suff x.1 y.1, S.suff_mem x.2 y.2⟩
  isPoss := ⟨fun _ ↦ Subtype.ext (𝔄.poss_bot_left _), fun _ ↦ Subtype.ext (𝔄.poss_bot_right _),
    fun _ _ _ ↦ Subtype.ext (𝔄.poss_sup_left ..), fun _ _ _ ↦ Subtype.ext (𝔄.poss_sup_right ..)⟩
  isSuff := ⟨fun _ ↦ Subtype.ext (𝔄.suff_bot_left _), fun _ ↦ Subtype.ext (𝔄.suff_bot_right _),
    fun _ _ _ ↦ Subtype.ext (𝔄.suff_sup_left ..), fun _ _ _ ↦ Subtype.ext (𝔄.suff_sup_right ..)⟩

@[simp, grind =] theorem PSSubalgebra.coe_toPSAlgebra_poss (S : PSSubalgebra 𝔄) (x y : S) :
    ((S.toPSAlgebra.poss x y : S) : A) = 𝔄.poss x y := Eq.refl _

@[simp, grind =] theorem PSSubalgebra.coe_toPSAlgebra_suff (S : PSSubalgebra 𝔄) (x y : S) :
    ((S.toPSAlgebra.suff x y : S) : A) = 𝔄.suff x y := Eq.refl _

/-- Canonical inclusion homomorphism from a `PSSubalgebra` into its ambient PS-algebra. -/
def PSSubalgebra.subtypeHom (S : PSSubalgebra 𝔄) : PSHom S.toPSAlgebra 𝔄 where
  toBoundedLatticeHom := S.toBooleanSubalgebra.subtype
  map_poss' _ _ := rfl
  map_suff' _ _ := rfl

@[simp, grind =] theorem PSSubalgebra.subtypeHom_apply (S : PSSubalgebra 𝔄) (x : S) :
    S.subtypeHom x = x := Eq.refl _

/-- The inclusion homomorphism of any `PSSubalgebra` is injective. -/
theorem PSSubalgebra.subtypeHom_injective (S : PSSubalgebra 𝔄) :
    Function.Injective S.subtypeHom := Subtype.val_injective

/-- Image PS-subalgebra of a PS-algebra homomorphism `φ : PSHom 𝔄 𝔅`. -/
def PSSubalgebra.range (φ : PSHom 𝔄 𝔅) : PSSubalgebra 𝔅 where
  toBooleanSubalgebra :=
    { carrier := Set.range φ
      supClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, φ.map_sup x y⟩
      infClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, φ.map_inf x y⟩
      compl_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨xᶜ, φ.map_compl x⟩
      bot_mem' := ⟨⊥, φ.map_bot⟩ }
  poss_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨𝔄.poss x y, φ.map_poss x y⟩
  suff_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨𝔄.suff x y, φ.map_suff x y⟩

@[simp, grind =] theorem PSSubalgebra.mem_range_iff {φ : PSHom 𝔄 𝔅} {y : B} :
    y ∈ PSSubalgebra.range φ ↔ ∃ x : A, φ x = y := Iff.rfl

/-- Any injective PS-algebra homomorphism induces an isomorphism onto `PSSubalgebra.range φ`. -/
noncomputable def PSSubalgebra.equivRangeOfInjective (φ : PSHom 𝔄 𝔅)
    (hφ : Function.Injective φ) : PSEquiv 𝔄 (PSSubalgebra.range φ).toPSAlgebra :=
  PSEquiv.ofBijective
    { toFun := fun x ↦ ⟨φ x, ⟨x, rfl⟩⟩
      map_sup' := fun x y ↦ Subtype.ext (φ.map_sup x y)
      map_inf' := fun x y ↦ Subtype.ext (φ.map_inf x y)
      map_top' := Subtype.ext φ.map_top
      map_bot' := Subtype.ext φ.map_bot
      map_poss' := fun x y ↦ Subtype.ext (φ.map_poss x y)
      map_suff' := fun x y ↦ Subtype.ext (φ.map_suff x y) }
    ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem PSSubalgebra.coe_equivRangeOfInjective_apply (φ : PSHom 𝔄 𝔅)
    (hφ : Function.Injective φ) (x : A) :
    ((PSSubalgebra.equivRangeOfInjective φ hφ x : PSSubalgebra.range φ) : B) = φ x := Eq.refl _

end PSSubalgebraAPI

end BinaryPSAlgebra

/-! ### Section 3: Betweenness relations and 3-frames -/

section BetweennessRelations

variable {U : Type*}

/-- Reflexivity axiom `(BT0)` for a ternary relation `B`: `∀ a, B a a a`. -/
def BT0 (B : U → U → U → Prop) : Prop := ∀ a : U, B a a a
lemma bt0_def (B : U → U → U → Prop) : BT0 B = (∀ a : U, B a a a) := Eq.refl _
@[simp, grind =] theorem bt0_iff {B : U → U → U → Prop} : BT0 B ↔ ∀ a : U, B a a a := Iff.rfl

/-- Endpoint symmetry axiom `(BT1)` for a ternary relation `B`: `∀ a b c, B a b c → B c b a`. -/
def BT1 (B : U → U → U → Prop) : Prop := ∀ a b c : U, B a b c → B c b a
lemma bt1_def (B : U → U → U → Prop) : BT1 B = (∀ a b c : U, B a b c → B c b a) := Eq.refl _
@[simp, grind =] theorem bt1_iff {B : U → U → U → Prop} :
    BT1 B ↔ ∀ a b c : U, B a b c → B c b a := Iff.rfl

/-- Left-degeneracy axiom `(BT2)` for a ternary relation `B`: `∀ a b c, B a b c → B a a b`. -/
def BT2 (B : U → U → U → Prop) : Prop := ∀ a b c : U, B a b c → B a a b
lemma bt2_def (B : U → U → U → Prop) : BT2 B = (∀ a b c : U, B a b c → B a a b) := Eq.refl _
@[simp, grind =] theorem bt2_iff {B : U → U → U → Prop} :
    BT2 B ↔ ∀ a b c : U, B a b c → B a a b := Iff.rfl

/-- Antisymmetry axiom `(BT3)` for a ternary relation `B`:
`∀ a b c, B a b c → B a c b → b = c`. -/
def BT3 (B : U → U → U → Prop) : Prop := ∀ a b c : U, B a b c → B a c b → b = c
lemma bt3_def (B : U → U → U → Prop) :
    BT3 B = (∀ a b c : U, B a b c → B a c b → b = c) := Eq.refl _
@[simp, grind =] theorem bt3_iff {B : U → U → U → Prop} :
    BT3 B ↔ ∀ a b c : U, B a b c → B a c b → b = c := Iff.rfl

/-- Weak identity axiom `(BTW)` for a ternary relation `B`: `∀ a b, B a b a → a = b`. -/
def BTW (B : U → U → U → Prop) : Prop := ∀ a b : U, B a b a → a = b
lemma btw_def (B : U → U → U → Prop) : BTW B = (∀ a b : U, B a b a → a = b) := Eq.refl _
@[simp, grind =] theorem btw_iff {B : U → U → U → Prop} :
    BTW B ↔ ∀ a b : U, B a b a → a = b := Iff.rfl

/-- Strong left-reflexivity axiom `(BT2s)` for a ternary relation `B`: `∀ a b, B a a b`. -/
def BT2s (B : U → U → U → Prop) : Prop := ∀ a b : U, B a a b
lemma bt2s_def (B : U → U → U → Prop) : BT2s B = (∀ a b : U, B a a b) := Eq.refl _
@[simp, grind =] theorem bt2s_iff {B : U → U → U → Prop} : BT2s B ↔ ∀ a b : U, B a a b := Iff.rfl

/-- `(BT2s)` implies `(BT0)`. -/
theorem BT2s.bt0 {B : U → U → U → Prop} (h : BT2s B) : BT0 B := fun a ↦ h a a

/-- `(BT2s)` implies `(BT2)`. -/
theorem BT2s.bt2 {B : U → U → U → Prop} (h : BT2s B) : BT2 B := fun a b _ _ ↦ h a b

/-- Under symmetry `(BT1)`, `(BT2s)` is equivalent to right-reflexivity `∀ a b, B a b b`. -/
theorem bt2s_iff_right_of_bt1 {B : U → U → U → Prop} (hBT1 : BT1 B) :
    BT2s B ↔ ∀ a b : U, B a b b :=
  ⟨fun h a b ↦ hBT1 b b a (h b a), fun h a b ↦ hBT1 b a a (h b a)⟩

/-- Pairwise distinctness predicate `#⟨a, b, c⟩` on triples in `U`. -/
def PairwiseDistinct3 (a b c : U) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c
lemma pairwiseDistinct3_def (a b c : U) :
    PairwiseDistinct3 a b c = (a ≠ b ∧ b ≠ c ∧ a ≠ c) := Eq.refl _
@[simp, grind =] theorem pairwiseDistinct3_iff {a b c : U} :
    PairwiseDistinct3 a b c ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c := Iff.rfl

/-- `{a, b, c}` has cardinality `3` if and only if `a, b, c` are pairwise distinct. -/
theorem ncard_triple_eq_three_iff {a b c : U} :
    ({a, b, c} : Set U).ncard = 3 ↔ PairwiseDistinct3 a b c := by
  rw [pairwiseDistinct3_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hab, hbc, hac⟩ ↦ ?_⟩
  · rintro rfl
    have heq : ({a, a, c} : Set U) = insert a {c} := by ext; simp
    rw [heq] at h
    have hle : (insert a {c} : Set U).ncard ≤ 2 := (Set.ncard_insert_le a {c}).trans_eq (by simp)
    omega
  · rintro rfl
    have heq : ({a, b, b} : Set U) = insert a {b} := by ext; simp
    rw [heq] at h
    have hle : (insert a {b} : Set U).ncard ≤ 2 := (Set.ncard_insert_le a {b}).trans_eq (by simp)
    omega
  · rintro rfl
    have heq : ({a, b, a} : Set U) = insert a {b} := by ext; simp [or_comm]
    rw [heq] at h
    have hle : (insert a {b} : Set U).ncard ≤ 2 := (Set.ncard_insert_le a {b}).trans_eq (by simp)
    omega
  · rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- Condition `(C)` on a ternary relation `B`: for pairwise distinct `a, b, c`, at least one of
`B a b c` and `B a c b` fails. -/
def CondC (B : U → U → U → Prop) : Prop :=
  ∀ a b c : U, PairwiseDistinct3 a b c → ¬ B a b c ∨ ¬ B a c b
lemma condC_def (B : U → U → U → Prop) :
    CondC B = (∀ a b c : U, PairwiseDistinct3 a b c → ¬ B a b c ∨ ¬ B a c b) := Eq.refl _
@[simp, grind =] theorem condC_iff {B : U → U → U → Prop} :
    CondC B ↔ ∀ a b c : U, PairwiseDistinct3 a b c → ¬ B a b c ∨ ¬ B a c b := Iff.rfl

/-- Predicate asserting that `B` is a betweenness relation (`BT0`, `BT1`, `BT2`, `BT3`). -/
def IsBetweennessRel (B : U → U → U → Prop) : Prop := BT0 B ∧ BT1 B ∧ BT2 B ∧ BT3 B
lemma isBetweennessRel_def (B : U → U → U → Prop) :
    IsBetweennessRel B = (BT0 B ∧ BT1 B ∧ BT2 B ∧ BT3 B) := Eq.refl _
@[simp, grind =] theorem isBetweennessRel_iff {B : U → U → U → Prop} :
    IsBetweennessRel B ↔ BT0 B ∧ BT1 B ∧ BT2 B ∧ BT3 B := Iff.rfl

/-- Predicate asserting that `B` is a weak betweenness relation (`BT0`, `BT1`, `BT2`, `BTW`). -/
def IsWeakBetweennessRel (B : U → U → U → Prop) : Prop := BT0 B ∧ BT1 B ∧ BT2 B ∧ BTW B
lemma isWeakBetweennessRel_def (B : U → U → U → Prop) :
    IsWeakBetweennessRel B = (BT0 B ∧ BT1 B ∧ BT2 B ∧ BTW B) := Eq.refl _
@[simp, grind =] theorem isWeakBetweennessRel_iff {B : U → U → U → Prop} :
    IsWeakBetweennessRel B ↔ BT0 B ∧ BT1 B ∧ BT2 B ∧ BTW B := Iff.rfl

/-- Predicate asserting that `B` is a strong betweenness relation (`BT0 ∧ BT1 ∧ BT2s ∧ BT3`). -/
def IsStrongBetweennessRel (B : U → U → U → Prop) : Prop := BT0 B ∧ BT1 B ∧ BT2s B ∧ BT3 B
lemma isStrongBetweennessRel_def (B : U → U → U → Prop) :
    IsStrongBetweennessRel B = (BT0 B ∧ BT1 B ∧ BT2s B ∧ BT3 B) := Eq.refl _
@[simp, grind =] theorem isStrongBetweennessRel_iff {B : U → U → U → Prop} :
    IsStrongBetweennessRel B ↔ BT0 B ∧ BT1 B ∧ BT2s B ∧ BT3 B := Iff.rfl

/-- Every strong betweenness relation is a betweenness relation. -/
theorem IsStrongBetweennessRel.isBetweennessRel {B : U → U → U → Prop}
    (h : IsStrongBetweennessRel B) : IsBetweennessRel B :=
  ⟨h.1, h.2.1, h.2.2.1.bt2, h.2.2.2⟩

/-- In the presence of `(BT2)`, `(BT3)` holds if and only if both `(BTW)` and `(C)` hold. -/
theorem prop_B_is_weak_B {B : U → U → U → Prop} (hBT2 : BT2 B) :
    BT3 B ↔ BTW B ∧ CondC B := by
  refine ⟨fun hBT3 ↦ ⟨fun a b hab ↦ hBT3 a a b (hBT2 a b a hab) hab, fun a b c hd ↦ ?_⟩,
    fun ⟨hBTW, hC⟩ a b c h1 h2 ↦ ?_⟩
  · by_contra hnot; push Not at hnot; exact hd.2.1 (hBT3 a b c hnot.1 hnot.2)
  · by_cases hbc : b = c
    · exact hbc
    · by_cases hab : a = b
      · subst hab; exact hBTW a c h2
      · by_cases hac : a = c
        · subst hac; exact (hBTW a b h1).symm
        · exact (hC a b c ⟨hab, hbc, hac⟩).elim (fun h ↦ absurd h1 h) (fun h ↦ absurd h2 h)

/-- Every betweenness relation is a weak betweenness relation. -/
theorem IsBetweennessRel.isWeakBetweennessRel {B : U → U → U → Prop} (h : IsBetweennessRel B) :
    IsWeakBetweennessRel B :=
  ⟨h.1, h.2.1, h.2.2.1, ((prop_B_is_weak_B h.2.2.1).mp h.2.2.2).1⟩

/-- Concrete ternary relation on `Fin 3` separating weak betweenness `(BTW)` from `(BT3)`. -/
def exWnot3Rel (a b c : Fin 3) : Prop :=
  (a = b ∧ b = c) ∨ a = b ∨ b = c ∨
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0)

lemma exWnot3Rel_def (a b c : Fin 3) :
    exWnot3Rel a b c =
      ((a = b ∧ b = c) ∨ a = b ∨ b = c ∨
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0)) := Eq.refl _

@[simp, grind =] theorem exWnot3Rel_iff {a b c : Fin 3} :
    exWnot3Rel a b c ↔
      (a = b ∧ b = c) ∨ a = b ∨ b = c ∨
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) := Iff.rfl

/-- `exWnot3Rel` is a weak betweenness relation on `Fin 3`. -/
theorem exWnot3Rel_isWeakBetweennessRel : IsWeakBetweennessRel exWnot3Rel := by
  refine ⟨fun a ↦ Or.inl ⟨rfl, rfl⟩, fun a b c h ↦ ?_, fun a b _ _ ↦ Or.inr (Or.inl rfl),
    fun a b h ↦ ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | rfl | rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  · rcases h with ⟨rfl, _⟩ | rfl | hba | ⟨ha0, _, ha2⟩ | ⟨ha2, _, ha0⟩ |
      ⟨ha0, _, ha1⟩ | ⟨ha1, _, ha0⟩
    · rfl
    · rfl
    · exact hba.symm
    · exact absurd (ha0.symm.trans ha2) (by decide)
    · exact absurd (ha2.symm.trans ha0) (by decide)
    · exact absurd (ha0.symm.trans ha1) (by decide)
    · exact absurd (ha1.symm.trans ha0) (by decide)

/-- `exWnot3Rel` fails `(BT3)` since both `(0, 1, 2)` and `(0, 2, 1)` belong to `exWnot3Rel`. -/
theorem exWnot3Rel_not_BT3 : ¬ BT3 exWnot3Rel := fun h ↦
  absurd (h 0 1 2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) (by decide)

end BetweennessRelations

/-! ### Sections 5–8: Complex PS-algebras, betweenness algebras, and canonical frames -/

section ComplexOperators

variable {U : Type*}

/-- Middle-slot possibility complex operator $\langle B \rangle(X, Y)$ of a ternary relation. -/
def possBetw (B : U → U → U → Prop) (X Y : Set U) : Set U :=
  {u : U | ∃ x ∈ X, ∃ y ∈ Y, B x u y}

lemma possBetw_def (B : U → U → U → Prop) (X Y : Set U) :
    possBetw B X Y = {u : U | ∃ x ∈ X, ∃ y ∈ Y, B x u y} := Eq.refl _

@[simp, grind =] theorem mem_possBetw_iff {B : U → U → U → Prop} {X Y : Set U} {u : U} :
    u ∈ possBetw B X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, B x u y := Iff.rfl

/-- `possBetw B` is a binary possibility operator on `Set U`. -/
theorem isBinaryPossibilityOp_possBetw (B : U → U → U → Prop) :
    IsBinaryPossibilityOp (possBetw B) := by
  rw [isBinaryPossibilityOp_iff]
  refine ⟨fun Y ↦ by ext u; simp, fun X ↦ by ext u; simp,
    fun X₁ X₂ Y ↦ by ext u; simp [or_and_right, exists_or], fun X Y₁ Y₂ ↦ ?_⟩
  ext u
  simp only [Set.mem_union, mem_possBetw_iff]
  exact ⟨fun ⟨x, hx, y, hy, hB⟩ ↦
      hy.elim (fun h1 ↦ Or.inl ⟨x, hx, y, h1, hB⟩) (fun h2 ↦ Or.inr ⟨x, hx, y, h2, hB⟩),
    fun h ↦ h.elim (fun ⟨x, hx, y, hy, hB⟩ ↦ ⟨x, hx, y, Or.inl hy, hB⟩)
      (fun ⟨x, hx, y, hy, hB⟩ ↦ ⟨x, hx, y, Or.inr hy, hB⟩)⟩

/-- Middle-slot sufficiency complex operator $\llbracket B \rrbracket(X, Y)$ of a ternary
relation. -/
def suffBetw (B : U → U → U → Prop) (X Y : Set U) : Set U :=
  {u : U | ∀ x ∈ X, ∀ y ∈ Y, B x u y}

lemma suffBetw_def (B : U → U → U → Prop) (X Y : Set U) :
    suffBetw B X Y = {u : U | ∀ x ∈ X, ∀ y ∈ Y, B x u y} := Eq.refl _

@[simp, grind =] theorem mem_suffBetw_iff {B : U → U → U → Prop} {X Y : Set U} {u : U} :
    u ∈ suffBetw B X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, B x u y := Iff.rfl

/-- `suffBetw B` is a binary sufficiency operator on `Set U`. -/
theorem isBinarySufficiencyOp_suffBetw (B : U → U → U → Prop) :
    IsBinarySufficiencyOp (suffBetw B) := by
  rw [isBinarySufficiencyOp_iff]
  refine ⟨fun Y ↦ by ext u; simp, fun X ↦ by ext u; simp, fun X₁ X₂ Y ↦ ?_, fun X Y₁ Y₂ ↦ ?_⟩
  · ext u; simp only [Set.mem_union, Set.mem_inter_iff, mem_suffBetw_iff]
    exact ⟨fun h ↦ ⟨fun x hx y hy ↦ h x (Or.inl hx) y hy, fun x hx y hy ↦ h x (Or.inr hx) y hy⟩,
      fun ⟨h₁, h₂⟩ x hx y hy ↦ hx.elim (fun hx₁ ↦ h₁ x hx₁ y hy) (fun hx₂ ↦ h₂ x hx₂ y hy)⟩
  · ext u; simp only [Set.mem_union, Set.mem_inter_iff, mem_suffBetw_iff]
    exact ⟨fun h ↦ ⟨fun x hx y hy ↦ h x hx y (Or.inl hy), fun x hx y hy ↦ h x hx y (Or.inr hy)⟩,
      fun ⟨h₁, h₂⟩ x hx y hy ↦ hy.elim (fun hy₁ ↦ h₁ x hx y hy₁) (fun hy₂ ↦ h₂ x hx y hy₂)⟩

/-- Full binary PS-complex algebra `(Set U, possBetw Q, suffBetw S)` of a two-relation 3-frame. -/
def twoRelComplexPS (Q S : U → U → U → Prop) : PSAlgebra (Set U) where
  poss := possBetw Q
  suff := suffBetw S
  isPoss := isBinaryPossibilityOp_possBetw Q
  isSuff := isBinarySufficiencyOp_suffBetw S

lemma twoRelComplexPS_def (Q S : U → U → U → Prop) :
    twoRelComplexPS Q S = ⟨possBetw Q, suffBetw S, isBinaryPossibilityOp_possBetw Q,
      isBinarySufficiencyOp_suffBetw S⟩ := Eq.refl _

@[simp, grind =] theorem twoRelComplexPS_poss (Q S : U → U → U → Prop) :
    (twoRelComplexPS Q S).poss = possBetw Q := Eq.refl _

@[simp, grind =] theorem twoRelComplexPS_suff (Q S : U → U → U → Prop) :
    (twoRelComplexPS Q S).suff = suffBetw S := Eq.refl _

/-- Full binary PS-complex algebra $\mathfrak{Cm}^{ps}(\mathfrak{F})$ of a 3-frame `(U, B)`. -/
def fullComplexPS (B : U → U → U → Prop) : PSAlgebra (Set U) := twoRelComplexPS B B

lemma fullComplexPS_def (B : U → U → U → Prop) :
    fullComplexPS B = twoRelComplexPS B B := Eq.refl _

@[simp, grind =] theorem fullComplexPS_poss (B : U → U → U → Prop) :
    (fullComplexPS B).poss = possBetw B := Eq.refl _

@[simp, grind =] theorem fullComplexPS_suff (B : U → U → U → Prop) :
    (fullComplexPS B).suff = suffBetw B := Eq.refl _

end ComplexOperators

section AbstractBetweenness

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- Algebraic reflexivity axiom `(ABT0)`: `∀ x, x ≤ f(x, x)`. -/
def ABT0 (𝔄 : PSAlgebra A) : Prop := ∀ x : A, x ≤ 𝔄.poss x x
lemma abt0_def (𝔄 : PSAlgebra A) : ABT0 𝔄 = (∀ x : A, x ≤ 𝔄.poss x x) := Eq.refl _
@[simp, grind =] theorem abt0_iff {𝔄 : PSAlgebra A} :
    ABT0 𝔄 ↔ ∀ x : A, x ≤ 𝔄.poss x x := Iff.rfl

/-- `(ABT0)` is equivalent to `∀ x y, x ⊓ y ≤ f(x, y)`. -/
theorem abt0_iff_inf_le_poss (𝔄 : PSAlgebra A) : ABT0 𝔄 ↔ ∀ x y : A, x ⊓ y ≤ 𝔄.poss x y :=
  ⟨fun h x y ↦ (h (x ⊓ y)).trans (𝔄.poss_mono inf_le_left inf_le_right),
    fun h x ↦ by simpa using h x x⟩

/-- Algebraic possibility symmetry axiom `(ABT1_f)`: `∀ x y, f(x, y) ≤ f(y, x)`. -/
def ABT1f (𝔄 : PSAlgebra A) : Prop := ∀ x y : A, 𝔄.poss x y ≤ 𝔄.poss y x
lemma abt1f_def (𝔄 : PSAlgebra A) : ABT1f 𝔄 = (∀ x y : A, 𝔄.poss x y ≤ 𝔄.poss y x) := Eq.refl _
@[simp, grind =] theorem abt1f_iff {𝔄 : PSAlgebra A} :
    ABT1f 𝔄 ↔ ∀ x y : A, 𝔄.poss x y ≤ 𝔄.poss y x := Iff.rfl

/-- Algebraic sufficiency symmetry axiom `(ABT1_g)`: `∀ x y, g(x, y) ≤ g(y, x)`. -/
def ABT1g (𝔄 : PSAlgebra A) : Prop := ∀ x y : A, 𝔄.suff x y ≤ 𝔄.suff y x
lemma abt1g_def (𝔄 : PSAlgebra A) : ABT1g 𝔄 = (∀ x y : A, 𝔄.suff x y ≤ 𝔄.suff y x) := Eq.refl _
@[simp, grind =] theorem abt1g_iff {𝔄 : PSAlgebra A} :
    ABT1g 𝔄 ↔ ∀ x y : A, 𝔄.suff x y ≤ 𝔄.suff y x := Iff.rfl

/-- Algebraic left-degeneracy axiom `(ABT2)`: `∀ x y z, y ⊓ f(x, z) ≤ f(x ⊓ f(x, y), z)`. -/
def ABT2 (𝔄 : PSAlgebra A) : Prop := ∀ x y z : A, y ⊓ 𝔄.poss x z ≤ 𝔄.poss (x ⊓ 𝔄.poss x y) z
lemma abt2_def (𝔄 : PSAlgebra A) :
    ABT2 𝔄 = (∀ x y z : A, y ⊓ 𝔄.poss x z ≤ 𝔄.poss (x ⊓ 𝔄.poss x y) z) := Eq.refl _
@[simp, grind =] theorem abt2_iff {𝔄 : PSAlgebra A} :
    ABT2 𝔄 ↔ ∀ x y z : A, y ⊓ 𝔄.poss x z ≤ 𝔄.poss (x ⊓ 𝔄.poss x y) z := Iff.rfl

/-- Algebraic antisymmetry axiom `(ABT3)`: `∀ x y, f(x, g(x, yᶜ) ⊓ y) ≤ y`. -/
def ABT3 (𝔄 : PSAlgebra A) : Prop := ∀ x y : A, 𝔄.poss x (𝔄.suff x yᶜ ⊓ y) ≤ y
lemma abt3_def (𝔄 : PSAlgebra A) :
    ABT3 𝔄 = (∀ x y : A, 𝔄.poss x (𝔄.suff x yᶜ ⊓ y) ≤ y) := Eq.refl _
@[simp, grind =] theorem abt3_iff {𝔄 : PSAlgebra A} :
    ABT3 𝔄 ↔ ∀ x y : A, 𝔄.poss x (𝔄.suff x yᶜ ⊓ y) ≤ y := Iff.rfl

/-- Binary weak mixed algebra axiom `(wMIA)`: `∀ x y, x ≠ ⊥ → y ≠ ⊥ → g(x, y) ≤ f(x, y)`. -/
def wMIA (𝔄 : PSAlgebra A) : Prop := ∀ x y : A, x ≠ ⊥ → y ≠ ⊥ → 𝔄.suff x y ≤ 𝔄.poss x y
lemma wMIA_def (𝔄 : PSAlgebra A) :
    wMIA 𝔄 = (∀ x y : A, x ≠ ⊥ → y ≠ ⊥ → 𝔄.suff x y ≤ 𝔄.poss x y) := Eq.refl _
@[simp, grind =] theorem wMIA_iff {𝔄 : PSAlgebra A} :
    wMIA 𝔄 ↔ ∀ x y : A, x ≠ ⊥ → y ≠ ⊥ → 𝔄.suff x y ≤ 𝔄.poss x y := Iff.rfl

/-- Algebraic weak betweenness axiom `(ABTW)`: `∀ a, a ≠ ⊥ → g(a, a) ≤ a`. -/
def ABTW (𝔄 : PSAlgebra A) : Prop := ∀ a : A, a ≠ ⊥ → 𝔄.suff a a ≤ a
lemma abtw_def (𝔄 : PSAlgebra A) : ABTW 𝔄 = (∀ a : A, a ≠ ⊥ → 𝔄.suff a a ≤ a) := Eq.refl _
@[simp, grind =] theorem abtw_iff {𝔄 : PSAlgebra A} :
    ABTW 𝔄 ↔ ∀ a : A, a ≠ ⊥ → 𝔄.suff a a ≤ a := Iff.rfl

/-- Algebraic strong betweenness axiom `(ABT2^s)`: `∀ a b, b ≠ ⊥ → a ≤ f(a, b)`. -/
def ABT2s (𝔄 : PSAlgebra A) : Prop := ∀ a b : A, b ≠ ⊥ → a ≤ 𝔄.poss a b
lemma abt2s_def (𝔄 : PSAlgebra A) : ABT2s 𝔄 = (∀ a b : A, b ≠ ⊥ → a ≤ 𝔄.poss a b) := Eq.refl _
@[simp, grind =] theorem abt2s_iff {𝔄 : PSAlgebra A} :
    ABT2s 𝔄 ↔ ∀ a b : A, b ≠ ⊥ → a ≤ 𝔄.poss a b := Iff.rfl

/-- Intersecting weak mixed algebra condition `∀ a b, a ⊓ b ≠ ⊥ → g(a, b) ≤ f(a, b)`. -/
def cond5ForD (𝔄 : PSAlgebra A) : Prop := ∀ a b : A, a ⊓ b ≠ ⊥ → 𝔄.suff a b ≤ 𝔄.poss a b
lemma cond5ForD_def (𝔄 : PSAlgebra A) :
    cond5ForD 𝔄 = (∀ a b : A, a ⊓ b ≠ ⊥ → 𝔄.suff a b ≤ 𝔄.poss a b) := Eq.refl _
@[simp, grind =] theorem cond5ForD_iff {𝔄 : PSAlgebra A} :
    cond5ForD 𝔄 ↔ ∀ a b : A, a ⊓ b ≠ ⊥ → 𝔄.suff a b ≤ 𝔄.poss a b := Iff.rfl

/-- Predicate asserting that `𝔄` is a betweenness algebra (b-algebra). -/
def IsBetweennessAlgebra (𝔄 : PSAlgebra A) : Prop :=
  ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄
lemma isBetweennessAlgebra_def (𝔄 : PSAlgebra A) :
    IsBetweennessAlgebra 𝔄 =
      (ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄) := Eq.refl _
@[simp, grind =] theorem isBetweennessAlgebra_iff {𝔄 : PSAlgebra A} :
    IsBetweennessAlgebra 𝔄 ↔
      ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄 := Iff.rfl

/-- Predicate asserting that `𝔄` is a weak betweenness algebra. -/
def IsWeakBetweennessAlgebra (𝔄 : PSAlgebra A) : Prop :=
  ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABTW 𝔄
lemma isWeakBetweennessAlgebra_def (𝔄 : PSAlgebra A) :
    IsWeakBetweennessAlgebra 𝔄 = (ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABTW 𝔄) := Eq.refl _
@[simp, grind =] theorem isWeakBetweennessAlgebra_iff {𝔄 : PSAlgebra A} :
    IsWeakBetweennessAlgebra 𝔄 ↔ ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABTW 𝔄 := Iff.rfl

/-- Repaired strong betweenness algebra predicate including both `ABT1f` and `ABT1g`. -/
def IsStrongBetweennessAlgebra (𝔄 : PSAlgebra A) : Prop :=
  ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄
lemma isStrongBetweennessAlgebra_def (𝔄 : PSAlgebra A) :
    IsStrongBetweennessAlgebra 𝔄 = (ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄) := Eq.refl _
@[simp, grind =] theorem isStrongBetweennessAlgebra_iff {𝔄 : PSAlgebra A} :
    IsStrongBetweennessAlgebra 𝔄 ↔ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄 := Iff.rfl

/-- Unrepaired literal strong betweenness algebra predicate omitting `ABT1g`. -/
def IsLiteralStrongBetweennessAlgebra (𝔄 : PSAlgebra A) : Prop :=
  ABT1f 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄
lemma isLiteralStrongBetweennessAlgebra_def (𝔄 : PSAlgebra A) :
    IsLiteralStrongBetweennessAlgebra 𝔄 = (ABT1f 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄) := Eq.refl _
@[simp, grind =] theorem isLiteralStrongBetweennessAlgebra_iff {𝔄 : PSAlgebra A} :
    IsLiteralStrongBetweennessAlgebra 𝔄 ↔ ABT1f 𝔄 ∧ ABT2s 𝔄 ∧ ABT3 𝔄 ∧ wMIA 𝔄 := Iff.rfl

/-- Every betweenness algebra is a weak betweenness algebra. -/
theorem prop_b_algebra_is_weak_b {𝔄 : PSAlgebra A} (h : IsBetweennessAlgebra 𝔄) :
    IsWeakBetweennessAlgebra 𝔄 := by
  obtain ⟨h0, h1f, h1g, h2, h3, hw⟩ := h
  refine ⟨h0, h1f, h1g, h2, fun x hx ↦ ?_⟩
  have h3x : 𝔄.poss x (xᶜ ⊓ 𝔄.suff x x) ≤ xᶜ := by
    have h' := h3 x xᶜ; rwa [compl_compl, inf_comm] at h'
  have hbot_in : x ⊓ 𝔄.poss x (xᶜ ⊓ 𝔄.suff x x) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left x h3x).trans inf_compl_eq_bot.le)
  have hbot : (xᶜ ⊓ 𝔄.suff x x) ⊓ 𝔄.poss x x = ⊥ := le_bot_iff.mp <| by
    calc
      (xᶜ ⊓ 𝔄.suff x x) ⊓ 𝔄.poss x x ≤ 𝔄.poss (x ⊓ 𝔄.poss x (xᶜ ⊓ 𝔄.suff x x)) x :=
        h2 x (xᶜ ⊓ 𝔄.suff x x) x
      _ = 𝔄.poss ⊥ x := by rw [hbot_in]
      _ = ⊥ := 𝔄.poss_bot_left x
  refine le_of_inf_compl_eq_bot (le_bot_iff.mp ?_)
  calc
    𝔄.suff x x ⊓ xᶜ = xᶜ ⊓ 𝔄.suff x x := inf_comm _ _
    _ ≤ (xᶜ ⊓ 𝔄.suff x x) ⊓ 𝔄.poss x x := le_inf le_rfl (inf_le_right.trans (hw x x hx hx))
    _ = ⊥ := hbot

/-- `(ABT2^s)` implies `(ABT0)` in every PS-algebra. -/
theorem ABT2s_imp_ABT0 {𝔄 : PSAlgebra A} (h : ABT2s 𝔄) : ABT0 𝔄 := fun x ↦ by
  by_cases hx : x = ⊥; · subst hx; exact bot_le
  · exact h x x hx

/-- `(ABT2^s)` implies `(ABT2)` in every PS-algebra. -/
theorem ABT2s_imp_ABT2 {𝔄 : PSAlgebra A} (h : ABT2s 𝔄) : ABT2 𝔄 := fun x y z ↦ by
  by_cases hy : y = ⊥; · subst hy; simp
  · rw [inf_eq_left.mpr (h x y hy)]; exact inf_le_right

/-- Every strong betweenness algebra is a betweenness algebra. -/
theorem prop_strong_b_algebra_is_b_algebra {𝔄 : PSAlgebra A} (h : IsStrongBetweennessAlgebra 𝔄) :
    IsBetweennessAlgebra 𝔄 :=
  ⟨ABT2s_imp_ABT0 h.2.2.1, h.1, h.2.1, ABT2s_imp_ABT2 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma PSEquiv.abt0_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT0 𝔄) : ABT0 𝔅 := fun y ↦ by
  simpa [← e.map_poss] using (map_le_map_iff e).mpr (h (e.symm y))
theorem PSEquiv.abt0_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT0 𝔄 ↔ ABT0 𝔅 := ⟨e.abt0_imp, e.symm.abt0_imp⟩

private lemma PSEquiv.abt1f_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT1f 𝔄) : ABT1f 𝔅 := fun x y ↦ by
  simpa [← e.map_poss] using (map_le_map_iff e).mpr (h (e.symm x) (e.symm y))
theorem PSEquiv.abt1f_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT1f 𝔄 ↔ ABT1f 𝔅 := ⟨e.abt1f_imp, e.symm.abt1f_imp⟩

private lemma PSEquiv.abt1g_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT1g 𝔄) : ABT1g 𝔅 := fun x y ↦ by
  simpa [← e.map_suff] using (map_le_map_iff e).mpr (h (e.symm x) (e.symm y))
theorem PSEquiv.abt1g_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT1g 𝔄 ↔ ABT1g 𝔅 := ⟨e.abt1g_imp, e.symm.abt1g_imp⟩

private lemma PSEquiv.abt2_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT2 𝔄) : ABT2 𝔅 := fun x y z ↦ by
  simpa [map_inf, e.map_poss] using (map_le_map_iff e).mpr (h (e.symm x) (e.symm y) (e.symm z))
theorem PSEquiv.abt2_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT2 𝔄 ↔ ABT2 𝔅 := ⟨e.abt2_imp, e.symm.abt2_imp⟩

private lemma PSEquiv.abt3_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT3 𝔄) : ABT3 𝔅 := fun x y ↦ by
  have hc : e (e.symm y)ᶜ = yᶜ := by rw [e.map_compl, e.apply_symm_apply]
  simpa [map_inf, e.map_poss, e.map_suff, hc] using
    (map_le_map_iff e).mpr (h (e.symm x) (e.symm y))
theorem PSEquiv.abt3_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT3 𝔄 ↔ ABT3 𝔅 := ⟨e.abt3_imp, e.symm.abt3_imp⟩

private lemma PSEquiv.wMIA_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : wMIA 𝔄) : wMIA 𝔅 := fun x y hx hy ↦ by
  have hx' : e.symm x ≠ ⊥ := fun h0 ↦ hx (by simpa [h0] using (e.apply_symm_apply x).symm)
  have hy' : e.symm y ≠ ⊥ := fun h0 ↦ hy (by simpa [h0] using (e.apply_symm_apply y).symm)
  simpa using (map_le_map_iff e).mpr (h (e.symm x) (e.symm y) hx' hy')
theorem PSEquiv.wMIA_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    wMIA 𝔄 ↔ wMIA 𝔅 := ⟨e.wMIA_imp, e.symm.wMIA_imp⟩

private lemma PSEquiv.abtw_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABTW 𝔄) : ABTW 𝔅 := fun a ha ↦ by
  have ha' : e.symm a ≠ ⊥ := fun h0 ↦ ha (by simpa [h0] using (e.apply_symm_apply a).symm)
  simpa using (map_le_map_iff e).mpr (h (e.symm a) ha')
theorem PSEquiv.abtw_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABTW 𝔄 ↔ ABTW 𝔅 := ⟨e.abtw_imp, e.symm.abtw_imp⟩

private lemma PSEquiv.abt2s_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : ABT2s 𝔄) : ABT2s 𝔅 := fun a b hb ↦ by
  have hb' : e.symm b ≠ ⊥ := fun h0 ↦ hb (by simpa [h0] using (e.apply_symm_apply b).symm)
  simpa using (map_le_map_iff e).mpr (h (e.symm a) (e.symm b) hb')
theorem PSEquiv.abt2s_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    ABT2s 𝔄 ↔ ABT2s 𝔅 := ⟨e.abt2s_imp, e.symm.abt2s_imp⟩

private lemma PSEquiv.cond5ForD_imp {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅)
    (h : cond5ForD 𝔄) : cond5ForD 𝔅 := fun a b hab ↦ by
  have hab' : e.symm a ⊓ e.symm b ≠ ⊥ :=
    fun h0 ↦ hab (by simpa [map_inf] using congrArg e h0)
  simpa using (map_le_map_iff e).mpr (h (e.symm a) (e.symm b) hab')
theorem PSEquiv.cond5ForD_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    cond5ForD 𝔄 ↔ cond5ForD 𝔅 := ⟨e.cond5ForD_imp, e.symm.cond5ForD_imp⟩

/-- `IsBetweennessAlgebra` is invariant under PS-algebra isomorphism. -/
theorem PSEquiv.isBetweennessAlgebra_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B}
    (e : PSEquiv 𝔄 𝔅) : IsBetweennessAlgebra 𝔄 ↔ IsBetweennessAlgebra 𝔅 := by
  simp only [isBetweennessAlgebra_def, e.abt0_iff, e.abt1f_iff, e.abt1g_iff, e.abt2_iff,
    e.abt3_iff, e.wMIA_iff]

/-- `IsWeakBetweennessAlgebra` is invariant under PS-algebra isomorphism. -/
theorem PSEquiv.isWeakBetweennessAlgebra_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B}
    (e : PSEquiv 𝔄 𝔅) : IsWeakBetweennessAlgebra 𝔄 ↔ IsWeakBetweennessAlgebra 𝔅 := by
  simp only [isWeakBetweennessAlgebra_def, e.abt0_iff, e.abt1f_iff, e.abt1g_iff, e.abt2_iff,
    e.abtw_iff]

/-- `IsStrongBetweennessAlgebra` is invariant under PS-algebra isomorphism. -/
theorem PSEquiv.isStrongBetweennessAlgebra_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B}
    (e : PSEquiv 𝔄 𝔅) : IsStrongBetweennessAlgebra 𝔄 ↔ IsStrongBetweennessAlgebra 𝔅 := by
  simp only [isStrongBetweennessAlgebra_def, e.abt1f_iff, e.abt1g_iff, e.abt2s_iff, e.abt3_iff,
    e.wMIA_iff]

/-- `IsLiteralStrongBetweennessAlgebra` is invariant under PS-algebra isomorphism. -/
theorem PSEquiv.isLiteralStrongBetweennessAlgebra_iff {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B}
    (e : PSEquiv 𝔄 𝔅) :
    IsLiteralStrongBetweennessAlgebra 𝔄 ↔ IsLiteralStrongBetweennessAlgebra 𝔅 := by
  simp only [isLiteralStrongBetweennessAlgebra_def, e.abt1f_iff, e.abt2s_iff, e.abt3_iff,
    e.wMIA_iff]

/-- Every PS-subalgebra of a betweenness algebra is a betweenness algebra. -/
theorem PSSubalgebra.isBetweennessAlgebra {𝔄 : PSAlgebra A} (S : PSSubalgebra 𝔄)
    (h : IsBetweennessAlgebra 𝔄) : IsBetweennessAlgebra S.toPSAlgebra := by
  obtain ⟨h0, h1f, h1g, h2, h3, hw⟩ := h
  exact ⟨fun x ↦ h0 x.1, fun x y ↦ h1f x.1 y.1, fun x y ↦ h1g x.1 y.1,
    fun x y z ↦ h2 x.1 y.1 z.1, fun x y ↦ h3 x.1 y.1,
    fun x y hx hy ↦ hw x.1 y.1 (fun hx0 ↦ hx (Subtype.ext hx0)) (fun hy0 ↦ hy (Subtype.ext hy0))⟩

/-- Every PS-subalgebra of a weak betweenness algebra is a weak betweenness algebra. -/
theorem PSSubalgebra.isWeakBetweennessAlgebra {𝔄 : PSAlgebra A} (S : PSSubalgebra 𝔄)
    (h : IsWeakBetweennessAlgebra 𝔄) : IsWeakBetweennessAlgebra S.toPSAlgebra := by
  obtain ⟨h0, h1f, h1g, h2, hw⟩ := h
  exact ⟨fun x ↦ h0 x.1, fun x y ↦ h1f x.1 y.1, fun x y ↦ h1g x.1 y.1,
    fun x y z ↦ h2 x.1 y.1 z.1, fun a ha ↦ hw a.1 (fun ha0 ↦ ha (Subtype.ext ha0))⟩

/-- Every PS-subalgebra of a strong betweenness algebra is a strong betweenness algebra. -/
theorem PSSubalgebra.isStrongBetweennessAlgebra {𝔄 : PSAlgebra A} (S : PSSubalgebra 𝔄)
    (h : IsStrongBetweennessAlgebra 𝔄) : IsStrongBetweennessAlgebra S.toPSAlgebra := by
  obtain ⟨h1f, h1g, h2s, h3, hw⟩ := h
  exact ⟨fun x y ↦ h1f x.1 y.1, fun x y ↦ h1g x.1 y.1,
    fun a b hb ↦ h2s a.1 b.1 (fun hb0 ↦ hb (Subtype.ext hb0)), fun x y ↦ h3 x.1 y.1,
    fun x y hx hy ↦ hw x.1 y.1 (fun hx0 ↦ hx (Subtype.ext hx0)) (fun hy0 ↦ hy (Subtype.ext hy0))⟩

/-- Every PS-subalgebra of a literal strong betweenness algebra is a literal strong betweenness
algebra. -/
theorem PSSubalgebra.isLiteralStrongBetweennessAlgebra {𝔄 : PSAlgebra A} (S : PSSubalgebra 𝔄)
    (h : IsLiteralStrongBetweennessAlgebra 𝔄) :
    IsLiteralStrongBetweennessAlgebra S.toPSAlgebra := by
  obtain ⟨h1f, h2s, h3, hw⟩ := h
  exact ⟨fun x y ↦ h1f x.1 y.1, fun a b hb ↦ h2s a.1 b.1 (fun hb0 ↦ hb (Subtype.ext hb0)),
    fun x y ↦ h3 x.1 y.1,
    fun x y hx hy ↦ hw x.1 y.1 (fun hx0 ↦ hx (Subtype.ext hx0)) (fun hy0 ↦ hy (Subtype.ext hy0))⟩

end AbstractBetweenness

section CanonicalAndRepresentability

/-- Middle-slot canonical possibility relation $Q_f(\mathscr{U}_1, \mathscr{U}_2, \mathscr{U}_3)
\iff f[\mathscr{U}_1 \times \mathscr{U}_3] \subseteq \mathscr{U}_2$ on `StoneSpectrum A`. -/
def canonQ {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    (U₁ U₂ U₃ : StoneSpectrum A) : Prop :=
  ∀ x ∈ U₁, ∀ z ∈ U₃, 𝔄.poss x z ∈ U₂

lemma canonQ_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    (U₁ U₂ U₃ : StoneSpectrum A) :
    canonQ 𝔄 U₁ U₂ U₃ = (∀ x ∈ U₁, ∀ z ∈ U₃, 𝔄.poss x z ∈ U₂) := Eq.refl _

@[simp, grind =] theorem canonQ_iff {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    {U₁ U₂ U₃ : StoneSpectrum A} :
    canonQ 𝔄 U₁ U₂ U₃ ↔ ∀ x ∈ U₁, ∀ z ∈ U₃, 𝔄.poss x z ∈ U₂ := Iff.rfl

/-- Middle-slot canonical sufficiency relation $S_g(\mathscr{U}_1, \mathscr{U}_2, \mathscr{U}_3)
\iff g[\mathscr{U}_1 \times \mathscr{U}_3] \cap \mathscr{U}_2 \neq \emptyset$ on
`StoneSpectrum A`. -/
def canonS {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    (U₁ U₂ U₃ : StoneSpectrum A) : Prop :=
  ∃ x ∈ U₁, ∃ z ∈ U₃, 𝔄.suff x z ∈ U₂

lemma canonS_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    (U₁ U₂ U₃ : StoneSpectrum A) :
    canonS 𝔄 U₁ U₂ U₃ = (∃ x ∈ U₁, ∃ z ∈ U₃, 𝔄.suff x z ∈ U₂) := Eq.refl _

@[simp, grind =] theorem canonS_iff {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    {U₁ U₂ U₃ : StoneSpectrum A} :
    canonS 𝔄 U₁ U₂ U₃ ↔ ∃ x ∈ U₁, ∃ z ∈ U₃, 𝔄.suff x z ∈ U₂ := Iff.rfl

/-- Canonical extension $\mathfrak{Em}^{ps}(\mathfrak{A}) =
(2^{\mathrm{Ult}(A)}, \langle Q_f \rangle, \llbracket S_g \rrbracket)$ of a PS-algebra `𝔄`. -/
def canonicalExtPS {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    PSAlgebra (Set (StoneSpectrum A)) :=
  twoRelComplexPS (canonQ 𝔄) (canonS 𝔄)

lemma canonicalExtPS_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    canonicalExtPS 𝔄 = twoRelComplexPS (canonQ 𝔄) (canonS 𝔄) := Eq.refl _

@[simp, grind =] theorem canonicalExtPS_poss {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    (canonicalExtPS 𝔄).poss = possBetw (canonQ 𝔄) := Eq.refl _

@[simp, grind =] theorem canonicalExtPS_suff {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    (canonicalExtPS 𝔄).suff = suffBetw (canonS 𝔄) := Eq.refl _

/-- Stone PS-algebra homomorphism $h : \mathfrak{A} \to \mathfrak{Em}^{ps}(\mathfrak{A})$. -/
def stonePSHom {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    PSHom 𝔄 (canonicalExtPS 𝔄) where
  toBoundedLatticeHom := StoneSpectrum.setEmbedding A
  map_poss' x z := by
    have hf : BooleanAlgebra.IsPossibilityOp (fun y : Fin 2 → A ↦ 𝔄.poss (y 0) (y 1)) :=
      isBinaryPossibilityOp_iff_fin2.mp 𝔄.isPoss
    have hrep := StoneSpectrum.basicSet_apply_of_isPossibilityOp hf (fin2Pair x z)
    ext U₂
    change U₂ ∈ StoneSpectrum.basicSet (𝔄.poss (fin2Pair x z 0) (fin2Pair x z 1)) ↔
      U₂ ∈ possBetw (canonQ 𝔄) (StoneSpectrum.basicSet x) (StoneSpectrum.basicSet z)
    rw [hrep, BooleanAlgebra.mem_possComplexOp_iff, mem_possBetw_iff]
    refine ⟨fun ⟨U, hU, hrel⟩ ↦ ⟨U 0, hU 0, U 1, hU 1, fun a ha c hc ↦ ?_⟩,
      fun ⟨U₁, hU₁, U₃, hU₃, hQ⟩ ↦ ⟨fin2Pair U₁ U₃, fun i ↦ ?_, ?_⟩⟩
    · exact StoneSpectrum.possCanonicalRel_iff.mp hrel (fin2Pair a c)
        (fun i ↦ Fin.cases ha (fun j ↦ Fin.cases hc (fun k ↦ k.elim0) j) i)
    · exact Fin.cases hU₁ (fun j ↦ Fin.cases hU₃ (fun k ↦ k.elim0) j) i
    · exact StoneSpectrum.possCanonicalRel_iff.mpr fun y hy ↦ hQ (y 0) (hy 0) (y 1) (hy 1)
  map_suff' x z := by
    have hg : BooleanAlgebra.IsSufficiencyOp (fun y : Fin 2 → A ↦ 𝔄.suff (y 0) (y 1)) :=
      isBinarySufficiencyOp_iff_fin2.mp 𝔄.isSuff
    have hrep := StoneSpectrum.basicSet_apply_of_isSufficiencyOp hg (fin2Pair x z)
    ext U₂
    change U₂ ∈ StoneSpectrum.basicSet (𝔄.suff (fin2Pair x z 0) (fin2Pair x z 1)) ↔
      U₂ ∈ suffBetw (canonS 𝔄) (StoneSpectrum.basicSet x) (StoneSpectrum.basicSet z)
    rw [hrep, BooleanAlgebra.mem_suffComplexOp_iff, mem_suffBetw_iff]
    refine ⟨fun h U₁ hU₁ U₃ hU₃ ↦ ?_, fun h U hU ↦ ?_⟩
    · obtain ⟨y, hy, hgy⟩ := StoneSpectrum.suffCanonicalRel_iff.mp
        (h (fin2Pair U₁ U₃) (fun i ↦ Fin.cases hU₁ (fun j ↦ Fin.cases hU₃ (fun k ↦ k.elim0) j) i))
      exact ⟨y 0, hy 0, y 1, hy 1, hgy⟩
    · obtain ⟨a, ha, c, hc, hgac⟩ := h (U 0) (hU 0) (U 1) (hU 1)
      exact StoneSpectrum.suffCanonicalRel_iff.mpr ⟨fin2Pair a c,
        fun i ↦ Fin.cases ha (fun j ↦ Fin.cases hc (fun k ↦ k.elim0) j) i, hgac⟩

lemma stonePSHom_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) (a : A) :
    stonePSHom 𝔄 a = StoneSpectrum.basicSet a := Eq.refl _

@[simp, grind =] theorem mem_stonePSHom_iff {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    {a : A} {U : StoneSpectrum A} : U ∈ stonePSHom 𝔄 a ↔ a ∈ U := Iff.rfl

/-- `stonePSHom 𝔄` is injective for every binary PS-algebra `𝔄`. -/
theorem stonePSHom_injective {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    Function.Injective (stonePSHom 𝔄) := StoneSpectrum.setEmbedding_injective

/-- Predicate asserting that `𝔄 : PSAlgebra A` is a representable betweenness algebra (`C_btw`):
a betweenness algebra isomorphic to a subalgebra of `fullComplexPS B` for a nonempty b-frame. -/
def IsRepresentableBetweennessAlgebra {A : Type u} [BooleanAlgebra A] (𝔄 : PSAlgebra A) : Prop :=
  IsBetweennessAlgebra 𝔄 ∧
    ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
      IsBetweennessRel B ∧
        ∃ S : PSSubalgebra (fullComplexPS B), Nonempty (PSEquiv 𝔄 S.toPSAlgebra)

lemma isRepresentableBetweennessAlgebra_def {A : Type u} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    IsRepresentableBetweennessAlgebra 𝔄 =
      (IsBetweennessAlgebra 𝔄 ∧
        ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
          IsBetweennessRel B ∧
            ∃ S : PSSubalgebra (fullComplexPS B), Nonempty (PSEquiv 𝔄 S.toPSAlgebra)) := Eq.refl _

@[simp, grind =] theorem isRepresentableBetweennessAlgebra_iff {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} :
    IsRepresentableBetweennessAlgebra 𝔄 ↔
      IsBetweennessAlgebra 𝔄 ∧
        ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
          IsBetweennessRel B ∧
            ∃ S : PSSubalgebra (fullComplexPS B), Nonempty (PSEquiv 𝔄 S.toPSAlgebra) := Iff.rfl

/-- Characterization of `IsRepresentableBetweennessAlgebra` via an injective `PSHom` into
`fullComplexPS B`. -/
theorem isRepresentableBetweennessAlgebra_iff_exists_injective {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} :
    IsRepresentableBetweennessAlgebra 𝔄 ↔
      IsBetweennessAlgebra 𝔄 ∧
        ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
          IsBetweennessRel B ∧
            ∃ φ : PSHom 𝔄 (fullComplexPS B), Function.Injective φ := by
  rw [isRepresentableBetweennessAlgebra_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun U ↦ exists_congr fun _ ↦ exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨S, ⟨e⟩⟩ ↦ ⟨S.subtypeHom.comp e.toPSHom,
      S.subtypeHom_injective.comp e.toPSHom_injective⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨PSSubalgebra.range φ, ⟨PSSubalgebra.equivRangeOfInjective φ hφ⟩⟩⟩

/-- Every representable betweenness algebra has a nontrivial underlying Boolean algebra. -/
theorem IsRepresentableBetweennessAlgebra.nontrivial {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h : IsRepresentableBetweennessAlgebra 𝔄) : Nontrivial A := by
  obtain ⟨_, U, ⟨u₀⟩, B, _, S, ⟨e⟩⟩ := h
  have _ : Nontrivial (Set U) := ⟨⟨∅, {u₀}, (Set.singleton_ne_empty u₀).symm⟩⟩
  exact e.toRelIso.toEquiv.nontrivial

/-- Predicate asserting that `𝔄 : PSAlgebra A` is a full b-complex algebra, i.e., a betweenness
algebra isomorphic to `fullComplexPS B` for a nonempty betweenness frame `(U, B)`. -/
def IsFullComplexBetweennessAlgebra {A : Type u} [BooleanAlgebra A] (𝔄 : PSAlgebra A) : Prop :=
  IsBetweennessAlgebra 𝔄 ∧
    ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
      IsBetweennessRel B ∧ Nonempty (PSEquiv 𝔄 (fullComplexPS B))

lemma isFullComplexBetweennessAlgebra_def {A : Type u} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    IsFullComplexBetweennessAlgebra 𝔄 =
      (IsBetweennessAlgebra 𝔄 ∧
        ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
          IsBetweennessRel B ∧ Nonempty (PSEquiv 𝔄 (fullComplexPS B))) := Eq.refl _

@[simp, grind =] theorem isFullComplexBetweennessAlgebra_iff {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} :
    IsFullComplexBetweennessAlgebra 𝔄 ↔
      IsBetweennessAlgebra 𝔄 ∧
        ∃ (U : Type u) (_ : Nonempty U) (B : U → U → U → Prop),
          IsBetweennessRel B ∧ Nonempty (PSEquiv 𝔄 (fullComplexPS B)) := Iff.rfl

/-- Every full b-complex algebra is a representable betweenness algebra. -/
theorem IsFullComplexBetweennessAlgebra.isRepresentableBetweennessAlgebra {A : Type u}
    [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : IsFullComplexBetweennessAlgebra 𝔄) :
    IsRepresentableBetweennessAlgebra 𝔄 := by
  rw [isRepresentableBetweennessAlgebra_iff_exists_injective]
  obtain ⟨hb, U, hU, B, hB, ⟨e⟩⟩ := h
  exact ⟨hb, U, hU, B, hB, e.toPSHom, e.toPSHom_injective⟩

/-- Predicate asserting that `𝔄` is a binary mixed algebra (`canonQ 𝔄 = canonS 𝔄`). -/
def IsBinaryMIA {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) : Prop :=
  canonQ 𝔄 = canonS 𝔄

lemma isBinaryMIA_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    IsBinaryMIA 𝔄 = (canonQ 𝔄 = canonS 𝔄) := Eq.refl _

@[simp, grind =] theorem isBinaryMIA_iff {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} :
    IsBinaryMIA 𝔄 ↔ canonQ 𝔄 = canonS 𝔄 := Iff.rfl

private lemma PSEquiv.isBinaryMIA_of_symm {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) (hB : IsBinaryMIA 𝔅) :
    IsBinaryMIA 𝔄 := by
  rw [isBinaryMIA_iff] at hB ⊢
  ext U₁ U₂ U₃
  let φ : BoundedLatticeHom B A := e.symm.toPSHom.toBoundedLatticeHom
  let V₁ : StoneSpectrum B := StoneSpectrum.comap φ U₁
  let V₂ : StoneSpectrum B := StoneSpectrum.comap φ U₂
  let V₃ : StoneSpectrum B := StoneSpectrum.comap φ U₃
  have hmem : ∀ (V : StoneSpectrum B) (U : StoneSpectrum A),
      V = StoneSpectrum.comap φ U → ∀ y : B, y ∈ V ↔ e.symm y ∈ U := by
    intro V U hVU y; subst hVU; exact StoneSpectrum.mem_comap (f := φ)
  have hQ : canonQ 𝔄 U₁ U₂ U₃ ↔ canonQ 𝔅 V₁ V₂ V₃ := by
    rw [canonQ_iff, canonQ_iff]
    refine ⟨fun h x hx z hz ↦ ?_, fun h a ha c hc ↦ ?_⟩
    · rw [hmem V₂ U₂ rfl, e.symm.map_poss]
      exact h (e.symm x) ((hmem V₁ U₁ rfl x).mp hx) (e.symm z) ((hmem V₃ U₃ rfl z).mp hz)
    · have ha' : e a ∈ V₁ := (hmem V₁ U₁ rfl (e a)).mpr (by rw [e.symm_apply_apply]; exact ha)
      have hc' : e c ∈ V₃ := (hmem V₃ U₃ rfl (e c)).mpr (by rw [e.symm_apply_apply]; exact hc)
      have hm : e.symm (𝔅.poss (e a) (e c)) ∈ U₂ :=
        (hmem V₂ U₂ rfl (𝔅.poss (e a) (e c))).mp (h (e a) ha' (e c) hc')
      rwa [← e.map_poss, e.symm_apply_apply] at hm
  have hS : canonS 𝔄 U₁ U₂ U₃ ↔ canonS 𝔅 V₁ V₂ V₃ := by
    rw [canonS_iff, canonS_iff]
    refine ⟨fun ⟨a, ha, c, hc, hm⟩ ↦ ?_, fun ⟨x, hx, z, hz, hm⟩ ↦ ?_⟩
    · refine ⟨e a, (hmem V₁ U₁ rfl (e a)).mpr (by rw [e.symm_apply_apply]; exact ha),
        e c, (hmem V₃ U₃ rfl (e c)).mpr (by rw [e.symm_apply_apply]; exact hc), ?_⟩
      rw [hmem V₂ U₂ rfl, ← e.map_suff, e.symm_apply_apply]
      exact hm
    · refine ⟨e.symm x, (hmem V₁ U₁ rfl x).mp hx, e.symm z, (hmem V₃ U₃ rfl z).mp hz, ?_⟩
      rw [← e.symm.map_suff]
      exact (hmem V₂ U₂ rfl (𝔅.suff x z)).mp hm
  rw [hQ, hS, hB]

/-- `IsBinaryMIA` is invariant under PS-algebra isomorphism. -/
theorem PSEquiv.isBinaryMIA_iff {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    IsBinaryMIA 𝔄 ↔ IsBinaryMIA 𝔅 :=
  ⟨e.symm.isBinaryMIA_of_symm, e.isBinaryMIA_of_symm⟩

end CanonicalAndRepresentability

end Papers.arxiv_2309_00159
