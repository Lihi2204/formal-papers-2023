module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Data.Finset.Sort

/-!
# Multivalued Forbidden Matrix Configurations

This module establishes the core definitions and API for multivalued `r`-matrices, simple matrices,
configuration containment, forbidden numbers `forbFamily` and `forb`, canonical column-set
matrices `colMatrix`, and the target forbidden configuration `M = [[0, 1], [0, 1], [1, 0]]` from
Section 1 of Wallace Peaslee, Attila Sali, and Jun Yan, *An intermediate case of exponential
multivalued forbidden matrix configuration* (`arXiv:2312.11446v1`).

## Main declarations

- `IsSimpleMatrix`, `ContainsConfig`, `AvoidsConfig`, `MatrixFamily`, `avoidFamilySet`, `avoidSet`,
  `forbFamily`, `forb`, `IsExtremalMatrix`.
- `containsConfig_iff_orderEmb_perm`, `containsConfig_iff_submatrix_perm`,
  `exists_matrix_avoidFamily_eq_forbFamily`, `exists_matrix_avoid_eq_forb`.
- `colMatrix`, `isSimpleMatrix_colMatrix`, `containsConfig_iff_colMatrix`,
  `containsConfig_colMatrix_iff`, `forbFamily_eq_sSup_colSet`.
- `targetM`, `targetMR`.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`), Section 1.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

/-! ### Simple matrices, configurations, and forbidden numbers -/

section MatricesAndForb

/-- A matrix `A : Matrix (Fin m) (Fin n) α` is *simple* if its columns are pairwise distinct. -/
@[expose] def IsSimpleMatrix {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : Prop :=
  Function.Injective fun j ↦ fun i ↦ A i j

/-- Definitional unfolding of `IsSimpleMatrix`. -/
theorem isSimpleMatrix_def {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    IsSimpleMatrix A = Function.Injective fun j ↦ fun i ↦ A i j := rfl

/-- Characterization of `IsSimpleMatrix` in terms of column equality. -/
@[simp, grind =]
theorem isSimpleMatrix_iff {m n : ℕ} {α : Type*} {A : Matrix (Fin m) (Fin n) α} :
    IsSimpleMatrix A ↔ ∀ j₁ j₂ : Fin n, (∀ i : Fin m, A i j₁ = A i j₂) → j₁ = j₂ :=
  ⟨fun h _ _ hij ↦ h (funext hij), fun h j₁ j₂ heq ↦ h j₁ j₂ fun i ↦ congrFun heq i⟩

/-- Equivalently, a matrix is simple iff its transpose is injective on column indices. -/
theorem isSimpleMatrix_iff_transpose {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    IsSimpleMatrix A ↔ Function.Injective A.transpose := Iff.rfl

/-- Restricting a simple matrix along an injective column map preserves simplicity. -/
theorem IsSimpleMatrix.submatrix_col {m n₁ n₂ : ℕ} {α : Type*} {A : Matrix (Fin m) (Fin n₂) α}
    (hA : IsSimpleMatrix A) (κ : Fin n₁ ↪ Fin n₂) :
    IsSimpleMatrix (A.submatrix id κ) := fun _ _ h ↦
  κ.injective (hA (funext fun i ↦ congrFun h i))

/-- A simple `m × n` matrix over a finite alphabet `α` has at most `(Fintype.card α) ^ m` columns.
-/
theorem IsSimpleMatrix.card_le {m n : ℕ} {α : Type*} [Fintype α]
    {A : Matrix (Fin m) (Fin n) α} (hA : IsSimpleMatrix A) :
    n ≤ (Fintype.card α) ^ m := by
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card (Fin m → α) := Fintype.card_le_of_injective _ hA
    _ = (Fintype.card α) ^ m := by simp

/-- A matrix `A` *contains a configuration* of `F` if some row and column injective embeddings
recover `F` as a submatrix of `A`. -/
@[expose] def ContainsConfig {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    (F : Matrix (Fin m₁) (Fin n₁) α) (A : Matrix (Fin m₂) (Fin n₂) α) : Prop :=
  ∃ (ρ : Fin m₁ ↪ Fin m₂) (κ : Fin n₁ ↪ Fin n₂), ∀ i j, F i j = A (ρ i) (κ j)

/-- Definitional unfolding of `ContainsConfig`. -/
theorem containsConfig_def {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    (F : Matrix (Fin m₁) (Fin n₁) α) (A : Matrix (Fin m₂) (Fin n₂) α) :
    ContainsConfig F A =
      ∃ (ρ : Fin m₁ ↪ Fin m₂) (κ : Fin n₁ ↪ Fin n₂), ∀ i j, F i j = A (ρ i) (κ j) := rfl

/-- Characterization of `ContainsConfig`. -/
@[grind =]
theorem containsConfig_iff {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    {F : Matrix (Fin m₁) (Fin n₁) α} {A : Matrix (Fin m₂) (Fin n₂) α} :
    ContainsConfig F A ↔
      ∃ (ρ : Fin m₁ ↪ Fin m₂) (κ : Fin n₁ ↪ Fin n₂), ∀ i j, F i j = A (ρ i) (κ j) := Iff.rfl

/-- Configuration containment is reflexive. -/
theorem containsConfig_refl {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    ContainsConfig A A :=
  ⟨Function.Embedding.refl _, Function.Embedding.refl _, fun _ _ ↦ rfl⟩

/-- Configuration containment is transitive. -/
theorem containsConfig_trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {α : Type*}
    {F : Matrix (Fin m₁) (Fin n₁) α} {A : Matrix (Fin m₂) (Fin n₂) α}
    {B : Matrix (Fin m₃) (Fin n₃) α} (h₁ : ContainsConfig F A) (h₂ : ContainsConfig A B) :
    ContainsConfig F B := by
  obtain ⟨ρ₁, κ₁, hFA⟩ := h₁
  obtain ⟨ρ₂, κ₂, hAB⟩ := h₂
  exact ⟨ρ₁.trans ρ₂, κ₁.trans κ₂, fun i j ↦ (hFA i j).trans (hAB (ρ₁ i) (κ₁ j))⟩

private lemma embedding_eq_orderEmb_comp_perm {k n : ℕ} (f : Fin k ↪ Fin n) :
    ∃ (e : Fin k ↪o Fin n) (π : Equiv.Perm (Fin k)), ∀ i, f i = e (π i) := by
  let S : Finset (Fin n) := Finset.univ.image f
  have hS : S.card = k :=
    (Finset.card_image_of_injective Finset.univ f.injective).trans (Finset.card_fin k)
  let iso : Fin k ≃o S := S.orderIsoOfFin hS
  let g : Fin k → S := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), by simp [hS]⟩
  let eqv : Fin k ≃ S := Equiv.ofBijective g hg_bij
  refine ⟨iso.toOrderEmbedding.trans (OrderEmbedding.subtype _), eqv.trans iso.toEquiv.symm, ?_⟩
  intro i; change f i = (iso (iso.symm (eqv i))).1; simp [eqv, g]

/-- Equivalence between `ContainsConfig F A` and finding an order-preserving submatrix of `A`
that equals `F` after permuting its rows and columns. -/
theorem containsConfig_iff_orderEmb_perm {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    {F : Matrix (Fin m₁) (Fin n₁) α} {A : Matrix (Fin m₂) (Fin n₂) α} :
    ContainsConfig F A ↔
      ∃ (ρ : Fin m₁ ↪o Fin m₂) (κ : Fin n₁ ↪o Fin n₂)
        (π : Equiv.Perm (Fin m₁)) (σ : Equiv.Perm (Fin n₁)),
        ∀ i j, F i j = A (ρ (π i)) (κ (σ j)) := by
  refine ⟨fun ⟨ρ, κ, h⟩ ↦ ?_, fun ⟨ρ, κ, π, σ, h⟩ ↦ ?_⟩
  · obtain ⟨ρ₀, π, hρ⟩ := embedding_eq_orderEmb_comp_perm ρ
    obtain ⟨κ₀, σ, hκ⟩ := embedding_eq_orderEmb_comp_perm κ
    exact ⟨ρ₀, κ₀, π, σ, fun i j ↦ by rw [← hρ i, ← hκ j, h i j]⟩
  · exact ⟨π.toEmbedding.trans ρ.toEmbedding, σ.toEmbedding.trans κ.toEmbedding, h⟩

/-- Matrix submatrix equivalence form of `ContainsConfig`: an order-preserving submatrix of `A`
equals a row and column permutation of `F`. -/
theorem containsConfig_iff_submatrix_perm {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    {F : Matrix (Fin m₁) (Fin n₁) α} {A : Matrix (Fin m₂) (Fin n₂) α} :
    ContainsConfig F A ↔
      ∃ (ρ : Fin m₁ ↪o Fin m₂) (κ : Fin n₁ ↪o Fin n₂)
        (π : Equiv.Perm (Fin m₁)) (σ : Equiv.Perm (Fin n₁)),
        F.submatrix π σ = A.submatrix ρ κ := by
  rw [containsConfig_iff_orderEmb_perm]
  constructor
  · rintro ⟨ρ, κ, π, σ, h⟩
    refine ⟨ρ, κ, π⁻¹, σ⁻¹, ?_⟩
    ext i j; simpa [Matrix.submatrix_apply] using h (π⁻¹ i) (σ⁻¹ j)
  · rintro ⟨ρ, κ, π, σ, h⟩
    refine ⟨ρ, κ, π⁻¹, σ⁻¹, fun i j ↦ ?_⟩
    simpa [Matrix.submatrix_apply] using congrFun (congrFun h (π⁻¹ i)) (σ⁻¹ j)

/-- A matrix `A` *avoids* `F` if `A` does not contain a configuration of `F`. -/
@[expose] def AvoidsConfig {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    (F : Matrix (Fin m₁) (Fin n₁) α) (A : Matrix (Fin m₂) (Fin n₂) α) : Prop :=
  ¬ ContainsConfig F A

/-- Definitional unfolding of `AvoidsConfig`. -/
theorem avoidsConfig_def {m₁ n₁ m₂ n₂ : ℕ} {α : Type*}
    (F : Matrix (Fin m₁) (Fin n₁) α) (A : Matrix (Fin m₂) (Fin n₂) α) :
    AvoidsConfig F A = ¬ ContainsConfig F A := rfl

/-- If `B` avoids `F` and `A` is contained in `B`, then `A` also avoids `F`. -/
theorem AvoidsConfig.anti_right {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {α : Type*}
    {F : Matrix (Fin m₁) (Fin n₁) α} {A : Matrix (Fin m₂) (Fin n₂) α}
    {B : Matrix (Fin m₃) (Fin n₃) α} (hAB : ContainsConfig A B) (hFB : AvoidsConfig F B) :
    AvoidsConfig F A := fun hFA ↦ hFB (containsConfig_trans hFA hAB)

/-- If `A` avoids `F₁` and `F₂` contains `F₁`, then `A` also avoids `F₂`. -/
theorem AvoidsConfig.anti_left {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {α : Type*}
    {F₁ : Matrix (Fin m₁) (Fin n₁) α} {F₂ : Matrix (Fin m₂) (Fin n₂) α}
    {A : Matrix (Fin m₃) (Fin n₃) α} (hF : ContainsConfig F₁ F₂) (hA : AvoidsConfig F₁ A) :
    AvoidsConfig F₂ A := fun hF₂A ↦ hA (containsConfig_trans hF hF₂A)

/-- A family of `r`-matrices of varying dimensions. -/
abbrev MatrixFamily (r : ℕ) :=
  Set (Σ p : ℕ × ℕ, Matrix (Fin p.1) (Fin p.2) (Fin r))

/-- The set of `m × n` simple `r`-matrices avoiding every matrix in a family `ℱ`. -/
@[expose] def avoidFamilySet (m n r : ℕ) (ℱ : MatrixFamily r) :
    Set (Matrix (Fin m) (Fin n) (Fin r)) :=
  {A | IsSimpleMatrix A ∧ ∀ F ∈ ℱ, AvoidsConfig F.2 A}

/-- The set of `m × n` simple `r`-matrices avoiding a single matrix `F`. -/
@[expose] def avoidSet (m n r : ℕ) {p q : ℕ} (F : Matrix (Fin p) (Fin q) (Fin r)) :
    Set (Matrix (Fin m) (Fin n) (Fin r)) :=
  {A | IsSimpleMatrix A ∧ AvoidsConfig F A}

/-- Membership in `avoidFamilySet`. -/
@[simp, grind =]
theorem mem_avoidFamilySet {m n r : ℕ} {ℱ : MatrixFamily r}
    {A : Matrix (Fin m) (Fin n) (Fin r)} :
    A ∈ avoidFamilySet m n r ℱ ↔ IsSimpleMatrix A ∧ ∀ F ∈ ℱ, AvoidsConfig F.2 A := Iff.rfl

/-- Membership in `avoidSet`. -/
@[simp, grind =]
theorem mem_avoidSet {m n r p q : ℕ} {F : Matrix (Fin p) (Fin q) (Fin r)}
    {A : Matrix (Fin m) (Fin n) (Fin r)} :
    A ∈ avoidSet m n r F ↔ IsSimpleMatrix A ∧ AvoidsConfig F A := Iff.rfl

/-- `avoidSet` coincides with `avoidFamilySet` on a singleton family. -/
theorem avoidSet_eq_avoidFamilySet (m n r : ℕ) {p q : ℕ} (F : Matrix (Fin p) (Fin q) (Fin r)) :
    avoidSet m n r F = avoidFamilySet m n r {⟨(p, q), F⟩} := by ext A; simp

/-- The extremal forbidden number `forbFamily m r ℱ`: the maximum number of columns of a simple
`m`-rowed `r`-matrix avoiding every matrix in `ℱ`. -/
@[expose] noncomputable def forbFamily (m r : ℕ) (ℱ : MatrixFamily r) : ℕ :=
  sSup {n : ℕ | (avoidFamilySet m n r ℱ).Nonempty}

/-- The extremal forbidden number `forb m r F` for a single forbidden matrix `F`. -/
@[expose] noncomputable def forb (m r : ℕ) {p q : ℕ} (F : Matrix (Fin p) (Fin q) (Fin r)) : ℕ :=
  forbFamily m r {⟨(p, q), F⟩}

/-- Definitional unfolding of `forb`. -/
theorem forb_def (m r : ℕ) {p q : ℕ} (F : Matrix (Fin p) (Fin q) (Fin r)) :
    forb m r F = forbFamily m r {⟨(p, q), F⟩} := rfl

/-- An `m × n` simple `r`-matrix `A` is *extremal* for `ℱ` if it avoids every member of `ℱ` and
has `forbFamily m r ℱ` columns. -/
@[expose] def IsExtremalMatrix {m n r : ℕ} (ℱ : MatrixFamily r)
    (A : Matrix (Fin m) (Fin n) (Fin r)) : Prop :=
  A ∈ avoidFamilySet m n r ℱ ∧ n = forbFamily m r ℱ

/-- Upper bound `r ^ m` on the column count set in `forbFamily`. -/
theorem bddAbove_avoidFamilySet (m r : ℕ) (ℱ : MatrixFamily r) :
    BddAbove {n : ℕ | (avoidFamilySet m n r ℱ).Nonempty} :=
  ⟨r ^ m, fun _ ⟨_, hA, _⟩ ↦ by simpa using hA.card_le⟩

/-- For any `m`, `r`, and `ℱ`, `forbFamily m r ℱ ≤ r ^ m`. -/
theorem forbFamily_le_pow (m r : ℕ) (ℱ : MatrixFamily r) : forbFamily m r ℱ ≤ r ^ m := by
  rcases Set.eq_empty_or_nonempty {n : ℕ | (avoidFamilySet m n r ℱ).Nonempty} with hemp | hne
  · simp [forbFamily, hemp]
  · exact csSup_le hne fun _ ⟨_, hA, _⟩ ↦ by simpa using hA.card_le

/-- Any `A ∈ avoidFamilySet m n r ℱ` witnesses `n ≤ forbFamily m r ℱ`. -/
theorem le_forbFamily_of_mem {m n r : ℕ} {ℱ : MatrixFamily r}
    {A : Matrix (Fin m) (Fin n) (Fin r)} (hA : A ∈ avoidFamilySet m n r ℱ) :
    n ≤ forbFamily m r ℱ := le_csSup (bddAbove_avoidFamilySet m r ℱ) ⟨A, hA⟩

/-- Any `A ∈ avoidSet m n r F` witnesses `n ≤ forb m r F`. -/
theorem le_forb_of_mem {m n r p q : ℕ} {F : Matrix (Fin p) (Fin q) (Fin r)}
    {A : Matrix (Fin m) (Fin n) (Fin r)} (hA : A ∈ avoidSet m n r F) :
    n ≤ forb m r F := le_forbFamily_of_mem (avoidSet_eq_avoidFamilySet m n r F ▸ hA)

/-- Upper-bounding `forbFamily m r ℱ` by bounding every avoiding matrix. -/
theorem forbFamily_le_of_forall {m r : ℕ} {ℱ : MatrixFamily r} {N : ℕ}
    (hN : ∀ n, (avoidFamilySet m n r ℱ).Nonempty → n ≤ N) :
    forbFamily m r ℱ ≤ N := by
  rcases Set.eq_empty_or_nonempty {n : ℕ | (avoidFamilySet m n r ℱ).Nonempty} with hemp | hne
  · simp [forbFamily, hemp]
  · exact csSup_le hne hN

/-- Upper-bounding `forb m r F` by bounding every matrix avoiding `F`. -/
theorem forb_le_of_forall {m r p q : ℕ} {F : Matrix (Fin p) (Fin q) (Fin r)} {N : ℕ}
    (hN : ∀ n, (avoidSet m n r F).Nonempty → n ≤ N) :
    forb m r F ≤ N :=
  forbFamily_le_of_forall fun n ⟨A, hA⟩ ↦ hN n ⟨A, (avoidSet_eq_avoidFamilySet m n r F).symm ▸ hA⟩

/-- Whenever the avoiding column-count set is nonempty, there exists an extremal matrix of width
`forbFamily m r ℱ`. -/
theorem exists_matrix_avoidFamily_eq_forbFamily {m r : ℕ} {ℱ : MatrixFamily r}
    (hne : ∃ n, (avoidFamilySet m n r ℱ).Nonempty) :
    ∃ A : Matrix (Fin m) (Fin (forbFamily m r ℱ)) (Fin r), IsExtremalMatrix ℱ A := by
  have hne' : Set.Nonempty {n : ℕ | (avoidFamilySet m n r ℱ).Nonempty} := hne
  obtain ⟨A, hA⟩ := Nat.sSup_mem hne' (bddAbove_avoidFamilySet m r ℱ)
  exact ⟨A, hA, rfl⟩

/-- An empty-column matrix avoids every configuration with positive column count or more than `m`
rows. -/
theorem avoidFamilySet_zero_nonempty {m r : ℕ} {ℱ : MatrixFamily r}
    (hℱ : ∀ F ∈ ℱ, 0 < F.1.2 ∨ m < F.1.1) :
    (avoidFamilySet m 0 r ℱ).Nonempty := by
  refine ⟨fun _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun F hF ⟨ρ, κ, _⟩ ↦ ?_⟩
  rcases hℱ F hF with hpos | hm
  · exact Fin.elim0 (κ ⟨0, hpos⟩)
  · have hle : F.1.1 ≤ m := by simpa using Fintype.card_le_of_injective ρ ρ.injective
    omega

/-- Whenever `0 < q ∨ m < p`, there exists an `m × forb m r F` simple matrix avoiding `F`. -/
theorem exists_matrix_avoid_eq_forb {m r p q : ℕ} (F : Matrix (Fin p) (Fin q) (Fin r))
    (hF : 0 < q ∨ m < p) :
    ∃ A : Matrix (Fin m) (Fin (forb m r F)) (Fin r), A ∈ avoidSet m (forb m r F) r F := by
  have hne : (avoidFamilySet m 0 r {⟨(p, q), F⟩}).Nonempty :=
    avoidFamilySet_zero_nonempty fun F' hF' ↦ by subst hF'; exact hF
  obtain ⟨A, hA, _⟩ := exists_matrix_avoidFamily_eq_forbFamily ⟨0, hne⟩
  exact ⟨A, (avoidSet_eq_avoidFamilySet m (forb m r F) r F).symm ▸ hA⟩

/-- `forbFamily` is antitone in the forbidden family `ℱ`. -/
theorem forbFamily_mono {m r : ℕ} {ℱ₁ ℱ₂ : MatrixFamily r} (hsub : ℱ₁ ⊆ ℱ₂) :
    forbFamily m r ℱ₂ ≤ forbFamily m r ℱ₁ :=
  forbFamily_le_of_forall fun _ ⟨_, hsimple, hA⟩ ↦
    le_forbFamily_of_mem ⟨hsimple, fun F hF ↦ hA F (hsub hF)⟩

/-- If `F₁` is a configuration of `F₂`, then `forb m r F₁ ≤ forb m r F₂`. -/
theorem forb_le_forb_of_containsConfig {m r p₁ q₁ p₂ q₂ : ℕ}
    {F₁ : Matrix (Fin p₁) (Fin q₁) (Fin r)} {F₂ : Matrix (Fin p₂) (Fin q₂) (Fin r)}
    (hF : ContainsConfig F₁ F₂) :
    forb m r F₁ ≤ forb m r F₂ :=
  forb_le_of_forall fun _ ⟨_, hsimple, hA⟩ ↦ le_forb_of_mem ⟨hsimple, hA.anti_left hF⟩

/-- Canonical `m × S.card` matrix built from a `Finset` of columns `S : Finset (Fin m → Fin r)`. -/
@[expose] noncomputable def colMatrix {m r : ℕ} (S : Finset (Fin m → Fin r)) :
    Matrix (Fin m) (Fin S.card) (Fin r) :=
  fun i j ↦ (S.equivFin.symm j).1 i

@[simp]
theorem colMatrix_apply {m r : ℕ} (S : Finset (Fin m → Fin r)) (i : Fin m) (j : Fin S.card) :
    colMatrix S i j = (S.equivFin.symm j).1 i := rfl

/-- `colMatrix S` is always a simple matrix. -/
theorem isSimpleMatrix_colMatrix {m r : ℕ} (S : Finset (Fin m → Fin r)) :
    IsSimpleMatrix (colMatrix S) := fun _ _ h ↦
  S.equivFin.symm.injective (Subtype.ext (funext fun i ↦ congrFun h i))

/-- Every simple matrix `A` contains the exact same configurations as `colMatrix` of its column
set. -/
theorem containsConfig_iff_colMatrix {m n r p q : ℕ} {F : Matrix (Fin p) (Fin q) (Fin r)}
    {A : Matrix (Fin m) (Fin n) (Fin r)} (hA : IsSimpleMatrix A) :
    ContainsConfig F A ↔
      ContainsConfig F (colMatrix (Finset.univ.image fun j i ↦ A i j)) := by
  let S : Finset (Fin m → Fin r) := Finset.univ.image fun j i ↦ A i j
  let colOf : Fin n → S := fun j ↦ ⟨fun i ↦ A i j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hcolOf_bij : Function.Bijective colOf := ⟨fun _ _ h ↦ hA (congrArg Subtype.val h),
    fun ⟨_, hc⟩ ↦ let ⟨j, _, hj⟩ := Finset.mem_image.1 hc; ⟨j, Subtype.ext hj⟩⟩
  let eqv : Fin n ≃ Fin S.card := (Equiv.ofBijective colOf hcolOf_bij).trans S.equivFin
  have heqv : ∀ i j, A i j = colMatrix S i (eqv j) := fun i j ↦
    (congrFun (show (S.equivFin.symm (eqv j)).1 = fun i ↦ A i j by simp [eqv, colOf]) i).symm
  refine ⟨fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ.trans eqv.toEmbedding, fun i j ↦ by rw [h i j, heqv]; rfl⟩,
    fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ.trans eqv.symm.toEmbedding, fun i j ↦ ?_⟩⟩
  have h' : F i j = colMatrix S (ρ i) (κ j) := h i j
  rw [h', heqv]; simp

/-- Configuration containment in `colMatrix S` expressed directly via injective column selection
into `S`. -/
theorem containsConfig_colMatrix_iff {m r p q : ℕ} {F : Matrix (Fin p) (Fin q) (Fin r)}
    {S : Finset (Fin m → Fin r)} :
    ContainsConfig F (colMatrix S) ↔
      ∃ (ρ : Fin p ↪ Fin m) (c : Fin q ↪ S), ∀ i j, F i j = (c j).1 (ρ i) :=
  ⟨fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ.trans S.equivFin.symm.toEmbedding, fun i j ↦ h i j⟩,
   fun ⟨ρ, c, h⟩ ↦ ⟨ρ, c.trans S.equivFin.toEmbedding, fun i j ↦ by simpa using h i j⟩⟩

/-- `forbFamily` equals the supremum of cardinalities of column sets avoiding `ℱ`. -/
theorem forbFamily_eq_sSup_colSet (m r : ℕ) (ℱ : MatrixFamily r) :
    forbFamily m r ℱ =
      sSup {k : ℕ | ∃ S : Finset (Fin m → Fin r),
        S.card = k ∧ ∀ F ∈ ℱ, AvoidsConfig F.2 (colMatrix S)} := by
  refine congrArg sSup ?_; ext k
  constructor
  · rintro ⟨A, hsimple, hA⟩
    let S : Finset (Fin m → Fin r) := Finset.univ.image fun j i ↦ A i j
    exact ⟨S, (Finset.card_image_of_injective _ hsimple).trans (Finset.card_fin _),
      fun F hF hc ↦ hA F hF ((containsConfig_iff_colMatrix hsimple).2 hc)⟩
  · rintro ⟨S, rfl, hS⟩; exact ⟨colMatrix S, isSimpleMatrix_colMatrix S, hS⟩

/-- The `3 × 2` `(0,1)`-matrix `M = [[0, 1], [0, 1], [1, 0]]`. -/
@[expose] def targetM : Matrix (Fin 3) (Fin 2) (Fin 2) :=
  Matrix.of ![![0, 1], ![0, 1], ![1, 0]]

theorem targetM_apply (i : Fin 3) (j : Fin 2) :
    targetM i j = ![![0, 1], ![0, 1], ![1, 0]] i j := rfl

@[simp] theorem targetM_00 : targetM 0 0 = 0 := rfl
@[simp] theorem targetM_01 : targetM 0 1 = 1 := rfl
@[simp] theorem targetM_10 : targetM 1 0 = 0 := rfl
@[simp] theorem targetM_11 : targetM 1 1 = 1 := rfl
@[simp] theorem targetM_20 : targetM 2 0 = 1 := rfl
@[simp] theorem targetM_21 : targetM 2 1 = 0 := rfl

/-- The `3 × 2` `r`-matrix lifting `targetM` into `Fin r` for `2 ≤ r`. -/
@[expose] def targetMR (r : ℕ) (hr : 2 ≤ r) : Matrix (Fin 3) (Fin 2) (Fin r) :=
  targetM.map (Fin.castLE hr)

@[simp]
theorem targetMR_apply (r : ℕ) (hr : 2 ≤ r) (i : Fin 3) (j : Fin 2) :
    targetMR r hr i j = Fin.castLE hr (targetM i j) := rfl

end MatricesAndForb

end Papers.arxiv_2312_11446
