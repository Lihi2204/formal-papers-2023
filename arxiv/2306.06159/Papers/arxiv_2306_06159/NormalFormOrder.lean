module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v2), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.Defs

/-!
# Pairing Matrices, Matrix Lexicographic Order, and Step 3 Selection Sort

Formalizes the vertex-facet pairing matrix, row-major lexicographic order on integer matrices,
Step 2 lexicographic maximization, and Step 3 column selection sort from Appendix B of Berglund–
He–Heyes–Hirst–Jejjala–Lukas (`arXiv:2306.06159v2`) under standard Lean axioms.

## Main declarations

* `pairingMatrix`, `pairingMatrix_def`, `pairingMatrix_apply`.
* `MatLexLT`, `MatLexLE`, `matLexLT_irrefl`, `matLexLT_asymm`, `matLexLT_trans`,
  `matLexLT_trichotomous`, `matLexLE_iff_not_lt`, `matLexLE_refl`, `matLexLE_antisymm`,
  `matLexLE_trans`, `matLexLE_total`.
* `matLexMin`, `matLexMin_mem`, `matLexMin_le`, `matLexMin_eq_of_mem_of_le`, `IsLexMaxPairing`,
  `exists_isLexMaxPairing`.
* `colMax`, `colSum`, `colKey`, `colKeyLT`, `colKeyLE`, `step3MinIdx`, `step3SortPerm`,
  `step3SortMat`, `step3SortMat_sorted`.

## Source correspondence

Formalizes `appendices.tex`, Section `\label{sec:NF}` (Appendix B,
Steps 1–3) of `arXiv:2306.06159v2`.

## Formalization notes

None in the ordering and selection-sort primitives formalized here (see `## Formalization Notes`
in `Papers/arxiv-2306.06159/README.md` for Appendix B Step 4 and Example 1 notes).
-/

public section

namespace Papers.arxiv_2306_06159

/-! ### 1. Pairing Matrices, Lexicographic Order, and Step 3 Selection Sort -/

section PairingAndSort

/-- Step 1 vertex-facet pairing matrix `PM_{ij} = ⟨w_i, v_j⟩ + c_i`. -/
@[expose] def pairingMatrix {Nf Nv n : ℕ} (W : Fin Nf → (Fin n → ℤ) × ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) : Matrix (Fin Nf) (Fin Nv) ℤ :=
  Matrix.of fun i j ↦ ∑ k : Fin n, (W i).1 k * V k j + (W i).2

/-- Definitional unfolding of `pairingMatrix`. -/
theorem pairingMatrix_def {Nf Nv n : ℕ} (W : Fin Nf → (Fin n → ℤ) × ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) :
    pairingMatrix W V = Matrix.of fun i j ↦ ∑ k : Fin n, (W i).1 k * V k j + (W i).2 := by rfl

/-- Entrywise evaluation of `pairingMatrix`. -/
@[simp] theorem pairingMatrix_apply {Nf Nv n : ℕ} (W : Fin Nf → (Fin n → ℤ) × ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) (i : Fin Nf) (j : Fin Nv) :
    pairingMatrix W V i j = ∑ k : Fin n, (W i).1 k * V k j + (W i).2 := by rfl

/-- Row-major (top-to-bottom, left-to-right) strict lexicographic order on `r × c` matrices. -/
def MatLexLT {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) : Prop :=
  ∃ i : Fin r, ∃ j : Fin c, (∀ i' : Fin r, i' < i → ∀ j' : Fin c, A i' j' = B i' j') ∧
    (∀ j' : Fin c, j' < j → A i j' = B i j') ∧ A i j < B i j

/-- Definitional characterization of `MatLexLT`. -/
theorem matLexLT_def {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) :
    MatLexLT A B ↔ ∃ i : Fin r, ∃ j : Fin c,
      (∀ i' : Fin r, i' < i → ∀ j' : Fin c, A i' j' = B i' j') ∧
        (∀ j' : Fin c, j' < j → A i j' = B i j') ∧ A i j < B i j := by rfl

/-- Row-major non-strict lexicographic order `A ≤_lex B`. -/
def MatLexLE {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) : Prop := A = B ∨ MatLexLT A B

/-- Definitional characterization of `MatLexLE`. -/
theorem matLexLE_def {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) :
    MatLexLE A B ↔ A = B ∨ MatLexLT A B := by rfl

/-- Decidability of `MatLexLT` on finite integer matrices. -/
scoped instance instDecidableMatLexLT {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) :
    Decidable (MatLexLT A B) :=
  let _ : ∀ i : Fin r,
      DecidablePred fun i' : Fin r ↦ i' < i → ∀ j' : Fin c, A i' j' = B i' j' :=
    fun _ _ ↦ @instDecidableForall _ _ inferInstance Fintype.decidableForallFintype
  let _ : ∀ (i : Fin r) (j : Fin c), DecidablePred fun j' : Fin c ↦ j' < j → A i j' = B i j' :=
    fun _ _ _ ↦ inferInstance
  let _ : ∀ i : Fin r, DecidablePred fun j : Fin c ↦
      (∀ i' : Fin r, i' < i → ∀ j' : Fin c, A i' j' = B i' j') ∧
        (∀ j' : Fin c, j' < j → A i j' = B i j') ∧ A i j < B i j := fun _ _ ↦
    @instDecidableAnd _ _ Fintype.decidableForallFintype
      (@instDecidableAnd _ _ Fintype.decidableForallFintype inferInstance)
  @decidable_of_iff _ _ (matLexLT_def A B).symm
    (@Fintype.decidableExistsFintype _ _ (fun _ ↦ Fintype.decidableExistsFintype)
      inferInstance)

/-- Decidability of `MatLexLE` on finite integer matrices. -/
scoped instance instDecidableMatLexLE {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) :
    Decidable (MatLexLE A B) := decidable_of_iff (A = B ∨ MatLexLT A B) (matLexLE_def A B).symm

/-- `MatLexLT` is irreflexive. -/
theorem matLexLT_irrefl {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : ¬ MatLexLT A A := by
  rintro ⟨_, _, -, -, hlt⟩; exact lt_irrefl _ hlt

/-- `MatLexLT` is asymmetric. -/
theorem matLexLT_asymm {r c : ℕ} {A B : Matrix (Fin r) (Fin c) ℤ} (h : MatLexLT A B) :
    ¬ MatLexLT B A := by
  rintro ⟨i₂, j₂, hi₂, hj₂, hlt₂⟩; obtain ⟨i₁, j₁, hi₁, hj₁, hlt₁⟩ := h
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · exact absurd (hi₂ i₁ hi j₁) hlt₁.ne'
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact absurd (hj₂ j₁ hj) hlt₁.ne'
    · exact lt_asymm hlt₁ hlt₂
    · exact absurd (hj₁ j₂ hj) hlt₂.ne'
  · exact absurd (hi₁ i₂ hi j₂) hlt₂.ne'

/-- `MatLexLT` is transitive. -/
theorem matLexLT_trans {r c : ℕ} {A B C : Matrix (Fin r) (Fin c) ℤ}
    (h₁ : MatLexLT A B) (h₂ : MatLexLT B C) : MatLexLT A C := by
  obtain ⟨i₁, j₁, hi₁, hj₁, hlt₁⟩ := h₁; obtain ⟨i₂, j₂, hi₂, hj₂, hlt₂⟩ := h₂
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · exact ⟨i₁, j₁, fun i' h j' ↦ (hi₁ i' h j').trans (hi₂ i' (h.trans hi) j'),
      fun j' h ↦ (hj₁ j' h).trans (hi₂ i₁ hi j'), (hi₂ i₁ hi j₁) ▸ hlt₁⟩
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact ⟨i₁, j₁, fun i' h j' ↦ (hi₁ i' h j').trans (hi₂ i' h j'),
        fun j' h ↦ (hj₁ j' h).trans (hj₂ j' (h.trans hj)), (hj₂ j₁ hj) ▸ hlt₁⟩
    · exact ⟨i₁, j₁, fun i' h j' ↦ (hi₁ i' h j').trans (hi₂ i' h j'),
        fun j' h ↦ (hj₁ j' h).trans (hj₂ j' h), hlt₁.trans hlt₂⟩
    · exact ⟨i₁, j₂, fun i' h j' ↦ (hi₁ i' h j').trans (hi₂ i' h j'),
        fun j' h ↦ (hj₁ j' (h.trans hj)).trans (hj₂ j' h), (hj₁ j₂ hj).symm ▸ hlt₂⟩
  · exact ⟨i₂, j₂, fun i' h j' ↦ (hi₁ i' (h.trans hi) j').trans (hi₂ i' h j'),
      fun j' h ↦ (hi₁ i₂ hi j').trans (hj₂ j' h), (hi₁ i₂ hi j₂).symm ▸ hlt₂⟩

/-- `MatLexLT` is trichotomous. -/
theorem matLexLT_trichotomous {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) :
    MatLexLT A B ∨ A = B ∨ MatLexLT B A := by
  classical
  by_cases heq : A = B; · exact Or.inr (Or.inl heq)
  have hne : ∃ i : Fin r, ∃ j : Fin c, A i j ≠ B i j := by
    by_contra h; push Not at h; exact heq (Matrix.ext h)
  let Sr := Finset.univ.filter fun i : Fin r ↦ ∃ j : Fin c, A i j ≠ B i j
  have hSr : Sr.Nonempty := let ⟨i, h⟩ := hne; ⟨i, by simpa [Sr] using h⟩
  let i₀ := Sr.min' hSr
  have hi₀ : ∀ i' < i₀, ∀ j', A i' j' = B i' j' := fun i' hi' j' ↦ by_contra fun h ↦
    not_le_of_gt hi' (Finset.min'_le Sr i' (by simpa [Sr] using ⟨j', h⟩))
  let Sc := Finset.univ.filter fun j : Fin c ↦ A i₀ j ≠ B i₀ j
  have hSc : Sc.Nonempty :=
    let ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.min'_mem Sr hSr)).2; ⟨j, by simpa [Sc] using hj⟩
  let j₀ := Sc.min' hSc
  have hj₀ : ∀ j' < j₀, A i₀ j' = B i₀ j' := fun j' hj' ↦ by_contra fun h ↦
    not_le_of_gt hj' (Finset.min'_le Sc j' (by simpa [Sc] using h))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.min'_mem Sc hSc)).2 with hlt | hgt
  · exact Or.inl ⟨i₀, j₀, hi₀, hj₀, hlt⟩
  · exact Or.inr (Or.inr
      ⟨i₀, j₀, fun i' h j' ↦ (hi₀ i' h j').symm, fun j' h ↦ (hj₀ j' h).symm, hgt⟩)

/-- `MatLexLE A B` holds iff `¬ MatLexLT B A`. -/
theorem matLexLE_iff_not_lt {r c : ℕ} {A B : Matrix (Fin r) (Fin c) ℤ} :
    MatLexLE A B ↔ ¬ MatLexLT B A :=
  ⟨fun h hba ↦ h.elim (fun e ↦ matLexLT_irrefl _ (e ▸ hba)) (fun h1 ↦ matLexLT_asymm h1 hba),
    fun h ↦ (matLexLT_trichotomous A B).elim Or.inr
      fun h' ↦ h'.elim (fun e ↦ Or.inl e) fun hgt ↦ absurd hgt h⟩

/-- `MatLexLE` is reflexive. -/
theorem matLexLE_refl {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : MatLexLE A A := Or.inl rfl

/-- `MatLexLE` is antisymmetric. -/
theorem matLexLE_antisymm {r c : ℕ} {A B : Matrix (Fin r) (Fin c) ℤ}
    (h₁ : MatLexLE A B) (h₂ : MatLexLE B A) : A = B :=
  h₁.elim id fun h1 ↦ h₂.elim Eq.symm fun h2 ↦ absurd h2 (matLexLT_asymm h1)

/-- `MatLexLE` is transitive. -/
theorem matLexLE_trans {r c : ℕ} {A B C : Matrix (Fin r) (Fin c) ℤ}
    (h₁ : MatLexLE A B) (h₂ : MatLexLE B C) : MatLexLE A C :=
  h₁.elim (fun e ↦ e ▸ h₂) fun h1 ↦ h₂.elim (fun e ↦ e ▸ Or.inr h1)
    fun h2 ↦ Or.inr (matLexLT_trans h1 h2)

/-- `MatLexLE` is total. -/
theorem matLexLE_total {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) : MatLexLE A B ∨ MatLexLE B A :=
  (matLexLT_trichotomous A B).elim (fun h ↦ Or.inl (Or.inr h))
    fun h ↦ h.elim (fun e ↦ Or.inl (Or.inl e)) fun h ↦ Or.inr (Or.inr h)

private lemma exists_matLexExtremum {r c : ℕ}
    (R : Matrix (Fin r) (Fin c) ℤ → Matrix (Fin r) (Fin c) ℤ → Prop) (hrefl : ∀ X, R X X)
    (htrans : ∀ {X Y Z}, R X Y → R Y Z → R X Z) (htotal : ∀ X Y, R X Y ∨ R Y X)
    (S : Finset (Matrix (Fin r) (Fin c) ℤ)) (hS : S.Nonempty) : ∃ M ∈ S, ∀ N ∈ S, R M N := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert A S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨A, Finset.mem_singleton_self A, fun N hN ↦ (Finset.mem_singleton.mp hN) ▸ hrefl A⟩
    · obtain ⟨M, hMS, hMR⟩ := ih hSne; rcases htotal A M with hAM | hMA
      · exact ⟨A, Finset.mem_insert_self A S, fun N hN ↦
          (Finset.mem_insert.mp hN).elim (fun h ↦ h ▸ hrefl _) (fun h ↦ htrans hAM (hMR N h))⟩
      · exact ⟨M, Finset.mem_insert_of_mem hMS, fun N hN ↦
          (Finset.mem_insert.mp hN).elim (fun h ↦ h ▸ hMA) (fun h ↦ hMR N h)⟩

/-- Lexicographic minimum of a finite set of `r × c` integer matrices (`0` on `∅`). -/
noncomputable def matLexMin {r c : ℕ} (S : Finset (Matrix (Fin r) (Fin c) ℤ)) :
    Matrix (Fin r) (Fin c) ℤ := by
  classical
  exact if hS : S.Nonempty then (exists_matLexExtremum MatLexLE matLexLE_refl
    (@matLexLE_trans r c) matLexLE_total S hS).choose else 0

private lemma matLexMin_spec {r c : ℕ} {S : Finset (Matrix (Fin r) (Fin c) ℤ)} (hS : S.Nonempty) :
    matLexMin S ∈ S ∧ ∀ N ∈ S, MatLexLE (matLexMin S) N := by
  classical
  dsimp only [matLexMin]; split_ifs
  exact (exists_matLexExtremum MatLexLE matLexLE_refl (@matLexLE_trans r c)
    matLexLE_total S hS).choose_spec

/-- The lexicographic minimum `matLexMin S` belongs to `S` whenever `S` is nonempty. -/
theorem matLexMin_mem {r c : ℕ} {S : Finset (Matrix (Fin r) (Fin c) ℤ)} (hS : S.Nonempty) :
    matLexMin S ∈ S := (matLexMin_spec hS).1

/-- Every element `N ∈ S` satisfies `MatLexLE (matLexMin S) N`. -/
theorem matLexMin_le {r c : ℕ} {S : Finset (Matrix (Fin r) (Fin c) ℤ)} (hS : S.Nonempty)
    {N : Matrix (Fin r) (Fin c) ℤ} (hN : N ∈ S) : MatLexLE (matLexMin S) N :=
  (matLexMin_spec hS).2 N hN

/-- Uniqueness of the lexicographic minimum of `S`. -/
theorem matLexMin_eq_of_mem_of_le {r c : ℕ} {S : Finset (Matrix (Fin r) (Fin c) ℤ)}
    {M : Matrix (Fin r) (Fin c) ℤ} (hM : M ∈ S) (hle : ∀ N ∈ S, MatLexLE M N) :
    matLexMin S = M := matLexLE_antisymm (matLexMin_le ⟨M, hM⟩ hM) (hle _ (matLexMin_mem ⟨M, hM⟩))

/-- Step 2 lexicographical maximality predicate on pairing matrices. -/
def IsLexMaxPairing {Nf Nv : ℕ} (PM : Matrix (Fin Nf) (Fin Nv) ℤ)
    (τ : Equiv.Perm (Fin Nf)) (σ : Equiv.Perm (Fin Nv)) : Prop :=
  ∀ (τ' : Equiv.Perm (Fin Nf)) (σ' : Equiv.Perm (Fin Nv)),
    MatLexLE (PM.submatrix τ' σ') (PM.submatrix τ σ)

/-- Definitional characterization of `IsLexMaxPairing`. -/
theorem isLexMaxPairing_def {Nf Nv : ℕ} (PM : Matrix (Fin Nf) (Fin Nv) ℤ)
    (τ : Equiv.Perm (Fin Nf)) (σ : Equiv.Perm (Fin Nv)) :
    IsLexMaxPairing PM τ σ ↔ ∀ (τ' : Equiv.Perm (Fin Nf)) (σ' : Equiv.Perm (Fin Nv)),
      MatLexLE (PM.submatrix τ' σ') (PM.submatrix τ σ) := by rfl

/-- Existence of a lexicographically maximal row/column permutation `(τ, σ)` for any `PM`. -/
theorem exists_isLexMaxPairing {Nf Nv : ℕ} (PM : Matrix (Fin Nf) (Fin Nv) ℤ) :
    ∃ (τ : Equiv.Perm (Fin Nf)) (σ : Equiv.Perm (Fin Nv)), IsLexMaxPairing PM τ σ := by
  classical
  let S := Finset.univ.image
    (fun p : Equiv.Perm (Fin Nf) × Equiv.Perm (Fin Nv) ↦ PM.submatrix p.1 p.2)
  have hS : S.Nonempty := ⟨PM.submatrix (1 : Equiv.Perm (Fin Nf)) (1 : Equiv.Perm (Fin Nv)),
    Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_matLexExtremum (fun X Y ↦ MatLexLE Y X)
    matLexLE_refl (fun h₁ h₂ ↦ matLexLE_trans h₂ h₁) (fun X Y ↦ (matLexLE_total X Y).symm) S hS
  obtain ⟨⟨τ, σ⟩, -, rfl⟩ := Finset.mem_image.mp hM
  exact ⟨τ, σ, fun τ' σ' ↦ hmax _ (Finset.mem_image.mpr ⟨(τ', σ'), Finset.mem_univ _, rfl⟩)⟩

/-- Column maximum `c_M(j) = max_i M_{ij}` (`0` when `Nf = 0`). -/
@[expose] def colMax {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) : ℤ :=
  if h : 0 < Nf then
    let _ : Nonempty (Fin Nf) := ⟨⟨0, h⟩⟩; Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i j)
  else 0

/-- Definitional unfolding of `colMax`. -/
theorem colMax_def {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) :
    colMax M j = if h : 0 < Nf then
      let _ : Nonempty (Fin Nf) := ⟨⟨0, h⟩⟩; Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i j)
    else 0 := by rfl

/-- Column sum `s_M(j) = ∑_i M_{ij}`. -/
@[expose] def colSum {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) : ℤ :=
  ∑ i : Fin Nf, M i j

/-- Definitional unfolding of `colSum`. -/
theorem colSum_def {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) :
    colSum M j = ∑ i : Fin Nf, M i j := by rfl

/-- Step 3 sorting key `(c_M(j), s_M(j))` of column `j`. -/
@[expose] def colKey {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) : ℤ × ℤ :=
  (colMax M j, colSum M j)

/-- Definitional unfolding of `colKey`. -/
theorem colKey_def {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) (j : Fin Nv) :
    colKey M j = (colMax M j, colSum M j) := by rfl

/-- Column permutation invariance of `colKey`. -/
@[simp] theorem colKey_submatrix_id {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ)
    (σ : Equiv.Perm (Fin Nv)) (j : Fin Nv) :
    colKey (M.submatrix id σ) j = colKey M (σ j) := by rfl

/-- Strict lexicographic comparison on column keys `(c_M, s_M)`. -/
@[expose] def colKeyLT (a b : ℤ × ℤ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Definitional characterization of `colKeyLT`. -/
theorem colKeyLT_def (a b : ℤ × ℤ) :
    colKeyLT a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by rfl

/-- Non-strict lexicographic comparison on column keys `(c_M, s_M)`. -/
@[expose] def colKeyLE (a b : ℤ × ℤ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Definitional characterization of `colKeyLE`. -/
theorem colKeyLE_def (a b : ℤ × ℤ) :
    colKeyLE a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by rfl

/-- Decidability of `colKeyLT`. -/
scoped instance instDecidableColKeyLT (a b : ℤ × ℤ) : Decidable (colKeyLT a b) :=
  inferInstanceAs <| Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Decidability of `colKeyLE`. -/
scoped instance instDecidableColKeyLE (a b : ℤ × ℤ) : Decidable (colKeyLE a b) :=
  inferInstanceAs <| Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

private lemma colKeyLE_trans {a b c : ℤ × ℤ} (h₁ : colKeyLE a b) (h₂ : colKeyLE b c) :
    colKeyLE a c := by
  rcases h₁ with h1 | ⟨e1, h1⟩ <;> rcases h₂ with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

private lemma colKeyLE_of_not_colKeyLT {a b : ℤ × ℤ} (h : ¬ colKeyLT b a) : colKeyLE a b := by
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_of_not_gt fun hba ↦ h (Or.inr ⟨heq.symm, hba⟩)⟩
  · exact absurd (Or.inl hgt) h

/-- Inner selection-sort pass picking the first `k ≥ i` minimizing `key (p k)`. -/
@[expose] def step3MinIdx {Nv : ℕ} (key : Fin Nv → ℤ × ℤ) (p : Equiv.Perm (Fin Nv)) (i : Fin Nv) :
    Fin Nv :=
  ((List.finRange Nv).drop (i.1 + 1)).foldl
    (fun k j ↦ if colKeyLT (key (p j)) (key (p k)) then j else k) i

/-- Definitional unfolding of `step3MinIdx`. -/
theorem step3MinIdx_def {Nv : ℕ} (key : Fin Nv → ℤ × ℤ) (p : Equiv.Perm (Fin Nv)) (i : Fin Nv) :
    step3MinIdx key p i = ((List.finRange Nv).drop (i.1 + 1)).foldl
      (fun k j ↦ if colKeyLT (key (p j)) (key (p k)) then j else k) i := by rfl

private lemma mem_drop_finRange_iff {N : ℕ} {i j : Fin N} :
    j ∈ (List.finRange N).drop (i.1 + 1) ↔ i < j := by
  rw [List.mem_iff_getElem]; refine ⟨fun ⟨m, hm, hget⟩ ↦ ?_, fun hij ↦ ?_⟩
  · simp only [List.getElem_drop, List.getElem_finRange] at hget
    rw [← hget, Fin.lt_def]; simp; omega
  · refine ⟨j.1 - (i.1 + 1), by rw [List.length_drop, List.length_finRange]; omega, Fin.ext ?_⟩
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega

private lemma step3MinIdx_spec {Nv : ℕ} (key : Fin Nv → ℤ × ℤ) (p : Equiv.Perm (Fin Nv))
    (i : Fin Nv) : i ≤ step3MinIdx key p i ∧
      ∀ j : Fin Nv, i ≤ j → colKeyLE (key (p (step3MinIdx key p i))) (key (p j)) := by
  let f : Fin Nv → Fin Nv → Fin Nv := fun k j ↦ if colKeyLT (key (p j)) (key (p k)) then j else k
  have hfold : ∀ (L : List (Fin Nv)) (k₀ : Fin Nv), i ≤ k₀ → (∀ x ∈ L, i ≤ x) →
      i ≤ L.foldl f k₀ ∧ colKeyLE (key (p (L.foldl f k₀))) (key (p k₀)) ∧
        ∀ x ∈ L, colKeyLE (key (p (L.foldl f k₀))) (key (p x)) := by
    intro L; induction L with
    | nil => intro k₀ hk₀ _; exact ⟨hk₀, Or.inr ⟨rfl, le_rfl⟩, fun _ h ↦ by simp at h⟩
    | cons a L ih =>
      intro k₀ hk₀ hL; have ha : i ≤ a := hL a List.mem_cons_self
      obtain ⟨h1, h2, h3⟩ := ih (f k₀ a) (by dsimp [f]; split_ifs <;> assumption)
        (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
      have hk : colKeyLE (key (p (f k₀ a))) (key (p k₀)) := by
        dsimp [f]; split_ifs with hlt
        · exact hlt.elim Or.inl fun ⟨e, h⟩ ↦ Or.inr ⟨e, h.le⟩
        · exact Or.inr ⟨rfl, le_rfl⟩
      have ha' : colKeyLE (key (p (f k₀ a))) (key (p a)) := by
        dsimp [f]; split_ifs with hlt
        · exact Or.inr ⟨rfl, le_rfl⟩
        · exact colKeyLE_of_not_colKeyLT hlt
      exact ⟨h1, colKeyLE_trans h2 hk, fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun h ↦ by subst h; exact colKeyLE_trans h2 ha') (h3 x)⟩
  obtain ⟨h1, h2, h3⟩ := hfold ((List.finRange Nv).drop (i.1 + 1)) i le_rfl
    (fun x hx ↦ (mem_drop_finRange_iff.mp hx).le)
  exact ⟨h1, fun j hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h2)
    fun hlt ↦ h3 j (mem_drop_finRange_iff.mpr hlt)⟩

/-- Step 3 column permutation computed by selection sort on `(c_M, s_M)`. -/
@[expose] def step3SortPerm {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) : Equiv.Perm (Fin Nv) :=
  (List.finRange Nv).foldl (fun p i ↦ p * Equiv.swap i (step3MinIdx (colKey M) p i)) 1

/-- Definitional unfolding of `step3SortPerm`. -/
theorem step3SortPerm_def {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) :
    step3SortPerm M =
      (List.finRange Nv).foldl (fun p i ↦ p * Equiv.swap i (step3MinIdx (colKey M) p i)) 1 := by
  rfl

/-- Step 3 sorted pairing matrix `M := PM^{max}.submatrix id (step3SortPerm PM^{max})`. -/
@[expose] def step3SortMat {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) :
    Matrix (Fin Nf) (Fin Nv) ℤ :=
  M.submatrix id (step3SortPerm M)

/-- Definitional unfolding of `step3SortMat`. -/
theorem step3SortMat_def {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ) :
    step3SortMat M = M.submatrix id (step3SortPerm M) := by rfl

private def step3PrefixPerm {Nv : ℕ} (key : Fin Nv → ℤ × ℤ) (m : ℕ) : Equiv.Perm (Fin Nv) :=
  ((List.finRange Nv).take m).foldl (fun p i ↦ p * Equiv.swap i (step3MinIdx key p i)) 1

private lemma step3_prefix_invariant {Nv : ℕ} (key : Fin Nv → ℤ × ℤ) :
    ∀ (m : ℕ), m ≤ Nv → ∀ (a b : Fin Nv), a.1 < m → a ≤ b →
      colKeyLE (key (step3PrefixPerm key m a)) (key (step3PrefixPerm key m b)) := by
  intro m hm; induction m with
  | zero => intro _ _ ha; exact absurd ha (Nat.not_lt_zero _)
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    let p := step3PrefixPerm key m; let i₀ : Fin Nv := ⟨m, hm⟩; let k := step3MinIdx key p i₀
    have hp_next : step3PrefixPerm key (m + 1) = p * Equiv.swap i₀ k := by
      have htake : (List.finRange Nv).take (m + 1) = (List.finRange Nv).take m ++ [i₀] := by
        rw [List.take_add_one,
          List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm),
          List.getElem_finRange]
        rfl
      dsimp only [step3PrefixPerm]; rw [htake, List.foldl_append]; rfl
    rw [hp_next]; obtain ⟨hi₀_le_k, hk_min⟩ := step3MinIdx_spec key p i₀
    intro a b ha hab; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hsw : ∀ c : Fin Nv, i₀ ≤ c → i₀ ≤ Equiv.swap i₀ k c := fun c hc ↦ by
      by_cases h1 : c = i₀; · subst h1; rw [Equiv.swap_apply_left]; exact hi₀_le_k
      · by_cases h2 : c = k; · subst h2; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha_lt | ha_eq
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt ha_lt)
        (Fin.ne_of_lt (lt_of_lt_of_le ha_lt hi₀_le_k))]
      by_cases hb_lt : b.1 < m
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt hb_lt)
          (Fin.ne_of_lt (lt_of_lt_of_le hb_lt hi₀_le_k))]; exact hprev a b ha_lt hab
      · exact hprev a (Equiv.swap i₀ k b) ha_lt
          (le_trans (Fin.lt_def.mp ha_lt).le (hsw b (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hb_lt))))
    · obtain rfl : a = i₀ := Fin.ext ha_eq
      rw [Equiv.swap_apply_left]; exact hk_min (Equiv.swap i₀ k b) (hsw b hab)

/-- **Step 3 Correctness**: `step3SortMat M` has nondecreasing `(c_M, s_M)` column keys. -/
theorem step3SortMat_sorted {Nf Nv : ℕ} (M : Matrix (Fin Nf) (Fin Nv) ℤ)
    {j₁ j₂ : Fin Nv} (h : j₁ ≤ j₂) :
    colKeyLE (colKey (step3SortMat M) j₁) (colKey (step3SortMat M) j₂) := by
  have hinv := step3_prefix_invariant (colKey M) Nv le_rfl j₁ j₂ j₁.isLt h
  simpa only [step3SortMat_def, colKey_submatrix_id, step3PrefixPerm, step3SortPerm,
    List.take_of_length_le (by rw [List.length_finRange])] using hinv

end PairingAndSort

end Papers.arxiv_2306_06159

end
