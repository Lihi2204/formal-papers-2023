module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruizhong Wei, "Combinatorial Analysis of
   Coded Caching Schemes", arXiv:2311.15178 (v2), https://arxiv.org/abs/2311.15178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Placement Delivery Arrays: Core Definitions and Structural Operations

Core combinatorial definitions, optimality parameters, symbol-frequency double-counting identities,
and structural array operations for placement delivery arrays (PDAs) in centralized coded caching.

## Main declarations

* `Papers.arxiv_2311_15178.IsPDA`, `Papers.arxiv_2311_15178.isPDA_def`,
  `Papers.arxiv_2311_15178.isPDA_iff`,
  `Papers.arxiv_2311_15178.emptyRows`, `Papers.arxiv_2311_15178.symRows`,
  `Papers.arxiv_2311_15178.ofNatGrid`,
  `Papers.arxiv_2311_15178.isPDA_ofNatGrid_iff`: definition of an $F \times K$ placement delivery
  array with
  $Z$ empty cells per column, row/column empty-cell and symbol-row finsets, and a decidable
  criterion for `ℕ`-valued grids.
* `Papers.arxiv_2311_15178.HasPDA`, `Papers.arxiv_2311_15178.exists_hasPDA`,
  `Papers.arxiv_2311_15178.minPackets`,
  `Papers.arxiv_2311_15178.IsOptimalPDA`: existence of PDAs for all $Z \le F$, minimum delivery
  packet count
  $s(F, K, Z)$, and optimal PDAs.
* `Papers.arxiv_2311_15178.IsRegularPDA`, `Papers.arxiv_2311_15178.exists_regular_equiv`,
  `Papers.arxiv_2311_15178.IsRPDA`:
  regular PDAs (normalized first column), row-permutation equivalence to regular form, and
  restricted PDAs (RPDAs) meeting the ceiling lower bound $\lceil K(F - Z) / (Z + 1) \rceil$.
* `Papers.arxiv_2311_15178.usedSymbols`, `Papers.arxiv_2311_15178.symFreq`,
  `Papers.arxiv_2311_15178.freqCount`,
  `Papers.arxiv_2311_15178.symFreq_le_succ_empty`,
  `Papers.arxiv_2311_15178.sum_freqCount_eq_card`,
  `Papers.arxiv_2311_15178.sum_mul_freqCount_eq`, `Papers.arxiv_2311_15178.total_filled_cells`:
  alphabet restriction,
  symbol frequency bound $\le Z + 1$, and double-counting identities for filled cells and symbol
  multiplicities.
* `Papers.arxiv_2311_15178.permuteRows`, `Papers.arxiv_2311_15178.permuteCols`,
  `Papers.arxiv_2311_15178.mapSymbols`,
  `Papers.arxiv_2311_15178.subCols`, `Papers.arxiv_2311_15178.minPackets_mono_K`,
  `Papers.arxiv_2311_15178.subRows`,
  `Papers.arxiv_2311_15178.hConcat`, `Papers.arxiv_2311_15178.minPackets_add_le`,
  `Papers.arxiv_2311_15178.diagBlowup`,
  `Papers.arxiv_2311_15178.transposePDA`, and `Papers.arxiv_2311_15178.demoPDA`: symmetry,
  sub-array, concatenation,
  diagonal blow-up, and transpose operations, together with the $2 \times 2$ benchmark RPDA.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v2`):
* Definition `\label{def-PDA}` (Section 2, lines 198–215): `Papers.arxiv_2311_15178.IsPDA`,
  `Papers.arxiv_2311_15178.ofNatGrid`, `Papers.arxiv_2311_15178.isPDA_ofNatGrid_iff`.
* Examples `\label{e.demo}` and 2.2 (lines 130–139, 243–256): `Papers.arxiv_2311_15178.demoPDA`,
  `Papers.arxiv_2311_15178.isPDA_demoPDA`, `Papers.arxiv_2311_15178.isRPDA_demoPDA`.
* Definition 2.3 (unlabelled, Section 2, lines 263–266): `Papers.arxiv_2311_15178.HasPDA`,
  `Papers.arxiv_2311_15178.exists_hasPDA`, `Papers.arxiv_2311_15178.minPackets`,
  `Papers.arxiv_2311_15178.IsOptimalPDA`.
* Regular PDAs (Section 2, lines 339–345): `Papers.arxiv_2311_15178.IsRegularPDA`,
  `Papers.arxiv_2311_15178.exists_regular_equiv`.
* Maximum symbol frequency (Section 2, lines 375–382): `Papers.arxiv_2311_15178.symFreq`,
  `Papers.arxiv_2311_15178.symFreq_le_succ_empty`.
* Definition `\label{def-RPDA}` and column operations (Section 3, lines 445–455, 529–555):
  `Papers.arxiv_2311_15178.IsRPDA`, `Papers.arxiv_2311_15178.hConcat`,
  `Papers.arxiv_2311_15178.subCols`.
* Frequency distribution equations (5)–(6) (Section 4, lines 1064–1070):
  `Papers.arxiv_2311_15178.usedSymbols`, `Papers.arxiv_2311_15178.freqCount`,
  `Papers.arxiv_2311_15178.sum_freqCount_eq_card`,
  `Papers.arxiv_2311_15178.sum_mul_freqCount_eq`, `Papers.arxiv_2311_15178.total_filled_cells`.
* Transpose and diagonal blow-up constructions (Section 4, lines 1321–1335, 1671–1691,
  2061–2068): `Papers.arxiv_2311_15178.transposePDA`, `Papers.arxiv_2311_15178.diagBlowup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section CorePDA

/-- An `F × K` array `R` with entries in `Option S` (`none` representing an empty cell) is a
placement delivery array `PDA(F, K, Z)` over `S` if:
1. every column contains exactly `Z` empty cells;
2. no symbol appears more than once in any row;
3. no symbol appears more than once in any column;
4. whenever `(j₁, k₁) ≠ (j₂, k₂)` hold the same symbol `t`, the opposite corners `(j₁, k₂)` and
   `(j₂, k₁)` are empty. -/
def IsPDA (F K Z : ℕ) {S : Type*} (R : Fin F → Fin K → Option S) : Prop :=
  (∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).card = Z) ∧
  (∀ j : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S, R j k₁ = some t → R j k₂ = some t → k₁ = k₂) ∧
  (∀ k : Fin K, ∀ j₁ j₂ : Fin F, ∀ t : S, R j₁ k = some t → R j₂ k = some t → j₁ = j₂) ∧
  (∀ j₁ j₂ : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S,
    (j₁, k₁) ≠ (j₂, k₂) → R j₁ k₁ = some t → R j₂ k₂ = some t →
      R j₁ k₂ = none ∧ R j₂ k₁ = none)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.IsPDA`. -/
theorem isPDA_def {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S} :
    IsPDA F K Z R ↔
      (∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).card = Z) ∧
      (∀ j : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S, R j k₁ = some t → R j k₂ = some t → k₁ = k₂) ∧
      (∀ k : Fin K, ∀ j₁ j₂ : Fin F, ∀ t : S, R j₁ k = some t → R j₂ k = some t → j₁ = j₂) ∧
      (∀ j₁ j₂ : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S,
        (j₁, k₁) ≠ (j₂, k₂) → R j₁ k₁ = some t → R j₂ k₂ = some t →
          R j₁ k₂ = none ∧ R j₂ k₁ = none) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2311_15178.IsPDA` using `R j k = none` in the empty-cell
count. -/
theorem isPDA_iff {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S} :
    IsPDA F K Z R ↔
      (∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ R j k = none).card = Z) ∧
      (∀ j : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S, R j k₁ = some t → R j k₂ = some t → k₁ = k₂) ∧
      (∀ k : Fin K, ∀ j₁ j₂ : Fin F, ∀ t : S, R j₁ k = some t → R j₂ k = some t → j₁ = j₂) ∧
      (∀ j₁ j₂ : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S,
        (j₁, k₁) ≠ (j₂, k₂) → R j₁ k₁ = some t → R j₂ k₂ = some t →
          R j₁ k₂ = none ∧ R j₂ k₁ = none) := by
  simp only [isPDA_def, Option.isNone_iff_eq_none]

/-- Each column of a `PDA(F, K, Z)` contains `Z` empty cells. -/
theorem IsPDA.card_empty_col {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (k : Fin K) :
    (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).card = Z :=
  hR.1 k

/-- When `Z ≤ F`, each column of a `PDA(F, K, Z)` contains `F - Z` non-empty cells. -/
theorem IsPDA.card_filled_col {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (hZ : Z ≤ F) (k : Fin K) :
    (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome).card = F - Z := by
  have hsum :
      (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).card +
        (Finset.univ.filter fun j : Fin F ↦ ¬(R j k).isNone).card =
      (Finset.univ (α := Fin F)).card :=
    Finset.card_filter_add_card_filter_not fun j : Fin F ↦ (R j k).isNone
  have hneg :
      (Finset.univ.filter fun j : Fin F ↦ ¬(R j k).isNone) =
        (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome) := by
    ext j
    simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
  rw [hR.card_empty_col k, hneg, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- No symbol appears twice in the same row of a PDA. -/
theorem IsPDA.row_inj {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {j : Fin F} {k₁ k₂ : Fin K} {t : S}
    (h₁ : R j k₁ = some t) (h₂ : R j k₂ = some t) : k₁ = k₂ :=
  hR.2.1 j k₁ k₂ t h₁ h₂

/-- No symbol appears twice in the same column of a PDA. -/
theorem IsPDA.col_inj {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {k : Fin K} {j₁ j₂ : Fin F} {t : S}
    (h₁ : R j₁ k = some t) (h₂ : R j₂ k = some t) : j₁ = j₂ :=
  hR.2.2.1 k j₁ j₂ t h₁ h₂

/-- Equal symbols at distinct positions in a PDA lie in distinct rows and distinct columns. -/
theorem IsPDA.ne_of_eq_some {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {j₁ j₂ : Fin F} {k₁ k₂ : Fin K} {t : S}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) (h₁ : R j₁ k₁ = some t) (h₂ : R j₂ k₂ = some t) :
    j₁ ≠ j₂ ∧ k₁ ≠ k₂ :=
  ⟨fun hj ↦ hne (Prod.ext hj (hR.row_inj (hj ▸ h₁) h₂)),
   fun hk ↦ hne (Prod.ext (hR.col_inj (hk ▸ h₁) h₂) hk)⟩

/-- Equal symbols at distinct positions force both opposite corners of the rectangle to be empty. -/
theorem IsPDA.rect_empty {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {j₁ j₂ : Fin F} {k₁ k₂ : Fin K} {t : S}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) (h₁ : R j₁ k₁ = some t) (h₂ : R j₂ k₂ = some t) :
    R j₁ k₂ = none ∧ R j₂ k₁ = none :=
  hR.2.2.2 j₁ j₂ k₁ k₂ t hne h₁ h₂

/-- Equal symbols at distinct positions force the `(j₁, k₂)` corner to be empty. -/
theorem IsPDA.rect_empty_left {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {j₁ j₂ : Fin F} {k₁ k₂ : Fin K} {t : S}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) (h₁ : R j₁ k₁ = some t) (h₂ : R j₂ k₂ = some t) :
    R j₁ k₂ = none :=
  (hR.rect_empty hne h₁ h₂).1

/-- Equal symbols at distinct positions force the `(j₂, k₁)` corner to be empty. -/
theorem IsPDA.rect_empty_right {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) {j₁ j₂ : Fin F} {k₁ k₂ : Fin K} {t : S}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) (h₁ : R j₁ k₁ = some t) (h₂ : R j₂ k₂ = some t) :
    R j₂ k₁ = none :=
  (hR.rect_empty hne h₁ h₂).2

/-- The finset of row indices where column `k` of `R` is empty. -/
def emptyRows {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S) (k : Fin K) :
    Finset (Fin F) :=
  Finset.univ.filter fun j : Fin F ↦ (R j k).isNone

/-- Definitional unfolding of `Papers.arxiv_2311_15178.emptyRows`. -/
theorem emptyRows_def {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S) (k : Fin K) :
    emptyRows R k = Finset.univ.filter fun j : Fin F ↦ (R j k).isNone :=
  rfl

@[simp]
theorem mem_emptyRows {F K : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    {k : Fin K} {j : Fin F} :
    j ∈ emptyRows R k ↔ R j k = none := by
  simp [emptyRows, Option.isNone_iff_eq_none]

/-- Every column of a `PDA(F, K, Z)` has `Z` empty rows. -/
theorem IsPDA.card_emptyRows {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (k : Fin K) :
    (emptyRows R k).card = Z :=
  hR.card_empty_col k

/-- The finset of row indices in which symbol `t` appears in `R`. -/
def symRows {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) : Finset (Fin F) :=
  Finset.univ.filter fun j : Fin F ↦ ∃ k : Fin K, R j k = some t

/-- Definitional unfolding of `Papers.arxiv_2311_15178.symRows`. -/
theorem symRows_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) :
    symRows R t = Finset.univ.filter fun j : Fin F ↦ ∃ k : Fin K, R j k = some t :=
  rfl

@[simp]
theorem mem_symRows {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {t : S} {j : Fin F} :
    j ∈ symRows R t ↔ ∃ k : Fin K, R j k = some t := by
  simp [symRows]

/-- Convert a `ℕ`-valued grid `g` into an `Option (Fin s)` array by mapping `0` to `none` and
`n + 1` (with `n < s`) to `some ⟨n, _⟩`. -/
def ofNatGrid {F K s : ℕ} (g : Fin F → Fin K → ℕ) : Fin F → Fin K → Option (Fin s) :=
  fun j k ↦
    match g j k with
    | 0 => none
    | n + 1 => if h : n < s then some ⟨n, h⟩ else none

/-- Definitional unfolding of `Papers.arxiv_2311_15178.ofNatGrid`. -/
theorem ofNatGrid_def {F K s : ℕ} (g : Fin F → Fin K → ℕ) (j : Fin F) (k : Fin K) :
    ofNatGrid (s := s) g j k =
      match g j k with
      | 0 => none
      | n + 1 => if h : n < s then some ⟨n, h⟩ else none :=
  rfl

private theorem ofNatGrid_eq_none_iff {F K s : ℕ} {g : Fin F → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s) (j : Fin F) (k : Fin K) :
    ofNatGrid (s := s) g j k = none ↔ g j k = 0 := by
  rw [ofNatGrid_def]
  rcases h : g j k with _ | n
  · simp
  · have hn : n < s := by have := hg j k; omega
    simp [hn]

private theorem ofNatGrid_eq_some_iff {F K s : ℕ} {g : Fin F → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s) (j : Fin F) (k : Fin K) (t : Fin s) :
    ofNatGrid (s := s) g j k = some t ↔ g j k = t.val + 1 := by
  rw [ofNatGrid_def]
  rcases h : g j k with _ | n
  · simp
  · have hn : n < s := by have := hg j k; omega
    simp [hn, Fin.ext_iff, eq_comm]

/-- Decidable characterization of `IsPDA F K Z (ofNatGrid g)` when all grid entries are bounded
by `s`. -/
theorem isPDA_ofNatGrid_iff {F K Z s : ℕ} {g : Fin F → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s) :
    IsPDA F K Z (ofNatGrid (s := s) g) ↔
      (∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ g j k = 0).card = Z) ∧
      (∀ j : Fin F, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
        ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂) ∧
      (∀ k : Fin K, ∀ j₁ : Fin F, g j₁ k ≠ 0 →
        ∀ j₂ : Fin F, g j₁ k = g j₂ k → j₁ = j₂) ∧
      (∀ j₁ : Fin F, ∀ k₁ : Fin K, g j₁ k₁ ≠ 0 →
        ∀ j₂ : Fin F, ∀ k₂ : Fin K, g j₁ k₁ = g j₂ k₂ → (j₁, k₁) ≠ (j₂, k₂) →
          g j₁ k₂ = 0 ∧ g j₂ k₁ = 0) := by
  rw [isPDA_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hfilt :
          (Finset.univ.filter fun j : Fin F ↦ g j k = 0) =
            (Finset.univ.filter fun j : Fin F ↦ ofNatGrid (s := s) g j k = none) := by
        ext j
        simp [ofNatGrid_eq_none_iff hg]
      rw [hfilt, h1 k]
    · intro j k₁ hne k₂ heq
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hlt : n < s := by have := hg j k₁; omega
      have hs₁ : ofNatGrid (s := s) g j k₁ = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j k₁ ⟨n, hlt⟩).mpr hn
      have hs₂ : ofNatGrid (s := s) g j k₂ = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j k₂ ⟨n, hlt⟩).mpr (heq ▸ hn)
      exact h2 j k₁ k₂ ⟨n, hlt⟩ hs₁ hs₂
    · intro k j₁ hne j₂ heq
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hlt : n < s := by have := hg j₁ k; omega
      have hs₁ : ofNatGrid (s := s) g j₁ k = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j₁ k ⟨n, hlt⟩).mpr hn
      have hs₂ : ofNatGrid (s := s) g j₂ k = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j₂ k ⟨n, hlt⟩).mpr (heq ▸ hn)
      exact h3 k j₁ j₂ ⟨n, hlt⟩ hs₁ hs₂
    · intro j₁ k₁ hne j₂ k₂ heq hpair
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hlt : n < s := by have := hg j₁ k₁; omega
      have hs₁ : ofNatGrid (s := s) g j₁ k₁ = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j₁ k₁ ⟨n, hlt⟩).mpr hn
      have hs₂ : ofNatGrid (s := s) g j₂ k₂ = some ⟨n, hlt⟩ :=
        (ofNatGrid_eq_some_iff hg j₂ k₂ ⟨n, hlt⟩).mpr (heq ▸ hn)
      obtain ⟨hl, hr⟩ := h4 j₁ j₂ k₁ k₂ ⟨n, hlt⟩ hpair hs₁ hs₂
      exact ⟨(ofNatGrid_eq_none_iff hg j₁ k₂).mp hl, (ofNatGrid_eq_none_iff hg j₂ k₁).mp hr⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hfilt :
          (Finset.univ.filter fun j : Fin F ↦ ofNatGrid (s := s) g j k = none) =
            (Finset.univ.filter fun j : Fin F ↦ g j k = 0) := by
        ext j
        simp [ofNatGrid_eq_none_iff hg]
      rw [hfilt, h1 k]
    · intro j k₁ k₂ t hs₁ hs₂
      have hg₁ := (ofNatGrid_eq_some_iff hg j k₁ t).mp hs₁
      have hg₂ := (ofNatGrid_eq_some_iff hg j k₂ t).mp hs₂
      exact h2 j k₁ (by omega) k₂ (by omega)
    · intro k j₁ j₂ t hs₁ hs₂
      have hg₁ := (ofNatGrid_eq_some_iff hg j₁ k t).mp hs₁
      have hg₂ := (ofNatGrid_eq_some_iff hg j₂ k t).mp hs₂
      exact h3 k j₁ (by omega) j₂ (by omega)
    · intro j₁ j₂ k₁ k₂ t hpair hs₁ hs₂
      have hg₁ := (ofNatGrid_eq_some_iff hg j₁ k₁ t).mp hs₁
      have hg₂ := (ofNatGrid_eq_some_iff hg j₂ k₂ t).mp hs₂
      obtain ⟨hl, hr⟩ := h4 j₁ k₁ (by omega) j₂ k₂ (by omega) hpair
      exact ⟨(ofNatGrid_eq_none_iff hg j₁ k₂).mpr hl, (ofNatGrid_eq_none_iff hg j₂ k₁).mpr hr⟩

end CorePDA

section StructuralOps

/-- Permute the rows of `R` by a permutation `σ : Equiv.Perm (Fin F)`. -/
def permuteRows {F K : ℕ} {S : Type*} (σ : Equiv.Perm (Fin F))
    (R : Fin F → Fin K → Option S) : Fin F → Fin K → Option S :=
  fun j k ↦ R (σ j) k

@[simp]
theorem permuteRows_apply {F K : ℕ} {S : Type*} (σ : Equiv.Perm (Fin F))
    (R : Fin F → Fin K → Option S) (j : Fin F) (k : Fin K) :
    permuteRows σ R j k = R (σ j) k :=
  rfl

/-- Permuting rows preserves `IsPDA F K Z`. -/
theorem IsPDA.permuteRows {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (σ : Equiv.Perm (Fin F)) :
    IsPDA F K Z (Papers.arxiv_2311_15178.permuteRows σ R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hmap :
        (Finset.univ.filter fun
            j : Fin F ↦ (Papers.arxiv_2311_15178.permuteRows σ R j k).isNone) =
          (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).map σ.symm.toEmbedding := by
      ext j
      simp
    rw [hmap, Finset.card_map, hR.card_empty_col k]
  · intro j k₁ k₂ t h₁ h₂
    exact hR.row_inj h₁ h₂
  · intro k j₁ j₂ t h₁ h₂
    exact σ.injective (hR.col_inj h₁ h₂)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    have hne' : (σ j₁, k₁) ≠ (σ j₂, k₂) := by
      intro h
      rcases Prod.mk.inj h with ⟨hj, hk⟩
      exact hne (Prod.ext (σ.injective hj) hk)
    exact hR.rect_empty hne' h₁ h₂

/-- Permute the columns of `R` by a permutation `τ : Equiv.Perm (Fin K)`. -/
def permuteCols {F K : ℕ} {S : Type*} (τ : Equiv.Perm (Fin K))
    (R : Fin F → Fin K → Option S) : Fin F → Fin K → Option S :=
  fun j k ↦ R j (τ k)

@[simp]
theorem permuteCols_apply {F K : ℕ} {S : Type*} (τ : Equiv.Perm (Fin K))
    (R : Fin F → Fin K → Option S) (j : Fin F) (k : Fin K) :
    permuteCols τ R j k = R j (τ k) :=
  rfl

/-- Permuting columns preserves `IsPDA F K Z`. -/
theorem IsPDA.permuteCols {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (τ : Equiv.Perm (Fin K)) :
    IsPDA F K Z (Papers.arxiv_2311_15178.permuteCols τ R) := by
  refine ⟨fun k ↦ hR.card_empty_col (τ k), ?_, ?_, ?_⟩
  · intro j k₁ k₂ t h₁ h₂
    exact τ.injective (hR.row_inj h₁ h₂)
  · intro k j₁ j₂ t h₁ h₂
    exact hR.col_inj h₁ h₂
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    have hne' : (j₁, τ k₁) ≠ (j₂, τ k₂) := by
      intro h
      rcases Prod.mk.inj h with ⟨hj, hk⟩
      exact hne (Prod.ext hj (τ.injective hk))
    exact hR.rect_empty hne' h₁ h₂

/-- Relabel the symbols of `R` along an injective map `f : S ↪ T`. -/
def mapSymbols {F K : ℕ} {S T : Type*} (f : S ↪ T)
    (R : Fin F → Fin K → Option S) : Fin F → Fin K → Option T :=
  fun j k ↦ (R j k).map f

@[simp]
theorem mapSymbols_apply {F K : ℕ} {S T : Type*} (f : S ↪ T)
    (R : Fin F → Fin K → Option S) (j : Fin F) (k : Fin K) :
    mapSymbols f R j k = (R j k).map f :=
  rfl

/-- Relabeling symbols along an embedding preserves `IsPDA F K Z`. -/
theorem IsPDA.mapSymbols {F K Z : ℕ} {S T : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (f : S ↪ T) :
    IsPDA F K Z (Papers.arxiv_2311_15178.mapSymbols f R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simpa [Papers.arxiv_2311_15178.mapSymbols] using hR.card_empty_col k
  · intro j k₁ k₂ u h₁ h₂
    rw [mapSymbols_apply, Option.map_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨t₁, ht₁, rfl⟩
    rcases h₂ with ⟨t₂, ht₂, hf⟩
    exact hR.row_inj ht₁ (f.injective hf ▸ ht₂)
  · intro k j₁ j₂ u h₁ h₂
    rw [mapSymbols_apply, Option.map_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨t₁, ht₁, rfl⟩
    rcases h₂ with ⟨t₂, ht₂, hf⟩
    exact hR.col_inj ht₁ (f.injective hf ▸ ht₂)
  · intro j₁ j₂ k₁ k₂ u hne h₁ h₂
    rw [mapSymbols_apply, Option.map_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨t₁, ht₁, rfl⟩
    rcases h₂ with ⟨t₂, ht₂, hf⟩
    obtain ⟨hl, hr⟩ := hR.rect_empty hne ht₁ (f.injective hf ▸ ht₂)
    simp [hl, hr]

/-- Select a sub-array of `K'` columns of `R` along an embedding `ι : Fin K' ↪ Fin K`. -/
def subCols {F K K' : ℕ} {S : Type*} (ι : Fin K' ↪ Fin K)
    (R : Fin F → Fin K → Option S) : Fin F → Fin K' → Option S :=
  fun j k ↦ R j (ι k)

@[simp]
theorem subCols_apply {F K K' : ℕ} {S : Type*} (ι : Fin K' ↪ Fin K)
    (R : Fin F → Fin K → Option S) (j : Fin F) (k : Fin K') :
    subCols ι R j k = R j (ι k) :=
  rfl

/-- Selecting any subset of columns preserves `IsPDA F K' Z`. -/
theorem IsPDA.subCols {F K K' Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (ι : Fin K' ↪ Fin K) :
    IsPDA F K' Z (Papers.arxiv_2311_15178.subCols ι R) := by
  refine ⟨fun k ↦ hR.card_empty_col (ι k), ?_, ?_, ?_⟩
  · intro j k₁ k₂ t h₁ h₂
    exact ι.injective (hR.row_inj h₁ h₂)
  · intro k j₁ j₂ t h₁ h₂
    exact hR.col_inj h₁ h₂
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    have hne' : (j₁, ι k₁) ≠ (j₂, ι k₂) := by
      intro h
      rcases Prod.mk.inj h with ⟨hj, hk⟩
      exact hne (Prod.ext hj (ι.injective hk))
    exact hR.rect_empty hne' h₁ h₂

/-- Select a sub-array of `F'` rows of `R` along an embedding `ι : Fin F' ↪ Fin F`. -/
def subRows {F F' K : ℕ} {S : Type*} (ι : Fin F' ↪ Fin F)
    (R : Fin F → Fin K → Option S) : Fin F' → Fin K → Option S :=
  fun j k ↦ R (ι j) k

@[simp]
theorem subRows_apply {F F' K : ℕ} {S : Type*} (ι : Fin F' ↪ Fin F)
    (R : Fin F → Fin K → Option S) (j : Fin F') (k : Fin K) :
    subRows ι R j k = R (ι j) k :=
  rfl

/-- Deleting rows whose entries are all non-empty preserves `IsPDA F' K Z`. -/
theorem IsPDA.subRows_of_empty_outside {F F' K Z : ℕ} {S : Type*}
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (ι : Fin F' ↪ Fin F)
    (h_out : ∀ j : Fin F, j ∉ Set.range ι → ∀ k : Fin K, (R j k).isSome) :
    IsPDA F' K Z (Papers.arxiv_2311_15178.subRows ι R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hmap :
        (Finset.univ.filter fun
            j' : Fin F' ↦ (Papers.arxiv_2311_15178.subRows ι R j' k).isNone).map ι =
          (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone) := by
      ext j
      simp only [Finset.mem_map, subRows_apply]
      constructor
      · rintro ⟨j', hj', rfl⟩
        simpa using hj'
      · intro hj
        have hj_none : (R j k).isNone = true := (Finset.mem_filter.mp hj).2
        have hmem : j ∈ Set.range ι := by
          by_contra hnot
          have hsome := h_out j hnot k
          rw [Option.isNone_iff_eq_none] at hj_none
          simp [hj_none] at hsome
        rcases hmem with ⟨j', rfl⟩
        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_none⟩, rfl⟩
    rw [← Finset.card_map ι, hmap, hR.card_empty_col k]
  · intro j k₁ k₂ t h₁ h₂
    exact hR.row_inj h₁ h₂
  · intro k j₁ j₂ t h₁ h₂
    exact ι.injective (hR.col_inj h₁ h₂)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    have hne' : (ι j₁, k₁) ≠ (ι j₂, k₂) := by
      intro h
      rcases Prod.mk.inj h with ⟨hj, hk⟩
      exact hne (Prod.ext (ι.injective hj) hk)
    exact hR.rect_empty hne' h₁ h₂

/-- Horizontal concatenation of two `F`-row arrays with disjoint symbol alphabets `S₁ ⊕ S₂`. -/
def hConcat {F K₁ K₂ : ℕ} {S₁ S₂ : Type*}
    (R₁ : Fin F → Fin K₁ → Option S₁) (R₂ : Fin F → Fin K₂ → Option S₂) :
    Fin F → Fin (K₁ + K₂) → Option (S₁ ⊕ S₂) :=
  fun j k ↦ Fin.addCases (fun k₁ ↦ (R₁ j k₁).map Sum.inl) (fun k₂ ↦ (R₂ j k₂).map Sum.inr) k

@[simp]
theorem hConcat_apply_left {F K₁ K₂ : ℕ} {S₁ S₂ : Type*}
    (R₁ : Fin F → Fin K₁ → Option S₁) (R₂ : Fin F → Fin K₂ → Option S₂)
    (j : Fin F) (k₁ : Fin K₁) :
    hConcat R₁ R₂ j (Fin.castAdd K₂ k₁) = (R₁ j k₁).map Sum.inl := by
  simp [hConcat]

@[simp]
theorem hConcat_apply_right {F K₁ K₂ : ℕ} {S₁ S₂ : Type*}
    (R₁ : Fin F → Fin K₁ → Option S₁) (R₂ : Fin F → Fin K₂ → Option S₂)
    (j : Fin F) (k₂ : Fin K₂) :
    hConcat R₁ R₂ j (Fin.natAdd K₁ k₂) = (R₂ j k₂).map Sum.inr := by
  simp [hConcat]

/-- Horizontal concatenation of a `PDA(F, K₁, Z)` and a `PDA(F, K₂, Z)` yields a
`PDA(F, K₁ + K₂, Z)` over `S₁ ⊕ S₂`. -/
theorem IsPDA.hConcat {F K₁ K₂ Z : ℕ} {S₁ S₂ : Type*}
    {R₁ : Fin F → Fin K₁ → Option S₁} {R₂ : Fin F → Fin K₂ → Option S₂}
    (hR₁ : IsPDA F K₁ Z R₁) (hR₂ : IsPDA F K₂ Z R₂) :
    IsPDA F (K₁ + K₂) Z (Papers.arxiv_2311_15178.hConcat R₁ R₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    cases k using Fin.addCases with
    | left k₁ => simpa using hR₁.card_empty_col k₁
    | right k₂ => simpa using hR₂.card_empty_col k₂
  · intro j k₁ k₂ t h₁ h₂
    cases k₁ using Fin.addCases with
    | left a₁ =>
      cases k₂ using Fin.addCases with
      | left a₂ =>
        simp only [hConcat_apply_left, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨s₁, hs₁, rfl⟩
        rcases h₂ with ⟨s₂, hs₂, h_eq⟩
        exact congrArg (Fin.castAdd K₂) (hR₁.row_inj hs₁ (Sum.inl.inj h_eq ▸ hs₂))
      | right b₂ =>
        simp only [hConcat_apply_left, hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨_, _, rfl⟩
        rcases h₂ with ⟨_, _, h_eq⟩
        cases h_eq
    | right b₁ =>
      cases k₂ using Fin.addCases with
      | left a₂ =>
        simp only [hConcat_apply_left, hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨_, _, rfl⟩
        rcases h₂ with ⟨_, _, h_eq⟩
        cases h_eq
      | right b₂ =>
        simp only [hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨s₁, hs₁, rfl⟩
        rcases h₂ with ⟨s₂, hs₂, h_eq⟩
        exact congrArg (Fin.natAdd K₁) (hR₂.row_inj hs₁ (Sum.inr.inj h_eq ▸ hs₂))
  · intro k j₁ j₂ t h₁ h₂
    cases k using Fin.addCases with
    | left a =>
      simp only [hConcat_apply_left, Option.map_eq_some_iff] at h₁ h₂
      rcases h₁ with ⟨s₁, hs₁, rfl⟩
      rcases h₂ with ⟨s₂, hs₂, h_eq⟩
      exact hR₁.col_inj hs₁ (Sum.inl.inj h_eq ▸ hs₂)
    | right b =>
      simp only [hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
      rcases h₁ with ⟨s₁, hs₁, rfl⟩
      rcases h₂ with ⟨s₂, hs₂, h_eq⟩
      exact hR₂.col_inj hs₁ (Sum.inr.inj h_eq ▸ hs₂)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    cases k₁ using Fin.addCases with
    | left a₁ =>
      cases k₂ using Fin.addCases with
      | left a₂ =>
        simp only [hConcat_apply_left, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨s₁, hs₁, rfl⟩
        rcases h₂ with ⟨s₂, hs₂, h_eq⟩
        have hne' : (j₁, a₁) ≠ (j₂, a₂) := by
          intro h
          rcases Prod.mk.inj h with ⟨hj, ha⟩
          exact hne (Prod.ext hj (congrArg (Fin.castAdd K₂) ha))
        obtain ⟨hl, hr⟩ := hR₁.rect_empty hne' hs₁ (Sum.inl.inj h_eq ▸ hs₂)
        simp [hl, hr]
      | right b₂ =>
        simp only [hConcat_apply_left, hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨_, _, rfl⟩
        rcases h₂ with ⟨_, _, h_eq⟩
        cases h_eq
    | right b₁ =>
      cases k₂ using Fin.addCases with
      | left a₂ =>
        simp only [hConcat_apply_left, hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨_, _, rfl⟩
        rcases h₂ with ⟨_, _, h_eq⟩
        cases h_eq
      | right b₂ =>
        simp only [hConcat_apply_right, Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨s₁, hs₁, rfl⟩
        rcases h₂ with ⟨s₂, hs₂, h_eq⟩
        have hne' : (j₁, b₁) ≠ (j₂, b₂) := by
          intro h
          rcases Prod.mk.inj h with ⟨hj, hb⟩
          exact hne (Prod.ext hj (congrArg (Fin.natAdd K₁) hb))
        obtain ⟨hl, hr⟩ := hR₂.rect_empty hne' hs₁ (Sum.inr.inj h_eq ▸ hs₂)
        simp [hl, hr]

private def splitMul (t F : ℕ) : Fin (t * F) ≃ Fin F × Fin t :=
  (finCongr (Nat.mul_comm t F)).trans finProdFinEquiv.symm

/-- `t`-fold diagonal blow-up of `R`, replacing each cell by a `t × t` diagonal block. -/
def diagBlowup {F K : ℕ} {S : Type*} (t : ℕ) (R : Fin F → Fin K → Option S) :
    Fin (t * F) → Fin (t * K) → Option S :=
  fun j k ↦
    if j.val % t = k.val % t then
      R ⟨j.val / t, (Nat.div_lt_iff_lt_mul
          (Nat.pos_of_ne_zero fun h ↦ by have := j.isLt; simp [h] at this)).mpr
          (by simpa [Nat.mul_comm] using j.isLt)⟩
        ⟨k.val / t, (Nat.div_lt_iff_lt_mul
          (Nat.pos_of_ne_zero fun h ↦ by have := k.isLt; simp [h] at this)).mpr
          (by simpa [Nat.mul_comm] using k.isLt)⟩
    else
      none

/-- Definitional unfolding of `Papers.arxiv_2311_15178.diagBlowup`. -/
theorem diagBlowup_def {F K : ℕ} {S : Type*} (t : ℕ) (R : Fin F → Fin K → Option S)
    (j : Fin (t * F)) (k : Fin (t * K)) :
    diagBlowup t R j k =
      if j.val % t = k.val % t then
        R ⟨j.val / t, (Nat.div_lt_iff_lt_mul
            (Nat.pos_of_ne_zero fun h ↦ by have := j.isLt; simp [h] at this)).mpr
            (by simpa [Nat.mul_comm] using j.isLt)⟩
          ⟨k.val / t, (Nat.div_lt_iff_lt_mul
            (Nat.pos_of_ne_zero fun h ↦ by have := k.isLt; simp [h] at this)).mpr
            (by simpa [Nat.mul_comm] using k.isLt)⟩
      else
        none :=
  rfl

private theorem diagBlowup_eq_splitMul {F K : ℕ} {S : Type*} (t : ℕ)
    (R : Fin F → Fin K → Option S) (j : Fin (t * F)) (k : Fin (t * K)) :
    diagBlowup t R j k =
      if j.val % t = k.val % t then
        R (splitMul t F j).1 (splitMul t K k).1
      else
        none :=
  rfl

/-- For `t > 0`, the `t`-fold diagonal blow-up of a `PDA(F, K, Z)` is a
`PDA(t * F, t * K, (t - 1) * F + Z)`. -/
theorem IsPDA.diagBlowup {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    {t : ℕ} (ht : 0 < t) (hR : IsPDA F K Z R) :
    IsPDA (t * F) (t * K) ((t - 1) * F + Z) (Papers.arxiv_2311_15178.diagBlowup t R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    let k₀ : Fin K := (splitMul t K k).1
    let r₀ : Fin t := ⟨k.val % t, Nat.mod_lt k.val ht⟩
    let A : Finset (Fin F × Fin t) := Finset.univ ×ˢ (Finset.univ.erase r₀)
    let B : Finset (Fin F × Fin t) := emptyRows R k₀ ×ˢ {r₀}
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton] at hpA hpB
      exact hpA.2.1 hpB.2
    have hbij :
        (Finset.univ.filter fun
            j : Fin (t * F) ↦ (Papers.arxiv_2311_15178.diagBlowup t R j k).isNone) =
          (A ∪ B).map (splitMul t F).symm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hj
        refine ⟨splitMul t F j, ?_, (splitMul t F).symm_apply_apply j⟩
        by_cases hmod : j.val % t = k.val % t
        · apply Finset.mem_union_right
          simp only [B, Finset.mem_product, mem_emptyRows, Finset.mem_singleton, k₀, r₀]
          refine ⟨?_, Fin.ext hmod⟩
          rw [diagBlowup_eq_splitMul, Option.isNone_iff_eq_none] at hj
          simpa [hmod] using hj
        · apply Finset.mem_union_left
          simp only [A, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_erase,
            Finset.mem_univ, and_true, r₀]
          intro heq
          exact hmod (congrArg Fin.val heq)
      · rintro ⟨⟨j₀, r⟩, hp, rfl⟩
        have hval : ((splitMul t F).symm (j₀, r)).val = r.val + t * j₀.val := rfl
        have hdiv : ((splitMul t F).symm (j₀, r)).val / t = j₀.val := by
          rw [hval, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
        have hmod : ((splitMul t F).symm (j₀, r)).val % t = r.val := by
          rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        have hfst : (splitMul t F ((splitMul t F).symm (j₀, r))).1 = j₀ :=
          Fin.ext hdiv
        rw [diagBlowup_eq_splitMul, Option.isNone_iff_eq_none]
        rcases Finset.mem_union.mp hp with hpA | hpB
        · simp only [A, Finset.mem_product, Finset.mem_erase, r₀] at hpA
          have hne : r.val ≠ k.val % t := fun h ↦ hpA.2.1 (Fin.ext h)
          simp [hmod, hne]
        · simp only [B, Finset.mem_product, mem_emptyRows, Finset.mem_singleton, k₀, r₀] at hpB
          have heq : r.val = k.val % t := congrArg Fin.val hpB.2
          simp [hmod, heq, hpB.1]
    rw [hbij, Finset.card_map, Finset.card_union_of_disjoint hdisj]
    have hA : A.card = (t - 1) * F := by
      simp [A, Finset.card_erase_of_mem (Finset.mem_univ r₀), Nat.mul_comm]
    have hB : B.card = Z := by
      simp [B, hR.card_emptyRows k₀]
    rw [hA, hB]
  · intro j k₁ k₂ s h₁ h₂
    rw [diagBlowup_eq_splitMul] at h₁ h₂
    by_cases hm₁ : j.val % t = k₁.val % t
    · by_cases hm₂ : j.val % t = k₂.val % t
      · have h₁' : R (splitMul t F j).1 (splitMul t K k₁).1 = some s := by
          simpa [hm₁] using h₁
        have h₂' : R (splitMul t F j).1 (splitMul t K k₂).1 = some s := by
          simpa [hm₂] using h₂
        have hdiv_eq : k₁.val / t = k₂.val / t := congrArg Fin.val (hR.row_inj h₁' h₂')
        exact Fin.ext (by
          rw [← Nat.div_add_mod k₁.val t, ← Nat.div_add_mod k₂.val t, hdiv_eq, ← hm₁, hm₂])
      · simp [hm₂] at h₂
    · simp [hm₁] at h₁
  · intro k j₁ j₂ s h₁ h₂
    rw [diagBlowup_eq_splitMul] at h₁ h₂
    by_cases hm₁ : j₁.val % t = k.val % t
    · by_cases hm₂ : j₂.val % t = k.val % t
      · have h₁' : R (splitMul t F j₁).1 (splitMul t K k).1 = some s := by
          simpa [hm₁] using h₁
        have h₂' : R (splitMul t F j₂).1 (splitMul t K k).1 = some s := by
          simpa [hm₂] using h₂
        have hdiv_eq : j₁.val / t = j₂.val / t := congrArg Fin.val (hR.col_inj h₁' h₂')
        exact Fin.ext (by
          rw [← Nat.div_add_mod j₁.val t, ← Nat.div_add_mod j₂.val t, hdiv_eq, hm₁, hm₂])
      · simp [hm₂] at h₂
    · simp [hm₁] at h₁
  · intro j₁ j₂ k₁ k₂ s hne h₁ h₂
    rw [diagBlowup_eq_splitMul] at h₁ h₂
    by_cases hm₁ : j₁.val % t = k₁.val % t
    · by_cases hm₂ : j₂.val % t = k₂.val % t
      · have h₁' : R (splitMul t F j₁).1 (splitMul t K k₁).1 = some s := by
          simpa [hm₁] using h₁
        have h₂' : R (splitMul t F j₂).1 (splitMul t K k₂).1 = some s := by
          simpa [hm₂] using h₂
        rw [diagBlowup_eq_splitMul, diagBlowup_eq_splitMul]
        by_cases hcross : j₁.val % t = k₂.val % t
        · have hmod_all : j₁.val % t = j₂.val % t ∧ k₁.val % t = k₂.val % t := by omega
          have hdiv_ne : ((splitMul t F j₁).1, (splitMul t K k₁).1) ≠
              ((splitMul t F j₂).1, (splitMul t K k₂).1) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨hj_sub, hk_sub⟩
            have hj_div : j₁.val / t = j₂.val / t := congrArg Fin.val hj_sub
            have hk_div : k₁.val / t = k₂.val / t := congrArg Fin.val hk_sub
            have hj_eq : j₁ = j₂ := Fin.ext (by
              rw [← Nat.div_add_mod j₁.val t, ← Nat.div_add_mod j₂.val t, hj_div, hmod_all.1])
            have hk_eq : k₁ = k₂ := Fin.ext (by
              rw [← Nat.div_add_mod k₁.val t, ← Nat.div_add_mod k₂.val t, hk_div, hmod_all.2])
            exact hne (Prod.ext hj_eq hk_eq)
          obtain ⟨hl, hr⟩ := hR.rect_empty hdiv_ne h₁' h₂'
          have hcross₂ : j₂.val % t = k₁.val % t := by omega
          simp [hcross, hcross₂, hl, hr]
        · have hcross₂ : ¬(j₂.val % t = k₁.val % t) := by omega
          simp [hcross, hcross₂]
      · simp [hm₂] at h₂
    · simp [hm₁] at h₁

/-- Transpose an `F × K` array `R` into a `K × F` array. -/
def transposePDA {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S) :
    Fin K → Fin F → Option S :=
  fun k j ↦ R j k

@[simp]
theorem transposePDA_apply {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S)
    (k : Fin K) (j : Fin F) :
    transposePDA R k j = R j k :=
  rfl

/-- If every row of a `PDA(F, K, Z)` contains `Z'` empty cells, its transpose is a
`PDA(K, F, Z')`. -/
theorem IsPDA.transposePDA {F K Z Z' : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R)
    (hrow : ∀ j : Fin F, (Finset.univ.filter fun k : Fin K ↦ (R j k).isNone).card = Z') :
    IsPDA K F Z' (Papers.arxiv_2311_15178.transposePDA R) := by
  refine ⟨hrow, ?_, ?_, ?_⟩
  · intro k j₁ j₂ t h₁ h₂
    exact hR.col_inj h₁ h₂
  · intro j k₁ k₂ t h₁ h₂
    exact hR.row_inj h₁ h₂
  · intro k₁ k₂ j₁ j₂ t hne h₁ h₂
    have hne' : (j₁, k₁) ≠ (j₂, k₂) := by
      intro h
      rcases Prod.mk.inj h with ⟨hj, hk⟩
      exact hne (Prod.ext hk hj)
    exact (hR.rect_empty hne' h₁ h₂).symm

end StructuralOps

section MinPacketsAndOptimality

/-- Predicate asserting that there exists an `F × K` PDA with `Z` empty cells per column over
an alphabet of `s` symbols. -/
def HasPDA (F K Z s : ℕ) : Prop :=
  ∃ R : Fin F → Fin K → Option (Fin s), IsPDA F K Z R

/-- Definitional unfolding of `Papers.arxiv_2311_15178.HasPDA`. -/
theorem hasPDA_def {F K Z s : ℕ} :
    HasPDA F K Z s ↔ ∃ R : Fin F → Fin K → Option (Fin s), IsPDA F K Z R :=
  Iff.rfl

/-- Whenever `Z ≤ F`, there exists a `PDA(F, K, Z)` using at most `K * (F - Z)` symbols,
constructed by leaving the first `Z` rows empty and assigning distinct symbols to all remaining
cells. -/
theorem exists_hasPDA (F K Z : ℕ) (hZ : Z ≤ F) : ∃ s, HasPDA F K Z s := by
  let idxEquiv : Fin (F - Z) × Fin K ≃ Fin (K * (F - Z)) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (F - Z) K))
  let R : Fin F → Fin K → Option (Fin (K * (F - Z))) :=
    fun j k ↦
      if h : j.val < Z then
        none
      else
        some (idxEquiv (⟨j.val - Z, Nat.sub_lt_sub_right (Nat.not_lt.mp h) j.isLt⟩, k))
  refine ⟨K * (F - Z), R, ?_, ?_, ?_, ?_⟩
  · intro k
    have hmap :
        (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone) =
          Finset.univ.map (Fin.castLEEmb hZ) := by
      ext j
      rw [Finset.mem_map]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castLEEmb, R]
      constructor
      · intro hj
        by_cases hlt : j.val < Z
        · exact ⟨⟨j.val, hlt⟩, rfl⟩
        · rw [dite_eq_right hlt] at hj
          simp at hj
      · rintro ⟨i, rfl⟩
        simp [i.isLt]
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro j k₁ k₂ t h₁ h₂
    simp only [R] at h₁ h₂
    by_cases hlt : j.val < Z
    · rw [dite_eq_left hlt] at h₁
      cases h₁
    · rw [dite_eq_right hlt] at h₁ h₂
      have heq := idxEquiv.injective (Option.some.inj (h₁.trans h₂.symm))
      exact congrArg Prod.snd heq
  · intro k j₁ j₂ t h₁ h₂
    simp only [R] at h₁ h₂
    by_cases hlt₁ : j₁.val < Z
    · rw [dite_eq_left hlt₁] at h₁
      cases h₁
    · by_cases hlt₂ : j₂.val < Z
      · rw [dite_eq_left hlt₂] at h₂
        cases h₂
      · rw [dite_eq_right hlt₁] at h₁
        rw [dite_eq_right hlt₂] at h₂
        have heq := idxEquiv.injective (Option.some.inj (h₁.trans h₂.symm))
        have hsub : j₁.val - Z = j₂.val - Z := congrArg (Fin.val ∘ Prod.fst) heq
        exact Fin.ext (by omega)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    simp only [R] at h₁ h₂
    by_cases hlt₁ : j₁.val < Z
    · rw [dite_eq_left hlt₁] at h₁
      cases h₁
    · by_cases hlt₂ : j₂.val < Z
      · rw [dite_eq_left hlt₂] at h₂
        cases h₂
      · rw [dite_eq_right hlt₁] at h₁
        rw [dite_eq_right hlt₂] at h₂
        have heq := idxEquiv.injective (Option.some.inj (h₁.trans h₂.symm))
        have hsub : j₁.val - Z = j₂.val - Z := congrArg (Fin.val ∘ Prod.fst) heq
        have hj : j₁ = j₂ := Fin.ext (by omega)
        have hk : k₁ = k₂ := congrArg Prod.snd heq
        exact False.elim (hne (Prod.ext hj hk))

/-- Minimum number of delivery packets `s(F, K, Z)` over all `PDA(F, K, Z)` arrays, guarded by
`hZ : Z ≤ F`. -/
noncomputable def minPackets (F K Z : ℕ) (hZ : Z ≤ F) : ℕ :=
  @Nat.find (HasPDA F K Z) (Classical.decPred _) (exists_hasPDA F K Z hZ)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.minPackets`. -/
theorem minPackets_def (F K Z : ℕ) (hZ : Z ≤ F) :
    minPackets F K Z hZ =
      @Nat.find (HasPDA F K Z) (Classical.decPred _) (exists_hasPDA F K Z hZ) :=
  rfl

/-- There exists a `PDA(F, K, Z)` achieving `minPackets F K Z hZ` symbols. -/
theorem minPackets_spec (F K Z : ℕ) (hZ : Z ≤ F) :
    HasPDA F K Z (minPackets F K Z hZ) :=
  @Nat.find_spec (HasPDA F K Z) (Classical.decPred _) (exists_hasPDA F K Z hZ)

/-- Upper bound on `minPackets F K Z hZ` from any `PDA(F, K, Z)` on `Fin s`. -/
theorem minPackets_le {F K Z s : ℕ} (hZ : Z ≤ F) (hs : HasPDA F K Z s) :
    minPackets F K Z hZ ≤ s :=
  @Nat.find_min' (HasPDA F K Z) (Classical.decPred _) (exists_hasPDA F K Z hZ) s hs

/-- Lower bound on `minPackets F K Z hZ` from a uniform lower bound on all `PDA(F, K, Z)`s. -/
theorem le_minPackets {F K Z m : ℕ} (hZ : Z ≤ F)
    (hm : ∀ s : ℕ, HasPDA F K Z s → m ≤ s) :
    m ≤ minPackets F K Z hZ :=
  hm (minPackets F K Z hZ) (minPackets_spec F K Z hZ)

/-- Upper bound `minPackets F K Z hZ ≤ Fintype.card S` from any `PDA(F, K, Z)` over a finite
alphabet `S`. -/
theorem minPackets_le_of_isPDA {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hZ : Z ≤ F) (hR : IsPDA F K Z R) :
    minPackets F K Z hZ ≤ Fintype.card S :=
  minPackets_le hZ ⟨mapSymbols (Fintype.equivFin S).toEmbedding R, hR.mapSymbols _⟩

/-- `HasPDA F K Z s` holds if and only if there exists a finite type `S` of cardinality `s`
supporting a `PDA(F, K, Z)`. -/
theorem hasPDA_iff_exists_fintype (F K Z s : ℕ) :
    HasPDA F K Z s ↔
      ∃ (S : Type) (_ : Fintype S) (R : Fin F → Fin K → Option S),
        IsPDA F K Z R ∧ Fintype.card S = s := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨Fin s, inferInstance, R, hR, Fintype.card_fin s⟩
  · rintro ⟨S, inst, R, hR, hcard⟩
    let e : S ↪ Fin s := ((Fintype.equivFin S).trans (finCongr hcard)).toEmbedding
    exact ⟨mapSymbols e R, hR.mapSymbols e⟩

/-- A `PDA(F, K, Z)` over a finite alphabet `S` is optimal if
`Fintype.card S = minPackets F K Z hZ`. -/
def IsOptimalPDA (F K Z : ℕ) (hZ : Z ≤ F) {S : Type*} [Fintype S]
    (R : Fin F → Fin K → Option S) : Prop :=
  IsPDA F K Z R ∧ Fintype.card S = minPackets F K Z hZ

/-- Definitional unfolding of `Papers.arxiv_2311_15178.IsOptimalPDA`. -/
theorem isOptimalPDA_def {F K Z : ℕ} {hZ : Z ≤ F} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} :
    IsOptimalPDA F K Z hZ R ↔ IsPDA F K Z R ∧ Fintype.card S = minPackets F K Z hZ :=
  Iff.rfl

/-- A `PDA(F, K, Z)` over a finite alphabet `S` with `Fintype.card S ≤ minPackets F K Z hZ` is
optimal. -/
theorem IsOptimalPDA.of_le_minPackets {F K Z : ℕ} {hZ : Z ≤ F} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R)
    (hle : Fintype.card S ≤ minPackets F K Z hZ) :
    IsOptimalPDA F K Z hZ R :=
  ⟨hR, le_antisymm hle (minPackets_le_of_isPDA hZ hR)⟩

/-- Monotonicity of `minPackets F K Z hZ` in the number of users `K`. -/
theorem minPackets_mono_K {F K₁ K₂ Z : ℕ} (hZ : Z ≤ F) (hK : K₁ ≤ K₂) :
    minPackets F K₁ Z hZ ≤ minPackets F K₂ Z hZ := by
  rcases minPackets_spec F K₂ Z hZ with ⟨R, hR⟩
  exact minPackets_le hZ ⟨subCols (Fin.castLEEmb hK) R, hR.subCols (Fin.castLEEmb hK)⟩

/-- Subadditivity of `minPackets F K Z hZ` in `K`. -/
theorem minPackets_add_le {F Z : ℕ} (hZ : Z ≤ F) (K₁ K₂ : ℕ) :
    minPackets F (K₁ + K₂) Z hZ ≤ minPackets F K₁ Z hZ + minPackets F K₂ Z hZ := by
  rcases minPackets_spec F K₁ Z hZ with ⟨R₁, hR₁⟩
  rcases minPackets_spec F K₂ Z hZ with ⟨R₂, hR₂⟩
  have hcat := hR₁.hConcat hR₂
  have hle := minPackets_le_of_isPDA hZ hcat
  simpa using hle

end MinPacketsAndOptimality

section RegularAndRPDA

/-- A `PDA(F, K, Z)` with `K > 0` is regular along an embedding `e : Fin (F - Z) ↪ S` if its
first column has symbols `e 0, e 1, ..., e (F - Z - 1)` in rows `0, ..., F - Z - 1` and empty
cells in rows `F - Z, ..., F - 1`. -/
def IsRegularPDA (F K Z : ℕ) {S : Type*} (hK : 0 < K) (e : Fin (F - Z) ↪ S)
    (R : Fin F → Fin K → Option S) : Prop :=
  IsPDA F K Z R ∧
    ∀ j : Fin F, R j ⟨0, hK⟩ = if h : j.val < F - Z then some (e ⟨j.val, h⟩) else none

/-- Definitional unfolding of `Papers.arxiv_2311_15178.IsRegularPDA`. -/
theorem isRegularPDA_def {F K Z : ℕ} {S : Type*} {hK : 0 < K} {e : Fin (F - Z) ↪ S}
    {R : Fin F → Fin K → Option S} :
    IsRegularPDA F K Z hK e R ↔
      IsPDA F K Z R ∧
        ∀ j : Fin F, R j ⟨0, hK⟩ = if h : j.val < F - Z then some (e ⟨j.val, h⟩) else none :=
  Iff.rfl

/-- Every `PDA(F, K, Z)` with `K > 0` and `Z ≤ F` is row-permutation equivalent to a regular
PDA. -/
theorem exists_regular_equiv {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) (hK : 0 < K) (hZ : Z ≤ F) :
    ∃ (σ : Equiv.Perm (Fin F)) (e : Fin (F - Z) ↪ S),
      IsRegularPDA F K Z hK e (permuteRows σ R) := by
  let k₀ : Fin K := ⟨0, hK⟩
  let N : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ (R j k₀).isSome
  let E : Finset (Fin F) := emptyRows R k₀
  have hN : N.card = F - Z := hR.card_filled_col hZ k₀
  have hE : E.card = Z := hR.card_emptyRows k₀
  let fN : Fin (F - Z) ≃ {j : Fin F // j ∈ N} :=
    (finCongr hN.symm).trans N.equivFin.symm
  have hNE : ∀ j : Fin F, j ∉ N ↔ j ∈ E := by
    intro j
    simp [N, E, Option.isSome_iff_ne_none]
  let fE : Fin Z ≃ {j : Fin F // j ∉ N} :=
    (finCongr hE.symm).trans (E.equivFin.symm.trans (Equiv.subtypeEquivRight hNE).symm)
  let σ : Equiv.Perm (Fin F) :=
    ((finCongr (Nat.sub_add_cancel hZ)).symm.trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr fN fE).trans (Equiv.sumCompl fun j : Fin F ↦ j ∈ N))
  let getSym : Fin (F - Z) → S := fun i ↦
    Option.get (R (fN i).val k₀) (Finset.mem_filter.mp (fN i).prop).2
  have hget_inj : Function.Injective getSym := by
    intro i₁ i₂ heq
    have h₁ : some (getSym i₁) = R (fN i₁).val k₀ :=
      Option.some_get (Finset.mem_filter.mp (fN i₁).prop).2
    have h₂ : some (getSym i₂) = R (fN i₂).val k₀ :=
      Option.some_get (Finset.mem_filter.mp (fN i₂).prop).2
    rw [heq] at h₁
    exact fN.injective (Subtype.ext (hR.col_inj h₁.symm h₂.symm))
  let e : Fin (F - Z) ↪ S := ⟨getSym, hget_inj⟩
  refine ⟨σ, e, hR.permuteRows σ, ?_⟩
  intro j
  by_cases hlt : j.val < F - Z
  · have hsum :
        finSumFinEquiv.symm ((finCongr (Nat.sub_add_cancel hZ)).symm j) =
          Sum.inl ⟨j.val, hlt⟩ := by
      rw [finSumFinEquiv.symm_apply_eq]
      exact Fin.ext rfl
    have hσ : σ j = (fN ⟨j.val, hlt⟩).val := by
      dsimp only [σ, Equiv.trans_apply]
      rw [hsum]
      simp
    have hsome : some (getSym ⟨j.val, hlt⟩) = R (fN ⟨j.val, hlt⟩).val k₀ :=
      Option.some_get (Finset.mem_filter.mp (fN ⟨j.val, hlt⟩).prop).2
    rw [dite_eq_left hlt, permuteRows_apply, hσ]
    exact hsome.symm
  · have hge : F - Z ≤ j.val := Nat.not_lt.mp hlt
    have hsub : j.val - (F - Z) < Z := by omega
    have hsum :
        finSumFinEquiv.symm ((finCongr (Nat.sub_add_cancel hZ)).symm j) =
          Sum.inr ⟨j.val - (F - Z), hsub⟩ := by
      rw [finSumFinEquiv.symm_apply_eq]
      exact Fin.ext (by simp; omega)
    have hσ : σ j = (fE ⟨j.val - (F - Z), hsub⟩).val := by
      dsimp only [σ, Equiv.trans_apply]
      rw [hsum]
      simp
    have hmemE : (fE ⟨j.val - (F - Z), hsub⟩).val ∈ E :=
      (hNE _).mp (fE ⟨j.val - (F - Z), hsub⟩).prop
    rw [dite_eq_right hlt, permuteRows_apply, hσ]
    exact mem_emptyRows.mp hmemE

/-- A `PDA(F, K, Z)` over a finite alphabet `S` is a restricted placement delivery array (RPDA)
if `Fintype.card S = ⌈K(F - Z) / (Z + 1)⌉ = (K * (F - Z) + Z) / (Z + 1)`. -/
def IsRPDA (F K Z : ℕ) {S : Type*} [Fintype S] (R : Fin F → Fin K → Option S) : Prop :=
  IsPDA F K Z R ∧ Fintype.card S = (K * (F - Z) + Z) / (Z + 1)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.IsRPDA`. -/
theorem isRPDA_def {F K Z : ℕ} {S : Type*} [Fintype S] {R : Fin F → Fin K → Option S} :
    IsRPDA F K Z R ↔ IsPDA F K Z R ∧ Fintype.card S = (K * (F - Z) + Z) / (Z + 1) :=
  Iff.rfl

end RegularAndRPDA

section FrequenciesAndDoubleCounting

/-- The finset of symbols in `S` that appear at least once in `R`. -/
def usedSymbols {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) : Finset S :=
  (Finset.univ (α := Fin F × Fin K)).biUnion fun p ↦ (R p.1 p.2).toFinset

/-- Definitional unfolding of `Papers.arxiv_2311_15178.usedSymbols`. -/
theorem usedSymbols_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) :
    usedSymbols R = (Finset.univ (α := Fin F × Fin K)).biUnion fun p ↦ (R p.1 p.2).toFinset :=
  rfl

@[simp]
theorem mem_usedSymbols {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {t : S} :
    t ∈ usedSymbols R ↔ ∃ j : Fin F, ∃ k : Fin K, R j k = some t := by
  simp [usedSymbols]

/-- The number of occurring symbols in `R` is at most `Fintype.card S`. -/
theorem card_usedSymbols_le {F K : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (R : Fin F → Fin K → Option S) :
    (usedSymbols R).card ≤ Fintype.card S :=
  Finset.card_le_univ (usedSymbols R)

/-- Restrict the symbol alphabet of `R` to the subtype `↥(usedSymbols R)` of occurring symbols. -/
def restrictUsed {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) : Fin F → Fin K → Option ↥(usedSymbols R) :=
  fun j k ↦
    match h : R j k with
    | none => none
    | some t => some ⟨t, mem_usedSymbols.mpr ⟨j, k, h⟩⟩

@[simp]
theorem restrictUsed_eq_none {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {j : Fin F} {k : Fin K} :
    restrictUsed R j k = none ↔ R j k = none := by
  simp only [restrictUsed]
  split <;> simp_all

@[simp]
theorem restrictUsed_eq_some {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {j : Fin F} {k : Fin K} {t : ↥(usedSymbols R)} :
    restrictUsed R j k = some t ↔ R j k = some t.val := by
  simp only [restrictUsed]
  split
  · next h =>
    simp [h]
  · next s h =>
    simp only [Option.some.injEq, Subtype.ext_iff, h]

/-- Restricting a `PDA(F, K, Z)` to its subtype of occurring symbols `↥(usedSymbols R)`
preserves `IsPDA F K Z`. -/
theorem IsPDA.restrict_usedSymbols {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) :
    IsPDA F K Z (restrictUsed R) := by
  rw [isPDA_iff] at hR ⊢
  rcases hR with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hfilt :
        (Finset.univ.filter fun j : Fin F ↦ restrictUsed R j k = none) =
          (Finset.univ.filter fun j : Fin F ↦ R j k = none) := by
      ext j
      simp
    rw [hfilt, h1 k]
  · intro j k₁ k₂ t ht₁ ht₂
    exact h2 j k₁ k₂ t.val (restrictUsed_eq_some.mp ht₁) (restrictUsed_eq_some.mp ht₂)
  · intro k j₁ j₂ t ht₁ ht₂
    exact h3 k j₁ j₂ t.val (restrictUsed_eq_some.mp ht₁) (restrictUsed_eq_some.mp ht₂)
  · intro j₁ j₂ k₁ k₂ t hne ht₁ ht₂
    obtain ⟨hl, hr⟩ := h4 j₁ j₂ k₁ k₂ t.val hne
      (restrictUsed_eq_some.mp ht₁) (restrictUsed_eq_some.mp ht₂)
    exact ⟨restrictUsed_eq_none.mpr hl, restrictUsed_eq_none.mpr hr⟩

/-- Every element of `↥(usedSymbols R)` occurs in `restrictUsed R`. -/
@[simp]
theorem usedSymbols_restrictUsed {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) :
    usedSymbols (restrictUsed R) = Finset.univ := by
  ext ⟨t, ht⟩
  simp only [mem_usedSymbols, restrictUsed_eq_some, Finset.mem_univ, iff_true]
  exact mem_usedSymbols.mp ht

/-- Upper bound `minPackets F K Z hZ ≤ (usedSymbols R).card` from any `PDA(F, K, Z)` without
requiring `[Fintype S]`. -/
theorem minPackets_le_of_usedSymbols {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hZ : Z ≤ F) (hR : IsPDA F K Z R) :
    minPackets F K Z hZ ≤ (usedSymbols R).card := by
  have hle := minPackets_le_of_isPDA hZ hR.restrict_usedSymbols
  simpa using hle

/-- The frequency (total number of occurrences) of symbol `t` in `R`. -/
def symFreq {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) : ℕ :=
  ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t).card

/-- Definitional unfolding of `Papers.arxiv_2311_15178.symFreq`. -/
theorem symFreq_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) :
    symFreq R t = ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t).card :=
  rfl

/-- Restricting `R` to `usedSymbols R` preserves symbol frequencies. -/
@[simp]
theorem symFreq_restrictUsed {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : ↥(usedSymbols R)) :
    symFreq (restrictUsed R) t = symFreq R t.val := by
  simp only [symFreq_def, restrictUsed_eq_some]

/-- A symbol has positive frequency in `R` if and only if it belongs to `usedSymbols R`. -/
theorem symFreq_pos_iff_mem_usedSymbols {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {t : S} :
    0 < symFreq R t ↔ t ∈ usedSymbols R := by
  rw [symFreq_def, Finset.card_pos, mem_usedSymbols]
  constructor
  · rintro ⟨⟨j, k⟩, hp⟩
    rw [Finset.mem_filter] at hp
    exact ⟨j, k, hp.2⟩
  · rintro ⟨j, k, hjk⟩
    exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩

/-- In a PDA, the number of distinct rows containing symbol `t` equals `symFreq R t`. -/
theorem card_symRows_eq_symFreq {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (t : S) :
    (symRows R t).card = symFreq R t := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  have hinj : Set.InjOn Prod.fst (P : Set (Fin F × Fin K)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hk : p₁.2 = p₂.2 := hR.row_inj hp₁.2 (heq ▸ hp₂.2)
    exact Prod.ext heq hk
  have himg : P.image Prod.fst = symRows R t := by
    ext j
    simp [P, symRows]
  rw [← himg, Finset.card_image_of_injOn hinj, symFreq_def]

/-- In a `PDA(F, K, Z)`, every symbol appears at most `Z + 1` times. -/
theorem symFreq_le_succ_empty {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (t : S) :
    symFreq R t ≤ Z + 1 := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  rw [symFreq_def]
  change P.card ≤ Z + 1
  by_cases hne : P.Nonempty
  · rcases hne with ⟨⟨j₀, k₀⟩, hp₀⟩
    have hj₀k₀ : R j₀ k₀ = some t := (Finset.mem_filter.mp hp₀).2
    let P' : Finset (Fin F × Fin K) := P.erase (j₀, k₀)
    have hcard : P.card = P'.card + 1 := (Finset.card_erase_add_one hp₀).symm
    have hinj : Set.InjOn Prod.fst (P' : Set (Fin F × Fin K)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_of_mem_erase hp₁
      have hp₂' := Finset.mem_of_mem_erase hp₂
      rw [Finset.mem_filter] at hp₁' hp₂'
      exact Prod.ext heq (hR.row_inj hp₁'.2 (heq ▸ hp₂'.2))
    have hsub : P'.image Prod.fst ⊆ emptyRows R k₀ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨⟨j', k'⟩, hp', rfl⟩
      rcases Finset.mem_erase.mp hp' with ⟨hne_pair, hp_mem⟩
      have hj'k' : R j' k' = some t := (Finset.mem_filter.mp hp_mem).2
      exact mem_emptyRows.mpr (hR.rect_empty_left hne_pair hj'k' hj₀k₀)
    have hle : P'.card ≤ Z := by
      calc
        P'.card = (P'.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (emptyRows R k₀).card := Finset.card_le_card hsub
        _ = Z := hR.card_emptyRows k₀
    rw [hcard]
    exact Nat.add_le_add_right hle 1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le (Z + 1)

/-- The number of occurring symbols in `R` that appear with frequency `i`. -/
def freqCount {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (i : ℕ) : ℕ :=
  ((usedSymbols R).filter fun t ↦ symFreq R t = i).card

/-- Definitional unfolding of `Papers.arxiv_2311_15178.freqCount`. -/
theorem freqCount_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (i : ℕ) :
    freqCount R i = ((usedSymbols R).filter fun t ↦ symFreq R t = i).card :=
  rfl

/-- Total number of non-empty cells in a `PDA(F, K, Z)` with `Z ≤ F` is `K * (F - Z)`. -/
theorem total_filled_cells {F K Z : ℕ} {S : Type*}
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome).card =
      K * (F - Z) := by
  let Filled : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome
  have hfib :
      Filled.card =
        ∑ k ∈ (Finset.univ (α := Fin K)), (Filled.filter fun p ↦ p.2 = k).card :=
    Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.2
  have hcol : ∀ k : Fin K, (Filled.filter fun p ↦ p.2 = k).card = F - Z := by
    intro k
    have hmap :
        (Filled.filter fun p ↦ p.2 = k) =
          (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome).map
            ⟨fun j ↦ (j, k), fun j₁ j₂ h ↦ congrArg Prod.fst h⟩ := by
      ext ⟨j, k'⟩
      rw [Finset.mem_map]
      simp only [Filled, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hsome, rfl⟩
        exact ⟨j, hsome, rfl⟩
      · rintro ⟨j', hsome, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hsome, rfl⟩
    rw [hmap, Finset.card_map, hR.card_filled_col hZ k]
  rw [hfib, Finset.sum_congr rfl fun k _ ↦ hcol k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The frequency counts `freqCount R i` for `1 ≤ i ≤ Z + 1` sum to `(usedSymbols R).card`. -/
theorem sum_freqCount_eq_card {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) :
    ∑ i ∈ Finset.Icc 1 (Z + 1), freqCount R i = (usedSymbols R).card := by
  have hmaps : ∀ t ∈ usedSymbols R, symFreq R t ∈ Finset.Icc 1 (Z + 1) := by
    intro t ht
    rw [Finset.mem_Icc]
    exact ⟨symFreq_pos_iff_mem_usedSymbols.mpr ht, symFreq_le_succ_empty hR t⟩
  simpa [freqCount_def] using (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- The weighted frequency sum `∑ i ∈ Icc 1 (Z + 1), i * freqCount R i` equals `K * (F - Z)`. -/
theorem sum_mul_freqCount_eq {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i = K * (F - Z) := by
  let Filled : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome
  have hmaps_some : ∀ p ∈ Filled, R p.1 p.2 ∈ (usedSymbols R).image some := by
    intro p hp
    have hsome : (R p.1 p.2).isSome := (Finset.mem_filter.mp hp).2
    rcases Option.isSome_iff_exists.mp hsome with ⟨t, ht⟩
    rw [Finset.mem_image]
    exact ⟨t, mem_usedSymbols.mpr ⟨p.1, p.2, ht⟩, ht.symm⟩
  have hfilled_sum : Filled.card = ∑ t ∈ usedSymbols R, symFreq R t := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_some,
      Finset.sum_image fun _ _ _ _ h ↦ Option.some.inj h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfilt :
        (Filled.filter fun p ↦ R p.1 p.2 = some t) =
          ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t) := by
      ext p
      simp only [Filled, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hp
      simp [hp]
    rw [hfilt, symFreq_def]
  have hmaps_freq : ∀ t ∈ usedSymbols R, symFreq R t ∈ Finset.Icc 1 (Z + 1) := by
    intro t ht
    rw [Finset.mem_Icc]
    exact ⟨symFreq_pos_iff_mem_usedSymbols.mpr ht, symFreq_le_succ_empty hR t⟩
  have hpartition :
      ∑ t ∈ usedSymbols R, symFreq R t =
        ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_freq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst :
        ∑ t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), symFreq R t =
          ∑ _t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), i :=
      Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
    rw [hconst, Finset.sum_const, smul_eq_mul, freqCount_def, Nat.mul_comm]
  rw [← hpartition, ← hfilled_sum, total_filled_cells hR hZ]

end FrequenciesAndDoubleCounting

section ConcreteDemo

/-- The `2 × 2` placement delivery array with empty diagonal and symbol `0` off-diagonal. -/
def demoPDA : Fin 2 → Fin 2 → Option (Fin 1) :=
  ofNatGrid (s := 1) fun j k ↦ if j = k then 0 else 1

/-- `demoPDA` is a valid `PDA(2, 2, 1)` over `Fin 1`. -/
theorem isPDA_demoPDA : IsPDA 2 2 1 demoPDA := by
  have hg : ∀ j k : Fin 2, (if j = k then 0 else 1) ≤ 1 := by decide
  rw [demoPDA, isPDA_ofNatGrid_iff hg]
  decide

/-- `demoPDA` is a restricted PDA (`RPDA(2, 2, 1)`). -/
theorem isRPDA_demoPDA : IsRPDA 2 2 1 demoPDA :=
  ⟨isPDA_demoPDA, by decide⟩

/-- `demoPDA` achieves the minimum packet count `minPackets 2 2 1 _ = 1` and is optimal. -/
theorem isOptimalPDA_demoPDA : IsOptimalPDA 2 2 1 (by decide) demoPDA := by
  refine IsOptimalPDA.of_le_minPackets isPDA_demoPDA ?_
  rw [Fintype.card_fin]
  refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
  have hcol := hR.card_filled_col (by decide) ⟨0, by decide⟩
  have hpos : 0 < (Finset.univ.filter fun j : Fin 2 ↦ (R j ⟨0, by decide⟩).isSome).card := by
    omega
  rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
  have hsome : (R j ⟨0, by decide⟩).isSome := (Finset.mem_filter.mp hj).2
  rcases Option.isSome_iff_exists.mp hsome with ⟨t, _⟩
  exact Nat.pos_of_ne_zero fun hs ↦ Fin.elim0 (hs ▸ t)

end ConcreteDemo

end Papers.arxiv_2311_15178
