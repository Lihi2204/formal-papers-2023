module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.LocallyDecodable.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Property Testing of the $s$-Binary Rank

Core combinatorial definitions (`IsZeroOne`, `IsSBinaryCover`, `HasSBinaryRankLe`, `sBinaryRank`,
`binomLe`, `rowCount`, `colCount`, `IsNewRow`, `IsNewCol`, `HasDistinctRowsOn`,
`HasDistinctColsOn`) and matrix property-testing definitions (`entrySpec`, `MatrixTester`,
`entryOracle`, `acceptProb`, `matrixDist`, `IsClose`, `IsFar`, `IsOneSidedMatrixTester`,
`IsNonAdaptiveMatrixTester`) for Nader H. Bshouty, *"A Note on Property Testing of the Binary
Rank"* (`arXiv:2301.04406`).

Adaptive testers are modeled as probabilistic oracle programs `Cslib.ProbOracleComp` with worst-case
query complexity `Cslib.ProbOracleComp.IsQueryBounded`, and non-adaptive testers are modeled via
`Cslib.Code.nonadaptive` (all queried coordinates determined solely from private randomness before
observing any matrix entry).
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib
open scoped Matrix

/-! ### Zero-one matrices and $s$-binary rank -/

section SBinaryRank

variable {m n m' n' R : Type*}

/-- A matrix is a `(0, 1)`-matrix if every entry is `0` or `1`. -/
def IsZeroOne [Zero R] [One R] (M : Matrix m n R) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Semantic characterization of `IsZeroOne`. -/
theorem isZeroOne_iff [Zero R] [One R] {M : Matrix m n R} :
    IsZeroOne M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 :=
  Iff.rfl

/-- Every entry of a `(0, 1)`-matrix is `0` or `1`. -/
theorem IsZeroOne.apply [Zero R] [One R] {M : Matrix m n R} (hM : IsZeroOne M) (i : m) (j : n) :
    M i j = 0 ∨ M i j = 1 :=
  hM i j

/-- Transposing a `(0, 1)`-matrix preserves the `(0, 1)` property. -/
theorem IsZeroOne.transpose [Zero R] [One R] {M : Matrix m n R} (hM : IsZeroOne M) :
    IsZeroOne Mᵀ :=
  fun i j ↦ hM j i

/-- Taking any submatrix of a `(0, 1)`-matrix preserves the `(0, 1)` property. -/
theorem IsZeroOne.submatrix [Zero R] [One R] {M : Matrix m n R} (hM : IsZeroOne M)
    (f : m' → m) (g : n' → n) : IsZeroOne (M.submatrix f g) :=
  fun i j ↦ hM (f i) (g j)

/-- The zero matrix is a `(0, 1)`-matrix. -/
theorem isZeroOne_zero [Zero R] [One R] : IsZeroOne (0 : Matrix m n R) :=
  fun _ _ ↦ Or.inl rfl

/-- The identity matrix is a `(0, 1)`-matrix. -/
theorem isZeroOne_one [DecidableEq n] [Zero R] [One R] : IsZeroOne (1 : Matrix n n R) :=
  fun i j ↦ by
    by_cases h : i = j
    · subst h; exact Or.inr (Matrix.one_apply_eq i)
    · exact Or.inl (Matrix.one_apply_ne h)

/-- A family of `d` monochromatic `1`-rectangles `A l ×ˢ B l` is an `s`-binary cover of `M` if
every covered entry equals `1` and every `1`-entry of `M` is covered by at least `1` and at most
`s` rectangles. -/
def IsSBinaryCover [One R] (M : Matrix m n R) (s d : ℕ)
    (A : Fin d → Set m) (B : Fin d → Set n) : Prop :=
  (∀ l i j, i ∈ A l → j ∈ B l → M i j = 1) ∧
    (∀ i j, M i j = 1 →
      1 ≤ ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard ∧
        ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard ≤ s)

/-- Semantic characterization of `IsSBinaryCover`. -/
theorem isSBinaryCover_iff [One R] {M : Matrix m n R} {s d : ℕ}
    {A : Fin d → Set m} {B : Fin d → Set n} :
    IsSBinaryCover M s d A B ↔
      (∀ l i j, i ∈ A l → j ∈ B l → M i j = 1) ∧
        (∀ i j, M i j = 1 →
          1 ≤ ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard ∧
            ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard ≤ s) :=
  Iff.rfl

/-- `M` has `s`-binary rank at most `d` if it admits a `d`-rectangle `s`-binary cover. -/
def HasSBinaryRankLe [One R] (M : Matrix m n R) (s d : ℕ) : Prop :=
  ∃ (A : Fin d → Set m) (B : Fin d → Set n), IsSBinaryCover M s d A B

/-- Semantic characterization of `HasSBinaryRankLe`. -/
theorem hasSBinaryRankLe_iff [One R] {M : Matrix m n R} {s d : ℕ} :
    HasSBinaryRankLe M s d ↔
      ∃ (A : Fin d → Set m) (B : Fin d → Set n), IsSBinaryCover M s d A B :=
  Iff.rfl

/-- The `s`-binary rank `\br_s(M)` of a matrix `M`: the minimum number `d` of monochromatic
rectangles covering every `1`-entry of `M` at least once and at most `s` times. -/
noncomputable def sBinaryRank [One R] (M : Matrix m n R) (s : ℕ) : ℕ :=
  sInf {d : ℕ | HasSBinaryRankLe M s d}

/-- `sBinaryRank M s` equals `sInf {d | HasSBinaryRankLe M s d}`. -/
theorem sBinaryRank_eq_sInf [One R] (M : Matrix m n R) (s : ℕ) :
    sBinaryRank M s = sInf {d : ℕ | HasSBinaryRankLe M s d} := by rfl

/-- Transposing an `s`-binary cover yields an `s`-binary cover of the transposed matrix. -/
theorem IsSBinaryCover.transpose [One R] {M : Matrix m n R} {s d : ℕ}
    {A : Fin d → Set m} {B : Fin d → Set n} (hC : IsSBinaryCover M s d A B) :
    IsSBinaryCover Mᵀ s d B A := by
  refine ⟨fun l i j hi hj ↦ hC.1 l j i hj hi, fun i j hij ↦ ?_⟩
  have hset : ({l : Fin d | i ∈ B l ∧ j ∈ A l} : Set (Fin d)) =
      {l : Fin d | j ∈ A l ∧ i ∈ B l} := by
    ext l; exact and_comm
  rw [hset]
  exact hC.2 j i hij

/-- Pulling back an `s`-binary cover along arbitrary index maps yields an `s`-binary cover of the
submatrix. -/
theorem IsSBinaryCover.submatrix [One R] {M : Matrix m n R} {s d : ℕ}
    {A : Fin d → Set m} {B : Fin d → Set n} (hC : IsSBinaryCover M s d A B)
    (f : m' → m) (g : n' → n) :
    IsSBinaryCover (M.submatrix f g) s d (fun l ↦ f ⁻¹' A l) (fun l ↦ g ⁻¹' B l) :=
  ⟨fun l i j hi hj ↦ hC.1 l (f i) (g j) hi hj, fun i j hij ↦ hC.2 (f i) (g j) hij⟩

/-- Monotonicity of `HasSBinaryRankLe` in `d`: padding with empty rectangles preserves coverage. -/
theorem HasSBinaryRankLe.mono_rank [One R] {M : Matrix m n R} {s d₁ d₂ : ℕ}
    (h : HasSBinaryRankLe M s d₁) (hd : d₁ ≤ d₂) : HasSBinaryRankLe M s d₂ := by
  obtain ⟨A, B, hmono, hcov⟩ := h
  let A' : Fin d₂ → Set m := fun l ↦ if hl : l.1 < d₁ then A ⟨l.1, hl⟩ else ∅
  let B' : Fin d₂ → Set n := fun l ↦ if hl : l.1 < d₁ then B ⟨l.1, hl⟩ else ∅
  refine ⟨A', B', ?_, ?_⟩
  · intro l i j hi hj
    dsimp only [A', B'] at hi hj
    split_ifs at hi hj with hl
    · exact hmono ⟨l.1, hl⟩ i j hi hj
    · exact False.elim hi
  · intro i j hij
    have hcard : ({l : Fin d₂ | i ∈ A' l ∧ j ∈ B' l} : Set (Fin d₂)).ncard =
        ({l : Fin d₁ | i ∈ A l ∧ j ∈ B l} : Set (Fin d₁)).ncard := by
      let emb : Fin d₁ → Fin d₂ := Fin.castLE hd
      have hinj : Function.Injective emb := Fin.castLE_injective hd
      have himg : emb '' {l : Fin d₁ | i ∈ A l ∧ j ∈ B l} =
          {l : Fin d₂ | i ∈ A' l ∧ j ∈ B' l} := by
        ext l
        constructor
        · rintro ⟨l₀, ⟨hi₀, hj₀⟩, rfl⟩
          simp only [Set.mem_ofPred_eq, A', B', emb, Fin.val_castLE, l₀.isLt, dite_true]
          exact ⟨hi₀, hj₀⟩
        · intro hl
          simp only [Set.mem_ofPred_eq, A', B'] at hl
          split_ifs at hl with hlt
          · exact ⟨⟨l.1, hlt⟩, hl, Fin.ext rfl⟩
          · exact False.elim hl.1
      rw [← himg, Set.ncard_image_of_injective _ hinj]
    rw [hcard]
    exact hcov i j hij

/-- Every finite matrix admits an `s`-binary cover of size `Fintype.card m` when `1 ≤ s`. -/
theorem hasSBinaryRankLe_card_left [Fintype m] [One R] (M : Matrix m n R)
    {s : ℕ} (hs : 1 ≤ s) : HasSBinaryRankLe M s (Fintype.card m) := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  refine ⟨fun l ↦ {e l}, fun l ↦ {j | M (e l) j = 1}, fun l i j hi hj ↦ hi ▸ hj, fun i j hij ↦ ?_⟩
  have hset : ({l : Fin (Fintype.card m) | i ∈ ({e l} : Set m) ∧ j ∈ {j | M (e l) j = 1}} :
      Set (Fin (Fintype.card m))) = {e.symm i} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hie, _⟩
      exact e.injective (by simpa using hie.symm)
    · rintro rfl
      simp [hij]
  rw [hset, Set.ncard_singleton]
  exact ⟨le_rfl, hs⟩

/-- Every finite matrix admits an `s`-binary cover of size `Fintype.card n` when `1 ≤ s`. -/
theorem hasSBinaryRankLe_card_right [Fintype n] [One R] (M : Matrix m n R)
    {s : ℕ} (hs : 1 ≤ s) : HasSBinaryRankLe M s (Fintype.card n) := by
  obtain ⟨A, B, hC⟩ := hasSBinaryRankLe_card_left Mᵀ hs
  exact ⟨B, A, hC.transpose⟩

/-- The set of valid cover sizes is nonempty for finite matrices when `1 ≤ s`. -/
theorem nonempty_hasSBinaryRankLe [Finite m] [One R] (M : Matrix m n R)
    {s : ℕ} (hs : 1 ≤ s) : {d : ℕ | HasSBinaryRankLe M s d}.Nonempty := by
  let _ := Fintype.ofFinite m
  exact ⟨Fintype.card m, hasSBinaryRankLe_card_left M hs⟩

/-- Every finite matrix admits an `s`-binary cover of size `sBinaryRank M s` when `1 ≤ s`. -/
theorem hasSBinaryRankLe_sBinaryRank [Finite m] [One R] (M : Matrix m n R)
    {s : ℕ} (hs : 1 ≤ s) : HasSBinaryRankLe M s (sBinaryRank M s) :=
  Nat.sInf_mem (nonempty_hasSBinaryRankLe M hs)

/-- Any `d`-rectangle `s`-binary cover witnesses `sBinaryRank M s ≤ d`. -/
theorem sBinaryRank_le_of_hasSBinaryRankLe [One R] {M : Matrix m n R} {s d : ℕ}
    (h : HasSBinaryRankLe M s d) : sBinaryRank M s ≤ d :=
  Nat.sInf_le h

/-- For finite matrices and `1 ≤ s`, `sBinaryRank M s ≤ d` iff `HasSBinaryRankLe M s d`. -/
theorem sBinaryRank_le_iff [Finite m] [One R] (M : Matrix m n R) {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    sBinaryRank M s ≤ d ↔ HasSBinaryRankLe M s d :=
  ⟨fun hd ↦ (hasSBinaryRankLe_sBinaryRank M hs).mono_rank hd, sBinaryRank_le_of_hasSBinaryRankLe⟩

/-- `sBinaryRank M s` is the least `d` admitting a `d`-rectangle `s`-binary cover. -/
theorem isLeast_sBinaryRank [Finite m] [One R] (M : Matrix m n R) {s : ℕ} (hs : 1 ≤ s) :
    IsLeast {d : ℕ | HasSBinaryRankLe M s d} (sBinaryRank M s) :=
  ⟨hasSBinaryRankLe_sBinaryRank M hs, fun _ hd ↦ sBinaryRank_le_of_hasSBinaryRankLe hd⟩

/-- Transposition preserves `s`-binary rank. -/
@[simp]
theorem sBinaryRank_transpose [One R] (M : Matrix m n R) (s : ℕ) :
    sBinaryRank Mᵀ s = sBinaryRank M s := by
  unfold sBinaryRank
  congr 1
  ext d
  exact ⟨fun ⟨A, B, hC⟩ ↦ ⟨B, A, hC.transpose⟩, fun ⟨A, B, hC⟩ ↦ ⟨B, A, hC.transpose⟩⟩

/-- Taking any submatrix cannot increase `s`-binary rank. -/
theorem sBinaryRank_submatrix_le [Finite m] [One R] (M : Matrix m n R)
    {s : ℕ} (hs : 1 ≤ s) (f : m' → m) (g : n' → n) :
    sBinaryRank (M.submatrix f g) s ≤ sBinaryRank M s := by
  obtain ⟨A, B, hC⟩ := hasSBinaryRankLe_sBinaryRank M hs
  exact sBinaryRank_le_of_hasSBinaryRankLe ⟨_, _, hC.submatrix f g⟩

/-- Reindexing rows and columns by equivalences preserves `s`-binary rank. -/
theorem sBinaryRank_submatrix_equiv [One R] (M : Matrix m n R) (s : ℕ)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    sBinaryRank (M.submatrix e₁ e₂) s = sBinaryRank M s := by
  unfold sBinaryRank
  congr 1
  ext d
  constructor
  · rintro ⟨A, B, hC⟩
    have hM : M = (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
      ext i j; simp
    rw [hM]
    exact ⟨_, _, hC.submatrix e₁.symm e₂.symm⟩
  · rintro ⟨A, B, hC⟩
    exact ⟨_, _, hC.submatrix e₁ e₂⟩

/-- `sBinaryRank M s ≤ Fintype.card m` when `1 ≤ s`. -/
theorem sBinaryRank_le_card_left [Fintype m] [One R] (M : Matrix m n R) {s : ℕ} (hs : 1 ≤ s) :
    sBinaryRank M s ≤ Fintype.card m :=
  sBinaryRank_le_of_hasSBinaryRankLe (hasSBinaryRankLe_card_left M hs)

/-- `sBinaryRank M s ≤ Fintype.card n` when `1 ≤ s`. -/
theorem sBinaryRank_le_card_right [Fintype n] [One R] (M : Matrix m n R) {s : ℕ} (hs : 1 ≤ s) :
    sBinaryRank M s ≤ Fintype.card n :=
  sBinaryRank_le_of_hasSBinaryRankLe (hasSBinaryRankLe_card_right M hs)

/-- The zero matrix has `s`-binary rank `0` whenever `1 ≠ 0`. -/
@[simp]
theorem sBinaryRank_zero [Zero R] [One R] [NeZero (1 : R)] (s : ℕ) :
    sBinaryRank (0 : Matrix m n R) s = 0 :=
  Nat.le_zero.mp (sBinaryRank_le_of_hasSBinaryRankLe
    ⟨Fin.elim0, Fin.elim0, fun l ↦ l.elim0, fun _ _ h ↦ absurd h zero_ne_one⟩)

/-- A `(0, 1)`-matrix has `s`-binary rank `0` iff it is the zero matrix (for `1 ≤ s`, `1 ≠ 0`). -/
theorem IsZeroOne.sBinaryRank_eq_zero_iff [Finite m] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : IsZeroOne M) {s : ℕ} (hs : 1 ≤ s) :
    sBinaryRank M s = 0 ↔ M = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sBinaryRank_zero s⟩
  obtain ⟨A, B, _, hcov⟩ := (sBinaryRank_le_iff M hs 0).mp (Nat.le_zero.mpr h0)
  ext i j
  rcases hM i j with h0' | h1
  · exact h0'
  · have hge := (hcov i j h1).1
    have hzero : ({l : Fin 0 | i ∈ A l ∧ j ∈ B l} : Set (Fin 0)).ncard = 0 := by
      have hemp : ({l : Fin 0 | i ∈ A l ∧ j ∈ B l} : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
      rw [hemp, Set.ncard_empty]
    omega

/-- The `d × d` identity matrix has `s`-binary rank `d` whenever `1 ≤ s` and `1 ≠ 0`. -/
theorem sBinaryRank_one [Fintype n] [DecidableEq n] [Zero R] [One R] [NeZero (1 : R)]
    {s : ℕ} (hs : 1 ≤ s) : sBinaryRank (1 : Matrix n n R) s = Fintype.card n := by
  apply le_antisymm (sBinaryRank_le_card_left _ hs)
  obtain ⟨A, B, hmono, hcov⟩ := hasSBinaryRankLe_sBinaryRank (1 : Matrix n n R) hs
  have hex : ∀ i : n, ∃ l : Fin (sBinaryRank (1 : Matrix n n R) s), i ∈ A l ∧ i ∈ B l := by
    intro i
    have hpos : 0 < ({l | i ∈ A l ∧ i ∈ B l} : Set _).ncard :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (hcov i i (Matrix.one_apply_eq i)).1
    exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  choose φ hφ using hex
  have hinj : Function.Injective φ := fun i₁ i₂ heq ↦ by
    by_contra hne
    have h1 := hmono (φ i₁) i₁ i₂ (hφ i₁).1 (heq ▸ (hφ i₂).2)
    rw [Matrix.one_apply_ne hne] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective φ hinj

end SBinaryRank

/-! ### Binomial sum `\binom{d}{\le s}`, distinct rows/columns, and submatrix extensions -/

/-- The partial binomial sum `\binom{d}{\le s} = \sum_{i = 0}^{s} \binom{d}{i}`. -/
def binomLe (d s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (s + 1), d.choose i

/-- Sum formula for `binomLe`. -/
theorem binomLe_eq_sum (d s : ℕ) : binomLe d s = ∑ i ∈ Finset.range (s + 1), d.choose i := by rfl

/-- `binomLe d s` is always at least `1` (the `i = 0` term is `1`). -/
theorem one_le_binomLe (d s : ℕ) : 1 ≤ binomLe d s := by
  unfold binomLe
  have h0 : 0 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.succ_pos s)
  calc 1 = d.choose 0 := (Nat.choose_zero_right d).symm
    _ ≤ ∑ i ∈ Finset.range (s + 1), d.choose i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0

/-- `binomLe d s` is always at most `2 ^ d`. -/
theorem binomLe_le_two_pow (d s : ℕ) : binomLe d s ≤ 2 ^ d := by
  unfold binomLe
  rw [← Nat.sum_range_choose d]
  have hsub : ∀ i ∈ Finset.range (s + 1), i ∉ Finset.range (d + 1) → d.choose i = 0 := by
    intro i _ hi
    exact Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hi)
  calc ∑ i ∈ Finset.range (s + 1), d.choose i
      = ∑ i ∈ Finset.range (s + 1) ∩ Finset.range (d + 1), d.choose i := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro i hi hni
        exact hsub i hi (fun hd ↦ hni (Finset.mem_inter.mpr ⟨hi, hd⟩))
    _ ≤ ∑ i ∈ Finset.range (d + 1), d.choose i :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- For `1 ≤ s`, `d + 1 ≤ binomLe d s`. -/
theorem add_one_le_binomLe (d : ℕ) {s : ℕ} (hs : 1 ≤ s) : d + 1 ≤ binomLe d s := by
  unfold binomLe
  have hsub : Finset.range 2 ⊆ Finset.range (s + 1) := Finset.range_mono (by omega)
  calc d + 1 = d.choose 0 + d.choose 1 := by simp [add_comm]
    _ = ∑ i ∈ Finset.range 2, d.choose i := by simp [Finset.sum_range_succ]
    _ ≤ ∑ i ∈ Finset.range (s + 1), d.choose i := Finset.sum_le_sum_of_subset hsub

/-- `binomLe d s * 2 ^ d` is positive for all `d, s`. -/
theorem binomLe_mul_two_pow_pos (d s : ℕ) : 0 < binomLe d s * 2 ^ d :=
  Nat.mul_pos (one_le_binomLe d s) (Nat.two_pow_pos d)

/-- `binomLe d s * 2 ^ d ≤ 4 ^ d`. -/
theorem binomLe_mul_two_pow_le_four_pow (d s : ℕ) : binomLe d s * 2 ^ d ≤ 4 ^ d := by
  calc binomLe d s * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ (binomLe_le_two_pow d s)
    _ = 4 ^ d := by rw [← mul_pow]; norm_num

section RowsCols

variable {m n R : Type*}

/-- The number `r(M) = |R(M)|` of distinct rows of `M`. -/
noncomputable def rowCount (M : Matrix m n R) : ℕ :=
  (Set.range M).ncard

/-- Range-cardinality formula for `rowCount`. -/
theorem rowCount_eq_ncard_range (M : Matrix m n R) : rowCount M = (Set.range M).ncard := by rfl

/-- The number `c(M) = |C(M)|` of distinct columns of `M`. -/
noncomputable def colCount (M : Matrix m n R) : ℕ :=
  (Set.range Mᵀ).ncard

/-- Range-cardinality formula for `colCount`. -/
theorem colCount_eq_ncard_range (M : Matrix m n R) : colCount M = (Set.range Mᵀ).ncard := by rfl

/-- `colCount M = rowCount Mᵀ`. -/
theorem colCount_eq_rowCount_transpose (M : Matrix m n R) :
    colCount M = rowCount Mᵀ := by rfl

/-- `rowCount Mᵀ = colCount M`. -/
@[simp]
theorem rowCount_transpose (M : Matrix m n R) : rowCount Mᵀ = colCount M := by rfl

/-- `colCount Mᵀ = rowCount M`. -/
@[simp]
theorem colCount_transpose (M : Matrix m n R) : colCount Mᵀ = rowCount M := by rfl

/-- Row `x` is a new row to `M[X, Y]` if `M[x, Y]` differs from `M[x', Y]` for every `x' ∈ X`. -/
def IsNewRow (M : Matrix m n R) (X : Finset m) (Y : Finset n) (x : m) : Prop :=
  ∀ x' ∈ X, ∃ y ∈ Y, M x y ≠ M x' y

/-- Semantic characterization of `IsNewRow`. -/
theorem isNewRow_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) (x : m) :
    IsNewRow M X Y x ↔ ∀ x' ∈ X, ∃ y ∈ Y, M x y ≠ M x' y :=
  Iff.rfl

/-- Column `y` is a new column to `M[X, Y]` if `M[X, y]` differs from `M[X, y']` for every
`y' ∈ Y`. -/
def IsNewCol (M : Matrix m n R) (X : Finset m) (Y : Finset n) (y : n) : Prop :=
  ∀ y' ∈ Y, ∃ x ∈ X, M x y ≠ M x y'

/-- Semantic characterization of `IsNewCol`. -/
theorem isNewCol_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) (y : n) :
    IsNewCol M X Y y ↔ ∀ y' ∈ Y, ∃ x ∈ X, M x y ≠ M x y' :=
  Iff.rfl

/-- Characterization of `¬ IsNewRow M X Y x`: there exists `x' ∈ X` agreeing with `x` on `Y`. -/
theorem not_isNewRow_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) (x : m) :
    ¬ IsNewRow M X Y x ↔ ∃ x' ∈ X, ∀ y ∈ Y, M x y = M x' y := by
  simp [IsNewRow]

/-- Characterization of `¬ IsNewCol M X Y y`: there exists `y' ∈ Y` agreeing with `y` on `X`. -/
theorem not_isNewCol_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) (y : n) :
    ¬ IsNewCol M X Y y ↔ ∃ y' ∈ Y, ∀ x ∈ X, M x y = M x y' := by
  simp [IsNewCol]

/-- Every `x ∈ X` is not a new row to `M[X, Y]`. -/
theorem not_isNewRow_of_mem (M : Matrix m n R) {X : Finset m} (Y : Finset n) {x : m} (hx : x ∈ X) :
    ¬ IsNewRow M X Y x :=
  (not_isNewRow_iff M X Y x).mpr ⟨x, hx, fun _ _ ↦ rfl⟩

/-- Every `y ∈ Y` is not a new column to `M[X, Y]`. -/
theorem not_isNewCol_of_mem (M : Matrix m n R) (X : Finset m) {Y : Finset n} {y : n} (hy : y ∈ Y) :
    ¬ IsNewCol M X Y y :=
  (not_isNewCol_iff M X Y y).mpr ⟨y, hy, fun _ _ ↦ rfl⟩

/-- The rows of the submatrix `M[X, Y]` are pairwise distinct. -/
def HasDistinctRowsOn (M : Matrix m n R) (X : Finset m) (Y : Finset n) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ y ∈ Y, M x₁ y = M x₂ y) → x₁ = x₂

/-- Semantic characterization of `HasDistinctRowsOn`. -/
theorem hasDistinctRowsOn_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) :
    HasDistinctRowsOn M X Y ↔ ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ y ∈ Y, M x₁ y = M x₂ y) → x₁ = x₂ :=
  Iff.rfl

/-- The columns of the submatrix `M[X, Y]` are pairwise distinct. -/
def HasDistinctColsOn (M : Matrix m n R) (X : Finset m) (Y : Finset n) : Prop :=
  ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, (∀ x ∈ X, M x y₁ = M x y₂) → y₁ = y₂

/-- Semantic characterization of `HasDistinctColsOn`. -/
theorem hasDistinctColsOn_iff (M : Matrix m n R) (X : Finset m) (Y : Finset n) :
    HasDistinctColsOn M X Y ↔ ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, (∀ x ∈ X, M x y₁ = M x y₂) → y₁ = y₂ :=
  Iff.rfl

/-- When `M[X, Y]` has distinct rows, its `rowCount` equals `#X`. -/
theorem HasDistinctRowsOn.rowCount_submatrix {M : Matrix m n R} {X : Finset m} {Y : Finset n}
    (h : HasDistinctRowsOn M X Y) :
    rowCount (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)) = X.card := by
  unfold rowCount
  have hinj : Function.Injective (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)) := by
    intro x₁ x₂ heq
    apply Subtype.ext
    exact h x₁.1 x₁.2 x₂.1 x₂.2 fun y hy ↦ congr_fun heq ⟨y, hy⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- When `M[X, Y]` has distinct columns, its `colCount` equals `#Y`. -/
theorem HasDistinctColsOn.colCount_submatrix {M : Matrix m n R} {X : Finset m} {Y : Finset n}
    (h : HasDistinctColsOn M X Y) :
    colCount (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)) = Y.card := by
  unfold colCount
  have hinj : Function.Injective (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n))ᵀ := by
    intro y₁ y₂ heq
    apply Subtype.ext
    exact h y₁.1 y₁.2 y₂.1 y₂.2 fun x hx ↦ congr_fun heq ⟨x, hx⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

end RowsCols

/-! ### Matrix property testing framework -/

section PropertyTesting

/-- Matrix-entry oracle specification: querying `(i, j) : Fin n × Fin m` returns a single bit. -/
abbrev entrySpec (n m : ℕ) : Fin n × Fin m → Type :=
  fun _ ↦ Bool

/-- A randomized (possibly adaptive) matrix property tester accessing entries of an `n × m`
`(0, 1)`-matrix through `entrySpec n m` and outputting `true` (accept) or `false` (reject). -/
abbrev MatrixTester (n m : ℕ) : Type :=
  ProbOracleComp (entrySpec n m) Bool

/-- The deterministic matrix-entry oracle for `M : Matrix (Fin n) (Fin m) ℕ`: returns `true` iff
`M i j = 1`. -/
noncomputable def entryOracle {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) :
    (q : Fin n × Fin m) → PMF (entrySpec n m q) :=
  fun q ↦ PMF.pure (decide (M q.1 q.2 = 1))

/-- The acceptance probability of a matrix tester `T` on matrix `M`. -/
noncomputable def acceptProb {n m : ℕ} (T : MatrixTester n m)
    (M : Matrix (Fin n) (Fin m) ℕ) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M)) T true).toReal

/-- Evaluation formula for `acceptProb`. -/
theorem acceptProb_eq {n m : ℕ} (T : MatrixTester n m) (M : Matrix (Fin n) (Fin m) ℕ) :
    acceptProb T M =
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M)) T true).toReal := by rfl

/-- Evaluation formula for `entryOracle`. -/
theorem entryOracle_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (q : Fin n × Fin m) :
    entryOracle M q = PMF.pure (decide (M q.1 q.2 = 1)) := by rfl

/-- Acceptance probability is always nonnegative. -/
theorem acceptProb_nonneg {n m : ℕ} (T : MatrixTester n m) (M : Matrix (Fin n) (Fin m) ℕ) :
    0 ≤ acceptProb T M :=
  ENNReal.toReal_nonneg

/-- Acceptance probability of a constant decision. -/
@[simp]
theorem acceptProb_pure {n m : ℕ} (b : Bool) (M : Matrix (Fin n) (Fin m) ℕ) :
    acceptProb (pure b : MatrixTester n m) M = if b then 1 else 0 := by
  cases b <;> simp [acceptProb]

/-- Hamming distance between two matrices: the number of entries `(i, j)` where they differ. -/
noncomputable def matrixDist {m n R : Type*} (M M' : Matrix m n R) : ℕ :=
  ({p : m × n | M p.1 p.2 ≠ M' p.1 p.2} : Set (m × n)).ncard

/-- Cardinality formula for `matrixDist`. -/
theorem matrixDist_eq_ncard {m n R : Type*} (M M' : Matrix m n R) :
    matrixDist M M' = ({p : m × n | M p.1 p.2 ≠ M' p.1 p.2} : Set (m × n)).ncard := by rfl

/-- `matrixDist M M = 0`. -/
@[simp]
theorem matrixDist_self {m n R : Type*} (M : Matrix m n R) : matrixDist M M = 0 := by
  simp [matrixDist]

/-- Symmetry of `matrixDist`. -/
theorem matrixDist_comm {m n R : Type*} (M M' : Matrix m n R) :
    matrixDist M M' = matrixDist M' M := by
  unfold matrixDist
  congr 1
  ext p
  exact ne_comm

/-- Triangle inequality for `matrixDist`. -/
theorem matrixDist_triangle {m n R : Type*} [Finite m] [Finite n]
    (M₁ M₂ M₃ : Matrix m n R) :
    matrixDist M₁ M₃ ≤ matrixDist M₁ M₂ + matrixDist M₂ M₃ := by
  unfold matrixDist
  have hsub : {p : m × n | M₁ p.1 p.2 ≠ M₃ p.1 p.2} ⊆
      {p : m × n | M₁ p.1 p.2 ≠ M₂ p.1 p.2} ∪ {p : m × n | M₂ p.1 p.2 ≠ M₃ p.1 p.2} := by
    intro p hp
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (h.1.trans h.2)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- `matrixDist M M' ≤ n * m` on `Fin n × Fin m`. -/
theorem matrixDist_le_mul {n m : ℕ} {R : Type*} (M M' : Matrix (Fin n) (Fin m) R) :
    matrixDist M M' ≤ n * m := by
  classical
  unfold matrixDist
  calc ({p : Fin n × Fin m | M p.1 p.2 ≠ M' p.1 p.2} : Set (Fin n × Fin m)).ncard
      ≤ (Set.univ : Set (Fin n × Fin m)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n * m := by simp [Set.ncard_univ]

/-- `M` is `ε`-close to a property `P` of `(0, 1)`-matrices if some `(0, 1)`-matrix `H` satisfying
`P` differs from `M` in at most `ε * n * m` entries. -/
def IsClose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) : Prop :=
  ∃ H, IsZeroOne H ∧ P H ∧ (matrixDist M H : ℝ) ≤ ε * (n * m : ℕ)

/-- Semantic characterization of `IsClose`. -/
theorem isClose_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) :
    IsClose M P ε ↔ ∃ H, IsZeroOne H ∧ P H ∧ (matrixDist M H : ℝ) ≤ ε * (n * m : ℕ) :=
  Iff.rfl

/-- `M` is `ε`-far from a property `P` of `(0, 1)`-matrices if every `(0, 1)`-matrix `H`
satisfying `P` differs from `M` in strictly more than `ε * n * m` entries. -/
def IsFar {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) : Prop :=
  ∀ H, IsZeroOne H → P H → ε * (n * m : ℕ) < (matrixDist M H : ℝ)

/-- Semantic characterization of `IsFar`. -/
theorem isFar_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) :
    IsFar M P ε ↔ ∀ H, IsZeroOne H → P H → ε * (n * m : ℕ) < (matrixDist M H : ℝ) :=
  Iff.rfl

/-- `IsFar` is the exact negation of `IsClose`. -/
theorem isFar_iff_not_isClose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) :
    IsFar M P ε ↔ ¬ IsClose M P ε := by
  simp [IsFar, IsClose]

/-- Monotonicity of `IsFar`: being `ε₂`-far implies being `ε₁`-far for `ε₁ ≤ ε₂`. -/
theorem IsFar.mono {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {P : Matrix (Fin n) (Fin m) ℕ → Prop} {ε₁ ε₂ : ℝ} (h : IsFar M P ε₂) (hε : ε₁ ≤ ε₂) :
    IsFar M P ε₁ := fun H hH hP ↦
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) (h H hH hP)

/-- `T` is a one-sided error tester for property `P` of `n × m` `(0, 1)`-matrices with proximity
parameter `ε` and worst-case query bound `q`: every execution makes at most `q` oracle queries,
every `(0, 1)`-matrix with property `P` is accepted with probability `1`, and every `(0, 1)`-matrix
that is `ε`-far from `P` is accepted with probability at most `1 / 3` (i.e., rejected with
probability at least `2 / 3`). -/
structure IsOneSidedMatrixTester {n m : ℕ} (T : MatrixTester n m)
    (P : Matrix (Fin n) (Fin m) ℕ → Prop) (ε : ℝ) (q : ℕ) : Prop where
  /-- Every run of `T` asks at most `q` matrix-entry queries. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Perfect completeness on `(0, 1)`-matrices satisfying `P`. -/
  accept : ∀ M, IsZeroOne M → P M → acceptProb T M = 1
  /-- Soundness on `(0, 1)`-matrices `ε`-far from `P`: rejection probability is at least `2 / 3`,
  equivalently acceptance probability is at most `1 / 3`. -/
  reject : ∀ M, IsZeroOne M → IsFar M P ε → acceptProb T M ≤ 1 / 3

/-- A matrix tester `T` is non-adaptive with `q` queries if it has the exact
`Cslib.Code.nonadaptive` form: it draws private randomness `r` from a closed probabilistic program
`coins`, queries `q` positions `Q r 0, …, Q r (q - 1)` chosen solely from `r`, and decides solely
from `r` and the returned bits. -/
def IsNonAdaptiveMatrixTester {n m : ℕ} (T : MatrixTester n m) (q : ℕ) : Prop :=
  ∃ (R : Type) (coins : ProbComp R) (Q : R → Fin q → Fin n × Fin m)
    (output : R → (Fin q → Bool) → Bool), T = Code.nonadaptive coins Q output

/-- Semantic characterization of `IsNonAdaptiveMatrixTester`. -/
theorem isNonAdaptiveMatrixTester_iff {n m q : ℕ} {T : MatrixTester n m} :
    IsNonAdaptiveMatrixTester T q ↔
      ∃ (R : Type) (coins : ProbComp R) (Q : R → Fin q → Fin n × Fin m)
        (output : R → (Fin q → Bool) → Bool), T = Code.nonadaptive coins Q output :=
  Iff.rfl

/-- Every `q`-query non-adaptive matrix tester is `ProbOracleComp.IsQueryBounded` by `q`. -/
theorem IsNonAdaptiveMatrixTester.isQueryBounded {n m q : ℕ} {T : MatrixTester n m}
    (h : IsNonAdaptiveMatrixTester T q) : ProbOracleComp.IsQueryBounded T q := by
  obtain ⟨_, coins, Q, output, rfl⟩ := h
  exact Code.isQueryBounded_nonadaptive coins Q output

end PropertyTesting

end Papers.arxiv_2301_04406
