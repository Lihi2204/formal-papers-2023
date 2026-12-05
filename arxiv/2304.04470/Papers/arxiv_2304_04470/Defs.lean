module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: NallappaBhavithran G, Selvakumar R, "Kernel
   Code for DNA Digital Data Storage", arXiv:2304.04470 (v1), https://arxiv.org/abs/2304.04470.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# DNA Alphabet, Operations, and Code Constraints

Formalizes the elementary nucleotide alphabet `Σ_DNA = {A, T, G, C}`, Watson–Crick
complementation, Levenshtein edit distance example, reversal, reverse complementation, GC-weight
and GC-content, substring non-hybridization, correlation vectors, and the five DNA code
constraints from Sections 1–3 of NallappaBhavithran and Selvakumar (`arXiv:2304.04470v1`).

## Main declarations

- `Nucleotide`, `Nucleotide.complement`, `Nucleotide.isGC`
- `editDist_example_GATCTG_GTCAG` (via `List.editDist`)
- `DNACodeword`, `DNACode`, `dnaReverse`, `dnaRevComp`
- `gcWeight`, `gcContent`, `gcContentPercent`, `gcWeight_example_AAGCT`, `gcContent_example_AAGCT`
- `SatisfiesHammingConstraint`, `SatisfiesReverseConstraint`, `SatisfiesRevCompConstraint`,
  `SatisfiesGCWeightConstraint`, `SatisfiesGCContentRange`
- `IsSubstringOf`, `dnaConcat`, `SatisfiesNoRevCompConcatSubstring`
- `dnaCorrelation`, `dnaCorrelation_example`

## Source correspondence

- `bhavithran_DNA_Paper.tex`:
  - Section 1 (line 89): `Nucleotide`, `Nucleotide.complement`.
  - Section 2.1 (line 105): `editDist_example_GATCTG_GTCAG`.
  - Section 2.2 (lines 109–111): `dnaRevComp`, `IsSubstringOf`, `dnaConcat`,
    `SatisfiesNoRevCompConcatSubstring`.
  - Section 3 (line 113): `DNACodeword`, `DNACode`, `dnaReverse`, `dnaRevComp`.
  - Section 3.1 (line 115): `SatisfiesHammingConstraint` (via `hammingDist`).
  - Section 3.2 (line 117): `SatisfiesReverseConstraint`.
  - Section 3.3 (line 119): `SatisfiesRevCompConstraint`.
  - Section 3.4 (lines 121–122): `gcWeight`, `gcContent`, `gcContentPercent`,
    `SatisfiesGCWeightConstraint`, `SatisfiesGCContentRange`, `gcWeight_example_AAGCT`,
    `gcContent_example_AAGCT`.
  - Section 3.5, Eq. (1) (lines 125–145): `dnaCorrelation`, `dnaCorrelation_example`.
-/

public section

namespace Papers.arxiv_2304_04470

/-- The four elementary DNA nucleotide bases `{A, T, G, C}` (`\Sigma_{DNA}`). -/
inductive Nucleotide : Type
  | A : Nucleotide
  | T : Nucleotide
  | G : Nucleotide
  | C : Nucleotide
  deriving DecidableEq, Repr

instance : Fintype Nucleotide :=
  ⟨{.A, .T, .G, .C}, fun b => by cases b <;> decide⟩

instance : Inhabited Nucleotide := ⟨.A⟩

/-- Watson–Crick complementation on `{A, T, G, C}`: `A^c = T`, `T^c = A`, `G^c = C`, `C^c = G`. -/
def Nucleotide.complement : Nucleotide → Nucleotide
  | .A => .T
  | .T => .A
  | .G => .C
  | .C => .G

@[simp] theorem Nucleotide.complement_A : Nucleotide.A.complement = .T := by
  unfold Nucleotide.complement; rfl

@[simp] theorem Nucleotide.complement_T : Nucleotide.T.complement = .A := by
  unfold Nucleotide.complement; rfl

@[simp] theorem Nucleotide.complement_G : Nucleotide.G.complement = .C := by
  unfold Nucleotide.complement; rfl

@[simp] theorem Nucleotide.complement_C : Nucleotide.C.complement = .G := by
  unfold Nucleotide.complement; rfl

@[simp] theorem Nucleotide.complement_complement (b : Nucleotide) :
    b.complement.complement = b := by
  cases b <;> simp

@[simp] theorem Nucleotide.complement_ne_self (b : Nucleotide) : b.complement ≠ b := by
  cases b <;> simp

@[simp] theorem Nucleotide.complement_inj {b₁ b₂ : Nucleotide} :
    b₁.complement = b₂.complement ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp

theorem Nucleotide.complement_injective : Function.Injective Nucleotide.complement :=
  fun _ _ h => Nucleotide.complement_inj.mp h

theorem Nucleotide.complement_bijective : Function.Bijective Nucleotide.complement :=
  Function.Involutive.bijective Nucleotide.complement_complement

/-- Indicator predicate for Guanine (`G`) or Cytosine (`C`). -/
def Nucleotide.isGC : Nucleotide → Bool
  | .G => true
  | .C => true
  | .A => false
  | .T => false

@[simp] theorem Nucleotide.isGC_A : Nucleotide.A.isGC = false := by unfold Nucleotide.isGC; rfl
@[simp] theorem Nucleotide.isGC_T : Nucleotide.T.isGC = false := by unfold Nucleotide.isGC; rfl
@[simp] theorem Nucleotide.isGC_G : Nucleotide.G.isGC = true := by unfold Nucleotide.isGC; rfl
@[simp] theorem Nucleotide.isGC_C : Nucleotide.C.isGC = true := by unfold Nucleotide.isGC; rfl

@[simp] theorem Nucleotide.isGC_complement (b : Nucleotide) : b.complement.isGC = b.isGC := by
  cases b <;> simp

theorem Nucleotide.ne_of_isGC_ne {b₁ b₂ : Nucleotide} (h : b₁.isGC ≠ b₂.isGC) : b₁ ≠ b₂ := by
  intro heq
  exact h (congrArg Nucleotide.isGC heq)

/-- Section 2.1 Levenshtein edit distance example (line 105): `d_l(GATCTG, GTCAG) = 2`. -/
theorem editDist_example_GATCTG_GTCAG :
    List.editDist
      ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
      ([.G, .T, .C, .A, .G] : List Nucleotide) = 2 := by
  have hle :
      List.editDist
        ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
        ([.G, .T, .C, .A, .G] : List Nucleotide) ≤ 2 := by
    refine le_trans (List.editDist_cons_same_le (.G : Nucleotide)
      [.A, .T, .C, .T, .G] [.T, .C, .A, .G]) ?_
    refine le_trans (List.editDist_cons_left_le (.A : Nucleotide)
      [.T, .C, .T, .G] [.T, .C, .A, .G]) ?_
    refine Nat.add_le_add_right ?_ 1
    refine le_trans (List.editDist_cons_same_le (.T : Nucleotide) [.C, .T, .G] [.C, .A, .G]) ?_
    refine le_trans (List.editDist_cons_same_le (.C : Nucleotide) [.T, .G] [.A, .G]) ?_
    refine le_trans (List.editDist_cons_cons_le (.T : Nucleotide) .A [.G] [.G]) ?_
    simp [List.editDist_self]
  have hge :
      2 ≤ List.editDist
        ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
        ([.G, .T, .C, .A, .G] : List Nucleotide) := by
    have hnot : ¬List.HasEditSeq
        ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
        ([.G, .T, .C, .A, .G] : List Nucleotide) 0 ∧
        ¬List.HasEditSeq
          ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
          ([.G, .T, .C, .A, .G] : List Nucleotide) 1 := by
      constructor
      · intro h0
        have heq := List.hasEditSeq_zero_iff.mp h0
        simp at heq
      · intro h1
        obtain ⟨w, hw, hw0⟩ := List.hasEditSeq_succ_iff.mp h1
        rcases List.hasEditSeq_zero_iff.mp hw0 with rfl
        have hstep : ∀ (a b : List Nucleotide), List.SingleEditStep a b →
            (a.length = b.length + 1 → List.Sublist b a) := by
          intro a b hab hlen
          induction hab with
          | delete x xs => exact List.sublist_cons_self x xs
          | insert x xs => simp at hlen; omega
          | substitute x y xs => simp at hlen
          | cons x hxy ih =>
            simp only [List.length_cons] at hlen
            exact List.Sublist.cons_cons x (ih (by omega))
        have hsub : List.Sublist ([.G, .T, .C, .A, .G] : List Nucleotide)
            [.G, .A, .T, .C, .T, .G] := hstep _ _ hw (by decide)
        exact absurd hsub (by decide)
    have hseq := List.hasEditSeq_editDist
      ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
      ([.G, .T, .C, .A, .G] : List Nucleotide)
    by_contra hlt
    have hle1 : List.editDist
        ([.G, .A, .T, .C, .T, .G] : List Nucleotide)
        ([.G, .T, .C, .A, .G] : List Nucleotide) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0] at hseq; exact hnot.1 hseq
    · rw [h1] at hseq; exact hnot.2 hseq
  omega

/-- A DNA codeword of length `n` over `Σ_DNA = {A, T, G, C}`. -/
abbrev DNACodeword (n : ℕ) : Type := Fin n → Nucleotide

/-- A DNA code of block length `n` is a subset of `DNACodeword n`. -/
abbrev DNACode (n : ℕ) : Type := Set (DNACodeword n)

/-- The reverse `x^R = (x_n, ..., x_1)` of a DNA codeword `x` (Section 3.2). -/
def dnaReverse {n : ℕ} (x : DNACodeword n) : DNACodeword n :=
  fun i => x i.rev

theorem dnaReverse_def {n : ℕ} (x : DNACodeword n) :
    dnaReverse x = fun i => x i.rev := by
  unfold dnaReverse; rfl

@[simp] theorem dnaReverse_apply {n : ℕ} (x : DNACodeword n) (i : Fin n) :
    dnaReverse x i = x i.rev := by
  unfold dnaReverse; rfl

@[simp] theorem dnaReverse_dnaReverse {n : ℕ} (x : DNACodeword n) :
    dnaReverse (dnaReverse x) = x := by
  ext i
  simp

@[simp] theorem dnaReverse_inj {n : ℕ} {x y : DNACodeword n} :
    dnaReverse x = dnaReverse y ↔ x = y :=
  Function.Involutive.injective dnaReverse_dnaReverse |>.eq_iff

theorem dnaReverse_injective {n : ℕ} : Function.Injective (@dnaReverse n) :=
  Function.Involutive.injective dnaReverse_dnaReverse

/-- The reverse complement `x^{RC} = (x_n^c, ..., x_1^c)` of a DNA codeword `x`
(Sections 2.2 and 3.3). -/
def dnaRevComp {n : ℕ} (x : DNACodeword n) : DNACodeword n :=
  fun i => (x i.rev).complement

theorem dnaRevComp_def {n : ℕ} (x : DNACodeword n) :
    dnaRevComp x = fun i => (x i.rev).complement := by
  unfold dnaRevComp; rfl

@[simp] theorem dnaRevComp_apply {n : ℕ} (x : DNACodeword n) (i : Fin n) :
    dnaRevComp x i = (x i.rev).complement := by
  unfold dnaRevComp; rfl

@[simp] theorem dnaRevComp_dnaRevComp {n : ℕ} (x : DNACodeword n) :
    dnaRevComp (dnaRevComp x) = x := by
  ext i
  simp

@[simp] theorem dnaRevComp_inj {n : ℕ} {x y : DNACodeword n} :
    dnaRevComp x = dnaRevComp y ↔ x = y :=
  Function.Involutive.injective dnaRevComp_dnaRevComp |>.eq_iff

theorem dnaRevComp_injective {n : ℕ} : Function.Injective (@dnaRevComp n) :=
  Function.Involutive.injective dnaRevComp_dnaRevComp

theorem dnaRevComp_bijective {n : ℕ} : Function.Bijective (@dnaRevComp n) :=
  Function.Involutive.bijective dnaRevComp_dnaRevComp

/-- The GC-weight `w_{GC}(x)` of a DNA codeword `x`, counting positions in `{G, C}`
(Section 3.4). -/
def gcWeight {n : ℕ} (x : DNACodeword n) : ℕ :=
  (Finset.univ.filter fun i => (x i).isGC).card

theorem gcWeight_def {n : ℕ} (x : DNACodeword n) :
    gcWeight x = (Finset.univ.filter fun i => (x i).isGC).card := by
  unfold gcWeight; rfl

/-- Fractional GC-content `w_{GC}(x) / n` of a DNA codeword `x` (Section 3.4). -/
def gcContent {n : ℕ} (x : DNACodeword n) : ℚ :=
  (gcWeight x : ℚ) / (n : ℚ)

theorem gcContent_def {n : ℕ} (x : DNACodeword n) :
    gcContent x = (gcWeight x : ℚ) / (n : ℚ) := by
  unfold gcContent; rfl

/-- Percentage GC-content `(w_{GC}(x) / n) * 100` of a DNA codeword `x` (Section 3.4). -/
def gcContentPercent {n : ℕ} (x : DNACodeword n) : ℚ :=
  gcContent x * 100

theorem gcContentPercent_def {n : ℕ} (x : DNACodeword n) :
    gcContentPercent x = gcContent x * 100 := by
  unfold gcContentPercent; rfl

theorem gcWeight_le {n : ℕ} (x : DNACodeword n) : gcWeight x ≤ n := by
  simpa [gcWeight] using (Finset.card_filter_le Finset.univ (fun i => (x i).isGC))

theorem gcWeight_dnaReverse {n : ℕ} (x : DNACodeword n) :
    gcWeight (dnaReverse x) = gcWeight x := by
  unfold gcWeight dnaReverse
  refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simpa using hj

theorem gcWeight_dnaRevComp {n : ℕ} (x : DNACodeword n) :
    gcWeight (dnaRevComp x) = gcWeight x := by
  have h : gcWeight (dnaRevComp x) = gcWeight (dnaReverse x) := by
    unfold gcWeight dnaRevComp dnaReverse
    congr 1
    ext i
    simp
  rw [h, gcWeight_dnaReverse]

theorem gcContent_nonneg {n : ℕ} (x : DNACodeword n) : 0 ≤ gcContent x := by
  unfold gcContent
  positivity

theorem gcContent_le_one {n : ℕ} (x : DNACodeword n) : gcContent x ≤ 1 := by
  unfold gcContent
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : (gcWeight x : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (gcWeight_le x)
    have hpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    exact (div_le_one hpos).mpr hle

theorem gcContent_dnaRevComp {n : ℕ} (x : DNACodeword n) :
    gcContent (dnaRevComp x) = gcContent x := by
  simp [gcContent, gcWeight_dnaRevComp]

/-- Section 3.4 example (line 122): `w_{GC}(AAGCT) = 2`. -/
theorem gcWeight_example_AAGCT : gcWeight ![.A, .A, .G, .C, .T] = 2 := by
  rw [gcWeight_def]
  decide

/-- Section 3.4 example (line 122): `GC-content(AAGCT) = 2/5`. -/
theorem gcContent_example_AAGCT : gcContent ![.A, .A, .G, .C, .T] = 2 / 5 := by
  norm_num [gcContent_def, gcWeight_example_AAGCT]

/-- Section 3.4 example (line 122): percentage GC-content of `AAGCT` is `40%`. -/
theorem gcContentPercent_example_AAGCT : gcContentPercent ![.A, .A, .G, .C, .T] = 40 := by
  norm_num [gcContentPercent_def, gcContent_example_AAGCT]

/-- Minimum Hamming distance constraint `H(x, y) ≥ d` for distinct `x, y ∈ C` (Section 3.1). -/
def SatisfiesHammingConstraint {n : ℕ} (C : DNACode n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

theorem satisfiesHammingConstraint_iff {n : ℕ} (C : DNACode n) (d : ℕ) :
    SatisfiesHammingConstraint C d ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  unfold SatisfiesHammingConstraint; rfl

/-- Reverse Hamming distance constraint `H(x^R, y) ≥ d` for all `x, y ∈ C` (Section 3.2). -/
def SatisfiesReverseConstraint {n : ℕ} (C : DNACode n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, d ≤ hammingDist (dnaReverse x) y

theorem satisfiesReverseConstraint_iff {n : ℕ} (C : DNACode n) (d : ℕ) :
    SatisfiesReverseConstraint C d ↔ ∀ x ∈ C, ∀ y ∈ C, d ≤ hammingDist (dnaReverse x) y := by
  unfold SatisfiesReverseConstraint; rfl

/-- Reverse-complement Hamming distance constraint `H(x^{RC}, y) ≥ d` for all `x, y ∈ C`
(Section 3.3). -/
def SatisfiesRevCompConstraint {n : ℕ} (C : DNACode n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, d ≤ hammingDist (dnaRevComp x) y

theorem satisfiesRevCompConstraint_iff {n : ℕ} (C : DNACode n) (d : ℕ) :
    SatisfiesRevCompConstraint C d ↔ ∀ x ∈ C, ∀ y ∈ C, d ≤ hammingDist (dnaRevComp x) y := by
  unfold SatisfiesRevCompConstraint; rfl

/-- Constant GC-weight constraint `w_{GC}(x) = w` for all `x ∈ C` (Section 3.4). -/
def SatisfiesGCWeightConstraint {n : ℕ} (C : DNACode n) (w : ℕ) : Prop :=
  ∀ x ∈ C, gcWeight x = w

theorem satisfiesGCWeightConstraint_iff {n : ℕ} (C : DNACode n) (w : ℕ) :
    SatisfiesGCWeightConstraint C w ↔ ∀ x ∈ C, gcWeight x = w := by
  unfold SatisfiesGCWeightConstraint; rfl

/-- Bounded GC-content constraint `lo ≤ GC-content(x) ≤ hi` for all `x ∈ C` (Section 3.4). -/
def SatisfiesGCContentRange {n : ℕ} (C : DNACode n) (lo hi : ℚ) : Prop :=
  ∀ x ∈ C, lo ≤ gcContent x ∧ gcContent x ≤ hi

theorem satisfiesGCContentRange_iff {n : ℕ} (C : DNACode n) (lo hi : ℚ) :
    SatisfiesGCContentRange C lo hi ↔ ∀ x ∈ C, lo ≤ gcContent x ∧ gcContent x ≤ hi := by
  unfold SatisfiesGCContentRange; rfl

/-- Concatenation `ZY` of two length-`n` DNA codewords (Section 2.2). -/
def dnaConcat {n : ℕ} (z y : DNACodeword n) : DNACodeword (n + n) :=
  Fin.append z y

theorem dnaConcat_def {n : ℕ} (z y : DNACodeword n) :
    dnaConcat z y = Fin.append z y := by
  unfold dnaConcat; rfl

/-- Contiguous length-`m` substring occurrence inside a length-`n` DNA codeword (Section 2.2). -/
def IsSubstringOf {m n : ℕ} (sub : DNACodeword m) (word : DNACodeword n) : Prop :=
  ∃ (k : ℕ) (hk : k + m ≤ n), ∀ j : Fin m, word ⟨k + j.1, by omega⟩ = sub j

theorem isSubstringOf_iff {m n : ℕ} (sub : DNACodeword m) (word : DNACodeword n) :
    IsSubstringOf sub word ↔
      ∃ (k : ℕ) (hk : k + m ≤ n), ∀ j : Fin m, word ⟨k + j.1, by omega⟩ = sub j := by
  unfold IsSubstringOf; rfl

/-- Secondary-structure non-hybridization constraint: for all `X, Y, Z ∈ C`, `X^{RC}` does not
occur as a contiguous substring of `ZY` (Section 2.2, lines 109–111). -/
def SatisfiesNoRevCompConcatSubstring {n : ℕ} (C : DNACode n) : Prop :=
  ∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, ¬IsSubstringOf (dnaRevComp X) (dnaConcat Z Y)

theorem satisfiesNoRevCompConcatSubstring_iff {n : ℕ} (C : DNACode n) :
    SatisfiesNoRevCompConcatSubstring C ↔
      ∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, ¬IsSubstringOf (dnaRevComp X) (dnaConcat Z Y) := by
  unfold SatisfiesNoRevCompConcatSubstring; rfl

/-- Cross-correlation vector `x ∘ y ∈ (ZMod 2)^n` of two length-`n` DNA codewords
(Section 3.5, Eq. (1)). -/
def dnaCorrelation {n : ℕ} (x y : DNACodeword n) (i : Fin n) : ZMod 2 :=
  if ∀ k : Fin (n - i.1), x ⟨i.1 + k.1, by omega⟩ = y ⟨k.1, by omega⟩ then 1 else 0

theorem dnaCorrelation_apply {n : ℕ} (x y : DNACodeword n) (i : Fin n) :
    dnaCorrelation x y i =
      if ∀ k : Fin (n - i.1), x ⟨i.1 + k.1, by omega⟩ = y ⟨k.1, by omega⟩ then 1 else 0 := by
  unfold dnaCorrelation; rfl

/-- Section 3.5 correlation example (lines 134–144):
for `X = CATCGT` and `Y = TCGTAC`, `X ∘ Y = 001001`. -/
theorem dnaCorrelation_example :
    dnaCorrelation ![.C, .A, .T, .C, .G, .T] ![.T, .C, .G, .T, .A, .C] =
      ![0, 0, 1, 0, 0, 1] := by
  ext i
  fin_cases i <;> rw [dnaCorrelation_apply] <;> decide

end Papers.arxiv_2304_04470
