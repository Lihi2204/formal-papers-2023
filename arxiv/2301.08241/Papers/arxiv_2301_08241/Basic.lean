module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix Algebra Length, Wie-Length, and Stabilization

This module formalizes the foundational definitions and structural lemmas from Sections 2 and 3 of
Yifan Jia and Ángela Capel, *A generic quantum Wielandt's inequality* (`arXiv:2301.08241v3`):

## Main declarations

- `wordProd`: ordered matrix product of a length-`k` word drawn from an indexed family
  `A : Fin g → Matrix (Fin n) (Fin n) ℂ`.
- `wordSpan`: `ℂ`-linear span of all length-`k` word products in `A`.
- `cumulWordSpan`: cumulative `ℂ`-linear span of all word products in `A` of length at most `l`,
  proved equivalent to the span of length-`l` products drawn from `Set.range A ∪ {1}`.
- `IsGeneratingSystem`, `genLength`, `genLength_le_sq`, `algebraLength`: generating systems of
  `Matrix (Fin n) (Fin n) ℂ`, the length of a generating system (bounded by `n ^ 2`), and the
  algebra length of `Matrix (Fin n) (Fin n) ℂ`.
- `IsWieGeneratingSystem`, `wieLength`: Wie-generating systems and their Wie-length.
- `PazConjecture`, `QuantumWielandtConjecture`, `WieLengthLinearInLengthConjecture`: canonical
  `Prop` formulations of Paz's conjecture, the quantum Wielandt inequality conjecture, and the
  linear-in-length Wie-length conjecture.
- `wordSpan_eq_top_of_ge`, `wieLength_stabilizes`: stabilization of `wordSpan A m = ⊤` for all
  `m ≥ k` once `wordSpan A k = ⊤` (for `1 ≤ k`, or automatically for `2 ≤ n`).
- `genLength_le_wieLength`, `wieLength_le_of_one_mem`, `wieLength_le_of_genLength_eq_one`:
  comparison bounds between `genLength A` and `wieLength A`.

## Source correspondence

- Definition 1 (`def:length`), Conjecture 1 (`conj:Paz`), Definition 2 (`def:wielength`),
  Conjecture 2 (`conj:Wielandt`), Lemma 1 (`lemma:wielandt_length_stabilizes`),
  Lemma 2 (`lem:paz_implies_wielandt`), and the Section 3.2 conjecture in
  `ReviewVersionQuantumfinal.tex`.

## Source notes

- Lemma 2 (`lem:paz_implies_wielandt`) is stated in the source for any generating system `S` of
  `M_n(ℂ)`, whereas without assuming that `S` is a Wie-generating system, `wieLength` may be
  undefined (for example, the Pauli pair `{X, Y}` in `M_2(ℂ)` generates `M_2(ℂ)` in length `2`
  while every fixed-length word span has dimension `2`, formalized in
  `Papers.arxiv_2301_08241.Errata.lemma2_counterexample`). Here we prove
  `genLength_le_wieLength` and the special cases `wieLength_le_of_one_mem` and
  `wieLength_le_of_genLength_eq_one`, while the full general upper bound
  `wieLength A ≤ (n ^ 2 + n) * genLength A` for every Wie-generating system `A` is proved in
  `Papers.arxiv_2301_08241.WordSpanBounds` (`wieLength_le_of_isWieGeneratingSystem` and
  `lemma2_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08241

section Words

variable {g n : ℕ}

/-- Ordered product `A (w 0) * A (w 1) * ... * A (w (k - 1))` of a length-`k` word `w` in the
indexed matrix family `A : Fin g → Matrix (Fin n) (Fin n) ℂ`. -/
def wordProd (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (w : Fin k → Fin g) :
    Matrix (Fin n) (Fin n) ℂ :=
  (List.ofFn (fun i : Fin k ↦ A (w i))).prod

theorem wordProd_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (w : Fin k → Fin g) :
    wordProd A w = (List.ofFn (fun i : Fin k ↦ A (w i))).prod := rfl

@[simp]
theorem wordProd_zero (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (w : Fin 0 → Fin g) :
    wordProd A w = 1 := by simp [wordProd_def]

@[simp]
theorem wordProd_succ (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (w : Fin (k + 1) → Fin g) :
    wordProd A w = A (w 0) * wordProd A (fun i ↦ w i.succ) := by
  simp [wordProd_def, List.ofFn_succ]

theorem wordProd_cons (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (j : Fin g) {k : ℕ}
    (w : Fin k → Fin g) : wordProd A (Fin.cons j w) = A j * wordProd A w := by simp

theorem wordProd_snoc (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (w : Fin k → Fin g)
    (j : Fin g) : wordProd A (Fin.snoc w j) = wordProd A w * A j := by
  induction k with
  | zero => simp [Fin.snoc]
  | succ k ih =>
    rw [wordProd_succ]
    have h0 : Fin.snoc (α := fun _ ↦ Fin g) w j 0 = w 0 := by simp [Fin.snoc]
    have hs : (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Fin g) w j i.succ) =
        Fin.snoc (fun i ↦ w i.succ) j := by
      ext i; cases i using Fin.lastCases with
      | last => simp
      | cast i => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [h0, hs, ih, wordProd_succ, mul_assoc]

theorem wordProd_append (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k₁ k₂ : ℕ}
    (w₁ : Fin k₁ → Fin g) (w₂ : Fin k₂ → Fin g) :
    wordProd A (Fin.append w₁ w₂) = wordProd A w₁ * wordProd A w₂ := by
  have hfn : (fun i : Fin (k₁ + k₂) ↦ A (Fin.append w₁ w₂ i)) =
      Fin.append (fun i ↦ A (w₁ i)) (fun i ↦ A (w₂ i)) := by
    ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
  simp [wordProd_def, hfn]

/-- The `ℂ`-linear span of all length-`k` products of matrices in `A`. -/
def wordSpan (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range (wordProd A (k := k)))

theorem wordSpan_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    wordSpan A k = Submodule.span ℂ (Set.range (wordProd A (k := k))) := rfl

theorem wordProd_mem_wordSpan (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (w : Fin k → Fin g) : wordProd A w ∈ wordSpan A k := Submodule.subset_span ⟨w, rfl⟩

@[simp]
theorem wordSpan_zero (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    wordSpan A 0 = Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)} := by
  rw [wordSpan_def]; congr 1; ext M; simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨w, rfl⟩; exact wordProd_zero A w, by rintro rfl; exact ⟨Fin.elim0, by simp⟩⟩

theorem mul_left_mem_wordSpan_succ {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan A k) (j : Fin g) :
    A j * X ∈ wordSpan A (k + 1) := by
  have hle : wordSpan A k ≤ (wordSpan A (k + 1)).comap (LinearMap.mulLeft ℂ (A j)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩; change A j * wordProd A w ∈ wordSpan A (k + 1)
    rw [← wordProd_cons]; exact wordProd_mem_wordSpan A (Fin.cons j w)
  exact hle hX

theorem mul_right_mem_wordSpan_succ {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan A k) (j : Fin g) :
    X * A j ∈ wordSpan A (k + 1) := by
  have hle : wordSpan A k ≤ (wordSpan A (k + 1)).comap (LinearMap.mulRight ℂ (A j)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩; change wordProd A w * A j ∈ wordSpan A (k + 1)
    rw [← wordProd_snoc]; exact wordProd_mem_wordSpan A (Fin.snoc w j)
  exact hle hX

theorem wordSpan_mul_wordSpan_le {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k₁ k₂ : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan A k₁) (hY : Y ∈ wordSpan A k₂) :
    X * Y ∈ wordSpan A (k₁ + k₂) := by
  have hle : wordSpan A k₁ ≤ (wordSpan A (k₁ + k₂)).comap (LinearMap.mulRight ℂ Y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w₁, rfl⟩
    have hle₂ : wordSpan A k₂ ≤
        (wordSpan A (k₁ + k₂)).comap (LinearMap.mulLeft ℂ (wordProd A w₁)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w₂, rfl⟩; change wordProd A w₁ * wordProd A w₂ ∈ wordSpan A (k₁ + k₂)
      rw [← wordProd_append]; exact wordProd_mem_wordSpan A (Fin.append w₁ w₂)
    exact hle₂ hY
  exact hle hX

/-- The cumulative `ℂ`-linear span of all word products in `A` of length at most `l`. -/
def cumulWordSpan (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (l : ℕ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := ⨆ k ≤ l, wordSpan A k

theorem cumulWordSpan_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (l : ℕ) :
    cumulWordSpan A l = ⨆ k ≤ l, wordSpan A k := rfl

theorem wordSpan_le_cumulWordSpan (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k l : ℕ} (hkl : k ≤ l) :
    wordSpan A k ≤ cumulWordSpan A l := le_iSup₂ (f := fun j (_ : j ≤ l) ↦ wordSpan A j) k hkl

theorem cumulWordSpan_mono (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    Monotone (cumulWordSpan A) := fun _ _ h ↦
  iSup₂_le fun _ hk ↦ wordSpan_le_cumulWordSpan A (hk.trans h)

theorem one_mem_cumulWordSpan (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (l : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ cumulWordSpan A l :=
  wordSpan_le_cumulWordSpan A (Nat.zero_le l)
    (by rw [wordSpan_zero]; exact Submodule.subset_span (Set.mem_singleton 1))

private lemma exists_wordProd_of_mem_range_union_one (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    {l : ℕ} (B : Fin l → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ i : Fin l, B i ∈ Set.range A ∪ {(1 : Matrix (Fin n) (Fin n) ℂ)}) :
    ∃ (k : ℕ) (_ : k ≤ l) (w : Fin k → Fin g), (List.ofFn B).prod = wordProd A w := by
  induction l with
  | zero => exact ⟨0, le_rfl, Fin.elim0, by simp⟩
  | succ l ih =>
    rcases ih (fun i ↦ B i.succ) (fun i ↦ hB i.succ) with ⟨k, hkl, w, hw⟩
    rw [List.ofFn_succ, List.prod_cons, hw]
    rcases hB 0 with ⟨j, hj⟩ | h1
    · exact ⟨k + 1, Nat.succ_le_succ hkl, Fin.cons j w, by rw [wordProd_cons, hj]⟩
    · rw [Set.mem_singleton_iff] at h1
      exact ⟨k, Nat.le_succ_of_le hkl, w, by rw [h1, one_mul]⟩

private lemma exists_unital_factors_of_wordProd (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    {k l : ℕ} (_hkl : k ≤ l) (w : Fin k → Fin g) :
    ∃ B : Fin l → Matrix (Fin n) (Fin n) ℂ,
      (∀ i : Fin l, B i ∈ Set.range A ∪ {(1 : Matrix (Fin n) (Fin n) ℂ)}) ∧
      (List.ofFn B).prod = wordProd A w := by
  revert k _hkl
  induction l with
  | zero =>
    intro k hkl w; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkl
    exact ⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i, by simp⟩
  | succ l ih =>
    intro k _hkl w; cases k with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ Or.inr (Set.mem_singleton 1), ?_⟩
      rw [wordProd_zero]; clear ih w
      induction (l + 1) with | zero => simp | succ m _ => simp [List.ofFn_succ]
    | succ k =>
      rcases ih (Nat.le_of_succ_le_succ _hkl) (fun i ↦ w i.succ) with ⟨B', hB', hprod⟩
      refine ⟨Fin.cons (A (w 0)) B', Fin.cases (Or.inl ⟨w 0, rfl⟩) hB', ?_⟩
      rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
      simp only [Fin.cons_succ, hprod, wordProd_succ]

/-- Equivalence with unital product span (`def:length`): `cumulWordSpan A l` coincides with the
`ℂ`-linear span of all length-`l` products drawn from `Set.range A ∪ {1}`. -/
theorem cumulWordSpan_eq_span_unital_prod (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (l : ℕ) :
    cumulWordSpan A l =
      Submodule.span ℂ
        {M : Matrix (Fin n) (Fin n) ℂ |
          ∃ B : Fin l → Matrix (Fin n) (Fin n) ℂ,
            (∀ i : Fin l, B i ∈ Set.range A ∪ {(1 : Matrix (Fin n) (Fin n) ℂ)}) ∧
            (List.ofFn B).prod = M} := by
  apply le_antisymm
  · refine iSup₂_le fun k hkl ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    rcases exists_unital_factors_of_wordProd A hkl w with ⟨B, hB, hprod⟩
    exact Submodule.subset_span ⟨B, hB, hprod⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨B, hB, rfl⟩
    rcases exists_wordProd_of_mem_range_union_one A B hB with ⟨k, hkl, w, hw⟩
    rw [hw]
    exact wordSpan_le_cumulWordSpan A hkl (wordProd_mem_wordSpan A w)

end Words

section GeneratingSystems

variable {g n : ℕ}

/-- A finite indexed family `A : Fin g → Matrix (Fin n) (Fin n) ℂ` is a *generating system* of
`Matrix (Fin n) (Fin n) ℂ` if products of length at most `l` span `Matrix (Fin n) (Fin n) ℂ` for
some `l : ℕ`. -/
def IsGeneratingSystem (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ l : ℕ, cumulWordSpan A l = ⊤

theorem isGeneratingSystem_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    IsGeneratingSystem A ↔ ∃ l : ℕ, cumulWordSpan A l = ⊤ := Iff.rfl

/-- The *length* `ℓ(A)` of a generating system `A : Fin g → Matrix (Fin n) (Fin n) ℂ`: the minimal
`l : ℕ` such that `cumulWordSpan A l = ⊤` (defaulting to `0` when `¬ IsGeneratingSystem A`). -/
noncomputable def genLength (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : ℕ := by
  classical exact if h : IsGeneratingSystem A then Nat.find h else 0

theorem genLength_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    genLength A = by classical exact if h : IsGeneratingSystem A then Nat.find h else 0 := rfl

theorem cumulWordSpan_genLength_eq_top {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGeneratingSystem A) : cumulWordSpan A (genLength A) = ⊤ := by
  classical rw [genLength_def]; split_ifs; exact Nat.find_spec hA

theorem genLength_le_of_cumulWordSpan_eq_top {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {l : ℕ}
    (hl : cumulWordSpan A l = ⊤) : genLength A ≤ l := by
  classical have hA : IsGeneratingSystem A := ⟨l, hl⟩
  rw [genLength_def]; split_ifs; exact Nat.find_min' hA hl

private lemma mul_left_mem_cumulWordSpan_succ (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (j : Fin g) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ cumulWordSpan A k) :
    A j * X ∈ cumulWordSpan A (k + 1) := by
  have hle : cumulWordSpan A k ≤ (cumulWordSpan A (k + 1)).comap (LinearMap.mulLeft ℂ (A j)) := by
    rw [cumulWordSpan_def]; refine iSup₂_le fun r hr ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩; change A j * wordProd A w ∈ cumulWordSpan A (k + 1)
    rw [← wordProd_cons]
    exact wordSpan_le_cumulWordSpan A (Nat.succ_le_succ hr) (wordProd_mem_wordSpan A _)
  exact hle hX

private lemma cumulWordSpan_eq_of_eq_succ (A : Fin g → Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : cumulWordSpan A k = cumulWordSpan A (k + 1)) (m : ℕ) (hkm : k ≤ m) :
    cumulWordSpan A m = cumulWordSpan A k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_antisymm _ (cumulWordSpan_mono A (Nat.le_add_right k (d + 1)))
    rw [← Nat.add_assoc, ← ih]
    refine iSup₂_le fun r hr ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    cases r with
    | zero => rw [wordProd_zero]; exact one_mem_cumulWordSpan A (k + d)
    | succ r =>
      rw [wordProd_succ]
      have htail : wordProd A (fun i ↦ w i.succ) ∈ cumulWordSpan A (k + d) :=
        wordSpan_le_cumulWordSpan A (Nat.le_of_succ_le_succ hr) (wordProd_mem_wordSpan A _)
      rw [ih] at htail ⊢; rw [hk]
      exact mul_left_mem_cumulWordSpan_succ A k (w 0) htail

/-- Upper bound `genLength A ≤ n ^ 2` by dimension stabilization in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem genLength_le_sq {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : IsGeneratingSystem A) :
    genLength A ≤ n ^ 2 := by
  rcases hA with ⟨L, hL⟩
  suffices htop : cumulWordSpan A (n ^ 2) = ⊤ from genLength_le_of_cumulWordSpan_eq_top htop
  by_contra hne
  have hstrict : ∀ k < n ^ 2, cumulWordSpan A k < cumulWordSpan A (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (cumulWordSpan_mono A (Nat.le_succ k)) fun heq ↦ ?_
    have hstab := cumulWordSpan_eq_of_eq_succ A heq (max k L) (le_max_left k L)
    have hmax : cumulWordSpan A (max k L) = ⊤ :=
      top_unique (hL ▸ cumulWordSpan_mono A (le_max_right k L))
    rw [hmax] at hstab
    exact hne (top_unique (hstab ▸ cumulWordSpan_mono A (Nat.le_of_lt hk)))
  have hfinrank : ∀ k ≤ n ^ 2, k ≤ Module.finrank ℂ (cumulWordSpan A k) := by
    intro k hk; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_lt : k < n ^ 2 := Nat.lt_of_succ_le hk
      have h1 := ih (Nat.le_of_lt hk_lt)
      have h2 := Submodule.finrank_lt_finrank_of_lt (hstrict k hk_lt); omega
  have h1 := hfinrank (n ^ 2) le_rfl
  have h2 : Module.finrank ℂ (cumulWordSpan A (n ^ 2)) <
      Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) := Submodule.finrank_lt hne
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h2; omega

/-- The *algebra length* `ℓ(M_n(ℂ))`: the supremum of `genLength A` over all generating systems
`A : Fin g → Matrix (Fin n) (Fin n) ℂ` of `Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def algebraLength (n : ℕ) : ℕ :=
  sSup {l : ℕ | ∃ (g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
    IsGeneratingSystem A ∧ genLength A = l}

theorem algebraLength_def (n : ℕ) :
    algebraLength n = sSup {l : ℕ | ∃ (g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
      IsGeneratingSystem A ∧ genLength A = l} := rfl

theorem algebraLength_le_sq (n : ℕ) : algebraLength n ≤ n ^ 2 :=
  csSup_le' fun _ ⟨_, _, hA, h⟩ ↦ h ▸ genLength_le_sq hA

/-- A finite indexed family `A : Fin g → Matrix (Fin n) (Fin n) ℂ` is a *Wie-generating system*
if length-`k` products span `Matrix (Fin n) (Fin n) ℂ` for some `k : ℕ`. -/
def IsWieGeneratingSystem (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ k : ℕ, wordSpan A k = ⊤

theorem isWieGeneratingSystem_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    IsWieGeneratingSystem A ↔ ∃ k : ℕ, wordSpan A k = ⊤ := Iff.rfl

/-- The *Wie-length* `Wieℓ(A)` of a Wie-generating system `A : Fin g → Matrix (Fin n) (Fin n) ℂ`:
the minimal `k : ℕ` such that `wordSpan A k = ⊤` (defaulting to `0` otherwise). -/
noncomputable def wieLength (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : ℕ := by
  classical exact if h : IsWieGeneratingSystem A then Nat.find h else 0

theorem wieLength_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    wieLength A = by classical exact if h : IsWieGeneratingSystem A then Nat.find h else 0 := rfl

theorem wordSpan_wieLength_eq_top {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) : wordSpan A (wieLength A) = ⊤ := by
  classical rw [wieLength_def]; split_ifs; exact Nat.find_spec hA

theorem wieLength_le_of_wordSpan_eq_top {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hk : wordSpan A k = ⊤) : wieLength A ≤ k := by
  classical have hA : IsWieGeneratingSystem A := ⟨k, hk⟩
  rw [wieLength_def]; split_ifs; exact Nat.find_min' hA hk

theorem isWieGeneratingSystem_imp_isGeneratingSystem {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) : IsGeneratingSystem A := by
  rcases hA with ⟨k, hk⟩
  exact ⟨k, top_unique (hk ▸ wordSpan_le_cumulWordSpan A le_rfl)⟩

end GeneratingSystems

section Conjectures

/-- **Paz's Conjecture** (`conj:Paz`): for every integer `n ≥ 1`, the algebra length of
`Matrix (Fin n) (Fin n) ℂ` equals `2 * n - 2`. -/
def PazConjecture : Prop := ∀ n : ℕ, 1 ≤ n → algebraLength n = 2 * n - 2

theorem pazConjecture_def : PazConjecture ↔ ∀ n : ℕ, 1 ≤ n → algebraLength n = 2 * n - 2 := Iff.rfl

/-- **Quantum Wielandt's Inequality Conjecture** (`conj:Wielandt`): there exists a universal
constant `C : ℕ` such that `wieLength A ≤ C * n ^ 2` for every Wie-generating system `A` of
`Matrix (Fin n) (Fin n) ℂ`. -/
def QuantumWielandtConjecture : Prop :=
  ∃ C : ℕ, ∀ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
    IsWieGeneratingSystem A → wieLength A ≤ C * n ^ 2

theorem quantumWielandtConjecture_def :
    QuantumWielandtConjecture ↔
      ∃ C : ℕ, ∀ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
        IsWieGeneratingSystem A → wieLength A ≤ C * n ^ 2 := Iff.rfl

/-- **Linear-in-Length Wie-Length Conjecture**: there exists a universal constant `C : ℕ` such that
`wieLength A ≤ C * n * genLength A` for every Wie-generating system `A` of
`Matrix (Fin n) (Fin n) ℂ`. -/
def WieLengthLinearInLengthConjecture : Prop :=
  ∃ C : ℕ, ∀ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
    IsWieGeneratingSystem A → wieLength A ≤ C * n * genLength A

theorem wieLengthLinearInLengthConjecture_def :
    WieLengthLinearInLengthConjecture ↔
      ∃ C : ℕ, ∀ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
        IsWieGeneratingSystem A → wieLength A ≤ C * n * genLength A := Iff.rfl

end Conjectures

section Stabilization

variable {g n : ℕ}

private lemma wordSpan_succ_eq_top_of_eq_top {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : wordSpan A k = ⊤) : wordSpan A (k + 1) = ⊤ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1; clear hk1
  rw [Nat.add_comm 1 k'] at hk ⊢; rw [eq_top_iff]; intro X _
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ wordSpan A (k' + 1) := hk ▸ Submodule.mem_top
  have hle : wordSpan A (k' + 1) ≤ (wordSpan A (k' + 1 + 1)).comap (LinearMap.mulLeft ℂ X) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩; change X * wordProd A w ∈ wordSpan A (k' + 1 + 1)
    have hw : wordProd A w = wordProd A (Fin.init w) * A (w (Fin.last k')) := by
      rw [← wordProd_snoc, Fin.snoc_init_self]
    rw [hw, ← mul_assoc]
    exact mul_right_mem_wordSpan_succ (hk ▸ Submodule.mem_top) (w (Fin.last k'))
  simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_one] using hle h1

/-- Stabilization of Wie-generating word spans (`lemma:wielandt_length_stabilizes`): if `1 ≤ k` and
`wordSpan A k = ⊤`, then `wordSpan A m = ⊤` for all `m ≥ k`. -/
theorem wordSpan_eq_top_of_ge {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {k m : ℕ}
    (hk1 : 1 ≤ k) (hk : wordSpan A k = ⊤) (hkm : k ≤ m) : wordSpan A m = ⊤ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact wordSpan_succ_eq_top_of_eq_top (hk1.trans (Nat.le_add_right k d)) ih

private lemma one_le_of_wordSpan_eq_top_of_two_le {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) {k : ℕ} (hk : wordSpan A k = ⊤) : 1 ≤ k := by
  by_contra hk0; obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
  have hfin : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
    rw [wordSpan_zero]
    exact (finrank_span_le_card ({(1 : Matrix (Fin n) (Fin n) ℂ)} : Set _)).trans (by simp)
  rw [hk, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at hfin; nlinarith

/-- For `2 ≤ n`, any `k : ℕ` with `wordSpan A k = ⊤` automatically satisfies `1 ≤ k`, so
`wordSpan A m = ⊤` for all `m ≥ k`. -/
theorem wordSpan_eq_top_of_two_le {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hn : 2 ≤ n) {k m : ℕ}
    (hk : wordSpan A k = ⊤) (hkm : k ≤ m) : wordSpan A m = ⊤ :=
  wordSpan_eq_top_of_ge (one_le_of_wordSpan_eq_top_of_two_le hn hk) hk hkm

/-- If `A` is a Wie-generating system and either `1 ≤ wieLength A` or `2 ≤ n`, then
`wordSpan A m = ⊤` for every `m ≥ wieLength A`. -/
theorem wieLength_stabilizes {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) (hpos : 1 ≤ wieLength A ∨ 2 ≤ n) {m : ℕ}
    (hm : wieLength A ≤ m) : wordSpan A m = ⊤ := by
  rcases hpos with h1 | hn
  · exact wordSpan_eq_top_of_ge h1 (wordSpan_wieLength_eq_top hA) hm
  · exact wordSpan_eq_top_of_two_le hn (wordSpan_wieLength_eq_top hA) hm

end Stabilization

section Comparison

variable {g n : ℕ}

/-- Lower bound comparing algebra length and Wie-length: `genLength A ≤ wieLength A` for every
Wie-generating system `A`. -/
theorem genLength_le_wieLength {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) : genLength A ≤ wieLength A :=
  genLength_le_of_cumulWordSpan_eq_top
    (top_unique (wordSpan_wieLength_eq_top hA ▸ wordSpan_le_cumulWordSpan A le_rfl))

/-- If `1 ∈ Set.range A`, then `cumulWordSpan A l = wordSpan A l` for every `l : ℕ`, so any
generating system is a Wie-generating system with `wieLength A = genLength A` and
`wieLength A ≤ (n ^ 2 + n) * genLength A`. -/
theorem wieLength_le_of_one_mem {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (h1 : ∃ i, A i = 1)
    (hA : IsGeneratingSystem A) :
    IsWieGeneratingSystem A ∧ wieLength A ≤ (n ^ 2 + n) * genLength A := by
  rcases h1 with ⟨i₀, hi₀⟩
  have hcumul : ∀ l : ℕ, cumulWordSpan A l ≤ wordSpan A l := by
    intro l; refine iSup₂_le fun k hkl ↦ ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl; clear hkl
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]; intro X hX
      simpa only [hi₀, mul_one] using mul_right_mem_wordSpan_succ (ih hX) i₀
  have htop : wordSpan A (genLength A) = ⊤ :=
    top_unique ((cumulWordSpan_genLength_eq_top hA) ▸ hcumul (genLength A))
  refine ⟨⟨genLength A, htop⟩, ?_⟩
  have hle : wieLength A ≤ genLength A := wieLength_le_of_wordSpan_eq_top htop
  cases n with
  | zero =>
    have hw0 : wieLength A = 0 :=
      Nat.eq_zero_of_le_zero (wieLength_le_of_wordSpan_eq_top (Subsingleton.elim _ _))
    simp [hw0]
  | succ n' => exact hle.trans (Nat.le_mul_of_pos_left _ (by positivity))

private lemma exists_trace_ne_zero_wordProd {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (hA : IsGeneratingSystem A) :
    ∃ (k₀ : ℕ) (w₀ : Fin k₀ → Fin g),
      1 ≤ k₀ ∧ k₀ ≤ genLength A + 1 ∧ Matrix.trace (wordProd A w₀) ≠ 0 := by
  by_contra h; push Not at h
  have hspan_tr : ∀ k, 1 ≤ k → k ≤ genLength A + 1 →
      ∀ Y ∈ wordSpan A k, Matrix.trace Y = 0 := by
    intro k hk1 hkl Y hY; rw [wordSpan_def] at hY
    induction hY using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨w, rfl⟩; exact h k w hk1 hkl
    | zero => simp
    | add a b _ _ iha ihb => simp [Matrix.trace_add, iha, ihb]
    | smul c a _ iha => simp [Matrix.trace_smul, iha]
  have hmul_tr : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin g), Matrix.trace (X * A j) = 0 := by
    intro X j
    let kerTr : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (A j))
    have hle : cumulWordSpan A (genLength A) ≤ kerTr := by
      refine iSup₂_le fun k hk ↦ Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; change Matrix.trace (wordProd A w * A j) = 0; rw [← wordProd_snoc]
      exact hspan_tr (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ hk) _
        (wordProd_mem_wordSpan A _)
    exact hle (cumulWordSpan_genLength_eq_top hA ▸ Submodule.mem_top)
  have hA0 : ∀ (j : Fin g) (a b : Fin n), A j a b = 0 := fun j a b ↦ by
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using
      hmul_tr (Matrix.single b a 1) j
  have hcumul0 : cumulWordSpan A (genLength A) ≤ wordSpan A 0 := by
    refine iSup₂_le fun k _ ↦ ?_
    cases k with
    | zero => exact le_rfl
    | succ k =>
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; rw [wordProd_succ]
      have hw0 : A (w 0) = 0 := by ext a b; exact hA0 (w 0) a b
      rw [hw0, zero_mul]; exact Submodule.zero_mem _
  have hfin : Module.finrank ℂ (cumulWordSpan A (genLength A)) ≤ 1 :=
    (Submodule.finrank_mono hcumul0).trans
      (by rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp))
  rw [cumulWordSpan_genLength_eq_top hA, finrank_top, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one] at hfin; nlinarith

private lemma exists_singular_combo_of_two_le_finrank {M : Matrix (Fin n) (Fin n) ℂ}
    (hr : 2 ≤ M.rank)
    (hM_idem : LinearMap.range (Matrix.toLin' (M * M)) = LinearMap.range (Matrix.toLin' M))
    {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hW_le : ∀ C ∈ W, ∃ Y : Matrix (Fin n) (Fin n) ℂ, C = M * Y * M)
    (hW_dim : 2 ≤ Module.finrank ℂ W) :
    ∃ C ∈ W, 1 ≤ C.rank ∧ C.rank < M.rank := by
  classical
  have hne0 : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW_dim; omega
  have hex1 : ∃ C₁ ∈ W, C₁ ≠ 0 := by
    by_contra h0; push Not at h0; exact hne0 (eq_bot_iff.mpr fun x hx ↦ h0 x hx)
  obtain ⟨C₁, hC₁W, hC₁_ne⟩ := hex1
  have hnot_le : ¬ W ≤ Submodule.span ℂ ({C₁} : Set _) := fun hle ↦ by
    have h1 : Module.finrank ℂ W ≤ 1 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({C₁} : Set _)).trans (by simp))
    omega
  obtain ⟨C₂, hC₂W, hC₂_not_mem⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  obtain ⟨Y₁, rfl⟩ := hW_le C₁ hC₁W
  obtain ⟨Y₂, rfl⟩ := hW_le C₂ hC₂W
  have hle_r : (M * Y₁ * M).rank ≤ M.rank := Matrix.rank_mul_le_right (M * Y₁) M
  rcases Nat.lt_or_eq_of_le hle_r with hlt | heq
  · refine ⟨M * Y₁ * M, hC₁W, ?_, hlt⟩
    by_contra h0; have hr0 : (M * Y₁ * M).rank = 0 := Nat.eq_zero_of_not_pos h0
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hr0
    apply hC₁_ne; ext i j; exact congr_fun (hr0 _ ⟨j, rfl⟩) i
  · set V : Submodule ℂ (Fin n → ℂ) := LinearMap.range (Matrix.toLin' M)
    set r := M.rank
    have hV_fin : Module.finrank ℂ V = r := rfl
    let b : Module.Basis (Fin r) ℂ V := Module.finBasisOfFinrankEq ℂ V hV_fin
    let resV : Matrix (Fin n) (Fin n) ℂ → (V →ₗ[ℂ] V) := fun Z ↦
      if hZ : LinearMap.range (Matrix.toLin' Z) ≤ V then
        ((Matrix.toLin' Z).codRestrict V fun x ↦ hZ ⟨x, rfl⟩) ∘ₗ V.subtype
      else 0
    have hresV_apply : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (v : V),
        (resV (M * Y * M) v : Fin n → ℂ) = Matrix.toLin' (M * Y * M) v := by
      intro Y v
      have hZ : LinearMap.range (Matrix.toLin' (M * Y * M)) ≤ V := by
        rintro _ ⟨x, rfl⟩; rw [mul_assoc M Y M, Matrix.toLin'_mul, LinearMap.comp_apply]
        exact ⟨(Matrix.toLin' (Y * M)) x, rfl⟩
      dsimp [resV]; split_ifs; rfl
    have hres_eq_range : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
        (LinearMap.range (resV (M * Y * M))).map V.subtype =
          LinearMap.range (Matrix.toLin' (M * Y * M)) := by
      intro Y; ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
      refine ⟨by rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v.1, (hresV_apply Y v).symm⟩, ?_⟩
      rintro ⟨x, rfl⟩
      obtain ⟨u, hu⟩ : Matrix.toLin' M x ∈ LinearMap.range (Matrix.toLin' (M * M)) := by
        rw [hM_idem]; exact ⟨x, rfl⟩
      refine ⟨resV (M * Y * M) ⟨Matrix.toLin' M u, ⟨u, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
      change (resV (M * Y * M) ⟨Matrix.toLin' M u, ⟨u, rfl⟩⟩ : Fin n → ℂ) = _
      rw [hresV_apply, Matrix.toLin'_mul, LinearMap.comp_apply]
      have hu' : (Matrix.toLin' M) ((Matrix.toLin' M) u) = (Matrix.toLin' M) x := by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hu]
      rw [hu']; rfl
    let S₁ : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix b b (resV (M * Y₁ * M))
    let S₂ : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix b b (resV (M * Y₂ * M))
    have hS₁_unit : IsUnit S₁ := by
      rw [LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
      have hsurj : Function.Surjective (resV (M * Y₁ * M)) := by
        rw [← LinearMap.range_eq_top]; apply Submodule.eq_of_le_of_finrank_eq le_top
        have hmap := Submodule.finrank_map_subtype_eq V (LinearMap.range (resV (M * Y₁ * M)))
        rw [← hmap, hres_eq_range, finrank_top, hV_fin]; exact heq
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let p : Polynomial ℂ := (S₁⁻¹ * S₂).charpoly
    have hp_deg : 0 < p.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg))
    have hdet_char : (Matrix.scalar (Fin r) μ - S₁⁻¹ * S₂).det = 0 := by
      have hev : (Polynomial.evalRingHom μ) p = 0 := Polynomial.IsRoot.def.mp hμ
      dsimp [p, Matrix.charpoly, Matrix.charmatrix] at hev
      change (Polynomial.evalRingHom μ) _ = 0 at hev; rw [RingHom.map_det] at hev
      convert hev using 2; ext i j
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.sub_apply, map_sub, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    have hdet_sub : (S₂ - μ • S₁).det = 0 := by
      have hmul : S₁ * (Matrix.scalar (Fin r) μ - S₁⁻¹ * S₂) = μ • S₁ - S₂ := by
        rw [mul_sub, ← mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_unit), one_mul]
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mul_apply]; ring
      have h0 : (μ • S₁ - S₂).det = 0 := by rw [← hmul, Matrix.det_mul, hdet_char, mul_zero]
      have hneg : S₂ - μ • S₁ = (-1 : ℂ) • (μ • S₁ - S₂) := by ext i j; simp
      rw [hneg, Matrix.det_smul, h0, mul_zero]
    let C := M * Y₂ * M - μ • (M * Y₁ * M)
    have hCW : C ∈ W := Submodule.sub_mem W hC₂W (Submodule.smul_mem W μ hC₁W)
    have hC_ne : C ≠ 0 := fun h0 ↦ hC₂_not_mem (by
      rw [sub_eq_zero.mp h0]; exact Submodule.smul_mem _ μ (Submodule.subset_span rfl))
    refine ⟨C, hCW, ?_, ?_⟩
    · by_contra h0; have hr0 : C.rank = 0 := Nat.eq_zero_of_not_pos h0
      rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hr0
      apply hC_ne; ext i j; exact congr_fun (hr0 _ ⟨j, rfl⟩) i
    · have hC_eq : C = M * (Y₂ - μ • Y₁) * M := by
        dsimp [C]; rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have hresC : resV C = resV (M * Y₂ * M) - μ • resV (M * Y₁ * M) := by
        ext v; have h1 := hresV_apply (Y₂ - μ • Y₁) v; have h2 := hresV_apply Y₂ v
        have h3 := hresV_apply Y₁ v; rw [← hC_eq] at h1
        simp [h1, h2, h3, C, map_sub, map_smul]
      have hnot_unit : ¬ IsUnit (resV C) := by
        rw [← LinearMap.isUnit_toMatrix_iff b, hresC, map_sub, map_smul,
          Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact not_not.mpr hdet_sub
      rw [Module.End.isUnit_iff] at hnot_unit
      have hnot_surj : ¬ Function.Surjective (resV C) := fun hs ↦
        hnot_unit ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
      have hfin_lt : Module.finrank ℂ (LinearMap.range (resV C)) < r := by
        simpa [hV_fin] using Submodule.finrank_lt (LinearMap.range_eq_top.not.mpr hnot_surj)
      have hmap := Submodule.finrank_map_subtype_eq V (LinearMap.range (resV C))
      rw [hC_eq, hres_eq_range, ← hC_eq] at hmap
      change Module.finrank ℂ (LinearMap.range (Matrix.toLin' C)) < r; omega

private lemma vecMulVec_eq_of_rank_eq_one {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.rank = 1) :
    ∃ u v : Fin n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ C = Matrix.vecMulVec u v := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols] at hC
  have hne : Submodule.span ℂ (Set.range C.col) ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hC; omega
  have hex : ∃ j₀ : Fin n, C.col j₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Submodule.span_eq_bot.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ h j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hsp : Submodule.span ℂ ({C.col j₀} : Set _) = Submodule.span ℂ (Set.range C.col) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₀, rfl⟩)))
      (by
        rw [hC]; refine le_antisymm ((finrank_span_le_card _).trans (by simp)) ?_
        by_contra h0
        have h0' : Module.finrank ℂ (Submodule.span ℂ ({C.col j₀} : Set _)) = 0 := by omega
        exact hj₀ (Submodule.span_singleton_eq_bot.mp (Submodule.finrank_eq_zero.mp h0')))
  have hcol : ∀ j : Fin n, ∃ c : ℂ, c • C.col j₀ = C.col j := fun j ↦
    Submodule.mem_span_singleton.mp (hsp ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose v hv using hcol
  refine ⟨C.col j₀, v, hj₀, fun hv0 ↦ hj₀ ?_, ?_⟩
  · simpa [hv0] using (hv j₀).symm
  · ext i j; simpa [Matrix.vecMulVec_apply, Matrix.col_apply, mul_comm] using
      (congr_fun (hv j) i).symm

private lemma mul_vecMulVec_mul_transpose (M N : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    M * Matrix.vecMulVec x y * N.transpose = Matrix.vecMulVec (M.mulVec x) (N.mulVec y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma exists_rank_one_of_genLength_eq_one {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (hl : genLength A = 1) (hA : IsGeneratingSystem A) :
    ∃ u v : Fin n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.vecMulVec u v ∈ wordSpan A 1 := by
  classical
  have htop : wordSpan A 0 ⊔ wordSpan A 1 = ⊤ := by
    have hc := cumulWordSpan_genLength_eq_top hA
    rw [hl, cumulWordSpan_def] at hc
    apply top_unique; rw [← hc]; refine iSup₂_le fun k hk ↦ ?_
    interval_cases k
    · exact le_sup_left
    · exact le_sup_right
  have hfin1 : n ^ 2 - 1 ≤ Module.finrank ℂ (wordSpan A 1) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (wordSpan A 0) (wordSpan A 1)
    rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, ← sq] at hsum
    have h0 : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    omega
  let e₀ : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1
  let E₀₀ := Matrix.vecMulVec e₀ e₀
  let E₀₁ := Matrix.vecMulVec e₀ e₁
  let P : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℂ {E₀₀, E₀₁}
  have hP_fin : Module.finrank ℂ P = 2 := by
    have hP_eq : P = Submodule.span ℂ ({E₀₀} : Set _) ⊔ Submodule.span ℂ ({E₀₁} : Set _) := by
      rw [← Submodule.span_union, Set.singleton_union]
    have hle2 : Module.finrank ℂ P ≤ 2 := by
      have ha : Module.finrank ℂ (Submodule.span ℂ ({E₀₀} : Set _)) ≤ 1 :=
        (finrank_span_le_card ({E₀₀} : Set _)).trans (by simp)
      have hb : Module.finrank ℂ (Submodule.span ℂ ({E₀₁} : Set _)) ≤ 1 :=
        (finrank_span_le_card ({E₀₁} : Set _)).trans (by simp)
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℂ ({E₀₀} : Set _)) (Submodule.span ℂ ({E₀₁} : Set _))
      rw [← hP_eq] at hsup; omega
    refine le_antisymm hle2 ?_
    have hne0 : E₀₀ ≠ 0 := fun h ↦ by
      have := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [E₀₀, e₀, Matrix.vecMulVec_apply] at this
    have hnot : E₀₁ ∉ Submodule.span ℂ ({E₀₀} : Set _) := by
      rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
      have h01 := congr_fun (congr_fun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      simp [E₀₀, E₀₁, e₀, e₁, Matrix.vecMulVec_apply] at h01
    have hlt : Submodule.span ℂ ({E₀₀} : Set _) < P := lt_of_le_of_ne
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)))
      (fun h ↦ hnot (h ▸ Submodule.subset_span (by simp)))
    have h1 : 1 ≤ Module.finrank ℂ (Submodule.span ℂ ({E₀₀} : Set _)) := by
      by_contra h0
      have h0' : Module.finrank ℂ (Submodule.span ℂ ({E₀₀} : Set _)) = 0 := by omega
      exact hne0 (Submodule.span_singleton_eq_bot.mp (Submodule.finrank_eq_zero.mp h0'))
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt; omega
  have hinf_pos : 1 ≤ Module.finrank ℂ (↥(wordSpan A 1 ⊓ P)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (wordSpan A 1) P
    have hsup : Module.finrank ℂ (↥(wordSpan A 1 ⊔ P)) ≤ n ^ 2 := by
      have hle := Submodule.finrank_le (wordSpan A 1 ⊔ P)
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hle
      exact hle
    omega
  have hne_bot : wordSpan A 1 ⊓ P ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hinf_pos; omega
  have hex : ∃ R ∈ wordSpan A 1 ⊓ P, R ≠ 0 := by
    by_contra h0; push Not at h0; exact hne_bot (eq_bot_iff.mpr fun x hx ↦ h0 x hx)
  obtain ⟨R, ⟨hR1, hRP⟩, hR_ne⟩ := hex
  have hP_le : P ≤ Submodule.span ℂ (Set.range (Matrix.vecMulVec e₀)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨e₀, rfl⟩
    · exact Submodule.subset_span ⟨e₁, rfl⟩
  have hex_v : ∃ v : Fin n → ℂ, Matrix.vecMulVec e₀ v = R := by
    have hmem := hP_le hRP
    clear hR1 hR_ne hRP
    induction hmem using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨v, rfl⟩; exact ⟨v, rfl⟩
    | zero => exact ⟨0, by ext i j; simp [Matrix.vecMulVec_apply]⟩
    | add _ _ _ _ iha ihb =>
      rcases iha with ⟨va, rfl⟩; rcases ihb with ⟨vb, rfl⟩
      exact ⟨va + vb, by ext i j; simp [Matrix.vecMulVec_apply, mul_add]⟩
    | smul c _ _ ih =>
      rcases ih with ⟨v, rfl⟩
      exact ⟨c • v, by ext i j; simp [Matrix.vecMulVec_apply]; ring⟩
  obtain ⟨v, rfl⟩ := hex_v
  refine ⟨e₀, v, ?_, fun hv0 ↦ hR_ne ?_, hR1⟩
  · intro he0; have := congr_fun he0 ⟨0, by omega⟩; simp [e₀] at this
  · ext i j; simp [hv0, Matrix.vecMulVec_apply]

private lemma span_eq_top_of_vecMulVec_mem {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hW : ∀ i j : Fin n, Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) ∈ W) : W = ⊤ := by
  classical
  rw [eq_top_iff]; intro M _
  have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n,
      M i j • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia]) (by simp),
      Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb]) (by simp)]
    simp
  rw [hdecomp]
  exact Submodule.sum_mem W fun i _ ↦ Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (hW i j)

private lemma vecMulVec_mulVec (u v w : Fin n → ℂ) :
    (Matrix.vecMulVec u v).mulVec w = (dotProduct v w) • u := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_comm, mul_left_comm,
    Finset.mul_sum]

private lemma exists_mulVec_eq_wordSpan_two {B : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (hB1 : cumulWordSpan B 1 = ⊤)
    (hBfin : n ^ 2 - 1 ≤ Module.finrank ℂ (wordSpan B 1))
    {x : Fin n → ℂ} (hx : x ≠ 0) (z : Fin n → ℂ) :
    ∃ Y ∈ wordSpan B 2, Y.mulVec x = z := by
  classical
  let ev : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun Y ↦ Y.mulVec x
      map_add' := fun Y₁ Y₂ ↦ Matrix.add_mulVec Y₁ Y₂ x
      map_smul' := fun c Y ↦ Matrix.smul_mulVec c Y x }
  have hev_surj : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨p, hp⟩ : ∃ p : Fin n, x p ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    refine ⟨Matrix.vecMulVec ((x p)⁻¹ • y) (Pi.single p 1), ?_⟩
    change (Matrix.vecMulVec ((x p)⁻¹ • y) (Pi.single p 1)).mulVec x = y
    rw [vecMulVec_mulVec]
    have hdot : dotProduct (Pi.single p 1) x = x p := by simp [dotProduct, Pi.single_apply]
    rw [hdot, smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hker_fin : Module.finrank ℂ (LinearMap.ker ev) = n ^ 2 - n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [hev_surj, finrank_top, Module.finrank_matrix, Module.finrank_pi,
      Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h1
    have hle : n ≤ n ^ 2 := by nlinarith
    omega
  let W₁ := (wordSpan B 1).map ev
  have hW₁_fin : n - 1 ≤ Module.finrank ℂ W₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (wordSpan B 1))
    have hmap_k := Submodule.finrank_map_subtype_eq (wordSpan B 1)
      (LinearMap.ker (ev.domRestrict (wordSpan B 1)))
    have hker_le :
        Module.finrank ℂ (LinearMap.ker (ev.domRestrict (wordSpan B 1))) ≤ n ^ 2 - n := by
      rw [← hmap_k, ← hker_fin]
      exact Submodule.finrank_mono (by rintro _ ⟨Y, hY, rfl⟩; exact hY)
    have hr : LinearMap.range (ev.domRestrict (wordSpan B 1)) = W₁ := by ext y; simp [W₁]
    rw [hr] at h1; have hle : n ≤ n ^ 2 := by nlinarith
    omega
  have hW₂_top : ⨆ Y ∈ wordSpan B 1, W₁.map (Matrix.toLin' Y) = ⊤ := by
    by_contra hne
    set S := ⨆ Y ∈ wordSpan B 1, W₁.map (Matrix.toLin' Y)
    have hS_lt : Module.finrank ℂ S ≤ n - 1 := by
      have h1 := Submodule.finrank_lt hne
      rw [Module.finrank_pi, Fintype.card_fin] at h1; omega
    have hW₁_pos : 1 ≤ Module.finrank ℂ W₁ := by omega
    have hW₁_ne : W₁ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW₁_pos; omega
    have hex_w : ∃ w ∈ W₁, w ≠ 0 := by
      by_contra h0; push Not at h0; exact hW₁_ne (eq_bot_iff.mpr fun y hy ↦ h0 y hy)
    obtain ⟨w, hwW₁, hw_ne⟩ := hex_w
    let ev_w : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun Y ↦ Y.mulVec w
        map_add' := fun Y₁ Y₂ ↦ Matrix.add_mulVec Y₁ Y₂ w
        map_smul' := fun c Y ↦ Matrix.smul_mulVec c Y w }
    have hmap_le : (wordSpan B 1).map ev_w ≤ S := by
      rintro _ ⟨Y, hY1, rfl⟩
      exact le_iSup₂ (f := fun Y (_ : Y ∈ wordSpan B 1) ↦ W₁.map (Matrix.toLin' Y)) Y hY1
        ⟨w, hwW₁, rfl⟩
    have hsurj_w : LinearMap.range ev_w = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨p, hp⟩ : ∃ p : Fin n, w p ≠ 0 := by
        by_contra h; push Not at h; exact hw_ne (funext h)
      refine ⟨Matrix.vecMulVec ((w p)⁻¹ • y) (Pi.single p 1), ?_⟩
      change (Matrix.vecMulVec ((w p)⁻¹ • y) (Pi.single p 1)).mulVec w = y
      rw [vecMulVec_mulVec]
      have hdot : dotProduct (Pi.single p 1) w = w p := by simp [dotProduct, Pi.single_apply]
      rw [hdot, smul_smul, mul_inv_cancel₀ hp, one_smul]
    have hker_w_fin : Module.finrank ℂ (LinearMap.ker ev_w) = n ^ 2 - n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev_w
      rw [hsurj_w, finrank_top, Module.finrank_matrix, Module.finrank_pi,
        Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h1
      have hle : n ≤ n ^ 2 := by nlinarith
      omega
    have h1_rk := LinearMap.finrank_range_add_finrank_ker (ev_w.domRestrict (wordSpan B 1))
    have hr_eq_w : LinearMap.range (ev_w.domRestrict (wordSpan B 1)) = (wordSpan B 1).map ev_w := by
      ext y; simp
    rw [hr_eq_w] at h1_rk
    have hmap_kw := Submodule.finrank_map_subtype_eq (wordSpan B 1)
      (LinearMap.ker (ev_w.domRestrict (wordSpan B 1)))
    have hker_int_le : Module.finrank ℂ (LinearMap.ker (ev_w.domRestrict (wordSpan B 1))) ≤
        Module.finrank ℂ (LinearMap.ker ev_w) := by
      rw [← hmap_kw]
      exact Submodule.finrank_mono (by rintro _ ⟨Y, hY, rfl⟩; exact hY)
    have hr_le : Module.finrank ℂ ((wordSpan B 1).map ev_w) ≤ n - 1 :=
      (Submodule.finrank_mono hmap_le).trans hS_lt
    have hle_n2 : n ≤ n ^ 2 := by nlinarith
    have hker_eq : LinearMap.ker ev_w ≤ wordSpan B 1 := by
      have hsub : wordSpan B 1 ⊓ LinearMap.ker ev_w = LinearMap.ker ev_w := by
        apply Submodule.eq_of_le_of_finrank_eq inf_le_right
        have hmap_ker : Module.finrank ℂ (↥(wordSpan B 1 ⊓ LinearMap.ker ev_w)) =
            Module.finrank ℂ (LinearMap.ker (ev_w.domRestrict (wordSpan B 1))) := by
          refine LinearEquiv.finrank_eq
            { toFun := fun Y ↦ ⟨⟨Y.1, Y.2.1⟩, Y.2.2⟩
              invFun := fun Y ↦ ⟨Y.1.1, Y.1.2, Y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
        omega
      exact hsub ▸ inf_le_left
    have hS_eq : (wordSpan B 1).map ev_w = S := by
      apply Submodule.eq_of_le_of_finrank_eq hmap_le
      have hfin_ge : n - 1 ≤ Module.finrank ℂ ((wordSpan B 1).map ev_w) := by omega
      have hfin_le_S : Module.finrank ℂ ((wordSpan B 1).map ev_w) ≤ Module.finrank ℂ S :=
        Submodule.finrank_mono hmap_le
      omega
    have hw_not_mem_S : w ∉ S := by
      intro hwS
      have htop_ev : LinearMap.range ev_w ≤ S := by
        rintro _ ⟨Y, rfl⟩
        have h1Y : Y ∈ wordSpan B 0 ⊔ wordSpan B 1 := by
          have hle : cumulWordSpan B 1 ≤ wordSpan B 0 ⊔ wordSpan B 1 := by
            rw [cumulWordSpan_def]; refine iSup₂_le fun k hk ↦ ?_; interval_cases k
            · exact le_sup_left
            · exact le_sup_right
          exact hle (hB1 ▸ Submodule.mem_top)
        rw [Submodule.mem_sup] at h1Y
        rcases h1Y with ⟨Y₀, hY₀, Y₁, hY₁, rfl⟩
        rw [wordSpan_zero, Submodule.mem_span_singleton] at hY₀
        rcases hY₀ with ⟨c, rfl⟩
        have hY₁S : ev_w Y₁ ∈ S := hS_eq ▸ ⟨Y₁, hY₁, rfl⟩
        simpa [ev_w, Matrix.add_mulVec, Matrix.smul_mulVec] using
          Submodule.add_mem S (Submodule.smul_mem S c hwS) hY₁S
      exact hne (top_unique (hsurj_w ▸ htop_ev))
    have hx_not_span : x ∉ Submodule.span ℂ ({w} : Set _) := by
      rw [Submodule.mem_span_singleton]; rintro ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun hc0 ↦ hx (by simp [hc0])
      have hW₁_eq_S : W₁ = S := by
        ext y; simp only [W₁, Submodule.mem_map]; constructor
        · rintro ⟨Y, hY, rfl⟩
          have hYw : Y.mulVec w ∈ S := hmap_le ⟨Y, hY, rfl⟩
          have heq_mul : Y.mulVec (c • w) = c • (Y.mulVec w) := by
            ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
          change Y.mulVec (c • w) ∈ S
          rw [heq_mul]; exact Submodule.smul_mem S c hYw
        · intro hy
          have hcy : c⁻¹ • y ∈ S := Submodule.smul_mem S c⁻¹ hy
          rw [← hS_eq] at hcy
          rcases hcy with ⟨Y, hY, hYeq⟩
          refine ⟨Y, hY, ?_⟩
          have hYeq' : Y.mulVec w = c⁻¹ • y := hYeq
          have hgoal : Y.mulVec (c • w) = c • Y.mulVec w := by
            ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
          change Y.mulVec (c • w) = y
          rw [hgoal, hYeq', smul_inv_smul₀ hc0]
      exact hw_not_mem_S (hW₁_eq_S ▸ hwW₁)
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨p, hp⟩ : ∃ p : Fin n, w p ≠ 0 := by
        by_contra h; push Not at h; exact hw_ne (funext h)
      let x' := x - (x p * (w p)⁻¹) • w
      have hx'_ne : x' ≠ 0 := fun h0 ↦ hx_not_span (Submodule.mem_span_singleton.mpr
        ⟨x p * (w p)⁻¹, (eq_of_sub_eq_zero h0).symm⟩)
      obtain ⟨q, hq⟩ : ∃ q : Fin n, x' q ≠ 0 := by
        by_contra h; push Not at h; exact hx'_ne (funext h)
      let φ : Fin n → ℂ := Pi.single q 1 - ((w q) * (w p)⁻¹) • Pi.single p 1
      have hφw : dotProduct φ w = 0 := by
        simp [φ, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hp]
      have hφx : dotProduct φ x = x' q := by
        have hxw : dotProduct φ x' = dotProduct φ x - (x p * (w p)⁻¹) * dotProduct φ w := by
          dsimp [x']; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [hφw, mul_zero, sub_zero] at hxw
        rw [← hxw]
        have hx'p : x' p = 0 := by simp [x', inv_mul_cancel_right₀ hp]
        simp [φ, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hx'p]
      by_cases hW₁_top : W₁ = ⊤
      · let Y₀ := Matrix.vecMulVec ((x' q)⁻¹ • y) φ
        have hY₀_ker : Y₀ ∈ LinearMap.ker ev_w := by
          change Y₀.mulVec w = 0; rw [vecMulVec_mulVec, hφw, zero_smul]
        have hxW₁ : x ∈ W₁ := hW₁_top ▸ Submodule.mem_top
        have hy_map : Matrix.toLin' Y₀ x ∈ W₁.map (Matrix.toLin' Y₀) := ⟨x, hxW₁, rfl⟩
        have hy_eq : Matrix.toLin' Y₀ x = y := by
          change Y₀.mulVec x = y
          rw [vecMulVec_mulVec, hφx, smul_smul, mul_inv_cancel₀ hq, one_smul]
        rw [← hy_eq]
        exact le_iSup₂ (f := fun Y (_ : Y ∈ wordSpan B 1) ↦ W₁.map (Matrix.toLin' Y))
          Y₀ (hker_eq hY₀_ker) hy_map
      · have hW₁_lt : Module.finrank ℂ W₁ ≤ n - 1 := by
          have h1 := Submodule.finrank_lt hW₁_top
          rw [Module.finrank_pi, Fintype.card_fin] at h1; omega
        have hker_ev_eq : LinearMap.ker ev ≤ wordSpan B 1 := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (wordSpan B 1))
          have hmap_k := Submodule.finrank_map_subtype_eq (wordSpan B 1)
            (LinearMap.ker (ev.domRestrict (wordSpan B 1)))
          have hker_le : Module.finrank ℂ (LinearMap.ker (ev.domRestrict (wordSpan B 1))) ≤
              Module.finrank ℂ (LinearMap.ker ev) := by
            rw [← hmap_k]
            exact Submodule.finrank_mono (by rintro _ ⟨Y, hY, rfl⟩; exact hY)
          have hr : LinearMap.range (ev.domRestrict (wordSpan B 1)) = W₁ := by ext u; simp [W₁]
          rw [hr] at h1
          have hsub : wordSpan B 1 ⊓ LinearMap.ker ev = LinearMap.ker ev := by
            apply Submodule.eq_of_le_of_finrank_eq inf_le_right
            have hmap_ker : Module.finrank ℂ (↥(wordSpan B 1 ⊓ LinearMap.ker ev)) =
                Module.finrank ℂ (LinearMap.ker (ev.domRestrict (wordSpan B 1))) := by
              refine LinearEquiv.finrank_eq
                { toFun := fun Y ↦ ⟨⟨Y.1, Y.2.1⟩, Y.2.2⟩
                  invFun := fun Y ↦ ⟨Y.1.1, Y.1.2, Y.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl }
            omega
          exact hsub ▸ inf_le_left
        let Z₁ := Matrix.vecMulVec (((w p)⁻¹ * x p * (x' q)⁻¹) • y) φ
        let Y₁ := Matrix.vecMulVec ((w p)⁻¹ • y) (Pi.single p 1)
        let Z₂ := Y₁ - Z₁
        have hZ₁_mem : Z₁ ∈ wordSpan B 1 := hker_eq (by
          change Z₁.mulVec w = 0; rw [vecMulVec_mulVec, hφw, zero_smul])
        have hZ₂_mem : Z₂ ∈ wordSpan B 1 := hker_ev_eq (by
          change (Y₁ - Z₁).mulVec x = 0
          rw [Matrix.sub_mulVec, sub_eq_zero, vecMulVec_mulVec, vecMulVec_mulVec, hφx]
          have hdot : dotProduct (Pi.single p 1) x = x p := by simp [dotProduct, Pi.single_apply]
          rw [hdot, smul_smul, smul_smul]
          congr 1; field_simp [hq])
        have hsum_mem : Z₁ + Z₂ ∈ wordSpan B 1 := Submodule.add_mem _ hZ₁_mem hZ₂_mem
        have hy_map : Matrix.toLin' (Z₁ + Z₂) w ∈ W₁.map (Matrix.toLin' (Z₁ + Z₂)) :=
          ⟨w, hwW₁, rfl⟩
        have hy_eq : Matrix.toLin' (Z₁ + Z₂) w = y := by
          change (Z₁ + (Y₁ - Z₁)).mulVec w = y
          rw [add_sub_cancel, vecMulVec_mulVec]
          have hdot : dotProduct (Pi.single p 1) w = w p := by simp [dotProduct, Pi.single_apply]
          rw [hdot, smul_smul, mul_inv_cancel₀ hp, one_smul]
        rw [← hy_eq]
        exact le_iSup₂ (f := fun Y (_ : Y ∈ wordSpan B 1) ↦ W₁.map (Matrix.toLin' Y))
          (Z₁ + Z₂) hsum_mem hy_map
    exact hne hS_top
  have hz : z ∈ ⨆ Y ∈ wordSpan B 1, W₁.map (Matrix.toLin' Y) := hW₂_top ▸ Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem Y z₁ hz₁ =>
    induction hz₁ using Submodule.iSup_induction' with
    | mem hY z₂ hz₂ =>
      rcases hz₂ with ⟨_, ⟨Y₁, hY₁, rfl⟩, rfl⟩
      refine ⟨Y * Y₁, ?_, ?_⟩
      · simpa using wordSpan_mul_wordSpan_le hY hY₁
      · simp [ev, Matrix.mulVec_mulVec]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add _ _ _ _ iha ihb =>
      rcases iha with ⟨Ya, hYa, rfl⟩; rcases ihb with ⟨Yb, hYb, rfl⟩
      exact ⟨Ya + Yb, Submodule.add_mem _ hYa hYb, by simp [Matrix.add_mulVec]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ iha ihb =>
    rcases iha with ⟨Ya, hYa, rfl⟩; rcases ihb with ⟨Yb, hYb, rfl⟩
    exact ⟨Ya + Yb, Submodule.add_mem _ hYa hYb, by simp [Matrix.add_mulVec]⟩

private lemma wordSpan_eq_top_of_genLength_eq_one {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (hl : genLength A = 1) (hA : IsGeneratingSystem A) :
    wordSpan A 5 = ⊤ := by
  classical
  obtain ⟨u, v, hu, hv, huv⟩ := exists_rank_one_of_genLength_eq_one hn hl hA
  have hcumul1 : cumulWordSpan A 1 = ⊤ := by
    have hc := cumulWordSpan_genLength_eq_top hA; rwa [hl] at hc
  have hfin1 : n ^ 2 - 1 ≤ Module.finrank ℂ (wordSpan A 1) := by
    have htop : wordSpan A 0 ⊔ wordSpan A 1 = ⊤ := by
      apply top_unique; rw [← hcumul1, cumulWordSpan_def]; refine iSup₂_le fun k hk ↦ ?_
      interval_cases k
      · exact le_sup_left
      · exact le_sup_right
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (wordSpan A 0) (wordSpan A 1)
    rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, ← sq] at hsum
    have h0 : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    omega
  let A_T : Fin g → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (A k).transpose
  let trEquiv := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ
  have hword1_T : wordSpan A_T 1 = (wordSpan A 1).map trEquiv.toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨w, rfl⟩
      refine ⟨wordProd A w, wordProd_mem_wordSpan A w, ?_⟩
      simp [A_T, trEquiv, wordProd_succ, wordProd_zero]
    · rintro _ ⟨Y, hY, rfl⟩; induction hY using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨w, rfl⟩
        exact Submodule.subset_span ⟨w, by simp [A_T, trEquiv, wordProd_succ, wordProd_zero]⟩
      | zero => simp
      | add _ _ _ _ iha ihb => simpa [map_add] using Submodule.add_mem _ iha ihb
      | smul c _ _ ih => simpa [map_smul] using Submodule.smul_mem _ c ih
  have hcumul1_T : cumulWordSpan A_T 1 = ⊤ := by
    have hsup1 : cumulWordSpan A 1 ≤ wordSpan A 0 ⊔ wordSpan A 1 := by
      rw [cumulWordSpan_def]; refine iSup₂_le fun k hk ↦ ?_; interval_cases k
      · exact le_sup_left
      · exact le_sup_right
    rw [eq_top_iff]; intro M _
    have hM : M.transpose ∈ wordSpan A 0 ⊔ wordSpan A 1 := hsup1 (hcumul1 ▸ Submodule.mem_top)
    rw [Submodule.mem_sup] at hM
    rcases hM with ⟨Y₀, hY₀, Y₁, hY₁, hsum⟩
    rw [wordSpan_zero, Submodule.mem_span_singleton] at hY₀
    rcases hY₀ with ⟨c, rfl⟩
    have hM_eq : M = c • 1 + Y₁.transpose := by
      have := congr_arg Matrix.transpose hsum; simpa [add_comm] using this.symm
    rw [hM_eq]
    have hYT : Y₁.transpose ∈ wordSpan A_T 1 := hword1_T ▸ ⟨Y₁, hY₁, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ c (one_mem_cumulWordSpan A_T 1))
      (wordSpan_le_cumulWordSpan A_T le_rfl hYT)
  have hfin1_T : n ^ 2 - 1 ≤ Module.finrank ℂ (wordSpan A_T 1) := by
    rw [hword1_T, LinearEquiv.finrank_map_eq]; exact hfin1
  refine span_eq_top_of_vecMulVec_mem fun i j ↦ ?_
  obtain ⟨Y₁, hY₁, hY₁u⟩ := exists_mulVec_eq_wordSpan_two hn hcumul1 hfin1 hu (Pi.single i 1)
  obtain ⟨Y₂, hY₂, hY₂v⟩ :=
    exists_mulVec_eq_wordSpan_two hn hcumul1_T hfin1_T hv (Pi.single j 1)
  have hY₂t : Y₂.transpose ∈ wordSpan A 2 := by
    clear hY₂v
    induction hY₂ using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨w, rfl⟩
      have heq : (wordProd A_T w).transpose = wordProd A ![w 1, w 0] := by
        simp [A_T, wordProd_succ, wordProd_zero, Matrix.transpose_mul]
      rw [heq]; exact wordProd_mem_wordSpan A ![w 1, w 0]
    | zero => simp
    | add _ _ _ _ iha ihb => simpa [Matrix.transpose_add] using Submodule.add_mem _ iha ihb
    | smul c _ _ ih => simpa [Matrix.transpose_smul] using Submodule.smul_mem _ c ih
  have hprod : Y₁ * Matrix.vecMulVec u v * Y₂.transpose ∈ wordSpan A 5 := by
    have h1 := wordSpan_mul_wordSpan_le hY₁ huv
    have h2 := wordSpan_mul_wordSpan_le h1 hY₂t
    exact (show 2 + 1 + 2 = 5 from rfl) ▸ h2
  have heq : Y₁ * Matrix.vecMulVec u v * Y₂.transpose =
      Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    rw [mul_vecMulVec_mul_transpose, hY₁u, hY₂v]
  exact heq ▸ hprod

/-- When `genLength A = 1`, any generating system `A` is a Wie-generating system with
`wieLength A ≤ 5` and `wieLength A ≤ (n ^ 2 + n) * genLength A`. -/
theorem wieLength_le_of_genLength_eq_one {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hl : genLength A = 1) (hA : IsGeneratingSystem A) :
    IsWieGeneratingSystem A ∧ wieLength A ≤ (n ^ 2 + n) * genLength A := by
  by_cases hn : 2 ≤ n
  · have htop : wordSpan A 5 = ⊤ := wordSpan_eq_top_of_genLength_eq_one hn hl hA
    refine ⟨⟨5, htop⟩, ?_⟩
    have hle : wieLength A ≤ 5 := wieLength_le_of_wordSpan_eq_top htop
    have h6 : 6 ≤ n ^ 2 + n := by nlinarith
    rw [hl]; omega
  · have htop : wordSpan A 0 = ⊤ := by
      rw [eq_top_iff]; intro X _
      match n with
      | 0 =>
        have hX0 : X = 0 := by ext i; exact i.elim0
        rw [hX0]; exact Submodule.zero_mem _
      | 1 =>
        have hX1 : X = (X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
        rw [hX1, wordSpan_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
      | n + 2 => omega
    refine ⟨⟨0, htop⟩, ?_⟩
    have hle : wieLength A ≤ 0 := wieLength_le_of_wordSpan_eq_top htop
    omega

end Comparison

end Papers.arxiv_2301_08241
