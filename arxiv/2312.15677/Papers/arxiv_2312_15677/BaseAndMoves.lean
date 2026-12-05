module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalçın Can Kılıç, "A New Series for
   Rogers-Ramanujan-Gordon Identities when k = 3", arXiv:2312.15677,
   https://arxiv.org/abs/2312.15677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15677.Defs

/-!
# Base Partitions, Reduced Coordinates, and Lemma 3.2 (`\label{lem:shape}`)

This module formalizes:
1. The base partitions $\beta_{3, 3}(m, n)$, $\beta_{3, 1}(m, n)$, and $\beta_{3, 2}(m, n)$
   (`arxiv.tex:382, 455, 462`).
2. The reduced pair and singleton coordinates $(\tilde{b}, \tilde{c})$ for $a \in \{1, 3\}$ and
   dual reduced coordinates $(\hat{b}, \hat{c})$ for $a = 2$, together with exact weight
   conservation (`weightOfPairSingleton_red3`, `weightOfPairSingleton_red2`).
3. **Lemma 3.2** (`\label{lem:shape}`, `arxiv.tex:380-401`) and its $a = 1, 2$ counterparts
   (Remarks 3.3 and 3.4(1)): the base partition is the unique minimum-weight $rrg_{3, a}$
   partition with $m$ pairs and $n$ singletons.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Base Partitions for $a = 3$, $a = 1$, and $a = 2$ -/

/-- The $m$ pairs $\{1, 3, \dots, 2m - 1\}$ of the base partition $\beta_{3, 3}(m, n)$
(`arxiv.tex:382`). -/
def basePairs3 (m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun i ↦ 2 * i + 1

/-- Definitional formula for `basePairs3`. -/
theorem basePairs3_def (m : ℕ) :
    basePairs3 m = (Finset.range m).image fun i ↦ 2 * i + 1 := by
  rfl

/-- The $n$ singletons $\{2m + 1, 2m + 2, \dots, 2m + n\}$ of the base partition
$\beta_{3, 3}(m, n)$ (`arxiv.tex:382`). -/
def baseSingletons3 (m n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun j ↦ 2 * m + 1 + j

/-- Definitional formula for `baseSingletons3`. -/
theorem baseSingletons3_def (m n : ℕ) :
    baseSingletons3 m n = (Finset.range n).image fun j ↦ 2 * m + 1 + j := by
  rfl

/-- The $m$ pairs $\{2, 4, \dots, 2m\}$ of the base partition $\beta_{3, 1}(m, n)$
(`arxiv.tex:455`). -/
def basePairs1 (m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun i ↦ 2 * i + 2

/-- Definitional formula for `basePairs1`. -/
theorem basePairs1_def (m : ℕ) :
    basePairs1 m = (Finset.range m).image fun i ↦ 2 * i + 2 := by
  rfl

/-- The $n$ singletons $\{2m + 2, 2m + 3, \dots, 2m + n + 1\}$ of the base partition
$\beta_{3, 1}(m, n)$ (`arxiv.tex:455`). -/
def baseSingletons1 (m n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun j ↦ 2 * m + 2 + j

/-- Definitional formula for `baseSingletons1`. -/
theorem baseSingletons1_def (m n : ℕ) :
    baseSingletons1 m n = (Finset.range n).image fun j ↦ 2 * m + 2 + j := by
  rfl

/-- The $m$ pairs $\{n + 2, n + 4, \dots, n + 2m\}$ of the base partition $\beta_{3, 2}(m, n)$
(`arxiv.tex:462`). -/
def basePairs2 (m n : ℕ) : Finset ℕ :=
  (Finset.range m).image fun i ↦ n + 2 * i + 2

/-- Definitional formula for `basePairs2`. -/
theorem basePairs2_def (m n : ℕ) :
    basePairs2 m n = (Finset.range m).image fun i ↦ n + 2 * i + 2 := by
  rfl

/-- The $n$ singletons $\{1, 2, \dots, n\}$ of the base partition $\beta_{3, 2}(m, n)$
(`arxiv.tex:462`). -/
def baseSingletons2 (n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun j ↦ j + 1

/-- Definitional formula for `baseSingletons2`. -/
theorem baseSingletons2_def (n : ℕ) :
    baseSingletons2 n = (Finset.range n).image fun j ↦ j + 1 := by
  rfl

@[simp] theorem card_basePairs3 (m : ℕ) : (basePairs3 m).card = m := by
  rw [basePairs3_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

@[simp] theorem card_baseSingletons3 (m n : ℕ) : (baseSingletons3 m n).card = n := by
  rw [baseSingletons3_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
    Finset.card_range]

@[simp] theorem card_basePairs1 (m : ℕ) : (basePairs1 m).card = m := by
  rw [basePairs1_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

@[simp] theorem card_baseSingletons1 (m n : ℕ) : (baseSingletons1 m n).card = n := by
  rw [baseSingletons1_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
    Finset.card_range]

@[simp] theorem card_basePairs2 (m n : ℕ) : (basePairs2 m n).card = m := by
  rw [basePairs2_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

@[simp] theorem card_baseSingletons2 (n : ℕ) : (baseSingletons2 n).card = n := by
  rw [baseSingletons2_def, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
    Finset.card_range]

private lemma sum_range_add_one (n : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1)) = Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show Nat.choose (n + 1 + 1) 2 =
      Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 from Nat.choose_succ_succ (n + 1) 1,
      Nat.choose_one_right]
    ring

@[simp] theorem sum_basePairs3 (m : ℕ) : (∑ b ∈ basePairs3 m, b) = m ^ 2 := by
  rw [basePairs3_def, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

@[simp] theorem sum_baseSingletons3 (m n : ℕ) :
    (∑ c ∈ baseSingletons3 m n, c) = 2 * m * n + Nat.choose (n + 1) 2 := by
  rw [baseSingletons3_def, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsplit : (∑ j ∈ Finset.range n, (2 * m + 1 + j)) =
      (∑ _j ∈ Finset.range n, 2 * m) + ∑ j ∈ Finset.range n, (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by omega
  rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm n (2 * m),
    sum_range_add_one]

@[simp] theorem weightOfPairSingleton_base3 (m n : ℕ) :
    weightOfPairSingleton (basePairs3 m) (baseSingletons3 m n) = baseWeight3 m n := by
  rw [weightOfPairSingleton_def, sum_basePairs3, sum_baseSingletons3, baseWeight3_eq]
  ring

@[simp] theorem sum_basePairs1 (m : ℕ) : (∑ b ∈ basePairs1 m, b) = m * (m + 1) := by
  rw [basePairs1_def, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

@[simp] theorem sum_baseSingletons1 (m n : ℕ) :
    (∑ c ∈ baseSingletons1 m n, c) = 2 * m * n + Nat.choose (n + 1) 2 + n := by
  rw [baseSingletons1_def, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsplit : (∑ j ∈ Finset.range n, (2 * m + 2 + j)) =
      (∑ _j ∈ Finset.range n, (2 * m + 1)) + ∑ j ∈ Finset.range n, (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by omega
  rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, sum_range_add_one]
  ring

@[simp] theorem weightOfPairSingleton_base1 (m n : ℕ) :
    weightOfPairSingleton (basePairs1 m) (baseSingletons1 m n) = baseWeight1 m n := by
  rw [weightOfPairSingleton_def, sum_basePairs1, sum_baseSingletons1,
    baseWeight1_eq_baseWeight3_add, baseWeight3_eq]
  ring

@[simp] theorem sum_basePairs2 (m n : ℕ) :
    (∑ b ∈ basePairs2 m n, b) = m * n + m * (m + 1) := by
  rw [basePairs2_def, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

@[simp] theorem sum_baseSingletons2 (n : ℕ) :
    (∑ c ∈ baseSingletons2 n, c) = Nat.choose (n + 1) 2 := by
  rw [baseSingletons2_def, Finset.sum_image (fun a _ b _ h ↦ by omega), sum_range_add_one]

@[simp] theorem weightOfPairSingleton_base2 (m n : ℕ) :
    weightOfPairSingleton (basePairs2 m n) (baseSingletons2 n) = baseWeight2 m n := by
  rw [weightOfPairSingleton_def, sum_basePairs2, sum_baseSingletons2, baseWeight2_eq]
  ring

/-- The base configuration `(basePairs3 m, baseSingletons3 m n)` satisfies
`IsValidPairSingleton 3`. -/
theorem isValidPairSingleton_base3 (m n : ℕ) :
    IsValidPairSingleton 3 (basePairs3 m) (baseSingletons3 m n) := by
  rw [isValidPairSingleton_iff, basePairs3_def, baseSingletons3_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; omega
  · intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; omega
  · intro b₁ hb₁ b₂ hb₂ hlt
    rcases Finset.mem_image.mp hb₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨i₂, _, rfl⟩
    omega
  · intro b hb c hc
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    rw [Finset.mem_range] at hi
    left; omega
  · by_cases h1 : 1 ∈ (Finset.range m).image (fun i ↦ 2 * i + 1)
    · have h1S : 1 ∉ (Finset.range n).image (fun j ↦ 2 * m + 1 + j) := by
        rcases Finset.mem_image.mp h1 with ⟨i, hi, _⟩
        rw [Finset.mem_range] at hi
        intro hS; rcases Finset.mem_image.mp hS with ⟨j, _, hj⟩; omega
      simp [h1, h1S]
    · split_ifs <;> omega

/-- The base configuration `(basePairs1 m, baseSingletons1 m n)` satisfies
`IsValidPairSingleton 1`. -/
theorem isValidPairSingleton_base1 (m n : ℕ) :
    IsValidPairSingleton 1 (basePairs1 m) (baseSingletons1 m n) := by
  rw [isValidPairSingleton_iff, basePairs1_def, baseSingletons1_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; omega
  · intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; omega
  · intro b₁ hb₁ b₂ hb₂ hlt
    rcases Finset.mem_image.mp hb₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨i₂, _, rfl⟩
    omega
  · intro b hb c hc
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    rw [Finset.mem_range] at hi
    left; omega
  · have h1P : 1 ∉ (Finset.range m).image (fun i ↦ 2 * i + 2) := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; omega
    have h1S : 1 ∉ (Finset.range n).image (fun j ↦ 2 * m + 2 + j) := by
      intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; omega
    simp [h1P, h1S]

/-- The base configuration `(basePairs2 m n, baseSingletons2 n)` satisfies
`IsValidPairSingleton 2`. -/
theorem isValidPairSingleton_base2 (m n : ℕ) :
    IsValidPairSingleton 2 (basePairs2 m n) (baseSingletons2 n) := by
  rw [isValidPairSingleton_iff, basePairs2_def, baseSingletons2_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; omega
  · intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; omega
  · intro b₁ hb₁ b₂ hb₂ hlt
    rcases Finset.mem_image.mp hb₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨i₂, _, rfl⟩
    omega
  · intro b hb c hc
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    right; omega
  · have h1P : 1 ∉ (Finset.range m).image (fun i ↦ n + 2 * i + 2) := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; omega
    simp only [h1P, ↓reduceIte, zero_add]
    split_ifs <;> omega

/-- The base partition $\beta_{3, 3}(m, n)$ with $m$ pairs and $n$ singletons (`arxiv.tex:382`). -/
def basePartition3 (m n : ℕ) : Nat.Partition (baseWeight3 m n) :=
  partitionOfPairSingleton (basePairs3 m) (baseSingletons3 m n)
    (isValidPairSingleton_base3 m n) (weightOfPairSingleton_base3 m n)

/-- The base partition $\beta_{3, 1}(m, n)$ with $m$ pairs and $n$ singletons (`arxiv.tex:455`). -/
def basePartition1 (m n : ℕ) : Nat.Partition (baseWeight1 m n) :=
  partitionOfPairSingleton (basePairs1 m) (baseSingletons1 m n)
    (isValidPairSingleton_base1 m n) (weightOfPairSingleton_base1 m n)

/-- The base partition $\beta_{3, 2}(m, n)$ with $m$ pairs and $n$ singletons (`arxiv.tex:462`). -/
def basePartition2 (m n : ℕ) : Nat.Partition (baseWeight2 m n) :=
  partitionOfPairSingleton (basePairs2 m n) (baseSingletons2 n)
    (isValidPairSingleton_base2 m n) (weightOfPairSingleton_base2 m n)

theorem isGordonB_basePartition3 (m n : ℕ) :
    Nat.Partition.IsGordonB 3 3 (basePartition3 m n) ∧
      pairParts (basePartition3 m n) = basePairs3 m ∧
      singletonParts (basePartition3 m n) = baseSingletons3 m n :=
  isGordonB_partitionOfPairSingleton (basePairs3 m) (baseSingletons3 m n)
    (isValidPairSingleton_base3 m n) (weightOfPairSingleton_base3 m n)

theorem isGordonB_basePartition1 (m n : ℕ) :
    Nat.Partition.IsGordonB 3 1 (basePartition1 m n) ∧
      pairParts (basePartition1 m n) = basePairs1 m ∧
      singletonParts (basePartition1 m n) = baseSingletons1 m n :=
  isGordonB_partitionOfPairSingleton (basePairs1 m) (baseSingletons1 m n)
    (isValidPairSingleton_base1 m n) (weightOfPairSingleton_base1 m n)

theorem isGordonB_basePartition2 (m n : ℕ) :
    Nat.Partition.IsGordonB 3 2 (basePartition2 m n) ∧
      pairParts (basePartition2 m n) = basePairs2 m n ∧
      singletonParts (basePartition2 m n) = baseSingletons2 n :=
  isGordonB_partitionOfPairSingleton (basePairs2 m n) (baseSingletons2 n)
    (isValidPairSingleton_base2 m n) (weightOfPairSingleton_base2 m n)

/-! ### Part 2: Reduced Coordinates for $a \in \{1, 3\}$ and Dual Coordinates for $a = 2$ -/

/-- Any finite set $B$ of natural numbers with pairwise gap $\ge 2$ satisfies
`2 * (B.card - 1) + B.min' hB ≤ B.max' hB`. -/
theorem le_sub_min_of_gap_two {B : Finset ℕ}
    (hgap : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 2 ≤ y) :
    ∀ hB : B.Nonempty, 2 * (B.card - 1) + B.min' hB ≤ B.max' hB := by
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hB
    by_cases hcard : B.card ≤ 1
    · have := Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB)
      omega
    · set m := B.max' hB
      have hm : m ∈ B := Finset.max'_mem B hB
      set B' := B.erase m
      have hcard' : B'.card = B.card - 1 := Finset.card_erase_of_mem hm
      have hB' : B'.Nonempty := Finset.card_pos.mp (by omega)
      have hgap' : ∀ x ∈ B', ∀ y ∈ B', x < y → x + 2 ≤ y := fun x hx y hy ↦
        hgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have hih := ih B' (Finset.erase_ssubset hm) hgap' hB'
      have hmin : B.min' hB ≤ B'.min' hB' :=
        Finset.min'_le B _ (Finset.mem_of_mem_erase (Finset.min'_mem B' hB'))
      have hmax' : B'.max' hB' + 2 ≤ m := by
        have hmem : B'.max' hB' ∈ B := Finset.mem_of_mem_erase (Finset.max'_mem B' hB')
        have hne : B'.max' hB' ≠ m := Finset.ne_of_mem_erase (Finset.max'_mem B' hB')
        have hle : B'.max' hB' ≤ m := Finset.le_max' B _ hmem
        exact hgap _ hmem m hm (by omega)
      rw [hcard'] at hih
      omega

/-- Reduced pair coordinate $\tilde{b} := b - \#\{c \in S \mid c < b\}$ (for $a \in \{1, 3\}$). -/
def redPair3 (S : Finset ℕ) (b : ℕ) : ℕ :=
  b - (S.filter (· < b)).card

/-- Definitional formula for `redPair3`. -/
theorem redPair3_def (S : Finset ℕ) (b : ℕ) :
    redPair3 S b = b - (S.filter (· < b)).card := by
  rfl

/-- Reduced singleton coordinate $\tilde{c} := c + 2 \cdot \#\{b \in P \mid b > c\}$
(for $a \in \{1, 3\}$). -/
def redSingleton3 (P : Finset ℕ) (c : ℕ) : ℕ :=
  c + 2 * (P.filter (c < ·)).card

/-- Definitional formula for `redSingleton3`. -/
theorem redSingleton3_def (P : Finset ℕ) (c : ℕ) :
    redSingleton3 P c = c + 2 * (P.filter (c < ·)).card := by
  rfl

/-- Finset $\tilde{P}$ of reduced pair coordinates of $(P, S)$ (for $a \in \{1, 3\}$). -/
def redPairSet3 (P S : Finset ℕ) : Finset ℕ :=
  P.image (redPair3 S)

/-- Definitional formula for `redPairSet3`. -/
theorem redPairSet3_def (P S : Finset ℕ) :
    redPairSet3 P S = P.image (redPair3 S) := by
  rfl

/-- Finset $\tilde{S}$ of reduced singleton coordinates of $(P, S)$ (for $a \in \{1, 3\}$). -/
def redSingletonSet3 (P S : Finset ℕ) : Finset ℕ :=
  S.image (redSingleton3 P)

/-- Definitional formula for `redSingletonSet3`. -/
theorem redSingletonSet3_def (P S : Finset ℕ) :
    redSingletonSet3 P S = S.image (redSingleton3 P) := by
  rfl

/-- Dual reduced pair coordinate $\hat{b} := b + \#\{c \in S \mid c > b\}$ (for $a = 2$). -/
def redPair2 (S : Finset ℕ) (b : ℕ) : ℕ :=
  b + (S.filter (b < ·)).card

/-- Definitional formula for `redPair2`. -/
theorem redPair2_def (S : Finset ℕ) (b : ℕ) :
    redPair2 S b = b + (S.filter (b < ·)).card := by
  rfl

/-- Dual reduced singleton coordinate $\hat{c} := c - 2 \cdot \#\{b \in P \mid b < c\}$
(for $a = 2$). -/
def redSingleton2 (P : Finset ℕ) (c : ℕ) : ℕ :=
  c - 2 * (P.filter (· < c)).card

/-- Definitional formula for `redSingleton2`. -/
theorem redSingleton2_def (P : Finset ℕ) (c : ℕ) :
    redSingleton2 P c = c - 2 * (P.filter (· < c)).card := by
  rfl

/-- Finset $\hat{P}$ of dual reduced pair coordinates of $(P, S)$ (for $a = 2$). -/
def redPairSet2 (P S : Finset ℕ) : Finset ℕ :=
  P.image (redPair2 S)

/-- Definitional formula for `redPairSet2`. -/
theorem redPairSet2_def (P S : Finset ℕ) :
    redPairSet2 P S = P.image (redPair2 S) := by
  rfl

/-- Finset $\hat{S}$ of dual reduced singleton coordinates of $(P, S)$ (for $a = 2$). -/
def redSingletonSet2 (P S : Finset ℕ) : Finset ℕ :=
  S.image (redSingleton2 P)

/-- Definitional formula for `redSingletonSet2`. -/
theorem redSingletonSet2_def (P S : Finset ℕ) :
    redSingletonSet2 P S = S.image (redSingleton2 P) := by
  rfl

/-- In any valid configuration $(P, S)$, every $b \in P$ satisfies
`(S.filter (· < b)).card + 1 ≤ b`, and if $2 \le b$ then `(S.filter (· < b)).card + 2 ≤ b`. -/
theorem card_filter_lt_pair_le {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b : ℕ} (hb : b ∈ P) :
    (S.filter (· < b)).card + 1 ≤ b ∧ (2 ≤ b → (S.filter (· < b)).card + 2 ≤ b) := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, _, hsep, _⟩
  have hb1 : 1 ≤ b := hP1 b hb
  have hsub : S.filter (· < b) ⊆ Finset.Icc 1 (b - 2) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_Icc]
    have hc1 : 1 ≤ c := hS1 c hc.1
    have hbc := hsep b hb c hc.1
    omega
  have hcard : (S.filter (· < b)).card ≤ b - 2 + 1 - 1 :=
    (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  omega

/-- For any valid $(P, S)$ and $b \in P$, `1 ≤ redPair3 S b`, and if $2 \le b$ then
`2 ≤ redPair3 S b`. -/
theorem le_redPair3 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b : ℕ} (hb : b ∈ P) :
    1 ≤ redPair3 S b ∧ (2 ≤ b → 2 ≤ redPair3 S b) := by
  have ⟨h1, h2⟩ := card_filter_lt_pair_le hPS hb
  rw [redPair3_def]
  exact ⟨by omega, fun hb2 ↦ by have := h2 hb2; omega⟩

/-- In any valid configuration $(P, S)$, distinct pairs $b_1 < b_2$ in $P$ satisfy
`redPair3 S b₁ + 2 ≤ redPair3 S b₂`. -/
theorem redPair3_add_two_le {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ P) (hb₂ : b₂ ∈ P)
    (hlt : b₁ < b₂) :
    redPair3 S b₁ + 2 ≤ redPair3 S b₂ := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨_, _, hPgap, hsep, _⟩
  have hgap : b₁ + 2 ≤ b₂ := hPgap b₁ hb₁ b₂ hb₂ hlt
  have h1 := (card_filter_lt_pair_le hPS hb₁).1
  have h2 := (card_filter_lt_pair_le hPS hb₂).1
  have hsub : S.filter (· < b₂) ⊆ S.filter (· < b₁) ∪ Finset.Icc (b₁ + 2) (b₂ - 2) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hcb₁ : c < b₁
    · exact Or.inl ⟨hc.1, hcb₁⟩
    · have hsep₁ := hsep b₁ hb₁ c hc.1
      have hsep₂ := hsep b₂ hb₂ c hc.1
      exact Or.inr ⟨by omega, by omega⟩
  have hcard : (S.filter (· < b₂)).card ≤ (S.filter (· < b₁)).card + (b₂ - 2 - (b₁ + 1)) := by
    calc (S.filter (· < b₂)).card
        ≤ (S.filter (· < b₁) ∪ Finset.Icc (b₁ + 2) (b₂ - 2)).card := Finset.card_le_card hsub
      _ ≤ (S.filter (· < b₁)).card + (Finset.Icc (b₁ + 2) (b₂ - 2)).card :=
          Finset.card_union_le _ _
      _ = (S.filter (· < b₁)).card + (b₂ - 2 + 1 - (b₁ + 2)) := by rw [Nat.card_Icc]
      _ = (S.filter (· < b₁)).card + (b₂ - 2 - (b₁ + 1)) := by omega
  rw [redPair3_def, redPair3_def]
  omega

/-- In any valid configuration $(P, S)$, distinct singletons $c_1 < c_2$ in $S$ satisfy
`redSingleton3 P c₁ < redSingleton3 P c₂`. -/
theorem redSingleton3_lt {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S)
    (hlt : c₁ < c₂) :
    redSingleton3 P c₁ < redSingleton3 P c₂ := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨_, _, hPgap, hsep, _⟩
  let B := P.filter (fun b ↦ c₁ < b ∧ b ≤ c₂)
  have hsplit : P.filter (c₁ < ·) = P.filter (c₂ < ·) ∪ B := by
    ext b
    simp only [B, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hb, h1⟩ ↦ by
        by_cases h2 : c₂ < b
        · exact Or.inl ⟨hb, h2⟩
        · exact Or.inr ⟨hb, h1, by omega⟩,
      fun h ↦ h.elim (fun ⟨hb, h2⟩ ↦ ⟨hb, by omega⟩) (fun ⟨hb, h1, _⟩ ↦ ⟨hb, h1⟩)⟩
  have hdisj : Disjoint (P.filter (c₂ < ·)) B := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [B, Finset.mem_filter] at hb1 hb2
    omega
  have hcard : (P.filter (c₁ < ·)).card = (P.filter (c₂ < ·)).card + B.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  rw [redSingleton3_def, redSingleton3_def, hcard]
  by_cases hB : B.Nonempty
  · have hgapB : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 2 ≤ y := fun x hx y hy ↦
      hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hspan := le_sub_min_of_gap_two hgapB hB
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem B hB)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem B hB)
    have hsep1 := hsep (B.min' hB) hmin_mem.1 c₁ hc₁
    have hsep2 := hsep (B.max' hB) hmax_mem.1 c₂ hc₂
    have hBpos : 1 ≤ B.card := Finset.Nonempty.card_pos hB
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB, Finset.card_empty]
    omega

/-- In any valid configuration $(P, S)$, every singleton $c \in S$ satisfies
`2 * P.card + 1 ≤ redSingleton3 P c`; and if $1 \notin P$ and $2 \le c$, then
`2 * P.card + 2 ≤ redSingleton3 P c`. -/
theorem two_mul_card_add_le_redSingleton3 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {c : ℕ} (hc : c ∈ S) :
    2 * P.card + 1 ≤ redSingleton3 P c ∧
      (1 ∉ P → 2 ≤ c → 2 * P.card + 2 ≤ redSingleton3 P c) := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, _⟩
  have hc1 : 1 ≤ c := hS1 c hc
  let B_lt := P.filter (· < c)
  let B_gt := P.filter (c < ·)
  have hsplit : P = B_lt ∪ B_gt := by
    ext b
    simp only [B_lt, B_gt, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun hb ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hsep b hb c hc with h | h
    · exact Or.inl ⟨hb, by omega⟩
    · exact Or.inr ⟨hb, by omega⟩
  have hdisj : Disjoint B_lt B_gt := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [B_lt, B_gt, Finset.mem_filter] at hb1 hb2
    omega
  have hPcard : P.card = B_lt.card + (P.filter (c < ·)).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisj
  rw [redSingleton3_def, hPcard]
  by_cases hBlt : B_lt.Nonempty
  · have hgap : ∀ x ∈ B_lt, ∀ y ∈ B_lt, x < y → x + 2 ≤ y := fun x hx y hy ↦
      hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hspan := le_sub_min_of_gap_two hgap hBlt
    have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem B_lt hBlt)).1
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem B_lt hBlt)
    have hmin1 : 1 ≤ B_lt.min' hBlt := hP1 _ hmin_mem
    have hbc := hsep (B_lt.max' hBlt) hmax_mem.1 c hc
    have hpos : 1 ≤ B_lt.card := Finset.Nonempty.card_pos hBlt
    refine ⟨by omega, fun hnot1 _ ↦ ?_⟩
    have hmin2 : 2 ≤ B_lt.min' hBlt := by
      have : B_lt.min' hBlt ≠ 1 := fun h ↦ hnot1 (h ▸ hmin_mem)
      omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hBlt
    have hcard0 : B_lt.card = 0 := by rw [hBlt, Finset.card_empty]
    omega

/-- Cardinality invariance of `redPairSet3` for valid configurations. -/
theorem card_redPairSet3 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) :
    (redPairSet3 P S).card = P.card := by
  rw [redPairSet3_def, Finset.card_image_of_injOn]
  intro b₁ hb₁ b₂ hb₂ heq
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := redPair3_add_two_le hPS hb₁ hb₂ hlt; omega
  · rfl
  · have := redPair3_add_two_le hPS hb₂ hb₁ hgt; omega

/-- Cardinality invariance of `redSingletonSet3` for valid configurations. -/
theorem card_redSingletonSet3 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) :
    (redSingletonSet3 P S).card = S.card := by
  rw [redSingletonSet3_def, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ hc₂ heq
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have := redSingleton3_lt hPS hc₁ hc₂ hlt; omega
  · rfl
  · have := redSingleton3_lt hPS hc₂ hc₁ hgt; omega

/-- **Exact Weight Conservation under Reduced Coordinates** (for $a \in \{1, 3\}$):
`weightOfPairSingleton (redPairSet3 P S) (redSingletonSet3 P S) = weightOfPairSingleton P S`. -/
theorem weightOfPairSingleton_red3 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) :
    weightOfPairSingleton (redPairSet3 P S) (redSingletonSet3 P S) =
      weightOfPairSingleton P S := by
  rw [weightOfPairSingleton_def, weightOfPairSingleton_def, redPairSet3_def, redSingletonSet3_def]
  have hinjP : Set.InjOn (redPair3 S) P := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have := redPair3_add_two_le hPS hb₁ hb₂ hlt; omega
    · rfl
    · have := redPair3_add_two_le hPS hb₂ hb₁ hgt; omega
  have hinjS : Set.InjOn (redSingleton3 P) S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have := redSingleton3_lt hPS hc₁ hc₂ hlt; omega
    · rfl
    · have := redSingleton3_lt hPS hc₂ hc₁ hgt; omega
  rw [Finset.sum_image hinjP, Finset.sum_image hinjS]
  have hPsum : (∑ b ∈ P, redPair3 S b) + ∑ b ∈ P, (S.filter (· < b)).card = ∑ b ∈ P, b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have := (card_filter_lt_pair_le hPS hb).1
    rw [redPair3_def]; omega
  have hSsum : (∑ c ∈ S, redSingleton3 P c) =
      (∑ c ∈ S, c) + 2 * ∑ c ∈ S, (P.filter (c < ·)).card := by
    simp_rw [redSingleton3_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : (∑ b ∈ P, (S.filter (· < b)).card) = ∑ c ∈ S, (P.filter (c < ·)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  omega

/-! #### Dual Reduced Coordinates for $a = 2$ -/

/-- For any valid $(P, S)$ with $1 \notin P$ (in particular $a = 2$), every $c \in S$ satisfies
`2 * (P.filter (· < c)).card + 1 ≤ c` (so `1 ≤ redSingleton2 P c`). -/
theorem two_mul_card_filter_lt_le_singleton {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) {c : ℕ} (hc : c ∈ S) :
    2 * (P.filter (· < c)).card + 1 ≤ c := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, _⟩
  have hc1 : 1 ≤ c := hS1 c hc
  let B := P.filter (· < c)
  change 2 * B.card + 1 ≤ c
  by_cases hB : B.Nonempty
  · have hgap : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 2 ≤ y := fun x hx y hy ↦
      hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hspan := le_sub_min_of_gap_two hgap hB
    have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem B hB)).1
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem B hB)
    have hmin2 : 2 ≤ B.min' hB := by
      have h1 := hP1 _ hmin_mem
      have hne : B.min' hB ≠ 1 := fun h ↦ hnot1 (h ▸ hmin_mem)
      omega
    have hbc := hsep (B.max' hB) hmax_mem.1 c hc
    have hpos : 1 ≤ B.card := Finset.Nonempty.card_pos hB
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have h0 : B.card = 0 := by rw [hB, Finset.card_empty]
    omega

/-- For any valid $(P, S)$ with $1 \notin P$, every $c \in S$ has `1 ≤ redSingleton2 P c`. -/
theorem one_le_redSingleton2 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) {c : ℕ} (hc : c ∈ S) :
    1 ≤ redSingleton2 P c := by
  have := two_mul_card_filter_lt_le_singleton hPS hnot1 hc
  rw [redSingleton2_def]; omega

/-- For any valid $(P, S)$ with $1 \notin P$, distinct singletons $c_1 < c_2$ satisfy
`redSingleton2 P c₁ < redSingleton2 P c₂`. -/
theorem redSingleton2_lt {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) {c₁ c₂ : ℕ}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (hlt : c₁ < c₂) :
    redSingleton2 P c₁ < redSingleton2 P c₂ := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨_, _, hPgap, hsep, _⟩
  have h1 := two_mul_card_filter_lt_le_singleton hPS hnot1 hc₁
  have h2 := two_mul_card_filter_lt_le_singleton hPS hnot1 hc₂
  let B := P.filter (fun b ↦ c₁ ≤ b ∧ b < c₂)
  have hsplit : P.filter (· < c₂) = P.filter (· < c₁) ∪ B := by
    ext b
    simp only [B, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hb, hlt2⟩ ↦ by
        by_cases hlt1 : b < c₁
        · exact Or.inl ⟨hb, hlt1⟩
        · exact Or.inr ⟨hb, by omega, hlt2⟩,
      fun h ↦ h.elim (fun ⟨hb, hlt1⟩ ↦ ⟨hb, by omega⟩) (fun ⟨hb, _, hlt2⟩ ↦ ⟨hb, hlt2⟩)⟩
  have hdisj : Disjoint (P.filter (· < c₁)) B := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [B, Finset.mem_filter] at hb1 hb2
    omega
  have hcard : (P.filter (· < c₂)).card = (P.filter (· < c₁)).card + B.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  rw [redSingleton2_def, redSingleton2_def]
  by_cases hB : B.Nonempty
  · have hgapB : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 2 ≤ y := fun x hx y hy ↦
      hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hspan := le_sub_min_of_gap_two hgapB hB
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem B hB)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem B hB)
    have hsep1 := hsep (B.min' hB) hmin_mem.1 c₁ hc₁
    have hsep2 := hsep (B.max' hB) hmax_mem.1 c₂ hc₂
    have hBpos : 1 ≤ B.card := Finset.Nonempty.card_pos hB
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have h0 : B.card = 0 := by rw [hB, Finset.card_empty]
    omega

/-- For any valid $(P, S)$ with $1 \notin P$, every $b \in P$ satisfies
`S.card + 2 ≤ redPair2 S b`. -/
theorem card_add_two_le_redPair2 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) {b : ℕ} (hb : b ∈ P) :
    S.card + 2 ≤ redPair2 S b := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, _, _, hsep, _⟩
  have hb2 : 2 ≤ b := by
    have h1 := hP1 b hb
    have hne : b ≠ 1 := fun h ↦ hnot1 (h ▸ hb)
    omega
  have hlt_le := (card_filter_lt_pair_le hPS hb).2 hb2
  have hsplit : S = S.filter (· < b) ∪ S.filter (b < ·) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hsep b hb c hc with h | h
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl ⟨hc, by omega⟩
  have hdisj : Disjoint (S.filter (· < b)) (S.filter (b < ·)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter] at hc1 hc2
    omega
  have hScard : S.card = (S.filter (· < b)).card + (S.filter (b < ·)).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisj
  rw [redPair2_def]
  omega

/-- For any valid $(P, S)$, distinct pairs $b_1 < b_2$ satisfy
`redPair2 S b₁ + 2 ≤ redPair2 S b₂`. -/
theorem redPair2_add_two_le {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ P) (hb₂ : b₂ ∈ P)
    (hlt : b₁ < b₂) :
    redPair2 S b₁ + 2 ≤ redPair2 S b₂ := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨_, _, hPgap, hsep, _⟩
  have hgap : b₁ + 2 ≤ b₂ := hPgap b₁ hb₁ b₂ hb₂ hlt
  have hsub : S.filter (b₁ < ·) ⊆ S.filter (b₂ < ·) ∪ Finset.Icc (b₁ + 2) (b₂ - 2) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hcb₂ : b₂ < c
    · exact Or.inl ⟨hc.1, hcb₂⟩
    · have hsep₁ := hsep b₁ hb₁ c hc.1
      have hsep₂ := hsep b₂ hb₂ c hc.1
      exact Or.inr ⟨by omega, by omega⟩
  have hcard : (S.filter (b₁ < ·)).card ≤ (S.filter (b₂ < ·)).card + (b₂ - 2 - (b₁ + 1)) := by
    calc (S.filter (b₁ < ·)).card
        ≤ (S.filter (b₂ < ·) ∪ Finset.Icc (b₁ + 2) (b₂ - 2)).card := Finset.card_le_card hsub
      _ ≤ (S.filter (b₂ < ·)).card + (Finset.Icc (b₁ + 2) (b₂ - 2)).card :=
          Finset.card_union_le _ _
      _ = (S.filter (b₂ < ·)).card + (b₂ - 2 + 1 - (b₁ + 2)) := by rw [Nat.card_Icc]
      _ = (S.filter (b₂ < ·)).card + (b₂ - 2 - (b₁ + 1)) := by omega
  rw [redPair2_def, redPair2_def]
  omega

/-- Cardinality invariance of `redPairSet2` for valid configurations. -/
theorem card_redPairSet2 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) :
    (redPairSet2 P S).card = P.card := by
  rw [redPairSet2_def, Finset.card_image_of_injOn]
  intro b₁ hb₁ b₂ hb₂ heq
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := redPair2_add_two_le hPS hb₁ hb₂ hlt; omega
  · rfl
  · have := redPair2_add_two_le hPS hb₂ hb₁ hgt; omega

/-- Cardinality invariance of `redSingletonSet2` for valid configurations with $1 \notin P$. -/
theorem card_redSingletonSet2 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) :
    (redSingletonSet2 P S).card = S.card := by
  rw [redSingletonSet2_def, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ hc₂ heq
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have := redSingleton2_lt hPS hnot1 hc₁ hc₂ hlt; omega
  · rfl
  · have := redSingleton2_lt hPS hnot1 hc₂ hc₁ hgt; omega

/-- **Exact Weight Conservation under Dual Reduced Coordinates** (for $a = 2$):
`weightOfPairSingleton (redPairSet2 P S) (redSingletonSet2 P S) = weightOfPairSingleton P S`. -/
theorem weightOfPairSingleton_red2 {a : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hnot1 : 1 ∉ P) :
    weightOfPairSingleton (redPairSet2 P S) (redSingletonSet2 P S) =
      weightOfPairSingleton P S := by
  rw [weightOfPairSingleton_def, weightOfPairSingleton_def, redPairSet2_def, redSingletonSet2_def]
  have hinjP : Set.InjOn (redPair2 S) P := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have := redPair2_add_two_le hPS hb₁ hb₂ hlt; omega
    · rfl
    · have := redPair2_add_two_le hPS hb₂ hb₁ hgt; omega
  have hinjS : Set.InjOn (redSingleton2 P) S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have := redSingleton2_lt hPS hnot1 hc₁ hc₂ hlt; omega
    · rfl
    · have := redSingleton2_lt hPS hnot1 hc₂ hc₁ hgt; omega
  rw [Finset.sum_image hinjP, Finset.sum_image hinjS]
  have hPsum : (∑ b ∈ P, redPair2 S b) = (∑ b ∈ P, b) + ∑ b ∈ P, (S.filter (b < ·)).card := by
    simp_rw [redPair2_def]
    exact Finset.sum_add_distrib
  have hSsum : (∑ c ∈ S, redSingleton2 P c) + 2 * ∑ c ∈ S, (P.filter (· < c)).card =
      ∑ c ∈ S, c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have := two_mul_card_filter_lt_le_singleton hPS hnot1 hc
    rw [redSingleton2_def]; omega
  have hcross : (∑ b ∈ P, (S.filter (b < ·)).card) = ∑ c ∈ S, (P.filter (· < c)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  omega

/-! ### Part 3: Proof of Lemma 3.2 (`\label{lem:shape}`) and Uniqueness for $a = 1, 2, 3$ -/

/-- Any finite set $A$ of natural numbers with pairwise gap $\ge 2$ and all elements $\ge L$
satisfies `∑ x ∈ A, x ≥ ∑ i ∈ Finset.range A.card, (L + 2 * i)`, with equality if and only if
`A = (Finset.range A.card).image (fun i ↦ L + 2 * i)`. -/
theorem sum_ge_of_gap_two {A : Finset ℕ} (L : ℕ)
    (hL : ∀ x ∈ A, L ≤ x) (hgap : ∀ x ∈ A, ∀ y ∈ A, x < y → x + 2 ≤ y) :
    (∑ i ∈ Finset.range A.card, (L + 2 * i)) ≤ ∑ x ∈ A, x ∧
      ((∑ x ∈ A, x) = (∑ i ∈ Finset.range A.card, (L + 2 * i)) ↔
        A = (Finset.range A.card).image fun i ↦ L + 2 * i) := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · set m := A.max' hA
      have hm : m ∈ A := Finset.max'_mem A hA
      set A' := A.erase m
      have hcard : A.card = A'.card + 1 := (Finset.card_erase_add_one hm).symm
      have hL' : ∀ x ∈ A', L ≤ x := fun x hx ↦ hL x (Finset.mem_of_mem_erase hx)
      have hgap' : ∀ x ∈ A', ∀ y ∈ A', x < y → x + 2 ≤ y := fun x hx y hy ↦
        hgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨hsum', heq'⟩ := ih A' (Finset.erase_ssubset hm) hL' hgap'
      have hm_bound : L + 2 * A'.card ≤ m := by
        have hspan := le_sub_min_of_gap_two hgap hA
        have hminL : L ≤ A.min' hA := hL _ (Finset.min'_mem A hA)
        omega
      have hsumA : (∑ x ∈ A, x) = (∑ x ∈ A', x) + m := (Finset.sum_erase_add A id hm).symm
      refine ⟨by rw [hcard, Finset.sum_range_succ, hsumA]; omega, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rw [hcard, Finset.sum_range_succ, hsumA] at h
        have hsum_eq : (∑ x ∈ A', x) = ∑ i ∈ Finset.range A'.card, (L + 2 * i) := by omega
        have hm_eq : m = L + 2 * A'.card := by omega
        have hA'eq := heq'.mp hsum_eq
        rw [hcard, Finset.range_add_one, Finset.image_insert, ← hA'eq, ← hm_eq,
          Finset.insert_erase hm]
      · conv_lhs => rw [h]
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- Any finite set $A$ of natural numbers with all elements $\ge L$ satisfies
`∑ x ∈ A, x ≥ ∑ j ∈ Finset.range A.card, (L + j)`, with equality if and only if
`A = (Finset.range A.card).image (fun j ↦ L + j)`. -/
theorem sum_ge_of_gap_one {A : Finset ℕ} (L : ℕ) (hL : ∀ x ∈ A, L ≤ x) :
    (∑ j ∈ Finset.range A.card, (L + j)) ≤ ∑ x ∈ A, x ∧
      ((∑ x ∈ A, x) = (∑ j ∈ Finset.range A.card, (L + j)) ↔
        A = (Finset.range A.card).image fun j ↦ L + j) := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · set m := A.max' hA
      have hm : m ∈ A := Finset.max'_mem A hA
      set A' := A.erase m
      have hcard : A.card = A'.card + 1 := (Finset.card_erase_add_one hm).symm
      have hL' : ∀ x ∈ A', L ≤ x := fun x hx ↦ hL x (Finset.mem_of_mem_erase hx)
      obtain ⟨hsum', heq'⟩ := ih A' (Finset.erase_ssubset hm) hL'
      have hm_bound : L + A'.card ≤ m := by
        have hsub : A' ⊆ Finset.Ico L m := by
          intro x hx
          have hxA := Finset.mem_of_mem_erase hx
          have hne := Finset.ne_of_mem_erase hx
          have hle := Finset.le_max' A x hxA
          rw [Finset.mem_Ico]
          exact ⟨hL x hxA, by omega⟩
        have hle : A'.card ≤ m - L := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
        have hLm : L ≤ m := hL m hm
        omega
      have hsumA : (∑ x ∈ A, x) = (∑ x ∈ A', x) + m := (Finset.sum_erase_add A id hm).symm
      refine ⟨by rw [hcard, Finset.sum_range_succ, hsumA]; omega, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rw [hcard, Finset.sum_range_succ, hsumA] at h
        have hsum_eq : (∑ x ∈ A', x) = ∑ j ∈ Finset.range A'.card, (L + j) := by omega
        have hm_eq : m = L + A'.card := by omega
        have hA'eq := heq'.mp hsum_eq
        rw [hcard, Finset.range_add_one, Finset.image_insert, ← hA'eq, ← hm_eq,
          Finset.insert_erase hm]
      · conv_lhs => rw [h]
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- If a valid configuration $(P, S)$ has all elements $\ge L$ and
`redPairSet3 P S = (Finset.range P.card).image (fun i ↦ 2 * i + L)`, then
`P = redPairSet3 P S` and `S = redSingletonSet3 P S`. -/
theorem eq_of_redPairSet3_eq_base {a L : ℕ} {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) (hLP : ∀ b ∈ P, L ≤ b) (hLS : ∀ c ∈ S, L ≤ c)
    (hredP : redPairSet3 P S = (Finset.range P.card).image fun i ↦ 2 * i + L) :
    P = redPairSet3 P S ∧ S = redSingletonSet3 P S := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨_, _, hPgap, hsep, _⟩
  have hP_lt_S : ∀ b ∈ P, ∀ c ∈ S, b < c := by
    intro b hb c hc
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact absurd hc (Finset.notMem_empty c)
    · set c₀ := S.min' hSne
      have hc₀ : c₀ ∈ S := Finset.min'_mem S hSne
      have hc₀_le : c₀ ≤ c := Finset.min'_le S c hc
      let Plt := P.filter (· < c₀)
      have hc₀_ge : 2 * Plt.card + L ≤ c₀ := by
        by_cases hPlt : Plt.Nonempty
        · have hgap : ∀ x ∈ Plt, ∀ y ∈ Plt, x < y → x + 2 ≤ y := fun x hx y hy ↦
            hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          have hspan := le_sub_min_of_gap_two hgap hPlt
          have hminL : L ≤ Plt.min' hPlt :=
            hLP _ (Finset.mem_filter.mp (Finset.min'_mem Plt hPlt)).1
          have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem Plt hPlt)
          have hbc := hsep (Plt.max' hPlt) hmax_mem.1 c₀ hc₀
          have hpos : 1 ≤ Plt.card := Finset.Nonempty.card_pos hPlt
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hPlt
          have h0 : Plt.card = 0 := by rw [hPlt, Finset.card_empty]
          have := hLS c₀ hc₀
          omega
      have hk_eq : Plt.card = P.card := by
        by_contra! hne
        have hle_card : Plt.card ≤ P.card := Finset.card_filter_le P _
        have hsub : (Finset.range (Plt.card + 1)).image (fun i ↦ 2 * i + L) ⊆
            Plt.image (redPair3 S) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          have hy' : 2 * i + L ∈ redPairSet3 P S := by
            rw [hredP]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
          rw [redPairSet3_def, Finset.mem_image] at hy'
          rcases hy' with ⟨b', hb'P, hb'eq⟩
          refine Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr ⟨hb'P, ?_⟩, hb'eq⟩
          by_contra! hge
          have hne' : b' ≠ c₀ := fun h ↦
            Finset.disjoint_left.mp hPS.disjoint hb'P (h ▸ hc₀)
          have hgt' : c₀ < b' := by omega
          have hSsub : S.filter (· < b') ⊆ Finset.Icc c₀ (b' - 2) := by
            intro c' hc'
            rw [Finset.mem_filter] at hc'
            have hbc' := hsep b' hb'P c' hc'.1
            have hmin' : c₀ ≤ c' := Finset.min'_le S c' hc'.1
            rw [Finset.mem_Icc]; exact ⟨hmin', by omega⟩
          have hScard : (S.filter (· < b')).card ≤ b' - 2 + 1 - c₀ :=
            (Finset.card_le_card hSsub).trans (by rw [Nat.card_Icc])
          have hsep0 := hsep b' hb'P c₀ hc₀
          rw [redPair3_def] at hb'eq
          omega
        have hcard1 : ((Finset.range (Plt.card + 1)).image (fun i ↦ 2 * i + L)).card =
            Plt.card + 1 := by
          rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
        have hcard2 : (Plt.image (redPair3 S)).card ≤ Plt.card := Finset.card_image_le
        have := Finset.card_le_card hsub
        omega
      have hPlt_eq : Plt = P :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hb_in : b ∈ Plt := hPlt_eq ▸ hb
      have hb_lt : b < c₀ := (Finset.mem_filter.mp hb_in).2
      omega
  have hP_eq : P = redPairSet3 P S := by
    rw [redPairSet3_def]
    conv_lhs => rw [← Finset.image_id (s := P)]
    refine Finset.image_congr fun b hb ↦ ?_
    have hemp : S.filter (· < b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc; have := hP_lt_S b hb c hc; omega
    simp [redPair3_def, hemp]
  have hS_eq : S = redSingletonSet3 P S := by
    rw [redSingletonSet3_def]
    conv_lhs => rw [← Finset.image_id (s := S)]
    refine Finset.image_congr fun c hc ↦ ?_
    have hemp : P.filter (c < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb; have := hP_lt_S b hb c hc; omega
    simp [redSingleton3_def, hemp]
  exact ⟨hP_eq, hS_eq⟩

/-- Pairwise gap $\ge 2$ on `redPairSet3 P S` for any valid $(P, S)$. -/
theorem redPairSet3_gap {a : ℕ} {P S : Finset ℕ} (hPS : IsValidPairSingleton a P S) :
    ∀ x ∈ redPairSet3 P S, ∀ y ∈ redPairSet3 P S, x < y → x + 2 ≤ y := by
  intro x hx y hy hlt
  rcases Finset.mem_image.mp hx with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b₂, hb₂, rfl⟩
  have hlt_b : b₁ < b₂ := by
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · omega
    · have := redPair3_add_two_le hPS hb₂ hb₁ hgt; omega
  exact redPair3_add_two_le hPS hb₁ hb₂ hlt_b

/-- Pairwise gap $\ge 2$ on `redPairSet2 P S` for any valid $(P, S)$. -/
theorem redPairSet2_gap {a : ℕ} {P S : Finset ℕ} (hPS : IsValidPairSingleton a P S) :
    ∀ x ∈ redPairSet2 P S, ∀ y ∈ redPairSet2 P S, x < y → x + 2 ≤ y := by
  intro x hx y hy hlt
  rcases Finset.mem_image.mp hx with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b₂, hb₂, rfl⟩
  have hlt_b : b₁ < b₂ := by
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · omega
    · have := redPair2_add_two_le hPS hb₂ hb₁ hgt; omega
  exact redPair2_add_two_le hPS hb₁ hb₂ hlt_b

/-- **Lemma 3.2** (`\label{lem:shape}`, `arxiv.tex:380-401`):
For any valid $rrg_{3, 3}$ configuration $(P, S)$ with $m$ pairs and $n$ singletons,
`baseWeight3 m n ≤ weightOfPairSingleton P S`, with equality if and only if
`P = basePairs3 m` and `S = baseSingletons3 m n`. -/
theorem lemma_shape_base3 {P S : Finset ℕ} (hPS : IsValidPairSingleton 3 P S) :
    baseWeight3 P.card S.card ≤ weightOfPairSingleton P S ∧
      (weightOfPairSingleton P S = baseWeight3 P.card S.card ↔
        P = basePairs3 P.card ∧ S = baseSingletons3 P.card S.card) := by
  rcases (isValidPairSingleton_iff 3 P S).mp hPS with ⟨hP1, hS1, _, _, _⟩
  let m := P.card
  let n := S.card
  have hrP_card : (redPairSet3 P S).card = m := card_redPairSet3 hPS
  have hrS_card : (redSingletonSet3 P S).card = n := card_redSingletonSet3 hPS
  have hrP_ge : ∀ x ∈ redPairSet3 P S, 1 ≤ x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact (le_redPair3 hPS hb).1
  have hrS_ge : ∀ y ∈ redSingletonSet3 P S, 2 * m + 1 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact (two_mul_card_add_le_redSingleton3 hPS hc).1
  obtain ⟨hP_sum_ge, hP_sum_eq⟩ := sum_ge_of_gap_two 1 hrP_ge (redPairSet3_gap hPS)
  obtain ⟨hS_sum_ge, hS_sum_eq⟩ := sum_ge_of_gap_one (2 * m + 1) hrS_ge
  rw [hrP_card] at hP_sum_ge hP_sum_eq
  rw [hrS_card] at hS_sum_ge hS_sum_eq
  have hbaseP : (Finset.range m).image (fun i ↦ 1 + 2 * i) = basePairs3 m := by
    rw [basePairs3_def]; refine Finset.image_congr fun i _ ↦ by omega
  have hbaseS : (Finset.range n).image (fun j ↦ 2 * m + 1 + j) = baseSingletons3 m n := rfl
  have hsum_baseP : (∑ i ∈ Finset.range m, (1 + 2 * i)) = ∑ b ∈ basePairs3 m, b := by
    rw [← hbaseP, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsum_baseS : (∑ j ∈ Finset.range n, (2 * m + 1 + j)) = ∑ c ∈ baseSingletons3 m n, c := by
    rw [← hbaseS, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  rw [hsum_baseP] at hP_sum_ge hP_sum_eq
  rw [hsum_baseS] at hS_sum_ge hS_sum_eq
  have hw_red := weightOfPairSingleton_red3 hPS
  have hw_base := weightOfPairSingleton_base3 m n
  refine ⟨?_, ⟨fun h ↦ ?_, fun ⟨hP, hS⟩ ↦ ?_⟩⟩
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def]
    omega
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def] at h
    have h1 : (∑ b ∈ redPairSet3 P S, b) = ∑ b ∈ basePairs3 m, b := by omega
    have h2 : (∑ c ∈ redSingletonSet3 P S, c) = ∑ c ∈ baseSingletons3 m n, c := by omega
    have hrP_eq : redPairSet3 P S = basePairs3 m := (hP_sum_eq.mp h1).trans hbaseP
    have hrS_eq : redSingletonSet3 P S = baseSingletons3 m n := (hS_sum_eq.mp h2).trans hbaseS
    have hrP_eq' : redPairSet3 P S = (Finset.range P.card).image (fun i ↦ 2 * i + 1) := hrP_eq
    obtain ⟨hP_eq, hS_red⟩ := eq_of_redPairSet3_eq_base hPS hP1 hS1 hrP_eq'
    exact ⟨hP_eq.trans hrP_eq, hS_red.trans hrS_eq⟩
  · conv_lhs => rw [hP, hS]
    exact weightOfPairSingleton_base3 _ _

/-- Partition-level statement of **Lemma 3.2** (`\label{lem:shape}`, `arxiv.tex:380-401`):
any $rrg_{3, 3}$ partition `p` of weight $N$ with $m$ pairs and $n$ singletons satisfies
`baseWeight3 m n ≤ N`, and if `N = baseWeight3 m n` then `p.parts = (basePartition3 m n).parts`. -/
theorem lemma_shape_partition3 {N : ℕ} {p : Nat.Partition N}
    (hp : Nat.Partition.IsGordonB 3 3 p) :
    baseWeight3 (pairParts p).card (singletonParts p).card ≤ N ∧
      (N = baseWeight3 (pairParts p).card (singletonParts p).card →
        p.parts = (basePartition3 (pairParts p).card (singletonParts p).card).parts) := by
  obtain ⟨hPS, hw, _⟩ := isValidPairSingleton_of_isGordonB hp
  obtain ⟨hle, heq⟩ := lemma_shape_base3 hPS
  rw [hw] at hle heq
  refine ⟨hle, fun hN ↦ ?_⟩
  obtain ⟨hP, hS⟩ := heq.mp hN
  conv_lhs => rw [parts_eq_partsOfPairSingleton hp, hP, hS]
  rw [basePartition3, parts_partitionOfPairSingleton]

/-- Analogue of Lemma 3.2 for $a = 1$ (Remark 3.3, `arxiv.tex:454-456`):
for any valid $rrg_{3, 1}$ configuration $(P, S)$ with $m$ pairs and $n$ singletons,
`baseWeight1 m n ≤ weightOfPairSingleton P S`, with equality if and only if
`P = basePairs1 m` and `S = baseSingletons1 m n`. -/
theorem lemma_shape_base1 {P S : Finset ℕ} (hPS : IsValidPairSingleton 1 P S) :
    baseWeight1 P.card S.card ≤ weightOfPairSingleton P S ∧
      (weightOfPairSingleton P S = baseWeight1 P.card S.card ↔
        P = basePairs1 P.card ∧ S = baseSingletons1 P.card S.card) := by
  rcases (isValidPairSingleton_iff 1 P S).mp hPS with ⟨hP1, hS1, _, _, h1a⟩
  have h1P : 1 ∉ P := by by_contra hmem; simp [hmem] at h1a
  have h1S : 1 ∉ S := by by_contra hmem; simp [hmem] at h1a
  have hP2 : ∀ b ∈ P, 2 ≤ b := fun b hb ↦ by
    have := hP1 b hb; have : b ≠ 1 := fun h ↦ h1P (h ▸ hb); omega
  have hS2 : ∀ c ∈ S, 2 ≤ c := fun c hc ↦ by
    have := hS1 c hc; have : c ≠ 1 := fun h ↦ h1S (h ▸ hc); omega
  let m := P.card
  let n := S.card
  have hrP_card : (redPairSet3 P S).card = m := card_redPairSet3 hPS
  have hrS_card : (redSingletonSet3 P S).card = n := card_redSingletonSet3 hPS
  have hrP_ge : ∀ x ∈ redPairSet3 P S, 2 ≤ x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact (le_redPair3 hPS hb).2 (hP2 b hb)
  have hrS_ge : ∀ y ∈ redSingletonSet3 P S, 2 * m + 2 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact (two_mul_card_add_le_redSingleton3 hPS hc).2 h1P (hS2 c hc)
  obtain ⟨hP_sum_ge, hP_sum_eq⟩ := sum_ge_of_gap_two 2 hrP_ge (redPairSet3_gap hPS)
  obtain ⟨hS_sum_ge, hS_sum_eq⟩ := sum_ge_of_gap_one (2 * m + 2) hrS_ge
  rw [hrP_card] at hP_sum_ge hP_sum_eq
  rw [hrS_card] at hS_sum_ge hS_sum_eq
  have hbaseP : (Finset.range m).image (fun i ↦ 2 + 2 * i) = basePairs1 m := by
    rw [basePairs1_def]; refine Finset.image_congr fun i _ ↦ by omega
  have hbaseS : (Finset.range n).image (fun j ↦ 2 * m + 2 + j) = baseSingletons1 m n := rfl
  have hsum_baseP : (∑ i ∈ Finset.range m, (2 + 2 * i)) = ∑ b ∈ basePairs1 m, b := by
    rw [← hbaseP, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsum_baseS : (∑ j ∈ Finset.range n, (2 * m + 2 + j)) = ∑ c ∈ baseSingletons1 m n, c := by
    rw [← hbaseS, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  rw [hsum_baseP] at hP_sum_ge hP_sum_eq
  rw [hsum_baseS] at hS_sum_ge hS_sum_eq
  have hw_red := weightOfPairSingleton_red3 hPS
  have hw_base := weightOfPairSingleton_base1 m n
  refine ⟨?_, ⟨fun h ↦ ?_, fun ⟨hP, hS⟩ ↦ ?_⟩⟩
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def]
    omega
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def] at h
    have h1 : (∑ b ∈ redPairSet3 P S, b) = ∑ b ∈ basePairs1 m, b := by omega
    have h2 : (∑ c ∈ redSingletonSet3 P S, c) = ∑ c ∈ baseSingletons1 m n, c := by omega
    have hrP_eq : redPairSet3 P S = basePairs1 m := (hP_sum_eq.mp h1).trans hbaseP
    have hrS_eq : redSingletonSet3 P S = baseSingletons1 m n := (hS_sum_eq.mp h2).trans hbaseS
    have hrP_eq' : redPairSet3 P S = (Finset.range P.card).image (fun i ↦ 2 * i + 2) := hrP_eq
    obtain ⟨hP_eq, hS_red⟩ := eq_of_redPairSet3_eq_base hPS hP2 hS2 hrP_eq'
    exact ⟨hP_eq.trans hrP_eq, hS_red.trans hrS_eq⟩
  · conv_lhs => rw [hP, hS]
    exact weightOfPairSingleton_base1 _ _

/-- Analogue of Lemma 3.2 for $a = 2$ (Remark 3.4(1), `arxiv.tex:461-462`):
for any valid $rrg_{3, 2}$ configuration $(P, S)$ with $m$ pairs and $n$ singletons,
`baseWeight2 m n ≤ weightOfPairSingleton P S`, with equality if and only if
`P = basePairs2 m n` and `S = baseSingletons2 n`. -/
theorem lemma_shape_base2 {P S : Finset ℕ} (hPS : IsValidPairSingleton 2 P S) :
    baseWeight2 P.card S.card ≤ weightOfPairSingleton P S ∧
      (weightOfPairSingleton P S = baseWeight2 P.card S.card ↔
        P = basePairs2 P.card S.card ∧ S = baseSingletons2 S.card) := by
  rcases (isValidPairSingleton_iff 2 P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  have h1P : 1 ∉ P := by by_contra hmem; simp [hmem] at h1a; omega
  let m := P.card
  let n := S.card
  have hrP_card : (redPairSet2 P S).card = m := card_redPairSet2 hPS
  have hrS_card : (redSingletonSet2 P S).card = n := card_redSingletonSet2 hPS h1P
  have hrP_ge : ∀ x ∈ redPairSet2 P S, n + 2 ≤ x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact card_add_two_le_redPair2 hPS h1P hb
  have hrS_ge : ∀ y ∈ redSingletonSet2 P S, 1 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact one_le_redSingleton2 hPS h1P hc
  obtain ⟨hP_sum_ge, hP_sum_eq⟩ := sum_ge_of_gap_two (n + 2) hrP_ge (redPairSet2_gap hPS)
  obtain ⟨hS_sum_ge, hS_sum_eq⟩ := sum_ge_of_gap_one 1 hrS_ge
  rw [hrP_card] at hP_sum_ge hP_sum_eq
  rw [hrS_card] at hS_sum_ge hS_sum_eq
  have hbaseP : (Finset.range m).image (fun i ↦ n + 2 + 2 * i) = basePairs2 m n := by
    rw [basePairs2_def]; refine Finset.image_congr fun i _ ↦ by omega
  have hbaseS : (Finset.range n).image (fun j ↦ 1 + j) = baseSingletons2 n := by
    rw [baseSingletons2_def]; refine Finset.image_congr fun j _ ↦ by omega
  have hsum_baseP : (∑ i ∈ Finset.range m, (n + 2 + 2 * i)) = ∑ b ∈ basePairs2 m n, b := by
    rw [← hbaseP, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsum_baseS : (∑ j ∈ Finset.range n, (1 + j)) = ∑ c ∈ baseSingletons2 n, c := by
    rw [← hbaseS, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  rw [hsum_baseP] at hP_sum_ge hP_sum_eq
  rw [hsum_baseS] at hS_sum_ge hS_sum_eq
  have hw_red := weightOfPairSingleton_red2 hPS h1P
  have hw_base := weightOfPairSingleton_base2 m n
  refine ⟨?_, ⟨fun h ↦ ?_, fun ⟨hP, hS⟩ ↦ ?_⟩⟩
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def]
    omega
  · rw [← hw_red, ← hw_base, weightOfPairSingleton_def, weightOfPairSingleton_def] at h
    have h1 : (∑ b ∈ redPairSet2 P S, b) = ∑ b ∈ basePairs2 m n, b := by omega
    have h2 : (∑ c ∈ redSingletonSet2 P S, c) = ∑ c ∈ baseSingletons2 n, c := by omega
    have hrP_eq : redPairSet2 P S = basePairs2 m n := (hP_sum_eq.mp h1).trans hbaseP
    have hrS_eq : redSingletonSet2 P S = baseSingletons2 n := (hS_sum_eq.mp h2).trans hbaseS
    have hS_lt_P : ∀ c ∈ S, ∀ b ∈ P, c < b := by
      intro c hc b hb
      rcases P.eq_empty_or_nonempty with rfl | hPne
      · exact absurd hb (Finset.notMem_empty b)
      · set b₀ := P.min' hPne
        have hb₀ : b₀ ∈ P := Finset.min'_mem P hPne
        have hb₀_le : b₀ ≤ b := Finset.min'_le P b hb
        have hb₀_ge2 : 2 ≤ b₀ := by
          have h1' := hP1 b₀ hb₀; have : b₀ ≠ 1 := fun h ↦ h1P (h ▸ hb₀); omega
        let Slt := S.filter (· < b₀)
        have hk_le : Slt.card ≤ b₀ - 2 := by
          have hsub : Slt ⊆ Finset.Icc 1 (b₀ - 2) := by
            intro c' hc'
            rw [Finset.mem_filter] at hc'
            have hbc' := hsep b₀ hb₀ c' hc'.1
            rw [Finset.mem_Icc]; exact ⟨hS1 c' hc'.1, by omega⟩
          have hcard : Slt.card ≤ b₀ - 2 + 1 - 1 :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
          omega
        have hk_eq : Slt.card = n := by
          by_contra! hne
          have hle : Slt.card ≤ n := Finset.card_filter_le S _
          have hsub : (Finset.range (Slt.card + 1)).image (fun j ↦ j + 1) ⊆
              Slt.image (redSingleton2 P) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
            rw [Finset.mem_range] at hj
            have hy' : j + 1 ∈ redSingletonSet2 P S := by
              rw [hrS_eq, baseSingletons2_def]
              exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            rw [redSingletonSet2_def, Finset.mem_image] at hy'
            rcases hy' with ⟨c', hc'S, hc'eq⟩
            refine Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨hc'S, ?_⟩, hc'eq⟩
            by_contra! hge
            have hne' : c' ≠ b₀ := fun h ↦
              Finset.disjoint_right.mp hPS.disjoint hc'S (h ▸ hb₀)
            have hgt' : b₀ < c' := by omega
            let Plt' := P.filter (· < c')
            have hPlt'_ne : Plt'.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hgt'⟩⟩
            have hgap' : ∀ x ∈ Plt', ∀ y ∈ Plt', x < y → x + 2 ≤ y := fun x hx y hy ↦
              hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
            have hspan' := le_sub_min_of_gap_two hgap' hPlt'_ne
            have hmin' : b₀ ≤ Plt'.min' hPlt'_ne :=
              Finset.min'_le P _ (Finset.mem_filter.mp (Finset.min'_mem Plt' hPlt'_ne)).1
            have hmax_mem' := Finset.mem_filter.mp (Finset.max'_mem Plt' hPlt'_ne)
            have hsep' := hsep (Plt'.max' hPlt'_ne) hmax_mem'.1 c' hc'S
            have hpos' : 1 ≤ Plt'.card := Finset.Nonempty.card_pos hPlt'_ne
            have hcard_eq : (P.filter (· < c')).card = Plt'.card := rfl
            rw [redSingleton2_def, hcard_eq] at hc'eq
            omega
          have hcard1 : ((Finset.range (Slt.card + 1)).image (fun j ↦ j + 1)).card =
              Slt.card + 1 := by
            rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
          have hcard2 : (Slt.image (redSingleton2 P)).card ≤ Slt.card := Finset.card_image_le
          have := Finset.card_le_card hsub
          omega
        have hSlt_eq : Slt = S :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hc_in : c ∈ Slt := hSlt_eq ▸ hc
        have hc_lt : c < b₀ := (Finset.mem_filter.mp hc_in).2
        omega
    have hP_eq : P = redPairSet2 P S := by
      rw [redPairSet2_def]
      conv_lhs => rw [← Finset.image_id (s := P)]
      refine Finset.image_congr fun b hb ↦ ?_
      have hemp : S.filter (b < ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c hc; have := hS_lt_P c hc b hb; omega
      simp [redPair2_def, hemp]
    have hS_eq : S = redSingletonSet2 P S := by
      rw [redSingletonSet2_def]
      conv_lhs => rw [← Finset.image_id (s := S)]
      refine Finset.image_congr fun c hc ↦ ?_
      have hemp : P.filter (· < c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb; have := hS_lt_P c hc b hb; omega
      simp [redSingleton2_def, hemp]
    exact ⟨hP_eq.trans hrP_eq, hS_eq.trans hrS_eq⟩
  · conv_lhs => rw [hP, hS]
    rw [card_baseSingletons2]
    exact weightOfPairSingleton_base2 _ _

end Papers.arxiv_2312_15677
