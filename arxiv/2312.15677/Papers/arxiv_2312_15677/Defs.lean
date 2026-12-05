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

public import PaperLib.Combinatorics.Enumerative.GordonPartition
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Definitions, Classical Partition Identities, and Pair–Singleton Decomposition for $k = 3$

This module formalizes Section 1 (`\label{sec:int}`) and the foundational pair–singleton
decomposition of $rrg_{3, a}$ partitions from Yalçın Can Kılıç, *A New Series for
Rogers-Ramanujan-Gordon Identities when $k = 3$* (`arXiv:2312.15677v1`):

1. **Classical partition theorems and Section 1 examples**:
   - Concrete partition count $p(4) = 5$ (`partitionCount_four`, `arxiv.tex:165-166`).
   - **Euler's Partition Theorem** (`euler_partition_theorem`, `arxiv.tex:172-174`).
   - **First Rogers–Ramanujan Identity** (`rogers_ramanujan_first`, `\label{thm:RR1}`,
     `arxiv.tex:180-183`), explicit modulus/difference characterizations
     (`isGordonA_two_two_iff`, `isGordonB_two_two_iff`), and concrete evaluation
     (`rogers_ramanujan_first_five`).
   - **Second Rogers–Ramanujan Identity** (`rogers_ramanujan_second`, `\label{thm:RR2}`,
     `arxiv.tex:186-189`), explicit modulus/difference characterizations
     (`isGordonA_two_one_iff`, `isGordonB_two_one_iff`).
   - **Rogers–Ramanujan–Gordon Identities** (`rogers_ramanujan_gordon`, `\label{RRG}`,
     `arxiv.tex:198-201`), sorted-part difference characterization, and concrete evaluation
     (`rogers_ramanujan_gordon_three_three_seven`).
   - **Andrews's Analytic Rogers–Ramanujan–Gordon Identity** (`andrews_gordon_formal`,
     `andrews_gordon_analytic`, `arxiv.tex:211-214`) and its $k = 3$ specialization
     (`andrews_gordon_k_eq_three_exp`, `arxiv.tex:216-217`).
2. **Length-refined counts $rrg_{3, a}(m, n)$ and bivariate generating series $T_a(x)$**:
   `rrgPartitions`, `rrgCount`, `TSeries`, and base partition weights `baseWeight1`,
   `baseWeight2`, `baseWeight3`.
3. **Pair–singleton decomposition for $rrg_{3, a}$ partitions**:
   `pairParts`, `singletonParts`, `IsValidPairSingleton`, `partsOfPairSingleton`,
   `weightOfPairSingleton`, and the structural equivalence between $rrg_{3, a}$ partitions
   and valid disjoint pair–singleton configurations $(P, S)$.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Section 1 Classical Partition Identities and Concrete Examples -/

/-- The partition function $p(n)$ giving the total number of integer partitions of $n$
(`arxiv.tex:165`). -/
def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Definitional formula for `partitionCount`. -/
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card (Nat.Partition n) := by
  rfl

/-- Example from `arxiv.tex:165-166`: the number of partitions of $4$ is $p(4) = 5$
($4$, $3+1$, $2+2$, $2+1+1$, $1+1+1+1$). -/
theorem partitionCount_four : partitionCount 4 = 5 := by
  rw [partitionCount_def]
  have h0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have h1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
  have hflt : ∀ n : ℕ, 2 ≤ n → n ≤ 4 →
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {1, -1} := by
    intro n hn1 hn2
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have hp := two_mul_natCast_pentagonal k
    constructor
    · rintro ⟨⟨_, _⟩, hk0, hle⟩
      have : k * (3 * k - 1) ≤ 8 := by linarith
      have : -2 ≤ k ∧ k ≤ 2 := by
        constructor <;> by_contra! h <;> nlinarith
      rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl) <;> omega
  have hp1 : pentagonal (1 : ℤ) = 1 := by have := two_mul_natCast_pentagonal 1; omega
  have hpm1 : pentagonal (-1 : ℤ) = 2 := by have := two_mul_natCast_pentagonal (-1); omega
  have h2z := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
  have h3z := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by decide)
  have h4z := Nat.Partition.card_partition_eq_sum_pentagonal (n := 4) (by decide)
  rw [hflt 2 (by decide) (by decide)] at h2z
  rw [hflt 3 (by decide) (by decide)] at h3z
  rw [hflt 4 (by decide) (by decide)] at h4z
  simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1} : Finset ℤ)), Finset.sum_singleton,
    hp1, hpm1, show Int.negOnePow ((1 : ℤ) - 1) = 1 by decide,
    show Int.negOnePow ((-1 : ℤ) - 1) = 1 by decide] at h2z h3z h4z
  norm_num [h0, h1] at h2z
  have h2 : Fintype.card (Nat.Partition 2) = 2 := by exact_mod_cast h2z
  norm_num [h0, h1, h2] at h3z
  have h3 : Fintype.card (Nat.Partition 3) = 3 := by exact_mod_cast h3z
  norm_num [h0, h1, h2, h3] at h4z
  exact_mod_cast h4z

/-- **Euler's Theorem** (`arxiv.tex:172-174`): for every natural number $n$, the number of
partitions of $n$ into odd parts equals the number of partitions of $n$ into distinct parts. -/
theorem euler_partition_theorem (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card :=
  Nat.Partition.card_odds_eq_card_distincts n

/-- On the modulus side of Rogers–Ramanujan 1 (`r = 2, i = 2`, modulus $2r + 1 = 5$),
`Nat.Partition.IsGordonA 2 2 p` holds if and only if every part $m \in p.\mathrm{parts}$ satisfies
$m \equiv 1 \pmod 5$ or $m \equiv 4 \pmod 5$ (i.e. $m \equiv \pm 1 \pmod 5$). -/
theorem isGordonA_two_two_iff {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition.IsGordonA 2 2 p ↔ ∀ m ∈ p.parts, m % 5 = 1 ∨ m % 5 = 4 := by
  rw [Nat.Partition.isGordonA_iff]
  refine forall₂_congr fun m hm ↦ ?_
  have hpos : 0 < m := p.parts_pos hm
  rw [PowerSeries.gordonModCond_iff, Nat.ModEq, Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  omega

/-- On the difference side of Rogers–Ramanujan 1 (`r = 2, i = 2`),
`Nat.Partition.IsGordonB 2 2 p` holds if and only if repeated parts and consecutive parts
are not allowed (`∀ ℓ ≥ 1, p.parts.count ℓ ≤ 1 ∧ ¬(ℓ ∈ p.parts ∧ ℓ + 1 ∈ p.parts)`). -/
theorem isGordonB_two_two_iff {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition.IsGordonB 2 2 p ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → p.parts.count ℓ ≤ 1 ∧ ¬(ℓ ∈ p.parts ∧ ℓ + 1 ∈ p.parts) := by
  rw [Nat.Partition.isGordonB_iff]
  constructor
  · rintro ⟨_, h2⟩ ℓ hℓ
    have hsum := h2 ℓ hℓ
    refine ⟨by omega, ?_⟩
    rintro ⟨hℓ1, hℓ2⟩
    have hc1 : 0 < p.parts.count ℓ := Multiset.count_pos.mpr hℓ1
    have hc2 : 0 < p.parts.count (ℓ + 1) := Multiset.count_pos.mpr hℓ2
    omega
  · intro h
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · have := (h 1 le_rfl).1; omega
    · obtain ⟨h1, h2⟩ := h ℓ hℓ
      have h1' := (h (ℓ + 1) (by omega)).1
      by_cases hm1 : ℓ ∈ p.parts
      · have hm2 : ℓ + 1 ∉ p.parts := fun hm2 ↦ h2 ⟨hm1, hm2⟩
        have hc2 : p.parts.count (ℓ + 1) = 0 := Multiset.count_eq_zero.mpr hm2
        omega
      · have hc1 : p.parts.count ℓ = 0 := Multiset.count_eq_zero.mpr hm1
        omega

/-- **First Rogers–Ramanujan Identity** (`\label{thm:RR1}`, `arxiv.tex:180-183`): for every
natural number $n$, the number of partitions of $n$ into parts $\equiv \pm 1 \pmod 5$ equals
the number of partitions of $n$ without repeated or consecutive parts. -/
theorem rogers_ramanujan_first (n : ℕ) :
    Nat.Partition.gordonACount 2 2 n = Nat.Partition.gordonBCount 2 2 n :=
  Nat.Partition.gordon_partition_theorem (by decide) (by decide) n

/-- Concrete evaluation of the first Rogers–Ramanujan identity at $n = 5$. -/
theorem rogers_ramanujan_first_five :
    Nat.Partition.gordonACount 2 2 5 = 2 ∧ Nat.Partition.gordonBCount 2 2 5 = 2 :=
  Nat.Partition.gordon_two_two_five_witness

/-- On the modulus side of Rogers–Ramanujan 2 (`r = 2, i = 1`, modulus $2r + 1 = 5$),
`Nat.Partition.IsGordonA 2 1 p` holds if and only if every part $m \in p.\mathrm{parts}$ satisfies
$m \equiv 2 \pmod 5$ or $m \equiv 3 \pmod 5$ (i.e. $m \equiv \pm 2 \pmod 5$). -/
theorem isGordonA_two_one_iff {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition.IsGordonA 2 1 p ↔ ∀ m ∈ p.parts, m % 5 = 2 ∨ m % 5 = 3 := by
  rw [Nat.Partition.isGordonA_iff]
  refine forall₂_congr fun m hm ↦ ?_
  have hpos : 0 < m := p.parts_pos hm
  rw [PowerSeries.gordonModCond_iff, Nat.ModEq, Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  omega

/-- On the difference side of Rogers–Ramanujan 2 (`r = 2, i = 1`),
`Nat.Partition.IsGordonB 2 1 p` holds if and only if $1$ is not a part and repeated parts and
consecutive parts are not allowed. -/
theorem isGordonB_two_one_iff {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition.IsGordonB 2 1 p ↔
      1 ∉ p.parts ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → p.parts.count ℓ ≤ 1 ∧ ¬(ℓ ∈ p.parts ∧ ℓ + 1 ∈ p.parts) := by
  rw [← isGordonB_two_two_iff, Nat.Partition.isGordonB_iff, Nat.Partition.isGordonB_iff]
  have h1 : p.parts.count 1 < 1 ↔ 1 ∉ p.parts := by
    rw [Nat.lt_one_iff, Multiset.count_eq_zero]
  constructor
  · rintro ⟨hc1, h2⟩
    refine ⟨h1.mp hc1, ⟨by omega, h2⟩⟩
  · rintro ⟨hnot1, _, h2⟩
    exact ⟨h1.mpr hnot1, h2⟩

/-- **Second Rogers–Ramanujan Identity** (`\label{thm:RR2}`, `arxiv.tex:186-189`): for every
natural number $n$, the number of partitions of $n$ into parts $\equiv \pm 2 \pmod 5$ equals
the number of partitions of $n$ without repeated or consecutive parts and without $1$ as a part. -/
theorem rogers_ramanujan_second (n : ℕ) :
    Nat.Partition.gordonACount 2 1 n = Nat.Partition.gordonBCount 2 1 n :=
  Nat.Partition.gordon_partition_theorem (by decide) (by decide) n

/-- **Rogers–Ramanujan–Gordon Identities** (`\label{RRG}`, `arxiv.tex:198-201`): for all natural
numbers $1 \le a \le k$ and $n$, the number of partitions of $n$ into parts
$\not\equiv 0, \pm a \pmod{2k + 1}$ equals the number of partitions of $n$ where
$\lambda_i \ge \lambda_{i + k - 1} + 2$ and the number of $1$'s is at most $a - 1$. -/
theorem rogers_ramanujan_gordon {k a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) (n : ℕ) :
    Nat.Partition.gordonACount k a n = Nat.Partition.gordonBCount k a n :=
  Nat.Partition.gordon_partition_theorem ha1 hak n

/-- Concrete evaluation of the Rogers–Ramanujan–Gordon identity for $k = 3, a = 3, n = 7$. -/
theorem rogers_ramanujan_gordon_three_three_seven :
    Nat.Partition.gordonACount 3 3 7 = 7 ∧ Nat.Partition.gordonBCount 3 3 7 = 7 :=
  Nat.Partition.gordon_three_three_seven_witness

/-- **Andrews's Analytic Version of the Rogers–Ramanujan–Gordon Theorem** (formal power series
identity, `arxiv.tex:211-214`): for $2 \le k$ and $1 \le a \le k$, the formal Andrews–Gordon
multisum `PowerSeries.andrewsGordonSum R k a` equals the modulus-restricted generating series
`Nat.Partition.gordonASeries R k a` (which expands the infinite product
$\prod_{n \not\equiv 0, \pm a \pmod{2k+1}} (1 - q^n)^{-1}$). -/
theorem andrews_gordon_formal (R : Type*) [CommRing R] {k a : ℕ}
    (hk : 2 ≤ k) (ha1 : 1 ≤ a) (hak : a ≤ k) :
    PowerSeries.andrewsGordonSum R k a = Nat.Partition.gordonASeries R k a := by
  rw [PowerSeries.andrewsGordonSum_eq_gordonProduct_mul_partitionSeries R hk ha1 hak,
    Nat.Partition.gordonASeries_eq_gordonProduct_mul_partitionSeries]

/-- **Andrews's Analytic Version of the Rogers–Ramanujan–Gordon Theorem** (convergent analytic
identity over any complete normed field, `arxiv.tex:211-214`). -/
theorem andrews_gordon_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {k a : ℕ} (hk : 2 ≤ k) (ha1 : 1 ≤ a) (hak : a ≤ k) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : Fin (k - 1) → ℕ,
      q ^ ((∑ m : Fin (k - 1), QCalculus.suffixSum d m ^ 2) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k - 1) ↦ a - 1 ≤ m.1),
            QCalculus.suffixSum d m) /
        ∏ m : Fin (k - 1), TauCeti.qPochhammer q q (d m)) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        (TauCeti.qPochhammerInf (q ^ (2 * k + 1)) (q ^ (2 * k + 1)) *
          TauCeti.qPochhammerInf (q ^ a) (q ^ (2 * k + 1)) *
          TauCeti.qPochhammerInf (q ^ (2 * k + 1 - a)) (q ^ (2 * k + 1))) :=
  QSeries.tsum_andrewsGordon hk ha1 hak hq

/-- Specialization of the Andrews–Gordon exponent to $k = 3, a = 3$ (`arxiv.tex:216-217`):
for $d = (m, n) : \mathrm{Fin}\ 2 \to \mathbb{N}$, $N_1 = m + n$ and $N_2 = n$, so the exponent
in Andrews's series is $(m + n)^2 + n^2$. -/
theorem andrews_gordon_k_eq_three_exp (m n : ℕ) :
    PowerSeries.andrewsGordonExp 3 3 ![m, n] = (m + n) ^ 2 + n ^ 2 := by
  rw [PowerSeries.andrewsGordonExp_def, Fin.sum_univ_two]
  have hs0 : QCalculus.suffixSum ![m, n] 0 = m + n := by
    rw [QCalculus.suffixSum_def,
      show Finset.Ici (0 : Fin 2) = Finset.univ by decide, Fin.sum_univ_two]
    rfl
  have hs1 : QCalculus.suffixSum ![m, n] 1 = n := by
    rw [QCalculus.suffixSum_def,
      show Finset.Ici (1 : Fin 2) = {1} by decide, Finset.sum_singleton]
    rfl
  have hf : (Finset.univ.filter fun i : Fin 2 ↦ 3 - 1 ≤ i.1) = ∅ := by decide
  rw [hs0, hs1, hf, Finset.sum_empty, add_zero]

/-! ### Part 2: Length-Refined Counts $rrg_{3, a}(m, n)$, Series $T_a(x)$, and Base Weights -/

/-- Finset of $rrg_{3, a}$ partitions of weight $n$ with exactly $m$ parts
(`arxiv.tex:207, 373`). -/
def rrgPartitions (a m n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.gordonBPartitions 3 a n).filter fun p ↦ p.parts.card = m

/-- Definitional formula for `rrgPartitions`. -/
theorem rrgPartitions_def (a m n : ℕ) :
    rrgPartitions a m n =
      (Nat.Partition.gordonBPartitions 3 a n).filter fun p ↦ p.parts.card = m := by
  rfl

/-- Membership characterization for `rrgPartitions`. -/
@[simp] theorem mem_rrgPartitions {a m n : ℕ} {p : Nat.Partition n} :
    p ∈ rrgPartitions a m n ↔ Nat.Partition.IsGordonB 3 a p ∧ p.parts.card = m := by
  simp [rrgPartitions_def]

/-- Number $rrg_{3, a}(m, n)$ of partitions of $n$ into $m$ parts satisfying the $rrg_{3, a}$
conditions (`arxiv.tex:207, 221, 373`). -/
def rrgCount (a m n : ℕ) : ℕ := Nat.Partition.gordonBCountByLen 3 a n m

/-- Definitional formula for `rrgCount`. -/
theorem rrgCount_def (a m n : ℕ) :
    rrgCount a m n = Nat.Partition.gordonBCountByLen 3 a n m := by
  rfl

/-- `rrgCount a m n` is the cardinality of `rrgPartitions a m n`. -/
@[simp] theorem card_rrgPartitions (a m n : ℕ) :
    (rrgPartitions a m n).card = rrgCount a m n := by
  rfl

/-- Multivariate generating series $T_a(x) := \sum_{m, n \ge 0} rrg_{3, a}(m, n) x^m q^n$
in `(Polynomial R)⟦X⟧`, where $q = \mathrm{PowerSeries.X}$ and $x = \mathrm{Polynomial.X}$
(`arxiv.tex:221, 375`). -/
noncomputable def TSeries (R : Type*) [Semiring R] (a : ℕ) : (Polynomial R)⟦X⟧ :=
  Nat.Partition.gordonBSeriesBiv R 3 a

/-- Definitional formula for `TSeries`. -/
theorem TSeries_def (R : Type*) [Semiring R] (a : ℕ) :
    TSeries R a = Nat.Partition.gordonBSeriesBiv R 3 a := by
  rfl

/-- Coefficient extraction for `TSeries`: the coefficient of $q^n x^m$ in `TSeries R a` is
`rrgCount a m n`. -/
@[simp] theorem coeff_coeff_TSeries (R : Type*) [Semiring R] (a n m : ℕ) :
    (PowerSeries.coeff n (TSeries R a)).coeff m = (rrgCount a m n : R) := by
  rw [TSeries_def, rrgCount_def, Nat.Partition.coeff_coeff_gordonBSeriesBiv]

/-- Base partition weight $4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} + n$ for $a = 1$
with $m$ pairs and $n$ singletons (`arxiv.tex:227, 455`). -/
def baseWeight1 (m n : ℕ) : ℕ :=
  4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2 + n

/-- Definitional formula for `baseWeight1`. -/
theorem baseWeight1_def (m n : ℕ) :
    baseWeight1 m n = 4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2 + n := by
  rfl

/-- Base partition weight $4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2}$ for $a = 2$
with $m$ pairs and $n$ singletons (`arxiv.tex:229, 494`). -/
def baseWeight2 (m n : ℕ) : ℕ :=
  4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2

/-- Definitional formula for `baseWeight2`. -/
theorem baseWeight2_def (m n : ℕ) :
    baseWeight2 m n = 4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2 := by
  rfl

/-- Base partition weight $4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} - 2 m$ for $a = 3$
with $m$ pairs and $n$ singletons (`arxiv.tex:231, 375, 406`). -/
def baseWeight3 (m n : ℕ) : ℕ :=
  4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2 - 2 * m

/-- Definitional formula for `baseWeight3`. -/
theorem baseWeight3_def (m n : ℕ) :
    baseWeight3 m n = 4 * Nat.choose (m + 1) 2 + 2 * m * n + Nat.choose (n + 1) 2 - 2 * m := by
  rfl

/-- Unified base partition weight for $a \in \{1, 2, 3\}$ with $m$ pairs and $n$ singletons. -/
def baseWeight (a m n : ℕ) : ℕ :=
  match a with
  | 1 => baseWeight1 m n
  | 2 => baseWeight2 m n
  | _ => baseWeight3 m n

@[simp] theorem baseWeight_one (m n : ℕ) : baseWeight 1 m n = baseWeight1 m n := by rfl
@[simp] theorem baseWeight_two (m n : ℕ) : baseWeight 2 m n = baseWeight2 m n := by rfl
@[simp] theorem baseWeight_three (m n : ℕ) : baseWeight 3 m n = baseWeight3 m n := by rfl

/-- Closed-form identity $4 \binom{m + 1}{2} = 2 m (m + 1)$. -/
theorem four_mul_choose_succ_two (m : ℕ) : 4 * Nat.choose (m + 1) 2 = 2 * m * (m + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have h : 2 ∣ (m + 1) * m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k + 1), by ring⟩
    · refine ⟨(k + 1) * (2 * k + 1), by ring⟩
  rcases h with ⟨c, hc⟩
  calc 4 * ((m + 1) * m / 2) = 4 * (2 * c / 2) := by rw [hc, mul_comm 2 c]
    _ = 4 * c := by rw [Nat.mul_div_right c (by decide)]
    _ = 2 * (2 * c) := by ring
    _ = 2 * ((m + 1) * m) := by rw [← hc]
    _ = 2 * m * (m + 1) := by ring

/-- Algebraic simplification of `baseWeight3 m n`:
$4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} - 2 m = 2 m^2 + 2 m n + \binom{n + 1}{2}$. -/
theorem baseWeight3_eq (m n : ℕ) :
    baseWeight3 m n = 2 * m ^ 2 + 2 * m * n + Nat.choose (n + 1) 2 := by
  rw [baseWeight3_def, four_mul_choose_succ_two,
    show 2 * m * (m + 1) = 2 * m ^ 2 + 2 * m by ring]
  omega

/-- Algebraic simplification of `baseWeight2 m n`:
$4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} = 2 m (m + 1) + 2 m n + \binom{n + 1}{2}$. -/
theorem baseWeight2_eq (m n : ℕ) :
    baseWeight2 m n = 2 * m * (m + 1) + 2 * m * n + Nat.choose (n + 1) 2 := by
  rw [baseWeight2_def, four_mul_choose_succ_two]

/-- Algebraic simplification of `baseWeight1 m n`:
`baseWeight1 m n = baseWeight3 m n + 2 * m + n`. -/
theorem baseWeight1_eq_baseWeight3_add (m n : ℕ) :
    baseWeight1 m n = baseWeight3 m n + 2 * m + n := by
  rw [baseWeight1_def, baseWeight3_eq, four_mul_choose_succ_two]
  ring

/-! ### Part 3: Pair–Singleton Decomposition of $rrg_{3, a}$ Partitions -/

/-- The finset of **pairs** (parts occurring with multiplicity $2$) in a partition `p`
(`arxiv.tex:243`). -/
def pairParts {N : ℕ} (p : Nat.Partition N) : Finset ℕ :=
  p.parts.toFinset.filter fun b ↦ p.parts.count b = 2

/-- Definitional formula for `pairParts`. -/
theorem pairParts_def {N : ℕ} (p : Nat.Partition N) :
    pairParts p = p.parts.toFinset.filter fun b ↦ p.parts.count b = 2 := by
  rfl

/-- Membership characterization for `pairParts`. -/
@[simp] theorem mem_pairParts {N : ℕ} {p : Nat.Partition N} {b : ℕ} :
    b ∈ pairParts p ↔ p.parts.count b = 2 := by
  rw [pairParts_def, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
  omega

/-- The finset of **singletons** (parts occurring with multiplicity $1$) in a partition `p`
(`arxiv.tex:243`). -/
def singletonParts {N : ℕ} (p : Nat.Partition N) : Finset ℕ :=
  p.parts.toFinset.filter fun c ↦ p.parts.count c = 1

/-- Definitional formula for `singletonParts`. -/
theorem singletonParts_def {N : ℕ} (p : Nat.Partition N) :
    singletonParts p = p.parts.toFinset.filter fun c ↦ p.parts.count c = 1 := by
  rfl

/-- Membership characterization for `singletonParts`. -/
@[simp] theorem mem_singletonParts {N : ℕ} {p : Nat.Partition N} {c : ℕ} :
    c ∈ singletonParts p ↔ p.parts.count c = 1 := by
  rw [singletonParts_def, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
  omega

/-- In any $rrg_{3, a}$ partition (`Nat.Partition.IsGordonB 3 a p`), every part occurs at most
twice (`p.parts.count x ≤ 2`). -/
theorem count_le_two_of_isGordonB_three {a N : ℕ} {p : Nat.Partition N}
    (hp : Nat.Partition.IsGordonB 3 a p) (x : ℕ) : p.parts.count x ≤ 2 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have h0 : 0 ∉ p.parts := fun h ↦ (p.parts_pos h).ne' rfl
    rw [Multiset.count_eq_zero.mpr h0]; decide
  · have h2 := (Nat.Partition.isGordonB_iff 3 a p).mp hp |>.2 x hx
    omega

/-- Valid pair–singleton configurations $(P, S)$ for $rrg_{3, a}$:
1. All elements of $P$ (pairs) and $S$ (singletons) are positive ($\ge 1$);
2. Distinct pairs in $P$ differ by at least $2$;
3. Every pair $b \in P$ and every singleton $c \in S$ satisfy $|b - c| \ge 2$
   ($b + 2 \le c \lor c + 2 \le b$);
4. The total multiplicity of $1$ is fewer than $a$. -/
def IsValidPairSingleton (a : ℕ) (P S : Finset ℕ) : Prop :=
  (∀ b ∈ P, 1 ≤ b) ∧
  (∀ c ∈ S, 1 ≤ c) ∧
  (∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ < b₂ → b₁ + 2 ≤ b₂) ∧
  (∀ b ∈ P, ∀ c ∈ S, b + 2 ≤ c ∨ c + 2 ≤ b) ∧
  (if 1 ∈ P then 2 else 0) + (if 1 ∈ S then 1 else 0) < a

/-- Definitional characterization of `IsValidPairSingleton`. -/
theorem isValidPairSingleton_iff (a : ℕ) (P S : Finset ℕ) :
    IsValidPairSingleton a P S ↔
      (∀ b ∈ P, 1 ≤ b) ∧
      (∀ c ∈ S, 1 ≤ c) ∧
      (∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ < b₂ → b₁ + 2 ≤ b₂) ∧
      (∀ b ∈ P, ∀ c ∈ S, b + 2 ≤ c ∨ c + 2 ≤ b) ∧
      (if 1 ∈ P then 2 else 0) + (if 1 ∈ S then 1 else 0) < a := by
  rfl

instance instDecidableIsValidPairSingleton (a : ℕ) (P S : Finset ℕ) :
    Decidable (IsValidPairSingleton a P S) :=
  decidable_of_iff _ (isValidPairSingleton_iff a P S).symm

/-- Any valid pair–singleton configuration $(P, S)$ has `Disjoint P S`. -/
theorem IsValidPairSingleton.disjoint {a : ℕ} {P S : Finset ℕ}
    (h : IsValidPairSingleton a P S) : Disjoint P S := by
  rw [Finset.disjoint_left]
  intro x hxP hxS
  have hsep := h.2.2.2.1 x hxP x hxS
  omega

/-- Total weight $2 \sum_{b \in P} b + \sum_{c \in S} c$ of a pair–singleton configuration
$(P, S)$. -/
def weightOfPairSingleton (P S : Finset ℕ) : ℕ :=
  2 * (∑ b ∈ P, b) + ∑ c ∈ S, c

/-- Definitional formula for `weightOfPairSingleton`. -/
theorem weightOfPairSingleton_def (P S : Finset ℕ) :
    weightOfPairSingleton P S = 2 * (∑ b ∈ P, b) + ∑ c ∈ S, c := by
  rfl

/-- Total number of parts $2 |P| + |S|$ of a pair–singleton configuration $(P, S)$. -/
def lengthOfPairSingleton (P S : Finset ℕ) : ℕ :=
  2 * P.card + S.card

/-- Definitional formula for `lengthOfPairSingleton`. -/
theorem lengthOfPairSingleton_def (P S : Finset ℕ) :
    lengthOfPairSingleton P S = 2 * P.card + S.card := by
  rfl

/-- Multiset of parts $2 \cdot P + S$ associated to a pair–singleton configuration $(P, S)$. -/
def partsOfPairSingleton (P S : Finset ℕ) : Multiset ℕ :=
  P.val + P.val + S.val

/-- Definitional formula for `partsOfPairSingleton`. -/
theorem partsOfPairSingleton_def (P S : Finset ℕ) :
    partsOfPairSingleton P S = P.val + P.val + S.val := by
  rfl

private lemma count_finset_val (A : Finset ℕ) (x : ℕ) :
    Multiset.count x A.val = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A
  · simp [hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · simp [hx]

/-- Multiplicity of $x$ in `partsOfPairSingleton P S`. -/
@[simp] theorem count_partsOfPairSingleton (P S : Finset ℕ) (x : ℕ) :
    (partsOfPairSingleton P S).count x =
      (if x ∈ P then 2 else 0) + (if x ∈ S then 1 else 0) := by
  rw [partsOfPairSingleton_def, Multiset.count_add, Multiset.count_add,
    count_finset_val, count_finset_val]
  split_ifs <;> omega

/-- Cardinality of `partsOfPairSingleton P S`. -/
@[simp] theorem card_partsOfPairSingleton (P S : Finset ℕ) :
    (partsOfPairSingleton P S).card = lengthOfPairSingleton P S := by
  rw [partsOfPairSingleton_def, lengthOfPairSingleton_def, Multiset.card_add, Multiset.card_add]
  change P.card + P.card + S.card = 2 * P.card + S.card
  omega

/-- Sum of `partsOfPairSingleton P S`. -/
@[simp] theorem sum_partsOfPairSingleton (P S : Finset ℕ) :
    (partsOfPairSingleton P S).sum = weightOfPairSingleton P S := by
  rw [partsOfPairSingleton_def, weightOfPairSingleton_def, Multiset.sum_add, Multiset.sum_add]
  simp only [Finset.sum, Multiset.map_id']
  omega

/-- For any $rrg_{3, a}$ partition `p`, its multiset of parts equals
`partsOfPairSingleton (pairParts p) (singletonParts p)`. -/
theorem parts_eq_partsOfPairSingleton {a N : ℕ} {p : Nat.Partition N}
    (hp : Nat.Partition.IsGordonB 3 a p) :
    p.parts = partsOfPairSingleton (pairParts p) (singletonParts p) := by
  ext x
  rw [count_partsOfPairSingleton]
  simp only [mem_pairParts, mem_singletonParts]
  have hle := count_le_two_of_isGordonB_three hp x
  split_ifs <;> omega

/-- Every $rrg_{3, a}$ partition `p` has `(pairParts p, singletonParts p)` satisfying
`IsValidPairSingleton a`, total weight `N`, and total length `p.parts.card`. -/
theorem isValidPairSingleton_of_isGordonB {a N : ℕ} {p : Nat.Partition N}
    (hp : Nat.Partition.IsGordonB 3 a p) :
    IsValidPairSingleton a (pairParts p) (singletonParts p) ∧
      weightOfPairSingleton (pairParts p) (singletonParts p) = N ∧
      lengthOfPairSingleton (pairParts p) (singletonParts p) = p.parts.card := by
  have hparts := parts_eq_partsOfPairSingleton hp
  obtain ⟨hc1, hstep⟩ := (Nat.Partition.isGordonB_iff 3 a p).mp hp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b hb
    rw [mem_pairParts] at hb
    exact p.parts_pos (Multiset.count_pos.mp (by omega))
  · intro c hc
    rw [mem_singletonParts] at hc
    exact p.parts_pos (Multiset.count_pos.mp (by omega))
  · intro b₁ hb₁ b₂ hb₂ hlt
    rw [mem_pairParts] at hb₁ hb₂
    by_contra! hbad
    have heq : b₂ = b₁ + 1 := by omega
    subst heq
    have hb₁_pos : 1 ≤ b₁ := p.parts_pos (Multiset.count_pos.mp (by omega))
    have := hstep b₁ hb₁_pos
    omega
  · intro b hb c hc
    rw [mem_pairParts] at hb
    rw [mem_singletonParts] at hc
    have hb_pos : 1 ≤ b := p.parts_pos (Multiset.count_pos.mp (by omega))
    have hc_pos : 1 ≤ c := p.parts_pos (Multiset.count_pos.mp (by omega))
    have hne : b ≠ c := by rintro rfl; omega
    by_contra! hbad
    rcases hbad with ⟨h1, h2⟩
    rcases show c = b + 1 ∨ b = c + 1 by omega with rfl | rfl
    · have := hstep b hb_pos; omega
    · have := hstep c hc_pos; omega
  · have h1 : p.parts.count 1 =
        (partsOfPairSingleton (pairParts p) (singletonParts p)).count 1 :=
      congrArg (fun m : Multiset ℕ ↦ m.count 1) hparts
    rw [count_partsOfPairSingleton] at h1
    rwa [h1] at hc1
  · rw [← sum_partsOfPairSingleton, ← hparts, p.parts_sum]
  · rw [← card_partsOfPairSingleton, ← hparts]

/-- Constructing a `Nat.Partition` of `N` from a valid pair–singleton configuration $(P, S)$
with `weightOfPairSingleton P S = N`. -/
def partitionOfPairSingleton {a N : ℕ} (P S : Finset ℕ)
    (hPS : IsValidPairSingleton a P S) (hN : weightOfPairSingleton P S = N) :
    Nat.Partition N where
  parts := partsOfPairSingleton P S
  parts_pos := by
    intro x hx
    rw [← Multiset.count_pos, count_partsOfPairSingleton] at hx
    by_cases hxP : x ∈ P
    · exact hPS.1 x hxP
    · have hxS : x ∈ S := by split_ifs at hx <;> first | assumption | omega
      exact hPS.2.1 x hxS
  parts_sum := by rw [sum_partsOfPairSingleton, hN]

@[simp] theorem parts_partitionOfPairSingleton {a N : ℕ} (P S : Finset ℕ)
    (hPS : IsValidPairSingleton a P S) (hN : weightOfPairSingleton P S = N) :
    (partitionOfPairSingleton P S hPS hN).parts = partsOfPairSingleton P S := by
  rfl

/-- The partition constructed from a valid pair–singleton configuration $(P, S)$ satisfies
`Nat.Partition.IsGordonB 3 a`, has `pairParts = P`, and has `singletonParts = S`. -/
theorem isGordonB_partitionOfPairSingleton {a N : ℕ} (P S : Finset ℕ)
    (hPS : IsValidPairSingleton a P S) (hN : weightOfPairSingleton P S = N) :
    Nat.Partition.IsGordonB 3 a (partitionOfPairSingleton P S hPS hN) ∧
      pairParts (partitionOfPairSingleton P S hPS hN) = P ∧
      singletonParts (partitionOfPairSingleton P S hPS hN) = S := by
  have hdisj : Disjoint P S := hPS.disjoint
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.Partition.isGordonB_iff]
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · rw [parts_partitionOfPairSingleton, count_partsOfPairSingleton]
      exact hPS.2.2.2.2
    · rw [parts_partitionOfPairSingleton, count_partsOfPairSingleton, count_partsOfPairSingleton]
      by_cases h1 : ℓ ∈ P
      · have h1S : ℓ ∉ S := Finset.disjoint_left.mp hdisj h1
        have h2P : ℓ + 1 ∉ P := fun h2 ↦ by
          have := hPS.2.2.1 ℓ h1 (ℓ + 1) h2 (by omega); omega
        have h2S : ℓ + 1 ∉ S := fun h2 ↦ by
          have := hPS.2.2.2.1 ℓ h1 (ℓ + 1) h2; omega
        simp [h1, h1S, h2P, h2S]
      · by_cases h2 : ℓ + 1 ∈ P
        · have h2S : ℓ + 1 ∉ S := Finset.disjoint_left.mp hdisj h2
          have h1S : ℓ ∉ S := fun h1S ↦ by
            have := hPS.2.2.2.1 (ℓ + 1) h2 ℓ h1S; omega
          simp [h1, h2, h1S, h2S]
        · split_ifs <;> omega
  · ext b
    rw [mem_pairParts, parts_partitionOfPairSingleton, count_partsOfPairSingleton]
    by_cases hb : b ∈ P
    · have hbS : b ∉ S := Finset.disjoint_left.mp hdisj hb
      simp [hb, hbS]
    · by_cases hbS : b ∈ S <;> simp [hb, hbS]
  · ext c
    rw [mem_singletonParts, parts_partitionOfPairSingleton, count_partsOfPairSingleton]
    by_cases hc : c ∈ S
    · have hcP : c ∉ P := Finset.disjoint_right.mp hdisj hc
      simp [hc, hcP]
    · by_cases hcP : c ∈ P <;> simp [hc, hcP]

end Papers.arxiv_2312_15677
