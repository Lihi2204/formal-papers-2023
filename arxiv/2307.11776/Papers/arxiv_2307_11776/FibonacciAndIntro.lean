module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N Bhat, Cristian Cobeli,
   Alexandru Zaharescu, "On Quasi-Periodicity in Proth-Gilbreath Triangles", arXiv:2307.11776,
   https://arxiv.org/abs/2307.11776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.ProthGilbreath.RayDistribution
public import PaperLib.NumberTheory.Prime.ProthGilbreath.SquarePrime
public import Papers.arxiv_2307_11776.FixedPointSeries
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Square-Prime Subsequences, Fibonacci Triangles, and Periodic Binary Examples

This module formalizes the results of Sections 1, 2, and 3.3 of Raghavendra N. Bhat, Cristian
Cobeli, and Alexandru Zaharescu, *On Quasi-Periodicity in Proth-Gilbreath Triangles*
(`arXiv:2307.11776v1`, `ACR_periodicity_arxiv.tex`):

1. **Section 1**:
   - The ordered sequence $s_n$ of square-prime numbers (`squarePrimeSeq`), verification of the
     $21$ square-prime numbers in $[1, 100]$, and Theorem 1 (`theoremGPSP` and `theoremGPSP_subseq`)
     constructing an infinite strictly increasing subsequence of square-primes whose
     Proth--Gilbreath left edge has `1` at every odd row.
   - Interior-ray modulo-$4$ parity (`conjectureRay_mod_four_mem`) and conditional ray-$1$
     equidistribution (`conjectureRay_one_of_uniformity`) for Conjecture 1
     (`Nat.ProthGilbreathRayModFourConjecture`).
2. **Section 2**:
   - Scaled powers of two $a \cdot 2^k$ as exact fixed points of `Nat.absDiffNextRow`, and Part 2
     of Proposition 1 (`propositionF_two_pow`) proving that $1, 2, 2^2, 2^3, \dots$ produces only
     `1`s on the left edge.
   - Generalized Fibonacci sequences `fibSeq a b` ($F_0 = a, F_1 = b, F_{k+2} = F_k + F_{k+1}$),
     their shifted-row invariance under `Nat.absDiffNextRow`, and Part 1 of Proposition 1
     (`propositionF_fibonacci`) proving that for all relatively prime `a, b : ℕ`, the left edge
     coincides after finitely many initial entries with the periodic sequence `1, 1, 0, 1, 1, 0, …`.
3. **Section 3.3 (`\label{eqFibonacciRatio}`, Fibonacci modulo $2$, and non-fixed-point $\bT$)**:
   - Periodic binary power-series identity `one_add_X_pow_mul_phiF2_of_periodic`, rational
     representations of $\bF, \bF', \bF''$ in `LaurentSeries (ZMod 2)`, their $3$-cycle under
     `Nat.absDiffNextRow`, and fixed-point properties in $\widehat{\mathcal{L}}_2$.
   - Collapse of $\bT = (0, 1, 1, 1, 0, 1, 1, 1, \dots)$ to `0` at row $4$, proof that
     $\widehat{\bT}$ is not a fixed point of $\widehat{\Psi}$, its rational formula
     $\phi(\bT) = X(1 + X + X^2) / (1 + X^4)$, and impossibility of writing $\phi(\bT)$ as
     $P(X) / (1 + X + X^r)$ or $P(X) / (X^r(1 + X) + 1)$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `infinite_squarePrime`, `squarePrimeSeq`, `strictMono_squarePrimeSeq`,
  `isSquarePrime_squarePrimeSeq`, `squarePrimesUpTo100`, `card_squarePrimesUpTo100`,
  `mem_squarePrimesUpTo100_iff`, `theoremGPSP`, `theoremGPSP_subseq`,
  `conjectureRay_mod_four_mem`, `conjectureRay_one_of_uniformity`.
- `scaledTwoPow`, `absDiffNextRow_scaledTwoPow`, `absDiffEntry_scaledTwoPow`,
  `propositionF_two_pow`, `fibSeq`, `absDiffNextRow_fibSeq_succ`,
  `absDiffNextRow_fibSeq_of_le`, `absDiffLeftEdge_fibSeq_add_two`, `fibLeftEdgePattern`,
  `propositionF_fibonacci`.
- `one_add_X_pow_mul_phiF2_of_periodic`, `fibMod2Seq`, `fibMod2Seq1`, `fibMod2Seq2`,
  `absDiffNextRow_fibMod2Seq`, `absDiffNextRow_fibMod2Seq1`, `absDiffNextRow_fibMod2Seq2`,
  `isPGFixedPoint_fibMod2Seq`, `phiF2_fibMod2Seq_laurent`, `phiF2_fibMod2Seq1_laurent`,
  `phiF2_fibMod2Seq2_laurent`.
- `seqT`, `absDiffNextRow_iterate_four_seqT`, `not_isPGFixedPoint_seqT`, `phiF2_seqT_laurent`,
  `not_exists_trinomial_ratio_seqT`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - Section 1 (lines 378--447): `squarePrimeSeq`,
    `mem_squarePrimesUpTo100_iff`, `theoremGPSP`, `theoremGPSP_subseq`.
  - `\label{ConjectureRay}` (lines 572--577): `Nat.ProthGilbreathRayModFourConjecture`,
    `conjectureRay_mod_four_mem`, `conjectureRay_one_of_uniformity`.
  - Section 2 (`\label{SectionFibonacci}`, lines 765--883):
    `absDiffNextRow_scaledTwoPow`, `propositionF_two_pow`, `fibSeq`,
    `absDiffNextRow_fibSeq_succ`, `propositionF_fibonacci`.
  - Section 3.3 (`\label{eqFibonacciRatio}`, lines 949--959, 1084--1151): `fibMod2Seq`,
    `phiF2_fibMod2Seq_laurent`, `phiF2_fibMod2Seq1_laurent`, `phiF2_fibMod2Seq2_laurent`, `seqT`,
    `not_isPGFixedPoint_seqT`, `phiF2_seqT_laurent`, `not_exists_trinomial_ratio_seqT`.

## Formalization notes

None for the theorem and proposition statements formalized in this module.
-/

public section

namespace Papers.arxiv_2307_11776

open Finset PaperLib
open scoped PowerSeries

local notation "ProthGilbreath.IsSquarePrime" => PaperLib.Nat.IsSquarePrime

/-! ### 1. Square-Prime Enumeration, Theorem 1 (`TheoremGPSP`), and Conjecture 1 -/

/-- The set of square-prime natural numbers is infinite. -/
theorem infinite_squarePrime : (Set.ofPred ProthGilbreath.IsSquarePrime).Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hgt, hsp⟩ := PaperLib.Nat.exists_isSquarePrime_gt N
  have hle : n ≤ N := hN hsp
  omega

/-- The strictly increasing enumeration $s_n$ (`0`-indexed) of the square-prime numbers
$S\mathcal{P} = \bigcup_{k \ge 2} \{k^2 p \mid p \text{ prime}\}$. -/
noncomputable def squarePrimeSeq (n : ℕ) : ℕ :=
  Nat.nth ProthGilbreath.IsSquarePrime n

/-- Definitional unfolding of `squarePrimeSeq`. -/
theorem squarePrimeSeq_def (n : ℕ) :
    squarePrimeSeq n = Nat.nth ProthGilbreath.IsSquarePrime n := by rfl

/-- `squarePrimeSeq` is strictly monotone. -/
theorem strictMono_squarePrimeSeq : StrictMono squarePrimeSeq :=
  Nat.nth_strictMono infinite_squarePrime

/-- The range of `squarePrimeSeq` is the set of all square-prime numbers. -/
theorem range_squarePrimeSeq :
    Set.range squarePrimeSeq = {n : ℕ | ProthGilbreath.IsSquarePrime n} :=
  Nat.range_nth_of_infinite infinite_squarePrime

/-- Every value `squarePrimeSeq n` is square-prime. -/
theorem isSquarePrime_squarePrimeSeq (n : ℕ) :
    ProthGilbreath.IsSquarePrime (squarePrimeSeq n) := by
  have hmem : squarePrimeSeq n ∈ Set.range squarePrimeSeq := ⟨n, rfl⟩
  rwa [range_squarePrimeSeq] at hmem

/-- The explicit finite set of the $21$ square-prime numbers in $[1, 100]$ listed in Section 1
(lines 387--390). -/
def squarePrimesUpTo100 : Finset ℕ :=
  {8, 12, 18, 20, 27, 28, 32, 44, 45, 48, 50, 52, 63, 68, 72, 75, 76, 80, 92, 98, 99}

/-- There are exactly `21` square-primes in `squarePrimesUpTo100`. -/
theorem card_squarePrimesUpTo100 : squarePrimesUpTo100.card = 21 := by decide

private def smallPrimes25 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23]

private theorem prime_iff_mem_smallPrimes25 {p : ℕ} (hp : p ≤ 25) :
    p.Prime ↔ p ∈ smallPrimes25 := by
  interval_cases p <;> norm_num [smallPrimes25]

private def isSquarePrimeBounded (n : ℕ) : Bool :=
  ([2, 3, 4, 5, 6, 7] : List ℕ).any fun k ↦ decide (k ^ 2 ∣ n ∧ (n / k ^ 2) ∈ smallPrimes25)

private theorem mem_two_to_seven_iff {k : ℕ} :
    k ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) ↔ 2 ≤ k ∧ k < 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem isSquarePrime_iff_bounded {n : ℕ} (hn : n ≤ 100) :
    ProthGilbreath.IsSquarePrime n ↔ isSquarePrimeBounded n = true := by
  rw [PaperLib.Nat.isSquarePrime_iff]
  dsimp only [isSquarePrimeBounded]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hk_lt : k < 8 := by
      have hp2 := hp.two_le
      nlinarith
    have hp_le : p ≤ 25 := by
      have hk4 : 4 ≤ k ^ 2 := by nlinarith
      nlinarith
    refine ⟨k, mem_two_to_seven_iff.mpr ⟨hk, hk_lt⟩,
      decide_eq_true_eq.mpr ⟨dvd_mul_left _ _, ?_⟩⟩
    rw [Nat.mul_div_cancel p (pow_pos (by omega) 2)]
    exact (prime_iff_mem_smallPrimes25 hp_le).mp hp
  · rintro ⟨k, hk_mem, hdec⟩
    obtain ⟨hk, _⟩ := mem_two_to_seven_iff.mp hk_mem
    obtain ⟨hdvd, hmem_p⟩ := decide_eq_true_eq.mp hdec
    have hq_le : n / k ^ 2 ≤ 25 := by
      have hk4 : 4 ≤ k ^ 2 := by nlinarith
      exact (Nat.div_le_div_right hn).trans (Nat.div_le_of_le_mul (by omega))
    refine ⟨n / k ^ 2, k, (prime_iff_mem_smallPrimes25 hq_le).mpr hmem_p, hk, ?_⟩
    exact (Nat.div_mul_cancel hdvd).symm

/-- Exact characterization of the square-prime numbers `≤ 100` (lines 387--390). -/
theorem mem_squarePrimesUpTo100_iff {n : ℕ} :
    n ∈ squarePrimesUpTo100 ↔ n ≤ 100 ∧ ProthGilbreath.IsSquarePrime n := by
  by_cases hn : n ≤ 100
  · rw [isSquarePrime_iff_bounded hn]
    have hfin : ∀ m ∈ Finset.range 101,
        (m ∈ squarePrimesUpTo100 ↔ isSquarePrimeBounded m = true) := by decide
    simpa [hn] using hfin n (Finset.mem_range.mpr (by omega))
  · refine ⟨fun hmem ↦ ?_, fun ⟨hle, _⟩ ↦ absurd hle hn⟩
    have hle : ∀ m ∈ squarePrimesUpTo100, m ≤ 100 := by decide
    exact absurd (hle n hmem) hn

/-- `\label{TheoremGPSP}` (Theorem 1): there exists a strictly increasing sequence `A : ℕ → ℕ` of
square-prime numbers such that every odd row on the left edge of its Proth--Gilbreath triangle
equals `1`. -/
theorem theoremGPSP :
    ∃ A : ℕ → ℕ, StrictMono A ∧ (∀ n, ProthGilbreath.IsSquarePrime (A n)) ∧
      ∀ k, Nat.absDiffLeftEdge A (2 * k + 1) = 1 :=
  ProthGilbreath.exists_strictMono_squarePrime_absDiffLeftEdge_odd_eq_one

/-- `\label{TheoremGPSP}` (subsequence formulation): there exists a strictly increasing index map
`φ : ℕ → ℕ` extracting an infinite subsequence `n ↦ squarePrimeSeq (φ n)` of the ordered sequence
of square-primes whose Proth--Gilbreath left edge has `1` at every odd row. -/
theorem theoremGPSP_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, Nat.absDiffLeftEdge (fun n ↦ squarePrimeSeq (φ n)) (2 * k + 1) = 1 := by
  classical
  obtain ⟨A, hA_mono, hA_sp, hA_edge⟩ := theoremGPSP
  have hex : ∀ n : ℕ, ∃ m : ℕ, squarePrimeSeq m = A n := by
    intro n
    have hmem : A n ∈ Set.range squarePrimeSeq := by
      rw [range_squarePrimeSeq]
      exact hA_sp n
    exact hmem
  let φ : ℕ → ℕ := fun n ↦ Classical.choose (hex n)
  have hφ_eq : ∀ n : ℕ, squarePrimeSeq (φ n) = A n := fun n ↦ Classical.choose_spec (hex n)
  refine ⟨φ, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · apply strictMono_squarePrimeSeq.lt_iff_lt.mp
    rw [hφ_eq i, hφ_eq j]
    exact hA_mono hij
  · have hfun : (fun n ↦ squarePrimeSeq (φ n)) = A := funext hφ_eq
    rw [hfun]
    exact hA_edge k

/-- Unconditional modulo-`4` half of `\label{ConjectureRay}`
(`Nat.ProthGilbreathRayModFourConjecture`): every entry `Nat.absDiffRay (Nat.nth Nat.Prime) r k` on
an interior ray `r ≥ 1` at row `k ≥ 1` is congruent to `0` or `2` modulo `4`. -/
theorem conjectureRay_mod_four_mem {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    Nat.absDiffRay (Nat.nth Nat.Prime) r k % 4 ∈ ({0, 2} : Set ℕ) :=
  Nat.absDiffRay_nth_prime_mod_four_mem hr hk

/-- Conditional ray-`1` linkage for `\label{ConjectureRay}`: under `Nat.ProthGilbreathConjecture`
and `Nat.ProthGilbreathRayUniformityConjecture`, the first interior ray `r = 1` satisfies the
limiting density-`1/2` statement of `Nat.ProthGilbreathRayModFourConjecture`. -/
theorem conjectureRay_one_of_uniformity (hPG : Nat.ProthGilbreathConjecture)
    (hUnif : Nat.ProthGilbreathRayUniformityConjecture) :
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      Nat.absDiffRay (Nat.nth Nat.Prime) 1 k % 4 ∈ ({0, 2} : Set ℕ)) ∧
    ∀ d ∈ ({0, 2} : Set ℕ),
      Filter.Tendsto
        (fun n : ℕ ↦
          (((Finset.Ico 1 (n + 1)).filter fun k ↦
            Nat.absDiffRay (Nat.nth Nat.Prime) 1 k % 4 = d).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) :=
  Nat.prothGilbreathRayModFourConjecture_one_of_uniformity hPG hUnif

/-! ### 2. Powers of Two, Fibonacci Triangles, and Proposition 1 (`PropositionF`) -/

/-- The geometric sequence $k \mapsto a \cdot 2^k$ of Section 2 (lines 770--774). -/
def scaledTwoPow (a k : ℕ) : ℕ :=
  a * 2 ^ k

theorem scaledTwoPow_apply (a k : ℕ) : scaledTwoPow a k = a * 2 ^ k := by rfl

/-- Every scaled power-of-two sequence `scaledTwoPow a` is an exact fixed point of
`Nat.absDiffNextRow` (lines 771--773). -/
theorem absDiffNextRow_scaledTwoPow (a : ℕ) :
    Nat.absDiffNextRow (scaledTwoPow a) = scaledTwoPow a := by
  ext k
  rw [Nat.absDiffNextRow_apply, scaledTwoPow_apply, scaledTwoPow_apply]
  have h2 : a * 2 ^ (k + 1) = a * 2 ^ k + a * 2 ^ k := by ring
  rw [h2, Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- Every row `j` of the Proth--Gilbreath triangle generated by `scaledTwoPow a` reproduces
`scaledTwoPow a`. -/
theorem absDiffEntry_scaledTwoPow (a j k : ℕ) :
    Nat.absDiffEntry (scaledTwoPow a) j k = a * 2 ^ k := by
  rw [← Nat.absDiffNextRow_iterate]
  have hiter : (Nat.absDiffNextRow^[j]) (scaledTwoPow a) = scaledTwoPow a :=
    Function.IsFixedPt.iterate (absDiffNextRow_scaledTwoPow a) j
  rw [hiter, scaledTwoPow_apply]

/-- For `a = 0`, the Proth--Gilbreath triangle of `scaledTwoPow 0` vanishes identically (line 774).
-/
theorem absDiffEntry_scaledTwoPow_zero (j k : ℕ) :
    Nat.absDiffEntry (scaledTwoPow 0) j k = 0 := by
  rw [absDiffEntry_scaledTwoPow, zero_mul]

/-- `\label{PropositionF}` (Part 2, lines 881--882): if the initial row is $1, 2, 2^2, 2^3, \dots$,
every entry on the left edge of the Proth--Gilbreath triangle equals `1`. -/
theorem propositionF_two_pow (j : ℕ) :
    Nat.absDiffLeftEdge (fun k : ℕ ↦ 2 ^ k) j = 1 := by
  have heq : (fun k : ℕ ↦ 2 ^ k) = scaledTwoPow 1 := by
    ext k
    simp [scaledTwoPow]
  rw [heq, Nat.absDiffLeftEdge_def, absDiffEntry_scaledTwoPow, pow_zero, mul_one]

/-- Generalized Fibonacci sequence `fibSeq a b` with initial values $F_0 = a$, $F_1 = b$ and
recurrence $F_{k+2} = F_k + F_{k+1}$ (Section 2, lines 814--822). -/
def fibSeq (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | k + 2 => fibSeq a b k + fibSeq a b (k + 1)

@[simp, grind =]
theorem fibSeq_zero (a b : ℕ) : fibSeq a b 0 = a := by rfl

@[simp, grind =]
theorem fibSeq_one (a b : ℕ) : fibSeq a b 1 = b := by rfl

@[simp, grind =]
theorem fibSeq_add_two (a b k : ℕ) :
    fibSeq a b (k + 2) = fibSeq a b k + fibSeq a b (k + 1) := by rfl

private def HasShiftedDiffLaw (u : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, Nat.dist (u (k + 2)) (u (k + 1)) = u k

private theorem hasShiftedDiffLaw_fibSeq (a b : ℕ) : HasShiftedDiffLaw (fibSeq a b) := by
  intro k
  rw [fibSeq_add_two, Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_add_left _ _),
    Nat.add_sub_cancel]

private theorem HasShiftedDiffLaw.absDiffNextRow_succ {u : ℕ → ℕ} (hu : HasShiftedDiffLaw u)
    (k : ℕ) : Nat.absDiffNextRow u (k + 1) = u k := by
  rw [Nat.absDiffNextRow_apply]
  exact hu k

private theorem HasShiftedDiffLaw.absDiffNextRow {u : ℕ → ℕ} (hu : HasShiftedDiffLaw u) :
    HasShiftedDiffLaw (Nat.absDiffNextRow u) := by
  intro k
  cases k with
  | zero =>
    rw [hu.absDiffNextRow_succ 1, hu.absDiffNextRow_succ 0, ← Nat.absDiffNextRow_apply]
  | succ m =>
    rw [hu.absDiffNextRow_succ (m + 2), hu.absDiffNextRow_succ (m + 1), hu m,
      hu.absDiffNextRow_succ m]

private theorem hasShiftedDiffLaw_iterate_fibSeq (a b j : ℕ) :
    HasShiftedDiffLaw (Nat.absDiffNextRow^[j] (fibSeq a b)) := by
  induction j with
  | zero => exact hasShiftedDiffLaw_fibSeq a b
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.absDiffNextRow

/-- Shifted-row action of `Nat.absDiffNextRow` on `fibSeq a b` (`\label{eqFibonacciRow}`,
lines 815--822): from index `1` onward, `Nat.absDiffNextRow (fibSeq a b)` reproduces `fibSeq a b`
shifted right by `1`. -/
theorem absDiffNextRow_fibSeq_succ (a b k : ℕ) :
    Nat.absDiffNextRow (fibSeq a b) (k + 1) = fibSeq a b k :=
  (hasShiftedDiffLaw_fibSeq a b).absDiffNextRow_succ k

/-- When `a ≤ b`, `Nat.absDiffNextRow (fibSeq a b)` equals `fibSeq (b - a) a`. -/
theorem absDiffNextRow_fibSeq_of_le {a b : ℕ} (hab : a ≤ b) :
    Nat.absDiffNextRow (fibSeq a b) = fibSeq (b - a) a := by
  have hpair : ∀ k : ℕ,
      Nat.absDiffNextRow (fibSeq a b) k = fibSeq (b - a) a k ∧
        Nat.absDiffNextRow (fibSeq a b) (k + 1) = fibSeq (b - a) a (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Nat.absDiffNextRow_apply, fibSeq_zero, fibSeq_one, fibSeq_zero, Nat.dist_comm,
          Nat.dist_eq_sub_of_le hab]
      · rw [absDiffNextRow_fibSeq_succ, fibSeq_zero, fibSeq_one]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [absDiffNextRow_fibSeq_succ, fibSeq_add_two]
      cases m with
      | zero =>
        rw [fibSeq_one, fibSeq_zero, fibSeq_one, Nat.sub_add_cancel hab]
      | succ n =>
        have h1 := ih.1
        have h2 := ih.2
        rw [absDiffNextRow_fibSeq_succ] at h1 h2
        rw [fibSeq_add_two, ← h1, ← h2]
  exact funext fun k ↦ (hpair k).1

/-- Left-edge absolute-difference recurrence for `fibSeq a b`: for every `j : ℕ`,
`d_0^{(j + 2)} = |d_0^{(j + 1)} - d_0^{(j)}|`. -/
theorem absDiffLeftEdge_fibSeq_add_two (a b j : ℕ) :
    Nat.absDiffLeftEdge (fibSeq a b) (j + 2) =
      Nat.dist (Nat.absDiffLeftEdge (fibSeq a b) (j + 1))
        (Nat.absDiffLeftEdge (fibSeq a b) j) := by
  have hcol1 : ∀ m : ℕ,
      (Nat.absDiffNextRow^[m + 1] (fibSeq a b)) 1 = Nat.absDiffLeftEdge (fibSeq a b) m := by
    intro m
    have hlaw := (hasShiftedDiffLaw_iterate_fibSeq a b m).absDiffNextRow_succ 0
    rw [Function.iterate_succ_apply', hlaw, Nat.absDiffNextRow_iterate, Nat.absDiffLeftEdge_def]
  rw [Nat.absDiffLeftEdge_def, ← Nat.absDiffNextRow_iterate, Function.iterate_succ_apply',
    Nat.absDiffNextRow_apply, hcol1 j, Nat.absDiffNextRow_iterate, ← Nat.absDiffLeftEdge_def,
    Nat.dist_comm]

private theorem coprime_dist_left {x y : ℕ} (h : Nat.Coprime x y) :
    Nat.Coprime (Nat.dist y x) x := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  set d : ℕ := Nat.gcd (Nat.dist y x) x
  have hd1 : d ∣ Nat.dist y x := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ x := Nat.gcd_dvd_right _ _
  have hdy : d ∣ y := by
    rcases le_total x y with hle | hle
    · have hd_sub : d ∣ y - x := by
        rwa [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hd1
      have hsum : y = x + (y - x) := by omega
      rw [hsum]
      exact dvd_add hd2 hd_sub
    · have hd_sub : d ∣ x - y := by
        rwa [Nat.dist_eq_sub_of_le hle] at hd1
      have hsum : y + (x - y) = x := by omega
      have hd_tot : d ∣ y + (x - y) := by rwa [hsum]
      exact (Nat.dvd_add_left hd_sub).mp hd_tot
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact Nat.dvd_gcd hd2 hdy

private theorem coprime_absDiffLeftEdge_fibSeq {a b : ℕ} (hab : Nat.Coprime a b) :
    ∀ j : ℕ, Nat.Coprime (Nat.absDiffLeftEdge (fibSeq a b) (j + 1))
      (Nat.absDiffLeftEdge (fibSeq a b) j)
  | 0 => by
    rw [Nat.absDiffLeftEdge_succ, Nat.absDiffLeftEdge_def, Nat.absDiffEntry_zero,
      Nat.absDiffEntry_zero, fibSeq_zero, fibSeq_one]
    exact coprime_dist_left hab
  | j + 1 => by
    rw [absDiffLeftEdge_fibSeq_add_two, Nat.dist_comm]
    exact coprime_dist_left (coprime_absDiffLeftEdge_fibSeq hab j)

private theorem exists_adjacent_ones_of_dist_rec (L : ℕ → ℕ)
    (hrec : ∀ j : ℕ, L (j + 2) = Nat.dist (L (j + 1)) (L j))
    (hcop : ∀ j : ℕ, Nat.Coprime (L (j + 1)) (L j)) :
    ∃ j₀ : ℕ, L j₀ = 1 ∧ L (j₀ + 1) = 1 := by
  suffices hmain : ∀ M j : ℕ, max (L j) (L (j + 1)) ≤ M →
      ∃ j₀ : ℕ, L j₀ = 1 ∧ L (j₀ + 1) = 1 from
    hmain (max (L 0) (L 1)) 0 le_rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro j hM
    rcases le_or_gt (max (L j) (L (j + 1))) 1 with hle1 | hgt1
    · have hj0 : L j ≤ 1 := (le_max_left _ _).trans hle1
      have hj1 : L (j + 1) ≤ 1 := (le_max_right _ _).trans hle1
      have hnot00 : ¬ (L j = 0 ∧ L (j + 1) = 0) := by
        rintro ⟨h0, h1⟩
        have hc := hcop j
        rw [h0, h1, Nat.coprime_zero_left] at hc
        omega
      interval_cases hLj : L j <;> interval_cases hLj1 : L (j + 1)
      · exact absurd ⟨rfl, rfl⟩ hnot00
      · refine ⟨j + 1, hLj1, ?_⟩
        rw [show j + 1 + 1 = j + 2 by omega, hrec j, hLj1, hLj]
        rfl
      · refine ⟨j + 2, ?_, ?_⟩
        · rw [hrec j, hLj1, hLj]
          rfl
        · rw [show j + 2 + 1 = (j + 1) + 2 by omega, hrec (j + 1), hrec j, hLj1, hLj]
          rfl
      · exact ⟨j, hLj, hLj1⟩
    · have hne : L j ≠ L (j + 1) := by
        intro heq
        have hc := hcop j
        rw [← heq, Nat.coprime_self] at hc
        rw [← heq, hc, max_self] at hgt1
        omega
      have hLj_pos : 1 ≤ L j := by
        by_contra h0
        have hz : L j = 0 := by omega
        have hc := hcop j
        rw [hz, Nat.coprime_zero_right] at hc
        rw [hz, hc] at hgt1
        omega
      have hLj1_pos : 1 ≤ L (j + 1) := by
        by_contra h0
        have hz : L (j + 1) = 0 := by omega
        have hc := hcop j
        rw [hz, Nat.coprime_zero_left] at hc
        rw [hz, hc] at hgt1
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep1 : L (j + 2) = L (j + 1) - L j := by
          rw [hrec j, Nat.dist_comm, Nat.dist_eq_sub_of_le hlt.le]
        have hstep2 : L (j + 3) = L j := by
          rw [show j + 3 = (j + 1) + 2 by omega, hrec (j + 1), hstep1,
            Nat.dist_eq_sub_of_le (by omega)]
          omega
        let M' : ℕ := max (L (j + 2)) (L (j + 3))
        have hM'_lt : M' < M := by
          dsimp only [M']
          rw [hstep1, hstep2]
          have hmax : max (L j) (L (j + 1)) = L (j + 1) := max_eq_right hlt.le
          omega
        exact ih M' hM'_lt (j + 2) le_rfl
      · have hstep1 : L (j + 2) = L j - L (j + 1) := by
          rw [hrec j, Nat.dist_eq_sub_of_le hgt.le]
        let M' : ℕ := max (L (j + 1)) (L (j + 2))
        have hM'_lt : M' < M := by
          dsimp only [M']
          rw [hstep1]
          have hmax : max (L j) (L (j + 1)) = L j := max_eq_left hgt.le
          omega
        exact ih M' hM'_lt (j + 1) le_rfl

/-- The periodic sequence $1, 1, 0, 1, 1, 0, \dots$ appearing on the left edge of relatively prime
Fibonacci Proth--Gilbreath triangles (`\label{PropositionF}`, Part 1). -/
def fibLeftEdgePattern (m : ℕ) : ℕ :=
  if m % 3 = 2 then 0 else 1

@[simp, grind =]
theorem fibLeftEdgePattern_zero : fibLeftEdgePattern 0 = 1 := by decide

@[simp, grind =]
theorem fibLeftEdgePattern_one : fibLeftEdgePattern 1 = 1 := by decide

@[simp, grind =]
theorem fibLeftEdgePattern_two : fibLeftEdgePattern 2 = 0 := by decide

/-- `fibLeftEdgePattern` is periodic of period `3`. -/
theorem periodic_fibLeftEdgePattern : Function.Periodic fibLeftEdgePattern 3 := by
  intro m
  simp [fibLeftEdgePattern]

/-- `\label{PropositionF}` (Part 1, lines 875--880): for any non-negative relatively prime integers
`a, b`, the left edge of the Proth--Gilbreath triangle generated by `fibSeq a b`, after dropping a
finite prefix of length `j₀`, coincides identically with `1, 1, 0, 1, 1, 0, …`
(`fibLeftEdgePattern`), and hence satisfies
`PiNat.ShiftTailEquiv (Nat.absDiffLeftEdge (fibSeq a b)) fibLeftEdgePattern`. -/
theorem propositionF_fibonacci {a b : ℕ} (hab : Nat.Coprime a b) :
    (∃ j₀ : ℕ, ∀ m : ℕ, Nat.absDiffLeftEdge (fibSeq a b) (j₀ + m) = fibLeftEdgePattern m) ∧
      PiNat.ShiftTailEquiv (Nat.absDiffLeftEdge (fibSeq a b)) fibLeftEdgePattern := by
  obtain ⟨j₀, hj₀0, hj₀1⟩ := exists_adjacent_ones_of_dist_rec (Nat.absDiffLeftEdge (fibSeq a b))
    (absDiffLeftEdge_fibSeq_add_two a b) (coprime_absDiffLeftEdge_fibSeq hab)
  have htail : ∀ m : ℕ, Nat.absDiffLeftEdge (fibSeq a b) (j₀ + m) = fibLeftEdgePattern m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | n
      · simpa using hj₀0
      · simpa using hj₀1
      · rw [show j₀ + (0 + 1 + 1) = j₀ + 2 by omega, absDiffLeftEdge_fibSeq_add_two, hj₀1, hj₀0]
        rfl
      · have h1 := ih (n + 1) (by omega)
        have h2 := ih (n + 2) (by omega)
        rw [show j₀ + (n + 1 + 1 + 1) = (j₀ + n + 1) + 2 by omega,
          absDiffLeftEdge_fibSeq_add_two,
          show j₀ + n + 1 + 1 = j₀ + (n + 2) by omega,
          show j₀ + n + 1 = j₀ + (n + 1) by omega,
          h2, h1, show n + 1 + 1 + 1 = n + 3 by omega, periodic_fibLeftEdgePattern n]
        have hmod : n % 3 < 3 := Nat.mod_lt n (by omega)
        have hm1 : (n + 1) % 3 = (n % 3 + 1) % 3 := Nat.add_mod n 1 3
        have hm2 : (n + 2) % 3 = (n % 3 + 2) % 3 := Nat.add_mod n 2 3
        dsimp only [fibLeftEdgePattern]
        rw [hm1, hm2]
        interval_cases n % 3 <;> decide
  exact ⟨⟨j₀, htail⟩,
    piNat_shiftTailEquiv_iff_exists_add.mpr ⟨j₀, 0, fun m ↦ by simpa using htail m⟩⟩

/-! ### 3. Section 3.3: Periodic Binary Power Series, Fibonacci Modulo 2, and $\bT$ -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem poly_zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  rw [show (2 : Polynomial (ZMod 2)) = 1 + 1 by norm_num]
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, zmod2_add_self]

/-- General periodic-series identity over $\mathbb{F}_2$: for any `p`-periodic sequence `u : ℕ → ℕ`,
multiplying `phiF2 u` by `1 + X^p` yields its period polynomial $\sum_{i < p} u_i X^i$. -/
theorem one_add_X_pow_mul_phiF2_of_periodic {u : ℕ → ℕ} {p : ℕ}
    (hper : ∀ k : ℕ, u (k + p) = u k) :
    (1 + PowerSeries.X ^ p) * phiF2 u =
      (((∑ i ∈ Finset.range p, Polynomial.monomial i (u i : ZMod 2) : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧)) := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_phiF2, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply,
    map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rcases lt_or_ge n p with hnp | hpn
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hnp), add_zero,
      Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [hin]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hnp) hnot
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hpn, coeff_phiF2]
    have hsub : n - p + p = n := Nat.sub_add_cancel hpn
    have hu_eq : u n = u (n - p) := by
      have := hper (n - p)
      rwa [hsub] at this
    rw [hu_eq, zmod2_add_self]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    have hne : i ≠ n := by omega
    simp [hne]

/-- Periodic binary Fibonacci sequence $\bF = (0, 1, 1, 0, 1, 1, \dots)$ (lines 950, 1086). -/
def fibMod2Seq (k : ℕ) : ℕ :=
  if k % 3 = 0 then 0 else 1

theorem fibMod2Seq_apply (k : ℕ) : fibMod2Seq k = if k % 3 = 0 then 0 else 1 := by rfl

/-- Shifted periodic binary Fibonacci sequence $\bF' = (1, 0, 1, 1, 0, 1, \dots)$ (line 1095). -/
def fibMod2Seq1 (k : ℕ) : ℕ :=
  if k % 3 = 1 then 0 else 1

/-- Twice-shifted periodic binary Fibonacci sequence $\bF'' = (1, 1, 0, 1, 1, 0, \dots)$
(line 1098). -/
def fibMod2Seq2 (k : ℕ) : ℕ :=
  if k % 3 = 2 then 0 else 1

/-- `fibMod2Seq` is a binary sequence in $\mathcal{L}_2$. -/
theorem isBinary_fibMod2Seq : IsBinary fibMod2Seq :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [fibMod2Seq]
    split_ifs <;> omega

/-- `fibMod2Seq1` is a binary sequence in $\mathcal{L}_2$. -/
theorem isBinary_fibMod2Seq1 : IsBinary fibMod2Seq1 :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [fibMod2Seq1]
    split_ifs <;> omega

/-- `fibMod2Seq2` is a binary sequence in $\mathcal{L}_2$. -/
theorem isBinary_fibMod2Seq2 : IsBinary fibMod2Seq2 :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [fibMod2Seq2]
    split_ifs <;> omega

/-- `Nat.absDiffNextRow` maps $\bF$ to $\bF'$. -/
theorem absDiffNextRow_fibMod2Seq : Nat.absDiffNextRow fibMod2Seq = fibMod2Seq1 := by
  ext k
  rw [Nat.absDiffNextRow_apply]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 3 = (k % 3 + 1) % 3 := Nat.add_mod k 1 3
  dsimp only [fibMod2Seq, fibMod2Seq1]
  rw [hk1]
  interval_cases k % 3 <;> decide

/-- `Nat.absDiffNextRow` maps $\bF'$ to $\bF''$. -/
theorem absDiffNextRow_fibMod2Seq1 : Nat.absDiffNextRow fibMod2Seq1 = fibMod2Seq2 := by
  ext k
  rw [Nat.absDiffNextRow_apply]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 3 = (k % 3 + 1) % 3 := Nat.add_mod k 1 3
  dsimp only [fibMod2Seq1, fibMod2Seq2]
  rw [hk1]
  interval_cases k % 3 <;> decide

/-- `Nat.absDiffNextRow` maps $\bF''$ back to $\bF$, closing the `3`-row cycle modulo `2`
(lines 1102--1103). -/
theorem absDiffNextRow_fibMod2Seq2 : Nat.absDiffNextRow fibMod2Seq2 = fibMod2Seq := by
  ext k
  rw [Nat.absDiffNextRow_apply]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 3 = (k % 3 + 1) % 3 := Nat.add_mod k 1 3
  dsimp only [fibMod2Seq2, fibMod2Seq]
  rw [hk1]
  interval_cases k % 3 <;> decide

/-- $\widehat{\bF}$ is a fixed point of $\widehat{\Psi}$ (line 1090). -/
theorem isPGFixedPoint_fibMod2Seq : IsPGFixedPoint fibMod2Seq := by
  rw [isPGFixedPoint_iff, absDiffNextRow_fibMod2Seq, piNat_shiftTailEquiv_iff_exists_add]
  refine ⟨1, 0, fun k ↦ ?_⟩
  dsimp only [fibMod2Seq1, fibMod2Seq]
  rw [show 1 + k = k + 1 by omega, zero_add]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 3 = (k % 3 + 1) % 3 := Nat.add_mod k 1 3
  rw [hk1]
  interval_cases k % 3 <;> decide

private theorem poly_one_add_X_cube_fac :
    (1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) =
      (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) := by
  calc (1 + Polynomial.X ^ 3 : Polynomial (ZMod 2))
      = (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) -
          2 * (Polynomial.X + Polynomial.X ^ 2) := by ring
    _ = (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) := by
        rw [poly_zmod2_two_eq_zero]; ring

private theorem one_add_X_cube_mul_phiF2_fibMod2Seq :
    (1 + PowerSeries.X ^ 3) * phiF2 fibMod2Seq =
      (((Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧)) := by
  rw [one_add_X_pow_mul_phiF2_of_periodic (p := 3) (fun k ↦ by simp [fibMod2Seq])]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (fibMod2Seq 0 : ZMod 2) = 0 := by decide
  have h1 : (fibMod2Seq 1 : ZMod 2) = 1 := by decide
  have h2 : (fibMod2Seq 2 : ZMod 2) = 1 := by decide
  rw [h0, h1, h2, map_zero, zero_add, Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.monomial_one_right_eq_X_pow, pow_one]

/-- Nonzeroness of `1 + X^p` in `LaurentSeries (ZMod 2)` for `1 ≤ p`. -/
theorem one_add_X_pow_laurent_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    (((1 + Polynomial.X ^ p : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
      LaurentSeries (ZMod 2)) ≠ 0 := by
  cases p with
  | zero => omega
  | succ m =>
    intro h0
    have hps := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    have hp0 := Polynomial.coe_eq_zero_iff.mp hps
    have hev := congrArg (Polynomial.eval 0) hp0
    simp at hev

/-- Nonzeroness of `1 + X + X^r` in `LaurentSeries (ZMod 2)` for all `r : ℕ`. -/
theorem one_add_X_add_X_pow_laurent_ne_zero (r : ℕ) :
    (((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
      LaurentSeries (ZMod 2)) ≠ 0 := by
  intro h0
  have hps := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  exact one_add_X_add_X_pow_poly_ne_zero r (Polynomial.coe_eq_zero_iff.mp hps)

/-- Equation `\label{eqFibonacciRatio}` (lines 955--959): in `LaurentSeries (ZMod 2)`,
$\phi(\bF) = (X + X^2) / (1 + X^3) = X / (1 + X + X^2)$. -/
theorem phiF2_fibMod2Seq_laurent :
    (phiF2 fibMod2Seq : LaurentSeries (ZMod 2)) =
        (((Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∧
      (phiF2 fibMod2Seq : LaurentSeries (ZMod 2)) =
        (((Polynomial.X : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) := by
  have hden3 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 3)
  have hden2 := one_add_X_add_X_pow_laurent_ne_zero 2
  have hfirst : (phiF2 fibMod2Seq : LaurentSeries (ZMod 2)) =
      (((Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
        LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden3, mul_comm, ← map_mul]
    congr 1
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
      one_add_X_cube_mul_phiF2_fibMod2Seq
  refine ⟨hfirst, ?_⟩
  rw [hfirst, div_eq_div_iff hden3 hden2, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul, poly_one_add_X_cube_fac]
  congr 2
  ring

/-- Series identity for $\bF'$ (line 1096): $\phi(\bF') = (1 + X) / (1 + X + X^2)$. -/
theorem phiF2_fibMod2Seq1_laurent :
    (phiF2 fibMod2Seq1 : LaurentSeries (ZMod 2)) =
      (((1 + Polynomial.X : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  have hden3 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 3)
  have hden2 := one_add_X_add_X_pow_laurent_ne_zero 2
  have hps3 : (1 + PowerSeries.X ^ 3) * phiF2 fibMod2Seq1 =
      (((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧)) := by
    rw [one_add_X_pow_mul_phiF2_of_periodic (p := 3) (fun k ↦ by simp [fibMod2Seq1])]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (fibMod2Seq1 0 : ZMod 2) = 1 := by decide
    have h1 : (fibMod2Seq1 1 : ZMod 2) = 0 := by decide
    have h2 : (fibMod2Seq1 2 : ZMod 2) = 1 := by decide
    rw [h0, h1, h2, map_zero, add_zero, Polynomial.monomial_zero_left, Polynomial.C_1,
      Polynomial.monomial_one_right_eq_X_pow]
  have hdiv3 : (phiF2 fibMod2Seq1 : LaurentSeries (ZMod 2)) =
      (((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden3, mul_comm, ← map_mul]
    congr 1
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hps3
  rw [hdiv3, div_eq_div_iff hden3 hden2, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul, poly_one_add_X_cube_fac]
  congr 2
  calc (1 + Polynomial.X ^ 2) * (1 + Polynomial.X + Polynomial.X ^ 2)
      = (1 + Polynomial.X) * ((1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2)) -
          2 * Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) := by ring
    _ = (1 + Polynomial.X) * ((1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2)) := by
        rw [poly_zmod2_two_eq_zero]; ring

/-- Series identity for $\bF''$ (line 1099): $\phi(\bF'') = 1 / (1 + X + X^2)$. -/
theorem phiF2_fibMod2Seq2_laurent :
    (phiF2 fibMod2Seq2 : LaurentSeries (ZMod 2)) =
      (((1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  have hden3 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 3)
  have hden2 := one_add_X_add_X_pow_laurent_ne_zero 2
  have hps3 : (1 + PowerSeries.X ^ 3) * phiF2 fibMod2Seq2 =
      (((1 + Polynomial.X : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧)) := by
    rw [one_add_X_pow_mul_phiF2_of_periodic (p := 3) (fun k ↦ by simp [fibMod2Seq2])]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (fibMod2Seq2 0 : ZMod 2) = 1 := by decide
    have h1 : (fibMod2Seq2 1 : ZMod 2) = 1 := by decide
    have h2 : (fibMod2Seq2 2 : ZMod 2) = 0 := by decide
    rw [h0, h1, h2, map_zero, add_zero, Polynomial.monomial_zero_left, Polynomial.C_1,
      Polynomial.monomial_one_right_eq_X_pow, pow_one]
  have hdiv3 : (phiF2 fibMod2Seq2 : LaurentSeries (ZMod 2)) =
      (((1 + Polynomial.X : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden3, mul_comm, ← map_mul]
    congr 1
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hps3
  rw [hdiv3, div_eq_div_iff hden3 hden2, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul, poly_one_add_X_cube_fac]
  congr 2
  ring

/-- The period-`4` binary sequence $\bT = (0, 1, 1, 1, 0, 1, 1, 1, \dots)$ of Section 3.3
(line 1108). -/
def seqT (k : ℕ) : ℕ :=
  if k % 4 = 0 then 0 else 1

/-- `seqT` is a binary sequence in $\mathcal{L}_2$. -/
theorem isBinary_seqT : IsBinary seqT :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [seqT]
    split_ifs <;> omega

/-- Starting at generation `4`, every Proth--Gilbreath row generated by `seqT` vanishes identically
(lines 1118--1128). -/
theorem absDiffNextRow_iterate_four_seqT :
    (Nat.absDiffNextRow^[4] seqT) = fun _ : ℕ ↦ 0 := by
  ext k
  rw [Nat.absDiffNextRow_iterate,
    Nat.absDiffEntry_eq_val_sum_choose (fun m _ _ ↦ isBinary_iff.mp isBinary_seqT m)]
  have hsum : (∑ i ∈ Finset.range 5, ((Nat.choose 4 i : ℕ) : ZMod 2) * (seqT (k + i) : ZMod 2)) =
      (seqT k : ZMod 2) + (seqT (k + 4) : ZMod 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : ((Nat.choose 4 0 : ℕ) : ZMod 2) = 1 := by decide
    have hc1 : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
    have hc2 : ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
    have hc3 : ((Nat.choose 4 3 : ℕ) : ZMod 2) = 0 := by decide
    have hc4 : ((Nat.choose 4 4 : ℕ) : ZMod 2) = 1 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, Nat.add_zero]
    ring
  have hper : seqT (k + 4) = seqT k := by
    simp [seqT]
  rw [hsum, hper, zmod2_add_self]
  decide

/-- $\widehat{\bT}$ is not a fixed point of $\widehat{\Psi}$ (line 1129). -/
theorem not_isPGFixedPoint_seqT : ¬ IsPGFixedPoint seqT := by
  intro hfp
  have h4 : IsLeapFixedPoint 4 seqT := hfp.isLeapFixedPoint 4
  rw [isLeapFixedPoint_iff, absDiffNextRow_iterate_four_seqT,
    piNat_shiftTailEquiv_iff_exists_add] at h4
  obtain ⟨_, n, hmn⟩ := h4
  have h1 : seqT (4 * (n + 1) + 1) = 1 := by
    dsimp only [seqT]
    have hmod : (4 * (n + 1) + 1) % 4 = 1 := by omega
    rw [hmod]
    decide
  have h0 := hmn (4 * (n + 1) + 1 - n)
  rw [show n + (4 * (n + 1) + 1 - n) = 4 * (n + 1) + 1 by omega] at h0
  omega

/-- Rational series formula for $\bT$ (lines 1131--1136):
$\phi(\bT) = X(1 + X + X^2) / (1 + X^4)$ in `LaurentSeries (ZMod 2)`. -/
theorem phiF2_seqT_laurent :
    (phiF2 seqT : LaurentSeries (ZMod 2)) =
      (((Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  have hden := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 4)
  have hps4 : (1 + PowerSeries.X ^ 4) * phiF2 seqT =
      (((Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧)) := by
    rw [one_add_X_pow_mul_phiF2_of_periodic (p := 4) (fun k ↦ by simp [seqT])]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (seqT 0 : ZMod 2) = 0 := by decide
    have h1 : (seqT 1 : ZMod 2) = 1 := by decide
    have h2 : (seqT 2 : ZMod 2) = 1 := by decide
    have h3 : (seqT 3 : ZMod 2) = 1 := by decide
    rw [h0, h1, h2, h3, map_zero, zero_add, Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_one_right_eq_X_pow, pow_one]
    ring
  rw [eq_div_iff hden, mul_comm, ← map_mul]
  congr 1
  simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hps4

/-- As stated on lines 1148--1150, $\phi(\bT)$ cannot be written as $P(X) / (1 + X + X^r)$ or
$P(X) / (X^r(1 + X) + 1)$ for any `r : ℕ` and `P : Polynomial (ZMod 2)`. -/
theorem not_exists_trinomial_ratio_seqT :
    ¬ ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
      (phiF2 seqT : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∨
      (phiF2 seqT : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) := by
  rw [← theoremSeriesFP isBinary_seqT]
  exact not_isPGFixedPoint_seqT

end Papers.arxiv_2307_11776
