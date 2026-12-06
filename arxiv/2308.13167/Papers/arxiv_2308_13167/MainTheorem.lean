module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13167.Counting
public import Papers.arxiv_2308_13167.LocalGlobalOdd

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.GaloisGroups.Orbits

/-!
# Additive and Multiplicative Subset Density Zero for `q`-th Power Residue Subsets

Complete formalization of the quadratic (`q = 2`) and odd-prime (`q` odd) subset-counting bounds,
the unified main theorem on additive and multiplicative $k$-subset densities of $\mathcal{S}_{q,k}$,
and the single-element and exceptional-polynomial density-zero corollaries from Bhawesh Mishra,
*"Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime"*
(`arXiv:2308.13167v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13167.ncard_qthPowerAlmostAllSubsets_inter_powersetCard`,
  `Papers.arxiv_2308_13167.card_filter_containsQthPowerModAlmostAllPrimes_eq_add`
- `Papers.arxiv_2308_13167.card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le_sum`,
  `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_le`,
  `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_two_zero`,
  `Papers.arxiv_2308_13167.card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le_sum`,
  `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_le`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_two_zero`
- `Papers.arxiv_2308_13167.card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le_sum`,
  `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_le`,
  `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_odd_zero`,
  `Papers.arxiv_2308_13167.card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le_sum`,
  `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_le`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_odd_zero`
- `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_le`,
  `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero`,
  `Papers.arxiv_2308_13167.exists_pos_card_qthPowerAlmostAllSubsets_mulBox_le`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero`,
  `Papers.arxiv_2308_13167.qthPowerAlmostAllSubsets_density_zero_and_bounds`
- `hasAdditiveDensity_containsQthPowerModAlmostAllPrimes_singleton_zero`,
  `hasMultiplicativeDensity_containsQthPowerModAlmostAllPrimes_singleton_zero`,
  `IsExceptionalPoly`,
  `isExceptionalPoly_iff_factors_conjUnion_stabilizer`,
  `isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes`,
  `hasAdditiveSubsetDensity_isExceptionalPoly_qthPowerPoly_zero`,
  `hasMultiplicativeSubsetDensity_isExceptionalPoly_qthPowerPoly_zero`

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 1.2 (lines 126–139):
  `hasAdditiveDensity_containsQthPowerModAlmostAllPrimes_singleton_zero`,
  `hasMultiplicativeDensity_containsQthPowerModAlmostAllPrimes_singleton_zero`,
  `qthPowerAlmostAllSubsets_one_eq_image_singleton`, `IsExceptionalPoly`,
  `isExceptionalPoly_iff_factors_conjUnion_stabilizer`,
  `isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes`, `qthPowerPoly_injective`,
  `hasAdditiveSubsetDensity_isExceptionalPoly_qthPowerPoly_zero`,
  `hasMultiplicativeSubsetDensity_isExceptionalPoly_qthPowerPoly_zero`,
  `tendsto_card_isExceptionalPoly_image_symmInterval_div_zero`, and
  `tendsto_card_isExceptionalPoly_image_mulBox_div_zero`.
- Section 1.3, Theorem 1.1 (lines 146–154):
  `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_le`,
  `qthPowerAlmostAllSubsets_symmInterval_zero_one_lt`,
  `hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero`,
  `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_le`,
  `hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero`, and
  `qthPowerAlmostAllSubsets_density_zero_and_bounds`.
- Section 3 (equations (3.1) and (3.2), lines 227–283):
  `card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le_sum`,
  `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le`,
  `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_le`,
  `hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_two_zero`,
  `card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le_sum`,
  `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le`,
  `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_le`, and
  `hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_two_zero`.
- Section 4 (equations (4.1) and (4.2), lines 285–333):
  `card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le_sum`,
  `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le`,
  `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_le`,
  `hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_odd_zero`,
  `card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le_sum`,
  `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le`,
  `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_le`, and
  `hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_odd_zero`.

## Formalization Notes

Theorem 1.1 and all asymptotic upper bounds hold as stated in `arXiv:2308.13167v1` (with `1 ≤ N`
on real-power bounds `N ^ (k - (1 - 1 / q))` matching the source convention `ℕ = {1, 2, …}`; at
`k = 1, N = 0`, `symmInterval 0 = {0}` has `1` singleton `{0}` while `0 ^ (1 / q) = 0`). In the
intermediate Section 4 display sums (4.1) and (4.2), the formalized explicit sum bounds include
`r = 0` (after swapping `(A₁, A₂)` if `A₂ = ∅`), separate binomial factors `C(_, r) * C(_, s - 1)`
to distinguish `A₁` from `A₂ \ {x}`, and the sign factor `2` on `2 * (N / q + 1) ^ N` for odd
`q`-th powers in `[N]^×`; these factors depend only on `k` and leave all asymptotic orders and
density conclusions unchanged.
-/

public section

open scoped Polynomial
open Filter

namespace Papers.arxiv_2308_13167

attribute [local instance] Classical.propDecidable

/-! ### 1. Intersection-cardinality and perfect-power partition bridges -/

/-- The cardinality of `qthPowerAlmostAllSubsets q k ∩ ↑(S.powersetCard k)` equals the cardinality
of `k`-element subsets of `S` containing a `q`-th power modulo almost every prime. -/
@[simp] theorem ncard_qthPowerAlmostAllSubsets_inter_powersetCard (q k : ℕ) (S : Finset ℤ) :
    (qthPowerAlmostAllSubsets q k ∩ ↑(S.powersetCard k)).ncard =
      ((S.powersetCard k).filter
        (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ))).card := by
  have hEq : qthPowerAlmostAllSubsets q k ∩ ↑(S.powersetCard k) =
      ((((S.powersetCard k).filter
        (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ))) :
          Finset (Finset ℤ)) : Set (Finset ℤ)) := by
    ext B
    simp only [Set.mem_inter_iff, mem_qthPowerAlmostAllSubsets_iff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hc, hmod⟩, hsub, _⟩ ↦ ⟨⟨hsub, hc⟩, hmod⟩,
      fun ⟨⟨hsub, hc⟩, hmod⟩ ↦ ⟨⟨hc, hmod⟩, hsub, hc⟩⟩
  rw [hEq, Set.ncard_coe_finset]

/-- Partition of `k`-element subsets of `S` containing a `q`-th power modulo almost every prime
into those containing at least one perfect `q`-th power and those containing no perfect `q`-th
power. -/
theorem card_filter_containsQthPowerModAlmostAllPrimes_eq_add (q k : ℕ) (S : Finset ℤ) :
    ((S.powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ))).card =
      ((S.powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card +
        ((S.powersetCard k).filter
          (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ∧
            ∀ b ∈ B, ¬ IsPerfectPow q b)).card := by
  let P := S.powersetCard k
  let F₁ := P.filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)
  let F₂ := P.filter (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ∧
    ∀ b ∈ B, ¬ IsPerfectPow q b)
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨b, hbB, hbPow⟩
    exact (Finset.mem_filter.mp h2).2.2 b hbB hbPow
  have hunion :
      P.filter (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)) =
        F₁ ∪ F₂ := by
    ext B
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hBP, hmod⟩
      by_cases hex : ∃ b ∈ B, IsPerfectPow q b
      · exact Or.inl ⟨hBP, hex⟩
      · push Not at hex
        exact Or.inr ⟨hBP, hmod, hex⟩
    · rintro (⟨hBP, b, hbB, hbPow⟩ | ⟨hBP, hmod, _⟩)
      · exact ⟨hBP, containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow
          ⟨b, Finset.mem_coe.mpr hbB, hbPow⟩⟩
      · exact ⟨hBP, hmod⟩
  change (P.filter (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ))).card =
    F₁.card + F₂.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-! ### 2. Quadratic case (`q = 2`): explicit sums, asymptotic bounds, and subset density zero -/

private theorem filter_containsQthPowerModAlmostAllPrimes_two_noPerfectPow_eq (k : ℕ)
    (F : Finset ℤ) :
    (F.powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes 2 (B : Set ℤ) ∧
        ∀ b ∈ B, ¬ IsPerfectPow 2 b) =
      (F.powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a)) := by
  refine Finset.filter_congr fun B _ ↦ ?_
  constructor
  · rintro ⟨hmod, hno⟩
    have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ ne_zero_of_not_isPerfectPow two_ne_zero (hno b hb)
    exact ⟨hno, (containsQthPowerModAlmostAllPrimes_two_iff hB0).mp hmod⟩
  · rintro ⟨hno, hex⟩
    have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ ne_zero_of_not_isPerfectPow two_ne_zero (hno b hb)
    exact ⟨(containsQthPowerModAlmostAllPrimes_two_iff hB0).mpr hex, hno⟩

/-- Explicit binomial sum upper bound on the number of `k`-element subsets of `symmInterval N`
that contain a square modulo almost every prime yet contain no perfect square. -/
theorem card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le_sum (k N : ℕ) :
    (((symmInterval N).powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes 2 (B : Set ℤ) ∧
        ∀ b ∈ B, ¬ IsPerfectPow 2 b)).card ≤
      ∑ r ∈ (Finset.Icc 3 k).filter Odd,
        (2 * N).choose (r - 1) * (2 * N + 1 - r).choose (k - r) * (Nat.sqrt N + 1) := by
  rw [filter_containsQthPowerModAlmostAllPrimes_two_noPerfectPow_eq]
  exact card_symmInterval_noSquare_oddProdSquare_le_sum k N

/-- Asymptotic upper bound `a'' * N ^ (k - 1 / 2)` on the number of `k`-element subsets of
`symmInterval N` (`1 ≤ N`) that contain a square modulo almost every prime yet contain no perfect
square. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le (k : ℕ) :
    ∃ a'' : ℝ, 0 < a'' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter
        (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes 2 (B : Set ℤ) ∧
          ∀ b ∈ B, ¬ IsPerfectPow 2 b)).card : ℝ) ≤
        a'' * (N : ℝ) ^ ((k : ℝ) - 1 / (2 : ℝ)) := by
  obtain ⟨a'', ha'', hbound⟩ := exists_pos_card_symmInterval_noSquare_oddProdSquare_le_sub_half k
  refine ⟨a'', ha'', fun N hN ↦ ?_⟩
  rw [filter_containsQthPowerModAlmostAllPrimes_two_noPerfectPow_eq]
  exact hbound N hN

/-- Quantitative additive bound for `q = 2`: there exists `a > 0` such that for all `N ≥ 1`, at
most `a * N ^ (k - 1 / 2)` subsets of `symmInterval N` of cardinality `k` contain a square modulo
almost every prime. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_le (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 1 ≤ N →
      ((qthPowerAlmostAllSubsets 2 k ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) ≤
        a * (N : ℝ) ^ ((k : ℝ) - 1 / (2 : ℝ)) := by
  obtain ⟨a', ha', h1⟩ :=
    exists_pos_card_powersetCard_symmInterval_isPerfectPow_le Nat.prime_two k
  obtain ⟨a'', ha'', h2⟩ :=
    exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_noPerfectPow_le k
  refine ⟨a' + a'', add_pos ha' ha'', fun N hN ↦ ?_⟩
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard,
    card_filter_containsQthPowerModAlmostAllPrimes_eq_add, Nat.cast_add, add_mul]
  have h1' : ((((symmInterval N).powersetCard k).filter
      (fun B ↦ ∃ b ∈ B, IsPerfectPow 2 b)).card : ℝ) ≤
      a' * (N : ℝ) ^ ((k : ℝ) - 1 / (2 : ℝ)) := by
    simpa only [Nat.cast_ofNat, show (1 : ℝ) - 1 / (2 : ℝ) = 1 / (2 : ℝ) by norm_num] using
      h1 N hN
  exact add_le_add h1' (h2 N hN)

/-- For every `k : ℕ`, the collection `qthPowerAlmostAllSubsets 2 k` of `k`-element subsets of `ℤ`
containing a square modulo almost every prime has additive subset density `0`. -/
theorem hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_two_zero (k : ℕ) :
    HasAdditiveSubsetDensity k (qthPowerAlmostAllSubsets 2 k) 0 := by
  obtain ⟨a, _, ha⟩ := exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_le k
  refine hasAdditiveSubsetDensity_zero_of_bound Nat.prime_two k _ a fun N hN ↦ ?_
  simpa only [Nat.cast_ofNat, show (1 : ℝ) - 1 / (2 : ℝ) = 1 / (2 : ℝ) by norm_num] using ha N hN

/-- Explicit binomial sum upper bound on the number of `k`-element subsets of `mulBox N` that
contain a square modulo almost every prime yet contain no perfect square. -/
theorem card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le_sum (k N : ℕ) :
    (((mulBox N).powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes 2 (B : Set ℤ) ∧
        ∀ b ∈ B, ¬ IsPerfectPow 2 b)).card ≤
      ∑ r ∈ (Finset.Icc 3 k).filter Odd,
        (2 * (N + 1) ^ N).choose (r - 1) * (2 * (N + 1) ^ N - r).choose (k - r) *
          (N / 2 + 1) ^ N := by
  rw [filter_containsQthPowerModAlmostAllPrimes_two_noPerfectPow_eq]
  exact card_mulBox_noSquare_oddProdSquare_le_sum k N

/-- Asymptotic upper bound `m'' * (N ^ (N * k) / 2 ^ N)` on the number of `k`-element subsets of
`mulBox N` that contain a square modulo almost every prime yet contain no perfect square. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le (k : ℕ) :
    ∃ m'' : ℝ, 0 < m'' ∧ ∀ N : ℕ,
      ((((mulBox N).powersetCard k).filter
        (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes 2 (B : Set ℤ) ∧
          ∀ b ∈ B, ¬ IsPerfectPow 2 b)).card : ℝ) ≤
        m'' * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := by
  obtain ⟨m'', hm'', hbound⟩ := exists_pos_card_mulBox_noSquare_oddProdSquare_le k
  refine ⟨m'', hm'', fun N ↦ ?_⟩
  rw [filter_containsQthPowerModAlmostAllPrimes_two_noPerfectPow_eq]
  exact hbound N

/-- Quantitative multiplicative bound for `q = 2`: there exists `m > 0` such that for all `N : ℕ`,
at most `m * (N ^ (N * k) / 2 ^ N)` subsets of `mulBox N` of cardinality `k` contain a square
modulo almost every prime. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_le (k : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ N : ℕ,
      ((qthPowerAlmostAllSubsets 2 k ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) ≤
        m * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := by
  obtain ⟨m', hm', h1⟩ := exists_pos_card_powersetCard_mulBox_isPerfectPow_le Nat.prime_two k
  obtain ⟨m'', hm'', h2⟩ := exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_noPerfectPow_le k
  refine ⟨m' + m'', add_pos hm' hm'', fun N ↦ ?_⟩
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard,
    card_filter_containsQthPowerModAlmostAllPrimes_eq_add, Nat.cast_add, add_mul]
  exact add_le_add (by simpa only [Nat.cast_ofNat] using h1 N) (h2 N)

/-- For every `k : ℕ`, the collection `qthPowerAlmostAllSubsets 2 k` of `k`-element subsets of `ℤ`
containing a square modulo almost every prime has multiplicative subset density `0`. -/
theorem hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_two_zero (k : ℕ) :
    HasMultiplicativeSubsetDensity k (qthPowerAlmostAllSubsets 2 k) 0 := by
  obtain ⟨m, _, hm⟩ := exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_le k
  refine hasMultiplicativeSubsetDensity_zero_of_bound Nat.prime_two k _ m fun N _ ↦ ?_
  simpa only [Nat.cast_ofNat] using hm N

/-! ### 3. Odd-prime case (`q` odd): explicit sums, asymptotic bounds, and subset density zero -/

private theorem filter_containsQthPowerModAlmostAllPrimes_odd_subset {q : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) (k : ℕ) (F : Finset ℤ) :
    (F.powersetCard k).filter
      (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
        ∀ d ∈ D, ¬ IsPerfectPow q d) ⊆
      (F.powersetCard k).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ))) :=
  fun _D hD ↦
    let ⟨hDF, hmod, hno⟩ := Finset.mem_filter.mp hD
    Finset.mem_filter.mpr
      ⟨hDF, hno, exists_disjoint_ratioPow_of_containsQthPowerModAlmostAllPrimes hq hq_odd hno hmod⟩

private theorem exists_nonempty_second_not_modEq_of_ratioPow {q : ℕ} {D A₁ A₂ : Finset ℤ}
    (hA₁D : A₁ ⊆ D) (hA₂D : A₂ ⊆ D) (hdisj : Disjoint A₁ A₂)
    (hmod : ¬ (A₁.card ≡ A₂.card [MOD q])) {g : ℚ} (hg : g ≠ 0)
    (hratio : (∏ a ∈ A₁, (a : ℚ)) = g ^ q * (∏ b ∈ A₂, (b : ℚ))) :
    ∃ B₁ ⊆ D, ∃ B₂ ⊆ D, Disjoint B₁ B₂ ∧ B₂.Nonempty ∧ ¬ (B₁.card ≡ B₂.card [MOD q]) ∧
      ∃ h : ℚ, h ≠ 0 ∧ (∏ a ∈ B₁, ((a : ℤ) : ℚ)) = h ^ q * (∏ b ∈ B₂, ((b : ℤ) : ℚ)) := by
  by_cases hA₂ : A₂.Nonempty
  · exact ⟨A₁, hA₁D, A₂, hA₂D, hdisj, hA₂, hmod, g, hg, hratio⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA₂; subst hA₂
    have hA₁_ne : A₁.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hmod rfl
    refine ⟨∅, Finset.empty_subset D, A₁, hA₁D, Finset.disjoint_empty_left A₁, hA₁_ne,
      fun h ↦ hmod h.symm, g⁻¹, inv_ne_zero hg, ?_⟩
    simp only [Finset.prod_empty] at hratio ⊢
    rw [hratio, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero q hg)]

private theorem nat_pow_le_floor_rpow {m q N : ℕ} (hq : 1 ≤ q) (h : m ^ q ≤ N) :
    m ≤ ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ := by
  refine Nat.le_floor ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using Real.rpow_nonneg (Nat.cast_nonneg N) (1 / (q : ℝ))
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hpow : ((m : ℝ) ^ (q : ℝ)) ≤ (N : ℝ) := by
      have h1 : ((m ^ q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
      simpa [Real.rpow_natCast] using h1
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (q : ℝ))
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hle

private theorem insert_union_erase_union_sdiff_eq {D A₁ A₂ : Finset ℤ} {x : ℤ}
    (hA₁D : A₁ ⊆ D) (hA₂D : A₂ ⊆ D) (hxA₂ : x ∈ A₂) :
    insert x (A₁ ∪ A₂.erase x ∪ (D \ (A₁ ∪ A₂))) = D := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro (rfl | ((hy1 | ⟨_, hy2⟩) | ⟨hyD, _⟩))
    · exact hA₂D hxA₂
    · exact hA₁D hy1
    · exact hA₂D hy2
    · exact hyD
  · intro hyD
    by_cases hyx : y = x
    · exact Or.inl hyx
    · by_cases hy1 : y ∈ A₁
      · exact Or.inr (Or.inl (Or.inl hy1))
      · by_cases hy2 : y ∈ A₂
        · exact Or.inr (Or.inl (Or.inr ⟨hyx, hy2⟩))
        · exact Or.inr (Or.inr ⟨hyD, fun h ↦ h.elim hy1 hy2⟩)

/-- Explicit binomial sum upper bound on the number of `k`-element subsets of `symmInterval N`
that contain a `q`-th power modulo almost every prime yet contain no perfect `q`-th power, for any
odd prime `q`. -/
theorem card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le_sum {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k N : ℕ) :
    (((symmInterval N).powersetCard k).filter
      (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
        ∀ d ∈ D, ¬ IsPerfectPow q d)).card ≤
      ∑ p ∈ (Finset.Icc 0 k ×ˢ Finset.Icc 1 k).filter
          (fun p ↦ p.1 + p.2 ≤ k ∧ ¬ (p.1 ≡ p.2 [MOD q])),
        (2 * N + 1).choose p.1 * (2 * N + 1).choose (p.2 - 1) *
          (2 * N + 1).choose (k - p.1 - p.2) * (2 * ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ + 1) := by
  let Target := ((symmInterval N).powersetCard k).filter
    (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
      ∀ d ∈ D, ¬ IsPerfectPow q d)
  let P_idx : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 + p.2 ≤ k ∧ ¬ (p.1 ≡ p.2 [MOD q]))
  let M : ℕ := ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊
  let radVal : Finset ℤ → Finset ℤ → ℕ := fun A₁ B' ↦
    radQ q ((∏ a ∈ A₁, a.natAbs) * (∏ b ∈ B', b.natAbs) ^ (q - 1))
  let step : ℕ × ℕ → Finset (Finset ℤ) := fun p ↦
    ((((symmInterval N).powersetCard p.1 ×ˢ (symmInterval N).powersetCard (p.2 - 1)) ×ˢ
      ((symmInterval N).powersetCard (k - p.1 - p.2) ×ˢ symmInterval M)).image
      fun t ↦ insert ((radVal t.1.1 t.1.2 : ℤ) * t.2.2 ^ q) (t.1.1 ∪ t.1.2 ∪ t.2.1))
  have hcov : Target ⊆ P_idx.biUnion step := by
    intro D hD
    have hD' := filter_containsQthPowerModAlmostAllPrimes_odd_subset hq hq_odd k (symmInterval N) hD
    rcases Finset.mem_filter.mp hD' with ⟨hDk, hno, A₁₀, hA₁₀, A₂₀, hA₂₀, hdisj₀, hmod₀,
      g₀, hg₀, hrat₀⟩
    rcases Finset.mem_powersetCard.mp hDk with ⟨hDN, hDcard⟩
    have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hno d hd)
    obtain ⟨A₁, hA₁D, A₂, hA₂D, hdisj, ⟨x, hxA₂⟩, hmod, g, hg, hrat⟩ :=
      exists_nonempty_second_not_modEq_of_ratioPow hA₁₀ hA₂₀ hdisj₀ hmod₀ hg₀ hrat₀
    have hxD : x ∈ D := hA₂D hxA₂
    have hrad := (radQ_erase_eq_of_prod_eq_pow_mul_prod hq.one_lt.le
      (fun a ha ↦ hD0 a (hA₁D ha)) (fun b hb ↦ hD0 b (hA₂D hb)) hxA₂ hg hrat).2
    obtain ⟨z, _, hxz⟩ := exists_int_pow_mul_radQ_eq hq_odd (hD0 x hxD)
    have hzM : z ∈ symmInterval M := by
      have hxN : x.natAbs ≤ N := mem_symmInterval_iff_natAbs_le.mp (hDN hxD)
      have hmag : radQ q x.natAbs * z.natAbs ^ q = x.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using
          congrArg Int.natAbs hxz
      exact mem_symmInterval_iff_natAbs_le.mpr (nat_pow_le_floor_rpow hq.one_lt.le
        ((Nat.le_mul_of_pos_left _ (radQ_pos q x.natAbs)).trans (hmag.trans_le hxN)))
    have hsum_le : A₁.card + A₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hDcard]
      exact Finset.card_le_card (Finset.union_subset hA₁D hA₂D)
    have hp_mem : (A₁.card, A₂.card) ∈ P_idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, hxA₂⟩, by omega⟩⟩, hsum_le, hmod⟩
    have hC_card : (D \ (A₁ ∪ A₂)).card = k - A₁.card - A₂.card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hA₁D hA₂D),
        Finset.card_union_of_disjoint hdisj, hDcard, Nat.sub_sub]
    refine Finset.mem_biUnion.mpr ⟨(A₁.card, A₂.card), hp_mem, Finset.mem_image.mpr
      ⟨((A₁, A₂.erase x), (D \ (A₁ ∪ A₂), z)), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hA₁D.trans hDN, rfl⟩,
            Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x A₂).trans (hA₂D.trans hDN),
              Finset.card_erase_of_mem hxA₂⟩⟩,
          Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hDN, hC_card⟩, hzM⟩⟩, ?_⟩⟩
    dsimp only [radVal]
    rw [← hrad, hxz, insert_union_erase_union_sdiff_eq hA₁D hA₂D hxA₂]
  have hstep_le : ∀ p ∈ P_idx, (step p).card ≤
      (2 * N + 1).choose p.1 * (2 * N + 1).choose (p.2 - 1) *
        (2 * N + 1).choose (k - p.1 - p.2) * (2 * M + 1) := fun p _ ↦ by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      card_symmInterval, card_symmInterval]
    ring_nf
    exact le_rfl
  exact (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep_le))

private theorem card_fin_mod_eq_le_div {N q : ℕ} (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r)).card ≤ N / q + 1 := by
  let f : Fin (N + 1) → Fin (N / q + 1) :=
    fun x ↦ ⟨(x : ℕ) / q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ x.isLt))⟩
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r)) := by
    intro x hx y hy hxy
    have hrx : (x : ℕ) % q = r := (Finset.mem_filter.mp hx).2
    have hry : (y : ℕ) % q = r := (Finset.mem_filter.mp hy).2
    have hdiv : (x : ℕ) / q = (y : ℕ) / q := congrArg Fin.val hxy
    exact Fin.ext
      (by rw [← Nat.div_add_mod (x : ℕ) q, ← Nat.div_add_mod (y : ℕ) q, hdiv, hrx, hry])
  simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj

private theorem card_pi_modEq_le_pow {N q : ℕ} (r : Fin N → ℕ) :
    (Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i)).card ≤
      (N / q + 1) ^ N := by
  let F : Fin N → Finset (Fin (N + 1)) :=
    fun i ↦ Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r i)
  have hsub :
      Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i) ⊆
        Fintype.piFinset F := fun e he ↦
    Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 i⟩
  calc (Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i)).card
      ≤ (Fintype.piFinset F).card := Finset.card_le_card hsub
    _ = ∏ i : Fin N, (F i).card := Fintype.card_piFinset F
    _ ≤ ∏ _i : Fin N, (N / q + 1) := Finset.prod_le_prod fun i _ ↦ card_fin_mod_eq_le_div (r i)
    _ = (N / q + 1) ^ N := by simp

/-- Explicit binomial sum upper bound on the number of `k`-element subsets of `mulBox N` that
contain a `q`-th power modulo almost every prime yet contain no perfect `q`-th power, for any odd
prime `q`. -/
theorem card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le_sum {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k N : ℕ) :
    (((mulBox N).powersetCard k).filter
      (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
        ∀ d ∈ D, ¬ IsPerfectPow q d)).card ≤
      ∑ p ∈ (Finset.Icc 0 k ×ˢ Finset.Icc 1 k).filter
          (fun p ↦ p.1 + p.2 ≤ k ∧ ¬ (p.1 ≡ p.2 [MOD q])),
        (2 * (N + 1) ^ N).choose p.1 * (2 * (N + 1) ^ N).choose (p.2 - 1) *
          (2 * (N + 1) ^ N).choose (k - p.1 - p.2) * (2 * (N / q + 1) ^ N) := by
  let Target := ((mulBox N).powersetCard k).filter
    (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
      ∀ d ∈ D, ¬ IsPerfectPow q d)
  let P_idx : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 + p.2 ≤ k ∧ ¬ (p.1 ≡ p.2 [MOD q]))
  let radVal : Finset ℤ → Finset ℤ → ℕ := fun A₁ B' ↦
    radQ q ((∏ a ∈ A₁, a.natAbs) * (∏ b ∈ B', b.natAbs) ^ (q - 1))
  let fibers : ℕ → Finset ℤ := fun r₀ ↦
    (((Finset.univ : Finset Bool) ×ˢ
      Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦
        ∀ i : Fin N, (e i : ℕ) % q = r₀.factorization (Nat.nth Nat.Prime i))).image
      fun s_e ↦ mulBoxElem N s_e.1 s_e.2)
  let step : ℕ × ℕ → Finset (Finset ℤ) := fun p ↦
    (((mulBox N).powersetCard p.1 ×ˢ (mulBox N).powersetCard (p.2 - 1)).biUnion fun t ↦
      ((mulBox N).powersetCard (k - p.1 - p.2) ×ˢ fibers (radVal t.1 t.2)).image
        fun u ↦ insert u.2 (t.1 ∪ t.2 ∪ u.1))
  have hcov : Target ⊆ P_idx.biUnion step := by
    intro D hD
    have hD' := filter_containsQthPowerModAlmostAllPrimes_odd_subset hq hq_odd k (mulBox N) hD
    rcases Finset.mem_filter.mp hD' with ⟨hDk, hno, A₁₀, hA₁₀, A₂₀, hA₂₀, hdisj₀, hmod₀,
      g₀, hg₀, hrat₀⟩
    rcases Finset.mem_powersetCard.mp hDk with ⟨hDN, hDcard⟩
    have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hno d hd)
    obtain ⟨A₁, hA₁D, A₂, hA₂D, hdisj, ⟨x, hxA₂⟩, hmod, g, hg, hrat⟩ :=
      exists_nonempty_second_not_modEq_of_ratioPow hA₁₀ hA₂₀ hdisj₀ hmod₀ hg₀ hrat₀
    have hxD : x ∈ D := hA₂D hxA₂
    have hrad := (radQ_erase_eq_of_prod_eq_pow_mul_prod hq.one_lt.le
      (fun a ha ↦ hD0 a (hA₁D ha)) (fun b hb ↦ hD0 b (hA₂D hb)) hxA₂ hg hrat).2
    rcases mem_mulBox_iff_exists.mp (hDN hxD) with ⟨s, e, hxe⟩
    have hx_fib : x ∈ fibers (radVal A₁ (A₂.erase x)) := by
      refine Finset.mem_image.mpr ⟨(s, e), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩, hxe⟩
      have hfac := congrArg (fun n : ℕ ↦ n.factorization (Nat.nth Nat.Prime i)) hrad
      have hxfac : x.natAbs.factorization (Nat.nth Nat.Prime i) = (e i : ℕ) := by
        rw [← hxe, factorization_natAbs_mulBoxElem_nth]
      rw [factorization_radQ, hxfac] at hfac
      exact hfac
    have hsum_le : A₁.card + A₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hDcard]
      exact Finset.card_le_card (Finset.union_subset hA₁D hA₂D)
    have hp_mem : (A₁.card, A₂.card) ∈ P_idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, hxA₂⟩, by omega⟩⟩, hsum_le, hmod⟩
    have hC_card : (D \ (A₁ ∪ A₂)).card = k - A₁.card - A₂.card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hA₁D hA₂D),
        Finset.card_union_of_disjoint hdisj, hDcard, Nat.sub_sub]
    refine Finset.mem_biUnion.mpr ⟨(A₁.card, A₂.card), hp_mem, Finset.mem_biUnion.mpr
      ⟨(A₁, A₂.erase x), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hA₁D.trans hDN, rfl⟩,
          Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x A₂).trans (hA₂D.trans hDN),
            Finset.card_erase_of_mem hxA₂⟩⟩,
        Finset.mem_image.mpr
          ⟨(D \ (A₁ ∪ A₂), x), Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hDN, hC_card⟩, hx_fib⟩,
            insert_union_erase_union_sdiff_eq hA₁D hA₂D hxA₂⟩⟩⟩
  have hfib_le : ∀ r₀ : ℕ, (fibers r₀).card ≤ 2 * (N / q + 1) ^ N := fun r₀ ↦ by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (card_pi_modEq_le_pow _)
  have hstep_le : ∀ p ∈ P_idx, (step p).card ≤
      (2 * (N + 1) ^ N).choose p.1 * (2 * (N + 1) ^ N).choose (p.2 - 1) *
        (2 * (N + 1) ^ N).choose (k - p.1 - p.2) * (2 * (N / q + 1) ^ N) := fun p _ ↦ by
    refine Finset.card_biUnion_le.trans ?_
    have hinner : ∀ t ∈ (mulBox N).powersetCard p.1 ×ˢ (mulBox N).powersetCard (p.2 - 1),
        (((mulBox N).powersetCard (k - p.1 - p.2) ×ˢ fibers (radVal t.1 t.2)).image
          fun u ↦ insert u.2 (t.1 ∪ t.2 ∪ u.1)).card ≤
          (2 * (N + 1) ^ N).choose (k - p.1 - p.2) * (2 * (N / q + 1) ^ N) := fun t _ ↦ by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_powersetCard, card_mulBox]
      exact Nat.mul_le_mul_left _ (hfib_le _)
    refine (Finset.sum_le_card_nsmul _ _ _ hinner).trans ?_
    rw [smul_eq_mul, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      card_mulBox]
    ring_nf
    exact le_rfl
  exact (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep_le))

/-- Asymptotic upper bound `a'' * N ^ (k - (1 - 1 / q))` on the number of `k`-element subsets of
`symmInterval N` (`1 ≤ N`) that contain a `q`-th power modulo almost every prime yet contain no
perfect `q`-th power, for any odd prime `q`. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    ∃ a'' : ℝ, 0 < a'' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter
        (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
          ∀ d ∈ D, ¬ IsPerfectPow q d)).card : ℝ) ≤
        a'' * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) := by
  obtain ⟨a'', ha'', hbound⟩ := exists_pos_card_symmInterval_noPerfectPow_ratioPow_le hq hq_odd k
  refine ⟨a'', ha'', fun N hN ↦ ?_⟩
  have hle : (((symmInterval N).powersetCard k).filter
      (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
        ∀ d ∈ D, ¬ IsPerfectPow q d)).card ≤
      (((symmInterval N).powersetCard k).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))).card :=
    Finset.card_le_card
      (filter_containsQthPowerModAlmostAllPrimes_odd_subset hq hq_odd k (symmInterval N))
  exact (Nat.cast_le.mpr hle).trans (hbound N hN)

/-- Quantitative additive bound for odd prime `q`: there exists `a > 0` such that for all `N ≥ 1`,
at most `a * N ^ (k - (1 - 1 / q))` subsets of `symmInterval N` of cardinality `k` contain a `q`-th
power modulo almost every prime. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 1 ≤ N →
      ((qthPowerAlmostAllSubsets q k ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) ≤
        a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) := by
  obtain ⟨a', ha', h1⟩ := exists_pos_card_powersetCard_symmInterval_isPerfectPow_le hq k
  obtain ⟨a'', ha'', h2⟩ :=
    exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_noPerfectPow_le hq hq_odd k
  refine ⟨a' + a'', add_pos ha' ha'', fun N hN ↦ ?_⟩
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard,
    card_filter_containsQthPowerModAlmostAllPrimes_eq_add, Nat.cast_add, add_mul]
  exact add_le_add (h1 N hN) (h2 N hN)

/-- For every odd prime `q` and `k : ℕ`, the collection `qthPowerAlmostAllSubsets q k` has additive
subset density `0`. -/
theorem hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_odd_zero {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    HasAdditiveSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  obtain ⟨a, _, ha⟩ := exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_le hq hq_odd k
  exact hasAdditiveSubsetDensity_zero_of_bound hq k _ a ha

/-- Asymptotic upper bound `m'' * (N ^ (N * k) / q ^ N)` on the number of `k`-element subsets of
`mulBox N` that contain a `q`-th power modulo almost every prime yet contain no perfect `q`-th
power, for any odd prime `q`. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    ∃ m'' : ℝ, 0 < m'' ∧ ∀ N : ℕ,
      ((((mulBox N).powersetCard k).filter
        (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
          ∀ d ∈ D, ¬ IsPerfectPow q d)).card : ℝ) ≤
        m'' * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) := by
  obtain ⟨m'', hm'', hbound⟩ := exists_pos_card_mulBox_noPerfectPow_ratioPow_le hq k
  refine ⟨m'', hm'', fun N ↦ ?_⟩
  have hle : (((mulBox N).powersetCard k).filter
      (fun D : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ) ∧
        ∀ d ∈ D, ¬ IsPerfectPow q d)).card ≤
      (((mulBox N).powersetCard k).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))).card :=
    Finset.card_le_card
      (filter_containsQthPowerModAlmostAllPrimes_odd_subset hq hq_odd k (mulBox N))
  exact (Nat.cast_le.mpr hle).trans (hbound N)

/-- Quantitative multiplicative bound for odd prime `q`: there exists `m > 0` such that for all
`N : ℕ`, at most `m * (N ^ (N * k) / q ^ N)` subsets of `mulBox N` of cardinality `k` contain a
`q`-th power modulo almost every prime. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ N : ℕ,
      ((qthPowerAlmostAllSubsets q k ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) ≤
        m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) := by
  obtain ⟨m', hm', h1⟩ := exists_pos_card_powersetCard_mulBox_isPerfectPow_le hq k
  obtain ⟨m'', hm'', h2⟩ :=
    exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_noPerfectPow_le hq hq_odd k
  refine ⟨m' + m'', add_pos hm' hm'', fun N ↦ ?_⟩
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard,
    card_filter_containsQthPowerModAlmostAllPrimes_eq_add, Nat.cast_add, add_mul]
  exact add_le_add (h1 N) (h2 N)

/-- For every odd prime `q` and `k : ℕ`, the collection `qthPowerAlmostAllSubsets q k` has
multiplicative subset density `0`. -/
theorem hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_odd_zero {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (k : ℕ) :
    HasMultiplicativeSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  obtain ⟨m, _, hm⟩ := exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_le hq hq_odd k
  exact hasMultiplicativeSubsetDensity_zero_of_bound hq k _ m fun N _ ↦ hm N

/-! ### 4. Unified main result across all primes `q` and natural numbers `k` -/

/-- **Main quantitative additive subset bound.** For every prime `q` and every `k : ℕ`, there
exists `a > 0` such that for all `N ≥ 1`, the number of `k`-element subsets of `symmInterval N`
containing a `q`-th power modulo almost every prime is at most `a * N ^ (k - (1 - 1 / q))`. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_le {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 1 ≤ N →
      ((qthPowerAlmostAllSubsets q k ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) ≤
        a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · obtain ⟨a, ha, hbound⟩ := exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_two_le k
    refine ⟨a, ha, fun N hN ↦ ?_⟩
    simpa only [Nat.cast_ofNat, show (1 : ℝ) - 1 / (2 : ℝ) = 1 / (2 : ℝ) by norm_num] using
      hbound N hN
  · exact exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_odd_le hq hq_odd k

/-- At `k = 1` and `N = 0`, `symmInterval 0 = {0}` yields `{0} ∈ qthPowerAlmostAllSubsets q 1`,
so the unguarded bound `ncard ≤ a * 0 ^ (1 - (1 - 1 / q))` fails for every `a : ℝ`. -/
theorem qthPowerAlmostAllSubsets_symmInterval_zero_one_lt {q : ℕ} (hq : q.Prime) (a : ℝ) :
    a * ((0 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) - (1 - 1 / (q : ℝ))) <
      ((qthPowerAlmostAllSubsets q 1 ∩ ↑((symmInterval 0).powersetCard 1)).ncard : ℝ) := by
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard,
    card_filter_containsQthPowerModAlmostAllPrimes_eq_add, Nat.cast_add]
  exact lt_add_of_lt_of_nonneg
    (exists_powersetCard_symmInterval_isPerfectPow_zero_one_lt hq a) (Nat.cast_nonneg _)

/-- **Main additive subset-density theorem.** For every prime `q` and every `k : ℕ`, the family
`qthPowerAlmostAllSubsets q k` of `k`-element subsets of `ℤ` containing a `q`-th power modulo
almost every prime has additive subset density `0`. -/
theorem hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    HasAdditiveSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · exact hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_two_zero k
  · exact hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_odd_zero hq hq_odd k

/-- **Main quantitative multiplicative subset bound.** For every prime `q` and every `k : ℕ`, there
exists `m > 0` such that for all `N : ℕ`, the number of `k`-element subsets of `mulBox N`
containing a `q`-th power modulo almost every prime is at most `m * (N ^ (N * k) / q ^ N)`. -/
theorem exists_pos_card_qthPowerAlmostAllSubsets_mulBox_le {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ N : ℕ,
      ((qthPowerAlmostAllSubsets q k ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) ≤
        m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · obtain ⟨m, hm, hbound⟩ := exists_pos_card_qthPowerAlmostAllSubsets_mulBox_two_le k
    refine ⟨m, hm, fun N ↦ ?_⟩
    simpa only [Nat.cast_ofNat] using hbound N
  · exact exists_pos_card_qthPowerAlmostAllSubsets_mulBox_odd_le hq hq_odd k

/-- **Main multiplicative subset-density theorem.** For every prime `q` and every `k : ℕ`, the
family `qthPowerAlmostAllSubsets q k` of `k`-element subsets of `ℤ` containing a `q`-th power
modulo almost every prime has multiplicative subset density `0`. -/
theorem hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    HasMultiplicativeSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · exact hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_two_zero k
  · exact hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_odd_zero hq hq_odd k

/-- **Combined main theorem.** For every prime `q` and natural number `k`, the collection
`qthPowerAlmostAllSubsets q k` of `k`-element subsets of `ℤ` containing a `q`-th power modulo
almost every prime has both additive subset density `0` (with quantitative `symmInterval N` upper
bound `a * N ^ (k - (1 - 1 / q))`) and multiplicative subset density `0` (with quantitative
`mulBox N` upper bound `m * (N ^ (N * k) / q ^ N)`). -/
theorem qthPowerAlmostAllSubsets_density_zero_and_bounds {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (HasAdditiveSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 ∧
      ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 1 ≤ N →
        ((qthPowerAlmostAllSubsets q k ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) ≤
          a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ)))) ∧
    (HasMultiplicativeSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 ∧
      ∃ m : ℝ, 0 < m ∧ ∀ N : ℕ,
        ((qthPowerAlmostAllSubsets q k ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) ≤
          m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N)) :=
  ⟨⟨hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero hq k,
      exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_le hq k⟩,
    ⟨hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero hq k,
      exists_pos_card_qthPowerAlmostAllSubsets_mulBox_le hq k⟩⟩

/-! ### 5. Single-element densities and exceptional-polynomial corollaries -/

/-- For every prime `q`, the set of integers that are `q`-th powers modulo almost every prime has
additive density `0`. -/
theorem hasAdditiveDensity_containsQthPowerModAlmostAllPrimes_singleton_zero {q : ℕ}
    (hq : q.Prime) :
    HasAdditiveDensity {a : ℤ | ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ)} 0 := by
  have hEq : {a : ℤ | ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ)} =
      {a : ℤ | IsPerfectPow q a} :=
    Set.ext fun a ↦ containsQthPowerModAlmostAllPrimes_singleton_iff hq a
  rw [hEq]
  exact hasAdditiveDensity_isPerfectPow_zero hq

/-- For every prime `q`, the set of integers that are `q`-th powers modulo almost every prime has
multiplicative density `0`. -/
theorem hasMultiplicativeDensity_containsQthPowerModAlmostAllPrimes_singleton_zero {q : ℕ}
    (hq : q.Prime) :
    HasMultiplicativeDensity {a : ℤ | ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ)} 0 := by
  have hEq : {a : ℤ | ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ)} =
      {a : ℤ | IsPerfectPow q a} :=
    Set.ext fun a ↦ containsQthPowerModAlmostAllPrimes_singleton_iff hq a
  rw [hEq]
  exact hasMultiplicativeDensity_isPerfectPow_zero hq

/-- The `1`-subset family `qthPowerAlmostAllSubsets q 1` coincides with the singleton image of
`{a : ℤ | ContainsQthPowerModAlmostAllPrimes q {a}}`. -/
theorem qthPowerAlmostAllSubsets_one_eq_image_singleton (q : ℕ) :
    qthPowerAlmostAllSubsets q 1 =
      (fun a : ℤ ↦ ({a} : Finset ℤ)) ''
        {a : ℤ | ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ)} := by
  ext B
  simp only [mem_qthPowerAlmostAllSubsets_iff, Finset.card_eq_one, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, rfl⟩, hmod⟩
    exact ⟨a, by simpa using hmod, rfl⟩
  · rintro ⟨a, hmod, rfl⟩
    exact ⟨⟨a, rfl⟩, by simpa using hmod⟩

/-- An integer polynomial `f ∈ ℤ[X]` is *exceptional* over `ℚ` if the Galois group of `f` over `ℚ`
is equal to the union of conjugates of the stabilizers of the roots of `f` in its splitting field.
-/
def IsExceptionalPoly (f : ℤ[X]) : Prop :=
  (⋃ α : (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField,
    (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal α).conjUnion) = Set.univ

theorem isExceptionalPoly_def (f : ℤ[X]) :
    IsExceptionalPoly f =
      ((⋃ α : (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField,
        (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal α).conjUnion) = Set.univ) := by rfl

@[simp, grind =] theorem isExceptionalPoly_iff {f : ℤ[X]} :
    IsExceptionalPoly f ↔
      (⋃ α : (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField,
        (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal α).conjUnion) = Set.univ := Iff.rfl

/-- An integer polynomial `f` is exceptional if and only if every automorphism in the Galois group
of `f` over `ℚ` fixes at least one root of `f` in its splitting field. -/
theorem isExceptionalPoly_iff_forall_gal_exists_rootSet (f : ℤ[X]) :
    IsExceptionalPoly f ↔
      ∀ σ : (f.map (Int.castRingHom ℚ)).Gal,
        ∃ α : (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField,
          σ (α : (f.map (Int.castRingHom ℚ)).SplittingField) = α := by
  rw [isExceptionalPoly_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun σ ↦ ?_
  simp only [Set.mem_iUnion, Subgroup.mem_conjUnion_iff, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨α, τ, hτ⟩
    refine ⟨τ⁻¹ • α, ?_⟩
    have hsmul : σ • (τ⁻¹ • α) = τ⁻¹ • α := by
      calc σ • (τ⁻¹ • α) = (τ⁻¹ * (τ * σ * τ⁻¹)) • α := by rw [← mul_smul]; group
        _ = τ⁻¹ • ((τ * σ * τ⁻¹) • α) := mul_smul _ _ _
        _ = τ⁻¹ • α := by rw [hτ]
    exact congrArg Subtype.val hsmul
  · rintro ⟨α, hα⟩
    exact ⟨α, 1, by simp [Subtype.ext_iff, hα]⟩

/-- Every nonzero polynomial `f ∈ ℤ[X]` admits a choice of one splitting-field root for each monic
irreducible factor of `f.map (Int.castRingHom ℚ)`. -/
theorem exists_factors_rootSet_minpoly_eq {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ r : (f.map (Int.castRingHom ℚ)).Factors →
        (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField,
      ∀ F : (f.map (Int.castRingHom ℚ)).Factors,
        minpoly ℚ ((r F : _) : (f.map (Int.castRingHom ℚ)).SplittingField) = (F : ℚ[X]) := by
  classical
  set g := f.map (Int.castRingHom ℚ)
  have hg : g ≠ 0 := fun hg0 ↦ hf <| Polynomial.map_injective _
    (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa [g] using hg0)
  have : Fact ((g.map (algebraMap ℚ g.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits g⟩
  exact ⟨fun F ↦ (TauCeti.exists_mem_rootSet_minpoly_eq g.SplittingField hg F).choose,
    fun F ↦ (TauCeti.exists_mem_rootSet_minpoly_eq g.SplittingField hg F).choose_spec⟩

/-- **Irreducible-factor conjugate-stabilizer characterization of exceptional polynomials.** For any
polynomial `f ∈ ℤ[X]` and any choice `r` of one splitting-field root for each monic irreducible
factor `F` of `f.map (Int.castRingHom ℚ)`, `f` is exceptional if and only if its Galois group over
`ℚ` equals the union over `F` of the conjugate unions of `MulAction.stabilizer _ (r F)`. -/
theorem isExceptionalPoly_iff_factors_conjUnion_stabilizer (f : ℤ[X])
    (r : (f.map (Int.castRingHom ℚ)).Factors →
      (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField)
    (hr : ∀ F : (f.map (Int.castRingHom ℚ)).Factors,
      minpoly ℚ ((r F : _) : (f.map (Int.castRingHom ℚ)).SplittingField) = (F : ℚ[X])) :
    IsExceptionalPoly f ↔
      (⋃ F : (f.map (Int.castRingHom ℚ)).Factors,
        (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal (r F)).conjUnion) = Set.univ := by
  let g := f.map (Int.castRingHom ℚ)
  rw [isExceptionalPoly_iff]
  have hEq : (⋃ F : g.Factors, (MulAction.stabilizer g.Gal (r F)).conjUnion) =
      ⋃ α : g.rootSet g.SplittingField, (MulAction.stabilizer g.Gal α).conjUnion := by
    ext σ
    simp only [Set.mem_iUnion, Subgroup.mem_conjUnion_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun ⟨F, τ, hτ⟩ ↦ ⟨r F, τ, hτ⟩, fun ⟨α, τ, hτ⟩ ↦ ?_⟩
    have hint : IsIntegral ℚ (α : g.SplittingField) :=
      Algebra.IsIntegral.isIntegral (α : g.SplittingField)
    let F₀ : g.Factors := ⟨minpoly ℚ (α : g.SplittingField), minpoly.irreducible hint,
      minpoly.monic hint, minpoly.dvd ℚ _ (Polynomial.aeval_eq_zero_of_mem_rootSet α.2)⟩
    have horb : r F₀ ∈ MulAction.orbit g.Gal α :=
      (TauCeti.mem_orbit_iff_minpoly_eq_splittingField (x := r F₀) (y := α)).mpr (hr F₀)
    rcases horb with ⟨γ, hγ⟩
    refine ⟨F₀, γ * τ, ?_⟩
    rw [← hγ]
    calc ((γ * τ) * σ * (γ * τ)⁻¹) • (γ • α)
        = (γ * (τ * σ * τ⁻¹)) • α := by rw [← mul_smul]; group
      _ = γ • ((τ * σ * τ⁻¹) • α) := mul_smul _ _ _
      _ = γ • α := by rw [hτ]
  change (⋃ α : g.rootSet g.SplittingField, (MulAction.stabilizer g.Gal α).conjUnion) = Set.univ ↔
    (⋃ F : g.Factors, (MulAction.stabilizer g.Gal (r F)).conjUnion) = Set.univ
  rw [hEq]

/-- **Equivalence between exceptional `qthPowerPoly` and `q`-th powers modulo almost every prime.**
For any prime `q` and finite subset `B` of `ℤ`, the product polynomial
`qthPowerPoly q B = ∏_{b ∈ B} (X ^ q - b)` is exceptional if and only if `B` contains a `q`-th
power modulo almost every prime. -/
theorem isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes {q : ℕ}
    (hq : q.Prime) (B : Finset ℤ) :
    IsExceptionalPoly (qthPowerPoly q B) ↔ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) := by
  rw [isExceptionalPoly_iff, containsQthPowerModAlmostAllPrimes_iff_iUnion_conjUnion_stabilizer hq]

/-- For `q ≠ 0`, the map `B ↦ qthPowerPoly q B = ∏_{b ∈ B} (X ^ q - b)` is injective on
`Finset ℤ`. -/
theorem qthPowerPoly_injective {q : ℕ} (hq : q ≠ 0) : Function.Injective (qthPowerPoly q) := by
  intro B₁ B₂ hEq
  have hmap : (qthPowerPoly q B₁).map (Int.castRingHom ℚ) =
      (qthPowerPoly q B₂).map (Int.castRingHom ℚ) := congrArg (Polynomial.map _) hEq
  simp only [qthPowerPoly_def, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom] at hmap
  have hmem_imp : ∀ {S₁ S₂ : Finset ℤ},
      (∏ b ∈ S₁, (Polynomial.X ^ q - Polynomial.C (b : ℚ))) =
        (∏ b ∈ S₂, (Polynomial.X ^ q - Polynomial.C (b : ℚ))) → S₁ ⊆ S₂ := by
    intro S₁ S₂ hprod a ha₁
    by_contra ha₂
    have hcop : IsCoprime (Polynomial.X ^ q - Polynomial.C (a : ℚ))
        (∏ b ∈ S₂, (Polynomial.X ^ q - Polynomial.C (b : ℚ))) := by
      refine IsCoprime.prod_right fun b hb₂ ↦ ?_
      have hab : (b : ℚ) - (a : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast fun h : b = a ↦ ha₂ (h ▸ hb₂))
      refine ⟨Polynomial.C (((b : ℚ) - (a : ℚ))⁻¹), -Polynomial.C (((b : ℚ) - (a : ℚ))⁻¹), ?_⟩
      have hdiff : (Polynomial.X ^ q - Polynomial.C (a : ℚ)) -
          (Polynomial.X ^ q - Polynomial.C (b : ℚ)) = Polynomial.C ((b : ℚ) - (a : ℚ)) := by
        rw [sub_sub_sub_cancel_left, ← Polynomial.C_sub]
      calc Polynomial.C (((b : ℚ) - (a : ℚ))⁻¹) * (Polynomial.X ^ q - Polynomial.C (a : ℚ)) +
            -Polynomial.C (((b : ℚ) - (a : ℚ))⁻¹) * (Polynomial.X ^ q - Polynomial.C (b : ℚ))
          = Polynomial.C (((b : ℚ) - (a : ℚ))⁻¹) *
              ((Polynomial.X ^ q - Polynomial.C (a : ℚ)) -
                (Polynomial.X ^ q - Polynomial.C (b : ℚ))) := by ring
        _ = 1 := by rw [hdiff, ← Polynomial.C_mul, inv_mul_cancel₀ hab, Polynomial.C_1]
    have hdvd : (Polynomial.X ^ q - Polynomial.C (a : ℚ)) ∣
        (∏ b ∈ S₂, (Polynomial.X ^ q - Polynomial.C (b : ℚ))) :=
      hprod ▸ Finset.dvd_prod_of_mem _ ha₁
    have hunit : IsUnit (Polynomial.X ^ q - Polynomial.C (a : ℚ)) :=
      hcop.isUnit_of_dvd' dvd_rfl hdvd
    have hdeg0 : (Polynomial.X ^ q - Polynomial.C (a : ℚ)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_pow_sub_C] at hdeg0
    exact hq hdeg0
  exact Finset.Subset.antisymm (hmem_imp hmap) (hmem_imp hmap.symm)

/-- **Exceptional-polynomial additive subset-density corollary.** For every prime `q` and every
`k : ℕ`, the collection of `k`-element subsets `B` of `ℤ` for which `qthPowerPoly q B` is
exceptional has additive subset density `0`. -/
theorem hasAdditiveSubsetDensity_isExceptionalPoly_qthPowerPoly_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    HasAdditiveSubsetDensity k {B : Finset ℤ | B.card = k ∧ IsExceptionalPoly (qthPowerPoly q B)}
      0 := by
  have hEq : {B : Finset ℤ | B.card = k ∧ IsExceptionalPoly (qthPowerPoly q B)} =
      qthPowerAlmostAllSubsets q k := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_qthPowerAlmostAllSubsets_iff,
      isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes hq]
  rw [hEq]
  exact hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero hq k

/-- **Exceptional-polynomial multiplicative subset-density corollary.** For every prime `q` and
every `k : ℕ`, the collection of `k`-element subsets `B` of `ℤ` for which `qthPowerPoly q B` is
exceptional has multiplicative subset density `0`. -/
theorem hasMultiplicativeSubsetDensity_isExceptionalPoly_qthPowerPoly_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    HasMultiplicativeSubsetDensity k
      {B : Finset ℤ | B.card = k ∧ IsExceptionalPoly (qthPowerPoly q B)} 0 := by
  have hEq : {B : Finset ℤ | B.card = k ∧ IsExceptionalPoly (qthPowerPoly q B)} =
      qthPowerAlmostAllSubsets q k := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_qthPowerAlmostAllSubsets_iff,
      isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes hq]
  rw [hEq]
  exact hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero hq k

/-- **Additive polynomial-proportion zero corollary.** For every prime `q` and `k : ℕ`, among all
polynomials in `ℤ[X]` of the form `∏_{a ∈ B} (X ^ q - a)` with `B ⊆ symmInterval N` of cardinality
`k`, the proportion of exceptional polynomials tends to `0` as `N → ∞`. -/
theorem tendsto_card_isExceptionalPoly_image_symmInterval_div_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      (((((symmInterval N).powersetCard k).image (qthPowerPoly q)).filter
          IsExceptionalPoly).card : ℝ) /
        ((((symmInterval N).powersetCard k).image (qthPowerPoly q)).card : ℝ))
      atTop (nhds 0) := by
  have hdens := hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero hq k
  rw [hasAdditiveSubsetDensity_iff] at hdens
  refine hdens.congr' ((eventually_ge_atTop k).mono fun N _ ↦ ?_)
  dsimp only
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard, Finset.filter_image,
    Finset.card_image_of_injective _ (qthPowerPoly_injective hq.ne_zero),
    Finset.card_image_of_injective _ (qthPowerPoly_injective hq.ne_zero),
    Finset.card_powersetCard, card_symmInterval]
  have hfilt : ((symmInterval N).powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)) =
      ((symmInterval N).powersetCard k).filter (fun B ↦ IsExceptionalPoly (qthPowerPoly q B)) :=
    Finset.filter_congr fun B _ ↦
      (isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes hq B).symm
  rw [hfilt]

/-- **Multiplicative polynomial-proportion zero corollary.** For every prime `q` and `k : ℕ`, among
all polynomials in `ℤ[X]` of the form `∏_{a ∈ B} (X ^ q - a)` with `B ⊆ mulBox N` of cardinality
`k`, the proportion of exceptional polynomials tends to `0` as `N → ∞`. -/
theorem tendsto_card_isExceptionalPoly_image_mulBox_div_zero {q : ℕ}
    (hq : q.Prime) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      (((((mulBox N).powersetCard k).image (qthPowerPoly q)).filter
          IsExceptionalPoly).card : ℝ) /
        ((((mulBox N).powersetCard k).image (qthPowerPoly q)).card : ℝ))
      atTop (nhds 0) := by
  have hdens := hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero hq k
  rw [hasMultiplicativeSubsetDensity_iff] at hdens
  refine hdens.congr' ((eventually_ge_atTop k).mono fun N _ ↦ ?_)
  dsimp only
  rw [ncard_qthPowerAlmostAllSubsets_inter_powersetCard, Finset.filter_image,
    Finset.card_image_of_injective _ (qthPowerPoly_injective hq.ne_zero),
    Finset.card_image_of_injective _ (qthPowerPoly_injective hq.ne_zero),
    Finset.card_powersetCard, card_mulBox]
  have hfilt : ((mulBox N).powersetCard k).filter
      (fun B : Finset ℤ ↦ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)) =
      ((mulBox N).powersetCard k).filter (fun B ↦ IsExceptionalPoly (qthPowerPoly q B)) :=
    Finset.filter_congr fun B _ ↦
      (isExceptionalPoly_qthPowerPoly_iff_containsQthPowerModAlmostAllPrimes hq B).symm
  rw [hfilt]

end Papers.arxiv_2308_13167
