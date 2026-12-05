module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.NumberTheory.Analytic.ChebyshevWindow

/-!
# Target Number Classes and Dyadic Window Growth (`arXiv:2302.00143v1`)

Formalization of the target-set predicates and unbounded dyadic-window cardinality bounds used to
model dice-rolling hitting problems for primes, squarefree products of `k` distinct primes, and
perfect squares from Martinez–Zeilberger (`main.tex`,
`arXiv:2302.00143v1`).

## Main declarations

- `Papers.arxiv_2302_00143.IsDistinctPrimeProduct`: predicate
  `Squarefree m ∧ m.primeFactors.card = k` characterizing products of `k` distinct primes, with
  decidability instance `instDecidablePredIsDistinctPrimeProduct`, `@[simp]` unfolding lemma
  `isDistinctPrimeProduct_iff`, boundary characterizations `isDistinctPrimeProduct_zero_iff`,
  `isDistinctPrimeProduct_one_iff`, `not_isDistinctPrimeProduct_zero`, and inductive closure
  `isDistinctPrimeProduct_mul_prime`.
- `Papers.arxiv_2302_00143.tendsto_card_primes_Ioc_two_four`: the number of primes in
  `(2 * X, 4 * X]` tends to infinity as `X → ∞`.
- `Papers.arxiv_2302_00143.tendsto_card_distinctPrimeProduct_Ioc_two_four`: for every `k ≥ 1`,
  the number of products of `k` distinct primes in `(2 * X, 4 * X]` tends to infinity as `X → ∞`.
- `Papers.arxiv_2302_00143.tendsto_card_isSquare_Ioc_two_four`: the number of perfect squares
  in `(2 * X, 4 * X]` tends to infinity as `X → ∞`.
- `Papers.arxiv_2302_00143.infinite_prime`, `infinite_distinctPrimeProduct`,
  `infinite_isSquare`: infinitude of primes, products of `k ≥ 1` distinct primes, and squares.
- `Papers.arxiv_2302_00143.isSquare_zero`, `isSquare_one`, `not_isSquare_two`: explicit
  squareness facts explaining why the perfect-square game begins at `2` rather than `0` or `1`.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`, lines 123–125, 285–319):
  - Products of two, three, four, and general `k` distinct primes:
    `IsDistinctPrimeProduct`, `isDistinctPrimeProduct_zero_iff`,
    `isDistinctPrimeProduct_one_iff`, `not_isDistinctPrimeProduct_zero`,
    `isDistinctPrimeProduct_mul_prime`.
  - Perfect squares and initial non-square state `2` (noting `0` and `1` are squares):
    `isSquare_zero`, `isSquare_one`, `not_isSquare_two`.
  - Unbounded target counts in dyadic windows `(2 * X, 4 * X]`:
    `tendsto_card_primes_Ioc_two_four`, `tendsto_card_distinctPrimeProduct_Ioc_two_four`,
    `tendsto_card_isSquare_Ioc_two_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

/-! ### Products of `k` Distinct Primes -/

/-- `IsDistinctPrimeProduct k m` asserts that `m` is squarefree and has exactly `k` prime
factors, i.e., `m` is a product of `k` distinct primes. -/
def IsDistinctPrimeProduct (k m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactors.card = k

@[simp]
theorem isDistinctPrimeProduct_iff {k m : ℕ} :
    IsDistinctPrimeProduct k m ↔ Squarefree m ∧ m.primeFactors.card = k :=
  Iff.rfl

/-- Decidability of `IsDistinctPrimeProduct k`. -/
instance instDecidablePredIsDistinctPrimeProduct (k : ℕ) :
    DecidablePred (IsDistinctPrimeProduct k) := fun m ↦
  decidable_of_iff (Squarefree m ∧ m.primeFactors.card = k) isDistinctPrimeProduct_iff.symm

/-- The unique product of `0` distinct primes is `1`. -/
theorem isDistinctPrimeProduct_zero_iff {m : ℕ} :
    IsDistinctPrimeProduct 0 m ↔ m = 1 := by
  rw [isDistinctPrimeProduct_iff, Finset.card_eq_zero, Nat.primeFactors_eq_empty]
  constructor
  · rintro ⟨hsq, rfl | rfl⟩
    · exact absurd hsq not_squarefree_zero
    · rfl
  · rintro rfl
    exact ⟨squarefree_one, Or.inr rfl⟩

/-- A natural number is a product of `1` distinct prime if and only if it is prime. -/
theorem isDistinctPrimeProduct_one_iff {m : ℕ} :
    IsDistinctPrimeProduct 1 m ↔ m.Prime := by
  rw [isDistinctPrimeProduct_iff]
  constructor
  · rintro ⟨hsq, hcard⟩
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
    have hp_mem : p ∈ m.primeFactors := by simp [hp_eq]
    have hprod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsq
    rw [hp_eq, Finset.prod_singleton] at hprod
    rw [← hprod]
    exact Nat.prime_of_mem_primeFactors hp_mem
  · intro hm
    exact ⟨hm.squarefree, by simp [hm.primeFactors]⟩

/-- `0` is not a product of `k` distinct primes for any `k`. -/
theorem not_isDistinctPrimeProduct_zero (k : ℕ) : ¬ IsDistinctPrimeProduct k 0 := by
  rintro ⟨hsq, _⟩
  exact not_squarefree_zero hsq

/-- Multiplying a product `m` of `k` distinct primes by a prime `p` not dividing `m` yields a
product of `k + 1` distinct primes. -/
theorem isDistinctPrimeProduct_mul_prime {k m p : ℕ}
    (hm : IsDistinctPrimeProduct k m) (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    IsDistinctPrimeProduct (k + 1) (m * p) := by
  obtain ⟨hsq, hcard⟩ := hm
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hsq, hp.squarefree⟩, ?_⟩
  rw [Nat.primeFactors_mul hm0 hp.ne_zero, hp.primeFactors, Finset.union_singleton,
    Finset.card_insert_of_notMem, hcard]
  intro hmem
  exact hndvd (Nat.dvd_of_mem_primeFactors hmem)

/-! ### Elementary Squareness Witnesses -/

/-- `0` is a perfect square. -/
theorem isSquare_zero : IsSquare (0 : ℕ) :=
  IsSquare.zero

/-- `1` is a perfect square. -/
theorem isSquare_one : IsSquare (1 : ℕ) :=
  IsSquare.one

/-- `2` is not a perfect square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℕ) := by
  rintro ⟨r, hr⟩
  rcases r with _ | _ | r <;> nlinarith

/-! ### Unbounded Window Counts in `(2 * X, 4 * X]` -/

private lemma exists_distinctPrimeProduct (r : ℕ) :
    ∃ M : ℕ, 0 < M ∧ IsDistinctPrimeProduct r M := by
  induction r with
  | zero => exact ⟨1, Nat.zero_lt_one, isDistinctPrimeProduct_zero_iff.mpr rfl⟩
  | succ r ih =>
    obtain ⟨M, hM_pos, hM⟩ := ih
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have hndvd : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM_pos (by omega)
    exact ⟨M * p, Nat.mul_pos hM_pos hp.pos, isDistinctPrimeProduct_mul_prime hM hp hndvd⟩

/-- The number of primes in `(2 * X, 4 * X]` tends to infinity as `X → ∞`. -/
theorem tendsto_card_primes_Ioc_two_four :
    Filter.Tendsto (fun X : ℕ ↦ ((Finset.Ioc (2 * X) (4 * X)).filter Nat.Prime).card)
      Filter.atTop Filter.atTop := by
  have h4 : Filter.Tendsto (fun X : ℕ ↦ 4 * X) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun X hX ↦ by omega⟩
  have h := Nat.tendsto_card_primesInIcc_half_atTop.comp h4
  refine h.congr fun X ↦ ?_
  dsimp only [Function.comp_def]
  congr 1
  ext p
  simp only [Nat.mem_primesInIcc, Finset.mem_filter, Finset.mem_Ioc]
  rw [← and_assoc]
  exact and_congr_left fun _ ↦ by omega

/-- For every `k ≥ 1`, the number of products of `k` distinct primes in `(2 * X, 4 * X]` tends
to infinity as `X → ∞`. -/
theorem tendsto_card_distinctPrimeProduct_Ioc_two_four {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun X : ℕ ↦ ((Finset.Ioc (2 * X) (4 * X)).filter (IsDistinctPrimeProduct k)).card)
      Filter.atTop Filter.atTop := by
  obtain ⟨M, hM_pos, hM⟩ := exists_distinctPrimeProduct (k - 1)
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp Nat.tendsto_card_primesInIcc_half_atTop b
  refine ⟨M * max N (2 * M), fun X hX ↦ ?_⟩
  set n : ℕ := (4 * X) / M
  have hN_le : N ≤ n := by
    have hmul : N * M ≤ 4 * X := by
      have h1 : N * M ≤ max N (2 * M) * M := Nat.mul_le_mul_right M (le_max_left N (2 * M))
      nlinarith
    exact (Nat.le_div_iff_mul_le hM_pos).mpr hmul
  have h2M_le : 2 * M ≤ n := by
    have hmul : 2 * M * M ≤ 4 * X := by
      have h1 : 2 * M * M ≤ max N (2 * M) * M :=
        Nat.mul_le_mul_right M (le_max_right N (2 * M))
      nlinarith
    exact (Nat.le_div_iff_mul_le hM_pos).mpr hmul
  have hcard_p : b ≤ (Nat.primesInIcc (n / 2 + 1) n).card := hN n hN_le
  have hinj : Function.Injective (fun p : ℕ ↦ M * p) :=
    fun p₁ p₂ hp_eq ↦ Nat.eq_of_mul_eq_mul_left hM_pos hp_eq
  have hsub : (Nat.primesInIcc (n / 2 + 1) n).image (fun p ↦ M * p) ⊆
      (Finset.Ioc (2 * X) (4 * X)).filter (IsDistinctPrimeProduct k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp_mem, rfl⟩
    obtain ⟨hp_lo, hp_hi, hp⟩ := Nat.mem_primesInIcc.mp hp_mem
    have hlt_M : M < p := by omega
    have hndvd : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM_pos hlt_M
    have hprod : IsDistinctPrimeProduct k (M * p) := by
      simpa [Nat.sub_add_cancel hk] using isDistinctPrimeProduct_mul_prime hM hp hndvd
    have hupper : M * p ≤ 4 * X :=
      (Nat.mul_le_mul_left M hp_hi).trans (Nat.mul_div_le (4 * X) M)
    have hlower : 2 * X < M * p := by
      have hdiv_lt : 4 * X < M * (n + 1) := by
        have hmod : (4 * X) % M < M := Nat.mod_lt (4 * X) hM_pos
        have hdm : M * n + (4 * X) % M = 4 * X := Nat.div_add_mod (4 * X) M
        nlinarith
      have h2p : n + 1 ≤ 2 * p := by omega
      have hmul2p : M * (n + 1) ≤ 2 * (M * p) := by
        calc M * (n + 1) ≤ M * (2 * p) := Nat.mul_le_mul_left M h2p
          _ = 2 * (M * p) := by ring
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlower, hupper⟩, hprod⟩
  calc
    b ≤ (Nat.primesInIcc (n / 2 + 1) n).card := hcard_p
    _ = ((Nat.primesInIcc (n / 2 + 1) n).image (fun p ↦ M * p)).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ioc (2 * X) (4 * X)).filter (IsDistinctPrimeProduct k)).card :=
          Finset.card_le_card hsub

/-- The number of perfect squares in `(2 * X, 4 * X]` tends to infinity as `X → ∞`. -/
theorem tendsto_card_isSquare_Ioc_two_four :
    Filter.Tendsto (fun X : ℕ ↦ ((Finset.Ioc (2 * X) (4 * X)).filter IsSquare).card)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  refine ⟨4 * (K + 1) ^ 2, fun X hX ↦ ?_⟩
  set a : ℕ := Nat.sqrt (4 * X)
  set b : ℕ := Nat.sqrt (2 * X)
  have ha_ge : 4 * K + 4 ≤ a := by
    refine Nat.le_sqrt.mpr ?_
    nlinarith
  have hK_le_sub : K ≤ a - b := by
    by_contra hlt
    have hb_sq : b * b ≤ 2 * X := Nat.sqrt_le (2 * X)
    have ha_lt : 4 * X < (a + 1) * (a + 1) := Nat.lt_succ_sqrt (4 * X)
    have h4b : 3 * a + 8 ≤ 4 * b := by omega
    nlinarith
  have hinj : Function.Injective (fun r : ℕ ↦ r * r) := by
    intro r₁ r₂ h
    exact Nat.mul_self_inj.mp h
  have hsub : (Finset.Ioc b a).image (fun r ↦ r * r) ⊆
      (Finset.Ioc (2 * X) (4 * X)).filter IsSquare := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hr_mem, rfl⟩
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ioc.mp hr_mem
    have hlow : 2 * X < r * r := Nat.sqrt_lt.mp hr_lo
    have hhigh : r * r ≤ 4 * X := Nat.le_sqrt.mp hr_hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow, hhigh⟩, IsSquare.mul_self r⟩
  calc
    K ≤ a - b := hK_le_sub
    _ = (Finset.Ioc b a).card := (Nat.card_Ioc b a).symm
    _ = ((Finset.Ioc b a).image (fun r ↦ r * r)).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ioc (2 * X) (4 * X)).filter IsSquare).card :=
          Finset.card_le_card hsub

/-- Helper deriving `Set.Infinite {m | P m}` from unboundedness of `(2 * X, 4 * X] ∩ P`. -/
private lemma infinite_of_tendsto_card_Ioc_two_four {P : ℕ → Prop} [DecidablePred P]
    (ht : Filter.Tendsto (fun X : ℕ ↦ ((Finset.Ioc (2 * X) (4 * X)).filter P).card)
      Filter.atTop Filter.atTop) :
    Set.Infinite {m | P m} := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨X, hX⟩ := Filter.tendsto_atTop_atTop.mp ht 1
  have h1 := hX (max X B) (le_max_left X B)
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega :
    0 < ((Finset.Ioc (2 * max X B) (4 * max X B)).filter P).card)
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.2, by omega⟩

/-- The set of prime numbers is infinite. -/
theorem infinite_prime : Set.Infinite {m : ℕ | Nat.Prime m} :=
  infinite_of_tendsto_card_Ioc_two_four tendsto_card_primes_Ioc_two_four

/-- For every `k ≥ 1`, the set of products of `k` distinct primes is infinite. -/
theorem infinite_distinctPrimeProduct {k : ℕ} (hk : 1 ≤ k) :
    Set.Infinite {m : ℕ | IsDistinctPrimeProduct k m} :=
  infinite_of_tendsto_card_Ioc_two_four (tendsto_card_distinctPrimeProduct_Ioc_two_four hk)

/-- The set of perfect squares is infinite. -/
theorem infinite_isSquare : Set.Infinite {m : ℕ | IsSquare m} :=
  infinite_of_tendsto_card_Ioc_two_four tendsto_card_isSquare_Ioc_two_four

end Papers.arxiv_2302_00143
