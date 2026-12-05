module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12434.Defs
public import Papers.arxiv_2307_12434.PermutationU
public import Papers.arxiv_2307_12434.PermutationV
public import Papers.arxiv_2307_12434.GenArndtRecurrence

/-!
# Parity-Restricted Compositions and Generalized Arndt Counts

Formalization of Theorems 4.4 and 4.5 and Corollary 4.6 of Brian Hopkins and Aram
Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`), connecting
generalized Arndt compositions $A(n, k)$ for negative $k$ with the parity-restricted composition
classes $C_{\mathrm{odd}}^{2k}(n)$ and $C_{\mathrm{even}}^{2k+1}(n)$:

- **Theorem 4.4**: `genArndtEquivOddBoundedEven` restricts `permU n` to
  an explicit bijection between $A(n, -2j)$ and $C_{\mathrm{odd}}^{2j}(n)$, proving
  `genArndtCount_neg_two_mul` and `genArndtCount_of_neg_even`.
- **Theorem 4.5**: `genArndtEquivEvenBoundedOdd` restricts `permV n` to
  an explicit bijection between $A(n, -2j - 1)$ and $C_{\mathrm{even}}^{2j+1}(n)$, proving
  `genArndtCount_neg_two_mul_sub_one` and `genArndtCount_of_neg_odd`.
- **Corollary 4.6**: `oddBoundedEvenCount_rec` and `evenBoundedOddCount_rec` deduce the linear
  recurrences for $c_{\mathrm{odd}}^{2k}(n)$ and $c_{\mathrm{even}}^{2k+1}(n)$ from
  `genArndtCount_rec_of_nonpos` (Theorem 4.2) for `3 ≤ n` and `k : ℕ` (including `1 ≤ k` in
  `parityBoundedCount_rec_of_pos`).
- **Benchmarks and Erratum 3**: verifies the `n = 5` counts and full-set identities from Section 4
  (`main.tex:546, 556`), proves sharpness of `3 ≤ n` at `n = 0` and `n = 2`, and formalizes the
  swapped-pairing counterexample (`erratum_cor_4_6_swapped_pairing`) for the prose sentence in the
  proof of Corollary 4.6 (`main.tex:569`).

## Main declarations

- `Papers.arxiv_2307_12434.genArndtEquivOddBoundedEven`,
  `Papers.arxiv_2307_12434.card_genArndtFinset_neg_two_mul`,
  `Papers.arxiv_2307_12434.genArndtCount_neg_two_mul`,
  `Papers.arxiv_2307_12434.genArndtCount_of_neg_even`.
- `Papers.arxiv_2307_12434.genArndtEquivEvenBoundedOdd`,
  `Papers.arxiv_2307_12434.card_genArndtFinset_neg_two_mul_sub_one`,
  `Papers.arxiv_2307_12434.genArndtCount_neg_two_mul_sub_one`,
  `Papers.arxiv_2307_12434.genArndtCount_of_neg_odd`.
- `Papers.arxiv_2307_12434.oddBoundedEvenCount_rec`,
  `Papers.arxiv_2307_12434.evenBoundedOddCount_rec`,
  `Papers.arxiv_2307_12434.parityBoundedCount_rec_of_pos`.
- `Papers.arxiv_2307_12434.erratum_cor_4_6_swapped_pairing`,
  `Papers.arxiv_2307_12434.parityBoundedCount_five_checks`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 4, Theorem 4.4 (, `main.tex:536-544`):
  `genArndtEquivOddBoundedEven`, `card_genArndtFinset_neg_two_mul`, `genArndtCount_neg_two_mul`,
  `genArndtCount_of_neg_even`.
- Section 4, Theorem 4.5 (, `main.tex:548-554`):
  `genArndtEquivEvenBoundedOdd`, `card_genArndtFinset_neg_two_mul_sub_one`,
  `genArndtCount_neg_two_mul_sub_one`, `genArndtCount_of_neg_odd`.
- Section 4, concrete `n = 5` checks (`main.tex:546, 556`): `parityBoundedCount_five_checks`.
- Section 4, Corollary 4.6 (`main.tex:560-570`): `oddBoundedEvenCount_rec`,
  `evenBoundedOddCount_rec`, `parityBoundedCount_rec_of_pos`, `erratum_cor_4_6_swapped_pairing`,
  `oddBoundedEvenCount_rec_false_at_zero_and_two`.

## Formalization Notes

3. Proof of Corollary 4.6 (`main.tex:569`): the prose states that Theorems 4.4 and 4.5 connect
   $c_{\mathrm{odd}}^{2k}(n)$ and $c_{\mathrm{even}}^{2k+1}(n)$ to $a(n, -2k - 1)$ and
   $a(n, -2k)$, respectively, swapping `-2k - 1` and `-2k`. In fact, Theorem 4.4 equates
   $c_{\mathrm{odd}}^{2k}(n) = a(n, -2k)$ and Theorem 4.5 equates
   $c_{\mathrm{even}}^{2k+1}(n) = a(n, -2k - 1)$ (as used in the displayed recurrence formulas
   themselves); at `n = 4, k = 1`, `c_odd^2(4) = 7 ≠ 8 = a(4, -3)` and
   `c_even^3(4) = 8 ≠ 7 = a(4, -2)` (`erratum_cor_4_6_swapped_pairing`).
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Theorem 4.4: Negative even $k$ and $C_{\mathrm{odd}}^{2j}(n)$ -/

/-- Explicit bijection between $A(n, -2j)$ and $C_{\mathrm{odd}}^{2j}(n)$ obtained by
restricting the permutation `permU n` (Theorem 4.4, ). -/
def genArndtEquivOddBoundedEven (n j : ℕ) :
    {c : Composition n // IsGenArndt c (-(2 * (j : ℤ)))} ≃
      {d : Composition n // HasOddOrBoundedEvenParts d j} :=
  Equiv.subtypeEquiv (permU n) fun _ ↦ hasOddOrBoundedEvenParts_permU_iff.symm

@[simp] theorem genArndtEquivOddBoundedEven_apply (n j : ℕ)
    (c : {c : Composition n // IsGenArndt c (-(2 * (j : ℤ)))}) :
    (genArndtEquivOddBoundedEven n j c).1 = permU n c.1 := by rfl

@[simp] theorem genArndtEquivOddBoundedEven_symm_apply (n j : ℕ)
    (d : {d : Composition n // HasOddOrBoundedEvenParts d j}) :
    ((genArndtEquivOddBoundedEven n j).symm d).1 = (permU n).symm d.1 := by rfl

/-- Cardinality identity for Theorem 4.4 on finite sets:
`#(genArndtFinset n (-(2 * j))) = #(oddBoundedEvenFinset n j)`. -/
theorem card_genArndtFinset_neg_two_mul (n j : ℕ) :
    #(genArndtFinset n (-(2 * (j : ℤ)))) = #(oddBoundedEvenFinset n j) := by
  classical
  rw [← Fintype.card_coe (genArndtFinset n _), ← Fintype.card_coe (oddBoundedEvenFinset n j)]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquiv (permU n) fun c ↦ ?_
  simp [mem_genArndtFinset, mem_oddBoundedEvenFinset, hasOddOrBoundedEvenParts_permU_iff]

/-- Integer-indexed count identity for Theorem 4.4: for all `n : ℤ` and `j : ℕ`,
$a(n, -2j) = c_{\mathrm{odd}}^{2j}(n)$. -/
theorem genArndtCount_neg_two_mul (n : ℤ) (j : ℕ) :
    genArndtCount n (-(2 * (j : ℤ))) = oddBoundedEvenCount n j := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [genArndtCount_natCast, oddBoundedEvenCount_natCast, card_genArndtFinset_neg_two_mul]
  · have hlt : n < 0 := not_le.mp hn
    rw [genArndtCount_of_neg hlt, oddBoundedEvenCount_of_neg hlt]

/-- Theorem 4.4: for every negative even integer `k < 0` and `n : ℤ`,
$a(n, k) = c_{\mathrm{odd}}^{-k}(n)$, where the upper parameter of `oddBoundedEvenCount` is the
half-index `(-k).toNat / 2` corresponding to `2 * ((-k).toNat / 2) = -k`. -/
theorem genArndtCount_of_neg_even (n : ℤ) {k : ℤ} (hk_neg : k < 0) (hk_even : Even k) :
    genArndtCount n k = oddBoundedEvenCount n ((-k).toNat / 2) := by
  rcases hk_even with ⟨m, hm⟩
  have hk_eq : k = -(2 * (((-k).toNat / 2 : ℕ) : ℤ)) := by omega
  conv_lhs => rw [hk_eq]
  exact genArndtCount_neg_two_mul n ((-k).toNat / 2)

/-! ### Theorem 4.5: Negative odd $k$ and $C_{\mathrm{even}}^{2j+1}(n)$ -/

/-- Explicit bijection between $A(n, -2j - 1)$ and $C_{\mathrm{even}}^{2j+1}(n)$ obtained by
restricting the permutation `permV n` (Theorem 4.5, ). -/
def genArndtEquivEvenBoundedOdd (n j : ℕ) :
    {c : Composition n // IsGenArndt c (-(2 * (j : ℤ) + 1))} ≃
      {d : Composition n // HasEvenOrBoundedOddParts d j} :=
  Equiv.subtypeEquiv (permV n) fun _ ↦ hasEvenOrBoundedOddParts_permV_iff.symm

@[simp] theorem genArndtEquivEvenBoundedOdd_apply (n j : ℕ)
    (c : {c : Composition n // IsGenArndt c (-(2 * (j : ℤ) + 1))}) :
    (genArndtEquivEvenBoundedOdd n j c).1 = permV n c.1 := by rfl

@[simp] theorem genArndtEquivEvenBoundedOdd_symm_apply (n j : ℕ)
    (d : {d : Composition n // HasEvenOrBoundedOddParts d j}) :
    ((genArndtEquivEvenBoundedOdd n j).symm d).1 = (permV n).symm d.1 := by rfl

/-- Cardinality identity for Theorem 4.5 on finite sets:
`#(genArndtFinset n (-(2 * j + 1))) = #(evenBoundedOddFinset n j)`. -/
theorem card_genArndtFinset_neg_two_mul_sub_one (n j : ℕ) :
    #(genArndtFinset n (-(2 * (j : ℤ) + 1))) = #(evenBoundedOddFinset n j) := by
  classical
  rw [← Fintype.card_coe (genArndtFinset n _), ← Fintype.card_coe (evenBoundedOddFinset n j)]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquiv (permV n) fun c ↦ ?_
  simp [mem_genArndtFinset, mem_evenBoundedOddFinset, hasEvenOrBoundedOddParts_permV_iff]

/-- Integer-indexed count identity for Theorem 4.5: for all `n : ℤ` and `j : ℕ`,
$a(n, -2j - 1) = c_{\mathrm{even}}^{2j+1}(n)$. -/
theorem genArndtCount_neg_two_mul_sub_one (n : ℤ) (j : ℕ) :
    genArndtCount n (-(2 * (j : ℤ) + 1)) = evenBoundedOddCount n j := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [genArndtCount_natCast, evenBoundedOddCount_natCast,
      card_genArndtFinset_neg_two_mul_sub_one]
  · have hlt : n < 0 := not_le.mp hn
    rw [genArndtCount_of_neg hlt, evenBoundedOddCount_of_neg hlt]

/-- Theorem 4.5: for every negative odd integer `k < 0` and `n : ℤ`,
$a(n, k) = c_{\mathrm{even}}^{-k}(n)$, where the parameter of `evenBoundedOddCount` is
`((-k).toNat - 1) / 2` corresponding to `2 * (((-k).toNat - 1) / 2) + 1 = -k`. -/
theorem genArndtCount_of_neg_odd (n : ℤ) {k : ℤ} (hk_neg : k < 0) (hk_odd : Odd k) :
    genArndtCount n k = evenBoundedOddCount n (((-k).toNat - 1) / 2) := by
  rcases hk_odd with ⟨m, hm⟩
  have hk_eq : k = -(2 * ((((-k).toNat - 1) / 2 : ℕ) : ℤ) + 1) := by omega
  conv_lhs => rw [hk_eq]
  exact genArndtCount_neg_two_mul_sub_one n (((-k).toNat - 1) / 2)

/-! ### Corollary 4.6: Recurrences for $c_{\mathrm{odd}}^{2k}(n)$ and
$c_{\mathrm{even}}^{2k+1}(n)$ -/

/-- Recurrence for $c_{\mathrm{odd}}^{2k}(n)$ (Corollary 4.6, second display): for all `3 ≤ n` and
all `k : ℕ`,
$c_{\mathrm{odd}}^{2k}(n) = c_{\mathrm{odd}}^{2k}(n - 1) + 2 c_{\mathrm{odd}}^{2k}(n - 2) -
c_{\mathrm{odd}}^{2k}(n - 2 - 2k)$. -/
theorem oddBoundedEvenCount_rec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    oddBoundedEvenCount n k =
      oddBoundedEvenCount ((n : ℤ) - 1) k + 2 * oddBoundedEvenCount ((n : ℤ) - 2) k -
        oddBoundedEvenCount ((n : ℤ) - 2 - 2 * (k : ℤ)) k := by
  rw [← genArndtCount_neg_two_mul (n : ℤ) k,
    ← genArndtCount_neg_two_mul ((n : ℤ) - 1) k,
    ← genArndtCount_neg_two_mul ((n : ℤ) - 2) k,
    ← genArndtCount_neg_two_mul ((n : ℤ) - 2 - 2 * (k : ℤ)) k]
  have hrec := genArndtCount_rec_of_nonpos hn (k := -(2 * (k : ℤ))) (by omega)
  have hsub : (n : ℤ) - 2 + -(2 * (k : ℤ)) = (n : ℤ) - 2 - 2 * (k : ℤ) := by omega
  rwa [hsub] at hrec

/-- Recurrence for $c_{\mathrm{even}}^{2k+1}(n)$ (Corollary 4.6, first display): for all `3 ≤ n`
and all `k : ℕ`,
$c_{\mathrm{even}}^{2k+1}(n) = c_{\mathrm{even}}^{2k+1}(n - 1) +
2 c_{\mathrm{even}}^{2k+1}(n - 2) - c_{\mathrm{even}}^{2k+1}(n - 2 - 2k - 1)$. -/
theorem evenBoundedOddCount_rec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    evenBoundedOddCount n k =
      evenBoundedOddCount ((n : ℤ) - 1) k + 2 * evenBoundedOddCount ((n : ℤ) - 2) k -
        evenBoundedOddCount ((n : ℤ) - 2 - 2 * (k : ℤ) - 1) k := by
  rw [← genArndtCount_neg_two_mul_sub_one (n : ℤ) k,
    ← genArndtCount_neg_two_mul_sub_one ((n : ℤ) - 1) k,
    ← genArndtCount_neg_two_mul_sub_one ((n : ℤ) - 2) k,
    ← genArndtCount_neg_two_mul_sub_one ((n : ℤ) - 2 - 2 * (k : ℤ) - 1) k]
  have hrec := genArndtCount_rec_of_nonpos hn (k := -(2 * (k : ℤ) + 1)) (by omega)
  have hsub : (n : ℤ) - 2 + -(2 * (k : ℤ) + 1) = (n : ℤ) - 2 - 2 * (k : ℤ) - 1 := by omega
  rwa [hsub] at hrec

/-- Corollary 4.6 (`main.tex:560-566`): for `1 ≤ k` and `3 ≤ n`, both
$c_{\mathrm{even}}^{2k+1}(n)$ and $c_{\mathrm{odd}}^{2k}(n)$ satisfy the stated four-term linear
recurrences. -/
theorem parityBoundedCount_rec_of_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    evenBoundedOddCount n k =
        evenBoundedOddCount ((n : ℤ) - 1) k + 2 * evenBoundedOddCount ((n : ℤ) - 2) k -
          evenBoundedOddCount ((n : ℤ) - 2 - 2 * (k : ℤ) - 1) k ∧
      oddBoundedEvenCount n k =
        oddBoundedEvenCount ((n : ℤ) - 1) k + 2 * oddBoundedEvenCount ((n : ℤ) - 2) k -
          oddBoundedEvenCount ((n : ℤ) - 2 - 2 * (k : ℤ)) k := by
  have hk_odd_neg : -(2 * (k : ℤ) + 1) < 0 := by omega
  have hk_odd : Odd (-(2 * (k : ℤ) + 1)) := ⟨-((k : ℤ) + 1), by omega⟩
  have hpar_odd : ((-( -(2 * (k : ℤ) + 1))).toNat - 1) / 2 = k := by omega
  have heven_rewrite : ∀ m : ℤ, evenBoundedOddCount m k = genArndtCount m (-(2 * (k : ℤ) + 1)) := by
    intro m
    have h := (genArndtCount_of_neg_odd m hk_odd_neg hk_odd).symm
    rwa [hpar_odd] at h
  have hk_even_neg : -(2 * (k : ℤ)) < 0 := by omega
  have hk_even : Even (-(2 * (k : ℤ))) := ⟨-(k : ℤ), by omega⟩
  have hpar_even : (-(-(2 * (k : ℤ)))).toNat / 2 = k := by omega
  have hodd_rewrite : ∀ m : ℤ, oddBoundedEvenCount m k = genArndtCount m (-(2 * (k : ℤ))) := by
    intro m
    have h := (genArndtCount_of_neg_even m hk_even_neg hk_even).symm
    rwa [hpar_even] at h
  refine ⟨?_, ?_⟩
  · rw [heven_rewrite, heven_rewrite ((n : ℤ) - 1), heven_rewrite ((n : ℤ) - 2),
      heven_rewrite ((n : ℤ) - 2 - 2 * (k : ℤ) - 1)]
    have hrec := genArndtCount_rec_of_nonpos hn (k := -(2 * (k : ℤ) + 1)) (by omega)
    have hsub : (n : ℤ) - 2 + -(2 * (k : ℤ) + 1) = (n : ℤ) - 2 - 2 * (k : ℤ) - 1 := by omega
    rwa [hsub] at hrec
  · rw [hodd_rewrite, hodd_rewrite ((n : ℤ) - 1), hodd_rewrite ((n : ℤ) - 2),
      hodd_rewrite ((n : ℤ) - 2 - 2 * (k : ℤ))]
    have hrec := genArndtCount_rec_of_nonpos hn (k := -(2 * (k : ℤ))) (by omega)
    have hsub : (n : ℤ) - 2 + -(2 * (k : ℤ)) = (n : ℤ) - 2 - 2 * (k : ℤ) := by omega
    rwa [hsub] at hrec

/-! ### Benchmarks, boundary checks, and Erratum 3 -/

private lemma genArndtCount_zero_one_two (k : ℤ) :
    genArndtCount 0 k = 1 ∧ genArndtCount 1 k = 1 ∧
      genArndtCount 2 k = if k < 0 then 2 else 1 := by
  refine ⟨by simpa using genArndtCount_natCast 0 k,
    by simpa [card_genArndtFinset_one k] using genArndtCount_natCast 1 k, ?_⟩
  have h := genArndtCount_natCast 2 k
  rw [card_genArndtFinset_two k] at h
  split_ifs at h ⊢ <;> simpa using h

private lemma genArndtCount_four_neg_two : genArndtCount 4 (-2) = 7 := by
  obtain ⟨h0, h1, h2⟩ := genArndtCount_zero_one_two (-2)
  have h2' : genArndtCount 2 (-2) = 2 := by simpa using h2
  have hm1 : genArndtCount (-1) (-2) = 0 := genArndtCount_of_neg (by omega) (-2)
  have h3 : genArndtCount 3 (-2) = genArndtCount 2 (-2) + 2 * genArndtCount 1 (-2) -
      genArndtCount (-1) (-2) :=
    genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -2) (by omega)
  have h4 : genArndtCount 4 (-2) = genArndtCount 3 (-2) + 2 * genArndtCount 2 (-2) -
      genArndtCount 0 (-2) :=
    genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -2) (by omega)
  omega

private lemma genArndtCount_four_neg_three : genArndtCount 4 (-3) = 8 := by
  obtain ⟨h0, h1, h2⟩ := genArndtCount_zero_one_two (-3)
  have h2' : genArndtCount 2 (-3) = 2 := by simpa using h2
  have hm2 : genArndtCount (-2) (-3) = 0 := genArndtCount_of_neg (by omega) (-3)
  have hm1 : genArndtCount (-1) (-3) = 0 := genArndtCount_of_neg (by omega) (-3)
  have h3 : genArndtCount 3 (-3) = genArndtCount 2 (-3) + 2 * genArndtCount 1 (-3) -
      genArndtCount (-2) (-3) :=
    genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -3) (by omega)
  have h4 : genArndtCount 4 (-3) = genArndtCount 3 (-3) + 2 * genArndtCount 2 (-3) -
      genArndtCount (-1) (-3) :=
    genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -3) (by omega)
  omega

/-- Erratum 3 witness (`main.tex:569`): the prose in the proof of Corollary 4.6 pairs
$c_{\mathrm{odd}}^{2k}(n)$ with $a(n, -2k - 1)$ and $c_{\mathrm{even}}^{2k+1}(n)$ with
$a(n, -2k)$, which is false at `n = 4, k = 1`: `c_odd^2(4) = 7 ≠ 8 = a(4, -3)` and
`c_even^3(4) = 8 ≠ 7 = a(4, -2)`. The true pairings are `c_odd^2(4) = a(4, -2) = 7` and
`c_even^3(4) = a(4, -3) = 8`. -/
theorem erratum_cor_4_6_swapped_pairing :
    oddBoundedEvenCount 4 1 = 7 ∧
      evenBoundedOddCount 4 1 = 8 ∧
      genArndtCount 4 (-2) = 7 ∧
      genArndtCount 4 (-3) = 8 ∧
      oddBoundedEvenCount 4 1 ≠ genArndtCount 4 (-3) ∧
      evenBoundedOddCount 4 1 ≠ genArndtCount 4 (-2) := by
  have hodd : oddBoundedEvenCount 4 1 = 7 := by
    have h : genArndtCount 4 (-2) = oddBoundedEvenCount 4 1 :=
      genArndtCount_neg_two_mul 4 1
    rw [← h]
    exact genArndtCount_four_neg_two
  have heven : evenBoundedOddCount 4 1 = 8 := by
    have h : genArndtCount 4 (-3) = evenBoundedOddCount 4 1 :=
      genArndtCount_neg_two_mul_sub_one 4 1
    rw [← h]
    exact genArndtCount_four_neg_three
  have ha2 : genArndtCount 4 (-2) = 7 := genArndtCount_four_neg_two
  have ha3 : genArndtCount 4 (-3) = 8 := genArndtCount_four_neg_three
  refine ⟨hodd, heven, ha2, ha3, ?_, ?_⟩ <;> omega

/-- Boundary sharpness for Corollary 4.6: the linear recurrence for `oddBoundedEvenCount` fails
at `n = 0` (`1 ≠ 0`) and at `n = 2` (`2 ≠ 3`) when `k = 1`, justifying the standing hypothesis
`3 ≤ n` (inherited from Theorem 4.2). -/
theorem oddBoundedEvenCount_rec_false_at_zero_and_two :
    oddBoundedEvenCount 0 1 ≠
        oddBoundedEvenCount ((0 : ℤ) - 1) 1 + 2 * oddBoundedEvenCount ((0 : ℤ) - 2) 1 -
          oddBoundedEvenCount ((0 : ℤ) - 2 - 2 * (1 : ℤ)) 1 ∧
      oddBoundedEvenCount 2 1 ≠
        oddBoundedEvenCount ((2 : ℤ) - 1) 1 + 2 * oddBoundedEvenCount ((2 : ℤ) - 2) 1 -
          oddBoundedEvenCount ((2 : ℤ) - 2 - 2 * (1 : ℤ)) 1 := by
  obtain ⟨h0, h1, h2⟩ := genArndtCount_zero_one_two (-2)
  have h2' : genArndtCount 2 (-2) = 2 := by simpa using h2
  have ho0 : oddBoundedEvenCount 0 1 = 1 :=
    (genArndtCount_neg_two_mul 0 1).symm.trans h0
  have ho1 : oddBoundedEvenCount 1 1 = 1 :=
    (genArndtCount_neg_two_mul 1 1).symm.trans h1
  have ho2 : oddBoundedEvenCount 2 1 = 2 :=
    (genArndtCount_neg_two_mul 2 1).symm.trans h2'
  have hm1 : oddBoundedEvenCount (-1) 1 = 0 := oddBoundedEvenCount_of_neg (by omega) 1
  have hm2 : oddBoundedEvenCount (-2) 1 = 0 := oddBoundedEvenCount_of_neg (by omega) 1
  have hm4 : oddBoundedEvenCount (-4) 1 = 0 := oddBoundedEvenCount_of_neg (by omega) 1
  change oddBoundedEvenCount 0 1 ≠
      oddBoundedEvenCount (-1) 1 + 2 * oddBoundedEvenCount (-2) 1 - oddBoundedEvenCount (-4) 1 ∧
    oddBoundedEvenCount 2 1 ≠
      oddBoundedEvenCount 1 1 + 2 * oddBoundedEvenCount 0 1 - oddBoundedEvenCount (-2) 1
  constructor <;> omega

/-- Concrete `n = 5` checks from Section 4 (`main.tex:546, 556`):
- `c_odd^0(5) = a(5, 0) = 5`, `c_odd^2(5) = a(5, -2) = 14`, `c_odd^4(5) = a(5, -4) = 16`,
  and `C_odd^4(5) = C(5)`;
- `c_even^1(5) = a(5, -1) = 10`, `c_even^3(5) = a(5, -3) = 15`, `c_even^5(5) = a(5, -5) = 16`,
  and `C_even^5(5) = C(5)`. -/
theorem parityBoundedCount_five_checks :
    #(oddBoundedEvenFinset 5 0) = 5 ∧
      #(oddBoundedEvenFinset 5 1) = 14 ∧
      #(oddBoundedEvenFinset 5 2) = 16 ∧
      oddBoundedEvenFinset 5 2 = Finset.univ ∧
      #(evenBoundedOddFinset 5 0) = 10 ∧
      #(evenBoundedOddFinset 5 1) = 15 ∧
      #(evenBoundedOddFinset 5 2) = 16 ∧
      evenBoundedOddFinset 5 2 = Finset.univ := by
  have h5_0 : #(oddBoundedEvenFinset 5 0) = 5 := by
    have hcard : (#(oddBoundedEvenFinset 5 0) : ℤ) = genArndtCount 5 0 := by
      rw [← card_genArndtFinset_neg_two_mul 5 0]
      exact (genArndtCount_natCast 5 0).symm
    have h0 := (genArndtCount_zero_one_two 0).1
    have h1 := (genArndtCount_zero_one_two 0).2.1
    have h2 : genArndtCount 2 0 = 1 := by simpa using (genArndtCount_zero_one_two 0).2.2
    have h3 : genArndtCount 3 0 = genArndtCount 2 0 + 2 * genArndtCount 1 0 -
        genArndtCount 1 0 := by
      simpa using genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := 0) (by omega)
    have h4 : genArndtCount 4 0 = genArndtCount 3 0 + 2 * genArndtCount 2 0 -
        genArndtCount 2 0 := by
      simpa using genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := 0) (by omega)
    have h5 : genArndtCount 5 0 = genArndtCount 4 0 + 2 * genArndtCount 3 0 -
        genArndtCount 3 0 := by
      simpa using genArndtCount_rec_of_nonpos (n := 5) (by omega) (k := 0) (by omega)
    omega
  have h5_2 : #(oddBoundedEvenFinset 5 1) = 14 := by
    have hcard : (#(oddBoundedEvenFinset 5 1) : ℤ) = genArndtCount 5 (-2) := by
      rw [← card_genArndtFinset_neg_two_mul 5 1]
      exact (genArndtCount_natCast 5 (-2)).symm
    have hfive := genArndtCount_five_neg_two
    omega
  have hc5 : Fintype.card (Composition 5) = 16 := by
    rw [composition_card]; decide
  have huniv_odd : oddBoundedEvenFinset 5 2 = Finset.univ := by
    ext c
    simp only [mem_oddBoundedEvenFinset, Finset.mem_univ, iff_true, hasOddOrBoundedEvenParts_def]
    intro x hx
    rcases Nat.even_or_odd x with ⟨m, hm⟩ | ho
    · have hxle := c.blocks_le hx
      exact Or.inr ⟨⟨m, hm⟩, by omega⟩
    · exact Or.inl ho
  have h5_4 : #(oddBoundedEvenFinset 5 2) = 16 := by
    rw [huniv_odd, Finset.card_univ, hc5]
  have h5_m1 : #(evenBoundedOddFinset 5 0) = 10 := by
    have hcard : (#(evenBoundedOddFinset 5 0) : ℤ) = genArndtCount 5 (-1) := by
      rw [← card_genArndtFinset_neg_two_mul_sub_one 5 0]
      exact (genArndtCount_natCast 5 (-1)).symm
    have h0 := (genArndtCount_zero_one_two (-1)).1
    have h1 := (genArndtCount_zero_one_two (-1)).2.1
    have h2 : genArndtCount 2 (-1) = 2 := by simpa using (genArndtCount_zero_one_two (-1)).2.2
    have h3 : genArndtCount 3 (-1) = genArndtCount 2 (-1) + 2 * genArndtCount 1 (-1) -
        genArndtCount 0 (-1) :=
      genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -1) (by omega)
    have h4 : genArndtCount 4 (-1) = genArndtCount 3 (-1) + 2 * genArndtCount 2 (-1) -
        genArndtCount 1 (-1) :=
      genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -1) (by omega)
    have h5 : genArndtCount 5 (-1) = genArndtCount 4 (-1) + 2 * genArndtCount 3 (-1) -
        genArndtCount 2 (-1) :=
      genArndtCount_rec_of_nonpos (n := 5) (by omega) (k := -1) (by omega)
    omega
  have h5_m3 : #(evenBoundedOddFinset 5 1) = 15 := by
    have hcard : (#(evenBoundedOddFinset 5 1) : ℤ) = genArndtCount 5 (-3) := by
      rw [← card_genArndtFinset_neg_two_mul_sub_one 5 1]
      exact (genArndtCount_natCast 5 (-3)).symm
    have h0 := (genArndtCount_zero_one_two (-3)).1
    have h1 := (genArndtCount_zero_one_two (-3)).2.1
    have h2 : genArndtCount 2 (-3) = 2 := by simpa using (genArndtCount_zero_one_two (-3)).2.2
    have hm1 : genArndtCount (-1) (-3) = 0 := genArndtCount_of_neg (by omega) (-3)
    have hm2 : genArndtCount (-2) (-3) = 0 := genArndtCount_of_neg (by omega) (-3)
    have h3 : genArndtCount 3 (-3) = genArndtCount 2 (-3) + 2 * genArndtCount 1 (-3) -
        genArndtCount (-2) (-3) :=
      genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -3) (by omega)
    have h4 : genArndtCount 4 (-3) = genArndtCount 3 (-3) + 2 * genArndtCount 2 (-3) -
        genArndtCount (-1) (-3) :=
      genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -3) (by omega)
    have h5 : genArndtCount 5 (-3) = genArndtCount 4 (-3) + 2 * genArndtCount 3 (-3) -
        genArndtCount 0 (-3) :=
      genArndtCount_rec_of_nonpos (n := 5) (by omega) (k := -3) (by omega)
    omega
  have huniv_even : evenBoundedOddFinset 5 2 = Finset.univ :=
    evenBoundedOddFinset_eq_univ_of_le (by omega)
  have h5_m5 : #(evenBoundedOddFinset 5 2) = 16 := by
    rw [huniv_even, Finset.card_univ, hc5]
  exact ⟨h5_0, h5_2, h5_4, huniv_odd, h5_m1, h5_m3, h5_m5, huniv_even⟩

end Papers.arxiv_2307_12434
