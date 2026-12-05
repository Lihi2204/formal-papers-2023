module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2302_13327.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Part Products, Second-Largest Products, and Refined Splitting Bounds

This module bridges `compProd` on `Composition n` with `Combinatorics.maxPartProduct` and
`Combinatorics.posCompositions` from `PaperLib.Combinatorics.Enumerative.MaxPartProduct`,
evaluates the maximizer counts $S(n)$ across residue classes modulo $3$, proves the submaximal
(second-largest product) bounds $Z(n)$ together with a local discrepancy and sharp repair for
$n \ge 10$, $n \equiv 1 \pmod 3$, and establishes the product splitting upper bounds needed for
the geometric generating sequence $q^{g_d}(n)$.

## Main declarations

- `compProd_eq_blocks_prod`, `compProd_le_maxPartProduct`,
  `exists_composition_compProd_eq_maxPartProduct`: bridge between `compProd` and
  `Combinatorics.maxPartProduct`.
- `lemma_2_1_max_mod_zero`, `lemma_2_1_max_mod_one`, `lemma_2_1_max_mod_two`: maximum part
  products and attainment witnesses for $n \ge 2$ across residue classes modulo $3$.
- `card_filter_posCompositions_prod_eq_maxPartProduct_mod_zero`,
  `card_filter_posCompositions_prod_eq_maxPartProduct_mod_one`,
  `card_filter_posCompositions_prod_eq_maxPartProduct_mod_two`: exact maximizer counts $S(n)$.
- `prod_le_eight_mul_three_pow_of_mod_zero`,
  `exists_mem_posCompositions_prod_eq_eight_mul_three_pow`, `prod_le_three_of_four`,
  `exists_mem_posCompositions_four_prod_eq_three`, `prod_le_ten_of_seven`,
  `exists_mem_posCompositions_seven_prod_eq_ten`: second-largest part product bounds and
  attainment witnesses for $n \equiv 0 \pmod 3$ ($n \ge 6$), $n = 4$, and $n = 7$.
- `erratum_lemma2_1_at_ten`, `erratum_lemma2_1_mod_one_ge_ten`,
  `erratum_lemma2_1_composition_mod_one_ge_ten`, `not_lemma_2_1_second_max_mod_one`,
  `prod_le_thirtyTwo_mul_three_pow_of_mod_one`,
  `exists_mem_posCompositions_prod_eq_thirtyTwo_mul_three_pow`: counterexamples and formal
  refutation of the claimed formula $10 \cdot 3^{(n - 7) / 3}$ for $n \ge 10$,
  $n \equiv 1 \pmod 3$, and sharp repair $32 \cdot 3^{(n - 10) / 3}$.
- `prod_map_le_pow_mul_prod_map_zero`, `prod_map_le_pow_add_second_mul_prod_map_zero`:
  coarse and refined product splitting bounds under the growth condition on $g_d$.

## Source correspondence

- `main.tex`:
  - Section 2.1, Lemma 2.1 (`main.tex:807-828`): maximum and second-largest part products.
  - Section 2.1, proof of Lemma 2.2 (`main.tex:895-941`): maximizer counts $S(n)$ and product
    splitting estimates.

## Formalization notes

Lemma 2.1 in `main.tex` (`main.tex:818-827`, `arXiv:2302.13327v1`)
states that for $n \ge 6$ with $n \equiv 1 \pmod 3$, the second-largest part product is
$10 \cdot 3^{(n - 7)/3}$. This holds at $n = 7$ (`10`), while for every $n \ge 10$ with
$n \equiv 1 \pmod 3$, the composition $[2, 2, 2, 2, 2]$ followed by $(n - 10)/3$ copies of $3$ has
product $32 \cdot 3^{(n - 10)/3}$, strictly above $10 \cdot 3^{(n - 7)/3} = 30 \cdot 3^{(n - 10)/3}$
and strictly below the maximum $36 \cdot 3^{(n - 10)/3}$. The sharp second-largest value is
$32 \cdot 3^{(n - 10)/3}$.
-/

public section

namespace Papers.arxiv_2302_13327

open scoped Finset

/-! ### 1. Bridge between `compProd` and `Combinatorics.maxPartProduct` -/

/-- The part product `compProd c` of a `Composition n` equals `c.blocks.prod`. -/
theorem compProd_eq_blocks_prod {n : ℕ} (c : Composition n) : compProd c = c.blocks.prod := by
  rw [compProd_def, ← List.prod_ofFn, Composition.ofFn_blocksFun]

/-- Every integer composition `c : Composition n` satisfies
`compProd c ≤ Combinatorics.maxPartProduct n`. -/
theorem compProd_le_maxPartProduct {n : ℕ} (c : Composition n) :
    compProd c ≤ Combinatorics.maxPartProduct n := by
  rw [compProd_eq_blocks_prod]
  exact Combinatorics.prod_le_maxPartProduct_of_mem_posCompositions
    (Combinatorics.compositionEquivPosCompositions n c).2

/-- For every `n : ℕ`, there exists a composition `c : Composition n` whose part product equals
`Combinatorics.maxPartProduct n`. -/
theorem exists_composition_compProd_eq_maxPartProduct (n : ℕ) :
    ∃ c : Composition n, compProd c = Combinatorics.maxPartProduct n := by
  obtain ⟨K, hK, hprod⟩ := Combinatorics.exists_mem_posCompositions_prod_eq_maxPartProduct n
  refine ⟨(Combinatorics.compositionEquivPosCompositions n).symm ⟨K, hK⟩, ?_⟩
  rw [compProd_eq_blocks_prod, Combinatorics.compositionEquivPosCompositions_symm_apply_blocks]
  exact hprod

/-- For `n ≥ 2` with `n % 3 = 0`, every composition of `n` has part product at most
`3 ^ (n / 3)`, and this bound is attained. -/
theorem lemma_2_1_max_mod_zero {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 0) :
    (∀ c : Composition n, compProd c ≤ 3 ^ (n / 3)) ∧
      ∃ c : Composition n, compProd c = 3 ^ (n / 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) := ⟨n / 3 - 1, by omega⟩
  have hmax : Combinatorics.maxPartProduct (3 * (k + 1)) = 3 ^ (3 * (k + 1) / 3) := by
    rw [Combinatorics.maxPartProduct_three_mul, Nat.mul_div_right _ (by decide)]
  exact ⟨fun c ↦ hmax ▸ compProd_le_maxPartProduct c,
    hmax ▸ exists_composition_compProd_eq_maxPartProduct (3 * (k + 1))⟩

/-- For `n ≥ 2` with `n % 3 = 1`, every composition of `n` has part product at most
`4 * 3 ^ ((n - 4) / 3)`, and this bound is attained. -/
theorem lemma_2_1_max_mod_one {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 1) :
    (∀ c : Composition n, compProd c ≤ 4 * 3 ^ ((n - 4) / 3)) ∧
      ∃ c : Composition n, compProd c = 4 * 3 ^ ((n - 4) / 3) := by
  have hmax : Combinatorics.maxPartProduct n = 4 * 3 ^ ((n - 4) / 3) :=
    Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod
  exact ⟨fun c ↦ hmax ▸ compProd_le_maxPartProduct c,
    hmax ▸ exists_composition_compProd_eq_maxPartProduct n⟩

/-- For `n ≥ 2` with `n % 3 = 2`, every composition of `n` has part product at most
`2 * 3 ^ ((n - 2) / 3)`, and this bound is attained. -/
theorem lemma_2_1_max_mod_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    (∀ c : Composition n, compProd c ≤ 2 * 3 ^ ((n - 2) / 3)) ∧
      ∃ c : Composition n, compProd c = 2 * 3 ^ ((n - 2) / 3) := by
  have hmax : Combinatorics.maxPartProduct n = 2 * 3 ^ ((n - 2) / 3) :=
    Combinatorics.maxPartProduct_of_mod_three_eq_two hn hmod
  exact ⟨fun c ↦ hmax ▸ compProd_le_maxPartProduct c,
    hmax ▸ exists_composition_compProd_eq_maxPartProduct n⟩

/-! ### 2. Maximizer Counts $S(n)$ Across Residue Classes Modulo $3$ -/

private lemma card_filter_posCompositions_eq_sum_length (n p : ℕ) :
    #((Combinatorics.posCompositions n).filter fun K ↦ K.prod = p) =
      ∑ ℓ ∈ Finset.range (n + 1),
        #((Combinatorics.posCompositionsOfLength ℓ n).filter fun K ↦ K.prod = p) := by
  simp only [Finset.card_filter]
  exact Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength n
    (fun K ↦ if K.prod = p then 1 else 0)

/-- For `n ≥ 2` with `n % 3 = 0`, exactly one positive composition of `n` achieves the maximum
part product `Combinatorics.maxPartProduct n`. -/
theorem card_filter_posCompositions_prod_eq_maxPartProduct_mod_zero {n : ℕ}
    (hn : 2 ≤ n) (hmod : n % 3 = 0) :
    #((Combinatorics.posCompositions n).filter
      fun K ↦ K.prod = Combinatorics.maxPartProduct n) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) := ⟨n / 3 - 1, by omega⟩
  rw [Combinatorics.maxPartProduct_three_mul, card_filter_posCompositions_eq_sum_length,
    Finset.sum_eq_single (k + 1)]
  · exact Combinatorics.card_filter_prod_eq_three_pow (k + 1)
  · intro ℓ _ hne
    rw [Combinatorics.filter_prod_eq_three_pow_of_ne hne, Finset.card_empty]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- For `n ≥ 2` with `n % 3 = 1`, the number of positive compositions of `n` achieving
`Combinatorics.maxPartProduct n` equals `(n - 1) * (n + 8) / 18`. -/
theorem card_filter_posCompositions_prod_eq_maxPartProduct_mod_one {n : ℕ}
    (hn : 2 ≤ n) (hmod : n % 3 = 1) :
    (#((Combinatorics.posCompositions n).filter
        fun K ↦ K.prod = Combinatorics.maxPartProduct n) : ℝ) =
      ((n : ℝ) - 1) * ((n : ℝ) + 8) / 18 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 4 := ⟨(n - 4) / 3, by omega⟩
  have hcard :
      #((Combinatorics.posCompositions (3 * k + 4)).filter
        fun K ↦ K.prod = Combinatorics.maxPartProduct (3 * k + 4)) =
          k + 1 + (k + 2).choose 2 := by
    rw [Combinatorics.maxPartProduct_three_mul_add_four,
      card_filter_posCompositions_eq_sum_length,
      ← Finset.sum_subset (s₁ := {k + 1, k + 2})
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ; omega))]
    · rw [Finset.sum_pair (by omega),
        Combinatorics.card_filter_prod_eq_four_mul_three_pow_succ k,
        Combinatorics.card_filter_prod_eq_four_mul_three_pow_add_two k]
    · intro ℓ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Combinatorics.filter_prod_eq_four_mul_three_pow_of_ne hnot.1 hnot.2, Finset.card_empty]
  rw [hcard]
  have hch : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hprod : (2 * m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      rw [hprod, Nat.mul_div_right _ (by decide)]
    · have hprod : (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) := by ring
      rw [hprod, Nat.mul_div_right _ (by decide)]
  have hch_real : ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
    have h2 : (2 : ℝ) * ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      exact_mod_cast hch
    linarith
  push_cast
  rw [hch_real]
  ring

/-- For `n ≥ 2` with `n % 3 = 2`, the number of positive compositions of `n` achieving
`Combinatorics.maxPartProduct n` equals `(n + 1) / 3`. -/
theorem card_filter_posCompositions_prod_eq_maxPartProduct_mod_two {n : ℕ}
    (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    #((Combinatorics.posCompositions n).filter
      fun K ↦ K.prod = Combinatorics.maxPartProduct n) = (n + 1) / 3 := by
  rw [Combinatorics.maxPartProduct_of_mod_three_eq_two hn hmod]
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨(n - 2) / 3, by omega⟩
  rw [show (3 * k + 2 - 2) / 3 = k by omega, card_filter_posCompositions_eq_sum_length,
    show (3 * k + 2 + 1) / 3 = k + 1 by omega, Finset.sum_eq_single (k + 1)]
  · exact Combinatorics.card_filter_prod_eq_two_mul_three_pow k
  · intro ℓ _ hne
    rw [Combinatorics.filter_prod_eq_two_mul_three_pow_of_ne hne, Finset.card_empty]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ### 3. Second-Largest Products $Z(n)$ and Discrepancy for $n \equiv 1 \pmod 3$, $n \ge 10$ -/

/-- For `n ≥ 6` with `n % 3 = 0`, every submaximal positive composition of `n` satisfies
`K.prod ≤ 8 * 3 ^ ((n - 6) / 3)`. -/
theorem prod_le_eight_mul_three_pow_of_mod_zero {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 0)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions n)
    (hlt : K.prod < Combinatorics.maxPartProduct n) :
    K.prod ≤ 8 * 3 ^ ((n - 6) / 3) := by
  have hsum : K.sum = n := (Combinatorics.mem_posCompositions_iff.mp hK).2
  have hgap := Combinatorics.nine_mul_prod_le_eight_mul_maxPartProduct (hsum.symm ▸ hlt)
  rw [hsum, Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod] at hgap
  have hpow : 3 ^ (n / 3) = 9 * 3 ^ ((n - 6) / 3) := by
    rw [show n / 3 = (n - 6) / 3 + 2 by omega, pow_add]
    ring
  rw [hpow] at hgap
  have h9 : 9 * K.prod ≤ 9 * (8 * 3 ^ ((n - 6) / 3)) := by omega
  exact Nat.le_of_mul_le_mul_left h9 (by decide)

/-- For `n ≥ 6` with `n % 3 = 0`, the second-largest product `8 * 3 ^ ((n - 6) / 3)` is attained
by `[2, 2, 2] ++ List.replicate ((n - 6) / 3) 3`. -/
theorem exists_mem_posCompositions_prod_eq_eight_mul_three_pow {n : ℕ}
    (hn : 6 ≤ n) (hmod : n % 3 = 0) :
    ∃ K ∈ Combinatorics.posCompositions n, K.prod = 8 * 3 ^ ((n - 6) / 3) := by
  refine ⟨[2, 2, 2] ++ List.replicate ((n - 6) / 3) 3,
    Combinatorics.mem_posCompositions_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.mp hx with h2 | h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl <;> decide
    · rw [(List.mem_replicate.mp h3).2]; decide
  · simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
    omega
  · simp only [List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate]
    ring

/-- Every submaximal positive composition of `4` has product at most `3`. -/
theorem prod_le_three_of_four {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions 4)
    (hlt : K.prod < Combinatorics.maxPartProduct 4) : K.prod ≤ 3 := by
  have hsum : K.sum = 4 := (Combinatorics.mem_posCompositions_iff.mp hK).2
  have hmax : Combinatorics.maxPartProduct K.sum = 4 := by rw [hsum]; decide
  rw [← hsum] at hlt
  omega

/-- The submaximal product `3` at `n = 4` is attained by `[3, 1]`. -/
theorem exists_mem_posCompositions_four_prod_eq_three :
    ∃ K ∈ Combinatorics.posCompositions 4, K.prod = 3 :=
  ⟨[3, 1], Combinatorics.mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩

private lemma not_eleven_dvd_prod_of_forall_le {L : List ℕ} (hpos : ∀ k ∈ L, 1 ≤ k)
    (hle : ∀ k ∈ L, k ≤ 7) : ¬ 11 ∣ L.prod := by
  induction L with
  | nil => decide
  | cons a L ih =>
    simp only [List.prod_cons]
    have ha1 : 1 ≤ a := hpos a (by simp)
    have ha7 : a ≤ 7 := hle a (by simp)
    have hna : ¬ 11 ∣ a := by omega
    have hnL : ¬ 11 ∣ L.prod := ih (fun k hk ↦ hpos k (by simp [hk]))
      (fun k hk ↦ hle k (by simp [hk]))
    intro hdvd
    exact ((by decide : Nat.Prime 11).dvd_mul.mp hdvd).elim hna hnL

/-- Every submaximal positive composition of `7` has product at most `10`, since `11` cannot
divide a product of parts at most `7`. -/
theorem prod_le_ten_of_seven {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions 7)
    (hlt : K.prod < Combinatorics.maxPartProduct 7) : K.prod ≤ 10 := by
  have hmax : Combinatorics.maxPartProduct 7 = 12 := by decide
  rcases Combinatorics.mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
  have hpart : ∀ k ∈ K, k ≤ 7 := fun k hk ↦ hsum ▸ List.le_sum_of_mem hk
  have hne11 : K.prod ≠ 11 := fun h11 ↦
    not_eleven_dvd_prod_of_forall_le hpos hpart (h11 ▸ dvd_rfl)
  omega

/-- The submaximal product `10` at `n = 7` is attained by `[5, 2]`. -/
theorem exists_mem_posCompositions_seven_prod_eq_ten :
    ∃ K ∈ Combinatorics.posCompositions 7, K.prod = 10 :=
  ⟨[5, 2], Combinatorics.mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩

/-- For `n ≥ 10` with `n % 3 = 1`, the sharp second-largest product `32 * 3 ^ ((n - 10) / 3)` is
attained by `[2, 2, 2, 2, 2] ++ List.replicate ((n - 10) / 3) 3`. -/
theorem exists_mem_posCompositions_prod_eq_thirtyTwo_mul_three_pow {n : ℕ}
    (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    ∃ K ∈ Combinatorics.posCompositions n, K.prod = 32 * 3 ^ ((n - 10) / 3) := by
  refine ⟨[2, 2, 2, 2, 2] ++ List.replicate ((n - 10) / 3) 3,
    Combinatorics.mem_posCompositions_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.mp hx with h2 | h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [(List.mem_replicate.mp h3).2]; decide
  · simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
    omega
  · simp only [List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate]
    ring

/-- Counterexample at `n = 10`: `[2, 2, 2, 2, 2]` has product `32`, strictly less than the
maximum `36` yet strictly greater than `10 * 3 ^ ((10 - 7) / 3) = 30`. -/
theorem erratum_lemma2_1_at_ten :
    ∃ K ∈ Combinatorics.posCompositions 10,
      K.prod < Combinatorics.maxPartProduct 10 ∧ 10 * 3 ^ ((10 - 7) / 3) < K.prod :=
  ⟨[2, 2, 2, 2, 2], Combinatorics.mem_posCompositions_iff.mpr ⟨by decide, by decide⟩,
    by decide, by decide⟩

/-- Counterexample for every `n ≥ 10` with `n % 3 = 1`: `[2, 2, 2, 2, 2]` appended with
`(n - 10) / 3` copies of `3` has product `32 * 3 ^ ((n - 10) / 3)`, strictly exceeding
`10 * 3 ^ ((n - 7) / 3)` and strictly below `Combinatorics.maxPartProduct n`. -/
theorem erratum_lemma2_1_mod_one_ge_ten {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    ∃ K ∈ Combinatorics.posCompositions n,
      K.prod < Combinatorics.maxPartProduct n ∧ 10 * 3 ^ ((n - 7) / 3) < K.prod := by
  obtain ⟨K, hK, hprod⟩ := exists_mem_posCompositions_prod_eq_thirtyTwo_mul_three_pow hn hmod
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hprod, Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod,
      show (n - 4) / 3 = (n - 10) / 3 + 2 by omega, pow_add]
    have hpow : 0 < 3 ^ ((n - 10) / 3) := Nat.pow_pos (by decide)
    nlinarith
  · rw [hprod, show (n - 7) / 3 = (n - 10) / 3 + 1 by omega, pow_add]
    have hpow : 0 < 3 ^ ((n - 10) / 3) := Nat.pow_pos (by decide)
    nlinarith

/-- Composition witness for every `n ≥ 10` with `n % 3 = 1`: there exists `c : Composition n`
with `compProd c < 4 * 3 ^ ((n - 4) / 3)` and `10 * 3 ^ ((n - 7) / 3) < compProd c`. -/
theorem erratum_lemma2_1_composition_mod_one_ge_ten {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    ∃ c : Composition n,
      compProd c < 4 * 3 ^ ((n - 4) / 3) ∧ 10 * 3 ^ ((n - 7) / 3) < compProd c := by
  obtain ⟨K, hK, hlt, hgt⟩ := erratum_lemma2_1_mod_one_ge_ten hn hmod
  rw [Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod] at hlt
  refine ⟨(Combinatorics.compositionEquivPosCompositions n).symm ⟨K, hK⟩, ?_⟩
  rw [compProd_eq_blocks_prod, Combinatorics.compositionEquivPosCompositions_symm_apply_blocks]
  exact ⟨hlt, hgt⟩

/-- Refutation of the universal submaximal bound `10 * 3 ^ ((n - 7) / 3)` claimed in Lemma 2.1
for `n ≥ 6` with `n % 3 = 1`. -/
theorem not_lemma_2_1_second_max_mod_one :
    ¬ (∀ n : ℕ, 6 ≤ n → n % 3 = 1 → ∀ K ∈ Combinatorics.posCompositions n,
      K.prod < Combinatorics.maxPartProduct n → K.prod ≤ 10 * 3 ^ ((n - 7) / 3)) := by
  intro h
  obtain ⟨K, hK, hlt, hgt⟩ := erratum_lemma2_1_at_ten
  have hle := h 10 (by decide) (by decide) K hK hlt
  omega

/-- Sharp repair for `n ≥ 10` with `n % 3 = 1`: every submaximal positive composition of `n`
satisfies `K.prod ≤ 32 * 3 ^ ((n - 10) / 3)`. -/
theorem prod_le_thirtyTwo_mul_three_pow_of_mod_one {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions n)
    (hlt : K.prod < Combinatorics.maxPartProduct n) :
    K.prod ≤ 32 * 3 ^ ((n - 10) / 3) := by
  have hsum : K.sum = n := (Combinatorics.mem_posCompositions_iff.mp hK).2
  have hgap := Combinatorics.nine_mul_prod_le_eight_mul_maxPartProduct (hsum.symm ▸ hlt)
  rw [hsum, Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod,
    show (n - 4) / 3 = (n - 10) / 3 + 2 by omega, pow_add] at hgap
  have h9 : 9 * K.prod ≤ 9 * (32 * 3 ^ ((n - 10) / 3)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h9 (by decide)

/-! ### 4. Refined Product Splitting Upper Bounds -/

private lemma list_prod_nonneg_real {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (hL x (by simp)) (ih fun y hy ↦ hL y (by simp [hy]))

/-- Coarse product upper bound: when `m ^ d ≤ g d m ≤ m ^ d + (g 0 m - 1) * (m - 1) ^ d` and
`1 ≤ g 0 m` for all `m ≥ 1`, every list `K` of positive parts satisfies
`(K.map (g d)).prod ≤ (K.prod : ℝ) ^ d * (K.map (g 0)).prod`. -/
theorem prod_map_le_pow_mul_prod_map_zero {g : ℕ → ℕ → ℝ} {d : ℕ}
    (hcond : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ d ≤ g d m ∧
      g d m ≤ (m : ℝ) ^ d + (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (h0 : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ g 0 m)
    {K : List ℕ} (hKpos : ∀ m ∈ K, 1 ≤ m) :
    (K.map (g d)).prod ≤ (K.prod : ℝ) ^ d * (K.map (g 0)).prod := by
  induction K with
  | nil => simp
  | cons m L ih =>
    have hm1 : 1 ≤ m := hKpos m (by simp)
    have hLpos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hKpos x (by simp [hx])
    have ihL := ih hLpos
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hgd := hcond m hm1
    have hg0 : (1 : ℝ) ≤ g 0 m := h0 m hm1
    have hpow_le : ((m : ℝ) - 1) ^ d ≤ (m : ℝ) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hterm_le : g d m ≤ (m : ℝ) ^ d * g 0 m := by
      have hmul : (g 0 m - 1) * ((m : ℝ) - 1) ^ d ≤ (g 0 m - 1) * (m : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)
      linarith [hgd.2]
    have hgd_nonneg : 0 ≤ g d m := le_trans (by positivity) hgd.1
    have hL_nonneg : 0 ≤ (L.map (g d)).prod := list_prod_nonneg_real fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact le_trans (by positivity) (hcond x (hLpos x hx)).1
    have hm0_nonneg : 0 ≤ (m : ℝ) ^ d * g 0 m := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, mul_pow]
    calc g d m * (L.map (g d)).prod
        ≤ ((m : ℝ) ^ d * g 0 m) * ((L.prod : ℝ) ^ d * (L.map (g 0)).prod) :=
          mul_le_mul hterm_le ihL hL_nonneg hm0_nonneg
      _ = ((m : ℝ) ^ d * (L.prod : ℝ) ^ d) * (g 0 m * (L.map (g 0)).prod) := by ring

private lemma prod_map_eq_prod_fin {α R : Type*} [CommMonoid R] (L : List α) (f : α → R) :
    (L.map f).prod = ∏ i : Fin L.length, f L[i.1] := by
  have hof : L.map f = List.ofFn fun i : Fin L.length ↦ f L[i.1] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hof, List.prod_ofFn]

private lemma prod_eq_prod_fin (L : List ℕ) :
    L.prod = ∏ i : Fin L.length, L[i.1] := by
  have hof : L = List.ofFn fun i : Fin L.length ↦ L[i.1] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  conv_lhs => rw [hof]
  rw [List.prod_ofFn]

private lemma sum_eq_sum_fin (L : List ℕ) :
    L.sum = ∑ i : Fin L.length, L[i.1] := by
  have hof : L = List.ofFn fun i : Fin L.length ↦ L[i.1] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  conv_lhs => rw [hof]
  rw [List.sum_ofFn]

private lemma sum_flatMap_nat {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma prod_flatMap_nat {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).prod = (L.map fun x ↦ (f x).prod).prod := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma sum_map_finRange_nat (k : ℕ) (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma prod_map_finRange_nat (k : ℕ) (f : Fin k → ℕ) :
    ((List.finRange k).map f).prod = ∏ i : Fin k, f i := by
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

/-- Refined product splitting bound: if `g 0 1 = 1`, `1 ≤ g 0 m`, and
`m ^ d ≤ g d m ≤ m ^ d + (g 0 m - 1) * (m - 1) ^ d` for all `m ≥ 1`, and `Z` bounds every
submaximal product in `Combinatorics.posCompositions n`, then every `K ∈ posCompositions n`
satisfies `(K.map (g d)).prod ≤ (K.prod : ℝ) ^ d + (Z : ℝ) ^ d * (K.map (g 0)).prod`. -/
theorem prod_map_le_pow_add_second_mul_prod_map_zero {g : ℕ → ℕ → ℝ} {d n Z : ℕ}
    (hg0_1 : g 0 1 = 1) (h0 : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ g 0 m)
    (hcond : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ d ≤ g d m ∧
      g d m ≤ (m : ℝ) ^ d + (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions n)
    (hKmax : K.prod ≤ Combinatorics.maxPartProduct n)
    (hZ : ∀ L ∈ Combinatorics.posCompositions n,
      L.prod < Combinatorics.maxPartProduct n → L.prod ≤ Z) :
    (K.map (g d)).prod ≤ (K.prod : ℝ) ^ d + (Z : ℝ) ^ d * (K.map (g 0)).prod := by
  rcases Combinatorics.mem_posCompositions_iff.mp hK with ⟨hKpos, hKsum⟩
  set k := K.length
  have hKpos_fin : ∀ i : Fin k, 1 ≤ K[i.1] := fun i ↦ hKpos K[i.1] (List.getElem_mem i.isLt)
  let a : Fin k → ℝ := fun i ↦ (K[i.1] : ℝ) ^ d
  let b : Fin k → ℝ := fun i ↦ (g 0 K[i.1] - 1) * ((K[i.1] : ℝ) - 1) ^ d
  have hprod_le : (K.map (g d)).prod ≤ ∏ i : Fin k, (a i + b i) := by
    rw [prod_map_eq_prod_fin K (g d)]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · exact le_trans (by positivity) (hcond K[i.1] (hKpos_fin i)).1
    · exact (hcond K[i.1] (hKpos_fin i)).2
  have hexpand : ∏ i : Fin k, (a i + b i) =
      ∑ s : Finset (Fin k), (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i :=
    Fintype.prod_add a b
  have huniv_term :
      (∏ i ∈ (Finset.univ : Finset (Fin k)), a i) *
          ∏ i ∈ (Finset.univ : Finset (Fin k))ᶜ, b i = (K.prod : ℝ) ^ d := by
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one, a, Finset.prod_pow]
    have hprod_nat : ∏ i : Fin k, (K[i.1] : ℝ) = (K.prod : ℝ) := by
      rw [prod_eq_prod_fin K, Nat.cast_prod]
    rw [hprod_nat]
  have hterm_le : ∀ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
      (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i ≤ (Z : ℝ) ^ d * ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
    intro s hs
    have hs_ne : s ≠ Finset.univ := (Finset.mem_erase.mp hs).1
    have hsc_ne : sᶜ.Nonempty := by
      by_contra hne
      apply hs_ne
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact hne ⟨i, Finset.mem_compl.mpr hi⟩
    have hfactor :
        (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i =
          ((∏ i ∈ s, (K[i.1] : ℝ) ^ d) * ∏ i ∈ sᶜ, ((K[i.1] : ℝ) - 1) ^ d) *
            ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
      have hb : ∏ i ∈ sᶜ, b i =
          (∏ i ∈ sᶜ, (g 0 K[i.1] - 1)) * ∏ i ∈ sᶜ, ((K[i.1] : ℝ) - 1) ^ d :=
        Finset.prod_mul_distrib
      rw [hb]; ring
    rw [hfactor]
    by_cases h1mem : ∃ j ∈ sᶜ, K[j.1] = 1
    · rcases h1mem with ⟨j, hj, hj1⟩
      have hzero : ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) = 0 :=
        Finset.prod_eq_zero hj (by simp [hj1, hg0_1])
      rw [hzero, mul_zero, mul_zero]
    · push Not at h1mem
      have h2le : ∀ i ∈ sᶜ, 2 ≤ K[i.1] := fun i hi ↦ by
        have h1 := hKpos_fin i
        have hne := h1mem i hi
        omega
      let M : ℕ := (∏ i ∈ s, K[i.1]) * ∏ i ∈ sᶜ, (K[i.1] - 1)
      have hM_real :
          ((∏ i ∈ s, (K[i.1] : ℝ) ^ d) * ∏ i ∈ sᶜ, ((K[i.1] : ℝ) - 1) ^ d) = (M : ℝ) ^ d := by
        have hsub : ∏ i ∈ sᶜ, ((K[i.1] : ℝ) - 1) = ((∏ i ∈ sᶜ, (K[i.1] - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Nat.cast_one, ← Nat.cast_sub (hKpos_fin i)]
        have hprod_a : ∏ i ∈ s, (K[i.1] : ℝ) ^ d = ((∏ i ∈ s, K[i.1] : ℕ) : ℝ) ^ d := by
          rw [Finset.prod_pow, Nat.cast_prod]
        have hprod_b : ∏ i ∈ sᶜ, ((K[i.1] : ℝ) - 1) ^ d =
            ((∏ i ∈ sᶜ, (K[i.1] - 1) : ℕ) : ℝ) ^ d := by
          rw [Finset.prod_pow, hsub]
        rw [hprod_a, hprod_b, ← mul_pow, ← Nat.cast_mul]
      let fList : Fin k → List ℕ := fun i ↦ if i ∈ s then [K[i.1]] else [K[i.1] - 1, 1]
      let L : List ℕ := (List.finRange k).flatMap fList
      have hL_pos : ∀ x ∈ L, 1 ≤ x := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨i, _, hxi⟩
        dsimp [fList] at hxi
        split_ifs at hxi with hi
        · simp only [List.mem_singleton] at hxi
          rw [hxi]; exact hKpos_fin i
        · have hi2 : 2 ≤ K[i.1] := h2le i (Finset.mem_compl.mpr hi)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
          rcases hxi with rfl | rfl <;> omega
      have hL_sum : L.sum = n := by
        rw [← hKsum, sum_eq_sum_fin K]
        dsimp [L]
        rw [sum_flatMap_nat]
        have hmap_sum :
            ((List.finRange k).map fun i ↦ (fList i).sum) =
              (List.finRange k).map fun i ↦ K[i.1] := by
          refine List.map_congr_left fun i _ ↦ ?_
          dsimp [fList]
          split_ifs with hi
          · simp
          · have hi1 : 1 ≤ K[i.1] := hKpos_fin i
            simp only [List.sum_cons, List.sum_nil, add_zero]
            omega
        rw [hmap_sum, sum_map_finRange_nat]
      have hL_mem : L ∈ Combinatorics.posCompositions n :=
        Combinatorics.mem_posCompositions_iff.mpr ⟨hL_pos, hL_sum⟩
      let fNat : Fin k → ℕ := fun i ↦ if i ∈ s then K[i.1] else K[i.1] - 1
      have hL_prod_eq_fin : L.prod = ∏ i : Fin k, fNat i := by
        dsimp [L]
        rw [prod_flatMap_nat]
        have hmap_prod :
            ((List.finRange k).map fun i ↦ (fList i).prod) = (List.finRange k).map fNat := by
          refine List.map_congr_left fun i _ ↦ ?_
          dsimp [fList, fNat]
          split_ifs <;> simp
        rw [hmap_prod, prod_map_finRange_nat]
      have hL_prod_eq_M : L.prod = M := by
        rw [hL_prod_eq_fin, ← Finset.prod_mul_prod_compl s fNat]
        dsimp [M]
        congr 1
        · exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
        · exact Finset.prod_congr rfl fun i hi ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hi)
      have hL_prod_lt_K : L.prod < K.prod := by
        rw [hL_prod_eq_fin, prod_eq_prod_fin K]
        rcases hsc_ne with ⟨j, hj⟩
        rw [← Finset.mul_prod_erase Finset.univ fNat (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ K[i.1]) (Finset.mem_univ j)]
        have hle_rest :
            ∏ i ∈ Finset.univ.erase j, fNat i ≤ ∏ i ∈ Finset.univ.erase j, K[i.1] := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          dsimp [fNat]
          split_ifs <;> omega
        have hpos_rest : 0 < ∏ i ∈ Finset.univ.erase j, K[i.1] :=
          Finset.prod_pos fun i _ ↦ hKpos_fin i
        have hfj_lt : fNat j < K[j.1] := by
          dsimp [fNat]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hj)]
          have := hKpos_fin j
          omega
        calc fNat j * ∏ i ∈ Finset.univ.erase j, fNat i
            ≤ fNat j * ∏ i ∈ Finset.univ.erase j, K[i.1] :=
              Nat.mul_le_mul_left (fNat j) hle_rest
          _ < K[j.1] * ∏ i ∈ Finset.univ.erase j, K[i.1] :=
              Nat.mul_lt_mul_of_pos_right hfj_lt hpos_rest
      have hMZ : M ≤ Z := by
        rw [← hL_prod_eq_M]
        exact hZ L hL_mem (lt_of_lt_of_le hL_prod_lt_K hKmax)
      have hM_pow_le : (M : ℝ) ^ d ≤ (Z : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.cast_le.mpr hMZ) d
      have hg0_nonneg : 0 ≤ ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) :=
        Finset.prod_nonneg fun i _ ↦ by linarith [h0 K[i.1] (hKpos_fin i)]
      rw [hM_real]
      exact mul_le_mul_of_nonneg_right hM_pow_le hg0_nonneg
  have hsum_erase_le :
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
          (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i ≤
        (Z : ℝ) ^ d * ∑ s : Finset (Fin k), ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
    calc ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
            (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i
        ≤ ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
            (Z : ℝ) ^ d * ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ s : Finset (Fin k), (Z : ℝ) ^ d * ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun s _ _ ↦ ?_
          refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ ?_)
          linarith [h0 K[i.1] (hKpos_fin i)]
      _ = (Z : ℝ) ^ d * ∑ s : Finset (Fin k), ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
          rw [Finset.mul_sum]
  have hsum_g0 :
      ∑ s : Finset (Fin k), ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) = (K.map (g 0)).prod := by
    have hprod_id :
        ∏ i : Fin k, g 0 K[i.1] = ∏ i : Fin k, ((1 : ℝ) + (g 0 K[i.1] - 1)) := by
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [prod_map_eq_prod_fin K (g 0), hprod_id, Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  calc (K.map (g d)).prod
      ≤ ∏ i : Fin k, (a i + b i) := hprod_le
    _ = ∑ s : Finset (Fin k), (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i := hexpand
    _ = (∏ i ∈ (Finset.univ : Finset (Fin k)), a i) *
            ∏ i ∈ (Finset.univ : Finset (Fin k))ᶜ, b i +
          ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
            (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun s : Finset (Fin k) ↦ (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i) (Finset.mem_univ _)]
    _ ≤ (K.prod : ℝ) ^ d + (Z : ℝ) ^ d * ∑ s : Finset (Fin k),
          ∏ i ∈ sᶜ, (g 0 K[i.1] - 1) := by
        rw [huniv_term]
        exact add_le_add le_rfl hsum_erase_le
    _ = (K.prod : ℝ) ^ d + (Z : ℝ) ^ d * (K.map (g 0)).prod := by
        rw [hsum_g0]

end Papers.arxiv_2302_13327
