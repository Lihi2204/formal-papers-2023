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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_13327.CompositionMaxProd
public import Papers.arxiv_2302_13327.Defs
public import Papers.arxiv_2302_13327.GeneratingSeries
public import Papers.arxiv_2302_13327.Specializations

import PaperLib.Combinatorics.Enumerative.WeakComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse and Refined Quantitative Estimates for Geometric Generating Series

This module proves the coarse and refined bounds for the geometric generating coefficients
$q^{g_d}(n)$ under the paper's growth condition, documents counterexamples to the stated
submaximal base at $n = 10$ and for every $n \ge 10$ with $n \equiv 1 \pmod 3$, directly refutes
the universal refined upper bound with submaximal base $10 \cdot 3^{(n - 7)/3}$, and proves the
sharp repaired upper bound for $n \ge 10$ with $n \equiv 1 \pmod 3$ under standard Lean axioms.

## Main declarations

- Coarse bounds (`n ≥ 2`, without requiring `g d 1 = 1`): `geomCoeff_mod_zero_bounds`,
  `geomCoeff_mod_one_bounds`, `geomCoeff_mod_two_bounds`.
- Refined bounds, refutation, and sharp repair: `geomCoeff_mod_zero_le_refined`,
  `geomCoeff_four_le_refined`, `geomCoeff_seven_le_refined`, `erratum_lemma2_2_at_ten`,
  `erratum_lemma2_2_mod_one_ge_ten`, `not_lemma_2_2_refined_mod_one`,
  `geomCoeff_mod_one_ge_ten_le_refined`.

## Source correspondence

- `main.tex`:
  - Section 2.1, Lemma 2.2 (`\label{abschaetzungenallgemein}`, `main.tex:831-876`):
    `geomCoeff_mod_zero_bounds`, `geomCoeff_mod_one_bounds`, `geomCoeff_mod_two_bounds`,
    `geomCoeff_mod_zero_le_refined`, `geomCoeff_four_le_refined`, `geomCoeff_seven_le_refined`,
    `erratum_lemma2_2_at_ten`, `erratum_lemma2_2_mod_one_ge_ten`,
    `not_lemma_2_2_refined_mod_one`, `geomCoeff_mod_one_ge_ten_le_refined`.

## Formalization notes

In `arXiv:2302.13327v1` (`main.tex:863-869`), Lemma 2.2 carries
over the submaximal product bound from Lemma 2.1 and states the refined upper bound with
submaximal base $10 \cdot 3^{(n - 7)/3}$ for all $n \ge 6$ with $n \equiv 1 \pmod 3$. This bound
holds at $n = 7$ (`geomCoeff_seven_le_refined`), while for $n \ge 10$ with $n \equiv 1 \pmod 3$
the composition $[2, 2, 2, 2, 2]$ followed by $(n - 10) / 3$ copies of $3$ yields the larger
submaximal product $32 \cdot 3^{(n - 10)/3}$. Taking $g_d = \psi_d$ produces explicit
counterexamples at $n = 10, d = 108$ (`erratum_lemma2_2_at_ten`) and for every $n \ge 10$ with
$n \equiv 1 \pmod 3$ at $d = 11 n$ (`erratum_lemma2_2_mod_one_ge_ten`), directly refuting the
universal statement (`not_lemma_2_2_refined_mod_one`). Replacing $10 \cdot 3^{(n - 7)/3}$ by
$32 \cdot 3^{(n - 10)/3}$ gives the sharp repaired bound for all $n \ge 10$ with
$n \equiv 1 \pmod 3$ (`geomCoeff_mod_one_ge_ten_le_refined`).
-/

public section

namespace Papers.arxiv_2302_13327

open scoped Finset

/-! ### 1. Growth-Condition and Composition-Sum Helpers -/

private lemma pow_le_of_hcond {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ^ d ≤ g d m :=
  sub_nonneg.mp (hcond d m hm).1

private lemma g_le_pow_add_of_hcond {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    g d m ≤ (m : ℝ) ^ d + (g 0 m - 1) * ((m : ℝ) - 1) ^ d :=
  sub_le_iff_le_add'.mp (hcond d m hm).2

private lemma one_le_g_zero {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ g 0 m := by
  simpa using pow_le_of_hcond hcond 0 hm

private lemma list_map_cast_pow_prod (K : List ℕ) (d : ℕ) :
    (K.map fun m : ℕ ↦ (m : ℝ) ^ d).prod = (K.prod : ℝ) ^ d := by
  induction K with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul, mul_pow]

private lemma list_prod_g_nonneg {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) {K : List ℕ} (hKpos : ∀ m ∈ K, 1 ≤ m) :
    0 ≤ (K.map (g d)).prod := by
  refine List.prod_nonneg fun x hx ↦ ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by positivity) (pow_le_of_hcond hcond d (hKpos m hm))

private lemma list_prod_pow_le_g {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) {K : List ℕ} (hKpos : ∀ m ∈ K, 1 ≤ m) :
    (K.prod : ℝ) ^ d ≤ (K.map (g d)).prod := by
  rw [← list_map_cast_pow_prod]
  induction K with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := hKpos a (by simp)
    have hL : ∀ m ∈ L, 1 ≤ m := fun m hm ↦ hKpos m (by simp [hm])
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (pow_le_of_hcond hcond d ha) (ih hL) ?_ ?_
    · refine List.prod_nonneg fun x hx ↦ ?_
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      positivity
    · exact le_trans (by positivity) (pow_le_of_hcond hcond d ha)

private lemma geomCoeff_lower_of_maxPartProduct {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (n d : ℕ) :
    (#((Combinatorics.posCompositions n).filter
        fun K ↦ K.prod = Combinatorics.maxPartProduct n) : ℝ) *
        (Combinatorics.maxPartProduct n : ℝ) ^ d ≤
      geomCoeff (g d) n := by
  rw [geomCoeff_eq_sum_posCompositions]
  set S := (Combinatorics.posCompositions n).filter
    fun K ↦ K.prod = Combinatorics.maxPartProduct n
  calc (#S : ℝ) * (Combinatorics.maxPartProduct n : ℝ) ^ d
      = ∑ _K ∈ S, (Combinatorics.maxPartProduct n : ℝ) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ K ∈ S, (K.map (g d)).prod := by
          refine Finset.sum_le_sum fun K hK ↦ ?_
          obtain ⟨hKmem, hKprod⟩ := Finset.mem_filter.mp hK
          have hKpos := (Combinatorics.mem_posCompositions_iff.mp hKmem).1
          rw [← hKprod]
          exact list_prod_pow_le_g hcond d hKpos
    _ ≤ ∑ K ∈ Combinatorics.posCompositions n, (K.map (g d)).prod := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun K hK _ ↦ ?_
          exact list_prod_g_nonneg hcond d (Combinatorics.mem_posCompositions_iff.mp hK).1

private lemma geomCoeff_upper_coarse {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (n d : ℕ) :
    geomCoeff (g d) n ≤ (Combinatorics.maxPartProduct n : ℝ) ^ d * geomCoeff (g 0) n := by
  rw [geomCoeff_eq_sum_posCompositions, geomCoeff_eq_sum_posCompositions, Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hKpos := (Combinatorics.mem_posCompositions_iff.mp hK).1
  have hsplit := prod_map_le_pow_mul_prod_map_zero
    (fun m hm ↦ ⟨pow_le_of_hcond hcond d hm, g_le_pow_add_of_hcond hcond d hm⟩)
    (fun m hm ↦ one_le_g_zero hcond hm) hKpos
  have hmax : (K.prod : ℝ) ^ d ≤ (Combinatorics.maxPartProduct n : ℝ) ^ d := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Combinatorics.prod_le_maxPartProduct_of_mem_posCompositions hK)) d
  have h0nonneg : 0 ≤ (K.map (g 0)).prod := list_prod_g_nonneg hcond 0 hKpos
  exact hsplit.trans (mul_le_mul_of_nonneg_right hmax h0nonneg)

private lemma geomCoeff_upper_refined {g : ℕ → ℕ → ℝ}
    (hg0_1 : g 0 1 = 1)
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n Z : ℕ}
    (hZ : ∀ L ∈ Combinatorics.posCompositions n,
      L.prod < Combinatorics.maxPartProduct n → L.prod ≤ Z)
    (d : ℕ) :
    geomCoeff (g d) n ≤
      (#((Combinatorics.posCompositions n).filter
          fun K ↦ K.prod = Combinatorics.maxPartProduct n) : ℝ) *
          (Combinatorics.maxPartProduct n : ℝ) ^ d +
        (Z : ℝ) ^ d * geomCoeff (g 0) n := by
  rw [geomCoeff_eq_sum_posCompositions, geomCoeff_eq_sum_posCompositions]
  set P := Combinatorics.posCompositions n
  set S := P.filter fun K ↦ K.prod = Combinatorics.maxPartProduct n
  set R := P.filter fun K ↦ K.prod ≠ Combinatorics.maxPartProduct n
  have hsplit_d : ∑ K ∈ P, (K.map (g d)).prod =
      ∑ K ∈ S, (K.map (g d)).prod + ∑ K ∈ R, (K.map (g d)).prod :=
    (Finset.sum_filter_add_sum_filter_not P
      (fun K ↦ K.prod = Combinatorics.maxPartProduct n) (fun K ↦ (K.map (g d)).prod)).symm
  have hsplit_0 : ∑ K ∈ P, (K.map (g 0)).prod =
      ∑ K ∈ S, (K.map (g 0)).prod + ∑ K ∈ R, (K.map (g 0)).prod :=
    (Finset.sum_filter_add_sum_filter_not P
      (fun K ↦ K.prod = Combinatorics.maxPartProduct n) (fun K ↦ (K.map (g 0)).prod)).symm
  have hS : ∑ K ∈ S, (K.map (g d)).prod ≤
      (#S : ℝ) * (Combinatorics.maxPartProduct n : ℝ) ^ d +
        (Z : ℝ) ^ d * ∑ K ∈ S, (K.map (g 0)).prod := by
    calc ∑ K ∈ S, (K.map (g d)).prod
        ≤ ∑ K ∈ S,
            ((Combinatorics.maxPartProduct n : ℝ) ^ d + (Z : ℝ) ^ d * (K.map (g 0)).prod) := by
          refine Finset.sum_le_sum fun K hK ↦ ?_
          obtain ⟨hKmem, hKprod⟩ := Finset.mem_filter.mp hK
          have hKmax : K.prod ≤ Combinatorics.maxPartProduct n := hKprod.le
          have hterm := prod_map_le_pow_add_second_mul_prod_map_zero hg0_1
            (fun m hm ↦ one_le_g_zero hcond hm)
            (fun m hm ↦ ⟨pow_le_of_hcond hcond d hm, g_le_pow_add_of_hcond hcond d hm⟩)
            hKmem hKmax hZ
          rwa [hKprod] at hterm
      _ = ∑ _K ∈ S, (Combinatorics.maxPartProduct n : ℝ) ^ d +
            ∑ K ∈ S, (Z : ℝ) ^ d * (K.map (g 0)).prod := Finset.sum_add_distrib
      _ = (#S : ℝ) * (Combinatorics.maxPartProduct n : ℝ) ^ d +
            (Z : ℝ) ^ d * ∑ K ∈ S, (K.map (g 0)).prod := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hR : ∑ K ∈ R, (K.map (g d)).prod ≤ (Z : ℝ) ^ d * ∑ K ∈ R, (K.map (g 0)).prod := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun K hK ↦ ?_
    obtain ⟨hKmem, hKne⟩ := Finset.mem_filter.mp hK
    have hKpos := (Combinatorics.mem_posCompositions_iff.mp hKmem).1
    have hKlt : K.prod < Combinatorics.maxPartProduct n :=
      lt_of_le_of_ne (Combinatorics.prod_le_maxPartProduct_of_mem_posCompositions hKmem) hKne
    have hKZ : (K.prod : ℝ) ^ d ≤ (Z : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hZ K hKmem hKlt)) d
    have h0nonneg : 0 ≤ (K.map (g 0)).prod := list_prod_g_nonneg hcond 0 hKpos
    exact (prod_map_le_pow_mul_prod_map_zero
      (fun m hm ↦ ⟨pow_le_of_hcond hcond d hm, g_le_pow_add_of_hcond hcond d hm⟩)
      (fun m hm ↦ one_le_g_zero hcond hm) hKpos).trans
      (mul_le_mul_of_nonneg_right hKZ h0nonneg)
  rw [hsplit_d, hsplit_0]
  linarith

/-! ### 2. Coarse and Refined Generating Coefficient Bounds -/

/-- Coarse lower and upper bounds on $q^{g_d}(n)$ when $n \ge 2$ and $n \equiv 0 \pmod 3$.
The normalization $g_d(1) = 1$ is not required for these coarse bounds. -/
theorem geomCoeff_mod_zero_bounds {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 0) (d : ℕ) :
    (3 : ℝ) ^ (d * (n / 3)) ≤ geomCoeff (g d) n ∧
      geomCoeff (g d) n ≤ (3 : ℝ) ^ (d * (n / 3)) * geomCoeff (g 0) n := by
  have hmax : (Combinatorics.maxPartProduct n : ℝ) ^ d = (3 : ℝ) ^ (d * (n / 3)) := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod]
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_zero hn hmod
  have hlow := geomCoeff_lower_of_maxPartProduct hcond n d
  have hupp := geomCoeff_upper_coarse hcond n d
  rw [hcard, hmax, Nat.cast_one, one_mul] at hlow
  rw [hmax] at hupp
  exact ⟨hlow, hupp⟩

/-- Coarse lower and upper bounds on $q^{g_d}(n)$ when $n \ge 2$ and $n \equiv 1 \pmod 3$.
The normalization $g_d(1) = 1$ is not required for these coarse bounds. -/
theorem geomCoeff_mod_one_bounds {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 1) (d : ℕ) :
    (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d * (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) ≤ geomCoeff (g d) n ∧
      geomCoeff (g d) n ≤ (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d * geomCoeff (g 0) n := by
  have hn4 : 4 ≤ n := by omega
  have hmax : (Combinatorics.maxPartProduct n : ℝ) ^ d =
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_one hn4 hmod]
    push_cast
    rfl
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_one hn hmod
  have hlow := geomCoeff_lower_of_maxPartProduct hcond n d
  have hupp := geomCoeff_upper_coarse hcond n d
  rw [hcard, hmax, mul_comm] at hlow
  rw [hmax] at hupp
  exact ⟨hlow, hupp⟩

/-- Coarse lower and upper bounds on $q^{g_d}(n)$ when $n \ge 2$ and $n \equiv 2 \pmod 3$.
The normalization $g_d(1) = 1$ is not required for these coarse bounds. -/
theorem geomCoeff_mod_two_bounds {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) (d : ℕ) :
    (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ d * (((n : ℝ) + 1) / 3) ≤ geomCoeff (g d) n ∧
      geomCoeff (g d) n ≤ (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ d * geomCoeff (g 0) n := by
  have hmax : (Combinatorics.maxPartProduct n : ℝ) ^ d =
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ d := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_two hn hmod]
    push_cast
    rfl
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_two hn hmod
  have hdiv : (((n + 1) / 3 : ℕ) : ℝ) = ((n : ℝ) + 1) / 3 := by
    have hnat : 3 * ((n + 1) / 3) = n + 1 := by omega
    have hreal : (3 : ℝ) * (((n + 1) / 3 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hlow := geomCoeff_lower_of_maxPartProduct hcond n d
  have hupp := geomCoeff_upper_coarse hcond n d
  rw [hcard, hdiv, hmax, mul_comm] at hlow
  rw [hmax] at hupp
  exact ⟨hlow, hupp⟩

/-- Refined upper bound on $q^{g_d}(n)$ when $n \ge 6$ and $n \equiv 0 \pmod 3$. -/
theorem geomCoeff_mod_zero_le_refined {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 0) (d : ℕ) :
    geomCoeff (g d) n ≤
      (3 : ℝ) ^ (d * (n / 3)) + (8 * (3 : ℝ) ^ ((n - 6) / 3)) ^ d * geomCoeff (g 0) n := by
  have href := geomCoeff_upper_refined (hg1 0) hcond
    (fun L hL hlt ↦ prod_le_eight_mul_three_pow_of_mod_zero hn hmod hL hlt) d
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_zero (by omega) hmod
  have hmax : (Combinatorics.maxPartProduct n : ℝ) ^ d = (3 : ℝ) ^ (d * (n / 3)) := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod]
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  rw [hcard, hmax, Nat.cast_one, one_mul] at href
  simpa [Nat.cast_mul, Nat.cast_pow] using href

/-- Refined upper bound on $q^{g_d}(4)$. -/
theorem geomCoeff_four_le_refined {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) :
    geomCoeff (g d) 4 ≤ 2 * (4 : ℝ) ^ d + (3 : ℝ) ^ d * geomCoeff (g 0) 4 := by
  have href := geomCoeff_upper_refined (hg1 0) hcond
    (fun L hL hlt ↦ prod_le_three_of_four hL hlt) d
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_one
    (n := 4) (by decide) (by decide)
  have hmax : Combinatorics.maxPartProduct 4 = 4 := by decide
  rw [hcard, hmax] at href
  norm_num at href
  exact href

/-- Refined upper bound on $q^{g_d}(7)$. -/
theorem geomCoeff_seven_le_refined {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) :
    geomCoeff (g d) 7 ≤ 5 * (12 : ℝ) ^ d + (10 : ℝ) ^ d * geomCoeff (g 0) 7 := by
  have href := geomCoeff_upper_refined (hg1 0) hcond
    (fun L hL hlt ↦ prod_le_ten_of_seven hL hlt) d
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_one
    (n := 7) (by decide) (by decide)
  have hmax : Combinatorics.maxPartProduct 7 = 12 := by decide
  rw [hcard, hmax] at href
  norm_num at href
  exact href

private lemma prod_map_psiSeq (K : List ℕ) (d : ℕ) :
    (K.map (psiSeq d)).prod = (K.prod : ℝ) ^ d := by
  rw [← list_map_cast_pow_prod]
  congr 1
  exact List.map_congr_left fun m _ ↦ psiSeq_apply d m

/-- Counterexample at $n = 10$ for $g_d = \psi_d$ and $d = 108$, refuting the refined upper
bound with submaximal base $10 \cdot 3^{(n - 7)/3} = 30$. -/
theorem erratum_lemma2_2_at_ten :
    ∃ d : ℕ, 9 * (36 : ℝ) ^ d + (30 : ℝ) ^ d * geomCoeff (psiSeq 0) 10 <
      geomCoeff (psiSeq d) 10 := by
  refine ⟨108, ?_⟩
  have hq0 : geomCoeff (psiSeq 0) 10 = 512 := by
    rw [geomCoeff_psiSeq_zero (by decide)]
    norm_num
  set S := (Combinatorics.posCompositions 10).filter
    fun K ↦ K.prod = Combinatorics.maxPartProduct 10
  have hcard : (#S : ℝ) = 9 := by
    have hc := card_filter_posCompositions_prod_eq_maxPartProduct_mod_one
      (n := 10) (by decide) (by decide)
    norm_num at hc
    exact hc
  have hmem2 : [2, 2, 2, 2, 2] ∈ Combinatorics.posCompositions 10 :=
    Combinatorics.mem_posCompositions_iff.mpr ⟨by decide, by decide⟩
  have hmax10 : Combinatorics.maxPartProduct 10 = 36 := by decide
  have hnotmem : [2, 2, 2, 2, 2] ∉ S := by
    simp only [S, Finset.mem_filter, hmax10]
    rintro ⟨_, hprod⟩
    simp at hprod
  have hsub : insert [2, 2, 2, 2, 2] S ⊆ Combinatorics.posCompositions 10 := by
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hKS
    · exact hmem2
    · exact (Finset.mem_filter.mp hKS).1
  have hpsi_sum : 9 * (36 : ℝ) ^ 108 + (32 : ℝ) ^ 108 ≤ geomCoeff (psiSeq 108) 10 := by
    rw [geomCoeff_eq_sum_posCompositions]
    have hnonneg : ∀ K ∈ Combinatorics.posCompositions 10, 0 ≤ (K.map (psiSeq 108)).prod :=
      fun K _ ↦ List.prod_nonneg fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        rw [psiSeq_apply]
        positivity
    have hsum_insert :
        ∑ K ∈ insert [2, 2, 2, 2, 2] S, (K.map (psiSeq 108)).prod =
          (32 : ℝ) ^ 108 + 9 * (36 : ℝ) ^ 108 := by
      rw [Finset.sum_insert hnotmem]
      have h2prod : ([2, 2, 2, 2, 2].map (psiSeq 108)).prod = (32 : ℝ) ^ 108 := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          psiSeq_apply]
        norm_num
      have hSprod : ∑ K ∈ S, (K.map (psiSeq 108)).prod = 9 * (36 : ℝ) ^ 108 := by
        have hterm : ∀ K ∈ S, (K.map (psiSeq 108)).prod = (36 : ℝ) ^ 108 := by
          intro K hK
          have hKp : K.prod = 36 := by simpa [S, hmax10] using (Finset.mem_filter.mp hK).2
          rw [prod_map_psiSeq, hKp]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [h2prod, hSprod]
    calc 9 * (36 : ℝ) ^ 108 + (32 : ℝ) ^ 108
        = (32 : ℝ) ^ 108 + 9 * (36 : ℝ) ^ 108 := by ring
      _ = ∑ K ∈ insert [2, 2, 2, 2, 2] S, (K.map (psiSeq 108)).prod := hsum_insert.symm
      _ ≤ ∑ K ∈ Combinatorics.posCompositions 10, (K.map (psiSeq 108)).prod :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun K hK _ ↦ hnonneg K hK
  have h12 : 2 * 15 ^ 12 < 16 ^ 12 := by norm_num
  have hpow9 : (2 * 15 ^ 12) ^ 9 < (16 ^ 12) ^ 9 := Nat.pow_lt_pow_left h12 (by decide)
  have hnat_ineq : 512 * 30 ^ 108 < 32 ^ 108 := by
    calc 512 * 30 ^ 108 = 2 ^ 108 * (2 * 15 ^ 12) ^ 9 := by ring
      _ < 2 ^ 108 * (16 ^ 12) ^ 9 := Nat.mul_lt_mul_of_pos_left hpow9 (Nat.pow_pos (by decide))
      _ = 32 ^ 108 := by ring
  have hreal_ineq : (30 : ℝ) ^ 108 * 512 < (32 : ℝ) ^ 108 := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hnat_ineq
    push_cast at h
    linarith
  rw [hq0]
  linarith

/-- Counterexample for every $n \ge 10$ with $n \equiv 1 \pmod 3$: choosing $d = 11 n$ and
$g_d = \psi_d$, the submaximal witness $[2, 2, 2, 2, 2]$ followed by $(n - 10) / 3$ copies of $3$
contributes $(32 \cdot 3^{(n - 10)/3})^d$, exceeding
$(10 \cdot 3^{(n - 7)/3})^d \cdot q^{\psi_0}(n)$. -/
theorem erratum_lemma2_2_mod_one_ge_ten {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    ∃ d : ℕ, (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d +
        (10 * (3 : ℝ) ^ ((n - 7) / 3)) ^ d * geomCoeff (psiSeq 0) n <
      geomCoeff (psiSeq d) n := by
  refine ⟨11 * n, ?_⟩
  set d := 11 * n
  set k := (n - 10) / 3
  have hk_n : n = 3 * k + 10 := by omega
  have hk_4 : (n - 4) / 3 = k + 2 := by omega
  have hk_7 : (n - 7) / 3 = k + 1 := by omega
  have hq0 : geomCoeff (psiSeq 0) n = (2 : ℝ) ^ (n - 1) :=
    geomCoeff_psiSeq_zero (by omega)
  set S := (Combinatorics.posCompositions n).filter
    fun K ↦ K.prod = Combinatorics.maxPartProduct n
  have hcard : (#S : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) + 8) / 18 :=
    card_filter_posCompositions_prod_eq_maxPartProduct_mod_one (by omega) hmod
  have hmax_nat : Combinatorics.maxPartProduct n = 4 * 3 ^ (k + 2) := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod, hk_4]
  let W : List ℕ := [2, 2, 2, 2, 2] ++ List.replicate k 3
  have hW_mem : W ∈ Combinatorics.posCompositions n := by
    refine Combinatorics.mem_posCompositions_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hx with h2 | h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [(List.mem_replicate.mp h3).2]; decide
    · simp only [W, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
        smul_eq_mul]
      omega
  have hW_prod : W.prod = 32 * 3 ^ k := by
    simp only [W, List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate]
    ring
  have hW_notmem : W ∉ S := by
    simp only [S, Finset.mem_filter, hmax_nat, hW_prod]
    rintro ⟨_, heq⟩
    have hpow : 0 < 3 ^ k := Nat.pow_pos (by decide)
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ] at heq
    nlinarith
  have hsub : insert W S ⊆ Combinatorics.posCompositions n := by
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hKS
    · exact hW_mem
    · exact (Finset.mem_filter.mp hKS).1
  have hnonneg : ∀ K ∈ Combinatorics.posCompositions n, 0 ≤ (K.map (psiSeq d)).prod :=
    fun K _ ↦ List.prod_nonneg fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      rw [psiSeq_apply]
      positivity
  have hW_map : (W.map (psiSeq d)).prod = (32 * (3 : ℝ) ^ k) ^ d := by
    rw [prod_map_psiSeq, hW_prod]
    push_cast
    rfl
  have hS_sum : ∑ K ∈ S, (K.map (psiSeq d)).prod =
      (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d := by
    have hterm : ∀ K ∈ S, (K.map (psiSeq d)).prod = (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d := by
      intro K hK
      have hKp : K.prod = 4 * 3 ^ (k + 2) := by
        simpa [S, hmax_nat] using (Finset.mem_filter.mp hK).2
      rw [prod_map_psiSeq, hKp, hk_4]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  have hpsi_sum :
      (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d +
          (32 * (3 : ℝ) ^ k) ^ d ≤
        geomCoeff (psiSeq d) n := by
    rw [geomCoeff_eq_sum_posCompositions]
    calc (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d +
            (32 * (3 : ℝ) ^ k) ^ d
        = (W.map (psiSeq d)).prod + ∑ K ∈ S, (K.map (psiSeq d)).prod := by
            rw [hW_map, hS_sum, add_comm]
      _ = ∑ K ∈ insert W S, (K.map (psiSeq d)).prod := by
            rw [Finset.sum_insert hW_notmem]
      _ ≤ ∑ K ∈ Combinatorics.posCompositions n, (K.map (psiSeq d)).prod :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun K hK _ ↦ hnonneg K hK
  have hbase : 2 * 15 ^ 11 < 16 ^ 11 := by norm_num
  have hpow_n : (2 * 15 ^ 11) ^ n < (16 ^ 11) ^ n := Nat.pow_lt_pow_left hbase (by omega)
  have h2_le : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  have hnat_ineq : 2 ^ (n - 1) * 30 ^ d < 32 ^ d := by
    have h30 : 30 ^ d = 2 ^ d * (15 ^ 11) ^ n := by
      rw [show 30 = 2 * 15 by norm_num, mul_pow]
      rw [show 15 ^ d = (15 ^ 11) ^ n by rw [show d = 11 * n from rfl, pow_mul]]
    have h32 : 32 ^ d = 2 ^ d * (16 ^ 11) ^ n := by
      rw [show 32 = 2 * 16 by norm_num, mul_pow]
      rw [show 16 ^ d = (16 ^ 11) ^ n by rw [show d = 11 * n from rfl, pow_mul]]
    calc 2 ^ (n - 1) * 30 ^ d
        ≤ 2 ^ n * 30 ^ d := Nat.mul_le_mul_right _ h2_le
      _ = 2 ^ d * (2 * 15 ^ 11) ^ n := by rw [h30, mul_pow]; ring
      _ < 2 ^ d * (16 ^ 11) ^ n := Nat.mul_lt_mul_of_pos_left hpow_n (Nat.pow_pos (by decide))
      _ = 32 ^ d := h32.symm
  have hreal_ineq : (30 : ℝ) ^ d * (2 : ℝ) ^ (n - 1) < (32 : ℝ) ^ d := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hnat_ineq
    push_cast at h
    linarith
  have h3k_pos : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := by positivity
  have hscaled : (10 * (3 : ℝ) ^ ((n - 7) / 3)) ^ d * geomCoeff (psiSeq 0) n <
      (32 * (3 : ℝ) ^ k) ^ d := by
    rw [hq0, hk_7, pow_succ', show (10 : ℝ) * (3 * (3 : ℝ) ^ k) = 30 * (3 : ℝ) ^ k by ring,
      mul_pow, mul_pow]
    calc (30 : ℝ) ^ d * ((3 : ℝ) ^ k) ^ d * (2 : ℝ) ^ (n - 1)
        = ((30 : ℝ) ^ d * (2 : ℝ) ^ (n - 1)) * ((3 : ℝ) ^ k) ^ d := by ring
      _ < (32 : ℝ) ^ d * ((3 : ℝ) ^ k) ^ d := mul_lt_mul_of_pos_right hreal_ineq h3k_pos
  linarith

/-- Direct refutation of the universal refined upper bound with submaximal base
$10 \cdot 3^{(n - 7)/3}$ for all $n \ge 6$ with $n \equiv 1 \pmod 3$ under the paper's growth
condition. -/
theorem not_lemma_2_2_refined_mod_one :
    ¬ (∀ (g : ℕ → ℕ → ℝ), (∀ d n, 1 ≤ n → 0 < g d n) → (∀ d, g d 1 = 1) →
      (∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
        g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d) →
      ∀ {n : ℕ}, 6 ≤ n → n % 3 = 1 → ∀ d : ℕ,
        geomCoeff (g d) n ≤
          (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d * (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) +
            (10 * (3 : ℝ) ^ ((n - 7) / 3)) ^ d * geomCoeff (g 0) n) := by
  intro h
  obtain ⟨d, hd⟩ := erratum_lemma2_2_at_ten
  have h10 := h psiSeq (fun d _ hn ↦ psiSeq_pos d hn) psiSeq_one
    (fun d m _ ↦ psiSeq_satisfies_bedingung d m) (n := 10) (by decide) (by decide) d
  norm_num at h10
  linarith

/-- Sharp repaired upper bound on $q^{g_d}(n)$ for $n \ge 10$ with $n \equiv 1 \pmod 3$,
replacing $10 \cdot 3^{(n - 7)/3}$ with the sharp submaximal product $32 \cdot 3^{(n - 10)/3}$. -/
theorem geomCoeff_mod_one_ge_ten_le_refined {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) (d : ℕ) :
    geomCoeff (g d) n ≤
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d * (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) +
        (32 * (3 : ℝ) ^ ((n - 10) / 3)) ^ d * geomCoeff (g 0) n := by
  have href := geomCoeff_upper_refined (hg1 0) hcond
    (fun L hL hlt ↦ prod_le_thirtyTwo_mul_three_pow_of_mod_one hn hmod hL hlt) d
  have hcard := card_filter_posCompositions_prod_eq_maxPartProduct_mod_one (by omega) hmod
  have hmax : (Combinatorics.maxPartProduct n : ℝ) ^ d =
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ d := by
    rw [Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod]
    push_cast
    rfl
  rw [hcard, hmax, mul_comm (((n : ℝ) - 1) * ((n : ℝ) + 8) / 18) _] at href
  simpa [Nat.cast_mul, Nat.cast_pow] using href

end Papers.arxiv_2302_13327
