module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2312_05081.Compositions
public import Papers.arxiv_2312_05081.SeriesDefs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bivariate Generating Functions for Even-Length Arndt-Carlitz Compositions

This module formalizes Section 2 and the bivariate specialization of Section 3 of Helmut Prodinger,
*"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`), deriving the bivariate generating function
`F(z, u) = ∑_{k ≥ 1} a_k(z, u)` for even-length Arndt-Carlitz compositions and its infinite
series representation `F(z, u) = α(z, u)(1 + F(z, 1)) + β(z, u)F(z, z)`.

## Main declarations

- `Papers.arxiv_2312_05081.alphaTerm`, `Papers.arxiv_2312_05081.betaTerm`,
  `Papers.arxiv_2312_05081.alphaC`, `Papers.arxiv_2312_05081.betaC`: bivariate `α(z, u)` and
  `β(z, u)` series and their `u = 1`, `u = z` specializations (`alphaC_one`, `alphaC_self`,
  `betaC_one`, `betaC_self`).
- `Papers.arxiv_2312_05081.sliceRow`, `Papers.arxiv_2312_05081.sliceGF`,
  `Papers.arxiv_2312_05081.evenBivGF`: slice-stratified bivariate generating functions `a_k(z, u)`
  and `F(z, u)`.
- `Papers.arxiv_2312_05081.evenBivGF_one_eq_tsum`, `Papers.arxiv_2312_05081.sliceGF_one`,
  `Papers.arxiv_2312_05081.tsum_slice_inner_eq`, `Papers.arxiv_2312_05081.sliceGF_succ`,
  `Papers.arxiv_2312_05081.evenBivGF_func_eq`, `Papers.arxiv_2312_05081.evenBivGF_iterate`,
  `Papers.arxiv_2312_05081.evenBivGF_eq_alpha_beta`: adding-a-new-slice substitution and
  recurrences, functional equation, `m`-step iteration, and `m → ∞` limit.

## Source correspondence

- Section 2 (bivariate generating function `F(z, u)`, slice-adding transformation, functional
  equation, iteration, `α(z, u)`, `β(z, u)`): `sliceGF_one`, `tsum_slice_inner_eq`,
  `sliceGF_succ`, `evenBivGF_func_eq`, `evenBivGF_iterate`, `evenBivGF_eq_alpha_beta`.
- Section 3 (`F(z, z)` bivariate specialization): `alphaC_self`, `betaC_self`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology

/-! ### Bivariate `α(z, u)` and `β(z, u)` series -/

/-- The `k`-th summand (0-indexed) in the bivariate series factor of `α(z, u)`. -/
noncomputable def alphaTerm (z u : ℂ) (k : ℕ) : ℂ :=
  z ^ (2 * k + 3) * u /
    ((1 - z ^ (2 * k + 2) * u) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1) * u))

/-- Definitional unfolding of `alphaTerm`. -/
theorem alphaTerm_def (z u : ℂ) (k : ℕ) :
    alphaTerm z u k = z ^ (2 * k + 3) * u /
      ((1 - z ^ (2 * k + 2) * u) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1) * u)) :=
  rfl

/-- The `k`-th summand (0-indexed) in the bivariate series for `β(z, u)`. -/
noncomputable def betaTerm (z u : ℂ) (k : ℕ) : ℂ :=
  -(z ^ (2 * k + 1) * u / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1) * u))

/-- Definitional unfolding of `betaTerm`. -/
theorem betaTerm_def (z u : ℂ) (k : ℕ) :
    betaTerm z u k =
      -(z ^ (2 * k + 1) * u / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1) * u)) :=
  rfl

/-- Bivariate series `α(z, u)` from Section 2 of `arXiv:2312.05081v1`. -/
noncomputable def alphaC (z u : ℂ) : ℂ := (1 / (1 - z)) * ∑' k, alphaTerm z u k

/-- Definitional unfolding of `alphaC`. -/
theorem alphaC_def (z u : ℂ) : alphaC z u = (1 / (1 - z)) * ∑' k, alphaTerm z u k := rfl

/-- Bivariate series `β(z, u)` from Section 2 of `arXiv:2312.05081v1`. -/
noncomputable def betaC (z u : ℂ) : ℂ := ∑' k, betaTerm z u k

/-- Definitional unfolding of `betaC`. -/
theorem betaC_def (z u : ℂ) : betaC z u = ∑' k, betaTerm z u k := rfl

/-- Specialization `α(z, 1) = alpha1C z`. -/
theorem alphaC_one (z : ℂ) : alphaC z 1 = alpha1C z := by
  have hterm : (fun k => alphaTerm z 1 k) = fun k => z * alpha1Term z k := by
    ext k
    simp only [alphaTerm_def, alpha1Term_def, mul_one]
    rw [show 2 * k + 3 = 1 + (2 * k + 2) by omega, pow_add, pow_one, mul_div_assoc]
  rw [alphaC_def, alpha1C_def, hterm, tsum_mul_left]
  ring

/-- Specialization `α(z, z) = alphaZZC z`. -/
theorem alphaC_self (z : ℂ) : alphaC z z = alphaZZC z := by
  have hterm : (fun k => alphaTerm z z k) = fun k => z * alphaZZTerm z k := by
    ext k
    simp only [alphaTerm_def, alphaZZTerm_def]
    have hpow1 : z ^ (2 * k + 3) * z = z * z ^ (2 * k + 3) := by ring
    have hpow2 : z ^ (2 * k + 2) * z = z ^ (2 * k + 3) := by rw [← pow_succ]
    have hprod : (∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1) * z)) =
        ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2)) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← pow_succ]
    rw [hpow1, hpow2, hprod, mul_div_assoc]
  rw [alphaC_def, alphaZZC_def, hterm, tsum_mul_left]
  ring

/-- Specialization `β(z, 1) = beta1C z`. -/
theorem betaC_one (z : ℂ) : betaC z 1 = beta1C z := by
  rw [betaC_def, beta1C_def]
  congr 1; ext k
  simp [betaTerm_def, beta1Term_def]

/-- Specialization `β(z, z) = betaZZC z`. -/
theorem betaC_self (z : ℂ) : betaC z z = betaZZC z := by
  have hterm : (fun k => betaTerm z z k) = betaZZTerm z := by
    ext k
    simp only [betaTerm_def, betaZZTerm_def, ← pow_succ]
  rw [betaC_def, betaZZC_def, hterm]

/-! ### Uniform lower bounds and convergence for `‖z‖ < 1 / 2`, `‖u‖ ≤ 1` -/

/-- Uniform lower bound `1 - (1 / 2) ^ m ≤ ‖1 - z ^ m * u‖` for `‖z‖ ≤ 1 / 2`, `‖u‖ ≤ 1`. -/
theorem norm_one_sub_pow_mul_ge {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) (m : ℕ) :
    1 - (1 / 2 : ℝ) ^ m ≤ ‖1 - z ^ m * u‖ := by
  have hzu : ‖z ^ m * u‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ m * ‖u‖ ≤ ‖z‖ ^ m * 1 :=
          mul_le_mul_of_nonneg_left hu (pow_nonneg (norm_nonneg _) _)
      _ = ‖z‖ ^ m := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg _) hz m
  have htri : 1 - (1 / 2 : ℝ) ^ m ≤ ‖(1 : ℂ)‖ - ‖z ^ m * u‖ := by
    rw [norm_one]; linarith
  exact htri.trans (norm_sub_norm_le 1 (z ^ m * u))

/-- Nonvanishing `1 - z ^ m * u ≠ 0` for `‖z‖ ≤ 1 / 2`, `‖u‖ ≤ 1`, `1 ≤ m`. -/
theorem one_sub_pow_mul_ne_zero {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    1 - z ^ m * u ≠ 0 := by
  have hge := norm_one_sub_pow_mul_ge hz hu m
  have hpos : 0 < 1 - (1 / 2 : ℝ) ^ m :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  intro h0
  rw [h0, norm_zero] at hge
  linarith

/-- Uniform lower bound `5 / 12 ≤ ‖∏_{l < m} (1 - z^{2l+1} u)‖` for `‖z‖ ≤ 1 / 2`, `‖u‖ ≤ 1`. -/
theorem prod_one_sub_ge_five_twelfths {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) (m : ℕ) :
    (5 / 12 : ℝ) ≤ ‖∏ l ∈ Finset.range m, (1 - z ^ (2 * l + 1) * u)‖ := by
  cases m with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, norm_one]; norm_num
  | succ k =>
    rw [Finset.prod_range_succ', norm_mul]
    have h0 : (1 / 2 : ℝ) ≤ ‖1 - z ^ (2 * 0 + 1) * u‖ := by
      have h := norm_one_sub_pow_mul_ge hz hu 1
      norm_num at h
      simpa [pow_one] using h
    have hrest : ∀ s : ℕ,
        (5 / 6 : ℝ) + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ s ≤
          ‖∏ l ∈ Finset.range s, (1 - z ^ (2 * (l + 1) + 1) * u)‖ := by
      intro s
      induction s with
      | zero =>
        rw [Finset.range_zero, Finset.prod_empty, norm_one, pow_zero]
        linarith
      | succ s ih =>
        rw [Finset.prod_range_succ, norm_mul]
        have hs1 : 1 - (1 / 2 : ℝ) ^ (2 * (s + 1) + 1) ≤
            ‖1 - z ^ (2 * (s + 1) + 1) * u‖ :=
          norm_one_sub_pow_mul_ge hz hu (2 * (s + 1) + 1)
        have hpow : (1 / 2 : ℝ) ^ (2 * (s + 1) + 1) =
            (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ s := by
          rw [show 2 * (s + 1) + 1 = 3 + 2 * s by omega, pow_add, pow_mul]; norm_num
        have hfac_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (2 * (s + 1) + 1) :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        have h4s : (1 / 4 : ℝ) ^ (s + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ s := pow_succ' _ _
        have ht_le : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          (5 / 6 : ℝ) + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (s + 1)
              ≤ ((5 / 6 : ℝ) + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ s) *
                  (1 - (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ s) := by
                rw [h4s]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) s, ht_le]
          _ = ((5 / 6 : ℝ) + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ s) *
                (1 - (1 / 2 : ℝ) ^ (2 * (s + 1) + 1)) := by rw [hpow]
          _ ≤ ‖∏ l ∈ Finset.range s, (1 - z ^ (2 * (l + 1) + 1) * u)‖ *
                ‖1 - z ^ (2 * (s + 1) + 1) * u‖ :=
              mul_le_mul ih hs1 hfac_nn (norm_nonneg _)
    have h1 := hrest k
    have h1' : (5 / 6 : ℝ) ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * (l + 1) + 1) * u)‖ := by
      linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ k by positivity]
    nlinarith [norm_nonneg (1 - z ^ (2 * 0 + 1) * u)]

private lemma summable_alphaTerm {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) :
    Summable (alphaTerm z u) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      (2 / 5 : ℝ)) fun k => ?_
  rw [alphaTerm_def, norm_div, norm_mul, norm_pow, norm_mul]
  have h1 : (3 / 4 : ℝ) ≤ ‖1 - z ^ (2 * k + 2) * u‖ := by
    have h := norm_one_sub_pow_mul_ge hz hu (2 * k + 2)
    have hp : (1 / 2 : ℝ) ^ (2 * k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have h2 := prod_one_sub_ge_five_twelfths hz hu k
  have hden : (5 / 16 : ℝ) ≤
      ‖1 - z ^ (2 * k + 2) * u‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1) * u)‖ := by
    nlinarith
  have hnum : ‖z‖ ^ (2 * k + 3) * ‖u‖ ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have hp : ‖z‖ ^ (2 * k + 3) ≤ (1 / 2 : ℝ) ^ (2 * k + 3) :=
      pow_le_pow_left₀ (norm_nonneg _) hz _
    have hp2 : (1 / 2 : ℝ) ^ (2 * k + 3) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [show 2 * k + 3 = 3 + 2 * k by omega, pow_add, pow_mul]; norm_num
    nlinarith [pow_nonneg (norm_nonneg z) (2 * k + 3)]
  calc
    ‖z‖ ^ (2 * k + 3) * ‖u‖ /
        (‖1 - z ^ (2 * k + 2) * u‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1) * u)‖)
        ≤ ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) / (5 / 16) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = (2 / 5 : ℝ) * (1 / 4) ^ k := by ring

private lemma summable_betaTerm {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) :
    Summable (betaTerm z u) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      ((12 / 5 : ℝ) * (1 / 2))) fun k => ?_
  rw [betaTerm_def, norm_neg, norm_div, norm_mul, norm_pow]
  have h2 := prod_one_sub_ge_five_twelfths hz hu (k + 1)
  have hnum : ‖z‖ ^ (2 * k + 1) * ‖u‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have hp : ‖z‖ ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hz _
    have hp2 : (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_mul]; norm_num
    nlinarith [pow_nonneg (norm_nonneg z) (2 * k + 1)]
  calc
    ‖z‖ ^ (2 * k + 1) * ‖u‖ / ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1) * u)‖
        ≤ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) / (5 / 12) :=
          div_le_div₀ (by positivity) hnum (by norm_num) h2
    _ = (12 / 5 : ℝ) * (1 / 2) * (1 / 4) ^ k := by ring

/-! ### Bivariate slice generating functions `a_k(z, u)` and `F(z, u)` -/

/-- The `n`-th row polynomial `∑_{j=1}^n arndtCarlitzSliceLastCount k n j · u^j` for `k` slices. -/
noncomputable def sliceRow (k n : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (arndtCarlitzSliceLastCount k n j : ℂ) * u ^ j

/-- Definitional unfolding of `sliceRow`. -/
theorem sliceRow_def (k n : ℕ) (u : ℂ) :
    sliceRow k n u = ∑ j ∈ Finset.Icc 1 n, (arndtCarlitzSliceLastCount k n j : ℂ) * u ^ j := rfl

/-- Bivariate generating function `a_k(z, u) = ∑_{n ≥ 0} sliceRow k n u · z^n` for `k` slices. -/
noncomputable def sliceGF (k : ℕ) (z u : ℂ) : ℂ :=
  ∑' n, sliceRow k n u * z ^ n

/-- Definitional unfolding of `sliceGF`. -/
theorem sliceGF_def (k : ℕ) (z u : ℂ) : sliceGF k z u = ∑' n, sliceRow k n u * z ^ n := rfl

/-- Bivariate generating function `F(z, u) = ∑_{k ≥ 1} a_k(z, u)` for even-length Arndt-Carlitz
compositions. -/
noncomputable def evenBivGF (z u : ℂ) : ℂ :=
  ∑' k, sliceGF (k + 1) z u

/-- Definitional unfolding of `evenBivGF`. -/
theorem evenBivGF_def (z u : ℂ) : evenBivGF z u = ∑' k, sliceGF (k + 1) z u := rfl

private lemma norm_sliceRow_le {k n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sliceRow (k + 1) n u‖ ≤ ‖u‖ * (arndtCarlitzSliceCount (k + 1) n : ℝ) := by
  rw [sliceRow_def]
  calc
    ‖∑ j ∈ Finset.Icc 1 n, (arndtCarlitzSliceLastCount (k + 1) n j : ℂ) * u ^ j‖
        ≤ ∑ j ∈ Finset.Icc 1 n, ‖(arndtCarlitzSliceLastCount (k + 1) n j : ℂ) * u ^ j‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 n, ‖u‖ * (arndtCarlitzSliceLastCount (k + 1) n j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [norm_mul, Complex.norm_natCast, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
        rw [pow_add, pow_one]
        exact mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg u) hu)
    _ = ‖u‖ * (arndtCarlitzSliceCount (k + 1) n : ℝ) := by
        rw [← Finset.mul_sum, arndtCarlitzSliceCount_eq_sum_last (Nat.succ_pos k), Nat.cast_sum]

private lemma sliceCount_le_two_pow (k n : ℕ) :
    (arndtCarlitzSliceCount (k + 1) n : ℝ) ≤ (2 : ℝ) ^ n := by
  have hle : arndtCarlitzSliceCount (k + 1) n ≤ arndtCarlitzEvenCount n := by
    rw [arndtCarlitzEvenCount_eq_sum_sliceCount]
    rcases le_or_gt (k + 1) n with hk | hk
    · exact Finset.single_le_sum (f := fun j => arndtCarlitzSliceCount j n)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    · rw [arndtCarlitzSliceCount_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  exact_mod_cast hle.trans (arndtCarlitzEvenCount_le_two_pow n)

/-- Joint summability of `(k, n) ↦ sliceRow (k + 1) n u * z ^ n` for `‖z‖ < 1 / 2`, `‖u‖ ≤ 1`. -/
theorem summable_slice_pair {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    Summable fun p : ℕ × ℕ => sliceRow (p.1 + 1) p.2 u * z ^ p.2 := by
  have hr : 2 * ‖z‖ < 1 := by linarith
  have hgeom : Summable fun n : ℕ => ‖u‖ * (2 * ‖z‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left ‖u‖
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => ?_, ?_⟩)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    rw [norm_mul, norm_pow]
    calc
      ‖sliceRow (k + 1) n u‖ * ‖z‖ ^ n
          ≤ (‖u‖ * (arndtCarlitzSliceCount (k + 1) n : ℝ)) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (norm_sliceRow_le hu) (by positivity)
      _ ≤ (‖u‖ * (2 : ℝ) ^ n) * ‖z‖ ^ n := by
            have := sliceCount_le_two_pow k n; gcongr
      _ = ‖u‖ * (2 * ‖z‖) ^ n := by rw [mul_pow]; ring
  · have hbound : ∀ k : ℕ,
        (∑' n : ℕ, ‖sliceRow (k + 1) n u * z ^ n‖) ≤
          ‖u‖ * (2 * ‖z‖) ^ (k + 1) / (1 - 2 * ‖z‖) := by
      intro k
      have hterm_le : ∀ n : ℕ,
          ‖sliceRow (k + 1) n u * z ^ n‖ ≤
            if k + 1 ≤ n then ‖u‖ * (2 * ‖z‖) ^ n else 0 := by
        intro n; split_ifs with hkn
        · rw [norm_mul, norm_pow]
          calc
            ‖sliceRow (k + 1) n u‖ * ‖z‖ ^ n
                ≤ (‖u‖ * (arndtCarlitzSliceCount (k + 1) n : ℝ)) * ‖z‖ ^ n :=
                  mul_le_mul_of_nonneg_right (norm_sliceRow_le hu) (by positivity)
            _ ≤ (‖u‖ * (2 : ℝ) ^ n) * ‖z‖ ^ n := by
                  have := sliceCount_le_two_pow k n; gcongr
            _ = ‖u‖ * (2 * ‖z‖) ^ n := by rw [mul_pow]; ring
        · have hzero : arndtCarlitzSliceCount (k + 1) n = 0 :=
            arndtCarlitzSliceCount_eq_zero_of_lt (by omega)
          have h1 := norm_sliceRow_le (k := k) (n := n) hu
          rw [hzero, Nat.cast_zero, mul_zero] at h1
          rw [norm_mul, le_antisymm h1 (norm_nonneg _), zero_mul]
      have hsub : Summable fun n : ℕ => if k + 1 ≤ n then ‖u‖ * (2 * ‖z‖) ^ n else 0 :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by
            split_ifs
            · exact le_rfl
            · positivity) hgeom
      refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsub).tsum_le_tsum
        hterm_le hsub).trans_eq ?_
      have hzero : (∑ i ∈ Finset.range (k + 1),
          if k + 1 ≤ i then ‖u‖ * (2 * ‖z‖) ^ i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; exact ite_eq_right (by omega)
      have hshift :
          (∑' i : ℕ, if k + 1 ≤ i + (k + 1) then ‖u‖ * (2 * ‖z‖) ^ (i + (k + 1)) else 0) =
            ∑' i : ℕ, (‖u‖ * (2 * ‖z‖) ^ (k + 1)) * (2 * ‖z‖) ^ i := by
        congr 1; ext i; rw [ite_eq_left (by omega), pow_add]; ring
      rw [(hsub.sum_add_tsum_nat_add (k + 1)).symm, hzero, zero_add, hshift, tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) hr, ← div_eq_mul_inv]
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hbound ?_
    have hgeom2 : Summable fun k : ℕ => (‖u‖ * (2 * ‖z‖) / (1 - 2 * ‖z‖)) * (2 * ‖z‖) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine hgeom2.congr fun k => ?_
    rw [pow_succ]; ring

private lemma norm_evenBivGF_le {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    ‖evenBivGF z u‖ ≤ ‖u‖ * (2 * ‖z‖ / ((1 - 2 * ‖z‖) ^ 2)) := by
  have hr : 2 * ‖z‖ < 1 := by linarith
  have h1r : 0 < 1 - 2 * ‖z‖ := sub_pos.mpr hr
  rw [evenBivGF_def]
  have hterm : ∀ k : ℕ,
      ‖sliceGF (k + 1) z u‖ ≤
        (‖u‖ * (2 * ‖z‖) / (1 - 2 * ‖z‖)) * (2 * ‖z‖) ^ k := by
    intro k
    rw [sliceGF_def]
    have hgeom : Summable fun n : ℕ => ‖u‖ * (2 * ‖z‖) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left ‖u‖
    have hle : ∀ n : ℕ,
        ‖sliceRow (k + 1) n u * z ^ n‖ ≤
          if k + 1 ≤ n then ‖u‖ * (2 * ‖z‖) ^ n else 0 := by
      intro n; split_ifs with hkn
      · rw [norm_mul, norm_pow]
        calc
          ‖sliceRow (k + 1) n u‖ * ‖z‖ ^ n
              ≤ (‖u‖ * (arndtCarlitzSliceCount (k + 1) n : ℝ)) * ‖z‖ ^ n :=
                mul_le_mul_of_nonneg_right (norm_sliceRow_le hu) (by positivity)
          _ ≤ (‖u‖ * (2 : ℝ) ^ n) * ‖z‖ ^ n := by
                have := sliceCount_le_two_pow k n; gcongr
          _ = ‖u‖ * (2 * ‖z‖) ^ n := by rw [mul_pow]; ring
      · have hzero : arndtCarlitzSliceCount (k + 1) n = 0 :=
          arndtCarlitzSliceCount_eq_zero_of_lt (by omega)
        have h1' := norm_sliceRow_le (k := k) (n := n) hu
        rw [hzero, Nat.cast_zero, mul_zero] at h1'
        rw [norm_mul, le_antisymm h1' (norm_nonneg _), zero_mul]
    have hsub : Summable fun n : ℕ => if k + 1 ≤ n then ‖u‖ * (2 * ‖z‖) ^ n else 0 :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by
          split_ifs
          · exact le_rfl
          · positivity) hgeom
    have hrow_norm : Summable fun n : ℕ => ‖sliceRow (k + 1) n u * z ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsub
    refine (norm_tsum_le_tsum_norm hrow_norm).trans ?_
    have hbd : (∑' n : ℕ, ‖sliceRow (k + 1) n u * z ^ n‖) ≤
        ‖u‖ * (2 * ‖z‖) ^ (k + 1) / (1 - 2 * ‖z‖) := by
      refine (hrow_norm.tsum_le_tsum hle hsub).trans_eq ?_
      have hzero : (∑ i ∈ Finset.range (k + 1),
          if k + 1 ≤ i then ‖u‖ * (2 * ‖z‖) ^ i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; exact ite_eq_right (by omega)
      have hshift :
          (∑' i : ℕ, if k + 1 ≤ i + (k + 1) then ‖u‖ * (2 * ‖z‖) ^ (i + (k + 1)) else 0) =
            ∑' i : ℕ, (‖u‖ * (2 * ‖z‖) ^ (k + 1)) * (2 * ‖z‖) ^ i := by
        congr 1; ext i; rw [ite_eq_left (by omega), pow_add]; ring
      rw [(hsub.sum_add_tsum_nat_add (k + 1)).symm, hzero, zero_add, hshift, tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) hr, ← div_eq_mul_inv]
    refine hbd.trans_eq ?_
    rw [pow_succ]; ring
  have hgeom2 : Summable fun k : ℕ => (‖u‖ * (2 * ‖z‖) / (1 - 2 * ‖z‖)) * (2 * ‖z‖) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  have hslice_norm : Summable fun k : ℕ => ‖sliceGF (k + 1) z u‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom2
  refine (norm_tsum_le_tsum_norm hslice_norm).trans
    ((hslice_norm.tsum_le_tsum hterm hgeom2).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr, sq]
  field_simp [h1r.ne']

private lemma tendsto_evenBivGF_pow_mul {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    Tendsto (fun m : ℕ => evenBivGF z (z ^ (2 * m) * u)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := 2 * ‖z‖ / ((1 - 2 * ‖z‖) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun m : ℕ => (‖z‖ ^ 2) ^ m * (‖u‖ * C)) atTop (𝓝 0) := by
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hz2).mul_const (‖u‖ * C)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlim
  have hzm : ‖z ^ (2 * m) * u‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ (2 * m) * ‖u‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) (by linarith)) hu (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine (norm_evenBivGF_le hz hzm).trans_eq ?_
  rw [norm_mul, norm_pow, pow_mul]; ring

private lemma tsum_sliceRow_one (n : ℕ) :
    (∑' k : ℕ, sliceRow (k + 1) n 1) = (arndtCarlitzEvenCount n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [arndtCarlitzEvenCount_zero, Nat.cast_zero]
    have h0 : ∀ k : ℕ, sliceRow (k + 1) 0 1 = 0 := fun k => by simp [sliceRow_def]
    simp_rw [h0, tsum_zero]
  · have hrow_all : ∀ k : ℕ,
        sliceRow (k + 1) n 1 = (arndtCarlitzSliceCount (k + 1) n : ℂ) := fun k => by
      simp [sliceRow_def, arndtCarlitzSliceCount_eq_sum_last (Nat.succ_pos k)]
    simp_rw [hrow_all]
    rw [arndtCarlitzEvenCount_eq_sum_sliceCount, Nat.cast_sum,
      tsum_eq_sum (s := Finset.range n) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [arndtCarlitzSliceCount_eq_zero_of_lt (by omega), Nat.cast_zero]]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun _ _ => rfl)

/-- At `u = 1`, `evenBivGF z 1` equals the ordinary generating series
`∑' n, (arndtCarlitzEvenCount n : ℂ) * z ^ n` for `‖z‖ < 1 / 2`. -/
theorem evenBivGF_one_eq_tsum {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    evenBivGF z 1 = ∑' n : ℕ, (arndtCarlitzEvenCount n : ℂ) * z ^ n := by
  have hpair := summable_slice_pair hz (u := 1) (by norm_num)
  rw [evenBivGF_def]
  simp_rw [sliceGF_def]
  rw [← hpair.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun p : ℕ × ℕ => sliceRow (p.1 + 1) p.2 1 * z ^ p.2)]
  simp only [Equiv.prodComm_apply]
  rw [hpair.prod_symm.tsum_prod]
  congr 1; ext n
  dsimp only [Prod.swap]
  rw [tsum_mul_right, tsum_sliceRow_one]

/-! ### Slice-adding recurrences and functional equation (Section 2) -/

private lemma sliceGF_one_eval {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    (∑' j : ℕ, if j = 0 then (0 : ℂ) else (z ^ 2 * u) ^ j * (z / (1 - z))) =
      z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u)) := by
  have h1z : 1 - z ≠ 0 := by
    simpa using one_sub_pow_mul_ne_zero hz.le (u := 1) (by norm_num) (m := 1) le_rfl
  have hz2u : ‖z ^ 2 * u‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖u‖ ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = ‖z‖ ^ 2 := mul_one _
      _ < 1 := by nlinarith [norm_nonneg z]
  have h1z2u : 1 - z ^ 2 * u ≠ 0 :=
    one_sub_pow_mul_ne_zero hz.le hu (m := 2) (by norm_num)
  have hgeom_u : Summable fun j' : ℕ => ((z ^ 2 * u) * (z / (1 - z))) * (z ^ 2 * u) ^ j' :=
    (summable_geometric_of_norm_lt_one hz2u).mul_left _
  have hzero0 : (if (0 : ℕ) = 0 then (0 : ℂ) else (z ^ 2 * u) ^ 0 * (z / (1 - z))) = 0 := rfl
  have hsum_u : Summable fun j : ℕ =>
      if j = 0 then (0 : ℂ) else (z ^ 2 * u) ^ j * (z / (1 - z)) :=
    (summable_nat_add_iff 1).mp (hgeom_u.congr fun j' => by
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ']; ring)
  rw [← hsum_u.sum_add_tsum_nat_add 1, Finset.sum_range_one, hzero0, zero_add]
  have hcongr :
      (fun j' : ℕ => if j' + 1 = 0 then (0 : ℂ) else (z ^ 2 * u) ^ (j' + 1) * (z / (1 - z))) =
        fun j' => ((z ^ 2 * u) * (z / (1 - z))) * (z ^ 2 * u) ^ j' := by
    ext j'; simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ']; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_norm_lt_one hz2u]
  field_simp [h1z, h1z2u]

/-- Closed form `a_1(z, u) = z^3 u / ((1 - z)(1 - z^2 u))` for `‖z‖ < 1 / 2` and `‖u‖ ≤ 1`. -/
theorem sliceGF_one {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    sliceGF 1 z u = z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u)) := by
  have hz1 : ‖z‖ < 1 := by linarith
  let h : ℕ × ℕ → ℂ := fun p => if 1 ≤ p.2 ∧ 2 * p.2 < p.1 then u ^ p.2 * z ^ p.1 else 0
  have hh_sum : Summable h := by
    have hr : 2 * ‖z‖ < 1 := by linarith
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun n => ?_, ?_⟩)
    · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      dsimp only [h]; rw [ite_eq_right (by omega), norm_zero]
    · have hrow_le : ∀ n : ℕ, (∑' j : ℕ, ‖h (n, j)‖) ≤ (2 * ‖z‖) ^ n := by
        intro n
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
        · calc
            ∑ j ∈ Finset.range (n + 1), ‖h (n, j)‖
                ≤ ∑ _ ∈ Finset.range (n + 1), ‖z‖ ^ n := by
                  refine Finset.sum_le_sum fun (j : ℕ) _ => ?_
                  dsimp only [h]; split_ifs with hc
                  · rw [norm_mul, norm_pow, norm_pow]
                    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
                      (pow_le_one₀ (norm_nonneg _) hu)
                  · rw [norm_zero]; exact pow_nonneg (norm_nonneg z) n
            _ = ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n := by simp
            _ ≤ (2 : ℝ) ^ n * ‖z‖ ^ n := by
                  gcongr
                  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
            _ = (2 * ‖z‖) ^ n := by rw [mul_pow]
        · rw [Finset.mem_range, not_lt] at hj
          dsimp only [h]; rw [ite_eq_right (by omega), norm_zero]
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hrow_le
        (summable_geometric_of_lt_one (by positivity) hr)
  have hlhs : sliceGF 1 z u = ∑' p : ℕ × ℕ, h p := by
    rw [sliceGF_def, hh_sum.tsum_prod]
    congr 1; ext n
    rw [sliceRow_def, Finset.sum_mul, tsum_eq_sum (s := Finset.Icc 1 n) fun j hj => ?_]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      dsimp only [h]; rw [arndtCarlitzSliceLastCount_one]
      split_ifs <;> simp [mul_comm]
    · rw [Finset.mem_Icc] at hj
      dsimp only [h]; exact ite_eq_right (by omega)
  rw [hlhs, ← (Equiv.prodComm ℕ ℕ).tsum_eq h]
  simp only [Equiv.prodComm_apply]
  rw [hh_sum.prod_symm.tsum_prod]
  dsimp only [Prod.swap]
  have hcol : ∀ j : ℕ,
      (∑' n : ℕ, h (n, j)) =
        if j = 0 then 0 else (z ^ 2 * u) ^ j * (z / (1 - z)) := by
    intro j
    rcases j with _ | j'
    · simp [h]
    · rw [ite_eq_right (Nat.succ_ne_zero j')]
      have hsub : Summable fun n : ℕ => h (n, j' + 1) := hh_sum.prod_symm.prod_factor (j' + 1)
      have hzero : (∑ n ∈ Finset.range (2 * (j' + 1) + 1), h (n, j' + 1)) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [Finset.mem_range] at hn; dsimp only [h]; exact ite_eq_right (by omega)
      have hshift :
          (∑' d : ℕ, h (d + (2 * (j' + 1) + 1), j' + 1)) =
            ∑' d : ℕ, ((z ^ 2 * u) ^ (j' + 1) * z) * z ^ d := by
        congr 1; ext d
        dsimp only [h]; rw [ite_eq_left (by omega)]
        rw [show d + (2 * (j' + 1) + 1) = 2 * (j' + 1) + 1 + d by omega, pow_add, pow_add,
          pow_one, mul_pow, ← pow_mul]
        ring
      rw [← hsub.sum_add_tsum_nat_add (2 * (j' + 1) + 1), hzero, zero_add, hshift, tsum_mul_left,
        tsum_geometric_of_norm_lt_one hz1]
      ring
  rw [show (∑' j : ℕ, ∑' n : ℕ, h (n, j)) =
      ∑' j : ℕ, if j = 0 then 0 else (z ^ 2 * u) ^ j * (z / (1 - z)) by
    congr 1; ext j; exact hcol j]
  exact sliceGF_one_eval hz hu

private lemma slice_sub_geom_eq {z u : ℂ} (h1zu : 1 - z * u ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    (∑ r ∈ Finset.Ico 1 j, z ^ (j + r) * u ^ r) =
      (z * u * z ^ j - (z ^ 2 * u) ^ j) / (1 - z * u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hrew : (∑ r ∈ Finset.range d, z ^ (d + 1 + (1 + r)) * u ^ (1 + r)) =
      (z ^ (d + 1) * (z * u)) * ∑ r ∈ Finset.range d, (z * u) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_add, pow_one, mul_pow]; ring
  rw [hrew]
  have hgeom : (1 - z * u) * ∑ r ∈ Finset.range d, (z * u) ^ r = 1 - (z * u) ^ d := by
    rw [mul_comm, geom_sum_mul_neg]
  apply eq_div_of_mul_eq h1zu
  calc
    ((z ^ (d + 1) * (z * u)) * ∑ r ∈ Finset.range d, (z * u) ^ r) * (1 - z * u)
        = (z ^ (d + 1) * (z * u)) * ((1 - z * u) * ∑ r ∈ Finset.range d, (z * u) ^ r) := by ring
    _ = (z ^ (d + 1) * (z * u)) * (1 - (z * u) ^ d) := by rw [hgeom]
    _ = z * u * z ^ (d + 1) - (z ^ 2 * u) ^ (d + 1) := by
        simp only [mul_pow, pow_succ']; ring

private def sliceQuadTerm (k : ℕ) (z u : ℂ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
  if 1 ≤ p.2.2 ∧ p.2.2 + 1 ≤ p.2.1 ∧ 1 ≤ p.1.2 ∧ p.1.2 ≠ p.2.1 then
    (arndtCarlitzSliceLastCount (k + 1) p.1.1 p.1.2 : ℂ) * u ^ p.2.2 * z ^ (p.1.1 + p.2.1 + p.2.2)
  else 0

private lemma summable_sliceQuadTerm {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    (Summable fun p : (ℕ × ℕ) × (ℕ × ℕ) => ‖sliceQuadTerm k z u p‖) ∧
      Summable (fun mj : ℕ × ℕ =>
        if 1 ≤ mj.2 then
          (arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℝ) * ‖z‖ ^ mj.1
        else 0) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hr : 2 * ‖z‖ < 1 := by linarith
  let a : ℕ × ℕ → ℝ := fun mj =>
    if 1 ≤ mj.2 then (arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℝ) * ‖z‖ ^ mj.1 else 0
  let b : ℕ × ℕ → ℝ := fun ir => ‖z‖ ^ ir.1 * ‖z‖ ^ ir.2
  have ha_nonneg : ∀ mj : ℕ × ℕ, 0 ≤ a mj := fun mj => by
    dsimp only [a]; split_ifs <;> positivity
  have hb_nonneg : ∀ ir : ℕ × ℕ, 0 ≤ b ir := fun ir => by dsimp only [b]; positivity
  have hmj_sum : Summable a := by
    refine (summable_prod_of_nonneg ha_nonneg).mpr ⟨fun m => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.Icc 1 m) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      dsimp only [a]; split_ifs with hj1
      · rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega)))]
        simp
      · rfl
    · have hrow : ∀ m : ℕ, (∑' j : ℕ, a (m, j)) ≤ (2 * ‖z‖) ^ m := by
        intro m
        rw [tsum_eq_sum (s := Finset.Icc 1 m) fun j hj => ?_]
        · have hite : (∑ j ∈ Finset.Icc 1 m, a (m, j)) =
              ∑ j ∈ Finset.Icc 1 m, (arndtCarlitzSliceLastCount (k + 1) m j : ℝ) * ‖z‖ ^ m :=
            Finset.sum_congr rfl fun j hj => by
              dsimp only [a]; exact ite_eq_left (Finset.mem_Icc.mp hj).1
          rw [hite, ← Finset.sum_mul, ← Nat.cast_sum,
            ← arndtCarlitzSliceCount_eq_sum_last (Nat.succ_pos k), mul_pow]
          exact mul_le_mul_of_nonneg_right (sliceCount_le_two_pow k m) (by positivity)
        · rw [Finset.mem_Icc] at hj
          dsimp only [a]; split_ifs with hj1
          · rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega)))]
            simp
          · rfl
      exact Summable.of_nonneg_of_le (fun m => tsum_nonneg fun j => ha_nonneg (m, j))
        hrow (summable_geometric_of_lt_one (by positivity) hr)
  have hir_sum : Summable b := by
    have hg1 : Summable (fun n : ℕ => ‖z‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg z) hz1
    have hg1_nn : ∀ n : ℕ, 0 ≤ ‖z‖ ^ n := fun n => pow_nonneg (norm_nonneg z) n
    exact Summable.mul_of_nonneg hg1 hg1 hg1_nn hg1_nn
  have hprod_sum : Summable fun p : (ℕ × ℕ) × (ℕ × ℕ) => a p.1 * b p.2 :=
    Summable.mul_of_nonneg hmj_sum hir_sum ha_nonneg hb_nonneg
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod_sum, hmj_sum⟩
  rcases p with ⟨⟨m, j⟩, ⟨i, r⟩⟩
  dsimp only [sliceQuadTerm, a, b]
  by_cases hc : 1 ≤ r ∧ r + 1 ≤ i ∧ 1 ≤ j ∧ j ≠ i
  · rw [ite_eq_left hc, ite_eq_left hc.2.2.1, norm_mul, norm_mul, Complex.norm_natCast,
      norm_pow, norm_pow, pow_add, pow_add]
    have hur : ‖u‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    calc
      (arndtCarlitzSliceLastCount (k + 1) m j : ℝ) * ‖u‖ ^ r * (‖z‖ ^ m * ‖z‖ ^ i * ‖z‖ ^ r)
          ≤ (arndtCarlitzSliceLastCount (k + 1) m j : ℝ) * 1 * (‖z‖ ^ m * ‖z‖ ^ i * ‖z‖ ^ r) := by
            gcongr
      _ = ((arndtCarlitzSliceLastCount (k + 1) m j : ℝ) * ‖z‖ ^ m) * (‖z‖ ^ i * ‖z‖ ^ r) := by
            ring
  · rw [ite_eq_right hc, norm_zero]
    exact mul_nonneg (ha_nonneg (m, j)) (hb_nonneg (i, r))

private lemma sliceGF_succ_eq_tsum {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    sliceGF (k + 2) z u = ∑' p : (ℕ × ℕ) × (ℕ × ℕ), sliceQuadTerm k z u p := by
  have hF_norm := (summable_sliceQuadTerm hz hu k).1
  have hF_sum : Summable (sliceQuadTerm k z u) := Summable.of_norm hF_norm
  let B : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun n =>
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
  let G : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) → ℂ := fun q =>
    if q.2.1.1 + q.2.2.1 + q.2.2.2 = q.1 then sliceQuadTerm k z u q.2 else 0
  have hG_supp : ∀ n : ℕ, ∀ p ∉ B n, G (n, p) = 0 := by
    intro n p hp; dsimp only [G]; split_ifs with heq
    · dsimp only [sliceQuadTerm]; split_ifs with hc
      · by_cases hjm : p.1.2 ≤ p.1.1
        · exfalso; apply hp; simp only [B, Finset.mem_product, Finset.mem_range]; omega
        · rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega))),
            Nat.cast_zero, zero_mul, zero_mul]
      · rfl
    · rfl
  have hG_row : ∀ n : ℕ, Summable fun p : (ℕ × ℕ) × (ℕ × ℕ) => G (n, p) := fun n =>
    summable_of_ne_finset_zero (s := B n) (hG_supp n)
  have hG_row_norm : ∀ n : ℕ, Summable fun p : (ℕ × ℕ) × (ℕ × ℕ) => ‖G (n, p)‖ := fun n =>
    summable_of_ne_finset_zero (s := B n) fun p hp => by rw [hG_supp n p hp, norm_zero]
  have hG_sum : Summable G := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hG_row_norm, ?_⟩)
    refine summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (c := ∑' p : (ℕ × ℕ) × (ℕ × ℕ), ‖sliceQuadTerm k z u p‖) fun N => ?_
    rw [← Summable.tsum_finsetSum fun n _ => hG_row_norm n]
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_sum fun n _ => hG_row_norm n) hF_norm
    let m0 := p.1.1 + p.2.1 + p.2.2
    have hle : (∑ n ∈ Finset.range N, ‖G (n, p)‖) ≤
        ∑ n ∈ Finset.range N, if n = m0 then ‖sliceQuadTerm k z u p‖ else 0 :=
      Finset.sum_le_sum fun n _ => by
        dsimp only [G, m0]; split_ifs with h1 h2 <;> simp
        omega
    refine hle.trans ?_
    by_cases hm0 : m0 ∈ Finset.range N
    · rw [Finset.sum_ite_eq' (Finset.range N) m0 (fun _ => ‖sliceQuadTerm k z u p‖),
        ite_eq_left hm0]
    · rw [Finset.sum_ite_eq' (Finset.range N) m0 (fun _ => ‖sliceQuadTerm k z u p‖),
        ite_eq_right hm0]
      exact norm_nonneg _
  have hfib : ∀ n : ℕ,
      sliceRow (k + 2) n u * z ^ n = ∑' p : (ℕ × ℕ) × (ℕ × ℕ), G (n, p) := by
    intro n
    rw [tsum_eq_sum (s := B n) (hG_supp n)]
    simp only [B, Finset.sum_product]
    rw [sliceRow_def, Finset.sum_mul]
    have hswap :
        (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), G (n, ((m, j), (i, r)))) =
        ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + r ≤ n then sliceQuadTerm k z u ((n - (i + r), j), (i, r)) else 0 := by
      have hm_in :
          (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), G (n, ((m, j), (i, r)))) =
          ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.range (n + 1), G (n, ((m, j), (i, r))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      have hjir :
          (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.range (n + 1), G (n, ((m, j), (i, r)))) =
          ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.range (n + 1), G (n, ((m, j), (i, r))) := by
        rw [Finset.sum_comm]
        have hstep2 :
            (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
              ∑ m ∈ Finset.range (n + 1), G (n, ((m, j), (i, r)))) =
            ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ∑ m ∈ Finset.range (n + 1), G (n, ((m, j), (i, r))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [hstep2, Finset.sum_comm]
      rw [hm_in, hjir]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      by_cases hir : i + r ≤ n
      · rw [ite_eq_left hir, Finset.sum_eq_single (n - (i + r))]
        · dsimp only [G]; rw [ite_eq_left (by omega)]
        · intro m _ hm; dsimp only [G]; rw [ite_eq_right (by omega)]
        · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
      · rw [ite_eq_right hir]
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only [G]; rw [ite_eq_right (by omega)]
    rw [hswap]
    have hr_sum :
        (∑ r ∈ Finset.Icc 1 n, (arndtCarlitzSliceLastCount (k + 2) n r : ℂ) * u ^ r * z ^ n) =
        ∑ r ∈ Finset.range (n + 1),
          if 1 ≤ r then (arndtCarlitzSliceLastCount (k + 2) n r : ℂ) * u ^ r * z ^ n else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hr_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    split_ifs with hr1
    · rw [arndtCarlitzSliceLastCount_succ (Nat.succ_pos k) n r, ite_eq_left hr1,
        Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      have hi_sum :
          (∑ i ∈ Finset.Icc (r + 1) n,
            (∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
              (arndtCarlitzSliceLastCount (k + 1) (n - (i + r)) j : ℂ)) * u ^ r * z ^ n) =
          ∑ i ∈ Finset.range (n + 1),
            if r + 1 ≤ i ∧ i + r ≤ n then
              (∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
                (arndtCarlitzSliceLastCount (k + 1) (n - (i + r)) j : ℂ)) * u ^ r * z ^ n
            else 0 := by
        rw [← Finset.sum_filter]
        by_cases hrn : r ≤ n
        · symm
          refine Finset.sum_subset (fun i hi => ?_) (fun i hi hnot => ?_)
          · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
          · simp only [Finset.mem_Icc] at hi
            simp only [Finset.mem_filter, Finset.mem_range, not_and] at hnot
            have hgt : ¬ i + r ≤ n := fun hle => hnot (Nat.lt_succ_of_le hi.2) hi.1 hle
            have h0 : n - (i + r) = 0 := by omega
            simp [h0]
        · have h1 : Finset.Icc (r + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
          have h2 : (Finset.range (n + 1)).filter (fun i => r + 1 ≤ i ∧ i + r ≤ n) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            omega
          rw [h1, h2]
      simp_rw [Nat.cast_sum]
      rw [hi_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hri : r + 1 ≤ i ∧ i + r ≤ n
      · rw [ite_eq_left hri]
        have hj_sum :
            (∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
              (arndtCarlitzSliceLastCount (k + 1) (n - (i + r)) j : ℂ)) * u ^ r * z ^ n =
            ∑ j ∈ Finset.range (n + 1),
              if 1 ≤ j ∧ j ≠ i then
                (arndtCarlitzSliceLastCount (k + 1) (n - (i + r)) j : ℂ) * u ^ r * z ^ n
              else 0 := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)
          · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj hnot
            rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega))),
              Nat.cast_zero, zero_mul, zero_mul]
        rw [hj_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_eq_left hri.2]
        dsimp only [sliceQuadTerm]
        by_cases hj1 : 1 ≤ j ∧ j ≠ i
        · rw [ite_eq_left hj1, ite_eq_left ⟨hr1, hri.1, hj1.1, hj1.2⟩]
          congr 1; rw [show n - (i + r) + i + r = n by omega]
        · rw [ite_eq_right hj1, ite_eq_right (by tauto)]
      · rw [ite_eq_right hri]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        dsimp only [sliceQuadTerm]; split_ifs with h1 h2
        · exfalso; exact hri ⟨h2.2.1, h1⟩
        · rfl
        · rfl
    · refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      dsimp only [sliceQuadTerm]
      split_ifs with h1 h2
      · exfalso; exact hr1 h2.1
      · rfl
      · rfl
  rw [sliceGF_def]
  simp_rw [hfib]
  rw [← hG_sum.tsum_prod, ← (Equiv.prodComm ((ℕ × ℕ) × (ℕ × ℕ)) ℕ).tsum_eq G]
  simp only [Equiv.prodComm_apply]
  rw [hG_sum.prod_symm.tsum_prod]
  congr 1; ext p
  dsimp only [Prod.swap]
  rw [tsum_eq_single (p.1.1 + p.2.1 + p.2.2)
    (fun n hn => by dsimp only [G]; exact ite_eq_right fun h => hn h.symm)]
  dsimp only [G]; rw [ite_eq_left rfl]

/-- Analytic evaluation of the inner slice-adding sum `∑_{i ≠ j} ∑_{1 ≤ r < i} u^r z^{i + r}`
implementing the Section 2 adding-a-new-slice substitution
`u^j → ∑_{i ≠ j} ∑_{r < i} z^{i + r} u^r` of `arXiv:2312.05081v1` for `‖z‖ < 1 / 2`,
`‖u‖ ≤ 1`, and `1 ≤ j`. -/
theorem tsum_slice_inner_eq {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) {j : ℕ}
    (hj : 1 ≤ j) :
    (∑' ir : ℕ × ℕ,
        if 1 ≤ ir.2 ∧ ir.2 + 1 ≤ ir.1 ∧ j ≠ ir.1 then u ^ ir.2 * z ^ (ir.1 + ir.2) else 0) =
      (z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u))) -
        (z * u / (1 - z * u)) * z ^ j +
        (1 / (1 - z * u)) * (z ^ 2 * u) ^ j := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h1z : 1 - z ≠ 0 := by
    simpa using one_sub_pow_mul_ne_zero hz.le (u := 1) (by norm_num) (m := 1) le_rfl
  have h1zu : 1 - z * u ≠ 0 := by
    simpa using one_sub_pow_mul_ne_zero hz.le hu (m := 1) le_rfl
  have h1z2u : 1 - z ^ 2 * u ≠ 0 := one_sub_pow_mul_ne_zero hz.le hu (m := 2) (by norm_num)
  let b : ℕ × ℕ → ℝ := fun ir => ‖z‖ ^ ir.1 * ‖z‖ ^ ir.2
  have hir_sum : Summable b := by
    have hg1 : Summable (fun n : ℕ => ‖z‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg z) hz1
    have hg1_nn : ∀ n : ℕ, 0 ≤ ‖z‖ ^ n := fun n => pow_nonneg (norm_nonneg z) n
    exact Summable.mul_of_nonneg hg1 hg1 hg1_nn hg1_nn
  let g : ℕ × ℕ → ℂ := fun ir =>
    if 1 ≤ ir.2 ∧ ir.2 + 1 ≤ ir.1 ∧ j ≠ ir.1 then u ^ ir.2 * z ^ (ir.1 + ir.2) else 0
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hir_sum fun ⟨i, r⟩ => ?_
    dsimp only [g, b]
    by_cases hc : 1 ≤ r ∧ r + 1 ≤ i ∧ j ≠ i
    · rw [ite_eq_left hc, norm_mul, norm_pow, norm_pow, pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg u) hu)
    · rw [ite_eq_right hc, norm_zero]
      positivity
  have hswap : (∑' ir : ℕ × ℕ, g ir) = ∑' (r : ℕ) (i : ℕ), g (i, r) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq g]
    simp only [Equiv.prodComm_apply]
    rw [hg_sum.prod_symm.tsum_prod]
    rfl
  have hrow_r : ∀ r : ℕ,
      (∑' i : ℕ, g (i, r)) =
        if 1 ≤ r then
          (z / (1 - z)) * (z ^ 2 * u) ^ r - (if r + 1 ≤ j then u ^ r * z ^ (j + r) else 0)
        else 0 := by
    intro r
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
    · simp [g]
    · have hr1 : 1 ≤ r := hrpos
      rw [ite_eq_left hr1]
      let fAll : ℕ → ℂ := fun i => if r + 1 ≤ i then u ^ r * z ^ (i + r) else 0
      have hfAll_sum : Summable fAll :=
        Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz1).mul_left
          (‖z‖ ^ r)) fun i => by
          dsimp only [fAll]; split_ifs with hi
          · rw [norm_mul, norm_pow, norm_pow, pow_add, mul_comm (‖z‖ ^ i), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg u) hu))
              (by positivity)
          · rw [norm_zero]; positivity
      have hdiff_i : ∀ i : ℕ,
          g (i, r) =
            fAll i - if i = j then (if r + 1 ≤ j then u ^ r * z ^ (j + r) else 0) else 0 := by
        intro i; dsimp only [g, fAll]
        by_cases hij : i = j
        · subst hij; simp [hr1]
        · have hne : j ≠ i := Ne.symm hij
          simp [hr1, hij, hne]
      have hpoint_sum : Summable fun i : ℕ =>
          if i = j then (if r + 1 ≤ j then u ^ r * z ^ (j + r) else 0) else 0 :=
        summable_of_ne_finset_zero (s := {j}) fun i hi => by
          rw [Finset.mem_singleton] at hi; exact ite_eq_right hi
      simp_rw [hdiff_i]
      rw [hfAll_sum.tsum_sub hpoint_sum, tsum_ite_eq]
      congr 1
      have hzero : (∑ i ∈ Finset.range (r + 1), fAll i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; dsimp only [fAll]; exact ite_eq_right (by omega)
      have hshift : (∑' d : ℕ, fAll (d + (r + 1))) =
          ∑' d : ℕ, (u ^ r * z ^ (2 * r + 1)) * z ^ d := by
        congr 1; ext d; dsimp only [fAll]; rw [ite_eq_left (by omega)]
        rw [show d + (r + 1) + r = 2 * r + 1 + d by omega, pow_add]; ring
      rw [← hfAll_sum.sum_add_tsum_nat_add (r + 1), hzero, zero_add, hshift, tsum_mul_left,
        tsum_geometric_of_norm_lt_one hz1]
      rw [show 2 * r + 1 = 1 + 2 * r by omega, pow_add, pow_one, pow_mul, mul_pow]; ring
  change (∑' ir : ℕ × ℕ, g ir) = _
  rw [hswap]
  have hrow_eq : (∑' (r : ℕ) (i : ℕ), g (i, r)) =
      ∑' r : ℕ, if 1 ≤ r then (z / (1 - z)) * (z ^ 2 * u) ^ r -
        (if r + 1 ≤ j then u ^ r * z ^ (j + r) else 0) else 0 := by
    congr 1; ext r; exact hrow_r r
  rw [hrow_eq]
  have hz2u_lt : ‖z ^ 2 * u‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖u‖ ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = ‖z‖ ^ 2 := mul_one _
      _ < 1 := by nlinarith [norm_nonneg z]
  have hsum1 : Summable fun r' : ℕ => (z / (1 - z)) * (z ^ 2 * u) ^ (r' + 1) :=
    (summable_geometric_of_norm_lt_one hz2u_lt).mul_left _ |>.comp_injective (add_left_injective 1)
  have hsum2 : Summable fun r' : ℕ =>
      if r' + 1 + 1 ≤ j then u ^ (r' + 1) * z ^ (j + (r' + 1)) else 0 :=
    summable_of_ne_finset_zero (s := Finset.range j) fun r' hr' => by
      rw [Finset.mem_range] at hr'; exact ite_eq_right (by omega)
  have hsum_tot : Summable fun r : ℕ =>
      if 1 ≤ r then (z / (1 - z)) * (z ^ 2 * u) ^ r -
        (if r + 1 ≤ j then u ^ r * z ^ (j + r) else 0) else 0 :=
    (summable_nat_add_iff 1).mp ((hsum1.sub hsum2).congr fun r' =>
      (ite_eq_left (Nat.succ_pos r')).symm)
  rw [← hsum_tot.sum_add_tsum_nat_add 1, Finset.sum_range_one,
    ite_eq_right (by omega), zero_add]
  have hshift_tot :
      (∑' r' : ℕ, if 1 ≤ r' + 1 then (z / (1 - z)) * (z ^ 2 * u) ^ (r' + 1) -
          (if r' + 1 + 1 ≤ j then u ^ (r' + 1) * z ^ (j + (r' + 1)) else 0) else 0) =
        (∑' r' : ℕ, (z / (1 - z)) * (z ^ 2 * u) ^ (r' + 1)) -
          (∑' r' : ℕ, if r' + 1 + 1 ≤ j then u ^ (r' + 1) * z ^ (j + (r' + 1)) else 0) := by
    rw [← hsum1.tsum_sub hsum2]
    exact tsum_congr fun r' => ite_eq_left (Nat.succ_pos r')
  rw [hshift_tot]
  have hpart1 : (∑' r' : ℕ, (z / (1 - z)) * (z ^ 2 * u) ^ (r' + 1)) =
      z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u)) := by
    have hrew : (fun r' : ℕ => (z / (1 - z)) * (z ^ 2 * u) ^ (r' + 1)) =
        fun r' => ((z / (1 - z)) * (z ^ 2 * u)) * (z ^ 2 * u) ^ r' := by
      ext r'; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hz2u_lt]
    field_simp [h1z, h1z2u]
  have hpart2 :
      (∑' r' : ℕ, if r' + 1 + 1 ≤ j then u ^ (r' + 1) * z ^ (j + (r' + 1)) else 0) =
        (z * u / (1 - z * u)) * z ^ j - (1 / (1 - z * u)) * (z ^ 2 * u) ^ j := by
    rw [tsum_eq_sum (s := Finset.range (j - 1)) fun r' hr' => by
      rw [Finset.mem_range] at hr'; exact ite_eq_right (by omega)]
    have hfin : (∑ r' ∈ Finset.range (j - 1),
        if r' + 1 + 1 ≤ j then u ^ (r' + 1) * z ^ (j + (r' + 1)) else 0) =
        ∑ r ∈ Finset.Ico 1 j, z ^ (j + r) * u ^ r := by
      refine Finset.sum_bij (fun r' _ => r' + 1)
        (fun r' hr' => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr'; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun r hr => ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega),
          by rw [Finset.mem_Ico] at hr; omega⟩)
        (fun r' hr' => by
          rw [Finset.mem_range] at hr'; rw [ite_eq_left (by omega), mul_comm])
    rw [hfin, slice_sub_geom_eq h1zu hj]
    field_simp [h1zu]
  rw [hpart1, hpart2]; ring

/-- Adding-a-new-slice recurrence for `k ≥ 1`:
`a_{k+1}(z, u) = z^3 u / ((1 - z)(1 - z^2 u)) · a_k(z, 1) - z u / (1 - z u) · a_k(z, z) +
1 / (1 - z u) · a_k(z, z^2 u)` for `‖z‖ < 1 / 2` and `‖u‖ ≤ 1`. -/
theorem sliceGF_succ {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    sliceGF (k + 2) z u =
      (z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u))) * sliceGF (k + 1) z 1 -
        (z * u / (1 - z * u)) * sliceGF (k + 1) z z +
        (1 / (1 - z * u)) * sliceGF (k + 1) z (z ^ 2 * u) := by
  have hzz : ‖z‖ ≤ 1 := by linarith
  have hz2u : ‖z ^ 2 * u‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖u‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hzz) hu (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨hF_norm, hmj_sum⟩ := summable_sliceQuadTerm hz hu k
  have hF_sum : Summable (sliceQuadTerm k z u) := Summable.of_norm hF_norm
  rw [sliceGF_succ_eq_tsum hz hu k, hF_sum.tsum_prod]
  let c1 := z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u))
  let c2 := z * u / (1 - z * u)
  let c3 := 1 / (1 - z * u)
  let inner : ℕ → ℂ := fun j =>
    ∑' ir : ℕ × ℕ,
      if 1 ≤ ir.2 ∧ ir.2 + 1 ≤ ir.1 ∧ j ≠ ir.1 then u ^ ir.2 * z ^ (ir.1 + ir.2) else 0
  have houter : ∀ mj : ℕ × ℕ,
      (∑' ir : ℕ × ℕ, sliceQuadTerm k z u (mj, ir)) =
        ((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
          (if 1 ≤ mj.2 then inner mj.2 else 0) := by
    rintro ⟨m, j⟩
    dsimp only
    by_cases hj1 : 1 ≤ j
    · rw [ite_eq_left hj1]
      dsimp only [inner]; rw [← tsum_mul_left]; congr 1; ext ⟨i, r⟩
      dsimp only [sliceQuadTerm]
      by_cases h1 : 1 ≤ r ∧ r + 1 ≤ i ∧ j ≠ i
      · rw [ite_eq_left ⟨h1.1, h1.2.1, hj1, h1.2.2⟩, ite_eq_left h1]; ring
      · rw [ite_eq_right fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩, ite_eq_right h1]; ring
    · rw [ite_eq_right hj1, mul_zero]
      simp [sliceQuadTerm, hj1]
  simp_rw [houter]
  have hmj_c : ∀ w : ℂ, ‖w‖ ≤ 1 →
      Summable fun mj : ℕ × ℕ =>
        ((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
          (if 1 ≤ mj.2 then w ^ mj.2 else 0) := by
    intro w hw
    refine Summable.of_norm_bounded hmj_sum fun ⟨m, j⟩ => ?_
    dsimp only
    split_ifs with hj1
    · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg w) hw)
    · simp
  have hterm_split : ∀ mj : ℕ × ℕ,
      ((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
          (if 1 ≤ mj.2 then inner mj.2 else 0) =
        c1 * (((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
            (if 1 ≤ mj.2 then (1 : ℂ) ^ mj.2 else 0)) -
          c2 * (((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
            (if 1 ≤ mj.2 then z ^ mj.2 else 0)) +
          c3 * (((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
            (if 1 ≤ mj.2 then (z ^ 2 * u) ^ mj.2 else 0)) := by
    rintro ⟨m, j⟩
    dsimp only
    by_cases hj1 : 1 ≤ j
    · rw [ite_eq_left hj1, ite_eq_left hj1, ite_eq_left hj1, ite_eq_left hj1]
      dsimp only [inner]; rw [tsum_slice_inner_eq hz hu hj1]; ring
    · simp [hj1]
  simp_rw [hterm_split]
  have hs1 := (hmj_c 1 (by norm_num)).mul_left c1
  have hs2 := (hmj_c z hzz).mul_left c2
  have hs3 := (hmj_c (z ^ 2 * u) hz2u).mul_left c3
  rw [(hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hslice_eval : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∑' mj : ℕ × ℕ,
        ((arndtCarlitzSliceLastCount (k + 1) mj.1 mj.2 : ℂ) * z ^ mj.1) *
          (if 1 ≤ mj.2 then w ^ mj.2 else 0)) = sliceGF (k + 1) z w := by
    intro w hw
    rw [(hmj_c w hw).tsum_prod, sliceGF_def]
    congr 1; ext m
    rw [sliceRow_def, Finset.sum_mul, tsum_eq_sum (s := Finset.Icc 1 m) fun j hj => ?_]
    · refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [ite_eq_left (Finset.mem_Icc.mp hj).1]; ring
    · rw [Finset.mem_Icc] at hj
      dsimp only
      by_cases hj1 : 1 ≤ j
      · rw [ite_eq_left hj1,
          arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega)))]
        simp
      · simp [hj1]
  rw [hslice_eval 1 (by norm_num), hslice_eval z hzz, hslice_eval (z ^ 2 * u) hz2u]

private lemma summable_sliceGF_series {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    Summable fun k : ℕ => sliceGF (k + 1) z u :=
  (summable_slice_pair hz hu).prod

/-- Functional equation satisfied by the bivariate generating function `F(z, u)` for
`‖z‖ < 1 / 2` and `‖u‖ ≤ 1` (Section 2 of `arXiv:2312.05081v1`). -/
theorem evenBivGF_func_eq {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    evenBivGF z u =
      (z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u))) * (1 + evenBivGF z 1) -
        (z * u / (1 - z * u)) * evenBivGF z z +
        (1 / (1 - z * u)) * evenBivGF z (z ^ 2 * u) := by
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hz2u : ‖z ^ 2 * u‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖u‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hz1) hu (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hs_u := summable_sliceGF_series hz hu
  have hs_1 := (summable_sliceGF_series hz (u := 1) (by norm_num)).mul_left
    (z ^ 3 * u / ((1 - z) * (1 - z ^ 2 * u)))
  have hs_z := (summable_sliceGF_series hz hz1).mul_left (z * u / (1 - z * u))
  have hs_z2u := (summable_sliceGF_series hz hz2u).mul_left (1 / (1 - z * u))
  rw [evenBivGF_def, ← hs_u.sum_add_tsum_nat_add 1, Finset.sum_range_one, sliceGF_one hz hu]
  simp_rw [sliceGF_succ hz hu]
  rw [(hs_1.sub hs_z).tsum_add hs_z2u, hs_1.tsum_sub hs_z, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, ← evenBivGF_def, ← evenBivGF_def, ← evenBivGF_def]
  ring

/-- `m`-step iteration of `evenBivGF_func_eq` for `‖z‖ < 1 / 2` and `‖u‖ ≤ 1`. -/
theorem evenBivGF_iterate {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) (m : ℕ) :
    evenBivGF z u =
      ((1 / (1 - z)) * ∑ k ∈ Finset.range m, alphaTerm z u k) * (1 + evenBivGF z 1) +
        (∑ k ∈ Finset.range m, betaTerm z u k) * evenBivGF z z +
        (1 / ∏ l ∈ Finset.range m, (1 - z ^ (2 * l + 1) * u)) * evenBivGF z (z ^ (2 * m) * u) := by
  have hz1 : ‖z‖ ≤ 1 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hzm_le : ‖z ^ (2 * m) * u‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ ^ (2 * m) * ‖u‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hz1) hu (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hstep := evenBivGF_func_eq hz hzm_le
    have hp1 : z * (z ^ (2 * m) * u) = z ^ (2 * m + 1) * u := by
      rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one]; ring
    have hp2 : z ^ 2 * (z ^ (2 * m) * u) = z ^ (2 * m + 2) * u := by
      rw [show 2 * m + 2 = 2 + 2 * m by omega, pow_add]; ring
    have hp2' : z ^ (2 * m + 2) * u = z ^ (2 * (m + 1)) * u := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    have hp3 : z ^ 3 * (z ^ (2 * m) * u) = z ^ (2 * m + 3) * u := by
      rw [show 2 * m + 3 = 3 + 2 * m by omega, pow_add]; ring
    rw [hp1, hp2, hp3] at hstep
    rw [ih, hstep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ,
      alphaTerm_def, betaTerm_def, Finset.prod_range_succ]
    set P := ∏ l ∈ Finset.range m, (1 - z ^ (2 * l + 1) * u)
    have hterm_a :
        (1 / P) * (z ^ (2 * m + 3) * u / ((1 - z) * (1 - z ^ (2 * m + 2) * u))) =
          (1 / (1 - z)) * (z ^ (2 * m + 3) * u / ((1 - z ^ (2 * m + 2) * u) * P)) := by
      rw [one_div_mul_eq_div, div_div, one_div_mul_eq_div, div_div]
      congr 1; ring
    have hterm_b :
        (1 / P) * (z ^ (2 * m + 1) * u / (1 - z ^ (2 * m + 1) * u)) =
          z ^ (2 * m + 1) * u / (P * (1 - z ^ (2 * m + 1) * u)) := by
      rw [one_div_mul_eq_div, div_div, mul_comm (1 - z ^ (2 * m + 1) * u) P]
    have hterm_rem :
        (1 / P) * (1 / (1 - z ^ (2 * m + 1) * u)) =
          1 / (P * (1 - z ^ (2 * m + 1) * u)) := by
      rw [one_div_mul_one_div]
    rw [hp2']
    calc
      ((1 / (1 - z)) * ∑ x ∈ Finset.range m, alphaTerm z u x) * (1 + evenBivGF z 1) +
            (∑ x ∈ Finset.range m, betaTerm z u x) * evenBivGF z z +
          (1 / P) *
            (z ^ (2 * m + 3) * u / ((1 - z) * (1 - z ^ (2 * m + 2) * u)) * (1 + evenBivGF z 1) -
                z ^ (2 * m + 1) * u / (1 - z ^ (2 * m + 1) * u) * evenBivGF z z +
              1 / (1 - z ^ (2 * m + 1) * u) * evenBivGF z (z ^ (2 * (m + 1)) * u))
          = ((1 / (1 - z)) * ∑ x ∈ Finset.range m, alphaTerm z u x +
                (1 / P) * (z ^ (2 * m + 3) * u / ((1 - z) * (1 - z ^ (2 * m + 2) * u)))) *
              (1 + evenBivGF z 1) +
            (∑ x ∈ Finset.range m, betaTerm z u x -
                (1 / P) * (z ^ (2 * m + 1) * u / (1 - z ^ (2 * m + 1) * u))) * evenBivGF z z +
            ((1 / P) * (1 / (1 - z ^ (2 * m + 1) * u))) * evenBivGF z (z ^ (2 * (m + 1)) * u) := by
              ring
      _ = ((1 / (1 - z)) *
              (∑ x ∈ Finset.range m, alphaTerm z u x +
                z ^ (2 * m + 3) * u / ((1 - z ^ (2 * m + 2) * u) * P))) *
            (1 + evenBivGF z 1) +
          (∑ x ∈ Finset.range m, betaTerm z u x +
              -(z ^ (2 * m + 1) * u / (P * (1 - z ^ (2 * m + 1) * u)))) * evenBivGF z z +
          (1 / (P * (1 - z ^ (2 * m + 1) * u))) * evenBivGF z (z ^ (2 * (m + 1)) * u) := by
            rw [hterm_a, hterm_b, hterm_rem]
            ring

/-- Infinite-iteration representation `F(z, u) = α(z, u)(1 + F(z, 1)) + β(z, u)F(z, z)` for
`‖z‖ < 1 / 2` and `‖u‖ ≤ 1` (Section 2 of `arXiv:2312.05081v1`). -/
theorem evenBivGF_eq_alpha_beta {z u : ℂ} (hz : ‖z‖ < 1 / 2) (hu : ‖u‖ ≤ 1) :
    evenBivGF z u = alphaC z u * (1 + evenBivGF z 1) + betaC z u * evenBivGF z z := by
  have h1 : Tendsto (fun m : ℕ =>
      ((1 / (1 - z)) * ∑ k ∈ Finset.range m, alphaTerm z u k) * (1 + evenBivGF z 1))
      atTop (𝓝 (alphaC z u * (1 + evenBivGF z 1))) :=
    (((summable_alphaTerm hz.le hu).hasSum.tendsto_sum_nat.const_mul (1 / (1 - z))).mul_const _)
  have h2 : Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, betaTerm z u k) * evenBivGF z z)
      atTop (𝓝 (betaC z u * evenBivGF z z)) :=
    (summable_betaTerm hz.le hu).hasSum.tendsto_sum_nat.mul_const _
  have h3 : Tendsto (fun m : ℕ =>
      (1 / ∏ l ∈ Finset.range m, (1 - z ^ (2 * l + 1) * u)) * evenBivGF z (z ^ (2 * m) * u))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun m : ℕ => (12 / 5 : ℝ) * ‖evenBivGF z (z ^ (2 * m) * u)‖)
        atTop (𝓝 0) := by
      simpa using
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_evenBivGF_pow_mul hz hu)).const_mul (12 / 5)
    refine squeeze_zero_norm (fun m => ?_) hlim
    rw [norm_mul, one_div, norm_inv]
    have hprod := prod_one_sub_ge_five_twelfths hz.le hu m
    have hinv : (‖∏ l ∈ Finset.range m, (1 - z ^ (2 * l + 1) * u)‖)⁻¹ ≤ 12 / 5 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have htot := (h1.add h2).add h3
  rw [add_zero] at htot
  have hconst : Tendsto (fun _ : ℕ => evenBivGF z u) atTop
      (𝓝 (alphaC z u * (1 + evenBivGF z 1) + betaC z u * evenBivGF z z)) :=
    htot.congr fun m => (evenBivGF_iterate hz hu m).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end Papers.arxiv_2312_05081
