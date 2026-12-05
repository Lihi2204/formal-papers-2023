module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio Arizmendi, Daniel Perales, "A
   Berry-Essen Type Theorem for Finite Free Convolution", arXiv:2310.15485,
   https://arxiv.org/abs/2310.15485, DOI: https://doi.org/10.1007/978-3-030-57513-7_3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15485.FiniteFreeCumulants

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berry--Esseen Upper Bound for Finite Free Additive Convolution

This module proves the main Berry--Esseen convergence rate theorem of Octavio Arizmendi and Daniel
Perales, *A Berry-Esseen Type Theorem for Finite Free Convolution* (`arXiv:2310.15485`), Theorem 1.1
and Proposition 3.3, together with the faster $O(1/n)$ rate when $m_3(p) = 0$ (Remark 3.7):

1. **Partition block-size bounds and cumulant product decay (`\eqref{mainbound}`)**: for any
   standardized monic real-rooted degree-$d$ polynomial $p$ ($\kappa_1(p) = 0$, $\kappa_2(p) = 1$)
   and $q_n = D_{1/\sqrt{n}}(p^{\boxplus_d n})$, every set partition $\pi \in \mathcal{P}(j)$
   ($1 \le j \le d$) containing a block of size $\ge 3$ satisfies $|\kappa_\pi(q_n)| \le c_d^d
   n^{-1/2}$ (since partitions with a singleton vanish via $\kappa_1(q_n) = 0$, while partitions
   with all blocks of size $\ge 2$ and at least one of size $\ge 3$ satisfy $j \ge 2|\pi| + 1$).
   When additionally $m_3(p) = 0$, $\kappa_3(q_n) = 0$ upgrades the bound to $c_d^d n^{-1}$.
2. **Signed-coefficient proximity**: via the coefficient--cumulant formula, $|a_j^{q_n} -
   a_j^{h_d}| \le c_d^d K_1(d) / \sqrt{n}$ for all $1 \le j \le d$ (and $\le c_d^d K_1(d) / n$
   when $m_3(p) = 0$).
3. **Berry--Esseen upper bound (`berryEsseen_upper_bound`)**: applying Rouché real-root
   perturbation around the $d$ simple real roots of $h_d = D_{1/\sqrt{d}} H_d$ for large $n$ and
   the universal Lévy diameter bound $L(q_n, h_d) \le 1$ for small $n$ yields an explicit
   constant $C_d > 0$ depending only on $d$ such that
   $$L\bigl(D_{1/\sqrt{n}}(p^{\boxplus_d n}), D_{1/\sqrt{d}}(H_d)\bigr) < \frac{C_d}{\sqrt{n}}$$
   for all $n \ge 1$, improving to $< C'_d / n$ when $m_3(p) = 0$.

## Main declarations

* `Papers.arxiv_2310_15485.abs_prodCard_finiteFreeCumulant_le_inv_sqrt`: cumulant product bound
  $|\kappa_\pi(q_n)| \le c_d^d / \sqrt{n}$ on $\mathcal{P}(j) \setminus \mathcal{P}_{12}(j)$.
* `Papers.arxiv_2310_15485.abs_signedCoeff_sub_rescaledHermitePoly_le`: uniform signed-coefficient
  bound $|a_j^{q_n} - a_j^{h_d}| \le c_d^d K_1(d) / \sqrt{n}$.
* `Papers.arxiv_2310_15485.berryEsseenConst` and
  `Papers.arxiv_2310_15485.berryEsseen_upper_bound`: Theorem 1.1 / Proposition 3.3.
* `Papers.arxiv_2310_15485.berryEsseenFastConst` and
  `Papers.arxiv_2310_15485.berryEsseen_upper_bound_of_rootMoment_three_eq_zero`: Remark 3.7.

## Source correspondence

In `Berry_Esseen_Finite_Freeness.tex` (`arXiv:2310.15485`):

* Section 3, Eq. `\eqref{mainbound}` (L242--247): `abs_prodCard_finiteFreeCumulant_le_inv_sqrt`.
* Section 3, L248--251: `coeffErrorFactor`, `abs_signedCoeff_sub_rescaledHermitePoly_le`.
* Section 1, Theorem 1.1 (L86--89) & Section 3, Proposition 3.3 (L229--265):
  `berryEsseenConst`, `berryEsseen_upper_bound`, `berryEsseen_upper_bound_of_moments`.
* Section 3, Remark 3.7 (L301--304): `berryEsseenFastConst`,
  `berryEsseen_upper_bound_of_rootMoment_three_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1.1 ($m_2 = 1$ vs. $\kappa_2 = 1$, i.e.
$m_2 = (d - 1)/d$, matching Proposition 3.3).
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_15485

/-! ### 1. Partition block-size inequalities and cumulant product decay -/

private lemma two_mul_card_parts_add_le_of_exists_ge {j m : ℕ}
    (π : Finpartition (univ : Finset (Fin j)))
    (hge2 : ∀ B ∈ π.parts, 2 ≤ #B)
    {B₀ : Finset (Fin j)} (hB₀ : B₀ ∈ π.parts) (hm : m ≤ #B₀) :
    m + 2 * (#π.parts - 1) ≤ j := by
  have hsum : ∑ B ∈ π.parts, #B = j := by
    simpa [card_univ, Fintype.card_fin] using π.sum_card_parts
  have hsplit := Finset.add_sum_erase π.parts (fun B ↦ #B) hB₀
  have herase : 2 * (#π.parts - 1) ≤ ∑ B ∈ π.parts.erase B₀, #B := by
    calc
      2 * (#π.parts - 1) = ∑ _B ∈ π.parts.erase B₀, 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hB₀, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ π.parts.erase B₀, #B :=
        Finset.sum_le_sum fun B hB ↦ hge2 B (Finset.mem_of_mem_erase hB)
  omega

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (e : ι → ℝ) :
    ∏ i ∈ s, x ^ (e i) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma prodCard_cumulant_decay_of_exponent_bound {d j n : ℕ} (hd2 : 2 ≤ d) (hjd : j ≤ d)
    (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (π : Finpartition (univ : Finset (Fin j)))
    {α : ℝ} (hexp : (#π.parts : ℝ) - (j : ℝ) / 2 ≤ α) :
    |π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n))| ≤
      (uniformCumulantBound d) ^ d * (n : ℝ) ^ α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hc_ge_one : 1 ≤ uniformCumulantBound d := one_le_uniformCumulantBound d
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  rw [Finpartition.prodCard_def, abs_prod]
  have hterm : ∀ B ∈ π.parts,
      |finiteFreeCumulant d (standardizedConvolution d p n) (#B)| ≤
        (n : ℝ) ^ (1 - (#B : ℝ) / 2) * uniformCumulantBound d := by
    intro B hB
    have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
    have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
    rw [abs_finiteFreeCumulant_standardizedConvolution hp hd hn hB1 hBd]
    exact mul_le_mul_of_nonneg_left
      (abs_finiteFreeCumulant_lt_uniformCumulantBound hd2 hp hd hcard hk1 hk2 hB1 hBd).le
      (by positivity)
  have hprod_le :
      ∏ B ∈ π.parts, |finiteFreeCumulant d (standardizedConvolution d p n) (#B)| ≤
        ∏ B ∈ π.parts, ((n : ℝ) ^ (1 - (#B : ℝ) / 2) * uniformCumulantBound d) := by
    revert hterm
    refine Finset.induction_on π.parts (fun _ ↦ by simp) fun B S hBS ih hterm ↦ ?_
    simp only [Finset.prod_insert hBS]
    exact mul_le_mul (hterm B (Finset.mem_insert_self B S))
      (ih fun B' hB' ↦ hterm B' (Finset.mem_insert_of_mem hB'))
      (Finset.prod_nonneg fun B' _ ↦ abs_nonneg _) (by positivity)
  rw [Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum π.parts hn_pos, Finset.prod_const] at hprod_le
  have hsum_exp : ∑ B ∈ π.parts, (1 - (#B : ℝ) / 2) = (#π.parts : ℝ) - (j : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hcard_sum : ∑ B ∈ π.parts, (#B : ℝ) = (j : ℝ) := by
      have h := π.sum_card_parts
      simp only [card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    rw [hcard_sum]
  have hparts_le_j : #π.parts ≤ j := by
    have h1 : #π.parts ≤ ∑ B ∈ π.parts, #B := by
      calc
        #π.parts = ∑ _B ∈ π.parts, 1 := by simp
        _ ≤ ∑ B ∈ π.parts, #B :=
          Finset.sum_le_sum fun B hB ↦ (π.nonempty_of_mem_parts hB).card_pos
    have h2 := π.sum_card_parts
    simp only [card_univ, Fintype.card_fin] at h2
    omega
  have hc_pow : uniformCumulantBound d ^ (#π.parts) ≤ uniformCumulantBound d ^ d :=
    pow_le_pow_right₀ hc_ge_one (hparts_le_j.trans hjd)
  have hn_rpow : (n : ℝ) ^ (∑ B ∈ π.parts, (1 - (#B : ℝ) / 2)) ≤ (n : ℝ) ^ α := by
    rw [hsum_exp]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp
  calc
    ∏ B ∈ π.parts, |finiteFreeCumulant d (standardizedConvolution d p n) (#B)|
      ≤ (n : ℝ) ^ (∑ B ∈ π.parts, (1 - (#B : ℝ) / 2)) * uniformCumulantBound d ^ (#π.parts) :=
        hprod_le
    _ ≤ (n : ℝ) ^ α * uniformCumulantBound d ^ d :=
        mul_le_mul hn_rpow hc_pow (by positivity) (by positivity)
    _ = uniformCumulantBound d ^ d * (n : ℝ) ^ α := mul_comm _ _

/-- **Equation `\eqref{mainbound}`**: for `2 ≤ d`, `1 ≤ j ≤ d`, `1 ≤ n`, and any partition
`π` of `Fin j` having at least one block of size `≥ 3`, the cumulant product
`π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n))` satisfies
`|κ_π(q_n)| ≤ (uniformCumulantBound d) ^ d / √n`. -/
theorem abs_prodCard_finiteFreeCumulant_le_inv_sqrt {d j n : ℕ} (hd2 : 2 ≤ d) (hjd : j ≤ d)
    (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (π : Finpartition (univ : Finset (Fin j)))
    (hblock3 : ∃ B ∈ π.parts, 3 ≤ #B) :
    |π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n))| ≤
      (uniformCumulantBound d) ^ d / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  by_cases h1 : ∃ B ∈ π.parts, #B = 1
  · obtain ⟨B, hB, hB1⟩ := h1
    have hzero : finiteFreeCumulant d (standardizedConvolution d p n) (#B) = 0 := by
      rw [hB1]
      exact (finiteFreeCumulant_standardizedConvolution_one_two hd2 hp hd hk1 hk2 hn).1
    rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB hzero, abs_zero]
    positivity
  · push Not at h1
    have hge2 : ∀ B ∈ π.parts, 2 ≤ #B := fun B hB ↦ by
      have hpos := (π.nonempty_of_mem_parts hB).card_pos
      have hne1 := h1 B hB
      omega
    obtain ⟨B₀, hB₀, hB₀3⟩ := hblock3
    have hcard_j := two_mul_card_parts_add_le_of_exists_ge π hge2 hB₀ hB₀3
    have hparts1 : 1 ≤ #π.parts := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    have hexp : (#π.parts : ℝ) - (j : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
      have hcast : (3 : ℝ) + 2 * ((#π.parts : ℝ) - 1) ≤ (j : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard_j
        push_cast [Nat.cast_sub hparts1] at this
        linarith
      linarith
    have hdecay := prodCard_cumulant_decay_of_exponent_bound hd2 hjd hn hp hd hcard hk1 hk2 π hexp
    have hrpow_sqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, inv_eq_one_div]
    rw [hrpow_sqrt, ← mul_div_assoc, mul_one] at hdecay
    exact hdecay

/-- **Remark 3.7 cumulant product bound**: when additionally `p.rootMoment 3 = 0`, for any
partition `π` of `Fin j` (`1 ≤ j ≤ d`) having a block of size `≥ 4`,
`|κ_π(q_n)| ≤ (uniformCumulantBound d) ^ d / n`. -/
theorem abs_prodCard_finiteFreeCumulant_le_inv_of_rootMoment_three_eq_zero {d j n : ℕ}
    (hd2 : 2 ≤ d) (hjd : j ≤ d) (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (hk1 : finiteFreeCumulant d p 1 = 0)
    (hk2 : finiteFreeCumulant d p 2 = 1) (hm3 : p.rootMoment 3 = 0)
    (π : Finpartition (univ : Finset (Fin j)))
    (hblock4 : ∃ B ∈ π.parts, 4 ≤ #B) :
    |π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n))| ≤
      (uniformCumulantBound d) ^ d / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  by_cases h13 : ∃ B ∈ π.parts, #B = 1 ∨ #B = 3
  · obtain ⟨B, hB, hB1 | hB3⟩ := h13
    · have hzero : finiteFreeCumulant d (standardizedConvolution d p n) (#B) = 0 := by
        rw [hB1]
        exact (finiteFreeCumulant_standardizedConvolution_one_two hd2 hp hd hk1 hk2 hn).1
      rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB hzero, abs_zero]
      positivity
    · have hd3 : 3 ≤ d := by
        have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
        omega
      have hk3p : finiteFreeCumulant d p 3 = 0 := by
        rw [finiteFreeCumulant_three_eq_rootMoment hd3 hp hd hcard,
          rootMoment_one_eq_finiteFreeCumulant (by omega) hp hd hcard, hk1, hm3]
        ring
      have hzero : finiteFreeCumulant d (standardizedConvolution d p n) (#B) = 0 := by
        rw [hB3, finiteFreeCumulant_standardizedConvolution hp hd n (by omega) hd3, hk3p, mul_zero,
          mul_zero]
      rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB hzero, abs_zero]
      positivity
  · push Not at h13
    have hge2 : ∀ B ∈ π.parts, 2 ≤ #B := fun B hB ↦ by
      have hpos := (π.nonempty_of_mem_parts hB).card_pos
      have hne1 := (h13 B hB).1
      omega
    obtain ⟨B₀, hB₀, hB₀4⟩ := hblock4
    have hcard_j := two_mul_card_parts_add_le_of_exists_ge π hge2 hB₀ hB₀4
    have hparts1 : 1 ≤ #π.parts := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    have hexp : (#π.parts : ℝ) - (j : ℝ) / 2 ≤ -(1 : ℝ) := by
      have hcast : (4 : ℝ) + 2 * ((#π.parts : ℝ) - 1) ≤ (j : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard_j
        push_cast [Nat.cast_sub hparts1] at this
        linarith
      linarith
    have hdecay := prodCard_cumulant_decay_of_exponent_bound hd2 hjd hn hp hd hcard hk1 hk2 π hexp
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hdecay
    exact hdecay

/-! ### 2. Signed-coefficient difference bounds -/

/-- When every block of `π : Finpartition (univ : Finset (Fin j))` (`j ≤ d`) has size at most `2`,
`κ_π(q_n) = κ_π(h_d)` for standardized `p` (`κ_1(p) = 0`, `κ_2(p) = 1`, `2 ≤ d`, `1 ≤ n`). -/
private lemma prodCard_standardizedConvolution_eq_rescaledHermitePoly_of_le_two
    {d j n : ℕ} (hd2 : 2 ≤ d) (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (π : Finpartition (univ : Finset (Fin j)))
    (hle2 : ∀ B ∈ π.parts, #B ≤ 2) :
    π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) =
      π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) := by
  refine Finpartition.prodCard_congr π fun B hB ↦ ?_
  have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
  have hB2 : #B ≤ 2 := hle2 B hB
  obtain ⟨hk1q, hk2q⟩ := finiteFreeCumulant_standardizedConvolution_one_two hd2 hp hd hk1 hk2 hn
  interval_cases #B
  · rw [hk1q, finiteFreeCumulant_rescaledHermitePoly_one (by omega)]
  · rw [hk2q, finiteFreeCumulant_rescaledHermitePoly_two hd2]

/-- When `p.rootMoment 3 = 0` and every block of `π` (`j ≤ d`) has size at most `3`,
`κ_π(q_n) = κ_π(h_d)` as well. -/
private lemma prodCard_standardizedConvolution_eq_rescaledHermitePoly_of_le_three
    {d j n : ℕ} (hd2 : 2 ≤ d) (hjd : j ≤ d) (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (hm3 : p.rootMoment 3 = 0)
    (π : Finpartition (univ : Finset (Fin j)))
    (hle3 : ∀ B ∈ π.parts, #B ≤ 3) :
    π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) =
      π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) := by
  refine Finpartition.prodCard_congr π fun B hB ↦ ?_
  have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
  have hB3 : #B ≤ 3 := hle3 B hB
  have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
  obtain ⟨hk1q, hk2q⟩ := finiteFreeCumulant_standardizedConvolution_one_two hd2 hp hd hk1 hk2 hn
  have hB_cases : #B = 1 ∨ #B = 2 ∨ #B = 3 := by omega
  rcases hB_cases with h1 | h2 | h3
  · rw [h1, hk1q, finiteFreeCumulant_rescaledHermitePoly_one (by omega)]
  · rw [h2, hk2q, finiteFreeCumulant_rescaledHermitePoly_two hd2]
  · have hd3 : 3 ≤ d := by omega
    have hk3p : finiteFreeCumulant d p 3 = 0 := by
      rw [finiteFreeCumulant_three_eq_rootMoment hd3 hp hd hcard,
        rootMoment_one_eq_finiteFreeCumulant (by omega) hp hd hcard, hk1, hm3]
      ring
    rw [h3, finiteFreeCumulant_standardizedConvolution hp hd n (by omega) hd3, hk3p, mul_zero,
      mul_zero, finiteFreeCumulant_rescaledHermitePoly_of_three_le le_rfl hd3]

/-- Degree-dependent partition combinatorial factor `K_1(d) > 0` bounding the coefficient--cumulant
weights across all `0 ≤ j ≤ d`. -/
def coeffErrorFactor (d : ℕ) : ℝ :=
  ((Finset.Icc 0 d).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩ fun j ↦
    ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
      ∑ π : Finpartition (univ : Finset (Fin j)),
        (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) + 1

/-- Definitional unfolding of `coeffErrorFactor`. -/
theorem coeffErrorFactor_def (d : ℕ) :
    coeffErrorFactor d =
      ((Finset.Icc 0 d).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩ fun j ↦
        ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) + 1 := rfl

/-- `coeffErrorFactor d > 0` for every `d : ℕ`. -/
theorem coeffErrorFactor_pos (d : ℕ) : 0 < coeffErrorFactor d := by
  rw [coeffErrorFactor_def]
  have hnonneg :
      0 ≤ ((Finset.Icc 0 d).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩ fun j ↦
        ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) := by
    refine le_trans ?_ (Finset.le_sup' (fun j ↦
      ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
        ∑ π : Finpartition (univ : Finset (Fin j)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|)
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩))
    positivity
  linarith

/-- **Signed-coefficient proximity bound**: for `2 ≤ d`, `1 ≤ j ≤ d`, and `1 ≤ n`,
`|a_j^{q_n} - a_j^{h_d}| ≤ (uniformCumulantBound d) ^ d * coeffErrorFactor d / √n`. -/
theorem abs_signedCoeff_sub_rescaledHermitePoly_le {d j n : ℕ} (hd2 : 2 ≤ d)
    (hjd : j ≤ d) (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (hk1 : finiteFreeCumulant d p 1 = 0)
    (hk2 : finiteFreeCumulant d p 2 = 1) :
    |signedCoeff d (standardizedConvolution d p n) j -
        signedCoeff d (rescaledHermitePoly d) j| ≤
      (uniformCumulantBound d) ^ d * coeffErrorFactor d / Real.sqrt (n : ℝ) := by
  classical
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  have hk_pos : 0 < coeffErrorFactor d := coeffErrorFactor_pos d
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hdesc_pos : 0 < d.descFactorial j := Nat.descFactorial_pos.mpr hjd
  rw [signedCoeff_eq_sum_finpartition_cumulant (monic_standardizedConvolution hp hd n)
      (natDegree_standardizedConvolution hp hd n) hjd,
    signedCoeff_eq_sum_finpartition_cumulant (monic_rescaledHermitePoly d)
      (natDegree_rescaledHermitePoly d) hjd,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity :
      0 < (d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ)))]
  have hsum :
      |∑ π : Finpartition (univ : Finset (Fin j)),
          ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) -
            (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))| ≤
        (∑ π : Finpartition (univ : Finset (Fin j)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
          ((uniformCumulantBound d) ^ d / Real.sqrt (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ ↦ ?_)
    by_cases hblock3 : ∃ B ∈ π.parts, 3 ≤ #B
    · have hher : π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) = 0 := by
        obtain ⟨B, hB, hB3⟩ := hblock3
        have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
        rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB
          (finiteFreeCumulant_rescaledHermitePoly_of_three_le hB3 hBd)]
      rw [hher, mul_zero, sub_zero, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < d)]
      exact mul_le_mul_of_nonneg_left
        (abs_prodCard_finiteFreeCumulant_le_inv_sqrt hd2 hjd hn hp hd hcard hk1 hk2 π hblock3)
        (by positivity)
    · push Not at hblock3
      have hle2 : ∀ B ∈ π.parts, #B ≤ 2 := fun B hB ↦ by have := hblock3 B hB; omega
      rw [prodCard_standardizedConvolution_eq_rescaledHermitePoly_of_le_two hd2 hn hp hd hk1
        hk2 π hle2, sub_self, abs_zero]
      positivity
  have hsup :
      ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
        ∑ π : Finpartition (univ : Finset (Fin j)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π| ≤
        coeffErrorFactor d := by
    rw [coeffErrorFactor_def d]
    have hle := Finset.le_sup' (fun k ↦ ((d.descFactorial k : ℝ) / ((d : ℝ) ^ k * (k ! : ℝ))) *
      ∑ π : Finpartition (univ : Finset (Fin k)),
        (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjd⟩)
    linarith
  calc
    ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
        |∑ π : Finpartition (univ : Finset (Fin j)),
          ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) -
            (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))|
      ≤ ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ((∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
            ((uniformCumulantBound d) ^ d / Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
          ((uniformCumulantBound d) ^ d / Real.sqrt (n : ℝ)) := by ring
    _ ≤ coeffErrorFactor d * ((uniformCumulantBound d) ^ d / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = (uniformCumulantBound d) ^ d * coeffErrorFactor d / Real.sqrt (n : ℝ) := by ring

/-- **Remark 3.7 signed-coefficient bound**: when additionally `p.rootMoment 3 = 0`,
`|a_j^{q_n} - a_j^{h_d}| ≤ (uniformCumulantBound d) ^ d * coeffErrorFactor d / n`. -/
theorem abs_signedCoeff_sub_rescaledHermitePoly_le_of_rootMoment_three_eq_zero {d j n : ℕ}
    (hd2 : 2 ≤ d) (hjd : j ≤ d) (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) (hk1 : finiteFreeCumulant d p 1 = 0)
    (hk2 : finiteFreeCumulant d p 2 = 1) (hm3 : p.rootMoment 3 = 0) :
    |signedCoeff d (standardizedConvolution d p n) j -
        signedCoeff d (rescaledHermitePoly d) j| ≤
      (uniformCumulantBound d) ^ d * coeffErrorFactor d / (n : ℝ) := by
  classical
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  have hk_pos : 0 < coeffErrorFactor d := coeffErrorFactor_pos d
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdesc_pos : 0 < d.descFactorial j := Nat.descFactorial_pos.mpr hjd
  rw [signedCoeff_eq_sum_finpartition_cumulant (monic_standardizedConvolution hp hd n)
      (natDegree_standardizedConvolution hp hd n) hjd,
    signedCoeff_eq_sum_finpartition_cumulant (monic_rescaledHermitePoly d)
      (natDegree_rescaledHermitePoly d) hjd,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity :
      0 < (d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ)))]
  have hsum :
      |∑ π : Finpartition (univ : Finset (Fin j)),
          ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) -
            (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))| ≤
        (∑ π : Finpartition (univ : Finset (Fin j)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
          ((uniformCumulantBound d) ^ d / (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ ↦ ?_)
    by_cases hblock4 : ∃ B ∈ π.parts, 4 ≤ #B
    · have hher : π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) = 0 := by
        obtain ⟨B, hB, hB4⟩ := hblock4
        have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
        rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB
          (finiteFreeCumulant_rescaledHermitePoly_of_three_le (by omega) hBd)]
      rw [hher, mul_zero, sub_zero, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < d)]
      exact mul_le_mul_of_nonneg_left
        (abs_prodCard_finiteFreeCumulant_le_inv_of_rootMoment_three_eq_zero hd2 hjd hn hp hd hcard
          hk1 hk2 hm3 π hblock4)
        (by positivity)
    · push Not at hblock4
      have hle3 : ∀ B ∈ π.parts, #B ≤ 3 := fun B hB ↦ by have := hblock4 B hB; omega
      rw [prodCard_standardizedConvolution_eq_rescaledHermitePoly_of_le_three hd2 hjd hn hp hd hcard
        hk1 hk2 hm3 π hle3, sub_self, abs_zero]
      positivity
  have hsup :
      ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
        ∑ π : Finpartition (univ : Finset (Fin j)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π| ≤
        coeffErrorFactor d := by
    rw [coeffErrorFactor_def d]
    have hle := Finset.le_sup' (fun k ↦ ((d.descFactorial k : ℝ) / ((d : ℝ) ^ k * (k ! : ℝ))) *
      ∑ π : Finpartition (univ : Finset (Fin k)),
        (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjd⟩)
    linarith
  calc
    ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
        |∑ π : Finpartition (univ : Finset (Fin j)),
          ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (standardizedConvolution d p n)) -
            (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
              π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))|
      ≤ ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ((∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
            ((uniformCumulantBound d) ^ d / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
          ((uniformCumulantBound d) ^ d / (n : ℝ)) := by ring
    _ ≤ coeffErrorFactor d * ((uniformCumulantBound d) ^ d / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsup (div_nonneg (pow_nonneg hc_pos.le d) hn_pos.le)
    _ = (uniformCumulantBound d) ^ d * coeffErrorFactor d / (n : ℝ) := by ring

/-! ### 3. Main Berry--Esseen theorem (Theorem 1.1 / Proposition 3.3) and Remark 3.7 -/

/-- Auxiliary Rouché perturbation scale constant `A_d > 0` for degree `d`. -/
def roucheScaleConst (d : ℕ) : ℝ :=
  ((uniformCumulantBound d) ^ d * coeffErrorFactor d *
      ∑ j ∈ Finset.Icc 1 d, (2 + |hermiteRootGap d|) ^ (d - j)) /
    |hermiteRootGap d| ^ (d - 1) + 1

/-- Definitional unfolding of `roucheScaleConst`. -/
theorem roucheScaleConst_def (d : ℕ) :
    roucheScaleConst d =
      ((uniformCumulantBound d) ^ d * coeffErrorFactor d *
          ∑ j ∈ Finset.Icc 1 d, (2 + |hermiteRootGap d|) ^ (d - j)) /
        |hermiteRootGap d| ^ (d - 1) + 1 := rfl

/-- `roucheScaleConst d > 0` for every `d : ℕ`. -/
theorem roucheScaleConst_pos (d : ℕ) : 0 < roucheScaleConst d := by
  rw [roucheScaleConst_def]
  have hc := uniformCumulantBound_pos d
  have hk := coeffErrorFactor_pos d
  have hnum : 0 ≤ (uniformCumulantBound d) ^ d * coeffErrorFactor d *
      ∑ j ∈ Finset.Icc 1 d, (2 + |hermiteRootGap d|) ^ (d - j) :=
    mul_nonneg (mul_nonneg (pow_nonneg hc.le d) hk.le) (by positivity)
  exact add_pos_of_nonneg_of_pos (div_nonneg hnum (by positivity)) zero_lt_one

/-- Explicit Berry--Esseen constant `C_d > 0` depending only on the degree `d`. -/
def berryEsseenConst (d : ℕ) : ℝ :=
  roucheScaleConst d + roucheScaleConst d / |hermiteRootGap d| + 1

/-- Definitional unfolding of `berryEsseenConst`. -/
theorem berryEsseenConst_def (d : ℕ) :
    berryEsseenConst d =
      roucheScaleConst d + roucheScaleConst d / |hermiteRootGap d| + 1 := rfl

/-- `berryEsseenConst d > 0` for every `d : ℕ`. -/
theorem berryEsseenConst_pos (d : ℕ) : 0 < berryEsseenConst d := by
  rw [berryEsseenConst_def]
  have ha := roucheScaleConst_pos d
  positivity

private lemma polyLevyDist_lt_of_signedCoeff_sub_le_div_scale {d : ℕ} (hd2 : 2 ≤ d)
    {q : ℝ[X]} (hq_monic : q.Monic) (hq_deg : q.natDegree = d)
    {s : ℝ} (hs_pos : 0 < s)
    (hcoeff : ∀ j, 1 ≤ j → j ≤ d →
      |signedCoeff d q j - signedCoeff d (rescaledHermitePoly d) j| ≤
        (uniformCumulantBound d) ^ d * coeffErrorFactor d / s) :
    polyLevyDist q (rescaledHermitePoly d) < berryEsseenConst d / s := by
  have hgap_pos : 0 < hermiteRootGap d := hermiteRootGap_pos hd2
  have hgap_abs : |hermiteRootGap d| = hermiteRootGap d := abs_of_pos hgap_pos
  have ha_pos : 0 < roucheScaleConst d := roucheScaleConst_pos d
  have hc_pos : 0 < uniformCumulantBound d := uniformCumulantBound_pos d
  have hk_pos : 0 < coeffErrorFactor d := coeffErrorFactor_pos d
  set ε : ℝ := roucheScaleConst d / s
  have hε_pos : 0 < ε := div_pos ha_pos hs_pos
  have hε_lt : ε < berryEsseenConst d / s := by
    dsimp only [ε]
    rw [div_lt_div_iff_of_pos_right hs_pos, berryEsseenConst_def]
    have : 0 ≤ roucheScaleConst d / |hermiteRootGap d| := by positivity
    linarith
  by_cases hεδ : ε < hermiteRootGap d
  · set B : ℝ := (uniformCumulantBound d) ^ d * coeffErrorFactor d / s
    have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
    have hbound :
        B * ∑ j ∈ Finset.Icc 1 d, (2 + hermiteRootGap d) ^ (d - j) <
          ε * (hermiteRootGap d) ^ (d - 1) := by
      have hgap_pow_pos : 0 < (hermiteRootGap d) ^ (d - 1) := by positivity
      have hnum :
          (uniformCumulantBound d) ^ d * coeffErrorFactor d *
            ∑ j ∈ Finset.Icc 1 d, (2 + hermiteRootGap d) ^ (d - j) <
            roucheScaleConst d * (hermiteRootGap d) ^ (d - 1) := by
        rw [roucheScaleConst_def, hgap_abs, add_mul, one_mul, div_mul_cancel₀ _ hgap_pow_pos.ne']
        linarith
      dsimp only [B, ε]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hs_pos]
      exact hnum
    have hz_mono : StrictMono (fun i : Fin d ↦ hermiteRoot d i / Real.sqrt (d : ℝ)) :=
      fun _ _ hij ↦ div_lt_div_of_pos_right (strictMono_hermiteRoot d hij)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hbound' :
        B * ∑ j ∈ Finset.Icc 1 d, (2 + ε) ^ (d - j) < ε * (hermiteRootGap d) ^ (d - 1) := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        hB_nonneg) hbound
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    obtain ⟨_, _, _, _, hlevy⟩ :=
      PaperLib.Polynomial.splits_and_nodup_and_polyLevyDist_lt_of_signedCoeff_sub_le
        (by omega : 1 ≤ d) (monic_rescaledHermitePoly d) (natDegree_rescaledHermitePoly d)
        hq_monic hq_deg hz_mono (roots_rescaledHermitePoly d) hgap_pos
        (fun _ _ hij ↦ two_mul_hermiteRootGap_le_abs_sub hd2 hij)
        hε_pos hεδ.le hB_nonneg hcoeff
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity)
            (by linarith [abs_hermiteRoot_div_sqrt_lt_two (by omega : 1 ≤ d) i]) _)
          hB_nonneg) hbound')
    exact hlevy.trans hε_lt
  · push Not at hεδ
    have hlevy_le_one : polyLevyDist q (rescaledHermitePoly d) ≤ 1 :=
      ProbabilityTheory.levyDist_le_one _ _
    have hs_le : s ≤ roucheScaleConst d / |hermiteRootGap d| := by
      rw [hgap_abs]
      dsimp only [ε] at hεδ
      rw [le_div_iff₀ hs_pos] at hεδ
      rw [le_div_iff₀ hgap_pos]
      linarith [mul_comm (hermiteRootGap d) s]
    have hone_lt : (1 : ℝ) < berryEsseenConst d / s := by
      rw [one_lt_div hs_pos, berryEsseenConst_def]
      linarith
    exact hlevy_le_one.trans_lt hone_lt

/-- **Theorem 1.1 / Proposition 3.3 (Berry--Esseen upper bound for finite free convolution)**:
for every `2 ≤ d` and every monic real-rooted polynomial `p : ℝ[X]` of degree `d` with
`κ_1(p) = 0` and `κ_2(p) = 1`, for all `1 ≤ n`,
`L(D_{1/√n}(p^{⊞_d n}), D_{1/√d}(H_d)) < berryEsseenConst d / √n`. -/
theorem berryEsseen_upper_bound {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) <
      berryEsseenConst d / Real.sqrt (n : ℝ) :=
  polyLevyDist_lt_of_signedCoeff_sub_le_div_scale hd2
    (monic_standardizedConvolution hp hd n) (natDegree_standardizedConvolution hp hd n)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (fun _ _ hjd ↦ abs_signedCoeff_sub_rescaledHermitePoly_le hd2 hjd hn hp hd hcard hk1 hk2)

/-- **Moment-standardized form of Theorem 1.1**: for `2 ≤ d` and any monic real-rooted `p : ℝ[X]`
of degree `d` with `m_1(p) = 0` and `m_2(p) = (d - 1) / d` (equivalently `κ_1(p) = 0` and
`κ_2(p) = 1`), `L(D_{1/√n}(p^{⊞_d n}), D_{1/√d}(H_d)) < berryEsseenConst d / √n` for all
`1 ≤ n`. -/
theorem berryEsseen_upper_bound_of_moments {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hm1 : p.rootMoment 1 = 0) (hm2 : p.rootMoment 2 = ((d : ℝ) - 1) / (d : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) <
      berryEsseenConst d / Real.sqrt (n : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hd1, Nat.cast_one] at this
  have hk1 : finiteFreeCumulant d p 1 = 0 := by
    rw [finiteFreeCumulant_one_eq_rootMoment hd1 hp hd hcard, hm1]
  have hk2 : finiteFreeCumulant d p 2 = 1 := by
    rw [finiteFreeCumulant_two_eq_rootMoment hd2 hp hd hcard, hm1, hm2]
    field_simp [hd_ne, hd1_ne]
    ring
  exact berryEsseen_upper_bound hd2 hp hd hcard hk1 hk2 hn

/-- **Remark 3.7 (`O(1 / n)` rate when `m_3(p) = 0`)**: when `p` additionally satisfies
`m_3(p) = 0`, the Berry--Esseen rate improves to `< berryEsseenConst d / n` for all `1 ≤ n`. -/
theorem berryEsseen_upper_bound_of_rootMoment_three_eq_zero {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (hm3 : p.rootMoment 3 = 0) {n : ℕ} (hn : 1 ≤ n) :
    polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) <
      berryEsseenConst d / (n : ℝ) :=
  polyLevyDist_lt_of_signedCoeff_sub_le_div_scale hd2
    (monic_standardizedConvolution hp hd n) (natDegree_standardizedConvolution hp hd n)
    (Nat.cast_pos.mpr hn)
    (fun _ _ hjd ↦
      abs_signedCoeff_sub_rescaledHermitePoly_le_of_rootMoment_three_eq_zero hd2 hjd hn hp hd
        hcard hk1 hk2 hm3)

end Papers.arxiv_2310_15485

end
