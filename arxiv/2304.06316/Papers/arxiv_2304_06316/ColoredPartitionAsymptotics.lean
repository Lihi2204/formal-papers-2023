module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.ColoredPartitionContour

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rademacher Exact Series and Exponentially Sharp Asymptotics for $k$-Colored Partitions

This module establishes the convergent Hardy--Ramanujan--Rademacher series of Iskander, Jain, and
Talvola for the $k$-colored partition function $p_k(n)$ (`1 ≤ k ≤ 12`, `n ≥ 1`), the
exponentially sharp error bound relative to `rademacherMainProfile`, the `1 + O(1 / √n)`
asymptotic formula (`\eqref{asym-pk}`), and the `k = 3` series representation (`\eqref{p3-f}`)
used in the strict log-subadditivity proof (`main.tex`,
`arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».sumA_zero_eq`, `Papers.«arxiv-2304.06316».norm_sumA_le`,
  `Papers.«arxiv-2304.06316».im_sumA_zero_eq_zero`,
  `Papers.«arxiv-2304.06316».abs_re_sumA_zero_le`
- `Papers.«arxiv-2304.06316».coloredPartitionRademacherTerm`,
  `Papers.«arxiv-2304.06316».coloredPartitionRademacherTerm_def`,
  `Papers.«arxiv-2304.06316».coloredPartitionRademacherTerm_zero_right`,
  `Papers.«arxiv-2304.06316».coloredPartitionRademacherTerm_one`
- `Papers.«arxiv-2304.06316».summable_norm_coloredPartitionRademacherTerm`
- `Papers.«arxiv-2304.06316».hasSum_coloredPartitionCount_rademacher`,
  `Papers.«arxiv-2304.06316».coloredPartitionCount_eq_tsum_rademacher`
- `Papers.«arxiv-2304.06316».exists_abs_coloredPartitionCount_sub_rademacherMainProfile_le`,
  `Papers.«arxiv-2304.06316».coloredPartitionCount_asymp_one_div_sqrt`,
  `Papers.«arxiv-2304.06316».coloredPartitionCount_isEquivalent`
- `Papers.«arxiv-2304.06316».hasSum_coloredPartitionCount_three`,
  `Papers.«arxiv-2304.06316».coloredPartitionCount_three_eq_tsum`,
  `Papers.«arxiv-2304.06316».coloredPartitionCount_three_eq_tsum_real`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\eqref{p-k}` (`L774--782`): `coloredPartitionRademacherTerm`,
    `summable_norm_coloredPartitionRademacherTerm`, `hasSum_coloredPartitionCount_rademacher`,
    `coloredPartitionCount_eq_tsum_rademacher`.
  - `\eqref{asym-pk}` (`L790--793`):
    `exists_abs_coloredPartitionCount_sub_rademacherMainProfile_le`,
    `coloredPartitionCount_asymp_one_div_sqrt`, `coloredPartitionCount_isEquivalent`.
  - `\eqref{p3-f}` (`L1351--1353`): `hasSum_coloredPartitionCount_three`,
    `coloredPartitionCount_three_eq_tsum`, `coloredPartitionCount_three_eq_tsum_real`.

## Formalization notes

In `main.tex` (`L1353`, equation `\eqref{p3-f}`), the prefactor of the $k = 3$ Rademacher series
is printed as $2\pi / (8n - 1)^{7/8}$ (and as $2 / (8n - 1)^{9/8}$ after expanding $I_{5/2}$ at
`L1355`). Substituting $k = 3$ into `\eqref{p-k}` (`L776`) gives
$2\pi (n - 3/24)^{-5/4} (3/24)^{5/4} = 2\pi (8n - 1)^{-5/4}$. We formalize the true identity with
exponent `-(5 / 4)` in `hasSum_coloredPartitionCount_three`, `coloredPartitionCount_three_eq_tsum`,
and `coloredPartitionCount_three_eq_tsum_real`.
-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### 1. Rademacher Sum `sumA` Identities and `coloredPartitionRademacherTerm` -/

/-- At `m = 0`, `sumA p k n 0` equals the $\omega_{h, p}^k e^{-2\pi i n h / p}$ sum. -/
theorem sumA_zero_eq (p k : ℕ) (n : ℤ) :
    sumA p k n 0 =
      ∑ h ∈ coprimeResidues p,
        dedekindOmega h p ^ k *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) := by
  rw [sumA_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [dedekindOmega_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; simp only [Int.cast_zero, zero_mul, zero_sub]; ring

/-- Trivial triangle-inequality bound `‖sumA p k n m‖ ≤ p`. -/
theorem norm_sumA_le (p k : ℕ) (n m : ℤ) : ‖sumA p k n m‖ ≤ (p : ℝ) := by
  rw [sumA_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ coprimeResidues p,
      ‖Complex.exp (Real.pi * Complex.I * (k : ℂ) * (GaussSum.dedekindSum h p : ℂ) +
        2 * Real.pi * Complex.I / (p : ℂ) *
          ((m : ℂ) * (Nat.modInvNat h p : ℂ) - (n : ℂ) * (h : ℂ)))‖ = 1 :=
    fun h _ ↦ by
      let r : ℝ := Real.pi * (k : ℝ) * (GaussSum.dedekindSum h p : ℝ) +
        2 * Real.pi / (p : ℝ) * ((m : ℝ) * (Nat.modInvNat h p : ℝ) - (n : ℝ) * (h : ℝ))
      have heq : Real.pi * Complex.I * (k : ℂ) * (GaussSum.dedekindSum h p : ℂ) +
          2 * Real.pi * Complex.I / (p : ℂ) *
            ((m : ℂ) * (Nat.modInvNat h p : ℂ) - (n : ℂ) * (h : ℂ)) = (r : ℂ) * Complex.I := by
        dsimp only [r]; push_cast; ring
      rw [heq, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

/-- Reality of the $m = 0$ Kloosterman sum `sumA p k n 0`: `(sumA p k n 0).im = 0`. -/
theorem im_sumA_zero_eq_zero (p k : ℕ) (n : ℤ) : (sumA p k n 0).im = 0 := by
  rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
  · have hp : p = 0 := by omega
    subst hp; simp [sumA_def, coprimeResidues_def]
  · simp
  · rw [← Complex.conj_eq_iff_im, starRingEnd_apply, sumA_zero_eq, star_sum]
    have hmem : ∀ h ∈ coprimeResidues p, 0 < h ∧ h < p ∧ p - h ∈ coprimeResidues p := by
      intro h hh
      rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range] at hh ⊢
      have hh0 : h ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hh; omega
      have hcop : Nat.Coprime (p - h) p := Nat.coprime_of_dvd fun d hd h1 h2 ↦ hd.not_dvd_one <|
        hh.2.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_right h1).mp
          (by rwa [Nat.sub_add_cancel hh.1.le])) h2
      exact ⟨Nat.pos_of_ne_zero hh0, hh.1, by omega, hcop⟩
    refine Finset.sum_bij (fun h _ ↦ p - h) (fun h hh ↦ (hmem h hh).2.2)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ by
        have := (hmem h₁ hh₁).2.1; have := (hmem h₂ hh₂).2.1; omega)
      (fun h hh ↦ ⟨p - h, (hmem h hh).2.2, by
        have := (hmem h hh).2.1; omega⟩) fun h hh ↦ ?_
    have hh_lt : h < p := (hmem h hh).2.1
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hded : GaussSum.dedekindSum ((p - h : ℕ) : ℤ) (p : ℤ) =
        -GaussSum.dedekindSum (h : ℤ) (p : ℤ) := by
      rw [show ((p - h : ℕ) : ℤ) = -(h : ℤ) + 1 * (p : ℤ) by omega,
        GaussSum.dedekindSum_add_mul, GaussSum.dedekindSum_neg_left]
    have harg1 :
        star (dedekindOmega (h : ℤ) p ^ k) = dedekindOmega ((p - h : ℕ) : ℤ) p ^ k := by
      rw [dedekindOmega_def, dedekindOmega_def, star_pow, ← starRingEnd_apply, ← Complex.exp_conj,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hded]
      congr 1
      simp only [map_mul, map_ratCast, Complex.conj_ofReal, Complex.conj_I, Rat.cast_neg]
      ring
    have harg2 :
        star (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((p - h : ℕ) : ℂ) / (p : ℂ)) := by
      rw [← starRingEnd_apply, ← Complex.exp_conj, Nat.cast_sub hh_lt.le]
      have h1 : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) =
          -2 * Real.pi * Complex.I * (n : ℂ) * ((p : ℂ) - (h : ℂ)) / (p : ℂ) +
            ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast, map_natCast]
        field_simp [hpC]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [star_mul, harg1, harg2, mul_comm]

/-- Real-part bound `|(sumA p k n 0).re| ≤ p`. -/
theorem abs_re_sumA_zero_le (p k : ℕ) (n : ℤ) : |(sumA p k n 0).re| ≤ (p : ℝ) :=
  (Complex.abs_re_le_norm _).trans (norm_sumA_le p k n 0)

/-- The $p$-th term of the Iskander--Jain--Talvola Rademacher series for $p_k(n)$ (`1 ≤ k ≤ 12`).
-/
noncomputable def coloredPartitionRademacherTerm (k n p : ℕ) : ℂ :=
  if p = 0 then 0
  else
    ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
      ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
      (sumA p k (n : ℤ) 0 / (p : ℂ)) *
      (Real.besselI ((k : ℝ) / 2 + 1)
        (4 * Real.pi / (p : ℝ) *
          Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)

/-- Definitional unfolding of `coloredPartitionRademacherTerm`. -/
theorem coloredPartitionRademacherTerm_def (k n p : ℕ) :
    coloredPartitionRademacherTerm k n p =
      if p = 0 then 0
      else
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
          (sumA p k (n : ℤ) 0 / (p : ℂ)) *
          (Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) *
              Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ) := by rfl

@[simp]
theorem coloredPartitionRademacherTerm_zero_right (k n : ℕ) :
    coloredPartitionRademacherTerm k n 0 = 0 := by
  simp [coloredPartitionRademacherTerm_def]

@[simp]
theorem coloredPartitionRademacherTerm_one (k n : ℕ) :
    coloredPartitionRademacherTerm k n 1 = (rademacherMainProfile k n : ℂ) := by
  rw [coloredPartitionRademacherTerm_def, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    sumA_one_left, rademacherMainProfile_def]
  push_cast; simp only [div_one, mul_one]

/-! ### 2. Absolute Summability of the Rademacher Series -/

private lemma exists_rademacher_term_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ (n p : ℕ), (k : ℝ) / 24 < (n : ℝ) → 1 ≤ p →
      ‖coloredPartitionRademacherTerm k n p‖ ≤
        C * (p : ℝ) ^ (-((k : ℝ) / 2 + 1)) *
          Real.exp (4 * Real.pi / (p : ℝ) *
            Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) := by
  let ν : ℝ := (k : ℝ) / 2 + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Real.exists_besselI_bounds (ν := ν) (by dsimp [ν]; linarith)
  let C : ℝ := 2 * Real.pi * c₂ * (4 * Real.pi) ^ ν * ((k : ℝ) / 24) ^ ν
  refine ⟨C, by dsimp [C]; positivity, fun n p hnk hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hu_pos : 0 < (n : ℝ) - (k : ℝ) / 24 := sub_pos.mpr hnk
  have ha_pos : 0 < (k : ℝ) / 24 := by positivity
  let x : ℝ := 4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hI_le : |Real.besselI ν x| ≤ c₂ * x ^ ν * Real.exp x := by
    rw [abs_of_nonneg (Real.besselI_pos (by dsimp [ν]; linarith) hx_pos).le]
    have h1x : (1 + x) ^ (-ν - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by dsimp [ν]; linarith)
    calc Real.besselI ν x ≤ c₂ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * Real.exp x := (hbd x hx_pos).2
      _ ≤ (c₂ * x ^ ν * Real.exp x) * 1 := by
          rw [mul_right_comm _ ((1 + x) ^ (-ν - 1 / 2))]
          exact mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = c₂ * x ^ ν * Real.exp x := mul_one _
  have hsum_le : ‖sumA p k (n : ℤ) 0 / (p : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hp_pos]; exact norm_sumA_le p k n 0
  have hx_pow : x ^ ν = (4 * Real.pi) ^ ν * (p : ℝ) ^ (-ν) *
      ((k : ℝ) / 24) ^ (ν / 2) * ((n : ℝ) - (k : ℝ) / 24) ^ (ν / 2) := by
    dsimp [x]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hp_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * ν = ν / 2 by ring,
      Real.mul_rpow ha_pos.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
    ring
  have hu_c : ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
      ((n : ℝ) - (k : ℝ) / 24) ^ (ν / 2) = 1 := by
    rw [show ν / 2 = (k : ℝ) / 4 + 1 / 2 by dsimp [ν]; ring, ← Real.rpow_add hu_pos,
      neg_add_cancel, Real.rpow_zero]
  have ha_c : ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) * ((k : ℝ) / 24) ^ (ν / 2) =
      ((k : ℝ) / 24) ^ ν := by rw [← Real.rpow_add ha_pos]; congr 1; dsimp [ν]; ring
  rw [coloredPartitionRademacherTerm_def, ite_eq_right (by omega : p ≠ 0), norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity :
      0 < 2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
        ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2))]
  calc _ ≤ (2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2)) * 1 * (c₂ * x ^ ν * Real.exp x) := by gcongr
    _ = (2 * Real.pi * c₂ * (4 * Real.pi) ^ ν) *
          (((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) * ((k : ℝ) / 24) ^ (ν / 2)) *
          (((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
            ((n : ℝ) - (k : ℝ) / 24) ^ (ν / 2)) *
          (p : ℝ) ^ (-ν) * Real.exp x := by rw [mul_one, hx_pow]; ring
    _ = C * (p : ℝ) ^ (-ν) * Real.exp x := by rw [ha_c, hu_c, mul_one]

/-- Absolute summability of the Iskander--Jain--Talvola Rademacher series for `1 ≤ k` and
`k / 24 < n`. -/
theorem summable_norm_coloredPartitionRademacherTerm {k n : ℕ} (hk : 1 ≤ k)
    (hnk : (k : ℝ) / 24 < (n : ℝ)) :
    Summable (fun p : ℕ ↦ ‖coloredPartitionRademacherTerm k n p‖) := by
  obtain ⟨C, hC, hbd⟩ := exists_rademacher_term_bound hk
  let A : ℝ := 4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))
  have hsum_rpow : Summable (fun p : ℕ ↦ (C * Real.exp A) * (p : ℝ) ^ (-((k : ℝ) / 2 + 1))) :=
    (Real.summable_nat_rpow.mpr (by
      have : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk; linarith)).mul_left (C * Real.exp A)
  refine hsum_rpow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [coloredPartitionRademacherTerm_zero_right, norm_zero]; positivity
  · have hpR : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp
    have hexp : Real.exp (4 * Real.pi / (p : ℝ) *
        Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) ≤ Real.exp A :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) hpR) (Real.sqrt_nonneg _))
    calc ‖coloredPartitionRademacherTerm k n p‖
        ≤ C * (p : ℝ) ^ (-((k : ℝ) / 2 + 1)) *
            Real.exp (4 * Real.pi / (p : ℝ) *
              Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) := hbd n p hnk hp
      _ ≤ C * (p : ℝ) ^ (-((k : ℝ) / 2 + 1)) * Real.exp A := by gcongr
      _ = (C * Real.exp A) * (p : ℝ) ^ (-((k : ℝ) / 2 + 1)) := by ring

/-! ### 3. Exact Rademacher Series for $p_k(n)$ (`1 ≤ k ≤ 12`, `1 ≤ n`) -/

/-- Exact Hardy--Ramanujan--Rademacher series identity (`\eqref{p-k}`) for `1 ≤ k ≤ 12` and
`n ≥ 1` (`HasSum` form). -/
theorem hasSum_coloredPartitionCount_rademacher {k n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn1 : 1 ≤ n) :
    HasSum (fun p : ℕ ↦ coloredPartitionRademacherTerm k n p) (coloredPartitionCount k n : ℂ) := by
  have hnk : (k : ℝ) / 24 < (n : ℝ) := by
    have : (1 : ℝ) ≤ n := mod_cast hn1; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  have hsumm_norm := summable_norm_coloredPartitionRademacherTerm hk1 hnk
  have hsumm : Summable (coloredPartitionRademacherTerm k n) := hsumm_norm.of_norm
  suffices hlim : Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.Icc 1 N, coloredPartitionRademacherTerm k n p)
      atTop (𝓝 (coloredPartitionCount k n : ℂ)) by
    have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range (N + 1),
          coloredPartitionRademacherTerm k n p)
        atTop (𝓝 (∑' p, coloredPartitionRademacherTerm k n p)) :=
      (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsum_eq :
        (fun N : ℕ ↦ ∑ p ∈ Finset.range (N + 1), coloredPartitionRademacherTerm k n p) =
          fun N : ℕ ↦ ∑ p ∈ Finset.Icc 1 N, coloredPartitionRademacherTerm k n p := by
      ext N; rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by ext x; simp; omega,
        Finset.sum_insert (by simp), coloredPartitionRademacherTerm_zero_right, zero_add]
    rw [hsum_eq] at hsum_lim
    have heq := tendsto_nhds_unique hlim hsum_lim
    rw [heq]
    exact hsumm.hasSum
  have hC_main : Tendsto (fun N : ℕ ↦
      (2 : ℝ) * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) / ((k : ℝ) / 2 + 1) *
        ((2 / 5 : ℝ) ^ (-((k : ℝ) / 2 + 1))) * (N : ℝ) ^ (-(k : ℝ) / 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(k : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (k : ℝ) / 2)).comp
          tendsto_natCast_atTop_atTop
    simpa using ht.const_mul _
  have hC_tail : Tendsto (fun N : ℕ ↦
      (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
        2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
        (Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(k : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (k : ℝ) / 2)).comp
          tendsto_natCast_atTop_atTop
    simpa using ht.const_mul _
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hC_main.add hC_tail))
  filter_upwards [eventually_ge_atTop 1] with N (hN : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hy_pos : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have hpk_int := coloredPartitionCount_eq_circleIntegrand_integral k n hy_pos
  have hfarey := intervalIntegral_zero_one_eq_sum_fareyArc hN
    (continuous_circleIntegrand k n hy_pos) (periodic_circleIntegrand k n _)
  have hp_split : ∀ p ∈ Finset.Icc 1 N,
      (∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
            circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ)) -
        coloredPartitionRademacherTerm k n p =
      sumA p k (n : ℤ) 0 * ((∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
            mainChordIntegrand k n p (N ^ 2) Φ) -
          ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
            ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) / (p : ℝ) *
            Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℝ) :
            ℂ)) +
      ∑ h ∈ coprimeResidues p,
        ((dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) *
          ((∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (-(1 / (2 * (p : ℝ) * (N : ℝ)))), mainChordIntegrand k n p (N ^ 2) Φ) +
            (∫ Φ in (1 / (2 * (p : ℝ) * (N : ℝ)))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
              mainChordIntegrand k n p (N ^ 2) Φ)) +
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
            dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
              (mainChordIntegrand k n p (N ^ 2) Φ *
                ((TauCeti.qPochhammerInf
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1))) := by
    intro p hp_mem
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem).1
    have hpN : p ≤ N := (Finset.mem_Icc.mp hp_mem).2
    have hrad : coloredPartitionRademacherTerm k n p = sumA p k (n : ℤ) 0 *
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) / (p : ℝ) *
          Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) *
              Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℝ) : ℂ) := by
      rw [coloredPartitionRademacherTerm_def, ite_eq_right (by omega : p ≠ 0)]
      push_cast; ring
    have hcont_m := continuous_mainChordIntegrand k n p (N ^ 2) hp1 (by nlinarith)
    have hsum_h : ∀ h ∈ coprimeResidues p,
        (∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
          circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ)) =
        (dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) *
          ((∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
              mainChordIntegrand k n p (N ^ 2) Φ) +
            ((∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
                (-(1 / (2 * (p : ℝ) * (N : ℝ)))), mainChordIntegrand k n p (N ^ 2) Φ) +
              (∫ Φ in (1 / (2 * (p : ℝ) * (N : ℝ)))..
                (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
                mainChordIntegrand k n p (N ^ 2) Φ))) +
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
            dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
              (mainChordIntegrand k n p (N ^ 2) Φ *
                ((TauCeti.qPochhammerInf
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1)) := by
      intro h hh
      set a := 1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))
      set b := 1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))
      set c := 1 / (2 * (p : ℝ) * (N : ℝ))
      have hint_main : IntervalIntegrable (mainChordIntegrand k n p (N ^ 2)) volume (-a) b :=
        hcont_m.intervalIntegrable (-a) b
      have hint_circ : IntervalIntegrable
          (fun Φ ↦ circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ))
          volume (-a) b :=
        ((continuous_circleIntegrand k n hy_pos).comp
          (continuous_const.add continuous_id)).intervalIntegrable _ _
      have hint_diff : IntervalIntegrable (fun Φ ↦
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
            (mainChordIntegrand k n p (N ^ 2) Φ *
              ((TauCeti.qPochhammerInf
                (Complex.exp (2 * Real.pi * Complex.I *
                  tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                (Complex.exp (2 * Real.pi * Complex.I *
                  tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1)))
          volume (-a) b := by
        have hfun : (fun Φ ↦
            dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
              (mainChordIntegrand k n p (N ^ 2) Φ *
                ((TauCeti.qPochhammerInf
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1))) =
            fun Φ ↦ circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ) -
              (dedekindOmega (h : ℤ) p ^ k *
                Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) *
                mainChordIntegrand k n p (N ^ 2) Φ := by
          ext Φ; rw [farey_chord_integrand_eq hp1 hN hh Φ]; ring
        rw [hfun]
        exact hint_circ.sub (hint_main.const_mul _)
      have hcongr_c :
          (∫ Φ in (-a)..b, circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ)) =
          (dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) *
            (∫ Φ in (-a)..b, mainChordIntegrand k n p (N ^ 2) Φ) +
          ∫ Φ in (-a)..b, dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
              (mainChordIntegrand k n p (N ^ 2) Φ *
                ((TauCeti.qPochhammerInf
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1)) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hint_main.const_mul _) hint_diff]
        refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
        rw [farey_chord_integrand_eq hp1 hN hh Φ]; ring
      rw [hcongr_c, integral_neg_pos_split _ hcont_m a b c]; ring
    have hsumA : (∑ i ∈ coprimeResidues p, dedekindOmega (i : ℤ) p ^ k *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / (p : ℂ))) =
        sumA p k (n : ℤ) 0 := by
      rw [sumA_zero_eq p k (n : ℤ)]; simp only [Int.cast_natCast]
    rw [Finset.sum_congr rfl hsum_h, Finset.sum_add_distrib,
      Finset.sum_congr rfl fun h _ ↦ mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsumA, hrad, add_assoc (sumA p k (n : ℤ) 0 * _), ← Finset.sum_add_distrib,
      add_sub_right_comm, ← mul_sub]
  have hp_bd : ∀ p ∈ Finset.Icc 1 N,
      ‖(∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
            circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ)) -
        coloredPartitionRademacherTerm k n p‖ ≤
      (2 : ℝ) * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) / ((k : ℝ) / 2 + 1) *
          ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) +
        (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
          2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
          (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) / ((N : ℝ) + 1) := by
    intro p hp_mem
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem).1
    have hpN : p ≤ N := (Finset.mem_Icc.mp hp_mem).2
    have hpR : (0 : ℝ) < p := by positivity
    rw [hp_split p hp_mem]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc ‖sumA p k (n : ℤ) 0‖ * ‖_‖
          ≤ (p : ℝ) * ((2 / (p : ℝ)) * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) /
              ((k : ℝ) / 2 + 1) * ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1))) :=
            mul_le_mul (norm_sumA_le p k n 0) (rademacher_sym_chord_error_le hk1 hk12 hn1 hp1 hpN)
              (norm_nonneg _) (by positivity)
        _ = _ := by field_simp [hpR.ne']
    · have hcard : ((coprimeResidues p).card : ℝ) ≤ (p : ℝ) := by
        rw [coprimeResidues_def]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)
      have hterm : ∀ h ∈ coprimeResidues p,
          ‖(dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))) *
            ((∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
                (-(1 / (2 * (p : ℝ) * (N : ℝ)))), mainChordIntegrand k n p (N ^ 2) Φ) +
              (∫ Φ in (1 / (2 * (p : ℝ) * (N : ℝ)))..
                (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
                mainChordIntegrand k n p (N ^ 2) Φ)) +
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
              dedekindOmega (h : ℤ) p ^ k *
                Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
                (mainChordIntegrand k n p (N ^ 2) Φ *
                  ((TauCeti.qPochhammerInf
                    (Complex.exp (2 * Real.pi * Complex.I *
                      tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                    (Complex.exp (2 * Real.pi * Complex.I *
                      tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1))‖ ≤
          (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
            2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
            (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) / ((p : ℝ) * ((N : ℝ) + 1)) := by
        intro h _
        have homega_n : ‖dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))‖ = 1 := by
          rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul, Complex.norm_exp,
            show -2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) =
              (((-2 * Real.pi * (n : ℝ) * (h : ℝ) / (p : ℝ) : ℝ)) : ℂ) * Complex.I by
                push_cast; ring,
            Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
        have hlt_left := lt_fareyLeftDenom_add (h : ℤ) hp1 (N := N)
        have hlt_right := lt_fareyRightDenom_add (h : ℤ) hp1 (N := N)
        have hle_left := fareyLeftDenom_le (h : ℤ) p N
        have hle_right := fareyRightDenom_le (h : ℤ) p N
        set a := 1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))
        set b := 1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))
        set c := 1 / (2 * (p : ℝ) * (N : ℝ))
        have ha_ub : a ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hlt_left) hpR.le)
        have hb_ub : b ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hlt_right) hpR.le)
        have hc_le_a : c ≤ a := one_div_le_one_div_of_le (by positivity) (by
          have : (fareyLeftDenom h p N : ℝ) + (p : ℝ) ≤ 2 * (N : ℝ) := by
            have : (fareyLeftDenom h p N : ℝ) ≤ (N : ℝ) := mod_cast hle_left
            have : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN; linarith
          linarith [mul_le_mul_of_nonneg_left this hpR.le])
        have hc_le_b : c ≤ b := one_div_le_one_div_of_le (by positivity) (by
          have : (fareyRightDenom h p N : ℝ) + (p : ℝ) ≤ 2 * (N : ℝ) := by
            have : (fareyRightDenom h p N : ℝ) ≤ (N : ℝ) := mod_cast hle_right
            have : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN; linarith
          linarith [mul_le_mul_of_nonneg_left this hpR.le])
        have hc_pos : 0 < c := by positivity
        have hl_bd : ‖∫ Φ in (-a)..(-c), mainChordIntegrand k n p (N ^ 2) Φ‖ ≤
            ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3)) *
              (1 / ((p : ℝ) * ((N : ℝ) + 1))) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3))
            fun Φ hΦ ↦ ?_).trans ?_
          · rw [Set.uIoc_of_le (by linarith)] at hΦ
            have habs1 : c ≤ |Φ| := by rw [abs_of_neg (by linarith [hΦ.2])]; linarith [hΦ.2]
            have habs2 : |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) := by
              rw [abs_of_neg (by linarith [hΦ.2])]; linarith [hΦ.1]
            exact norm_mainChordIntegrand_tail_arc_le hk12 hp1 hpN habs1 habs2
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith)]; linarith
        have hr_bd : ‖∫ Φ in c..b, mainChordIntegrand k n p (N ^ 2) Φ‖ ≤
            ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3)) *
              (1 / ((p : ℝ) * ((N : ℝ) + 1))) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3))
            fun Φ hΦ ↦ ?_).trans ?_
          · rw [Set.uIoc_of_le hc_le_b] at hΦ
            have habs1 : c ≤ |Φ| := by
              rw [abs_of_pos (hc_pos.trans hΦ.1)]; exact hΦ.1.le
            have habs2 : |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) := by
              rw [abs_of_pos (hc_pos.trans hΦ.1)]; exact hΦ.2.trans hb_ub
            exact norm_mainChordIntegrand_tail_arc_le hk12 hp1 hpN habs1 habs2
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith)]; linarith
        have hq_bd : ‖∫ Φ in (-a)..b,
            dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
              (mainChordIntegrand k n p (N ^ 2) Φ *
                ((TauCeti.qPochhammerInf
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ)))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p (N ^ 2) Φ))))⁻¹ ^ k - 1))‖ ≤
            ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
              (2 / ((p : ℝ) * ((N : ℝ) + 1))) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
              Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k)
            fun Φ hΦ ↦ ?_).trans ?_
          · rw [Set.uIoc_of_le (by linarith)] at hΦ
            have habs : |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) :=
              abs_le.mpr ⟨by linarith [hΦ.1], hΦ.2.trans hb_ub⟩
            exact norm_farey_tail_integrand_le hk12 hp1 hN hpN Φ habs
          · refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (constC1_nonneg k))
            rw [abs_of_nonneg (by linarith)]
            calc b - (-a) = a + b := by ring
              _ ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) + 1 / ((p : ℝ) * ((N : ℝ) + 1)) :=
                  add_le_add ha_ub hb_ub
              _ = 2 / ((p : ℝ) * ((N : ℝ) + 1)) := by ring
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, homega_n, one_mul]
        have hsum_bd :
            ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
                Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3)) *
                (1 / ((p : ℝ) * ((N : ℝ) + 1))) +
              ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
                Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3)) *
                (1 / ((p : ℝ) * ((N : ℝ) + 1))) +
              ((Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
                Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
                (2 / ((p : ℝ) * ((N : ℝ) + 1))) =
            (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
              2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
              (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) / ((p : ℝ) * ((N : ℝ) + 1)) := by ring
        calc ‖(∫ Φ in (-a)..(-c), _) + (∫ Φ in c..b, _)‖ + ‖∫ Φ in (-a)..b, _‖
            ≤ (‖∫ Φ in (-a)..(-c), _‖ + ‖∫ Φ in c..b, _‖) + ‖∫ Φ in (-a)..b, _‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := (add_le_add (add_le_add hl_bd hr_bd) hq_bd).trans_eq hsum_bd
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((coprimeResidues p).card : ℝ) * _
          ≤ (p : ℝ) * ((2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
              2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
              (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) / ((p : ℝ) * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg (mul_nonneg (add_nonneg (by positivity)
              (mul_nonneg (by positivity) (constC1_nonneg k))) (by positivity)) (by positivity))
        _ = _ := by field_simp [hpR.ne']
  rw [hpk_int, hfarey, norm_sub_rev, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hp_bd).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_add]
  refine add_le_add ?_ ?_
  · have hrpow : ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) =
        (2 / 5 : ℝ) ^ (-((k : ℝ) / 2 + 1)) * (N : ℝ) ^ (-((k : ℝ) / 2 + 1)) :=
      Real.mul_rpow (by norm_num) hN_pos.le
    have hNmul : (N : ℝ) * (N : ℝ) ^ (-((k : ℝ) / 2 + 1)) = (N : ℝ) ^ (-(k : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h25 : (2 / 5 : ℝ) ^ (-((k : ℝ) / 2 + 1)) = (2 / 5 : ℝ) ^ (-1 + -(k : ℝ) / 2) := by
      congr 1; ring
    rw [hrpow, h25]
    refine le_of_eq ?_
    calc (N : ℝ) * (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) /
            ((k : ℝ) / 2 + 1) * ((2 / 5 : ℝ) ^ (-1 + -(k : ℝ) / 2) *
              (N : ℝ) ^ (-((k : ℝ) / 2 + 1))))
        = 2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) / ((k : ℝ) / 2 + 1) *
            (2 / 5 : ℝ) ^ (-1 + -(k : ℝ) / 2) *
            ((N : ℝ) * (N : ℝ) ^ (-((k : ℝ) / 2 + 1))) := by ring
      _ = 2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) / ((k : ℝ) / 2 + 1) *
            (2 / 5 : ℝ) ^ (-1 + -(k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2) := by rw [hNmul]
      _ = _ := by simp only [neg_div]
  · have hdivN : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hrpow : (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) =
        (Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [Real.div_rpow (Real.sqrt_nonneg 2) hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le,
        neg_div]
    rw [hrpow]
    have hfac_nn : 0 ≤ (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
          2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
          ((Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) :=
      mul_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (constC1_nonneg k))) (by positivity)
    calc (N : ℝ) * ((2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
            2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
            ((Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) / ((N : ℝ) + 1))
        = (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
            2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
            ((Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) *
            ((N : ℝ) / ((N : ℝ) + 1)) := by ring
      _ ≤ (2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) +
            2 * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k) *
            ((Real.sqrt 2) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hdivN hfac_nn
      _ = _ := by ring

/-- Exact Hardy--Ramanujan--Rademacher series representation (`\eqref{p-k}`) for `1 ≤ k ≤ 12` and
`n ≥ 1` (`tsum` form over `ℂ`). -/
theorem coloredPartitionCount_eq_tsum_rademacher {k n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn1 : 1 ≤ n) :
    (coloredPartitionCount k n : ℂ) = ∑' p : ℕ, coloredPartitionRademacherTerm k n p :=
  (hasSum_coloredPartitionCount_rademacher hk1 hk12 hn1).tsum_eq.symm

/-! ### 4. Exponential Bound and Asymptotic Equivalence (`\eqref{asym-pk}`) -/

/-- Exponentially sharp error bound between `p_k(n)` and the $p = 1$ leading profile
`rademacherMainProfile k n` for `1 ≤ k ≤ 12` and `n ≥ 1`:
$|p_k(n) - P_k(n)| \le C \exp(2\pi \sqrt{(k/24) n})$. -/
theorem exists_abs_coloredPartitionCount_sub_rademacherMainProfile_le {k : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |(coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)| ≤
        C * Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ))) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_rademacher_term_bound hk1
  have hsum_zeta : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1))) := by
    have h0 := (Real.summable_nat_rpow (p := -((k : ℝ) / 2 + 1))).mpr (by
      have : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk1; linarith)
    exact (summable_nat_add_iff 2).mpr h0
  let Z : ℝ := ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1))
  have hZ_pos : 0 < Z := hsum_zeta.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  refine ⟨C₀ * Z, mul_pos hC₀ hZ_pos, fun n hn1 ↦ ?_⟩
  have hnk : (k : ℝ) / 24 < (n : ℝ) := by
    have : (1 : ℝ) ≤ n := mod_cast hn1; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  have hhasSum := hasSum_coloredPartitionCount_rademacher hk1 hk12 hn1
  have hsumm_norm := summable_norm_coloredPartitionRademacherTerm hk1 hnk
  have hshift := (hasSum_nat_add_iff' 2).mpr hhasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coloredPartitionRademacherTerm_zero_right, coloredPartitionRademacherTerm_one] at hshift
  have hnorm_shift : Summable (fun m : ℕ ↦ ‖coloredPartitionRademacherTerm k n (m + 2)‖) :=
    (summable_nat_add_iff 2).mpr hsumm_norm
  have hterm_le : ∀ m : ℕ,
      ‖coloredPartitionRademacherTerm k n (m + 2)‖ ≤
        (C₀ * Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ)))) *
          ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1)) := fun m ↦ by
    have hm2 : 2 ≤ m + 2 := by omega
    have harg : 4 * Real.pi / ((m + 2 : ℕ) : ℝ) *
          Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) ≤
        2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ)) := by
      have hdiv : 4 * Real.pi / ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hm2
        nlinarith [Real.pi_pos]
      have hsq : Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) ≤
          Real.sqrt ((k : ℝ) / 24 * (n : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 24 by positivity]) (by positivity))
      exact mul_le_mul hdiv hsq (Real.sqrt_nonneg _) (by positivity)
    calc ‖coloredPartitionRademacherTerm k n (m + 2)‖
        ≤ C₀ * ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1)) *
            Real.exp (4 * Real.pi / ((m + 2 : ℕ) : ℝ) *
              Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) :=
          hbd n (m + 2) hnk (by omega)
      _ ≤ C₀ * ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1)) *
            Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ))) := by gcongr
      _ = _ := by ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_natCast,
    ← hshift.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_shift).trans ?_
  calc ∑' m : ℕ, ‖coloredPartitionRademacherTerm k n (m + 2)‖
      ≤ ∑' m : ℕ, (C₀ * Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ)))) *
          ((m + 2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2 + 1)) :=
        Summable.tsum_le_tsum hterm_le hnorm_shift (hsum_zeta.mul_left _)
    _ = _ := by rw [tsum_mul_left]; dsimp [Z]; ring

/-- Hardy--Ramanujan--Rademacher asymptotic formula (`\eqref{asym-pk}`) with explicit
$O(1 / \sqrt{n})$ relative error for `1 ≤ k ≤ 12` and all `n ≥ 1`. -/
theorem coloredPartitionCount_asymp_one_div_sqrt {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |(coloredPartitionCount k n : ℝ) /
          (2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
            Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) - 1| ≤
        C / Real.sqrt (n : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let a : ℝ := (k : ℝ) / 24
  let α : ℝ := 4 * Real.pi * Real.sqrt a
  let ν : ℝ := (k : ℝ) / 2 + 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / 2 := by dsimp [a]; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_ge1 : 2 < α := by
    have ha_ge : (1 / 24 : ℝ) ≤ a := by
      dsimp [a]; have : (1 : ℝ) ≤ k := mod_cast hk1; linarith
    have hsq_ge : Real.sqrt (1 / 24) ≤ Real.sqrt a := Real.sqrt_le_sqrt ha_ge
    have h1 : (2 : ℝ) < 4 * Real.pi * Real.sqrt (1 / 24) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hsq : (0.2 : ℝ) < Real.sqrt (1 / 24) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    dsimp [α]; nlinarith [Real.pi_pos]
  obtain ⟨C_tail, hC_tail, htail_bd⟩ :=
    exists_abs_coloredPartitionCount_sub_rademacherMainProfile_le hk1 hk12
  obtain ⟨C_bes, hC_bes, hbes_bd⟩ := Real.exists_abs_besselI_sub_leading_le_large ν
  let M : ℕ → ℝ := fun n ↦
    2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))
  have hM_pos : ∀ n : ℕ, 1 ≤ n → 0 < M n := fun n hn1 ↦ by
    have : (0 : ℝ) < n := by positivity
    dsimp [M]; positivity
  let c_pre : ℝ := 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * 8 ^ (-(3 + (k : ℝ)) / 4)
  have hc_pre_pos : 0 < c_pre := by dsimp [c_pre]; positivity
  let p_exp : ℝ := (3 + (k : ℝ)) / 4
  have hp_exp_pos : 0 < p_exp := by dsimp [p_exp]; positivity
  let m : ℕ := k + 4
  have hm_ge : (3 + (k : ℝ)) / 4 + 1 / 2 ≤ ((m : ℕ) : ℝ) / 2 := by
    dsimp [m]; push_cast; linarith
  let C₁ : ℝ := C_tail / c_pre * (Nat.factorial m : ℝ) / (α / 2) ^ m
  have hM_eq_fn : ∀ n : ℕ, 1 ≤ n →
      M n = c_pre * (n : ℝ) ^ (-p_exp) * Real.exp (α * Real.sqrt (n : ℝ)) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp [M, c_pre, p_exp, α, a]
    rw [Real.mul_rpow (by norm_num) hn_pos.le,
      show -(3 + (k : ℝ)) / 4 = -((3 + (k : ℝ)) / 4) by ring,
      show Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3) =
        4 * Real.pi * Real.sqrt ((k : ℝ) / 24) * Real.sqrt (n : ℝ) by
        rw [show 2 * (k : ℝ) * (n : ℝ) / 3 = (16 * ((k : ℝ) / 24)) * (n : ℝ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring]
    ring
  have hF0_bd : ∀ n : ℕ, 1 ≤ n →
      |(coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)| / M n ≤
        C₁ / Real.sqrt (n : ℝ) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
    have hM_eq := hM_eq_fn n hn1
    have hpow_exp : (α / 2 * Real.sqrt (n : ℝ)) ^ m / (Nat.factorial m : ℝ) ≤
        Real.exp (α / 2 * Real.sqrt (n : ℝ)) := by
      have hx_nn : 0 ≤ α / 2 * Real.sqrt (n : ℝ) := by positivity
      have := Real.sum_le_exp_of_nonneg hx_nn (m + 1)
      have hterm_le : (α / 2 * Real.sqrt (n : ℝ)) ^ m / (Nat.factorial m : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1),
            (α / 2 * Real.sqrt (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum
          (f := fun i : ℕ ↦ (α / 2 * Real.sqrt (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact hterm_le.trans this
    have hexp_half : Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ))) /
        Real.exp (α * Real.sqrt (n : ℝ)) = (Real.exp (α / 2 * Real.sqrt (n : ℝ)))⁻¹ := by
      rw [← Real.exp_sub, ← Real.exp_neg]; congr 1
      dsimp [α, a]; rw [Real.sqrt_mul (by positivity)]; ring
    have hsq_rpow : (Real.sqrt (n : ℝ)) ^ m = (n : ℝ) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hn_rpow : (n : ℝ) ^ (p_exp - (m : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1R (by dsimp [p_exp]; linarith)
    calc |(coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)| / M n
        ≤ (C_tail * Real.exp (2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ)))) /
            (c_pre * (n : ℝ) ^ (-p_exp) * Real.exp (α * Real.sqrt (n : ℝ))) := by
          rw [hM_eq]; exact div_le_div_of_nonneg_right (htail_bd n hn1) (by positivity)
      _ = (C_tail / c_pre) * (n : ℝ) ^ p_exp * (Real.exp (α / 2 * Real.sqrt (n : ℝ)))⁻¹ := by
          rw [← hexp_half, Real.rpow_neg hn_pos.le]
          field_simp [hc_pre_pos.ne', (Real.rpow_pos_of_pos hn_pos p_exp).ne',
            (Real.exp_pos (α * Real.sqrt (n : ℝ))).ne']
      _ ≤ (C_tail / c_pre) * (n : ℝ) ^ p_exp *
            ((Nat.factorial m : ℝ) / ((α / 2) ^ m * (n : ℝ) ^ ((m : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
          calc ((α / 2) ^ m * (n : ℝ) ^ ((m : ℝ) / 2))
              = (α / 2 * Real.sqrt (n : ℝ)) ^ m := by rw [mul_pow, hsq_rpow]
            _ ≤ Real.exp (α / 2 * Real.sqrt (n : ℝ)) * (Nat.factorial m : ℝ) :=
                (div_le_iff₀ (by positivity)).mp hpow_exp
            _ = (Nat.factorial m : ℝ) * Real.exp (α / 2 * Real.sqrt (n : ℝ)) := mul_comm _ _
      _ = C₁ * ((n : ℝ) ^ (p_exp - (m : ℝ) / 2)) := by
          dsimp [C₁]; rw [Real.rpow_sub hn_pos]
          field_simp [(Real.rpow_pos_of_pos hn_pos ((m : ℝ) / 2)).ne',
            (show (α / 2) ^ m ≠ 0 by positivity), hc_pre_pos.ne']
      _ ≤ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hn_rpow (by positivity)
      _ = C₁ / Real.sqrt (n : ℝ) := by
          rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hconst_eq :
      2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) / Real.sqrt (2 * Real.pi * α) = c_pre := by
    have h8k : (8 : ℝ) ^ (-(3 + (k : ℝ)) / 4) = 2 ^ (-3 * (3 + (k : ℝ)) / 4) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have ha_eq : a = (k : ℝ) / 3 * (2 : ℝ) ^ (-3 : ℝ) := by dsimp [a]; norm_num; ring
    have h2pi_sqrt : Real.sqrt (2 * Real.pi * α) =
        2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ) := by
      have h1 : 2 * Real.pi * α = 2 ^ (3 : ℝ) * Real.pi ^ 2 * a ^ (1 / 2 : ℝ) := by
        dsimp [α]; rw [Real.sqrt_eq_rpow]; ring
      rw [h1, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul ha_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num
    rw [h2pi_sqrt]
    have hdiv_pi :
        2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) /
          (2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ)) =
        2 ^ (-(1 / 2 : ℝ)) * a ^ ((1 + (k : ℝ)) / 4) := by
      have ha_sub : a ^ ((k : ℝ) / 4 + 1 / 2) / a ^ (1 / 4 : ℝ) = a ^ ((1 + (k : ℝ)) / 4) := by
        rw [← Real.rpow_sub ha_pos]; congr 1; ring
      have h2_sub : (2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_sub two_pos]; congr 1; norm_num
      calc 2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) /
            (2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ))
          = (2 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (Real.pi / Real.pi) *
              (a ^ ((k : ℝ) / 4 + 1 / 2) / a ^ (1 / 4 : ℝ)) := by ring
        _ = 2 ^ (-(1 / 2 : ℝ)) * 1 * a ^ ((1 + (k : ℝ)) / 4) := by
            rw [div_self Real.pi_pos.ne', h2_sub, ha_sub]
        _ = 2 ^ (-(1 / 2 : ℝ)) * a ^ ((1 + (k : ℝ)) / 4) := by ring
    rw [hdiv_pi, ha_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, show c_pre = 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
        (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) by dsimp [c_pre]; rw [h8k]]
    have h2_tot : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4)) =
        2 * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) := by
      rw [← Real.rpow_add two_pos,
        show (2 : ℝ) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]
      congr 1; ring
    calc 2 ^ (-(1 / 2 : ℝ)) * (((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
            (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4)))
        = (2 ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4))) *
            ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) := by ring
      _ = 2 * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) := by
          rw [h2_tot]
      _ = 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) := by
          ring
  let C_f1 : ℝ := C_bes * Real.sqrt (2 * Real.pi) / (α / Real.sqrt 2)
  let C_f2 : ℝ := ((k : ℝ) + 3) / 4 * 2 ^ ((k : ℝ) / 4 + 7 / 4) * a
  let C_f3 : ℝ := α * a
  let C_ratio : ℝ := C_f1 * 2 ^ ((k : ℝ) / 4 + 3 / 4) + C_f2 + C_f3
  have hF123_bd : ∀ n : ℕ, 1 ≤ n →
      |rademacherMainProfile k (n : ℝ) / M n - 1| ≤ C_ratio / Real.sqrt (n : ℝ) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
    have hna : 1 / 2 ≤ (n : ℝ) - a := by linarith
    have hna_pos : 0 < (n : ℝ) - a := by linarith
    have hz_ge_half : (n : ℝ) / 2 ≤ (n : ℝ) - a := by linarith
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
    let z : ℝ := α * Real.sqrt ((n : ℝ) - a)
    have hz_ge1 : 1 ≤ z := by
      have hsq : 1 / Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) - a) := by
        have h1sq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        rw [h1sq]; exact Real.sqrt_le_sqrt hna
      have hmul : 2 * (1 / Real.sqrt 2) ≤ α * Real.sqrt ((n : ℝ) - a) :=
        mul_le_mul hα_ge1.le hsq (by positivity) hα_pos.le
      have h2sq : 1 ≤ 2 * (1 / Real.sqrt 2) := by
        rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr two_pos), one_mul]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact h2sq.trans hmul
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz_ge1
    let F₁ : ℝ := Real.sqrt (2 * Real.pi * z) * Real.exp (-z) * Real.besselI ν z
    let F₂ : ℝ := (((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4)
    let F₃ : ℝ := Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))
    have hF1_bd : |F₁ - 1| ≤ C_f1 / Real.sqrt (n : ℝ) := by
      have hsqrt_2pi_z :
          Real.sqrt (2 * Real.pi * z) * ((2 * Real.pi * z) ^ (-(1 / 2 : ℝ))) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have hF1_eq : F₁ - 1 = Real.sqrt (2 * Real.pi * z) * Real.exp (-z) *
          (Real.besselI ν z - (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z) := by
        calc F₁ - 1
            = Real.sqrt (2 * Real.pi * z) * Real.exp (-z) * Real.besselI ν z -
                (Real.sqrt (2 * Real.pi * z) * (2 * Real.pi * z) ^ (-(1 / 2 : ℝ))) *
                  (Real.exp (-z) * Real.exp z) := by
              dsimp [F₁]; rw [hsqrt_2pi_z, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ = Real.sqrt (2 * Real.pi * z) * Real.exp (-z) *
                (Real.besselI ν z - (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z) := by ring
      have hz_rpow : Real.sqrt (2 * Real.pi * z) * z ^ (-(3 / 2 : ℝ)) =
          Real.sqrt (2 * Real.pi) / z := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow z, mul_assoc,
          ← Real.rpow_add hz_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by ring,
          Real.rpow_neg_one, div_eq_mul_inv]
      have hz_lb : (α / Real.sqrt 2) * Real.sqrt (n : ℝ) ≤ z := by
        dsimp [z]
        have hsq : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) - a) := by
          rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hz_ge_half
        calc (α / Real.sqrt 2) * Real.sqrt (n : ℝ) = α * (Real.sqrt (n : ℝ) / Real.sqrt 2) := by
              ring
          _ ≤ α * Real.sqrt ((n : ℝ) - a) := mul_le_mul_of_nonneg_left hsq hα_pos.le
      rw [hF1_eq, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        abs_of_pos (Real.exp_pos (-z))]
      calc Real.sqrt (2 * Real.pi * z) * Real.exp (-z) *
            |Real.besselI ν z - (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z|
          ≤ Real.sqrt (2 * Real.pi * z) * Real.exp (-z) *
              (C_bes * z ^ (-(3 / 2 : ℝ)) * Real.exp z) := by
            gcongr; exact hbes_bd z hz_ge1
        _ = C_bes * (Real.sqrt (2 * Real.pi * z) * z ^ (-(3 / 2 : ℝ))) *
              (Real.exp (-z) * Real.exp z) := by ring
        _ = C_bes * Real.sqrt (2 * Real.pi) / z := by
            rw [hz_rpow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; ring
        _ ≤ C_bes * Real.sqrt (2 * Real.pi) / ((α / Real.sqrt 2) * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hz_lb
        _ = C_f1 / Real.sqrt (n : ℝ) := by dsimp [C_f1]; ring
    have hF2_range : (1 / 2 : ℝ) ≤ ((n : ℝ) - a) / (n : ℝ) ∧ ((n : ℝ) - a) / (n : ℝ) < 1 :=
      ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_lt_one hn_pos).mpr (by linarith)⟩
    have hF2_bd : |F₂ - 1| ≤ C_f2 / Real.sqrt (n : ℝ) ∧ |F₂| ≤ 2 ^ ((k : ℝ) / 4 + 3 / 4) := by
      set u : ℝ := ((n : ℝ) - a) / (n : ℝ)
      have hu_eq : 1 - u = a / (n : ℝ) := by dsimp [u]; field_simp [hn_pos.ne']; ring
      have hu_pos : 0 < u := by linarith [hF2_range.1]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hF2_ge1 : 1 ≤ F₂ := by
        dsimp [F₂]; change 1 ≤ u ^ (-((k : ℝ) + 3) / 4)
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hF2_range.2.le (by linarith)
      have hF2_le : F₂ ≤ 2 ^ ((k : ℝ) / 4 + 3 / 4) := by
        dsimp [F₂]; change u ^ (-((k : ℝ) + 3) / 4) ≤ _
        calc u ^ (-((k : ℝ) + 3) / 4) ≤ (1 / 2 : ℝ) ^ (-((k : ℝ) + 3) / 4) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hF2_range.1 (by linarith)
          _ = 2 ^ ((k : ℝ) / 4 + 3 / 4) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      have hMVT : F₂ - 1 ≤ C_f2 / (n : ℝ) := by
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun t : ℝ ↦ t ^ (-((k : ℝ) + 3) / 4))
          (fun t : ℝ ↦ (-((k : ℝ) + 3) / 4) * t ^ (-((k : ℝ) + 3) / 4 - 1))
          hF2_range.2
          (fun t ht ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousAt.continuousWithinAt)
          (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
        have hξ_ge : 1 / 2 ≤ ξ := hF2_range.1.trans hξ.1.le
        have hder_le : ((k : ℝ) + 3) / 4 * ξ ^ (-((k : ℝ) + 3) / 4 - 1) ≤
            ((k : ℝ) + 3) / 4 * 2 ^ ((k : ℝ) / 4 + 7 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ξ ^ (-((k : ℝ) + 3) / 4 - 1) ≤ (1 / 2 : ℝ) ^ (-((k : ℝ) + 3) / 4 - 1) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hξ_ge (by linarith)
            _ = 2 ^ ((k : ℝ) / 4 + 7 / 4) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
        have heq : F₂ - 1 = (1 - u) * (((k : ℝ) + 3) / 4 * ξ ^ (-((k : ℝ) + 3) / 4 - 1)) := by
          have hne : 1 - u ≠ 0 := by linarith [hF2_range.2]
          rw [eq_div_iff hne] at hslope
          dsimp [F₂]; change u ^ (-((k : ℝ) + 3) / 4) - 1 = _
          rw [Real.one_rpow] at hslope; linarith
        rw [heq, hu_eq]
        calc a / (n : ℝ) * (((k : ℝ) + 3) / 4 * ξ ^ (-((k : ℝ) + 3) / 4 - 1))
            ≤ a / (n : ℝ) * (((k : ℝ) + 3) / 4 * 2 ^ ((k : ℝ) / 4 + 7 / 4)) := by gcongr
          _ = C_f2 / (n : ℝ) := by dsimp [C_f2]; ring
      have hF2_sqrt : F₂ - 1 ≤ C_f2 / Real.sqrt (n : ℝ) :=
        hMVT.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos)
          hsqrt_le_n)
      have hF2_pos : 0 < F₂ := by positivity
      exact ⟨by rwa [abs_of_nonneg (sub_nonneg.mpr hF2_ge1)], by rwa [abs_of_pos hF2_pos]⟩
    have hF3_bd : |F₃ - 1| ≤ C_f3 / Real.sqrt (n : ℝ) ∧ |F₃| ≤ 1 := by
      have hsq_le : Real.sqrt ((n : ℝ) - a) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hF3_pos : 0 < F₃ := Real.exp_pos _
      have hF3_le1 : F₃ ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hα_pos.le (sub_nonpos.mpr hsq_le))
      have hsum_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - a)) = a := by
        rw [show (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - a)) =
            Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - a) ^ 2 by ring,
          Real.sq_sqrt hn_pos.le, Real.sq_sqrt hna_pos.le]; ring
      have hden_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - a) :=
        le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hden_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - a) :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hn_pos) hden_ge
      have hdiff_sqrt : Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a) ≤ a / Real.sqrt (n : ℝ) := by
        rw [show Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a) =
            a / (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - a)) by
          field_simp [hden_pos.ne']; linarith [hsum_sq]]
        exact div_le_div_of_nonneg_left ha_pos.le (Real.sqrt_pos.mpr hn_pos) hden_ge
      have h1mF3 : 1 - F₃ ≤ C_f3 / Real.sqrt (n : ℝ) := by
        have hexp_ge : 1 - α * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a)) ≤ F₃ := by
          have := Real.add_one_le_exp (-(α * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a))))
          dsimp [F₃]
          rw [show α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)) =
            -(α * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a))) by ring]
          linarith
        calc 1 - F₃ ≤ α * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - a)) := by linarith
          _ ≤ α * (a / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff_sqrt hα_pos.le
          _ = C_f3 / Real.sqrt (n : ℝ) := by dsimp [C_f3]; ring
      exact ⟨by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hF3_le1)]; exact h1mF3,
        by rwa [abs_of_pos hF3_pos]⟩
    have hprof_eq : rademacherMainProfile k (n : ℝ) / M n = F₁ * F₂ * F₃ := by
      have hM_eq := hM_eq_fn n hn1
      have hsqrt_na : Real.sqrt (2 * Real.pi * z) =
          Real.sqrt (2 * Real.pi * α) * ((n : ℝ) - a) ^ (1 / 4 : ℝ) := by
        dsimp [z]
        rw [show 2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a)) =
            (2 * Real.pi * α) * Real.sqrt ((n : ℝ) - a) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) - a),
          Real.sqrt_eq_rpow (((n : ℝ) - a) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hna_pos.le]
        congr 2; norm_num
      have hexp_prod : Real.exp (-z) * F₃ = (Real.exp (α * Real.sqrt (n : ℝ)))⁻¹ := by
        dsimp [z, F₃]; rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      have hpow_na : ((n : ℝ) - a) ^ (1 / 4 : ℝ) * F₂ =
          ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) ^ (-p_exp))⁻¹ := by
        dsimp [F₂, p_exp]
        rw [Real.div_rpow hna_pos.le hn_pos.le, show -((k : ℝ) + 3) / 4 = -((3 + (k : ℝ)) / 4) by
            ring, div_eq_mul_inv]
        calc ((n : ℝ) - a) ^ (1 / 4 : ℝ) *
              (((n : ℝ) - a) ^ (-((3 + (k : ℝ)) / 4)) * ((n : ℝ) ^ (-((3 + (k : ℝ)) / 4)))⁻¹)
            = (((n : ℝ) - a) ^ (1 / 4 : ℝ) * ((n : ℝ) - a) ^ (-((3 + (k : ℝ)) / 4))) *
                ((n : ℝ) ^ (-((3 + (k : ℝ)) / 4)))⁻¹ := by ring
          _ = ((n : ℝ) - a) ^ ((1 / 4 : ℝ) + -((3 + (k : ℝ)) / 4)) *
                ((n : ℝ) ^ (-((3 + (k : ℝ)) / 4)))⁻¹ := by rw [Real.rpow_add hna_pos]
          _ = ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
                ((n : ℝ) ^ (-((3 + (k : ℝ)) / 4)))⁻¹ := by congr 2; ring
      have hF_simp : F₁ * F₂ * F₃ = Real.sqrt (2 * Real.pi * α) *
          ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((n : ℝ) ^ (-p_exp))⁻¹ * (Real.exp (α * Real.sqrt (n : ℝ)))⁻¹ * Real.besselI ν z := by
        dsimp [F₁]
        calc (Real.sqrt (2 * Real.pi * z) * Real.exp (-z) * Real.besselI ν z) * F₂ * F₃
            = (Real.sqrt (2 * Real.pi * z) * F₂) * (Real.exp (-z) * F₃) * Real.besselI ν z := by
              ring
          _ = (Real.sqrt (2 * Real.pi * α) *
                (((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) ^ (-p_exp))⁻¹)) *
                (Real.exp (α * Real.sqrt (n : ℝ)))⁻¹ * Real.besselI ν z := by
              rw [hsqrt_na, mul_assoc (Real.sqrt (2 * Real.pi * α)), hpow_na, hexp_prod]
          _ = _ := by ring
      have hMn_ne : M n ≠ 0 := (hM_pos n hn1).ne'
      rw [div_eq_iff hMn_ne, hM_eq, hF_simp]
      have hn_ne : (n : ℝ) ^ (-p_exp) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have he_ne : Real.exp (α * Real.sqrt (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hs_ne : Real.sqrt (2 * Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hc_mul :
          c_pre * Real.sqrt (2 * Real.pi * α) = 2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) := by
        rw [← hconst_eq]; field_simp [hs_ne]
      calc rademacherMainProfile k (n : ℝ)
          = (2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
              Real.besselI ν z := by
            rw [rademacherMainProfile_def]
            have hz_eq : 4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) = z := by
              dsimp [z, α, a]; rw [Real.sqrt_mul ha_pos.le]; ring
            dsimp [a, ν]; rw [hz_eq]; ring
        _ = (c_pre * Real.sqrt (2 * Real.pi * α)) * ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
              Real.besselI ν z := by rw [hc_mul]
        _ = _ := by field_simp [hn_ne, he_ne]
    rw [hprof_eq]
    have hsplit : F₁ * F₂ * F₃ - 1 = (F₁ - 1) * F₂ * F₃ + (F₂ - 1) * F₃ + (F₃ - 1) := by ring
    rw [hsplit]
    calc |(F₁ - 1) * F₂ * F₃ + (F₂ - 1) * F₃ + (F₃ - 1)|
        ≤ |(F₁ - 1) * F₂ * F₃ + (F₂ - 1) * F₃| + |F₃ - 1| := abs_add_le _ _
      _ ≤ |(F₁ - 1) * F₂ * F₃| + |(F₂ - 1) * F₃| + |F₃ - 1| := by
            linarith [abs_add_le ((F₁ - 1) * F₂ * F₃) ((F₂ - 1) * F₃)]
      _ = |F₁ - 1| * |F₂| * |F₃| + |F₂ - 1| * |F₃| + |F₃ - 1| := by
            rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (C_f1 / Real.sqrt (n : ℝ)) * (2 ^ ((k : ℝ) / 4 + 3 / 4)) * 1 +
            (C_f2 / Real.sqrt (n : ℝ)) * 1 + C_f3 / Real.sqrt (n : ℝ) := by
          refine add_le_add (add_le_add ?_ ?_) hF3_bd.1
          · exact mul_le_mul (mul_le_mul hF1_bd hF2_bd.2 (abs_nonneg _) (by positivity))
              hF3_bd.2 (abs_nonneg _) (by positivity)
          · exact mul_le_mul hF2_bd.1 hF3_bd.2 (abs_nonneg _) (by positivity)
      _ = C_ratio / Real.sqrt (n : ℝ) := by dsimp [C_ratio]; ring
  refine ⟨C₁ + C_ratio, by positivity, fun n hn1 ↦ ?_⟩
  have hM_p := hM_pos n hn1
  calc |(coloredPartitionCount k n : ℝ) / M n - 1|
      = |((coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)) / M n +
          (rademacherMainProfile k (n : ℝ) / M n - 1)| := by
        congr 1; field_simp [hM_p.ne']; ring
    _ ≤ |((coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)) / M n| +
          |rademacherMainProfile k (n : ℝ) / M n - 1| := abs_add_le _ _
    _ = |(coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)| / M n +
          |rademacherMainProfile k (n : ℝ) / M n - 1| := by
        rw [abs_div, abs_of_pos hM_p]
    _ ≤ C₁ / Real.sqrt (n : ℝ) + C_ratio / Real.sqrt (n : ℝ) :=
        add_le_add (hF0_bd n hn1) (hF123_bd n hn1)
    _ = (C₁ + C_ratio) / Real.sqrt (n : ℝ) := by ring

/-- Hardy--Ramanujan--Rademacher asymptotic equivalence (`\eqref{asym-pk}`) for $p_k(n)$ when
`1 ≤ k ≤ 12`. -/
theorem coloredPartitionCount_isEquivalent {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    (fun n : ℕ ↦ (coloredPartitionCount k n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
          Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) := by
  obtain ⟨C, hC, hbd⟩ := coloredPartitionCount_asymp_one_div_sqrt hk1 hk12
  refine isEquivalent_of_tendsto_one ?_
  have hlim0 : Tendsto (fun n : ℕ ↦ C / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsub : Tendsto (fun n : ℕ ↦ (coloredPartitionCount k n : ℝ) /
      (2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
        Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbd n hn
  convert hsub.add (tendsto_const_nhds (x := (1 : ℝ))) using 1
  · ext n; simp
  · norm_num

/-! ### 5. Exact $k = 3$ Rademacher Series Representation (`\eqref{p3-f}`) -/

private lemma coloredPartitionRademacherTerm_three_eq {n p : ℕ} (hn1 : 1 ≤ n) :
    coloredPartitionRademacherTerm 3 n p =
      if p = 0 then 0
      else
        ((2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) *
          (sumA p 3 (n : ℤ) 0 / (p : ℂ)) *
          (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [coloredPartitionRademacherTerm_def, ite_eq_right hp, ite_eq_right hp]
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1; linarith
  have hpref :
      2 * Real.pi * ((n : ℝ) - ((3 : ℕ) : ℝ) / 24) ^ (-(((3 : ℕ) : ℝ) / 4 + 1 / 2)) *
          (((3 : ℕ) : ℝ) / 24) ^ (((3 : ℕ) : ℝ) / 4 + 1 / 2) =
        2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) := by
    have h1 : (8 : ℝ)⁻¹ ^ (-(5 / 4 : ℝ)) * (8 : ℝ)⁻¹ ^ (5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    rw [show ((3 : ℕ) : ℝ) / 24 = (8 : ℝ)⁻¹ by norm_num,
      show -(((3 : ℕ) : ℝ) / 4 + 1 / 2) = -(5 / 4 : ℝ) by norm_num,
      show ((3 : ℕ) : ℝ) / 4 + 1 / 2 = (5 / 4 : ℝ) by norm_num,
      show (n : ℝ) - (8 : ℝ)⁻¹ = (8 * (n : ℝ) - 1) * (8 : ℝ)⁻¹ by ring,
      Real.mul_rpow h8n1.le (by norm_num)]
    calc 2 * Real.pi * ((8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) * (8 : ℝ)⁻¹ ^ (-(5 / 4 : ℝ))) *
          (8 : ℝ)⁻¹ ^ (5 / 4 : ℝ)
        = 2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) *
            ((8 : ℝ)⁻¹ ^ (-(5 / 4 : ℝ)) * (8 : ℝ)⁻¹ ^ (5 / 4 : ℝ)) := by ring
      _ = 2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) := by rw [h1, mul_one]
  have harg : 4 * Real.pi / (p : ℝ) *
        Real.sqrt (((3 : ℕ) : ℝ) / 24 * ((n : ℝ) - ((3 : ℕ) : ℝ) / 24)) =
      muThree n / (p : ℝ) := by
    rw [muThree_def]
    have hrad : ((3 : ℕ) : ℝ) / 24 * ((n : ℝ) - ((3 : ℕ) : ℝ) / 24) =
        (2 * (n : ℝ) - 1 / 4) * (1 / 4 : ℝ) ^ 2 := by norm_num; ring
    rw [hrad, Real.sqrt_mul (by linarith [h8n1]), Real.sqrt_sq (by norm_num)]
    ring
  have hord : ((3 : ℕ) : ℝ) / 2 + 1 = (5 / 2 : ℝ) := by norm_num
  rw [hpref, harg, hord]

/-- Exact $k = 3$ Rademacher series identity (`\eqref{p3-f}` repaired exponent `-(5 / 4)`) for
$n \ge 1$ (`HasSum` form over `ℂ`). -/
theorem hasSum_coloredPartitionCount_three {n : ℕ} (hn1 : 1 ≤ n) :
    HasSum (fun p : ℕ ↦
      if p = 0 then 0
      else
        ((2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) *
          (sumA p 3 (n : ℤ) 0 / (p : ℂ)) *
          (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ))
      (coloredPartitionCount 3 n : ℂ) :=
  (hasSum_coloredPartitionCount_rademacher (k := 3) (n := n) (by omega) (by omega) hn1).congr_fun
    fun p ↦ (coloredPartitionRademacherTerm_three_eq hn1).symm

/-- Exact $k = 3$ Rademacher series representation (`\eqref{p3-f}` repaired exponent `-(5 / 4)`)
for $n \ge 1$ (`tsum` form over `ℂ`). -/
theorem coloredPartitionCount_three_eq_tsum {n : ℕ} (hn1 : 1 ≤ n) :
    (coloredPartitionCount 3 n : ℂ) =
      ∑' p : ℕ,
        if p = 0 then 0
        else
          ((2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) *
            (sumA p 3 (n : ℤ) 0 / (p : ℂ)) *
            (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ) :=
  (hasSum_coloredPartitionCount_three hn1).tsum_eq.symm

/-- Real-valued $k = 3$ Rademacher series representation (`\eqref{p3-f}` repaired exponent
`-(5 / 4)`) for $n \ge 1$. -/
theorem coloredPartitionCount_three_eq_tsum_real {n : ℕ} (hn1 : 1 ≤ n) :
    (coloredPartitionCount 3 n : ℝ) =
      ∑' p : ℕ,
        if p = 0 then 0
        else
          (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
            ((sumA p 3 (n : ℤ) 0).re / (p : ℝ)) *
            Real.besselI (5 / 2) (muThree n / (p : ℝ)) := by
  have hre := Complex.reCLM.hasSum (hasSum_coloredPartitionCount_three hn1)
  have hterm : ∀ p : ℕ,
      Complex.reCLM
        (if p = 0 then 0
        else
          ((2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) *
            (sumA p 3 (n : ℤ) 0 / (p : ℂ)) *
            (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ)) =
      if p = 0 then 0
      else
        (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
          ((sumA p 3 (n : ℤ) 0).re / (p : ℝ)) *
          Real.besselI (5 / 2) (muThree n / (p : ℝ)) := fun p ↦ by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [ite_eq_right hp, ite_eq_right hp]
      change (((((2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) *
        (sumA p 3 (n : ℤ) 0 / (p : ℂ)) *
        (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ)))).re = _
      have hdiv : (sumA p 3 (n : ℤ) 0 / (p : ℂ)).re = (sumA p 3 (n : ℤ) 0).re / (p : ℝ) := by
        rw [div_eq_mul_inv, show ((p : ℂ)⁻¹) = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
      rw [mul_comm _ (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ), Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, hdiv]
      ring
  have hre' := hre.congr_fun fun p ↦ (hterm p).symm
  rw [Complex.reCLM_apply] at hre'
  simp only [Complex.natCast_re] at hre'
  exact hre'.tsum_eq.symm

end Papers.arxiv_2304_06316
