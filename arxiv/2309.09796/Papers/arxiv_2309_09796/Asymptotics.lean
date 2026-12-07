module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v2), https://arxiv.org/abs/2309.09796v2.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2309_09796.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.AbelSummation
import Papers.arxiv_2309_09796.Errata
import Papers.arxiv_2309_09796.MajorArcs
import Papers.arxiv_2309_09796.MinorArcs
import Papers.arxiv_2309_09796.SiegelWalfisz

/-!
# Large-`c` Asymptotics, Main Theorems, and Conjecture 1 (`arXiv:2309.09796v2`)

Completes the Hardy–Littlewood circle-method asymptotic in the large-$c$ regime
($c \ge (\log g_{c,d})^{43}$), combines it with the small-$c$ Siegel–Walfisz bound to establish
the weighted asymptotic formula , carries out the partial-summation transition
– to unweighted primes, proves the main theorem  and
Ramírez Alfonsín–Skałba conjecture , and deduces  from
Yuchen Ding, Wenguang Zhai, and Lilu Zhao, *On a conjecture of Ramírez Alfonsín and Skałba II*
(`arXiv:2309.09796v2`, `main.tex`).

## Main declarations

- **Large-$c$ asymptotic formula (, `main.tex` lines 471–478)**:
  - `Papers.arxiv_2309_09796.exists_abs_vonMangoldtRepSum_sub_half_le_of_log_rpow_le`:
    $|\psi_{c,d} - g_{c,d}/2| \le C\, g_{c,d} / \log g_{c,d}$ when
    $c \ge (\log g_{c,d})^{43}$ and $(c, d) \neq (2, 3)$.
- **Weighted prime-power asymptotic (, `main.tex` lines 155–158, 471–505)**:
  - `Papers.arxiv_2309_09796.vonMangoldtRepSum_asymptotic`: $\psi_{c,d} \sim g_{c,d} / 2$ as
    $c \to \infty$.
- **Abel-summation transition (–, `main.tex` lines 508–524)**:
  - `Papers.arxiv_2309_09796.primeRepCount_eq_primeThetaRepSum_div_log_add_integral`,
  - `Papers.arxiv_2309_09796.integral_primeThetaRepSum_div_log_sq_le`,
  - `Papers.arxiv_2309_09796.abs_primeThetaRepSum_sub_vonMangoldtRepSum_le`.
- **Main theorem, Conjecture 1, and Corollary 1**:
  - `Papers.arxiv_2309_09796.primeRepCount_asymptotic`,
  - `Papers.arxiv_2309_09796.ramirezAlfonsinSkalbaConjecture`,
  - `Papers.arxiv_2309_09796.sum_coprime_apVonMangoldtSum_asymptotic`.

## Source correspondence

- `main.tex`:
  - Section 5 (, lines 471–478):
    `exists_abs_vonMangoldtRepSum_sub_half_le_of_log_rpow_le`.
  - Sections 1 & 5 (, lines 155–158, 471–505): `vonMangoldtRepSum_asymptotic`.
  - Section 5 (–, lines 508–524):
    `primeRepCount_eq_primeThetaRepSum_div_log_add_integral`,
    `integral_primeThetaRepSum_div_log_sq_le`,
    `abs_primeThetaRepSum_sub_vonMangoldtRepSum_le`.
  - Sections 1 & 5 (, , lines 117–120, 135–138, 525–531):
    `primeRepCount_asymptotic`, `ramirezAlfonsinSkalbaConjecture`.
  - Sections 1 & 5 (, lines 162–166, 533–535):
    `sum_coprime_apVonMangoldtSum_asymptotic`.

## Formalization Notes

None in Section 5 (, –, , ,
); see `Papers/arxiv_2309_09796/Errata.lean` for the $O((\log g_{c,d})^2)$
corrections in intermediate Equation , which are absorbed cleanly here.
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Finset MeasureTheory Real
open scoped ArithmeticFunction

/-! ### 1. Elementary Threshold and Logarithmic Helpers -/

private lemma log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  linarith [Real.log_two_lt_d9]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [Real.log_four_eq]
  linarith [log_two_le_three_quarters]

private lemma frobeniusBound_ge_self {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    c ≤ frobeniusBound c d := by
  have hsq := sq_sub_sub_one_le_frobeniusBound (by omega : 1 < c) hcd
  have h2c : 2 * c + 1 ≤ c ^ 2 := by nlinarith
  omega

private lemma rpow_29_mul_exp_neg_sqrt_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s → s ^ (29 : ℕ) * Real.exp (-κ * Real.sqrt s) ≤ K := by
  let K : ℝ := (Nat.factorial 58 : ℝ) / κ ^ 58
  refine ⟨K, by positivity, fun s hs ↦ ?_⟩
  let u : ℝ := Real.sqrt s
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg s
  have hsq : u ^ 2 = s := Real.sq_sqrt hs
  have hs29 : s ^ (29 : ℕ) = u ^ (58 : ℕ) := by
    calc s ^ (29 : ℕ) = (u ^ 2) ^ 29 := by rw [hsq]
      _ = u ^ (58 : ℕ) := by ring
  have hexp := Real.pow_div_factorial_le_exp (κ * u) (mul_nonneg hκ.le hu_nn) 58
  have hu58 : u ^ (58 : ℕ) ≤ K * Real.exp (κ * u) := by
    have hmul : κ ^ 58 * u ^ (58 : ℕ) / (Nat.factorial 58 : ℝ) ≤ Real.exp (κ * u) := by
      simpa [mul_pow] using hexp
    have hfact_pos : (0 : ℝ) < Nat.factorial 58 := Nat.cast_pos.mpr (Nat.factorial_pos 58)
    have hκ58_pos : (0 : ℝ) < κ ^ 58 := pow_pos hκ 58
    have h1 : u ^ (58 : ℕ) * (κ ^ 58 / (Nat.factorial 58 : ℝ)) ≤ Real.exp (κ * u) := by
      have hid : u ^ (58 : ℕ) * (κ ^ 58 / (Nat.factorial 58 : ℝ)) =
          κ ^ 58 * u ^ (58 : ℕ) / (Nat.factorial 58 : ℝ) := by ring
      linarith
    have hinv : K = (κ ^ 58 / (Nat.factorial 58 : ℝ))⁻¹ := by
      dsimp only [K]; rw [inv_div]
    rw [hinv]
    exact (le_inv_mul_iff₀ (div_pos hκ58_pos hfact_pos)).mpr (by linarith)
  calc s ^ (29 : ℕ) * Real.exp (-κ * Real.sqrt s)
      = u ^ (58 : ℕ) * Real.exp (-κ * u) := by rw [hs29]
    _ ≤ (K * Real.exp (κ * u)) * Real.exp (-κ * u) :=
        mul_le_mul_of_nonneg_right hu58 (Real.exp_pos _).le
    _ = K * (Real.exp (κ * u) * Real.exp (-κ * u)) := by ring
    _ = K := by
        rw [← Real.exp_add, show κ * u + -κ * u = 0 by ring, Real.exp_zero, mul_one]

private lemma log_seven_le_mul_rpow_fifth {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ (7 : ℕ) ≤ ((Nat.factorial 7 : ℝ) * 5 ^ 7) * x ^ (1 / 5 : ℝ) := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp := Real.pow_div_factorial_le_exp (Real.log x / 5) (by positivity) 7
  have hrpow : Real.exp (Real.log x / 5) = x ^ (1 / 5 : ℝ) := by
    rw [show Real.log x / 5 = Real.log x * (1 / 5 : ℝ) by ring,
      ← Real.rpow_def_of_pos (by linarith : 0 < x)]
  rw [hrpow, div_pow] at hexp
  have hc_pos : (0 : ℝ) < (Nat.factorial 7 : ℝ) * 5 ^ 7 := by positivity
  have hdiv : (Real.log x) ^ (7 : ℕ) / ((Nat.factorial 7 : ℝ) * 5 ^ 7) ≤ x ^ (1 / 5 : ℝ) := by
    have hid : (Real.log x) ^ (7 : ℕ) / ((Nat.factorial 7 : ℝ) * 5 ^ 7) =
        (Real.log x) ^ (7 : ℕ) / 5 ^ 7 / (Nat.factorial 7 : ℝ) := by ring
    rw [hid]
    exact hexp
  exact (div_le_iff₀ hc_pos).mp hdiv |> fun h ↦ h.trans_eq (by ring)

private lemma log_sq_le_eight_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 8 * Real.sqrt x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 2
  have hrpow : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [show Real.log x / 2 = Real.log x * (1 / 2 : ℝ) by ring,
      ← Real.rpow_def_of_pos (by linarith : 0 < x), ← Real.sqrt_eq_rpow]
  rw [hrpow, div_pow] at hexp
  have hnum : (Real.log x) ^ 2 / 8 = (Real.log x) ^ 2 / 2 ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) := by
    norm_num [Nat.factorial]; ring
  linarith

private lemma three_lt_log_frobeniusBound_of_log_rpow_le {c d : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3))
    (hreg : (Real.log (frobeniusBound c d)) ^ (43 : ℝ) ≤ (c : ℝ)) :
    40 ≤ c ∧ 3 < Real.log (frobeniusBound c d) := by
  set g : ℕ := frobeniusBound c d
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne
  have hlog3 : (1.09 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlogg : (1.09 : ℝ) < Real.log (g : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg3))
  have hpow40 : (40 : ℝ) ≤ (Real.log (g : ℝ)) ^ (43 : ℕ) := by
    have h40 : (40 : ℝ) ≤ (1.09 : ℝ) ^ (43 : ℕ) := by norm_num
    exact h40.trans (pow_le_pow_left₀ (by norm_num) hlogg.le 43)
  have hnat43 : (Real.log (g : ℝ)) ^ (43 : ℕ) = (Real.log (g : ℝ)) ^ (43 : ℝ) := by
    rw [show (43 : ℝ) = ((43 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hc40R : (40 : ℝ) ≤ (c : ℝ) := hpow40.trans (hnat43 ▸ hreg)
  have hc40 : 40 ≤ c := by exact_mod_cast hc40R
  have hg1559 : 1559 ≤ g := by
    have hsq := sq_sub_sub_one_le_frobeniusBound hc hcd
    have h40sq : 1559 ≤ c ^ 2 - c - 1 := by
      have hc_le : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
      have hc2_ge : 40 * c ≤ c ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right c hc40
      have h1 : 1 ≤ c ^ 2 - c := by omega
      have hcZ : (40 : ℤ) ≤ c := by exact_mod_cast hc40
      zify [hc_le, h1]
      nlinarith
    exact h40sq.trans hsq
  have hexp3 : Real.exp 3 < (g : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h27 : Real.exp 3 < 27 := by
      rw [h3]; nlinarith [Real.exp_pos 1]
    exact h27.trans_le (by exact_mod_cast (by omega : 27 ≤ g))
  exact ⟨hc40, (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < g))).mpr hexp3⟩

private lemma exists_nat_threshold_inv_log {A ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ x : ℝ, (X₀ : ℝ) ≤ x → A / Real.log x ≤ ε := by
  refine ⟨max 4 ⌈Real.exp (A / ε)⌉₊, le_max_left _ _, fun x hx ↦ ?_⟩
  have h4_le : (4 : ℝ) ≤ ((max 4 ⌈Real.exp (A / ε)⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  have hx4 : (4 : ℝ) ≤ x := h4_le.trans hx
  have hceil_le : (⌈Real.exp (A / ε)⌉₊ : ℝ) ≤ ((max 4 ⌈Real.exp (A / ε)⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hx_exp : Real.exp (A / ε) ≤ x :=
    (Nat.le_ceil (Real.exp (A / ε))).trans (hceil_le.trans hx)
  have hlog_ge : A / ε ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (A / ε)) hx_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  exact (div_le_iff₀ hlog_pos).mpr (by
    have h1 := (div_le_iff₀ hε).mp hlog_ge
    linarith [mul_comm ε (Real.log x)])

private lemma exists_nat_threshold_subexp {c₁ C₁ M : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hM : 0 < M) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ x : ℝ, (X₀ : ℝ) ≤ x → C₁ * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ M := by
  let s₀ : ℝ := max 0 (Real.log (C₁ / M) / c₁)
  refine ⟨max 4 ⌈Real.exp (s₀ ^ 2)⌉₊, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_exp : Real.exp (s₀ ^ 2) ≤ x :=
    (Nat.le_ceil (Real.exp (s₀ ^ 2))).trans
      ((by exact_mod_cast (le_max_right 4 ⌈Real.exp (s₀ ^ 2)⌉₊ :
        ⌈Real.exp (s₀ ^ 2)⌉₊ ≤ max 4 ⌈Real.exp (s₀ ^ 2)⌉₊) :
        (⌈Real.exp (s₀ ^ 2)⌉₊ : ℝ) ≤ max 4 ⌈Real.exp (s₀ ^ 2)⌉₊).trans hx)
  have hlog_ge : s₀ ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) hx_exp
    rwa [Real.log_exp] at h
  have hs : Real.log (C₁ / M) / c₁ ≤ Real.sqrt (Real.log x) := by
    calc Real.log (C₁ / M) / c₁ ≤ s₀ := le_max_right _ _
      _ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog_ge
  have hmul : Real.log (C₁ / M) ≤ c₁ * Real.sqrt (Real.log x) := by
    rw [mul_comm]; exact (div_le_iff₀ hc₁).mp hs
  have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ M / C₁ := by
    calc Real.exp (-c₁ * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log (C₁ / M)) := Real.exp_le_exp.mpr (by linarith)
      _ = M / C₁ := by rw [Real.exp_neg, Real.exp_log (div_pos hC₁ hM), inv_div]
  calc C₁ * Real.exp (-c₁ * Real.sqrt (Real.log x))
      ≤ C₁ * (M / C₁) := mul_le_mul_of_nonneg_left hexp hC₁.le
    _ = M := mul_div_cancel₀ M hC₁.ne'

private lemma exists_nat_threshold_inv_sqrt {A M : ℝ} (hA : 0 ≤ A) (hM : 0 < M) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ x : ℝ, (X₀ : ℝ) ≤ x → A / Real.sqrt x ≤ M := by
  refine ⟨max 4 ⌈(A / M) ^ 2⌉₊, le_max_left _ _, fun x hx ↦ ?_⟩
  have h4_le : (4 : ℝ) ≤ ((max 4 ⌈(A / M) ^ (2 : ℕ)⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  have hx4 : (4 : ℝ) ≤ x := h4_le.trans hx
  have hceil_le : (⌈(A / M) ^ (2 : ℕ)⌉₊ : ℝ) ≤ ((max 4 ⌈(A / M) ^ (2 : ℕ)⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hx_sq : (A / M) ^ 2 ≤ x :=
    (Nat.le_ceil ((A / M) ^ 2)).trans (hceil_le.trans hx)
  have hsqrt : A / M ≤ Real.sqrt x := by
    calc A / M = Real.sqrt ((A / M) ^ 2) := (Real.sqrt_sq (div_nonneg hA hM.le)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_sq
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  exact (div_le_iff₀ hsqrt_pos).mpr (by
    have h1 := (div_le_iff₀ hM).mp hsqrt
    linarith [mul_comm M (Real.sqrt x)])

/-! ### 2. Large-`c` Formula and Weighted Asymptotic -/

/-- **Large-`c` Hardy–Littlewood asymptotic formula** (, `main.tex` lines
471–478): there exists an absolute constant $C > 0$ such that for all coprime $1 < c < d$ with
$(c, d) \neq (2, 3)$ and $c \ge (\log g_{c,d})^{43}$,
$\left|\psi_{c,d} - \frac{g_{c,d}}{2}\right| \le C\,\frac{g_{c,d}}{\log g_{c,d}}$. -/
theorem exists_abs_vonMangoldtRepSum_sub_half_le_of_log_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ c d : ℕ,
      1 < c → c < d → Nat.Coprime c d → ¬ (c = 2 ∧ d = 3) →
        (Real.log (frobeniusBound c d)) ^ (43 : ℝ) ≤ (c : ℝ) →
        |vonMangoldtRepSum c d - (frobeniusBound c d : ℝ) / 2| ≤
          C * ((frobeniusBound c d : ℝ) / Real.log (frobeniusBound c d)) := by
  obtain ⟨κ₁, C_M, hκ₁_pos, hC_M_pos, hMaj⟩ := exists_norm_integral_majorArcs_sub_half_le
  obtain ⟨K₁, hK₁_pos, hK₁_bd⟩ := rpow_29_mul_exp_neg_sqrt_le hκ₁_pos
  let K₂ : ℝ := (Nat.factorial 7 : ℝ) * 5 ^ 7
  let C : ℝ := C_M * (2 + K₁ + 2) + 20000000 * (2 + K₂)
  refine ⟨C, by positivity, fun c d hc hcd hcop hne hreg ↦ ?_⟩
  set g : ℕ := frobeniusBound c d
  obtain ⟨_, hlogg3⟩ := three_lt_log_frobeniusBound_of_log_rpow_le hc hcd hcop hne hreg
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast one_le_frobeniusBound hc hcd
  set L : ℝ := Real.log (g : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set Q : ℕ := ⌊L ^ (14 : ℕ)⌋₊
  have hL14_ge2 : (2 : ℝ) ≤ L ^ (14 : ℕ) := by
    have h1 : (2 : ℝ) ≤ (3 : ℝ) ^ (14 : ℕ) := by norm_num
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hlogg3.le 14)
  have hQ : 1 ≤ Q := Nat.floor_pos.mpr (by linarith)
  have hQ_ub : (Q : ℝ) ≤ L ^ (14 : ℕ) := Nat.floor_le (by positivity)
  have hQ_lb : L ^ (14 : ℕ) / 2 ≤ (Q : ℝ) := by
    have hlt : L ^ (14 : ℕ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hc_ge_L43 : L ^ (43 : ℕ) ≤ (c : ℝ) := by
    rw [show (43 : ℝ) = ((43 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hreg
    exact hreg
  have hQc : (Q : ℝ) < (c : ℝ) ^ (1 / 3 : ℝ) := by
    have hQ3_le : (Q : ℝ) ^ (3 : ℕ) ≤ L ^ (42 : ℕ) := by
      calc (Q : ℝ) ^ (3 : ℕ) ≤ (L ^ (14 : ℕ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hQ_ub 3
        _ = L ^ (42 : ℕ) := by ring
    have hL42_lt : L ^ (42 : ℕ) < L ^ (43 : ℕ) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos hL_pos 42) (by linarith : 1 < L)
    have hQ3_lt_c : (Q : ℝ) ^ (3 : ℕ) < (c : ℝ) := (hQ3_le.trans_lt hL42_lt).trans_le hc_ge_L43
    have hrpow := Real.rpow_lt_rpow (by positivity) hQ3_lt_c (by positivity : (0 : ℝ) < 1 / 3)
    have hleft : ((Q : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (Q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hQlt : (Q : ℝ) < ((g : ℝ) / 2) ^ (1 / 3 : ℝ) :=
    Q_lt_frobeniusBound_div_two_rpow_of_lt_rpow hc hcd hcop hne hQ hQc
  have hsplit := vonMangoldtRepSum_eq_major_add_minor hc hcd hcop hQ hQlt
  have hMaj_bd := hMaj c d Q hc hcd hcop hne hQ hQc
  have hMin_bd := norm_integral_minorArcs_le hc hcd hcop hne hQ hQlt
  have hnorm_eq : |vonMangoldtRepSum c d - (g : ℝ) / 2| =
      ‖(vonMangoldtRepSum c d : ℂ) - ((g : ℝ) / 2 : ℂ)‖ := by
    have hcast : ((vonMangoldtRepSum c d - (g : ℝ) / 2 : ℝ) : ℂ) =
        (vonMangoldtRepSum c d : ℂ) - ((g : ℝ) / 2 : ℂ) := by
      push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖(vonMangoldtRepSum c d : ℂ) - ((g : ℝ) / 2 : ℂ)‖ ≤
      ‖(∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) -
          ((g : ℝ) / 2 : ℂ)‖ +
        ‖∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)‖ := by
    rw [hsplit, show ((∫ α in majorArcs c d Q,
          frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) +
        (∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α))) -
          ((g : ℝ) / 2 : ℂ) =
        ((∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) -
          ((g : ℝ) / 2 : ℂ)) +
        (∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α))
      by ring]
    exact norm_add_le _ _
  have hterm1 : (g : ℝ) / Q * L ^ 2 ≤ 2 * ((g : ℝ) / L) := by
    have hQ_inv : ((Q : ℝ))⁻¹ ≤ 2 / L ^ (14 : ℕ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hQ_pos (pow_pos hL_pos 14)]
      linarith
    have hL12 : L ≤ L ^ (12 : ℕ) := by
      calc L = L ^ (1 : ℕ) := (pow_one L).symm
        _ ≤ L ^ (12 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
    calc (g : ℝ) / Q * L ^ 2 = (g : ℝ) * (Q : ℝ)⁻¹ * L ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (g : ℝ) * (2 / L ^ (14 : ℕ)) * L ^ 2 := by gcongr
      _ = 2 * ((g : ℝ) / L ^ (12 : ℕ)) := by field_simp [hL_pos.ne']
      _ ≤ 2 * ((g : ℝ) / L) := by gcongr
  have hterm2 : (g : ℝ) * (Q : ℝ) ^ 2 * Real.exp (-κ₁ * Real.sqrt L) ≤ K₁ * ((g : ℝ) / L) := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ L ^ (28 : ℕ) := by
      calc (Q : ℝ) ^ 2 ≤ (L ^ (14 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_ub 2
        _ = L ^ (28 : ℕ) := by ring
    have hK1_le := hK₁_bd L hL_pos.le
    have hL28_le : L ^ (28 : ℕ) * Real.exp (-κ₁ * Real.sqrt L) ≤ K₁ / L := by
      rw [le_div_iff₀ hL_pos]
      calc L ^ (28 : ℕ) * Real.exp (-κ₁ * Real.sqrt L) * L
          = L ^ (29 : ℕ) * Real.exp (-κ₁ * Real.sqrt L) := by ring
        _ ≤ K₁ := hK1_le
    calc (g : ℝ) * (Q : ℝ) ^ 2 * Real.exp (-κ₁ * Real.sqrt L)
        ≤ (g : ℝ) * (L ^ (28 : ℕ) * Real.exp (-κ₁ * Real.sqrt L)) := by
          rw [mul_assoc]; gcongr
      _ ≤ (g : ℝ) * (K₁ / L) := by gcongr
      _ = K₁ * ((g : ℝ) / L) := by ring
  have hterm3 : (d : ℝ) * (Q : ℝ) ^ 3 ≤ 2 * ((g : ℝ) / L) := by
    have hcd2g : c * d ≤ 2 * g := mul_le_two_mul_frobeniusBound (by omega) hcd
    have hd_le : (d : ℝ) ≤ 2 * (g : ℝ) / (c : ℝ) := by
      have hc_pos : (0 : ℝ) < c := by positivity
      rw [le_div_iff₀ hc_pos, mul_comm (d : ℝ) (c : ℝ)]
      exact_mod_cast hcd2g
    have hQ3 : (Q : ℝ) ^ 3 ≤ L ^ (42 : ℕ) := by
      calc (Q : ℝ) ^ 3 ≤ (L ^ (14 : ℕ)) ^ 3 := pow_le_pow_left₀ (by positivity) hQ_ub 3
        _ = L ^ (42 : ℕ) := by ring
    have hc_inv : ((c : ℝ))⁻¹ ≤ (L ^ (43 : ℕ))⁻¹ :=
      inv_anti₀ (pow_pos hL_pos 43) hc_ge_L43
    calc (d : ℝ) * (Q : ℝ) ^ 3
        ≤ (2 * (g : ℝ) / (c : ℝ)) * L ^ (42 : ℕ) := by gcongr
      _ = 2 * (g : ℝ) * ((c : ℝ))⁻¹ * L ^ (42 : ℕ) := by ring
      _ ≤ 2 * (g : ℝ) * (L ^ (43 : ℕ))⁻¹ * L ^ (42 : ℕ) := by gcongr
      _ = 2 * ((g : ℝ) / L) := by field_simp [hL_pos.ne']
  have hterm4 : (g : ℝ) * L ^ 6 / Real.sqrt Q ≤ 2 * ((g : ℝ) / L) := by
    have hsqrt_lb : L ^ (7 : ℕ) / 2 ≤ Real.sqrt Q := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (L ^ (7 : ℕ) / 2) ^ 2 = L ^ (14 : ℕ) / 4 := by ring
        _ ≤ L ^ (14 : ℕ) / 2 := by linarith [pow_pos hL_pos 14]
        _ ≤ Q := hQ_lb
    have hsqrt_pos : 0 < L ^ (7 : ℕ) / 2 := by positivity
    calc (g : ℝ) * L ^ 6 / Real.sqrt Q
        ≤ (g : ℝ) * L ^ 6 / (L ^ (7 : ℕ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_lb
      _ = 2 * ((g : ℝ) / L) := by field_simp [hL_pos.ne']
  have hterm5 : (g : ℝ) ^ (4 / 5 : ℝ) * L ^ 6 ≤ K₂ * ((g : ℝ) / L) := by
    have h7 := log_seven_le_mul_rpow_fifth hg1
    have hmul : (g : ℝ) ^ (4 / 5 : ℝ) * L ^ (7 : ℕ) ≤ K₂ * (g : ℝ) := by
      calc (g : ℝ) ^ (4 / 5 : ℝ) * L ^ (7 : ℕ)
          ≤ (g : ℝ) ^ (4 / 5 : ℝ) * (K₂ * (g : ℝ) ^ (1 / 5 : ℝ)) := by gcongr
        _ = K₂ * ((g : ℝ) ^ (4 / 5 : ℝ) * (g : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = K₂ * (g : ℝ) := by
            rw [← Real.rpow_add hg_pos, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num, Real.rpow_one]
    rw [show K₂ * ((g : ℝ) / L) = K₂ * (g : ℝ) / L by ring, le_div_iff₀ hL_pos]
    calc (g : ℝ) ^ (4 / 5 : ℝ) * L ^ 6 * L = (g : ℝ) ^ (4 / 5 : ℝ) * L ^ (7 : ℕ) := by ring
      _ ≤ K₂ * (g : ℝ) := hmul
  have hMaj_bd' :
      ‖(∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) -
          ((g : ℝ) / 2 : ℂ)‖ ≤ C_M * (2 + K₁ + 2) * ((g : ℝ) / L) := by
    calc ‖(∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) -
            ((g : ℝ) / 2 : ℂ)‖
        ≤ C_M * ((g : ℝ) / Q * L ^ 2 + (g : ℝ) * (Q : ℝ) ^ 2 * Real.exp (-κ₁ * Real.sqrt L) +
            (d : ℝ) * (Q : ℝ) ^ 3) := hMaj_bd
      _ ≤ C_M * (2 * ((g : ℝ) / L) + K₁ * ((g : ℝ) / L) + 2 * ((g : ℝ) / L)) := by gcongr
      _ = C_M * (2 + K₁ + 2) * ((g : ℝ) / L) := by ring
  have hMin_bd' :
      ‖∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)‖ ≤
        20000000 * (2 + K₂) * ((g : ℝ) / L) := by
    calc ‖∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)‖
        ≤ 20000000 * ((g : ℝ) * L ^ 6 / Real.sqrt Q + (g : ℝ) ^ (4 / 5 : ℝ) * L ^ 6) := hMin_bd
      _ ≤ 20000000 * (2 * ((g : ℝ) / L) + K₂ * ((g : ℝ) / L)) := by gcongr
      _ = 20000000 * (2 + K₂) * ((g : ℝ) / L) := by ring
  rw [hnorm_eq]
  linarith [htri, show C * ((g : ℝ) / L) =
    C_M * (2 + K₁ + 2) * ((g : ℝ) / L) + 20000000 * (2 + K₂) * ((g : ℝ) / L) by dsimp [C]; ring]

private lemma exists_abs_vonMangoldtRepSum_sub_half_le_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 3 ≤ C₀ ∧
      ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
        |vonMangoldtRepSum c d - (frobeniusBound c d : ℝ) / 2| ≤
          ε * ((frobeniusBound c d : ℝ) / 2) := by
  intro ε hε
  obtain ⟨C₁, _, hlarge⟩ := exists_abs_vonMangoldtRepSum_sub_half_le_of_log_rpow_le
  obtain ⟨κ, C₂, hκ, _, hsmall⟩ :=
    exists_abs_vonMangoldtRepSum_sub_half_le_of_le_log_rpow 43 (by norm_num)
  obtain ⟨X₁, hX₁, hlog_bd⟩ := exists_nat_threshold_inv_log (A := 2 * C₁) hε
  obtain ⟨X₂, _, hexp_bd⟩ :=
    exists_nat_threshold_subexp hκ (by positivity : 0 < 2 * C₂) (by linarith : 0 < ε / 2)
  let X₃ : ℕ := ⌈4 * C₂ / ε⌉₊
  refine ⟨max X₁ (max X₂ X₃), (by omega : 3 ≤ 4).trans (hX₁.trans (le_max_left _ _)),
    fun c d hc hcd hcop ↦ ?_⟩
  have hX₁_le : (X₁ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast (le_max_left X₁ (max X₂ X₃)).trans hc
  have hX₂_le : (X₂ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_left X₂ X₃).trans (le_max_right X₁ _)).trans hc
  have hX₃_le : (X₃ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_right X₂ X₃).trans (le_max_right X₁ _)).trans hc
  have hc4 : 4 ≤ c := hX₁.trans ((le_max_left X₁ (max X₂ X₃)).trans hc)
  have hc3 : 3 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have hne23 : ¬ (c = 2 ∧ d = 3) := by omega
  set g : ℕ := frobeniusBound c d
  have hc_le_g : (c : ℝ) ≤ (g : ℝ) := by exact_mod_cast frobeniusBound_ge_self hc3 hcd
  have hc_pos : (0 : ℝ) < c := by positivity
  by_cases hreg : (Real.log (g : ℝ)) ^ (43 : ℝ) ≤ (c : ℝ)
  · have hbd := hlarge c d hc1 hcd hcop hne23 hreg
    have hinv_log : 2 * C₁ / Real.log (g : ℝ) ≤ ε :=
      hlog_bd (g : ℝ) (hX₁_le.trans hc_le_g)
    have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by
      have : (4 : ℝ) ≤ g := by exact_mod_cast hc4.trans (frobeniusBound_ge_self hc3 hcd)
      linarith)
    calc |vonMangoldtRepSum c d - (g : ℝ) / 2|
        ≤ C₁ * ((g : ℝ) / Real.log (g : ℝ)) := hbd
      _ = (2 * C₁ / Real.log (g : ℝ)) * ((g : ℝ) / 2) := by ring
      _ ≤ ε * ((g : ℝ) / 2) := mul_le_mul_of_nonneg_right hinv_log (by positivity)
  · push Not at hreg
    have hbd := hsmall c d hc1 hcd hcop hreg.le
    have h1 : 2 * C₂ / (c : ℝ) ≤ ε / 2 := by
      have hceil : 4 * C₂ / ε ≤ (c : ℝ) := (Nat.le_ceil _).trans hX₃_le
      rw [div_le_iff₀ hc_pos]
      have h2 := (div_le_iff₀ hε).mp hceil
      nlinarith
    have h2 : 2 * C₂ * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) ≤ ε / 2 :=
      hexp_bd (g : ℝ) (hX₂_le.trans hc_le_g)
    calc |vonMangoldtRepSum c d - (g : ℝ) / 2|
        ≤ C₂ * ((g : ℝ) / (c : ℝ) + (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := hbd
      _ = (2 * C₂ / (c : ℝ) + 2 * C₂ * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) *
            ((g : ℝ) / 2) := by ring
      _ ≤ (ε / 2 + ε / 2) * ((g : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity)
      _ = ε * ((g : ℝ) / 2) := by ring

/-- **Weighted Frobenius prime-power asymptotic formula** (, `main.tex` lines
155–158, 471–505): for relatively prime $1 < c < d$ with $c$ sufficiently large,
$\psi_{c,d} \sim \frac{g_{c,d}}{2}$ as $c \to \infty$. -/
theorem vonMangoldtRepSum_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 1 < C₀ ∧
      ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
        |vonMangoldtRepSum c d / ((frobeniusBound c d : ℝ) / 2) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨C₀, hC₀3, hbd⟩ := exists_abs_vonMangoldtRepSum_sub_half_le_ratio ε hε
  refine ⟨C₀, by omega, fun c d hc hcd hcop ↦ ?_⟩
  have hg_pos : (0 : ℝ) < (frobeniusBound c d : ℝ) / 2 := by
    have hpos := frobeniusBound_pos (by omega : 1 < c) hcd
    positivity
  have h1 := hbd c d hc hcd hcop
  rw [div_sub_one hg_pos.ne', abs_div, abs_of_pos hg_pos, div_le_iff₀ hg_pos]
  exact h1

/-! ### 3. Abel-Summation Transition (–) -/

private lemma pos_of_two_le_frobeniusBound {c d : ℕ} (hg : 2 ≤ frobeniusBound c d) :
    0 < c ∧ 0 < d := by
  rw [frobeniusBound_def] at hg
  constructor <;> by_contra hle <;> push Not at hle
  · have : c = 0 := by omega
    subst this; simp at hg
  · have : d = 0 := by omega
    subst this; simp at hg

private lemma primeThetaRepSum_eq_sum_indicator {c d : ℕ} (t : ℝ) :
    primeThetaRepSum c d t =
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        Set.indicator (primeRepFinset c d : Set ℕ) (fun n ↦ Real.log n) k := by
  rw [primeThetaRepSum_def, Finset.sum_filter]
  calc ∑ p ∈ primeRepFinset c d, (if p ≤ ⌊t⌋₊ then Real.log p else 0)
      = ∑ p ∈ primeRepFinset c d, (if p ∈ Finset.Icc 0 ⌊t⌋₊ then Real.log p else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [Finset.mem_Icc, Nat.zero_le, true_and]
    _ = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊,
          (if p ∈ primeRepFinset c d then Real.log p else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1; ext p; simp only [Finset.mem_filter]; exact and_comm
    _ = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
          Set.indicator (primeRepFinset c d : Set ℕ) (fun n ↦ Real.log n) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Set.indicator_apply, Finset.mem_coe]

private lemma integrableOn_primeThetaRepSum_div (c d : ℕ) :
    IntegrableOn (fun t ↦ primeThetaRepSum c d t / (t * (Real.log t) ^ 2))
      (Set.Icc 2 (frobeniusBound c d : ℝ)) := by
  let a : ℕ → ℝ := Set.indicator (primeRepFinset c d : Set ℕ) (fun n ↦ Real.log n)
  have hint_g : IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹)
      (Set.Icc 2 (frobeniusBound c d : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog_pos.ne')
    exact ContinuousAt.inv₀ (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden
  have hint_prod := integrableOn_mul_sum_Icc a (b := (frobeniusBound c d : ℝ)) (m := 0)
    (by norm_num) hint_g
  refine hint_prod.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  dsimp only
  rw [← primeThetaRepSum_eq_sum_indicator t, mul_comm, div_eq_mul_inv]

/-- **Abel-summation identity for representable primes** (, `main.tex` lines
511–513): whenever $2 \le g_{c,d}$,
$\pi_{c,d} = \frac{\vartheta_{c,d}(g_{c,d})}{\log g_{c,d}} +
\int_2^{g_{c,d}} \frac{\vartheta_{c,d}(t)}{t (\log t)^2}\,dt$. -/
theorem primeRepCount_eq_primeThetaRepSum_div_log_add_integral {c d : ℕ}
    (hg : 2 ≤ frobeniusBound c d) :
    (primeRepCount c d : ℝ) =
      primeThetaRepSum c d (frobeniusBound c d) / Real.log (frobeniusBound c d) +
        ∫ t in (2 : ℝ)..(frobeniusBound c d : ℝ),
          primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
  obtain ⟨hc_pos, hd_pos⟩ := pos_of_two_le_frobeniusBound hg
  set g : ℕ := frobeniusBound c d
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  let a : ℕ → ℝ := Set.indicator (primeRepFinset c d : Set ℕ) (fun n ↦ Real.log n)
  have ha0 : a 0 = 0 := by
    simp [a, mem_primeRepFinset_iff hc_pos hd_pos, Nat.not_prime_zero]
  have ha1 : a 1 = 0 := by
    simp [a, mem_primeRepFinset_iff hc_pos hd_pos, Nat.not_prime_one]
  have hpi_eq : (primeRepCount c d : ℝ) =
      ∑ k ∈ Finset.Icc 0 ⌊(g : ℝ)⌋₊, (Real.log k)⁻¹ * a k := by
    rw [primeRepCount_def, Nat.floor_natCast, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    have hterm : ∀ k ∈ Finset.Icc 0 g,
        (Real.log k)⁻¹ * a k = if k ∈ primeRepFinset c d then (1 : ℝ) else 0 := fun k _ ↦ by
      dsimp only [a]
      by_cases hk : k ∈ primeRepFinset c d
      · have hp := ((mem_primeRepFinset_iff hc_pos hd_pos).mp hk).2.1
        have hlog_ne : Real.log k ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hk), hk, ↓reduceIte,
          inv_mul_cancel₀ hlog_ne]
      · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hk), hk, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hsub_eq : (Finset.Icc 0 g).filter (· ∈ primeRepFinset c d) = primeRepFinset c d := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact fun h ↦ h.2
      · intro hp
        exact ⟨⟨Nat.zero_le p, ((mem_primeRepFinset_iff hc_pos hd_pos).mp hp).1⟩, hp⟩
    rw [hsub_eq]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) g, DifferentiableAt ℝ (fun x : ℝ ↦ (Real.log x)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.differentiableAt_log ht0).inv hlog_ne
  have hderiv_eq : Set.EqOn (deriv (fun x : ℝ ↦ (Real.log x)⁻¹))
      (fun t : ℝ ↦ -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) g) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hhas : HasDerivAt (fun x : ℝ ↦ (Real.log x)⁻¹) (-t⁻¹ / Real.log t ^ 2) t :=
      (Real.hasDerivAt_log ht0).inv hlog_ne
    rw [hhas.deriv]
    field_simp [ht0, hlog_ne]
  have hint_deriv : IntegrableOn (deriv (fun x : ℝ ↦ (Real.log x)⁻¹)) (Set.Icc (2 : ℝ) g) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) g) := by
      refine ContinuousOn.neg ?_
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog_ne)
      exact (ContinuousAt.inv₀ (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        hden).continuousWithinAt
    exact hcont.integrableOn_Icc.congr_fun hderiv_eq.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ a ha0 ha1 (g : ℝ) hdiff hint_deriv
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) g,
        deriv (fun x : ℝ ↦ (Real.log x)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k =
      -∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
    have hcongr : Set.EqOn
        (fun t ↦ deriv (fun x : ℝ ↦ (Real.log x)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k)
        (fun t ↦ -(primeThetaRepSum c d t / (t * (Real.log t) ^ 2))) (Set.Ioc (2 : ℝ) g) := by
      intro t ht
      have h1 := hderiv_eq (Set.Ioc_subset_Icc_self ht)
      dsimp only at h1 ⊢
      rw [h1, ← primeThetaRepSum_eq_sum_indicator t]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      MeasureTheory.integral_neg, ← intervalIntegral.integral_of_le hgR]
  have ha_g : ∑ k ∈ Finset.Icc 0 ⌊(g : ℝ)⌋₊, a k = primeThetaRepSum c d (g : ℝ) :=
    (primeThetaRepSum_eq_sum_indicator (g : ℝ)).symm
  rw [hpi_eq, habel, ha_g, hint_eq]
  ring

private lemma integral_one_div_log_sq_le_of_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (Real.log t) ^ 2 ≤ (b - a) / (Real.log a) ^ 2 := by
  have hint := Chebyshev.intervalIntegrable_one_div_log_sq ha (ha.trans_le hab)
  have hpt : ∀ t ∈ Set.Icc a b, 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log a) ^ 2 := by
    intro t ht
    have hlog_pos : 0 < Real.log a := Real.log_pos ha
    have hlog_le : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    exact one_div_le_one_div_of_le (pow_pos hlog_pos 2) (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
  have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  simpa [div_eq_mul_inv] using hmono

private lemma integral_one_div_log_sq_le_36 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ 36 * x / (Real.log x) ^ 2 := by
  have hlog2_sq_ge : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by
    have h1 := half_le_log_two
    nlinarith
  have hinv_log2_sq : 1 / (Real.log 2) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rcases lt_or_ge x 4 with hx4 | hx4
  · have h1 := integral_one_div_log_sq_le_of_le (by norm_num : (1 : ℝ) < 2) hx
    have hsub_le : (x - 2) / (Real.log 2) ^ 2 ≤ 4 * x := by
      have hx_pos : 0 < x := by linarith
      calc (x - 2) / (Real.log 2) ^ 2 ≤ x / (Real.log 2) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = x * (1 / (Real.log 2) ^ 2) := by ring
        _ ≤ x * 4 := mul_le_mul_of_nonneg_left hinv_log2_sq hx_pos.le
        _ = 4 * x := by ring
    have hlogx_le : Real.log x ≤ 2 :=
      (Real.log_le_log (by linarith) hx4.le).trans log_four_le_two
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogx_sq : (Real.log x) ^ 2 ≤ 4 := by nlinarith
    have h36 : 4 * x ≤ 36 * x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlogx_pos 2)]
      nlinarith
    exact h1.trans (hsub_le.trans h36)
  · have h2_le_sqrt : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have hsqrt_le_x : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hsplit : ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 =
        (∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2) +
          ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith))
        (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))).symm
    have hleft : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 ≤ 4 * Real.sqrt x := by
      have h1 := integral_one_div_log_sq_le_of_le (by norm_num : (1 : ℝ) < 2) h2_le_sqrt
      calc ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2
          ≤ (Real.sqrt x - 2) / (Real.log 2) ^ 2 := h1
        _ ≤ Real.sqrt x * (1 / (Real.log 2) ^ 2) := by
            rw [← mul_one_div]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ Real.sqrt x * 4 := mul_le_mul_of_nonneg_left hinv_log2_sq (Real.sqrt_nonneg x)
        _ = 4 * Real.sqrt x := by ring
    have hright : ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2 ≤ 4 * x / (Real.log x) ^ 2 := by
      have h1 := integral_one_div_log_sq_le_of_le (by linarith : 1 < Real.sqrt x) hsqrt_le_x
      have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
      rw [hlog_sqrt] at h1
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      calc ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2
          ≤ (x - Real.sqrt x) / (Real.log x / 2) ^ 2 := h1
        _ ≤ x / (Real.log x / 2) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
        _ = 4 * x / (Real.log x) ^ 2 := by ring
    have hsqrt_bound : Real.sqrt x ≤ 8 * x / (Real.log x) ^ 2 := by
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [le_div_iff₀ (pow_pos hlogx_pos 2)]
      calc Real.sqrt x * (Real.log x) ^ 2
          ≤ Real.sqrt x * (8 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left (log_sq_le_eight_mul_sqrt (by linarith)) (Real.sqrt_nonneg x)
        _ = 8 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 8 * x := by rw [Real.mul_self_sqrt (by linarith)]
    rw [hsplit]
    calc (∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2) +
            ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2
        ≤ 4 * Real.sqrt x + 4 * x / (Real.log x) ^ 2 := add_le_add hleft hright
      _ ≤ 4 * (8 * x / (Real.log x) ^ 2) + 4 * x / (Real.log x) ^ 2 := by gcongr
      _ = 36 * x / (Real.log x) ^ 2 := by ring

private lemma integral_le_theta_div_log_sq_le {f : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hint : IntervalIntegrable (fun t ↦ f t / (t * (Real.log t) ^ 2)) volume 2 x)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, 0 ≤ t → f t ≤ Chebyshev.theta t) :
    0 ≤ ∫ t in (2 : ℝ)..x, f t / (t * (Real.log t) ^ 2) ∧
      ∫ t in (2 : ℝ)..x, f t / (t * (Real.log t) ^ 2) ≤ 72 * x / (Real.log x) ^ 2 := by
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    exact div_nonneg (hf_nn t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  · have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
        f t / (t * (Real.log t) ^ 2) ≤ 2 * (1 / (Real.log t) ^ 2) := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hft_le : f t ≤ 2 * t := by
        calc f t ≤ Chebyshev.theta t := hf_le t ht_pos.le
          _ ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht_pos.le
          _ ≤ 2 * t := mul_le_mul_of_nonneg_right log_four_le_two ht_pos.le
      calc f t / (t * (Real.log t) ^ 2)
          ≤ (2 * t) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right hft_le (mul_nonneg ht_pos.le (sq_nonneg _))
        _ = 2 * (1 / (Real.log t) ^ 2) := by field_simp [ht_pos.ne']
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * (1 / (Real.log t) ^ 2)) volume 2 x :=
      (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul 2
    have hmono := intervalIntegral.integral_mono_on hx hint hint2 hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ t in (2 : ℝ)..x, f t / (t * (Real.log t) ^ 2)
        ≤ 2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := hmono
      _ ≤ 2 * (36 * x / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_one_div_log_sq_le_36 hx) (by norm_num)
      _ = 72 * x / (Real.log x) ^ 2 := by ring

/-- **Abel-summation error integral bound** (, `main.tex` lines 517–520):
whenever $2 \le g_{c,d}$,
$\int_2^{g_{c,d}} \frac{\vartheta_{c,d}(t)}{t (\log t)^2}\,dt \le
72\,\frac{g_{c,d}}{(\log g_{c,d})^2}$. -/
theorem integral_primeThetaRepSum_div_log_sq_le {c d : ℕ} (hg : 2 ≤ frobeniusBound c d) :
    ∫ t in (2 : ℝ)..(frobeniusBound c d : ℝ),
        primeThetaRepSum c d t / (t * (Real.log t) ^ 2) ≤
      72 * (frobeniusBound c d : ℝ) / (Real.log (frobeniusBound c d)) ^ 2 := by
  have hgR : (2 : ℝ) ≤ (frobeniusBound c d : ℝ) := by exact_mod_cast hg
  have hint := intervalIntegrable_iff_integrableOn_Icc_of_le hgR |>.mpr
    (integrableOn_primeThetaRepSum_div c d)
  exact (integral_le_theta_div_log_sq_le hgR hint
    (primeThetaRepSum_nonneg c d) (fun t _ ↦ primeThetaRepSum_le_theta c d t)).2

private lemma integral_primeThetaRepSum_div_log_sq_nonneg {c d : ℕ}
    (hg : 2 ≤ frobeniusBound c d) :
    0 ≤ ∫ t in (2 : ℝ)..(frobeniusBound c d : ℝ),
        primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
  have hgR : (2 : ℝ) ≤ (frobeniusBound c d : ℝ) := by exact_mod_cast hg
  have hint := intervalIntegrable_iff_integrableOn_Icc_of_le hgR |>.mpr
    (integrableOn_primeThetaRepSum_div c d)
  exact (integral_le_theta_div_log_sq_le hgR hint
    (primeThetaRepSum_nonneg c d) (fun t _ ↦ primeThetaRepSum_le_theta c d t)).1

private lemma psi_sub_theta_le_eighteen_sqrt {x : ℝ} :
    Chebyshev.psi x - Chebyshev.theta x ≤ 18 * Real.sqrt x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [Chebyshev.psi_eq_zero_of_le_one hx1, Chebyshev.theta_eq_zero_of_le_one hx1, sub_self]
    positivity
  · have hlog_le : Real.log 4 + 4 ≤ 6 := by linarith [log_four_le_two]
    have hterm : ∀ n : ℕ, 2 ≤ n → Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ 6 * Real.sqrt x := by
      intro n hn
      have hrpow_nn : 0 ≤ x ^ (1 / (n : ℝ)) := by positivity
      have hrpow_le : x ^ (1 / (n : ℝ)) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          exact_mod_cast hn)
      calc Chebyshev.psi (x ^ (1 / (n : ℝ)))
          ≤ (Real.log 4 + 4) * x ^ (1 / (n : ℝ)) := Chebyshev.psi_le_const_mul_self hrpow_nn
        _ ≤ 6 * x ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hlog_le hrpow_nn
        _ ≤ 6 * Real.sqrt x := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 := hterm 2 (by norm_num)
    have h3 := hterm 3 (by norm_num)
    have h5 := hterm 5 (by norm_num)
    simpa [one_div] using hsplit.trans (by linarith)

/-- **Chebyshev transition between $\vartheta_{c,d}$ and $\psi_{c,d}$** (, `main.tex`
lines 522–524): for all $c, d > 0$,
$|\vartheta_{c,d}(g_{c,d}) - \psi_{c,d}| \le 18 \sqrt{g_{c,d}}$. -/
theorem abs_primeThetaRepSum_sub_vonMangoldtRepSum_le {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    |primeThetaRepSum c d (frobeniusBound c d) - vonMangoldtRepSum c d| ≤
      18 * Real.sqrt (frobeniusBound c d) := by
  classical
  set g : ℕ := frobeniusBound c d
  have hsplit := Finset.sum_filter_add_sum_filter_not (repFinset c d) Nat.Prime
    ArithmeticFunction.vonMangoldt
  have hprim_eq : (repFinset c d).filter Nat.Prime = primeRepFinset c d := by
    ext p
    rw [Finset.mem_filter, mem_repFinset_iff hc hd, mem_primeRepFinset_iff hc hd]
    tauto
  have htheta_eq : ∑ p ∈ (repFinset c d).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
      primeThetaRepSum c d g := by
    rw [hprim_eq, primeThetaRepSum_frobeniusBound]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime
      ((mem_primeRepFinset_iff hc hd).mp hp).2.1
  have hdiff_eq : vonMangoldtRepSum c d - primeThetaRepSum c d g =
      ∑ n ∈ (repFinset c d).filter (fun n ↦ ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
    rw [vonMangoldtRepSum_def, ← hsplit, htheta_eq]
    ring
  have hdiff_nn : 0 ≤ vonMangoldtRepSum c d - primeThetaRepSum c d g := by
    rw [hdiff_eq]
    exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hle_psi_sub_theta : vonMangoldtRepSum c d - primeThetaRepSum c d g ≤
      Chebyshev.psi g - Chebyshev.theta g := by
    rw [hdiff_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    let S₁ := (repFinset c d).filter (fun n ↦ ¬ Nat.Prime n ∧ n ≠ 0)
    have hrem0 : ∑ n ∈ (repFinset c d).filter (fun n ↦ ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne']
    have hsub : S₁ ⊆ (Finset.Ioc 0 g).filter (fun n ↦ ¬ Nat.Prime n) := by
      intro n hn
      dsimp only [S₁] at hn
      rw [Finset.mem_filter] at hn ⊢
      have hn_le := ((mem_repFinset_iff hc hd).mp hn.1).1
      exact ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn.2.2, hn_le⟩, hn.2.1⟩
    rw [hrem0]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  exact hle_psi_sub_theta.trans psi_sub_theta_le_eighteen_sqrt

/-! ### 4. Main Theorems and Conjecture 1 -/

private lemma exists_abs_primeCounting_sub_div_log_le :
    ∀ δ : ℝ, 0 < δ → ∃ G₀ : ℕ, 4 ≤ G₀ ∧ ∀ g : ℕ, G₀ ≤ g →
      |(Nat.primeCounting g : ℝ) - (g : ℝ) / Real.log (g : ℝ)| ≤
        δ * ((g : ℝ) / Real.log (g : ℝ)) := by
  intro δ hδ
  obtain ⟨cθ, Cθ, hcθ, hCθ, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  obtain ⟨X₁, hX₁, hexp_bd⟩ := exists_nat_threshold_subexp hcθ hCθ (by linarith : 0 < δ / 2)
  obtain ⟨X₂, hX₂, hlog_bd⟩ := exists_nat_threshold_inv_log (A := 72) (by linarith : 0 < δ / 2)
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), fun g hg ↦ ?_⟩
  have hX₁_le : (X₁ : ℝ) ≤ (g : ℝ) := by exact_mod_cast (le_max_left X₁ X₂).trans hg
  have hX₂_le : (X₂ : ℝ) ≤ (g : ℝ) := by exact_mod_cast (le_max_right X₁ X₂).trans hg
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ 4).trans (hX₁.trans ((le_max_left X₁ X₂).trans hg))
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hg2
  rw [Nat.floor_natCast] at hpi
  have hint : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2))
      volume 2 (g : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hg2).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq (g : ℝ))
  have hint_bd := integral_le_theta_div_log_sq_le hg2 hint
    Chebyshev.theta_nonneg (fun _ _ ↦ le_rfl)
  have htheta_bd := htheta (g : ℝ) hg2
  have h1 : Cθ * Real.exp (-cθ * Real.sqrt (Real.log (g : ℝ))) ≤ δ / 2 := hexp_bd (g : ℝ) hX₁_le
  have h2 : 72 / Real.log (g : ℝ) ≤ δ / 2 := hlog_bd (g : ℝ) hX₂_le
  have hdecomp : (Nat.primeCounting g : ℝ) - (g : ℝ) / Real.log (g : ℝ) =
      (Chebyshev.theta (g : ℝ) - (g : ℝ)) / Real.log (g : ℝ) +
        ∫ t in (2 : ℝ)..(g : ℝ), Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
    rw [hpi]; ring
  calc |(Nat.primeCounting g : ℝ) - (g : ℝ) / Real.log (g : ℝ)|
      ≤ |(Chebyshev.theta (g : ℝ) - (g : ℝ)) / Real.log (g : ℝ)| +
          |∫ t in (2 : ℝ)..(g : ℝ), Chebyshev.theta t / (t * (Real.log t) ^ 2)| := by
        rw [hdecomp]; exact abs_add_le _ _
    _ = |Chebyshev.theta (g : ℝ) - (g : ℝ)| / Real.log (g : ℝ) +
          ∫ t in (2 : ℝ)..(g : ℝ), Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
        rw [abs_div, abs_of_pos hlog_pos, abs_of_nonneg hint_bd.1]
    _ ≤ (Cθ * (g : ℝ) * Real.exp (-cθ * Real.sqrt (Real.log (g : ℝ)))) / Real.log (g : ℝ) +
          72 * (g : ℝ) / (Real.log (g : ℝ)) ^ 2 := add_le_add
        (div_le_div_of_nonneg_right htheta_bd hlog_pos.le) hint_bd.2
    _ = (Cθ * Real.exp (-cθ * Real.sqrt (Real.log (g : ℝ))) + 72 / Real.log (g : ℝ)) *
          ((g : ℝ) / Real.log (g : ℝ)) := by ring
    _ ≤ (δ / 2 + δ / 2) * ((g : ℝ) / Real.log (g : ℝ)) :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity)
    _ = δ * ((g : ℝ) / Real.log (g : ℝ)) := by ring

/-- **Main theorem** (, `main.tex` lines 135–138, 507–531): for relatively prime
integers $d > c$ with $c$ sufficiently large,
$\pi_{c,d} \sim \frac{1}{2} \pi(g_{c,d})$ as $c \to \infty$. -/
theorem primeRepCount_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 1 < C₀ ∧
      ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
        |((primeRepCount c d : ℝ) / ((Nat.primeCounting (frobeniusBound c d) : ℝ) / 2)) - 1| ≤
          ε := by
  intro ε hε
  let δ : ℝ := min (ε / 6) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_ε : 6 * δ ≤ ε := by linarith [min_le_left (ε / 6) (1 / 2)]
  obtain ⟨G₀, _, hPNT_pi⟩ := exists_abs_primeCounting_sub_div_log_le δ hδ_pos
  obtain ⟨C₁, hC₁3, hpsi_bd⟩ := exists_abs_vonMangoldtRepSum_sub_half_le_ratio δ hδ_pos
  obtain ⟨X₁, _, hsqrt_bd⟩ :=
    exists_nat_threshold_inv_sqrt (by norm_num : (0 : ℝ) ≤ 18) (by linarith : 0 < δ / 4)
  obtain ⟨X₂, _, hlog_bd⟩ := exists_nat_threshold_inv_log (A := 72) (by linarith : 0 < δ / 4)
  refine ⟨max C₁ (max G₀ (max X₁ X₂)),
    by omega, fun c d hc hcd hcop ↦ ?_⟩
  have hC₁_le : C₁ ≤ c := (le_max_left _ _).trans hc
  have hG₀_le : G₀ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hX₁_le : (X₁ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hX₂_le : (X₂ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc3 : 3 ≤ c := hC₁3.trans hC₁_le
  set g : ℕ := frobeniusBound c d
  have hc_le_g : c ≤ g := frobeniusBound_ge_self hc3 hcd
  have hc_le_gR : (c : ℝ) ≤ (g : ℝ) := by exact_mod_cast hc_le_g
  have hg2 : 2 ≤ g := by omega
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg2)
  let L : ℝ := (g : ℝ) / Real.log (g : ℝ)
  have hL_pos : 0 < L := div_pos hg_pos hlog_pos
  have hpi_g := hPNT_pi g (hG₀_le.trans hc_le_g)
  have hE1 := primeRepCount_eq_primeThetaRepSum_div_log_add_integral (c := c) (d := d) hg2
  have hE2 := integral_primeThetaRepSum_div_log_sq_le (c := c) (d := d) hg2
  have hE2_nn := integral_primeThetaRepSum_div_log_sq_nonneg (c := c) (d := d) hg2
  have hE3 := abs_primeThetaRepSum_sub_vonMangoldtRepSum_le (by omega : 0 < c) (by omega : 0 < d)
  have hpsi := hpsi_bd c d hC₁_le hcd hcop
  have h1 : 18 / Real.sqrt (g : ℝ) ≤ δ / 4 := hsqrt_bd (g : ℝ) (hX₁_le.trans hc_le_gR)
  have h2 : 72 / Real.log (g : ℝ) ≤ δ / 4 := hlog_bd (g : ℝ) (hX₂_le.trans hc_le_gR)
  have hdiff_pi_rep : |(primeRepCount c d : ℝ) - L / 2| ≤ δ * L := by
    have heq : (primeRepCount c d : ℝ) - L / 2 =
        ((primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d) / Real.log (g : ℝ)) +
          (vonMangoldtRepSum c d - (g : ℝ) / 2) / Real.log (g : ℝ) +
          ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
      rw [hE1]; dsimp only [L]; ring
    have htri : |(primeRepCount c d : ℝ) - L / 2| ≤
        |primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d| / Real.log (g : ℝ) +
          |vonMangoldtRepSum c d - (g : ℝ) / 2| / Real.log (g : ℝ) +
          ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
      rw [heq]
      calc |((primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d) / Real.log (g : ℝ)) +
              (vonMangoldtRepSum c d - (g : ℝ) / 2) / Real.log (g : ℝ) +
              ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2)|
          ≤ |(primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d) / Real.log (g : ℝ) +
                (vonMangoldtRepSum c d - (g : ℝ) / 2) / Real.log (g : ℝ)| +
              |∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2)| :=
            abs_add_le _ _
        _ ≤ (|(primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d) / Real.log (g : ℝ)| +
                |(vonMangoldtRepSum c d - (g : ℝ) / 2) / Real.log (g : ℝ)|) +
              ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
            rw [abs_of_nonneg hE2_nn]; exact add_le_add (abs_add_le _ _) le_rfl
        _ = |primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d| / Real.log (g : ℝ) +
              |vonMangoldtRepSum c d - (g : ℝ) / 2| / Real.log (g : ℝ) +
              ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) := by
            rw [abs_div, abs_div, abs_of_pos hlog_pos]
    have hE3_div : |primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d| / Real.log (g : ℝ) ≤
        (δ / 4) * L := by
      have hid : 18 * Real.sqrt (g : ℝ) / Real.log (g : ℝ) = (18 / Real.sqrt (g : ℝ)) * L := by
        dsimp only [L]
        calc 18 * Real.sqrt (g : ℝ) / Real.log (g : ℝ)
            = 18 * (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ)) /
                (Real.sqrt (g : ℝ) * Real.log (g : ℝ)) := by
              have hsq_pos : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
              field_simp [hsq_pos]
          _ = (18 / Real.sqrt (g : ℝ)) * ((g : ℝ) / Real.log (g : ℝ)) := by
              rw [Real.mul_self_sqrt hg_pos.le]; ring
      calc |primeThetaRepSum c d (g : ℝ) - vonMangoldtRepSum c d| / Real.log (g : ℝ)
          ≤ (18 * Real.sqrt (g : ℝ)) / Real.log (g : ℝ) :=
            div_le_div_of_nonneg_right hE3 hlog_pos.le
        _ = (18 / Real.sqrt (g : ℝ)) * L := hid
        _ ≤ (δ / 4) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
    have hpsi_div : |vonMangoldtRepSum c d - (g : ℝ) / 2| / Real.log (g : ℝ) ≤ (δ / 2) * L := by
      calc |vonMangoldtRepSum c d - (g : ℝ) / 2| / Real.log (g : ℝ)
          ≤ (δ * ((g : ℝ) / 2)) / Real.log (g : ℝ) :=
            div_le_div_of_nonneg_right hpsi hlog_pos.le
        _ = (δ / 2) * L := by dsimp only [L]; ring
    have hE2_div : ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2) ≤
        (δ / 4) * L := by
      calc ∫ t in (2 : ℝ)..(g : ℝ), primeThetaRepSum c d t / (t * (Real.log t) ^ 2)
          ≤ (72 / Real.log (g : ℝ)) * L := by
            have hid : 72 * (g : ℝ) / (Real.log (g : ℝ)) ^ 2 = (72 / Real.log (g : ℝ)) * L := by
              dsimp only [L]; ring
            exact hE2.trans_eq hid
        _ ≤ (δ / 4) * L := mul_le_mul_of_nonneg_right h2 hL_pos.le
    linarith
  let P : ℝ := (Nat.primeCounting g : ℝ) / 2
  have hP_ge : L / 4 ≤ P := by
    have h1 : (1 - δ) * L ≤ (Nat.primeCounting g : ℝ) := by linarith [(abs_le.mp hpi_g).1]
    have h2 : L / 2 ≤ (1 - δ) * L := by nlinarith
    dsimp only [P]; linarith
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_ge
  have hcomb : |(primeRepCount c d : ℝ) - P| ≤ ε * P := by
    have heq : (primeRepCount c d : ℝ) - P =
        ((primeRepCount c d : ℝ) - L / 2) + (L - (Nat.primeCounting g : ℝ)) / 2 := by
      dsimp only [P]; ring
    have htri : |(primeRepCount c d : ℝ) - P| ≤
        |(primeRepCount c d : ℝ) - L / 2| + |(Nat.primeCounting g : ℝ) - L| / 2 := by
      rw [heq]
      calc |((primeRepCount c d : ℝ) - L / 2) + (L - (Nat.primeCounting g : ℝ)) / 2|
          ≤ |(primeRepCount c d : ℝ) - L / 2| + |(L - (Nat.primeCounting g : ℝ)) / 2| :=
            abs_add_le _ _
        _ = |(primeRepCount c d : ℝ) - L / 2| + |(Nat.primeCounting g : ℝ) - L| / 2 := by
            rw [abs_div, abs_sub_comm L, show |(2 : ℝ)| = 2 by norm_num]
    calc |(primeRepCount c d : ℝ) - P|
        ≤ δ * L + (δ * L) / 2 := by linarith
      _ = 6 * δ * (L / 4) := by ring
      _ ≤ 6 * δ * P := by gcongr
      _ ≤ ε * P := by gcongr
  rw [show (primeRepCount c d : ℝ) / ((Nat.primeCounting g : ℝ) / 2) =
      (primeRepCount c d : ℝ) / P from rfl,
    div_sub_one hP_pos.ne', abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
  exact hcomb

/-- **Conjecture of Ramírez Alfonsín and Skałba (2020)** (, `main.tex`
lines 117–120): proved unconditionally from
`Papers.arxiv_2309_09796.primeRepCount_asymptotic`. -/
theorem ramirezAlfonsinSkalbaConjecture : RamirezAlfonsinSkalbaConjecture :=
  primeRepCount_asymptotic

/-- **Arithmetic-progression Chebyshev sum corollary** (, `main.tex` lines
162–166, 533–535): for relatively prime integers $d > c$ with $c$ sufficiently large,
$\sum_{1 \le y \le c,\, (y, c) = 1} \psi(dy; c, dy) \sim \frac{g_{c,d}}{2}$ as $c \to \infty$. -/
theorem sum_coprime_apVonMangoldtSum_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 1 < C₀ ∧
      ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
        |((∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
            apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) /
          ((frobeniusBound c d : ℝ) / 2)) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨C₁, hC₁3, hpsi_rep⟩ :=
    exists_abs_vonMangoldtRepSum_sub_half_le_ratio (ε / 3) (by positivity)
  obtain ⟨cψ, Cψ, hcψ, hCψ, hPNT_psi⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  obtain ⟨X₁, _, hexp_bd⟩ := exists_nat_threshold_subexp hcψ hCψ (by linarith : 0 < ε / 6)
  obtain ⟨X₂, _, hsqrt_bd⟩ :=
    exists_nat_threshold_inv_sqrt (by norm_num : (0 : ℝ) ≤ 80) (by linarith : 0 < ε / 3)
  refine ⟨max C₁ (max X₁ X₂), by omega, fun c d hc hcd hcop ↦ ?_⟩
  have hC₁_le : C₁ ≤ c := (le_max_left _ _).trans hc
  have hX₁_le : (X₁ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hX₂_le : (X₂ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc3 : 3 ≤ c := hC₁3.trans hC₁_le
  have hc1 : 1 < c := by omega
  have hne23 : ¬ (c = 2 ∧ d = 3) := by omega
  set g : ℕ := frobeniusBound c d
  have hc_le_g : c ≤ g := frobeniusBound_ge_self hc3 hcd
  have hc_le_gR : (c : ℝ) ≤ (g : ℝ) := by exact_mod_cast hc_le_g
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 2 ≤ g)
  set S_ap : ℝ := ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
    apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)
  have hstep3 : S_ap = Chebyshev.psi g - sumEq52Step3 c d := by
    rw [sumEq52Step3_def]; ring
  have herr_52 := abs_sumEq52Step3_sub_vonMangoldtRepSum_le hc1 hcd hcop hne23
  have herr_pnt := hPNT_psi (g : ℝ) hg2
  have herr_rep := hpsi_rep c d hC₁_le hcd hcop
  have h1 : Cψ * Real.exp (-cψ * Real.sqrt (Real.log (g : ℝ))) ≤ ε / 6 :=
    hexp_bd (g : ℝ) (hX₁_le.trans hc_le_gR)
  have h2 : 80 / Real.sqrt (g : ℝ) ≤ ε / 3 :=
    hsqrt_bd (g : ℝ) (hX₂_le.trans hc_le_gR)
  have herr_pnt_bd : |Chebyshev.psi g - (g : ℝ)| ≤ (ε / 3) * ((g : ℝ) / 2) := by
    calc |Chebyshev.psi g - (g : ℝ)|
        ≤ Cψ * (g : ℝ) * Real.exp (-cψ * Real.sqrt (Real.log (g : ℝ))) := herr_pnt
      _ = (Cψ * Real.exp (-cψ * Real.sqrt (Real.log (g : ℝ)))) * (g : ℝ) := by ring
      _ ≤ (ε / 6) * (g : ℝ) := mul_le_mul_of_nonneg_right h1 hg_pos.le
      _ = (ε / 3) * ((g : ℝ) / 2) := by ring
  have herr_52_bd : |sumEq52Step3 c d - vonMangoldtRepSum c d| ≤ (ε / 3) * ((g : ℝ) / 2) := by
    have hlog_sq := log_sq_le_eight_mul_sqrt (by linarith : (1 : ℝ) ≤ g)
    have hsqrt_pos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hg_pos
    have hsq : Real.sqrt (g : ℝ) ^ 2 = (g : ℝ) := Real.sq_sqrt hg_pos.le
    have hmsq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hg_pos.le
    calc |sumEq52Step3 c d - vonMangoldtRepSum c d|
        ≤ 5 * (Real.log (g : ℝ)) ^ 2 := herr_52
      _ ≤ 5 * (8 * Real.sqrt (g : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq (by norm_num)
      _ = (80 / Real.sqrt (g : ℝ)) * ((g : ℝ) / 2) := by
          field_simp [hsqrt_pos.ne']
          nlinarith [hsq, hmsq]
      _ ≤ (ε / 3) * ((g : ℝ) / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hdiff_eq : S_ap - (g : ℝ) / 2 =
      (Chebyshev.psi g - (g : ℝ)) - (sumEq52Step3 c d - vonMangoldtRepSum c d) -
        (vonMangoldtRepSum c d - (g : ℝ) / 2) := by
    rw [hstep3]; ring
  have htri : |S_ap - (g : ℝ) / 2| ≤
      |Chebyshev.psi g - (g : ℝ)| + |sumEq52Step3 c d - vonMangoldtRepSum c d| +
        |vonMangoldtRepSum c d - (g : ℝ) / 2| := by
    rw [hdiff_eq]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hhalf_pos : (0 : ℝ) < (g : ℝ) / 2 := by positivity
  rw [div_sub_one hhalf_pos.ne', abs_div, abs_of_pos hhalf_pos, div_le_iff₀ hhalf_pos]
  linarith

end Papers.arxiv_2309_09796
