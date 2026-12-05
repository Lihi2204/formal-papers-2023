module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Himadri Halder, Subhadip
   Pal, "Arithmetic Bohr radius for the Minkowski space", arXiv:2309.15550,
   https://arxiv.org/abs/2309.15550, DOI: https://doi.org/10.1515/forum-2023-0425. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15550.MinkowskiBohrMultinomial

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Powered and Arithmetic Bohr Radius Bounds on Minkowski Balls and Polydiscs

This module formalizes Theorem 2.3, Corollary 2.5, and Theorem 2.4 of Allu, Halder, and Pal
(`arXiv:2309.15550v3`, Section 2), establishing upper and lower bounds for $H^n_p(B_{\ell^n_q})$,
the exact evaluation $H^1_1(B_{\ell^1_1}) = H^1_1(\mathbb{D}) = 1/3$ (and upper bound
$H^n_1(B_{\ell^n_1}) \le 1/3$ in all dimensions $n \ge 1$), and two-sided bounds for the
arithmetic Bohr radius $A_p(B_{\ell^n_\infty})$ of the unit polydisc.

## Main declarations

* `Papers.«arxiv-2309.15550».poweredBohrRadius_lpUnitBall_le_of_nat`: upper bound in Theorem 2.3,
  $H^n_p(B_{\ell^n_q}) \le (H^1_p(\mathbb{D}) / n^{(1/p) - 1})^{1/q}$ for all $1 \le n$,
  $1 \le p < \infty$, and positive integer exponents $q \in \mathbb{N}$ (`1 ≤ q`).
* `Papers.«arxiv-2309.15550».poweredBohrRadius_lpUnitBall_of_two_le_bounds`,
  `Papers.«arxiv-2309.15550».poweredBohrRadius_lpUnitBall_fin_one_bounds`: full two-sided
  inequalities of Theorem 2.3 in the regime $2 \le p < \infty$ (all $1 \le n$, integer $q \ge 1$)
  and in dimension $n = 1$ (all $1 \le p < \infty$, integer $q \ge 1$).
* `Papers.«arxiv-2309.15550».poweredBohrRadius_one_lpUnitBall_one_le`,
  `Papers.«arxiv-2309.15550».poweredBohrRadius_one_lpUnitBall_one_fin_one_eq`: Corollary 2.5
  establishing $H^n_1(B_{\ell^n_1}) \le H^1_1(\mathbb{D}) = 1/3$ for all $1 \le n$
  and $H^1_1(B_{\ell^1_1}) = H^1_1(\mathbb{D}) = 1/3$.
* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_top_bounds`: Theorem 2.4 establishing
  $H^1_p(\mathbb{D}) / n \le A_p(B_{\ell^n_\infty}) \le H^1_p(\mathbb{D}) / n^{(1/p) - 1}$ for
  all $1 \le n$ and $1 \le p < \infty$.

## Source correspondence

In `AHP-Bohr-02.tex` (`arXiv:2309.15550v3`):

* `\label{Pal-Vasu-P4-thm-2.4}` (Theorem 2.3): `poweredBohrRadius_lpUnitBall_le_of_nat`,
  `poweredBohrRadius_lpUnitBall_of_two_le_bounds`,
  `poweredBohrRadius_lpUnitBall_fin_one_bounds`.
* `\label{Pal-Vasu-P4-cor-2.5}` (Corollary 2.5): `poweredBohrRadius_one_lpUnitBall_one_le`,
  `poweredBohrRadius_one_lpUnitBall_one_fin_one_eq`.
* `\label{Pal-Vasu-P4-thm-2.5}` (Theorem 2.4): `arithmeticBohrRadius_lpUnitBall_top_bounds`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2309_15550

/-! ### Theorem 2.3: Upper Bound and Exact Regimes for $H^n_p(B_{\ell^n_q})$ -/

/-- Upper bound in Theorem 2.3 (`\label{Pal-Vasu-P4-thm-2.4}`) for all `1 ≤ n`, `1 ≤ p`, and
positive integer exponents `q : ℕ` (`1 ≤ q`):
`H^n_p(B_{\ell^n_q}) ≤ (H^1_p(𝔻) / n^{(1/p) - 1})^{1/q}`. -/
theorem poweredBohrRadius_lpUnitBall_le_of_nat {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {q : ℕ} (hq : 1 ≤ q) :
    poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) ≤
      ENNReal.ofReal
        (((poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal / (n : ℝ) ^ (1 / p - 1)) ^
          (1 / (q : ℝ))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH1_eq : poweredBohrRadius p (lpUnitBall ⊤ 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) :=
    poweredBohrRadius_lpUnitBall_top_one hp_pos
  set rStar : ℝ := ((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)
  have hrStar_pos : 0 < rStar := by
    have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2 : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hH1_toReal : (poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal = rStar := by
    rw [hH1_eq, ENNReal.toReal_ofReal hrStar_pos.le]
  rw [hH1_toReal]
  have h22 := arithmeticBohrRadius_lpUnitBall_ofReal_ge hn hp (by exact_mod_cast hq : (1 : ℝ) ≤ q)
  have h23 := arithmeticBohrRadius_lpUnitBall_le_of_nat hn hp hq
  rw [hH1_toReal] at h23
  have hchain := h22.trans h23
  have hnq_pos : 0 < (n : ℝ) ^ (1 / (q : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hnq_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at hchain
  refine hchain.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
    (div_nonneg hrStar_pos.le (Real.rpow_nonneg hn_pos.le _)) _)]
  congr 1
  have hnq_eq : (n : ℝ) ^ (1 / (q : ℝ)) = ((n : ℝ)) ^ (1 / (q : ℝ)) := rfl
  rw [← Real.mul_rpow (div_nonneg hrStar_pos.le (Real.rpow_nonneg hn_pos.le _)) hn_pos.le,
    div_mul_eq_mul_div, Real.rpow_sub hn_pos, Real.rpow_one, div_div_eq_mul_div, mul_comm]

/-- Two-sided inequalities of Theorem 2.3 (`\label{Pal-Vasu-P4-thm-2.4}`) in the regime `2 ≤ p`
for all `1 ≤ n` and positive integer exponents `q : ℕ` (`1 ≤ q`):
`H^1_p(𝔻) / n^{1 - (1/q)} ≤ H^n_p(B_{\ell^n_q}) ≤ (H^1_p(𝔻) / n^{(1/p) - 1})^{1/q}`. -/
theorem poweredBohrRadius_lpUnitBall_of_two_le_bounds {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {q : ℕ} (hq : 1 ≤ q) :
    poweredBohrRadius p (lpUnitBall ⊤ 1) / ENNReal.ofReal ((n : ℝ) ^ (1 - 1 / (q : ℝ))) ≤
      poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) ∧
      poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) ≤
        ENNReal.ofReal
          (((poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal / (n : ℝ) ^ (1 / p - 1)) ^
            (1 / (q : ℝ))) := by
  refine ⟨?_, poweredBohrRadius_lpUnitBall_le_of_nat hn (one_le_two.trans hp) hq⟩
  have hp_pos : 0 < p := zero_lt_two.trans_le hp
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq)
  rw [poweredBohrRadius_lpUnitBall_of_two_le hn hq_enn hp,
    poweredBohrRadius_lpUnitBall_top_one hp_pos]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (q : ℝ)) := by
    refine Real.one_le_rpow (by exact_mod_cast hn) ?_
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hq)]
    exact_mod_cast hq
  exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le))

/-- Two-sided inequalities of Theorem 2.3 (`\label{Pal-Vasu-P4-thm-2.4}`) in dimension `n = 1`
for all `1 ≤ p` and positive integer exponents `q : ℕ` (`1 ≤ q`):
`H^1_p(𝔻) / 1^{1 - (1/q)} ≤ H^1_p(B_{\ell^1_q}) ≤ (H^1_p(𝔻) / 1^{(1/p) - 1})^{1/q}`. -/
theorem poweredBohrRadius_lpUnitBall_fin_one_bounds {p : ℝ} (hp : 1 ≤ p) {q : ℕ} (hq : 1 ≤ q) :
    poweredBohrRadius p (lpUnitBall ⊤ 1) / ENNReal.ofReal ((1 : ℝ) ^ (1 - 1 / (q : ℝ))) ≤
      poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) 1) ∧
      poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) 1) ≤
        ENNReal.ofReal
          (((poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal / (1 : ℝ) ^ (1 / p - 1)) ^
            (1 / (q : ℝ))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq)
  have h1_eq : poweredBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) 1) =
      poweredBohrRadius p (lpUnitBall ⊤ 1) := by
    rw [lpUnitBall_fin_one hq_enn, lpUnitBall_fin_one le_top]
  refine ⟨?_, ?_⟩
  · rw [h1_eq, Real.one_rpow, ENNReal.ofReal_one, div_one]
  · simpa only [Nat.cast_one] using poweredBohrRadius_lpUnitBall_le_of_nat le_rfl hp hq

/-! ### Corollary 2.5: Exact Value of $H^1_1(B_{\ell^1_1})$ and Upper Bound for
$H^n_1(B_{\ell^n_1})$ -/

/-- Upper bound from Corollary 2.5 (`\label{Pal-Vasu-P4-cor-2.5}`) for every `1 ≤ n`:
`H^n_1(B_{\ell^n_1}) ≤ H^1_1(𝔻) = 1 / 3`. -/
theorem poweredBohrRadius_one_lpUnitBall_one_le {n : ℕ} (hn : 1 ≤ n) :
    poweredBohrRadius 1 (lpUnitBall 1 n) ≤ poweredBohrRadius 1 (lpUnitBall ⊤ 1) ∧
      poweredBohrRadius 1 (lpUnitBall ⊤ 1) = ENNReal.ofReal (1 / 3 : ℝ) := by
  have htop_eq : poweredBohrRadius 1 (lpUnitBall ⊤ 1) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [poweredBohrRadius_one_lpUnitBall_top_one, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one]
    norm_num
  refine ⟨?_, htop_eq⟩
  have h := poweredBohrRadius_lpUnitBall_le_of_nat hn le_rfl (q := 1) le_rfl
  rw [Nat.cast_one, ENNReal.ofReal_one, div_self one_ne_zero, sub_self, Real.rpow_zero,
    div_one, Real.rpow_one,
    ENNReal.ofReal_toReal (by rw [htop_eq]; exact ENNReal.ofReal_ne_top)] at h
  exact h

/-- Exact evaluation from Corollary 2.5 (`\label{Pal-Vasu-P4-cor-2.5}`) in dimension `n = 1`:
`H^1_1(B_{\ell^1_1}) = H^1_1(𝔻) = 1 / 3`. -/
theorem poweredBohrRadius_one_lpUnitBall_one_fin_one_eq :
    poweredBohrRadius 1 (lpUnitBall 1 1) = poweredBohrRadius 1 (lpUnitBall ⊤ 1) ∧
      poweredBohrRadius 1 (lpUnitBall ⊤ 1) = ENNReal.ofReal (1 / 3 : ℝ) := by
  have htop_eq : poweredBohrRadius 1 (lpUnitBall ⊤ 1) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [poweredBohrRadius_one_lpUnitBall_top_one, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one]
    norm_num
  refine ⟨?_, htop_eq⟩
  rw [lpUnitBall_fin_one le_rfl, lpUnitBall_fin_one le_top]

/-! ### Theorem 2.4: Arithmetic Bohr Radius Bounds for the Unit Polydisc $B_{\ell^n_\infty}$ -/

/-- Theorem 2.4 (`\label{Pal-Vasu-P4-thm-2.5}`): for every `1 ≤ n` and `1 ≤ p`,
`H^1_p(𝔻) / n ≤ A_p(B_{\ell^n_\infty}) ≤ H^1_p(𝔻) / n^{(1/p) - 1}`. -/
theorem arithmeticBohrRadius_lpUnitBall_top_bounds {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    poweredBohrRadius p (lpUnitBall ⊤ 1) / (n : ℝ≥0∞) ≤
      arithmeticBohrRadius p (lpUnitBall ⊤ n) ∧
      arithmeticBohrRadius p (lpUnitBall ⊤ n) ≤
        ENNReal.ofReal
          ((poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal / (n : ℝ) ^ (1 / p - 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH1_eq : poweredBohrRadius p (lpUnitBall ⊤ 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) :=
    poweredBohrRadius_lpUnitBall_top_one hp_pos
  set rStar : ℝ := ((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)
  have hrStar_pos : 0 < rStar := by
    have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2 : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hH1_toReal : (poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal = rStar := by
    rw [hH1_eq, ENNReal.toReal_ofReal hrStar_pos.le]
  refine ⟨?_, ?_⟩
  · have hlow := poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall hn hp le_rfl
    rw [ENNReal.ofReal_one] at hlow
    exact hlow.trans (arithmeticBohrRadius_mono p (lpUnitBall_anti zero_lt_one le_top n))
  · -- Upper bound via Cesàro average `s(z) = (1 / n) ∑ j, z j : B_{\ell^n_\infty} → 𝔻`
    rw [hH1_toReal, arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def]
    refine sSup_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
    let s : (Fin n → ℂ) → (Fin 1 → ℂ) := fun z _ ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n, z j
    have hmaps_s : MapsTo s (lpUnitBall ⊤ n) (lpUnitBall ⊤ 1) := by
      intro z hz
      rw [lpUnitBall_top_eq_pi_ball] at hz ⊢; intro _ _
      rw [mem_ball_zero_iff]
      have hsum_lt : (∑ j : Fin n, ‖z j‖) < (n : ℝ) := by
        calc
          ∑ j : Fin n, ‖z j‖ < ∑ _ : Fin n, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
              mem_ball_zero_iff.mp (hz j trivial)
          _ = (n : ℝ) := by simp
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      simp only [s, norm_mul, norm_inv, Complex.norm_natCast]
      rw [inv_mul_lt_iff₀ hn_pos, mul_one]
      exact (norm_sum_le _ _).trans_lt hsum_lt
    have hs_diff : Differentiable ℂ s := by
      rw [differentiable_pi]; intro _
      suffices ∀ t : Finset (Fin n), Differentiable ℂ (fun z : Fin n → ℂ ↦ ∑ j ∈ t, z j) from
        (this Finset.univ).const_mul ((n : ℂ)⁻¹)
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        simp only [Finset.sum_insert hj]; exact (differentiable_apply j).fun_add ih
    let normRp_div_n : ℝ := ((∑ j : Fin n, r j ^ p) ^ (1 / p)) / (n : ℝ)
    have hnormRp_nonneg : 0 ≤ normRp_div_n :=
      div_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _) _)
        hn_pos.le
    have hnormRp_le : normRp_div_n ≤ rStar := by
      suffices h_enn : ENNReal.ofReal normRp_div_n ≤ poweredBohrRadius p (lpUnitBall ⊤ 1) by
        rw [hH1_eq, ENNReal.ofReal_le_ofReal_iff hrStar_pos.le] at h_enn; exact h_enn
      rw [poweredBohrRadius_def]
      refine le_sSup ⟨normRp_div_n, hnormRp_nonneg, rfl, fun f hf z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := hz
      have hw0 : ‖w 0‖ < 1 := by
        rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
      have hz_le : ‖((normRp_div_n : ℂ) • w) 0‖ ≤ normRp_div_n := by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg hnormRp_nonneg]
        exact mul_le_of_le_one_right hnormRp_nonneg hw0.le
      let h : (Fin n → ℂ) → ℂ := f ∘ s
      have hh_mem : h ∈ caratheodoryClass (lpUnitBall ⊤ n) :=
        comp_mem_caratheodoryClass hs_diff.differentiableOn hmaps_s (by ext; simp [s]) hf
      have hh_bound := hadm h hh_mem
      rw [poweredBohrSum_le_one_iff hp_pos] at hh_bound ⊢
      have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
      have hh0 : h 0 = 1 := (mem_caratheodoryClass_iff.mp hh_mem).2.2
      simp only [holomorphicTaylorCoeff_zero, hf0, hh0, norm_one, ENNReal.ofReal_one,
        ENNReal.one_rpow] at hh_bound ⊢
      have hcoeff_h (k : ℕ) (α : Fin n → ℕ)
          (hα : α ∈ Finset.Nat.antidiagonalTuple n k) :
          holomorphicTaylorCoeff h 0 α =
            holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
              ((Nat.multinomial Finset.univ α : ℂ) * ((n : ℂ)⁻¹) ^ k) := by
        let c_h : (Fin n → ℕ) → ℂ := fun β ↦
          holomorphicTaylorCoeff f 0 (fun _ ↦ ∑ j, β j) *
            ((Nat.multinomial Finset.univ β : ℂ) * ((n : ℂ)⁻¹) ^ (∑ j, β j))
        have hhasSum_h : ∀ x ∈ lpUnitBall ⊤ n,
            HasSum (fun β : Fin n → ℕ ↦ (∏ j, x j ^ β j) • c_h β) (h x) := by
          intro x hx
          have hsx : s x ∈ lpUnitBall ⊤ 1 := hmaps_s hx
          have hf_sum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
            (isOpen_lpUnitBall le_top 1) (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
            (mem_caratheodoryClass_iff.mp hf).1 hsx
          have hf_group : HasSum (fun k : ℕ ↦
              (s x 0) ^ k * holomorphicTaylorCoeff f 0 (fun _ ↦ k)) (h x) := by
            let e1 : ℕ ≃ (Fin 1 → ℕ) :=
              ⟨fun k _ ↦ k, fun β ↦ β 0, fun _ ↦ rfl, fun β ↦ by ext i; fin_cases i; rfl⟩
            convert (e1.hasSum_iff).mpr hf_sum using 1
            · ext k; simp [e1, s, smul_eq_mul]
            · rfl
          have hinner (k : ℕ) :
              HasSum (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                (∏ j, x j ^ α.1 j) • c_h α.1)
                ((s x 0) ^ k * holomorphicTaylorCoeff f 0 (fun _ ↦ k)) := by
            convert hasSum_fintype
              (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                (∏ j, x j ^ α.1 j) • c_h α.1) using 1
            rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n k)
              (fun α ↦ (∏ j, x j ^ α j) • c_h α)]
            dsimp only [s]
            have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n)) x k
            rw [mul_pow, hmult, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr
              (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
              fun α hα ↦ ?_
            have hk_eq := Finset.Nat.mem_antidiagonalTuple.mp hα
            simp only [c_h, hk_eq, smul_eq_mul]
            ring
          have hsumm_sigma : Summable
              (fun p : Σ k : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                (∏ j, x j ^ p.2.1 j) • c_h p.2.1) := by
            refine Summable.of_norm ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ?_)
            have hinner_norm (k : ℕ) :
                HasSum (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                  ‖(∏ j, x j ^ α.1 j) • c_h α.1‖)
                  (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k)‖ *
                    (∑ j : Fin n, (n : ℝ)⁻¹ * ‖x j‖) ^ k) := by
              convert hasSum_fintype
                (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                  ‖(∏ j, x j ^ α.1 j) • c_h α.1‖) using 1
              rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n k)
                (fun α ↦ ‖(∏ j, x j ^ α j) • c_h α‖)]
              have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
                (fun j ↦ (n : ℝ)⁻¹ * ‖x j‖) k
              simp only [hmult, Finset.mul_sum]
              refine Finset.sum_congr
                (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
                fun α hα ↦ ?_
              have hk_eq := Finset.Nat.mem_antidiagonalTuple.mp hα
              rw [norm_smul, norm_prod]
              simp only [c_h, hk_eq, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              have hprod_split : (∏ j : Fin n, ((n : ℝ)⁻¹ * ‖x j‖) ^ α j) =
                  ((n : ℝ)⁻¹) ^ k * ∏ j : Fin n, ‖x j‖ ^ α j := by
                simp_rw [mul_pow]
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk_eq]
              rw [hprod_split]
              ring
            refine ⟨fun k ↦ (hinner_norm k).summable, ?_⟩
            have hcoeff_bd (k : ℕ) : ‖holomorphicTaylorCoeff f 0 (fun _ : Fin 1 ↦ k)‖ ≤ 2 := by
              cases k with
              | zero =>
                have h0 : (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 := rfl
                rw [h0, holomorphicTaylorCoeff_zero, hf0, norm_one]; norm_num
              | succ m => exact norm_holomorphicTaylorCoeff_fin_one_le hf (by omega : 1 ≤ m + 1)
            have hs_lt : (∑ j : Fin n, (n : ℝ)⁻¹ * ‖x j‖) < 1 := by
              rw [lpUnitBall_top_eq_pi_ball] at hx
              have hsum_lt : (∑ j : Fin n, (n : ℝ)⁻¹ * ‖x j‖) < ∑ _ : Fin n, (n : ℝ)⁻¹ :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
                  (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hx j trivial))
                    (inv_pos.mpr hn_pos)).trans_eq (mul_one _)
              refine hsum_lt.trans_eq ?_
              simp [mul_inv_cancel₀ hn_pos.ne']
            have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ) * (∑ j : Fin n, (n : ℝ)⁻¹ * ‖x j‖) ^ k) :=
              (summable_geometric_of_lt_one
                (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (norm_nonneg _))
                hs_lt).mul_left 2
            exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
              (fun k ↦ by
                rw [(hinner_norm k).tsum_eq]
                exact mul_le_mul_of_nonneg_right (hcoeff_bd k)
                  (pow_nonneg (Finset.sum_nonneg fun j _ ↦
                    mul_nonneg (inv_nonneg.mpr hn_pos.le) (norm_nonneg _)) _))
              hgeom
          have hsigma := hf_group.sigma_of_hasSum hinner hsumm_sigma
          let e_deg : (Σ k : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k}) ≃
              (Fin n → ℕ) :=
            ⟨fun p ↦ p.2.1,
             fun α ↦ ⟨∑ j, α j, α, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩,
             fun ⟨k, α, hα⟩ ↦ by
               have hk := Finset.Nat.mem_antidiagonalTuple.mp hα; subst hk; rfl,
             fun _ ↦ rfl⟩
          exact (e_deg.hasSum_iff).mp hsigma
        have huniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
          (nonempty_lpUnitBall ENNReal.zero_lt_top n)
          (isOpen_lpUnitBall le_top n) (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n)
          (mem_caratheodoryClass_iff.mp hh_mem).1).unique
          (fun x hx ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
            (isOpen_lpUnitBall le_top n) (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n)
            (mem_caratheodoryClass_iff.mp hh_mem).1 hx) hhasSum_h
        have hval := congr_fun huniq α
        dsimp only [c_h] at hval
        rwa [Finset.Nat.mem_antidiagonalTuple.mp hα] at hval
      have hdeg_le (k : ℕ) :
          (∑ β ∈ Finset.Nat.antidiagonalTuple 1 (k + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 β‖ *
              ∏ i, |‖((normRp_div_n : ℂ) • w) i‖| ^ β i)) ^ p) ≤
            ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
              (ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ * ∏ j, |r j| ^ α j)) ^ p := by
        have hanti1 : Finset.Nat.antidiagonalTuple 1 (k + 1) = {fun _ : Fin 1 ↦ k + 1} := by
          ext β; simp [funext_iff, Fin.forall_fin_one]
        rw [hanti1, Finset.sum_singleton, Fin.prod_univ_one, abs_norm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
        have hterm_h (α : Fin n → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple n (k + 1)) :
            (ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ * ∏ j, |r j| ^ α j)) ^ p =
              ENNReal.ofReal
                ((‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
                  ((Nat.multinomial Finset.univ α : ℝ) * (n : ℝ)⁻¹ ^ (k + 1)) *
                  ∏ j, |r j| ^ α j) ^ p) := by
          rw [hcoeff_h (k + 1) α hα, norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
            norm_inv, Complex.norm_natCast, mul_assoc]
          exact ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le
        rw [Finset.sum_congr rfl hterm_h,
          ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_nonneg : 0 ≤ ∑ j : Fin n, r j ^ p :=
          Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _
        have hmult_id :
            (∑ j : Fin n, r j ^ p) ^ (k + 1) =
              ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
                (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin n, (|r j| ^ α j) ^ p := by
          have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
            (fun j ↦ r j ^ p) (k + 1)
          rw [h1]
          refine Finset.sum_congr
            (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
            fun α _ ↦ ?_
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [abs_of_nonneg (hr₀ j), ← Real.rpow_natCast (r j ^ p) (α j),
            ← Real.rpow_mul (hr₀ j), ← Real.rpow_natCast (r j) (α j),
            ← Real.rpow_mul (hr₀ j), mul_comm ((α j : ℕ) : ℝ) p]
        have hlhs_le :
            (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
              ‖((normRp_div_n : ℂ) • w) 0‖ ^ (k + 1)) ^ p ≤
              ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                ((n : ℝ)⁻¹ ^ (k + 1)) ^ p * (∑ j : Fin n, r j ^ p) ^ (k + 1) := by
          calc
            (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
              ‖((normRp_div_n : ℂ) • w) 0‖ ^ (k + 1)) ^ p
                ≤ (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
                    normRp_div_n ^ (k + 1)) ^ p :=
                  Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le _)
                      (norm_nonneg _)) hp_pos.le
            _ = ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                  ((n : ℝ)⁻¹ ^ (k + 1)) ^ p *
                  ((∑ j : Fin n, r j ^ p) ^ (1 / p)) ^ (p * ((k + 1 : ℕ) : ℝ)) := by
                  dsimp [normRp_div_n]
                  rw [div_eq_inv_mul, mul_pow,
                    Real.mul_rpow (norm_nonneg _) (mul_nonneg (by positivity) (by positivity)),
                    Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_natCast ((∑ j, r j ^ p) ^ (1 / p)) (k + 1),
                    ← Real.rpow_mul (Real.rpow_nonneg hsum_nonneg _),
                    mul_comm ((k + 1 : ℕ) : ℝ) p, mul_assoc]
            _ = ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                  ((n : ℝ)⁻¹ ^ (k + 1)) ^ p * (∑ j : Fin n, r j ^ p) ^ (k + 1) := by
                  rw [← Real.rpow_mul hsum_nonneg, ← mul_assoc,
                    one_div_mul_cancel hp_pos.ne', one_mul, Real.rpow_natCast]
        refine hlhs_le.trans ?_
        rw [hmult_id, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have hmult_ge1 : (1 : ℝ) ≤ (Nat.multinomial Finset.univ α : ℝ) := by
          exact_mod_cast Nat.multinomial_pos Finset.univ α
        have hmult_le_pow : (Nat.multinomial Finset.univ α : ℝ) ≤
            (Nat.multinomial Finset.univ α : ℝ) ^ p :=
          Real.self_le_rpow_of_one_le hmult_ge1 hp
        have hprod_eq : (∏ j : Fin n, |r j| ^ α j) ^ p =
            ∏ j : Fin n, (|r j| ^ α j) ^ p := by
          have : ∀ s : Finset (Fin n), (∏ j ∈ s, |r j| ^ α j) ^ p =
              ∏ j ∈ s, (|r j| ^ α j) ^ p := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.prod_insert hj, Finset.prod_insert hj,
                Real.mul_rpow (pow_nonneg (abs_nonneg _) _)
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _), ih]
          exact this Finset.univ
        rw [Real.mul_rpow (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _),
          Real.mul_rpow (norm_nonneg _) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), hprod_eq]
        calc
          ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p * ((n : ℝ)⁻¹ ^ (k + 1)) ^ p *
              ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin n, (|r j| ^ α j) ^ p)
              = ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                  ((Nat.multinomial Finset.univ α : ℝ) * ((n : ℝ)⁻¹ ^ (k + 1)) ^ p) *
                  ∏ j : Fin n, (|r j| ^ α j) ^ p := by ring
          _ ≤ ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                ((Nat.multinomial Finset.univ α : ℝ) ^ p * ((n : ℝ)⁻¹ ^ (k + 1)) ^ p) *
                ∏ j : Fin n, (|r j| ^ α j) ^ p := by
                gcongr
      exact (add_le_add_right (tsum_le_tsum hdeg_le) 1).trans hh_bound
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun j ↦ r j) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by simp [mul_inv_cancel₀ hn_pos.ne']) (fun j _ ↦ hr₀ j) hp
    simp only [← div_eq_inv_mul, ← Finset.sum_div] at hmean
    have hsum_rp_le : (∑ j : Fin n, r j ^ p) ≤ (rStar * (n : ℝ)) ^ p := by
      have h1 : (∑ j : Fin n, r j ^ p) ^ (1 / p) ≤ rStar * (n : ℝ) := by
        dsimp [normRp_div_n] at hnormRp_le
        rwa [div_le_iff₀ hn_pos] at hnormRp_le
      have h2 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _) _)
        h1 hp_pos.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
      exact h2
    have hpow_le : ((∑ j : Fin n, r j) / (n : ℝ)) ^ p ≤ (rStar / (n : ℝ) ^ (1 / p - 1)) ^ p := by
      calc
        ((∑ j : Fin n, r j) / (n : ℝ)) ^ p
            ≤ (∑ j : Fin n, r j ^ p) / (n : ℝ) := hmean
        _ ≤ (rStar * (n : ℝ)) ^ p / (n : ℝ) := div_le_div_of_nonneg_right hsum_rp_le hn_pos.le
        _ = (rStar / (n : ℝ) ^ (1 / p - 1)) ^ p := by
              rw [Real.mul_rpow hrStar_pos.le hn_pos.le,
                Real.div_rpow hrStar_pos.le (Real.rpow_nonneg hn_pos.le _),
                ← Real.rpow_mul hn_pos.le, sub_mul, one_div_mul_cancel hp_pos.ne', one_mul,
                Real.rpow_sub hn_pos, Real.rpow_one, div_div_eq_mul_div, mul_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ hr₀ j) hn_pos.le) _)
      hpow_le (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun j _ ↦ hr₀ j) hn_pos.le),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hrStar_pos.le (Real.rpow_nonneg hn_pos.le _)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hstep
    exact hstep

end Papers.arxiv_2309_15550
