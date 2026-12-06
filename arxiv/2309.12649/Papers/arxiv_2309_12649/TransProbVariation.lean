module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.DistributionLaws

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transition Probability Total Variation Bounds

Derivative $P'_{N, i+1}(s)$ and total variation quantity
$\beta_N(i, \theta) = \int_0^\theta |P'_{N, i+1}(s)|\,\mathrm{d}s + P_{N, i+1}(\theta)$
appearing in the Lévy-type contraction proof (`Theorem 3.1`, eqs. `(3.14)`–`(3.15)`):

- `Papers.arxiv_2309_12649.renyiTransProbDeriv`, `Papers.arxiv_2309_12649.renyiTransProbVar`
- `renyiTransProbVar_eq_of_eq_two`, `renyiTransProbVar_eq_of_three_le`,
  `renyiTransProbVar_le_of_lt`, `renyiTransProbVar_le`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 3, `Theorem 3.1` proof, eqs. `(3.14)`–`(3.15)` (lines 600–690):
  `renyiTransProbDeriv`, `renyiTransProbVar`, `renyiTransProbVar_eq_of_eq_two`,
  `renyiTransProbVar_eq_of_three_le`, `renyiTransProbVar_le_of_lt`, `renyiTransProbVar_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

/-! ### 1. Transition Probability Derivative and Total Variation $\beta_N(i, \theta)$ -/

/-- Derivative $P'_{N, i+1}(s) = \frac{i - N + 1}{(s + i)^2} - \frac{i - N + 2}{(s + i + 1)^2}$
for $s \ge 0$ and $i \ge N$. -/
@[nolint defsWithUnderscore]
def renyiTransProbDeriv (N i : ℕ) (s : ℝ) : ℝ :=
  ((i : ℝ) - (N : ℝ) + 1) / (s + (i : ℝ)) ^ 2 -
    ((i : ℝ) - (N : ℝ) + 2) / (s + (i : ℝ) + 1) ^ 2
theorem renyiTransProbDeriv_def (N i : ℕ) (s : ℝ) :
    renyiTransProbDeriv N i s =
      ((i : ℝ) - (N : ℝ) + 1) / (s + (i : ℝ)) ^ 2 -
        ((i : ℝ) - (N : ℝ) + 2) / (s + (i : ℝ) + 1) ^ 2 := by rfl

/-- Variation quantity $\beta_N(i, \theta) = \int_0^\theta |P'_{N, i+1}(s)|\,\mathrm{d}s +
P_{N, i+1}(\theta)$ from eq. `(3.14)`. -/
@[nolint defsWithUnderscore]
def renyiTransProbVar (N i : ℕ) (θ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..θ, |renyiTransProbDeriv N i s|) + renyiTransProb N (i + 1) θ
theorem renyiTransProbVar_def (N i : ℕ) (θ : ℝ) :
    renyiTransProbVar N i θ =
      (∫ s in (0 : ℝ)..θ, |renyiTransProbDeriv N i s|) + renyiTransProb N (i + 1) θ := by rfl

/-- Pointwise derivative `HasDerivAt (renyiTransProb N (i + 1)) (renyiTransProbDeriv N i s) s`
for $2 \le N \le i$ and $0 \le s$. -/
theorem hasDerivAt_renyiTransProb_succ {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (renyiTransProb N (i + 1)) (renyiTransProbDeriv N i s) s := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : s + (i : ℝ) ≠ 0 := by linarith
  have h2 : s + (i : ℝ) + 1 ≠ 0 := by linarith
  have hnum : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ) - 1) 1 s := by
    simpa using ((hasDerivAt_id s).add_const (N : ℝ)).sub_const 1
  have hden1 : HasDerivAt (fun z : ℝ ↦ z + ((i + 1 : ℕ) : ℝ)) 1 s := by
    simpa using (hasDerivAt_id s).add_const ((i + 1 : ℕ) : ℝ)
  have hden2 : HasDerivAt (fun z : ℝ ↦ z + ((i + 1 : ℕ) : ℝ) - 1) 1 s := by
    simpa using ((hasDerivAt_id s).add_const ((i + 1 : ℕ) : ℝ)).sub_const 1
  have hprod := hden1.mul hden2
  have hden_ne : (s + ((i + 1 : ℕ) : ℝ)) * (s + ((i + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
    push_cast; exact mul_ne_zero (by linarith) (by linarith)
  have hfn : renyiTransProb N (i + 1) =
      (fun z : ℝ ↦ z + (N : ℝ) - 1) /
        ((fun z : ℝ ↦ z + ((i + 1 : ℕ) : ℝ)) *
          (fun z : ℝ ↦ z + ((i + 1 : ℕ) : ℝ) - 1)) := by
    ext z; rw [renyiTransProb_def]; rfl
  rw [hfn]
  refine (HasDerivAt.div hnum hprod hden_ne).congr_deriv ?_
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [renyiTransProbDeriv]
  push_cast
  rw [show s + ((i : ℝ) + 1) - 1 = s + (i : ℝ) by ring,
    show s + ((i : ℝ) + 1) = s + (i : ℝ) + 1 by ring]
  field_simp [h1, h2]; ring

/-- Continuity of $s \mapsto P'_{N, i+1}(s)$ on $[0, 1]$ for $2 \le N \le i$. -/
theorem continuousOn_renyiTransProbDeriv {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) :
    ContinuousOn (renyiTransProbDeriv N i) (Set.Icc (0 : ℝ) 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  unfold renyiTransProbDeriv
  refine (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
    fun s hs ↦ pow_ne_zero 2 (by dsimp; linarith [hs.1])).sub
    (continuousOn_const.div
      (((continuousOn_id.add continuousOn_const).add continuousOn_const).pow 2)
      fun s hs ↦ pow_ne_zero 2 (by dsimp; linarith [hs.1]))

/-- Exact formula `(3.15)` when $i = N = 2$: $\beta_2(2, \theta) = 2 P_{2, 3}(\theta) - 1 / 6$
for $\theta \in [0, \sqrt{2} - 1]$ and $6 - 4\sqrt{2} - 1 / 6$ for
$\theta \in (\sqrt{2} - 1, 1]$. -/
theorem renyiTransProbVar_eq_of_eq_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    renyiTransProbVar 2 2 θ =
      if θ ≤ Real.sqrt 2 - 1 then 2 * renyiTransProb 2 3 θ - 1 / 6
      else 6 - 4 * Real.sqrt 2 - 1 / 6 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 - 1 := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt1 : Real.sqrt 2 - 1 < 1 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsign : ∀ s : ℝ, 0 ≤ s →
      (0 ≤ renyiTransProbDeriv 2 2 s ↔ s ≤ Real.sqrt 2 - 1) := by
    intro s hs
    rw [renyiTransProbDeriv]
    have hden1 : (0 : ℝ) < (s + 2) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < (s + 2 + 1) ^ 2 := by positivity
    rw [sub_nonneg]
    have hdiv : ((2 : ℕ) - (2 : ℕ) + 2 : ℝ) / (s + (2 : ℕ) + 1) ^ 2 ≤
        ((2 : ℕ) - (2 : ℕ) + 1 : ℝ) / (s + (2 : ℕ)) ^ 2 ↔
        ((2 : ℝ) - 2 + 2) * (s + 2) ^ 2 ≤ ((2 : ℝ) - 2 + 1) * (s + 2 + 1) ^ 2 := by
      push_cast; exact div_le_div_iff₀ hden2 hden1
    rw [hdiv, ← sub_nonneg]
    have hid : ((2 : ℝ) - 2 + 1) * (s + 2 + 1) ^ 2 - ((2 : ℝ) - 2 + 2) * (s + 2) ^ 2 =
        2 - (s + 1) ^ 2 := by ring
    rw [hid, sub_nonneg]
    constructor
    · intro h
      have h1 : s + 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ s + 1)]
        exact Real.sqrt_le_sqrt h
      linarith
    · intro h
      have h1 : (s + 1) ^ 2 ≤ Real.sqrt 2 ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hint_pos : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.sqrt 2 - 1 →
      (∫ s in a..b, |renyiTransProbDeriv 2 2 s|) =
        renyiTransProb 2 3 b - renyiTransProb 2 3 a := by
    intro a b ha hab hb
    have hcongr : Set.EqOn (fun s ↦ |renyiTransProbDeriv 2 2 s|) (renyiTransProbDeriv 2 2)
        (Set.uIcc a b) := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      exact abs_of_nonneg ((hsign s (ha.trans hs.1)).2 (hs.2.trans hb))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦
          hasDerivAt_renyiTransProb_succ le_rfl le_rfl (ha.trans (Set.uIcc_of_le hab ▸ hs).1))
        (((continuousOn_renyiTransProbDeriv le_rfl le_rfl).mono
          (Set.Icc_subset_Icc ha (hb.trans hsqrt_lt1.le))).intervalIntegrable_of_Icc hab)]
  have hint_neg : ∀ a b : ℝ, Real.sqrt 2 - 1 ≤ a → a ≤ b → b ≤ 1 →
      (∫ s in a..b, |renyiTransProbDeriv 2 2 s|) =
        renyiTransProb 2 3 a - renyiTransProb 2 3 b := by
    intro a b ha hab hb
    have hcongr :
        Set.EqOn (fun s ↦ |renyiTransProbDeriv 2 2 s|) (fun s ↦ -renyiTransProbDeriv 2 2 s)
        (Set.uIcc a b) := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      have hs0 : 0 ≤ s := hsqrt_pos.le.trans (ha.trans hs.1)
      have hneg : renyiTransProbDeriv 2 2 s ≤ 0 := by
        rw [renyiTransProbDeriv, sub_nonpos]
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonpos]
        have hid : ((2 : ℝ) - 2 + 1) * (s + 2 + 1) ^ 2 -
            ((2 : ℝ) - 2 + 2) * (s + 2) ^ 2 = 2 - (s + 1) ^ 2 := by ring
        rw [hid, sub_nonpos]
        have h1 : Real.sqrt 2 ^ 2 ≤ (s + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [hs.1]) 2
        linarith
      exact abs_of_nonpos hneg
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_renyiTransProb_succ le_rfl le_rfl
          (hsqrt_pos.le.trans (ha.trans (Set.uIcc_of_le hab ▸ hs).1)))
        (((continuousOn_renyiTransProbDeriv le_rfl le_rfl).mono
          (Set.Icc_subset_Icc (hsqrt_pos.le.trans ha) hb)).intervalIntegrable_of_Icc hab)]
    ring
  have hP0 : renyiTransProb 2 3 0 = 1 / 6 := by
    rw [renyiTransProb_def]; norm_num
  rw [renyiTransProbVar]
  split_ifs with hle
  · rw [hint_pos 0 θ le_rfl hθ0 hle, hP0]; ring
  · have hgt : Real.sqrt 2 - 1 < θ := lt_of_not_ge hle
    have hint_abscont : IntervalIntegrable (fun s ↦ |renyiTransProbDeriv 2 2 s|) volume 0 θ :=
      (((continuousOn_renyiTransProbDeriv le_rfl le_rfl).abs).mono
        (Set.Icc_subset_Icc le_rfl hθ1)).intervalIntegrable_of_Icc hθ0
    have hmem : Real.sqrt 2 - 1 ∈ Set.uIcc 0 θ :=
      Set.uIcc_of_le hθ0 ▸ Set.mem_Icc.2 ⟨hsqrt_pos.le, hgt.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := Real.sqrt 2 - 1) (c := θ)
        (hint_abscont.mono_set (Set.uIcc_subset_uIcc_left hmem))
        (hint_abscont.mono_set (Set.uIcc_subset_uIcc_right hmem)),
      hint_pos 0 (Real.sqrt 2 - 1) le_rfl hsqrt_pos.le le_rfl,
      hint_neg (Real.sqrt 2 - 1) θ le_rfl hgt.le hθ1, hP0]
    have hP_sqrt : renyiTransProb 2 3 (Real.sqrt 2 - 1) = 3 - 2 * Real.sqrt 2 := by
      rw [renyiTransProb_def]
      push_cast
      have hd1 : (Real.sqrt 2 - 1) + (3 : ℝ) ≠ 0 := by linarith
      have hd2 : (Real.sqrt 2 - 1) + (3 : ℝ) - 1 ≠ 0 := by linarith
      rw [div_eq_iff (mul_ne_zero hd1 hd2)]
      nlinarith [hsq2]
    linarith

/-- Exact formula `(3.15)` when $i = N \ge 3$: $\beta_N(N, \theta) = (N - 1) / (N(N + 1))$. -/
theorem renyiTransProbVar_eq_of_three_le {N : ℕ} (hN : 3 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    renyiTransProbVar N N θ = ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  have hN2 : 2 ≤ N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, renyiTransProbDeriv N N s ≤ 0 := fun s hs ↦ by
    have h1 : 0 < s + (N : ℝ) := by linarith [hs.1]
    have h2 : 0 < s + (N : ℝ) + 1 := by linarith [hs.1]
    rw [renyiTransProbDeriv, sub_nonpos, div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]
    nlinarith [hs.1]
  have hcongr : Set.EqOn (fun s ↦ |renyiTransProbDeriv N N s|) (fun s ↦ -renyiTransProbDeriv N N s)
      (Set.uIcc 0 θ) := fun s hs ↦ by
    rw [Set.uIcc_of_le hθ0] at hs
    exact abs_of_nonpos (hneg s ⟨hs.1, hs.2.trans hθ1⟩)
  rw [renyiTransProbVar, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_renyiTransProb_succ hN2 le_rfl (Set.uIcc_of_le hθ0 ▸ hs).1)
      (((continuousOn_renyiTransProbDeriv hN2 le_rfl).mono
        (Set.Icc_subset_Icc le_rfl hθ1)).intervalIntegrable_of_Icc hθ0)]
  have hP0 : renyiTransProb N (N + 1) 0 = ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [renyiTransProb_def]; push_cast
    field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) + 1 ≠ 0 by linarith]; ring
  rw [← hP0]; ring

/-- Variation bound `(3.15)` when $i \ge N + 1$: $\beta_N(i, \theta) \le \sup_{s \in [0, 1]}
(2 P_{N, i+1}(s) - P_{N, i+1}(0))$. -/
theorem renyiTransProbVar_le_of_lt {N i : ℕ} (hN : 2 ≤ N) (hi : N + 1 ≤ i) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      renyiTransProbVar N i θ ≤ 2 * renyiTransProb N (i + 1) s - renyiTransProb N (i + 1) 0 := by
  have hNi : N ≤ i := Nat.le_of_succ_le hi
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi_ge : (N : ℝ) + 1 ≤ i := by exact_mod_cast hi
  let k : ℝ := (i : ℝ) - (N : ℝ) + 1
  have hk_ge : (2 : ℝ) ≤ k := by dsimp [k]; linarith
  let θ_star : ℝ := Real.sqrt (k * (k + 1)) - ((N : ℝ) - 1)
  have hsq : Real.sqrt (k * (k + 1)) ^ 2 = k * (k + 1) := Real.sq_sqrt (by positivity)
  have hsign : ∀ s : ℝ, 0 ≤ s →
      (0 ≤ renyiTransProbDeriv N i s ↔ s ≤ θ_star) := by
    intro s hs
    have h1 : 0 < s + (i : ℝ) := by linarith
    have h2 : 0 < s + (i : ℝ) + 1 := by linarith
    rw [renyiTransProbDeriv, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos h2) (sq_pos_of_pos h1)]
    have hid : ((i : ℝ) - (N : ℝ) + 1) * (s + (i : ℝ) + 1) ^ 2 -
        ((i : ℝ) - (N : ℝ) + 2) * (s + (i : ℝ)) ^ 2 =
        k * (k + 1) - (s + ((N : ℝ) - 1)) ^ 2 := by dsimp [k]; ring
    rw [← sub_nonneg, hid, sub_nonneg]
    dsimp [θ_star]
    constructor
    · intro h
      have h1 : s + ((N : ℝ) - 1) ≤ Real.sqrt (k * (k + 1)) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ s + ((N : ℝ) - 1))]
        exact Real.sqrt_le_sqrt h
      linarith
    · intro h
      have h1 : (s + ((N : ℝ) - 1)) ^ 2 ≤ Real.sqrt (k * (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hint_pos : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ θ_star → b ≤ 1 →
      (∫ s in a..b, |renyiTransProbDeriv N i s|) =
        renyiTransProb N (i + 1) b - renyiTransProb N (i + 1) a := by
    intro a b ha hab hb hb1
    have hcongr : Set.EqOn (fun s ↦ |renyiTransProbDeriv N i s|) (renyiTransProbDeriv N i)
        (Set.uIcc a b) := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      exact abs_of_nonneg ((hsign s (ha.trans hs.1)).2 (hs.2.trans hb))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_renyiTransProb_succ hN hNi (ha.trans (Set.uIcc_of_le hab ▸ hs).1))
        (((continuousOn_renyiTransProbDeriv hN hNi).mono
          (Set.Icc_subset_Icc ha hb1)).intervalIntegrable_of_Icc hab)]
  by_cases hθ_le : θ ≤ θ_star
  · refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
    rw [renyiTransProbVar, hint_pos 0 θ le_rfl hθ0 hθ_le hθ1]; linarith
  · have hθ_gt : θ_star < θ := lt_of_not_ge hθ_le
    by_cases hstar0 : 0 ≤ θ_star
    · refine ⟨θ_star, ⟨hstar0, hθ_gt.le.trans hθ1⟩, ?_⟩
      have hint_neg : (∫ s in θ_star..θ, |renyiTransProbDeriv N i s|) =
          renyiTransProb N (i + 1) θ_star - renyiTransProb N (i + 1) θ := by
        have hcongr : Set.EqOn (fun s ↦ |renyiTransProbDeriv N i s|)
            (fun s ↦ -renyiTransProbDeriv N i s) (Set.uIcc θ_star θ) := fun s hs ↦ by
          rw [Set.uIcc_of_le hθ_gt.le] at hs
          have hs0 : 0 ≤ s := hstar0.trans hs.1
          have hneg : renyiTransProbDeriv N i s ≤ 0 := by
            rw [renyiTransProbDeriv, sub_nonpos,
              div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)),
              ← sub_nonpos]
            have hid : ((i : ℝ) - (N : ℝ) + 1) * (s + (i : ℝ) + 1) ^ 2 -
                ((i : ℝ) - (N : ℝ) + 2) * (s + (i : ℝ)) ^ 2 =
                k * (k + 1) - (s + ((N : ℝ) - 1)) ^ 2 := by dsimp [k]; ring
            rw [hid, sub_nonpos]
            have h1 : Real.sqrt (k * (k + 1)) ^ 2 ≤ (s + ((N : ℝ) - 1)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _)
                (by dsimp [θ_star] at hs; linarith [hs.1]) 2
            linarith
          exact abs_of_nonpos hneg
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hasDerivAt_renyiTransProb_succ hN hNi
              (hstar0.trans (Set.uIcc_of_le hθ_gt.le ▸ hs).1))
            (((continuousOn_renyiTransProbDeriv hN hNi).mono
              (Set.Icc_subset_Icc hstar0 hθ1)).intervalIntegrable_of_Icc hθ_gt.le)]
        ring
      have hint_abs : IntervalIntegrable (fun s ↦ |renyiTransProbDeriv N i s|) volume 0 θ :=
        (((continuousOn_renyiTransProbDeriv hN hNi).abs).mono
          (Set.Icc_subset_Icc le_rfl hθ1)).intervalIntegrable_of_Icc hθ0
      have hmem : θ_star ∈ Set.uIcc 0 θ :=
        Set.uIcc_of_le hθ0 ▸ Set.mem_Icc.2 ⟨hstar0, hθ_gt.le⟩
      rw [renyiTransProbVar, ← intervalIntegral.integral_add_adjacent_intervals
          (a := 0) (b := θ_star) (c := θ)
          (hint_abs.mono_set (Set.uIcc_subset_uIcc_left hmem))
          (hint_abs.mono_set (Set.uIcc_subset_uIcc_right hmem)),
        hint_pos 0 θ_star le_rfl hstar0 le_rfl (hθ_gt.le.trans hθ1), hint_neg]
      linarith
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hcongr : Set.EqOn (fun s ↦ |renyiTransProbDeriv N i s|)
          (fun s ↦ -renyiTransProbDeriv N i s) (Set.uIcc 0 θ) := fun s hs ↦ by
        rw [Set.uIcc_of_le hθ0] at hs
        have hneg : renyiTransProbDeriv N i s ≤ 0 := by
          by_contra hpos
          have hle := (hsign s hs.1).1 (not_le.1 hpos).le
          linarith [hs.1]
        exact abs_of_nonpos hneg
      have hcont_sub : ContinuousOn (fun s ↦ renyiTransProbDeriv N i s) (Set.Icc 0 θ) :=
        (continuousOn_renyiTransProbDeriv hN hNi).mono (Set.Icc_subset_Icc le_rfl hθ1)
      rw [renyiTransProbVar, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hasDerivAt_renyiTransProb_succ hN hNi (Set.uIcc_of_le hθ0 ▸ hs).1)
          (hcont_sub.intervalIntegrable_of_Icc hθ0)]
      linarith

/-- Uniform upper bound on $\beta_N(i, \theta)$ over all $2 \le N \le i$ and $\theta \in [0, 1]$:
bounded by $6 - 4\sqrt{2} - 1 / 6$ when $N = 2$ and by $(N - 1) / (N(N + 1))$ when $N \ge 3$. -/
theorem renyiTransProbVar_le {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    renyiTransProbVar N i θ ≤
      if N = 2 then 6 - 4 * Real.sqrt 2 - 1 / 6
      else ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rcases eq_or_lt_of_le hN with rfl | hN3
    · rw [ite_eq_left rfl, renyiTransProbVar_eq_of_eq_two hθ0 hθ1]
      split_ifs with hle
      · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hP_le : renyiTransProb 2 3 θ ≤ 3 - 2 * Real.sqrt 2 := by
          rw [renyiTransProb_def]
          push_cast
          have hden : (0 : ℝ) < (θ + 3) * (θ + 3 - 1) := mul_pos (by linarith) (by linarith)
          rw [div_le_iff₀ hden, ← sub_nonneg]
          have hid : (3 - 2 * Real.sqrt 2) * ((θ + 3) * (θ + 3 - 1)) -
              (θ + 2 - 1) = (3 - 2 * Real.sqrt 2) * (θ - (Real.sqrt 2 - 1)) ^ 2 := by
            nlinarith [hsq2]
          rw [hid]
          exact mul_nonneg (by nlinarith [hsq2]) (sq_nonneg _)
        linarith
      · exact le_rfl
    · rw [ite_eq_right (by omega), renyiTransProbVar_eq_of_three_le hN3 hθ0 hθ1]
  · obtain ⟨s, hs, hvar_le⟩ := renyiTransProbVar_le_of_lt hN hlt hθ0 hθ1
    refine hvar_le.trans ?_
    rcases eq_or_lt_of_le hN with rfl | hN3
    · rw [ite_eq_left rfl]
      have hsq2 : Real.sqrt 2 < 17 / 12 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hlt
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have hi0 : (i : ℝ) ≠ 0 := by linarith
      have hi1 : (i : ℝ) + 1 ≠ 0 := by linarith
      have hP_eq : 2 * renyiTransProb 2 (i + 1) s - renyiTransProb 2 (i + 1) 0 =
          2 * (s + 1) / ((s + (i : ℝ)) * (s + (i : ℝ) + 1)) - 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
        rw [renyiTransProb_def, renyiTransProb_def]; push_cast
        rw [show s + ((i : ℝ) + 1) - 1 = s + (i : ℝ) by ring,
          show s + ((i : ℝ) + 1) = s + (i : ℝ) + 1 by ring,
          show (0 : ℝ) + ((i : ℝ) + 1) - 1 = (i : ℝ) by ring,
          show (0 : ℝ) + ((i : ℝ) + 1) = (i : ℝ) + 1 by ring]
        have h1' : s + (i : ℝ) ≠ 0 := by linarith
        have h2' : s + (i : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hi0, hi1, h1', h2']; ring
      rw [hP_eq]
      have hnum_le : 2 * (s + 1) / ((s + (i : ℝ)) * (s + (i : ℝ) + 1)) ≤
          4 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
        have hd1 : (0 : ℝ) < (s + (i : ℝ)) * (s + (i : ℝ) + 1) :=
          mul_pos (by linarith) (by linarith)
        rw [div_le_div_iff₀ hd1 (by positivity), ← sub_nonneg]
        have hid : 4 * ((s + (i : ℝ)) * (s + (i : ℝ) + 1)) -
            2 * (s + 1) * (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
            (1 - s) * (2 * ((i : ℝ) + 1) * ((i : ℝ) - 2) - 4 * s) := by ring
        rw [hid]
        exact mul_nonneg (by linarith) (by nlinarith)
      have hrat_le :
          4 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) - 1 / ((i : ℝ) * ((i : ℝ) + 1)) ≤ 1 / 6 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity),
          add_comm (1 / 6) (1 / ((i : ℝ) * ((i : ℝ) + 1)))]
        have : (1 / ((i : ℝ) * ((i : ℝ) + 1)) + 1 / 6) * (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
            ((i : ℝ) + 2) / (i : ℝ) + ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6 := by
          field_simp [hi0, hi1]
        rw [this]
        have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
        have h1 : 1 ≤ ((i : ℝ) + 2) / (i : ℝ) := (one_le_div hi_pos).2 (by linarith)
        nlinarith
      linarith
    · rw [ite_eq_right (by omega)]
      have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hi_ge : (N : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have hi0 : (i : ℝ) ≠ 0 := by linarith
      have hi1 : (i : ℝ) + 1 ≠ 0 := by linarith
      have hP_eq : 2 * renyiTransProb N (i + 1) s - renyiTransProb N (i + 1) 0 =
          2 * (s + (N : ℝ) - 1) / ((s + (i : ℝ)) * (s + (i : ℝ) + 1)) -
            ((N : ℝ) - 1) / ((i : ℝ) * ((i : ℝ) + 1)) := by
        rw [renyiTransProb_def, renyiTransProb_def]; push_cast
        rw [show s + ((i : ℝ) + 1) - 1 = s + (i : ℝ) by ring,
          show s + ((i : ℝ) + 1) = s + (i : ℝ) + 1 by ring,
          show (0 : ℝ) + ((i : ℝ) + 1) - 1 = (i : ℝ) by ring,
          show (0 : ℝ) + ((i : ℝ) + 1) = (i : ℝ) + 1 by ring]
        have h1' : s + (i : ℝ) ≠ 0 := by linarith
        have h2' : s + (i : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hi0, hi1, h1', h2']; ring
      rw [hP_eq]
      rcases eq_or_lt_of_le (show N + 1 ≤ i from hlt) with rfl | hi2
      · push_cast
        have hpos_0 : 0 ≤ ((N : ℝ) - 1) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) :=
          div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        have hmain : 2 * (s + (N : ℝ) - 1) / ((s + ((N : ℝ) + 1)) * (s + ((N : ℝ) + 1) + 1)) ≤
            ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) +
              ((N : ℝ) - 1) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by
          have hrhs : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) +
              ((N : ℝ) - 1) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) =
              2 * ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 2)) := by
            field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) + 1 ≠ 0 by linarith,
              show (N : ℝ) + 2 ≠ 0 by linarith]; ring
          have hd1 : (0 : ℝ) < (s + ((N : ℝ) + 1)) * (s + ((N : ℝ) + 1) + 1) :=
            mul_pos (by linarith) (by linarith)
          have hd2 : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 2) := mul_pos (by linarith) (by linarith)
          have hden_ge : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≤
              (s + ((N : ℝ) + 1)) * (s + ((N : ℝ) + 1) + 1) := by nlinarith
          rw [hrhs, div_le_div_iff₀ hd1 hd2]
          nlinarith [sq_nonneg s, hden_ge]
        linarith
      · have hi2R : (N : ℝ) + 2 ≤ i := by exact_mod_cast hi2
        have hnum_le : 2 * (s + (N : ℝ) - 1) / ((s + (i : ℝ)) * (s + (i : ℝ) + 1)) ≤
            2 * (N : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) := by
          have hd1 : (0 : ℝ) < (s + (i : ℝ)) * (s + (i : ℝ) + 1) :=
            mul_pos (by linarith) (by linarith)
          have hd2 : (0 : ℝ) < (i : ℝ) * ((i : ℝ) + 1) := mul_pos (by linarith) (by linarith)
          have hden_ge : (i : ℝ) * ((i : ℝ) + 1) ≤ (s + (i : ℝ)) * (s + (i : ℝ) + 1) := by
            nlinarith
          rw [div_le_div_iff₀ hd1 hd2]
          nlinarith [sq_nonneg s, hden_ge]
        have hsub_eq : 2 * (N : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) -
            ((N : ℝ) - 1) / ((i : ℝ) * ((i : ℝ) + 1)) =
            ((N : ℝ) + 1) / ((i : ℝ) * ((i : ℝ) + 1)) := by
          rw [div_sub_div_same]; ring
        have hmid_le : ((N : ℝ) + 1) / ((i : ℝ) * ((i : ℝ) + 1)) ≤
            ((N : ℝ) + 1) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
          refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
          nlinarith
        have hrat_le : ((N : ℝ) + 1) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) ≤
            ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith)), ← sub_nonneg]
          have hpoly : ((N : ℝ) - 1) * (((N : ℝ) + 2) * ((N : ℝ) + 3)) -
              ((N : ℝ) + 1) * ((N : ℝ) * ((N : ℝ) + 1)) =
              2 * ((N : ℝ) ^ 2 - 3) := by ring
          rw [hpoly]
          nlinarith
        linarith

end Papers.arxiv_2309_12649
end
