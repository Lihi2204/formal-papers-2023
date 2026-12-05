module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Papers.arxiv_2311_16084.BlindGame

import Mathlib.Topology.Order.Lattice

/-!
# Blind Number Sequencing: Risk-Tolerant Optimal Strategy and Small-`n` Analysis

Formalizes the optimal dynamic-programming value function `optimalWinProb`, Bellman optimality
among all measurable `BlindStrategy`s, realizability by a monotone `CutoffStrategy`, the
risk-tolerant cutoff formula (Equation (3)), unconditional boundary avoidance, strict dominance
from `n = 3` onward, and exact derivations for `n = 2` and `n = 3` from Section 4 of Kuklinski and
Vogel, *Blind Number Sequencing* (`arXiv:2311.16084`).

## Main declarations

- `Papers.arxiv_2311_16084.branchWinProb`, `Papers.arxiv_2311_16084.maxBranchWinProb`,
  `Papers.arxiv_2311_16084.optimalWinProb`: recursive optimal win probability (Equation (2)).
- `Papers.arxiv_2311_16084.winProb_le_optimalWinProb`,
  `Papers.arxiv_2311_16084.optimalCutoffStrategy`,
  `Papers.arxiv_2311_16084.winProb_optimalCutoffStrategy`: Bellman optimality and realizability.
- `Papers.arxiv_2311_16084.rtCutoff`, `Papers.arxiv_2311_16084.rtNodes`,
  `Papers.arxiv_2311_16084.optimalSlot_rtCutoff_lower`,
  `Papers.arxiv_2311_16084.optimalCutoff_eq_rtNodes_of_le_four`,
  `Papers.arxiv_2311_16084.strictMono_rtCutoff_optimalWinProb_four`: risk-tolerant cutoffs
  (Equation (3)), symmetry, log-concavity criterion, and unconditional `n ≤ 4` (Figure 1)
  equivalence.
- `Papers.arxiv_2311_16084.rtCutoff_first_lt_one_div`,
  `Papers.arxiv_2311_16084.one_sub_rtCutoff_last_lt_one_div`,
  `Papers.arxiv_2311_16084.winProb_lt_optimalWinProb_of_three`: boundary avoidance and dominance.
- `Papers.arxiv_2311_16084.winProb_two_cutoff`, `Papers.arxiv_2311_16084.sym3Strategy`,
  `Papers.arxiv_2311_16084.winProb_three_cutoff`, `Papers.arxiv_2311_16084.optimalWinProb_two`,
  `Papers.arxiv_2311_16084.optimalWinProb_three`: exact `n = 2` and `n = 3` formulas.

## Source correspondence

- `main.tex` (Section 4, lines 80–187).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 5).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2311_16084

/-! ### Branch Win Probability and Optimal Value Function (Equation (2)) -/

/-- Branch win probability `f_{n+1, k+1}(x)` (Equation (2)) in 0-based indexing. -/
def branchWinProb (n : ℕ) (p : ℕ → ℝ) (k : Fin (n + 1)) (x : ℝ) : ℝ :=
  (n.choose (k : ℕ) : ℝ) * p (k : ℕ) * p (n - (k : ℕ)) * x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ))

theorem branchWinProb_def (n : ℕ) (p : ℕ → ℝ) (k : Fin (n + 1)) (x : ℝ) :
    branchWinProb n p k x = (n.choose (k : ℕ) : ℝ) * p (k : ℕ) * p (n - (k : ℕ)) *
      x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) := by rfl

theorem branchWinProb_nonneg {n : ℕ} {p : ℕ → ℝ} (hp : ∀ j ≤ n, 0 ≤ p j)
    (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ branchWinProb n p k x := by
  rw [branchWinProb_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (hp _ (Nat.lt_succ_iff.1 k.isLt))) (hp _ (Nat.sub_le n k)))
    (pow_nonneg hx.1 _)) (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem branchWinProb_pos {n : ℕ} {p : ℕ → ℝ} (hp : ∀ j ≤ n, 0 < p j)
    (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < branchWinProb n p k x := by
  rw [branchWinProb_def]
  have hch : (0 : ℝ) < (n.choose (k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 k.isLt)
  exact mul_pos (mul_pos (mul_pos (mul_pos hch (hp _ (Nat.lt_succ_iff.1 k.isLt)))
    (hp _ (Nat.sub_le n k))) (pow_pos hx.1 _)) (pow_pos (sub_pos.mpr hx.2) _)

theorem continuous_branchWinProb (n : ℕ) (p : ℕ → ℝ) (k : Fin (n + 1)) :
    Continuous (branchWinProb n p k) := by
  rw [show branchWinProb n p k = fun x ↦ (n.choose (k : ℕ) : ℝ) * p (k : ℕ) * p (n - (k : ℕ)) *
      x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) by funext x; rw [branchWinProb_def]]
  fun_prop

/-- Pointwise maximum over slots `k : Fin (n + 1)` of `branchWinProb n p k x`. -/
def maxBranchWinProb (n : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ branchWinProb n p k x)

theorem maxBranchWinProb_def (n : ℕ) (p : ℕ → ℝ) (x : ℝ) :
    maxBranchWinProb n p x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ branchWinProb n p k x) := by rfl

theorem continuous_maxBranchWinProb (n : ℕ) (p : ℕ → ℝ) : Continuous (maxBranchWinProb n p) := by
  rw [show maxBranchWinProb n p = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (n + 1) ↦ branchWinProb n p k) by
    funext x; rw [maxBranchWinProb_def, Finset.sup'_apply]]
  exact Continuous.finset_sup' Finset.univ_nonempty fun k _ ↦ continuous_branchWinProb n p k

theorem branchWinProb_le_maxBranchWinProb (n : ℕ) (p : ℕ → ℝ) (k : Fin (n + 1)) (x : ℝ) :
    branchWinProb n p k x ≤ maxBranchWinProb n p x :=
  Finset.le_sup' (fun k : Fin (n + 1) ↦ branchWinProb n p k x) (Finset.mem_univ k)

theorem maxBranchWinProb_nonneg {n : ℕ} {p : ℕ → ℝ} (hp : ∀ j ≤ n, 0 ≤ p j)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ maxBranchWinProb n p x :=
  (branchWinProb_nonneg hp 0 hx).trans (branchWinProb_le_maxBranchWinProb n p 0 x)

/-- Optimal win probability `p_n` of the `n`-number blind sequencing game (Equation (2)). -/
def optimalWinProb : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ∫ x in (0 : ℝ)..1, Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
      (n.choose (k : ℕ) : ℝ) * optimalWinProb (k : ℕ) * optimalWinProb (n - (k : ℕ)) *
        x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ))
decreasing_by all_goals first | exact Fin.isLt _ | exact Nat.lt_succ_of_le (Nat.sub_le n _)

@[simp] theorem optimalWinProb_zero : optimalWinProb 0 = 1 := by rw [optimalWinProb]

theorem optimalWinProb_succ (n : ℕ) :
    optimalWinProb (n + 1) = ∫ x in (0 : ℝ)..1, maxBranchWinProb n optimalWinProb x := by
  rw [optimalWinProb]; simp only [maxBranchWinProb_def, branchWinProb_def]

@[simp] theorem optimalWinProb_one : optimalWinProb 1 = 1 := by
  rw [optimalWinProb_succ]
  have hfn : (fun x ↦ maxBranchWinProb 0 optimalWinProb x) = fun _ : ℝ ↦ 1 := by
    funext x; refine le_antisymm ?_ ((by simp [branchWinProb_def] :
      branchWinProb 0 optimalWinProb 0 x = 1).symm.trans_le
      (branchWinProb_le_maxBranchWinProb 0 optimalWinProb 0 x))
    rw [maxBranchWinProb_def, Finset.sup'_le_iff]; intro k _; rw [Fin.eq_zero k, branchWinProb_def]
    simp
  rw [hfn, intervalIntegral.integral_const]; norm_num

private lemma integral_lt_of_le_on_Icc_of_lt_on_Ioo {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x)
    (hlt : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ x ∈ Ioo a b, f x < g x) :
    ∫ x in (0 : ℝ)..1, f x < ∫ x in (0 : ℝ)..1, g x := by
  obtain ⟨a, b, ha, hab, hb, hfg⟩ := hlt
  have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] (fun x ↦ g x - f x) := by
    rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      sub_nonneg.mpr (hle x (Ioc_subset_Icc_self hx))
  have hpos : 0 < ∫ x in (0 : ℝ)..1, (g x - f x) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn (hg.sub hf)]
    refine ⟨zero_lt_one, ?_⟩
    have hvol : (0 : ℝ≥0∞) < volume (Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono fun x hx ↦
      ⟨sub_ne_zero.mpr (hfg x hx).ne', ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩⟩)
  rw [intervalIntegral.integral_sub hg hf] at hpos; linarith

private lemma integral_lt_of_le_on_Icc_of_continuous_lt {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hlt : f x₀ < g x₀) :
    ∫ x in (0 : ℝ)..1, f x < ∫ x in (0 : ℝ)..1, g x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hf hg) x₀ hlt
  let δ : ℝ := min ε (min x₀ (1 - x₀))
  have hδ : 0 < δ := lt_min hε (lt_min hx₀.1 (sub_pos.mpr hx₀.2))
  refine integral_lt_of_le_on_Icc_of_lt_on_Ioo (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) hle ⟨x₀ - δ, x₀ + δ,
      by linarith [min_le_right ε (min x₀ (1 - x₀)), min_le_left x₀ (1 - x₀)], by linarith,
      by linarith [min_le_right ε (min x₀ (1 - x₀)), min_le_right x₀ (1 - x₀)], fun x hx ↦ ?_⟩
  refine hball (Metric.mem_ball.2 ?_); rw [Real.dist_eq, abs_lt]
  have := min_le_left ε (min x₀ (1 - x₀)); exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem optimalWinProb_pos (n : ℕ) : 0 < optimalWinProb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [optimalWinProb_succ]
      simpa using integral_lt_of_le_on_Icc_of_continuous_lt continuous_const
        (continuous_maxBranchWinProb m optimalWinProb)
        (fun x hx ↦ maxBranchWinProb_nonneg (fun j hj ↦ (ih j (Nat.lt_succ_of_le hj)).le) hx)
        (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
        ((branchWinProb_pos (fun j hj ↦ ih j (Nat.lt_succ_of_le hj)) 0
          (by norm_num)).trans_le (branchWinProb_le_maxBranchWinProb m optimalWinProb 0 (1 / 2)))

theorem optimalWinProb_nonneg (n : ℕ) : 0 ≤ optimalWinProb n := (optimalWinProb_pos n).le

theorem optimalWinProb_le_one (n : ℕ) : optimalWinProb n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [optimalWinProb_succ]
      refine (intervalIntegral.integral_mono_on zero_le_one
        ((continuous_maxBranchWinProb m optimalWinProb).intervalIntegrable 0 1)
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 1)
        fun x hx ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num)
      rw [maxBranchWinProb_def, Finset.sup'_le_iff]; intro k _
      have hprod : optimalWinProb (k : ℕ) * optimalWinProb (m - (k : ℕ)) ≤ 1 :=
        (mul_le_of_le_one_right (optimalWinProb_nonneg _)
          (ih _ (Nat.lt_succ_of_le (Nat.sub_le m k)))).trans (ih _ k.isLt)
      have hpow := mul_nonneg (mul_nonneg (Nat.cast_nonneg (m.choose (k : ℕ)))
        (pow_nonneg hx.1 (k : ℕ))) (pow_nonneg (sub_nonneg.mpr hx.2) (m - (k : ℕ)))
      have h1 : branchWinProb m optimalWinProb k x ≤
          (m.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) := by
        rw [branchWinProb_def, show (m.choose (k : ℕ) : ℝ) * optimalWinProb (k : ℕ) *
            optimalWinProb (m - (k : ℕ)) * x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) =
          (m.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) *
            (optimalWinProb (k : ℕ) * optimalWinProb (m - (k : ℕ))) by ring]
        exact (mul_le_mul_of_nonneg_left hprod hpow).trans_eq (mul_one _)
      have h2 : (m.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) ≤
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) :=
        Finset.single_le_sum (f := fun j ↦ (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j))
          (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
            (pow_nonneg (sub_nonneg.mpr hx.2) _)) (Finset.mem_range.2 k.isLt)
      have hsum := (add_pow x (1 - x) m).symm
      rw [add_sub_cancel, one_pow] at hsum
      exact h1.trans (h2.trans_eq ((Finset.sum_congr rfl fun j _ ↦ by ring :
        (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)) =
          ∑ j ∈ Finset.range (m + 1), x ^ j * (1 - x) ^ (m - j) * (m.choose j : ℝ)).trans hsum))

private lemma branchWinProb_succ_zero_le {m : ℕ} {p : ℕ → ℝ} (hp0 : 0 ≤ p 0)
    (hp_anti : p (m + 1) ≤ p m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    branchWinProb (m + 1) p 0 x ≤ (1 - x) * branchWinProb m p 0 x := by
  rw [branchWinProb_def, branchWinProb_def]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.sub_zero, pow_zero, Nat.cast_one, one_mul,
    mul_one, pow_succ]
  have h1 := mul_le_mul_of_nonneg_left hp_anti (mul_nonneg (sub_nonneg.mpr hx.2)
    (mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hx.2) m)))
  linarith only [h1]

private lemma branchWinProb_succ_last_le {m : ℕ} {p : ℕ → ℝ} (hp0 : 0 ≤ p 0)
    (hp_anti : p (m + 1) ≤ p m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    branchWinProb (m + 1) p (Fin.last (m + 1)) x ≤ x * branchWinProb m p (Fin.last m) x := by
  rw [branchWinProb_def, branchWinProb_def]
  simp only [Fin.val_last, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
    mul_one, pow_succ]
  have h1 := mul_le_mul_of_nonneg_left hp_anti
    (mul_nonneg hx.1 (mul_nonneg hp0 (pow_nonneg hx.1 m)))
  linarith only [h1]

private lemma branchWinProb_succ_mid_le {m : ℕ} {p : ℕ → ℝ}
    (hp_nn : ∀ j ≤ m + 1, 0 ≤ p j) (hp_anti : ∀ j ≤ m, p (j + 1) ≤ p j)
    {j : ℕ} (hjm : j < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    branchWinProb (m + 1) p ⟨j + 1, by omega⟩ x ≤
      x * branchWinProb m p ⟨j, by omega⟩ x +
        (1 - x) * branchWinProb m p ⟨j + 1, by omega⟩ x := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  rw [branchWinProb_def, branchWinProb_def, branchWinProb_def]
  have hch : ((m + 1).choose (j + 1) : ℝ) = (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ m j
  have hsub1 : m + 1 - (j + 1) = m - j := by omega
  have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
  change ((m + 1).choose (j + 1) : ℝ) * p (j + 1) * p (m + 1 - (j + 1)) * x ^ (j + 1) *
      (1 - x) ^ (m + 1 - (j + 1)) ≤
    x * ((m.choose j : ℝ) * p j * p (m - j) * x ^ j * (1 - x) ^ (m - j)) +
      (1 - x) * ((m.choose (j + 1) : ℝ) * p (j + 1) * p (m - (j + 1)) * x ^ (j + 1) *
        (1 - x) ^ (m - (j + 1)))
  rw [hch, hsub1]
  have hL := mul_le_mul_of_nonneg_left (hp_anti j (by omega))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1 (Nat.cast_nonneg (m.choose j)))
      (hp_nn (m - j) (by omega))) (pow_nonneg hx.1 j)) (pow_nonneg h1x (m - j)))
  have hR := mul_le_mul_of_nonneg_left (hsub2 ▸ hp_anti (m - (j + 1)) (by omega))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1x (Nat.cast_nonneg (m.choose (j + 1))))
      (hp_nn (j + 1) (by omega))) (pow_nonneg hx.1 (j + 1))) (pow_nonneg h1x (m - (j + 1))))
  have hxpow : x ^ (j + 1) = x ^ j * x := pow_succ x j
  have h1xpow : (1 - x) ^ (m - j) = (1 - x) ^ (m - (j + 1)) * (1 - x) := by rw [hsub2, pow_succ]
  rw [hxpow] at hR
  rw [h1xpow] at hL
  rw [hxpow, h1xpow]
  linarith only [hL, hR]

private lemma branchWinProb_succ_le_maxBranchWinProb {m : ℕ} {p : ℕ → ℝ}
    (hp_nn : ∀ j ≤ m + 1, 0 ≤ p j) (hp_anti : ∀ j ≤ m, p (j + 1) ≤ p j)
    (k : Fin (m + 2)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    branchWinProb (m + 1) p k x ≤ maxBranchWinProb m p x := by
  have hM := maxBranchWinProb_nonneg (n := m) (fun j hj ↦ hp_nn j (by omega)) hx
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  by_cases hk0 : (k : ℕ) = 0
  · rw [show k = 0 from Fin.ext hk0]
    exact (branchWinProb_succ_zero_le (hp_nn 0 (by omega)) (hp_anti m le_rfl) hx).trans
      ((mul_le_mul_of_nonneg_left (branchWinProb_le_maxBranchWinProb m p 0 x) h1x).trans
        (mul_le_of_le_one_left hM (by linarith [hx.1])))
  · by_cases hkm : (k : ℕ) = m + 1
    · rw [show k = Fin.last (m + 1) from Fin.ext hkm]
      exact (branchWinProb_succ_last_le (hp_nn 0 (by omega)) (hp_anti m le_rfl) hx).trans
        ((mul_le_mul_of_nonneg_left (branchWinProb_le_maxBranchWinProb m p (Fin.last m) x)
          hx.1).trans (mul_le_of_le_one_left hM hx.2))
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 ∧ j < m := ⟨(k : ℕ) - 1, by omega, by omega⟩
      rw [show k = ⟨j + 1, by omega⟩ from Fin.ext hj.1]
      have hL := mul_le_mul_of_nonneg_left
        (branchWinProb_le_maxBranchWinProb m p ⟨j, by omega⟩ x) hx.1
      have hR := mul_le_mul_of_nonneg_left
        (branchWinProb_le_maxBranchWinProb m p ⟨j + 1, by omega⟩ x) h1x
      exact (branchWinProb_succ_mid_le hp_nn hp_anti hj.2 hx).trans (by linarith)

theorem optimalWinProb_antitone : Antitone optimalWinProb := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · rw [optimalWinProb_succ, optimalWinProb_succ]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_maxBranchWinProb (m + 1) optimalWinProb).intervalIntegrable 0 1)
        ((continuous_maxBranchWinProb m optimalWinProb).intervalIntegrable 0 1) fun x hx ↦ ?_
      rw [maxBranchWinProb_def, Finset.sup'_le_iff]
      exact fun k _ ↦ branchWinProb_succ_le_maxBranchWinProb (fun j _ ↦ optimalWinProb_nonneg j)
        (fun j hj ↦ ih j (Nat.lt_succ_of_le hj)) k hx

/-! ### Bellman Optimality and Realizability by a Cutoff Strategy -/

private lemma winProb_succ_eq_integral_branch (m : ℕ) (σ : BlindStrategy) :
    winProb (m + 1) σ =
      ∫ x in (0 : ℝ)..1, branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x := by
  rw [winProb_eq_integral]; congr 1; funext x; rw [branchWinProb_def]; ring

private lemma branchWinProb_slot_le_of_le {m : ℕ} (σ : BlindStrategy) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hkL : winProb (σ.slot m x : ℕ) σ ≤ optimalWinProb (σ.slot m x : ℕ))
    (hkR : winProb (m - (σ.slot m x : ℕ)) σ ≤ optimalWinProb (m - (σ.slot m x : ℕ))) :
    branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x ≤
      branchWinProb m optimalWinProb (σ.slot m x) x := by
  rw [branchWinProb_def, branchWinProb_def]
  have hpow := mul_nonneg (Nat.cast_nonneg (m.choose (σ.slot m x : ℕ)))
    (mul_nonneg (pow_nonneg hx.1 (σ.slot m x : ℕ))
      (pow_nonneg (sub_nonneg.mpr hx.2) (m - (σ.slot m x : ℕ))))
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul hkL hkR (winProb_nonneg _ _) (optimalWinProb_nonneg _)) hpow]

private lemma branchWinProb_slot_le_two_pow {m : ℕ} (σ : BlindStrategy) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x ≤
      (2 ^ m : ℝ) * (x ^ (σ.slot m x : ℕ) * (1 - x) ^ (m - (σ.slot m x : ℕ))) := by
  rw [branchWinProb_def]
  have hch : (m.choose (σ.slot m x : ℕ) : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (σ.slot m x).isLt)).trans_eq (Nat.sum_range_choose m)
  have hwin : winProb (σ.slot m x : ℕ) σ * winProb (m - (σ.slot m x : ℕ)) σ ≤ 1 :=
    (mul_le_of_le_one_right (winProb_nonneg _ _) (winProb_le_one _ _)).trans (winProb_le_one _ _)
  have hxy := mul_nonneg (pow_nonneg hx.1 (σ.slot m x : ℕ))
    (pow_nonneg (sub_nonneg.mpr hx.2) (m - (σ.slot m x : ℕ)))
  have h1 := (mul_le_mul_of_nonneg_left hwin
    (mul_nonneg (Nat.cast_nonneg (m.choose (σ.slot m x : ℕ))) hxy)).trans_eq (mul_one _)
  linarith only [h1, mul_le_mul_of_nonneg_right hch hxy]

private lemma intervalIntegrable_branchWinProb_slot (m : ℕ) (σ : BlindStrategy) :
    IntervalIntegrable
      (fun x ↦ branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x) volume 0 1 := by
  have hm : Measurable (fun x ↦ branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x) := by
    rw [show (fun x ↦ branchWinProb m (fun j ↦ winProb j σ) (σ.slot m x) x) =
        fun x ↦ ∑ k : Fin (m + 1), if σ.slot m x = k then
          branchWinProb m (fun j ↦ winProb j σ) k x else 0 by funext x; simp]
    exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      ((measurableSet_singleton k).preimage (σ.measurable_slot m))
      (continuous_branchWinProb m _ k).measurable measurable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := (2 ^ m : ℝ)) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  rw [Real.norm_of_nonneg (branchWinProb_nonneg (fun j _ ↦ winProb_nonneg j σ) _ hx01)]
  have h12 : x ^ (σ.slot m x : ℕ) * (1 - x) ^ (m - (σ.slot m x : ℕ)) ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg hx01.1 _)
      (pow_le_one₀ (sub_nonneg.mpr hx01.2) (by linarith [hx01.1]))).trans
      (pow_le_one₀ hx01.1 hx01.2)
  exact (branchWinProb_slot_le_two_pow σ hx01).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 2 ^ m))

/-- Bellman optimality: no measurable `BlindStrategy` exceeds `optimalWinProb n`. -/
theorem winProb_le_optimalWinProb (n : ℕ) (σ : BlindStrategy) :
    winProb n σ ≤ optimalWinProb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [winProb_succ_eq_integral_branch, optimalWinProb_succ]
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_branchWinProb_slot m σ)
        ((continuous_maxBranchWinProb m optimalWinProb).intervalIntegrable 0 1) fun x hx ↦ ?_
      exact (branchWinProb_slot_le_of_le σ hx (ih _ (σ.slot m x).isLt)
        (ih _ (Nat.lt_succ_of_le (Nat.sub_le m (σ.slot m x : ℕ))))).trans
        (branchWinProb_le_maxBranchWinProb m optimalWinProb (σ.slot m x) x)

/-- Largest slot `k : Fin (n + 1)` attaining `maxBranchWinProb n optimalWinProb x`. -/
def optimalSlot (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun k : Fin (n + 1) ↦
    branchWinProb n optimalWinProb k x = maxBranchWinProb n optimalWinProb x).max'
    (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦ branchWinProb n optimalWinProb k x)
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, by rw [maxBranchWinProb_def, ← hk]⟩⟩)

theorem branchWinProb_optimalSlot (n : ℕ) (x : ℝ) :
    branchWinProb n optimalWinProb (optimalSlot n x) x = maxBranchWinProb n optimalWinProb x := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k : Fin (n + 1) ↦
    branchWinProb n optimalWinProb k x = maxBranchWinProb n optimalWinProb x
  change branchWinProb n optimalWinProb (S.max' _) x = _
  exact (Finset.mem_filter.1 (Finset.max'_mem S _)).2

theorem le_optimalSlot_of_eq (n : ℕ) (x : ℝ) {k : Fin (n + 1)}
    (hk : branchWinProb n optimalWinProb k x = maxBranchWinProb n optimalWinProb x) :
    k ≤ optimalSlot n x := by
  classical
  dsimp only [optimalSlot]; exact Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)

theorem monotoneOn_optimalSlot (n : ℕ) : MonotoneOn (optimalSlot n) (Ioo (0 : ℝ) 1) := by
  intro x₁ hx₁ x₂ hx₂ hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have hij : optimalSlot n x₂ < optimalSlot n x₁ := lt_of_not_ge hgt
    set i : Fin (n + 1) := optimalSlot n x₂; set j : Fin (n + 1) := optimalSlot n x₁
    have hmax1 := (branchWinProb_le_maxBranchWinProb n optimalWinProb i x₁).trans_eq
      (branchWinProb_optimalSlot n x₁).symm
    have hmax2 := (branchWinProb_le_maxBranchWinProb n optimalWinProb j x₂).trans_eq
      (branchWinProb_optimalSlot n x₂).symm
    have hle_prod := mul_le_mul hmax1 hmax2
      (branchWinProb_nonneg (fun _ _ ↦ optimalWinProb_nonneg _) j (Ioo_subset_Icc_self hx₂))
      (branchWinProb_nonneg (fun _ _ ↦ optimalWinProb_nonneg _) j (Ioo_subset_Icc_self hx₁))
    have hi_le : (i : ℕ) ≤ (j : ℕ) := hij.le
    have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    let base : ℝ :=
      ((n.choose (i : ℕ) : ℝ) * optimalWinProb (i : ℕ) * optimalWinProb (n - (i : ℕ))) *
      ((n.choose (j : ℕ) : ℝ) * optimalWinProb (j : ℕ) * optimalWinProb (n - (j : ℕ))) *
      (x₁ ^ (i : ℕ) * (1 - x₁) ^ (n - (j : ℕ)) * x₂ ^ (i : ℕ) * (1 - x₂) ^ (n - (j : ℕ)))
    have hbase : 0 < base :=
      mul_pos (mul_pos (mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (hi_le.trans hj_le))
        (optimalWinProb_pos _)) (optimalWinProb_pos _)) (mul_pos (mul_pos
        (by exact_mod_cast Nat.choose_pos hj_le) (optimalWinProb_pos _)) (optimalWinProb_pos _)))
        (mul_pos (mul_pos (mul_pos (pow_pos hx₁.1 _) (pow_pos (sub_pos.mpr hx₁.2) _))
          (pow_pos hx₂.1 _)) (pow_pos (sub_pos.mpr hx₂.2) _))
    have hL : branchWinProb n optimalWinProb j x₁ * branchWinProb n optimalWinProb i x₂ =
        base * (x₁ * (1 - x₂)) ^ ((j : ℕ) - (i : ℕ)) := by
      rw [branchWinProb_def, branchWinProb_def, show x₁ ^ (j : ℕ) =
          x₁ ^ (i : ℕ) * x₁ ^ ((j : ℕ) - (i : ℕ)) by rw [← pow_add, Nat.add_sub_cancel' hi_le],
        show (1 - x₂) ^ (n - (i : ℕ)) = (1 - x₂) ^ (n - (j : ℕ)) * (1 - x₂) ^ ((j : ℕ) - (i : ℕ))
          by rw [← pow_add, show n - (j : ℕ) + ((j : ℕ) - (i : ℕ)) = n - (i : ℕ) by omega],
        mul_pow]
      dsimp only [base]; ring
    have hR : branchWinProb n optimalWinProb i x₁ * branchWinProb n optimalWinProb j x₂ =
        base * (x₂ * (1 - x₁)) ^ ((j : ℕ) - (i : ℕ)) := by
      rw [branchWinProb_def, branchWinProb_def, show x₂ ^ (j : ℕ) =
          x₂ ^ (i : ℕ) * x₂ ^ ((j : ℕ) - (i : ℕ)) by rw [← pow_add, Nat.add_sub_cancel' hi_le],
        show (1 - x₁) ^ (n - (i : ℕ)) = (1 - x₁) ^ (n - (j : ℕ)) * (1 - x₁) ^ ((j : ℕ) - (i : ℕ))
          by rw [← pow_add, show n - (j : ℕ) + ((j : ℕ) - (i : ℕ)) = n - (i : ℕ) by omega],
        mul_pow]
      dsimp only [base]; ring
    have hlt_pow : (x₁ * (1 - x₂)) ^ ((j : ℕ) - (i : ℕ)) <
        (x₂ * (1 - x₁)) ^ ((j : ℕ) - (i : ℕ)) :=
      pow_lt_pow_left₀ (by nlinarith [hx₁.1, hx₂.2, hlt])
        (mul_nonneg hx₁.1.le (sub_nonneg.mpr hx₂.2.le)) (by omega)
    have hlt_prod := mul_lt_mul_of_pos_left hlt_pow hbase
    linarith [hL, hR]

/-- Optimal cutoff nodes at length `m + 1`, extracted from `optimalSlot m`. -/
def optimalCutoff (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if (k : ℕ) = 0 then 0 else if (k : ℕ) = m + 1 then 1
  else sSup ({x ∈ Ioo (0 : ℝ) 1 | (optimalSlot m x : ℕ) < (k : ℕ)} ∪ {0})

private lemma optimalCutoff_mem_Icc (m : ℕ) (k : Fin (m + 2)) :
    optimalCutoff m k ∈ Icc (0 : ℝ) 1 := by
  dsimp only [optimalCutoff]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hbdd : BddAbove ({x ∈ Ioo (0 : ℝ) 1 | (optimalSlot m x : ℕ) < (k : ℕ)} ∪ {(0 : ℝ)}) :=
      ⟨1, by rintro x (⟨hx, _⟩ | rfl); exacts [hx.2.le, zero_le_one]⟩
    refine ⟨le_csSup hbdd (Or.inr rfl), csSup_le ⟨0, Or.inr rfl⟩ ?_⟩
    rintro x (⟨hx, _⟩ | rfl); exacts [hx.2.le, zero_le_one]

theorem isIntervalSubdivision_optimalCutoff (m : ℕ) :
    Order.IsIntervalSubdivision (optimalCutoff m) 0 1 := by
  rw [Order.isIntervalSubdivision_iff]
  refine ⟨fun k₁ k₂ hk ↦ ?_, by simp [optimalCutoff], by simp [optimalCutoff]⟩
  by_cases h10 : (k₁ : ℕ) = 0
  · rw [show optimalCutoff m k₁ = 0 by simp [optimalCutoff, h10]]
    exact (optimalCutoff_mem_Icc m k₂).1
  · by_cases h2last : (k₂ : ℕ) = m + 1
    · rw [show optimalCutoff m k₂ = 1 by simp [optimalCutoff, h2last]]
      exact (optimalCutoff_mem_Icc m k₁).2
    · have hle_nat : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
      have h1last : (k₁ : ℕ) ≠ m + 1 := by omega
      have h20 : (k₂ : ℕ) ≠ 0 := by omega
      dsimp only [optimalCutoff]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h h10), ite_eq_right_iff.2 (fun h ↦ absurd h h1last),
        ite_eq_right_iff.2 (fun h ↦ absurd h h20), ite_eq_right_iff.2 (fun h ↦ absurd h h2last)]
      refine csSup_le_csSup ⟨1, by rintro x (⟨hx, _⟩ | rfl); exacts [hx.2.le, zero_le_one]⟩
        ⟨0, Or.inr rfl⟩ ?_
      rintro x (⟨hx, hlt⟩ | rfl); exacts [Or.inl ⟨hx, lt_of_lt_of_le hlt hle_nat⟩, Or.inr rfl]

/-- Optimal monotone cutoff strategy constructed from `optimalCutoff`. -/
def optimalCutoffStrategy : CutoffStrategy where
  cutoff := optimalCutoff
  isSubdivision := isIntervalSubdivision_optimalCutoff

@[simp] theorem optimalCutoffStrategy_cutoff (m : ℕ) :
    optimalCutoffStrategy.cutoff m = optimalCutoff m := by rfl

theorem cutoffSlot_optimalCutoff_eq (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx_ne : ∀ j : Fin (m + 2), x ≠ optimalCutoff m j) :
    cutoffSlot m (optimalCutoff m) x = optimalSlot m x := by
  have hsub := isIntervalSubdivision_optimalCutoff m
  obtain ⟨k, hkx, _⟩ := hsub.existsUnique_mem_Ioc ⟨hx.1, hx.2.le⟩
  have hkx_oo : x ∈ Ioo (optimalCutoff m k.castSucc) (optimalCutoff m k.succ) :=
    ⟨hkx.1, lt_of_le_of_ne hkx.2 (hx_ne k.succ)⟩
  rw [cutoffSlot_eq_of_mem_Ioo hsub.monotone hkx_oo]
  set s := optimalSlot m x; apply Fin.ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hks | hsk
  · have hks_nl : (k.succ : ℕ) ≠ m + 1 := by
      have : (s : ℕ) ≤ m := Nat.lt_succ_iff.1 s.isLt; simp; omega
    have heq : optimalCutoff m k.succ =
        sSup ({y ∈ Ioo (0 : ℝ) 1 | (optimalSlot m y : ℕ) < (k.succ : ℕ)} ∪ {(0 : ℝ)}) := by
      dsimp only [optimalCutoff]
      rw [ite_eq_right_iff.2 (by simp), ite_eq_right_iff.2 (fun h ↦ absurd h hks_nl)]
    have hbdd : BddAbove
        ({y ∈ Ioo (0 : ℝ) 1 | (optimalSlot m y : ℕ) < (k.succ : ℕ)} ∪ {(0 : ℝ)}) :=
      ⟨1, by rintro y (⟨hy, _⟩ | rfl); exacts [hy.2.le, zero_le_one]⟩
    obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hbdd ⟨0, Or.inr rfl⟩).1 (heq ▸ hkx_oo.2)
    rcases hy with ⟨hy_oo, hys⟩ | rfl
    · have := monotoneOn_optimalSlot m hx hy_oo hxy.le; simp only [Fin.val_succ] at hys; omega
    · linarith [hx.1]
  · have hk_pos : (k.castSucc : ℕ) ≠ 0 := by
      rw [Fin.val_castSucc]; exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hsk)
    have hk_nl : (k.castSucc : ℕ) ≠ m + 1 := by rw [Fin.val_castSucc]; exact Nat.ne_of_lt k.isLt
    have heq : optimalCutoff m k.castSucc =
        sSup ({y ∈ Ioo (0 : ℝ) 1 | (optimalSlot m y : ℕ) < (k.castSucc : ℕ)} ∪ {(0 : ℝ)}) := by
      dsimp only [optimalCutoff]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk_pos),
        ite_eq_right_iff.2 (fun h ↦ absurd h hk_nl)]
    have hle := le_csSup (⟨1, by rintro y (⟨hy, _⟩ | rfl); exacts [hy.2.le, zero_le_one]⟩ :
      BddAbove ({y ∈ Ioo (0 : ℝ) 1 | (optimalSlot m y : ℕ) < (k.castSucc : ℕ)} ∪ {(0 : ℝ)}))
      (Or.inl ⟨hx, by simpa using hsk⟩)
    rw [← heq] at hle; linarith [hkx_oo.1]

/-- Realizability: `optimalCutoffStrategy` achieves `optimalWinProb n` for every `n`. -/
theorem winProb_optimalCutoffStrategy (n : ℕ) :
    winProb n optimalCutoffStrategy.toBlindStrategy = optimalWinProb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · let σ := optimalCutoffStrategy.toBlindStrategy
      rw [winProb_succ_eq_integral_branch, optimalWinProb_succ]
      refine intervalIntegral.integral_congr_ae ?_
      have hbad : Set.Finite (insert (1 : ℝ) (Set.range (optimalCutoff m))) :=
        (Set.finite_range _).insert 1
      have hae_bad : ∀ᵐ x ∂volume, x ∉ insert (1 : ℝ) (Set.range (optimalCutoff m)) := by
        rw [ae_iff]; convert hbad.measure_zero volume using 2; ext x; simp; tauto
      filter_upwards [hae_bad] with x hx_bad hx_uIoc
      rw [uIoc_of_le zero_le_one] at hx_uIoc
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨hx_uIoc.1, lt_of_le_of_ne hx_uIoc.2 fun h ↦ hx_bad (Or.inl h)⟩
      have hslot : σ.slot m x = optimalSlot m x := by
        simpa [σ, optimalCutoffStrategy] using cutoffSlot_optimalCutoff_eq m hx_oo
          fun j hj ↦ hx_bad (Or.inr ⟨j, hj.symm⟩)
      rw [hslot, branchWinProb_def, ih _ (optimalSlot m x).isLt,
        ih _ (Nat.lt_succ_of_le (Nat.sub_le m _)), ← branchWinProb_def, branchWinProb_optimalSlot]

/-! ### Risk-Tolerant Cutoff Formula (Equation (3)) and Equivalence Theorem -/

/-- Risk-tolerant cutoff boundary `α_{n+1, k+1}` (Equation (3)) in 0-based indexing. -/
def rtCutoff (p : ℕ → ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  1 / (1 + (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) / (p (k : ℕ) * p (n - (k : ℕ))) *
    (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1))

theorem rtCutoff_def (p : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    rtCutoff p n k = 1 / (1 + (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) /
      (p (k : ℕ) * p (n - (k : ℕ))) * (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1)) := by rfl

private lemma rtCutoff_ratio_pos {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j) (k : Fin n) :
    0 < (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) / (p (k : ℕ) * p (n - (k : ℕ))) *
      (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1) := by
  have hk1 : (k : ℕ) + 1 ≤ n := k.isLt
  have h5 : 0 < ((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]; exact_mod_cast show (k : ℕ) + 1 < n + 1 by omega
  exact mul_pos (div_pos (mul_pos (hp _ hk1) (hp _ (by omega)))
    (mul_pos (hp _ (by omega)) (hp _ (Nat.sub_le n k)))) h5

theorem rtCutoff_mem_Ioo {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j) (k : Fin n) :
    rtCutoff p n k ∈ Ioo (0 : ℝ) 1 := by
  rw [rtCutoff_def]; have hr := rtCutoff_ratio_pos hp k
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma branchWinProb_succ_sub_castSucc {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (k : Fin n) (x : ℝ) :
    branchWinProb n p k.succ x - branchWinProb n p k.castSucc x =
      (n.choose (k : ℕ) : ℝ) * p (k : ℕ) * p (n - (k : ℕ)) *
        x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ) - 1) *
        (1 + (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) / (p (k : ℕ) * p (n - (k : ℕ))) *
          (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1)) * (x - rtCutoff p n k) := by
  set k₀ : ℕ := (k : ℕ)
  set R : ℝ := (p (k₀ + 1) * p (n - k₀ - 1)) / (p k₀ * p (n - k₀)) *
    (((n + 1 : ℝ) / (k₀ + 1 : ℝ)) - 1)
  have hk_lt : k₀ < n := k.isLt; have hk1_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
  have hch : (n.choose (k₀ + 1) : ℝ) * ((k₀ : ℝ) + 1) = (n.choose k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k₀
  have hcoeff : (n.choose (k₀ + 1) : ℝ) * p (k₀ + 1) * p (n - k₀ - 1) =
      (n.choose k₀ : ℝ) * p k₀ * p (n - k₀) * R := by
    dsimp only [R]
    have hc : (n.choose (k₀ + 1) : ℝ) =
        (n.choose k₀ : ℝ) * (((n : ℝ) - (k₀ : ℝ)) / ((k₀ : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']; rw [← Nat.cast_sub hk_lt.le, hch]
    have hnk : ((n + 1 : ℝ) / (k₀ + 1 : ℝ) - 1) = ((n : ℝ) - (k₀ : ℝ)) / ((k₀ : ℝ) + 1) := by
      field_simp [hk1_pos.ne']; ring
    rw [hc, hnk]
    field_simp [(hp k₀ (by omega)).ne', (hp (n - k₀) (Nat.sub_le n k₀)).ne', hk1_pos.ne']
  have hpow1x : (1 - x) ^ (n - k₀) = (1 - x) ^ (n - k₀ - 1) * (1 - x) := by
    conv_lhs => rw [show n - k₀ = (n - k₀ - 1) + 1 by omega, pow_succ]
  rw [branchWinProb_def, branchWinProb_def, Fin.val_succ, Fin.val_castSucc,
    show n - (k₀ + 1) = n - k₀ - 1 by omega, hcoeff, pow_succ x k₀, hpow1x, rtCutoff_def]
  have hR1 : (1 + R) ≠ 0 := by linarith [rtCutoff_ratio_pos hp k]
  change (n.choose k₀ : ℝ) * p k₀ * p (n - k₀) * R * (x ^ k₀ * x) * (1 - x) ^ (n - k₀ - 1) -
      (n.choose k₀ : ℝ) * p k₀ * p (n - k₀) * x ^ k₀ * ((1 - x) ^ (n - k₀ - 1) * (1 - x)) =
    (n.choose k₀ : ℝ) * p k₀ * p (n - k₀) * x ^ k₀ * (1 - x) ^ (n - k₀ - 1) * (1 + R) *
      (x - 1 / (1 + R))
  field_simp [hR1]; ring

private lemma branchWinProb_factor_pos {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (k : Fin n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (n.choose (k : ℕ) : ℝ) * p (k : ℕ) * p (n - (k : ℕ)) *
      x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ) - 1) *
      (1 + (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) / (p (k : ℕ) * p (n - (k : ℕ))) *
        (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1)) :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos k.isLt.le)
    (hp _ k.isLt.le)) (hp _ (Nat.sub_le n k))) (pow_pos hx.1 _))
    (pow_pos (sub_pos.mpr hx.2) _)) (by linarith [rtCutoff_ratio_pos hp k])

theorem branchWinProb_eq_succ_at_rtCutoff {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (k : Fin n) :
    branchWinProb n p k.castSucc (rtCutoff p n k) = branchWinProb n p k.succ (rtCutoff p n k) := by
  have h := branchWinProb_succ_sub_castSucc hp k (rtCutoff p n k)
  rw [sub_self, mul_zero, sub_eq_zero] at h; exact h.symm

theorem branchWinProb_lt_succ_iff {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j) (k : Fin n)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    branchWinProb n p k.castSucc x < branchWinProb n p k.succ x ↔ rtCutoff p n k < x := by
  rw [← sub_pos, branchWinProb_succ_sub_castSucc hp k x,
    mul_pos_iff_of_pos_left (branchWinProb_factor_pos hp k hx), sub_pos]

theorem branchWinProb_succ_lt_iff {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j) (k : Fin n)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    branchWinProb n p k.succ x < branchWinProb n p k.castSucc x ↔ x < rtCutoff p n k := by
  have hf := branchWinProb_factor_pos hp k hx
  rw [← sub_neg, branchWinProb_succ_sub_castSucc hp k x]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hf (sub_neg.mpr h)⟩

theorem rtCutoff_symm {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j) (k : Fin n) :
    rtCutoff p n (Fin.rev k) = 1 - rtCutoff p n k := by
  have hr1 := rtCutoff_ratio_pos hp k; have hk_lt : (k : ℕ) < n := k.isLt
  have hrev : (Fin.rev k : ℕ) = n - (k : ℕ) - 1 := by simp [Fin.val_rev]; omega
  have hcast : (((Fin.rev k : ℕ) : ℝ) + 1) = (n : ℝ) - (k : ℝ) := by
    rw [hrev, ← Nat.cast_add_one, show n - (k : ℕ) - 1 + 1 = n - (k : ℕ) by omega,
      Nat.cast_sub hk_lt.le]
  let R : ℝ := (p ((k : ℕ) + 1) * p (n - (k : ℕ) - 1)) / (p (k : ℕ) * p (n - (k : ℕ))) *
    (((n + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) - 1)
  let R' : ℝ := (p (n - (k : ℕ)) * p (k : ℕ)) / (p (n - (k : ℕ) - 1) * p ((k : ℕ) + 1)) *
    (((n + 1 : ℝ) / ((n : ℝ) - (k : ℝ))) - 1)
  have hL : rtCutoff p n k = 1 / (1 + R) := by rw [rtCutoff_def]
  have hR : rtCutoff p n (Fin.rev k) = 1 / (1 + R') := by
    rw [rtCutoff_def, show (Fin.rev k : ℕ) + 1 = n - (k : ℕ) by omega,
      show n - (Fin.rev k : ℕ) - 1 = (k : ℕ) by omega,
      show n - (Fin.rev k : ℕ) = (k : ℕ) + 1 by omega, hcast, hrev]
  have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk_lt
    linarith
  have hprod : R * R' = 1 := by
    dsimp only [R, R']
    field_simp [(hp (k : ℕ) hk_lt.le).ne', (hp ((k : ℕ) + 1) hk_lt).ne',
      (hp (n - (k : ℕ) - 1) (by omega)).ne', (hp (n - (k : ℕ)) (Nat.sub_le n k)).ne',
      (by positivity : ((k : ℝ) + 1) ≠ 0), hnk]
    ring
  rw [hL, hR, eq_one_div_of_mul_eq_one_right hprod]
  field_simp [(show 0 < R from hr1).ne', (by linarith [show 0 < R from hr1] : 1 + R ≠ 0),
    (by linarith [show 0 < R from hr1] : R + 1 ≠ 0)]
  ring

theorem optimalWinProb_strict_step (m : ℕ) : optimalWinProb (m + 2) < optimalWinProb (m + 1) := by
  rw [optimalWinProb_succ, optimalWinProb_succ]
  have hle : ∀ x ∈ Icc (0 : ℝ) 1,
      maxBranchWinProb (m + 1) optimalWinProb x ≤ maxBranchWinProb m optimalWinProb x := by
    intro x hx; rw [maxBranchWinProb_def, Finset.sup'_le_iff]
    exact fun k _ ↦ branchWinProb_succ_le_maxBranchWinProb (fun j _ ↦ optimalWinProb_nonneg j)
      (fun j _ ↦ optimalWinProb_antitone (Nat.le_succ j)) k hx
  rcases m with _ | m
  · refine integral_lt_of_le_on_Icc_of_continuous_lt (continuous_maxBranchWinProb 1 optimalWinProb)
      (continuous_maxBranchWinProb 0 optimalWinProb) hle
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) ?_
    have h0 : maxBranchWinProb 0 optimalWinProb (1 / 2) = 1 := by
      refine le_antisymm ?_ ((by simp [branchWinProb_def] :
        branchWinProb 0 optimalWinProb 0 (1 / 2) = 1).symm.trans_le
        (branchWinProb_le_maxBranchWinProb 0 optimalWinProb 0 (1 / 2)))
      rw [maxBranchWinProb_def, Finset.sup'_le_iff]
      intro k _; rw [Fin.eq_zero k, branchWinProb_def]; simp
    have h1 : maxBranchWinProb 1 optimalWinProb (1 / 2) = 1 / 2 := by
      refine le_antisymm ?_ ((by simp [branchWinProb_def]; norm_num :
        branchWinProb 1 optimalWinProb 0 (1 / 2) = 1 / 2).symm.trans_le
        (branchWinProb_le_maxBranchWinProb 1 optimalWinProb 0 (1 / 2)))
      rw [maxBranchWinProb_def, Finset.sup'_le_iff]; intro k _
      fin_cases k <;> simp [branchWinProb_def]; norm_num
    linarith
  · let n : ℕ := m + 1
    let c₀ := Finset.univ.inf' Finset.univ_nonempty (rtCutoff optimalWinProb n)
    let x₀ : ℝ := c₀ / 2
    have hc₀_mem : c₀ ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (rtCutoff optimalWinProb n)
      change Finset.univ.inf' Finset.univ_nonempty (rtCutoff optimalWinProb n) ∈ Ioo (0 : ℝ) 1
      rw [hj]; exact rtCutoff_mem_Ioo (fun i _ ↦ optimalWinProb_pos i) j
    have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [x₀]; linarith [hc₀_mem.1], by dsimp [x₀]; linarith [hc₀_mem.2]⟩
    have hx₀_lt : ∀ j : Fin n, x₀ < rtCutoff optimalWinProb n j := fun j ↦ by
      have := Finset.inf'_le (rtCutoff optimalWinProb n) (Finset.mem_univ j)
      change c₀ / 2 < rtCutoff optimalWinProb n j; linarith [hc₀_mem.1]
    have hM_pos : 0 < maxBranchWinProb n optimalWinProb x₀ :=
      (branchWinProb_pos (fun i _ ↦ optimalWinProb_pos i) 0 hx₀_mem).trans_le
        (branchWinProb_le_maxBranchWinProb n optimalWinProb 0 x₀)
    refine integral_lt_of_le_on_Icc_of_continuous_lt
      (continuous_maxBranchWinProb (n + 1) optimalWinProb)
      (continuous_maxBranchWinProb n optimalWinProb) hle hx₀_mem ?_
    rw [maxBranchWinProb_def, Finset.sup'_lt_iff]; intro k _
    by_cases hk0 : (k : ℕ) = 0
    · rw [show k = 0 from Fin.ext hk0]
      have hbr := (branchWinProb_succ_zero_le (optimalWinProb_nonneg 0)
        (optimalWinProb_antitone (Nat.le_succ n)) (Ioo_subset_Icc_self hx₀_mem)).trans
        (mul_le_mul_of_nonneg_left (branchWinProb_le_maxBranchWinProb n optimalWinProb 0 x₀)
          (sub_nonneg.mpr hx₀_mem.2.le))
      exact hbr.trans_lt (by nlinarith [hx₀_mem.1, hM_pos])
    · by_cases hkm : (k : ℕ) = n + 1
      · rw [show k = Fin.last (n + 1) from Fin.ext hkm]
        have hbr := (branchWinProb_succ_last_le (optimalWinProb_nonneg 0)
          (optimalWinProb_antitone (Nat.le_succ n)) (Ioo_subset_Icc_self hx₀_mem)).trans
          (mul_le_mul_of_nonneg_left
            (branchWinProb_le_maxBranchWinProb n optimalWinProb (Fin.last n) x₀) hx₀_mem.1.le)
        exact hbr.trans_lt (by nlinarith [hx₀_mem.2, hM_pos])
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 ∧ j < n := ⟨(k : ℕ) - 1, by omega, by omega⟩
        rw [show k = ⟨j + 1, by omega⟩ from Fin.ext hj.1]
        have hmid := branchWinProb_succ_mid_le (fun i _ ↦ optimalWinProb_nonneg i)
          (fun i _ ↦ optimalWinProb_antitone (Nat.le_succ i)) hj.2 (Ioo_subset_Icc_self hx₀_mem)
        have hR_lt := ((branchWinProb_succ_lt_iff (fun i _ ↦ optimalWinProb_pos i)
          ⟨j, hj.2⟩ hx₀_mem).2 (hx₀_lt ⟨j, hj.2⟩)).trans_le
          (branchWinProb_le_maxBranchWinProb n optimalWinProb ⟨j, by omega⟩ x₀)
        rw [show (⟨j, hj.2⟩ : Fin n).succ = ⟨j + 1, by omega⟩ from Fin.ext rfl] at hR_lt
        have h1 := mul_le_mul_of_nonneg_left
          (branchWinProb_le_maxBranchWinProb n optimalWinProb ⟨j, by omega⟩ x₀) hx₀_mem.1.le
        have h2 := mul_lt_mul_of_pos_left hR_lt (sub_pos.mpr hx₀_mem.2)
        linarith

theorem strictMono_rtCutoff_of_logConcave {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (hlc : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n → p (j - 1) * p (j + 1) ≤ p j ^ 2) :
    StrictMono (rtCutoff p n) := by
  rcases n with _ | m
  · intro i; exact Fin.elim0 i
  · rw [Fin.strictMono_iff_lt_succ]; intro i; set k : ℕ := (i : ℕ); have hkm : k < m := i.isLt
    let R := fun t : ℕ ↦ (p (t + 1) * p (m + 1 - t - 1)) / (p t * p (m + 1 - t)) *
      (((m + 1 : ℕ) + 1 : ℝ) / (t + 1 : ℝ) - 1)
    have hR0 : 0 < R k := by simpa [R, k] using rtCutoff_ratio_pos hp i.castSucc
    have hR1 : 0 < R (k + 1) := by simpa [R, k] using rtCutoff_ratio_pos hp i.succ
    have hrt_lt : rtCutoff p (m + 1) i.castSucc < rtCutoff p (m + 1) i.succ ↔ R (k + 1) < R k := by
      rw [rtCutoff_def, rtCutoff_def]; simp only [Fin.val_castSucc, Fin.val_succ]
      change 1 / (1 + R k) < 1 / (1 + R (k + 1)) ↔ R (k + 1) < R k
      rw [one_div_lt_one_div (by linarith) (by linarith)]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hrt_lt]
    have hlc1 : p (k + 2) / p (k + 1) ≤ p (k + 1) / p k := by
      have h := hlc (k + 1) (by omega) (by omega); rw [Nat.add_sub_cancel] at h
      rw [div_le_div_iff₀ (hp _ (by omega)) (hp _ (by omega))]; linarith [sq (p (k + 1))]
    have hlc2 : p (m - k - 1) / p (m - k) ≤ p (m - k) / p (m + 1 - k) := by
      have h := hlc (m - k) (by omega) (by omega)
      rw [show m - k + 1 = m + 1 - k by omega] at h
      rw [div_le_div_iff₀ (hp _ (by omega)) (hp _ (by omega))]; linarith [sq (p (m - k))]
    have hfrac : (((m + 1 : ℕ) + 1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) - 1) <
        (((m + 1 : ℕ) + 1 : ℝ) / ((k : ℕ) + 1 : ℝ) - 1) := by
      push_cast; exact sub_lt_sub_right
        (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)) 1
    have hfr_pos1 : 0 < (((m + 1 : ℕ) + 1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) - 1) := by
      rw [sub_pos, one_lt_div (by positivity)]; exact_mod_cast show k + 1 + 1 < m + 1 + 1 by omega
    have hprod_le : (p (k + 2) * p (m - k - 1)) / (p (k + 1) * p (m - k)) ≤
        (p (k + 1) * p (m - k)) / (p k * p (m + 1 - k)) := by
      rw [← div_mul_div_comm (p (k + 2)) (p (k + 1)) (p (m - k - 1)) (p (m - k)),
        ← div_mul_div_comm (p (k + 1)) (p k) (p (m - k)) (p (m + 1 - k))]
      exact mul_le_mul hlc1 hlc2 (div_nonneg (hp _ (by omega)).le (hp _ (by omega)).le)
        (div_nonneg (hp _ (by omega)).le (hp _ (by omega)).le)
    have hprod_pos : 0 < (p (k + 1) * p (m - k)) / (p k * p (m + 1 - k)) :=
      div_pos (mul_pos (hp _ (by omega)) (hp _ (by omega)))
        (mul_pos (hp _ (by omega)) (hp _ (by omega)))
    dsimp only [R]
    rw [show k + 1 + 1 = k + 2 by omega, show m + 1 - (k + 1) - 1 = m - k - 1 by omega,
      show m + 1 - (k + 1) = m - k by omega, show m + 1 - k - 1 = m - k by omega]
    exact mul_lt_mul' hprod_le hfrac hfr_pos1.le hprod_pos

/-- Explicit subdivision nodes `[0, α_{n+1,1}, ..., α_{n+1,n}, 1]` induced by `rtCutoff`. -/
def rtNodes (p : ℕ → ℝ) (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if _ : (i : ℕ) = 0 then 0 else if _ : (i : ℕ) = n + 1 then 1
  else rtCutoff p n ⟨(i : ℕ) - 1, by omega⟩

theorem rtNodes_zero (p : ℕ → ℝ) (n : ℕ) : rtNodes p n 0 = 0 := by simp [rtNodes]

theorem rtNodes_last (p : ℕ → ℝ) (n : ℕ) : rtNodes p n (Fin.last (n + 1)) = 1 := by
  simp [rtNodes]

theorem rtNodes_castSucc_succ (p : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    rtNodes p n k.castSucc.succ = rtCutoff p n k := by
  dsimp only [rtNodes]; split_ifs with h0 hlast
  · exfalso; simp at h0
  · exfalso; simp at hlast; omega
  · exact congrArg (rtCutoff p n) (Fin.ext (by simp))

theorem isStrictIntervalSubdivision_rtNodes {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (hmono : StrictMono (rtCutoff p n)) :
    Order.IsStrictIntervalSubdivision (rtNodes p n) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨?_, rtNodes_zero p n, rtNodes_last p n⟩
  rw [Fin.strictMono_iff_lt_succ]; intro i
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi_pos
  · rw [show i.castSucc = 0 from Fin.ext hi0, rtNodes_zero]
    rcases n with _ | m
    · rw [show i.succ = Fin.last 1 from Fin.ext (by simp [Fin.eq_zero i]), rtNodes_last]; norm_num
    · rw [show i.succ = (0 : Fin (m + 1)).castSucc.succ from Fin.ext (by simp [hi0]),
        rtNodes_castSucc_succ]; exact (rtCutoff_mem_Ioo hp 0).1
  · by_cases hil : (i : ℕ) = n
    · rw [show i.succ = Fin.last (n + 1) from Fin.ext (by simp [hil]), rtNodes_last,
        show i.castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc.succ from Fin.ext (by simp; omega),
        rtNodes_castSucc_succ]; exact (rtCutoff_mem_Ioo hp ⟨n - 1, by omega⟩).2
    · rw [show i.castSucc = (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc.succ from
          Fin.ext (by simp; omega),
        show i.succ = (⟨(i : ℕ), by omega⟩ : Fin n).castSucc.succ from Fin.ext (by simp),
        rtNodes_castSucc_succ, rtNodes_castSucc_succ]
      exact hmono (Fin.lt_def.2 (by dsimp; omega))

private lemma chain_lt_of_step {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∀ (d a b : ℕ) (hb : b = a + d + 1) (hbn : b ≤ n),
      (∀ i : Fin n, a ≤ (i : ℕ) → (i : ℕ) + 1 ≤ b → f i.castSucc < f i.succ) →
      f ⟨a, by omega⟩ < f ⟨b, by omega⟩ := by
  intro d; induction d with
  | zero => intro a b hb hbn hstep; subst hb; exact hstep ⟨a, by omega⟩ le_rfl le_rfl
  | succ d ih =>
    intro a b hb hbn hstep
    have hlt1 := ih a (a + d + 1) rfl (by omega) fun i hi1 hi2 ↦ hstep i hi1 (by omega)
    have hlt2 := hstep ⟨a + d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    exact hlt1.trans (by
      rw [show (⟨a + d + 1, by omega⟩ : Fin (n + 1)) = (⟨a + d + 1, by omega⟩ : Fin n).castSucc
        from Fin.ext rfl, show (⟨b, by omega⟩ : Fin (n + 1)) =
        (⟨a + d + 1, by omega⟩ : Fin n).succ from Fin.ext (by dsimp; omega)]
      exact hlt2)

theorem branchWinProb_lt_of_mem_rtNodes_Ioo {p : ℕ → ℝ} {n : ℕ} (hp : ∀ j ≤ n, 0 < p j)
    (hmono : StrictMono (rtCutoff p n)) {k j : Fin (n + 1)} (hjk : j ≠ k) {x : ℝ}
    (hx : x ∈ Ioo (rtNodes p n k.castSucc) (rtNodes p n k.succ)) :
    branchWinProb n p j x < branchWinProb n p k x := by
  have hsub := (isStrictIntervalSubdivision_rtNodes hp hmono).isIntervalSubdivision
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hsub.mem_Icc k.castSucc).1.trans_lt hx.1, hx.2.trans_le (hsub.mem_Icc k.succ).2⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hcast : rtNodes p n k.castSucc = rtCutoff p n ⟨(k : ℕ) - 1, by omega⟩ := by
      rw [show k.castSucc = (⟨(k : ℕ) - 1, by omega⟩ : Fin n).castSucc.succ from
        Fin.ext (by simp; omega), rtNodes_castSucc_succ]
    refine chain_lt_of_step (fun t ↦ branchWinProb n p t x) ((k : ℕ) - (j : ℕ) - 1)
      (j : ℕ) (k : ℕ) (by omega) (Nat.lt_succ_iff.1 k.isLt) fun i _ hi2 ↦ ?_
    exact (branchWinProb_lt_succ_iff hp i hx_oo).2
      ((hmono.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))).trans_lt (hcast ▸ hx.1))
  · have hk_lt : (k : ℕ) < n := lt_of_lt_of_le hgt (Nat.lt_succ_iff.1 j.isLt)
    have hsucc : rtNodes p n k.succ = rtCutoff p n ⟨(k : ℕ), hk_lt⟩ := by
      rw [show k.succ = (⟨(k : ℕ), hk_lt⟩ : Fin n).castSucc.succ from Fin.ext (by simp),
        rtNodes_castSucc_succ]
    refine neg_lt_neg_iff.1 (chain_lt_of_step (fun t ↦ -branchWinProb n p t x)
      ((j : ℕ) - (k : ℕ) - 1) (k : ℕ) (j : ℕ) (by omega) (Nat.lt_succ_iff.1 j.isLt)
      fun i hi1 _ ↦ neg_lt_neg_iff.2 ((branchWinProb_succ_lt_iff hp i hx_oo).2
        ((hsucc ▸ hx.2).trans_le (hmono.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))))))

/-- Unconditional lower Equation (3) bound on `x` whenever `0 < optimalSlot n x`. -/
theorem optimalSlot_rtCutoff_lower {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hk : 0 < (optimalSlot n x : ℕ)) :
    rtCutoff optimalWinProb n ⟨(optimalSlot n x : ℕ) - 1, by omega⟩ ≤ x := by
  let j : Fin n := ⟨(optimalSlot n x : ℕ) - 1, by omega⟩
  have hjs : j.succ = optimalSlot n x := Fin.ext (by dsimp [j]; omega)
  by_contra hlt; rw [not_le] at hlt
  have hbr := (branchWinProb_succ_lt_iff (fun i _ ↦ optimalWinProb_pos i) j hx).2 hlt
  rw [hjs, branchWinProb_optimalSlot] at hbr
  exact absurd (branchWinProb_le_maxBranchWinProb n optimalWinProb j.castSucc x) (not_le_of_gt hbr)

/-- Unconditional upper Equation (3) bound on `x` whenever `optimalSlot n x < n`. -/
theorem optimalSlot_rtCutoff_upper {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hk : (optimalSlot n x : ℕ) < n) :
    x < rtCutoff optimalWinProb n ⟨(optimalSlot n x : ℕ), hk⟩ := by
  let j : Fin n := ⟨(optimalSlot n x : ℕ), hk⟩
  have hjc : j.castSucc = optimalSlot n x := Fin.ext rfl
  refine (branchWinProb_succ_lt_iff (fun i _ ↦ optimalWinProb_pos i) j hx).1 ?_
  by_contra hle; rw [not_lt] at hle
  have hmax : branchWinProb n optimalWinProb j.succ x = maxBranchWinProb n optimalWinProb x := by
    refine le_antisymm (branchWinProb_le_maxBranchWinProb n optimalWinProb j.succ x) ?_
    simpa only [hjc, branchWinProb_optimalSlot] using hle
  have hle_slot := le_optimalSlot_of_eq n x hmax
  have : (j.succ : ℕ) ≤ (optimalSlot n x : ℕ) := hle_slot
  dsimp [j] at this; omega

/-- Unconditional Equation (1) expansion of `optimalWinProb (n + 1)` over `optimalCutoff n`. -/
theorem optimalWinProb_eq_sum_optimalCutoff (n : ℕ) :
    optimalWinProb (n + 1) =
      ∑ k : Fin (n + 1),
        (n.choose (k : ℕ) : ℝ) * optimalWinProb (k : ℕ) * optimalWinProb (n - (k : ℕ)) *
          ∫ x in (optimalCutoff n k.castSucc)..(optimalCutoff n k.succ),
            x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) := by
  rw [← winProb_optimalCutoffStrategy (n + 1), winProb_cutoff_eq_sum n optimalCutoffStrategy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [winProb_optimalCutoffStrategy, winProb_optimalCutoffStrategy]
  rfl

private lemma optimalSlot_eq_of_mem_rtNodes_Ioo {n : ℕ}
    (hmono : StrictMono (rtCutoff optimalWinProb n))
    {k : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ Ioo (rtNodes optimalWinProb n k.castSucc) (rtNodes optimalWinProb n k.succ)) :
    optimalSlot n x = k := by
  by_contra hne
  have hlt := branchWinProb_lt_of_mem_rtNodes_Ioo (fun j _ ↦ optimalWinProb_pos j) hmono hne hx
  rw [branchWinProb_optimalSlot] at hlt
  exact absurd (branchWinProb_le_maxBranchWinProb n optimalWinProb k x) (not_le_of_gt hlt)

private lemma optimalCutoff_eq_rtNodes {n : ℕ} (hmono : StrictMono (rtCutoff optimalWinProb n)) :
    optimalCutoff n = rtNodes optimalWinProb n := by
  funext i; dsimp only [optimalCutoff, rtNodes]; split_ifs with h0 hlast
  · rfl
  · rfl
  · let j : Fin n := ⟨(i : ℕ) - 1, by omega⟩; let c := rtCutoff optimalWinProb n j
    have hc_mem := rtCutoff_mem_Ioo (fun t _ ↦ optimalWinProb_pos t) j
    let S := {x ∈ Ioo (0 : ℝ) 1 | (optimalSlot n x : ℕ) < (i : ℕ)} ∪ {(0 : ℝ)}
    have hbdd : BddAbove S := ⟨1, by rintro x (⟨hx, _⟩ | rfl); exacts [hx.2.le, zero_le_one]⟩
    have hle_c : sSup S ≤ c := by
      refine csSup_le ⟨0, Or.inr rfl⟩ ?_; rintro x (⟨hx, hlt⟩ | rfl)
      · by_contra hcx
        have hchain : branchWinProb n optimalWinProb (optimalSlot n x) x <
            branchWinProb n optimalWinProb j.succ x := by
          refine chain_lt_of_step (fun t ↦ branchWinProb n optimalWinProb t x)
            ((j : ℕ) - (optimalSlot n x : ℕ)) (optimalSlot n x : ℕ) ((j : ℕ) + 1)
            (by dsimp [j]; omega) (by dsimp [j]; omega) fun t _ ht2 ↦ ?_
          exact (branchWinProb_lt_succ_iff (fun r _ ↦ optimalWinProb_pos r) t hx).2
            ((hmono.monotone (Fin.le_iff_val_le_val.2 (by dsimp [j] at ht2 ⊢; omega))).trans_lt
              (lt_of_not_ge hcx))
        rw [branchWinProb_optimalSlot] at hchain
        exact absurd (branchWinProb_le_maxBranchWinProb n optimalWinProb j.succ x)
          (not_le_of_gt hchain)
      · exact hc_mem.1.le
    have hc_le : c ≤ sSup S := by
      by_contra hsc
      have hsub := isStrictIntervalSubdivision_rtNodes (fun t _ ↦ optimalWinProb_pos t) hmono
      let k : Fin (n + 1) := j.castSucc
      have hk_succ : rtNodes optimalWinProb n k.succ = c := by
        rw [show k.succ = j.castSucc.succ from Fin.ext (by simp [k]), rtNodes_castSucc_succ]
      have hlt_ac : rtNodes optimalWinProb n k.castSucc < c := by
        simpa only [hk_succ] using hsub.apply_castSucc_lt_succ k
      let x := (max (rtNodes optimalWinProb n k.castSucc) (sSup S) + c) / 2
      have hmax_lt : max (rtNodes optimalWinProb n k.castSucc) (sSup S) < c :=
        max_lt hlt_ac (lt_of_not_ge hsc)
      have hx_cell :
          x ∈ Ioo (rtNodes optimalWinProb n k.castSucc) (rtNodes optimalWinProb n k.succ) :=
        ⟨by dsimp [x]; linarith [le_max_left (rtNodes optimalWinProb n k.castSucc) (sSup S)],
          by dsimp [x]; rw [hk_succ]; linarith⟩
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hsub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans_lt hx_cell.1,
          hx_cell.2.trans_le (hsub.isIntervalSubdivision.mem_Icc k.succ).2⟩
      have hx_le := le_csSup hbdd (Or.inl ⟨hx_oo, by
        rw [optimalSlot_eq_of_mem_rtNodes_Ioo hmono hx_cell]; dsimp [k, j]; omega⟩)
      dsimp [x] at hx_le; linarith [le_max_right (rtNodes optimalWinProb n k.castSucc) (sSup S)]
    exact le_antisymm hle_c hc_le

private lemma optimalWinProb_eq_sum_rtNodes {n : ℕ}
    (hmono : StrictMono (rtCutoff optimalWinProb n)) :
    optimalWinProb (n + 1) =
      ∑ k : Fin (n + 1),
        (n.choose (k : ℕ) : ℝ) * optimalWinProb (k : ℕ) * optimalWinProb (n - (k : ℕ)) *
          ∫ x in (rtNodes optimalWinProb n k.castSucc)..(rtNodes optimalWinProb n k.succ),
            x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) := by
  rw [optimalWinProb_eq_sum_optimalCutoff n, optimalCutoff_eq_rtNodes hmono]

/-! ### Unconditional Boundary Avoidance and Strict Dominance from `n = 3` -/

theorem rtCutoff_first_lt_one_div (n : ℕ) (hn : 2 ≤ n) :
    rtCutoff optimalWinProb n ⟨0, by omega⟩ < 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [rtCutoff_def, Fin.val_mk, Nat.zero_add, Nat.sub_zero, optimalWinProb_zero,
    optimalWinProb_one, one_mul, one_mul]
  have hlt : optimalWinProb n < optimalWinProb (n - 1) := by
    rw [show n = (n - 2) + 2 by omega, show n - 2 + 2 - 1 = (n - 2) + 1 by omega]
    exact optimalWinProb_strict_step (n - 2)
  have hrat : 1 < optimalWinProb (n - 1) / optimalWinProb n :=
    (one_lt_div (optimalWinProb_pos n)).2 hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : (n : ℝ) < optimalWinProb (n - 1) / optimalWinProb n * (n : ℝ) := by nlinarith
  rw [show (((n + 1 : ℝ) / ((0 : ℕ) + 1 : ℝ)) - 1) = (n : ℝ) by norm_num]
  push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem one_sub_rtCutoff_last_lt_one_div (n : ℕ) (hn : 2 ≤ n) :
    1 - rtCutoff optimalWinProb n ⟨n - 1, by omega⟩ < 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [show (⟨n - 1, by omega⟩ : Fin n) = Fin.rev ⟨0, by omega⟩ from Fin.ext (by simp),
    rtCutoff_symm (fun j _ ↦ optimalWinProb_pos j), sub_sub_cancel]
  exact rtCutoff_first_lt_one_div n hn

/-- Strict dominance for any measurable `BlindStrategy`: once suboptimal at `n = 3`, it remains
strictly suboptimal for all `n ≥ 3`. -/
theorem winProb_lt_optimalWinProb_of_three_blind (σ : BlindStrategy)
    (h3 : winProb 3 σ < optimalWinProb 3) :
    ∀ {n : ℕ}, 3 ≤ n → winProb n σ < optimalWinProb n := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using h3
  | succ m ih =>
    have hprev := ih (by omega)
    rw [winProb_succ_eq_integral_branch, optimalWinProb_succ]
    let δ : ℝ := min (1 / 2) (optimalWinProb (m + 3) * (1 / 2) ^ (m + 4) / (2 ^ (m + 3)))
    have hδ_pos : 0 < δ := lt_min (by norm_num)
      (div_pos (mul_pos (optimalWinProb_pos _) (by positivity)) (by positivity))
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ optimalWinProb (m + 3) * (1 / 2) ^ (m + 4) / (2 ^ (m + 3)) := min_le_right _ _
    refine integral_lt_of_le_on_Icc_of_lt_on_Ioo (intervalIntegrable_branchWinProb_slot (m + 3) σ)
      ((continuous_maxBranchWinProb (m + 3) optimalWinProb).intervalIntegrable 0 1)
      (fun x hx ↦ (branchWinProb_slot_le_of_le σ hx (winProb_le_optimalWinProb _ σ)
        (winProb_le_optimalWinProb _ σ)).trans (branchWinProb_le_maxBranchWinProb _ _ _ _))
      ⟨0, δ, le_rfl, hδ_pos, by linarith, fun x hx ↦ ?_⟩
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le (by linarith)⟩
    have h0_lb : optimalWinProb (m + 3) * (1 / 2) ^ (m + 3) <
        branchWinProb (m + 3) optimalWinProb 0 x := by
      rw [branchWinProb_def, Fin.val_zero, Nat.choose_zero_right, Nat.sub_zero, pow_zero,
        optimalWinProb_zero, Nat.cast_one, one_mul, one_mul, mul_one]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (by linarith [hx.2, hδ1]) (by norm_num) (by omega))
        (optimalWinProb_pos _)
    refine lt_of_lt_of_le ?_ (branchWinProb_le_maxBranchWinProb (m + 3) optimalWinProb 0 x)
    by_cases hk0 : (σ.slot (m + 3) x : ℕ) = 0
    · rw [show σ.slot (m + 3) x = 0 from Fin.ext hk0, branchWinProb_def, branchWinProb_def,
        Fin.val_zero, Nat.choose_zero_right, Nat.sub_zero, pow_zero, winProb_zero,
        optimalWinProb_zero, Nat.cast_one]
      nlinarith [pow_pos (sub_pos.mpr hx_oo.2) (m + 3), hprev]
    · have hpow := mul_le_of_le_one_right (pow_nonneg hx_oo.1.le (σ.slot (m + 3) x : ℕ))
        (pow_le_one₀ (n := m + 3 - (σ.slot (m + 3) x : ℕ)) (sub_nonneg.mpr hx_oo.2.le)
          (by linarith [hx_oo.1]))
      have hg_ub := (branchWinProb_slot_le_two_pow σ (Ioo_subset_Icc_self hx_oo)).trans
        (mul_le_mul_of_nonneg_left (hpow.trans ((pow_le_pow_of_le_one hx_oo.1.le hx_oo.2.le
          (by omega)).trans_eq (pow_one x))) (by positivity))
      have h1 : (2 ^ (m + 3) : ℝ) * x < (2 ^ (m + 3) : ℝ) * δ :=
        mul_lt_mul_of_pos_left hx.2 (by positivity)
      have h2 : (2 ^ (m + 3) : ℝ) * δ ≤ optimalWinProb (m + 3) * (1 / 2) ^ (m + 4) :=
        (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans_eq (by field_simp)
      have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 3) := by positivity
      have h3' := mul_lt_mul_of_pos_left (show (1 / 2 : ℝ) ^ (m + 4) < (1 / 2 : ℝ) ^ (m + 3) by
        rw [pow_succ]; linarith) (optimalWinProb_pos (m + 3))
      linarith [hg_ub, h1, h2, h3', h0_lb]

theorem winProb_lt_optimalWinProb_of_three (c : CutoffStrategy)
    (h3 : winProb 3 c.toBlindStrategy < optimalWinProb 3) {n : ℕ} (hn : 3 ≤ n) :
    winProb n c.toBlindStrategy < optimalWinProb n :=
  winProb_lt_optimalWinProb_of_three_blind c.toBlindStrategy h3 hn

/-! ### Exact Small-`n` Derivations (`n = 2` and `n = 3`) -/

private lemma integral_poly_term (c0 c1 c2 a b : ℝ) :
    ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
      c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume a b := fun f hf ↦
    hf.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 by simp, integral_pow]
  ring

theorem winProb_two_cutoff (c : CutoffStrategy) :
    winProb 2 c.toBlindStrategy = 3 / 4 - (c.cutoff 1 1 - 1 / 2) ^ 2 := by
  rw [winProb_cutoff_eq_sum 1 c, Fin.sum_univ_two]
  have hc0 : c.cutoff 1 (0 : Fin 2).castSucc = 0 := (c.isSubdivision 1).apply_zero
  have hc2 : c.cutoff 1 (1 : Fin 2).succ = 1 := (c.isSubdivision 1).apply_last
  simp only [Fin.val_zero, Fin.val_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.sub_zero, Nat.sub_self, winProb_zero, winProb_one, hc0, hc2, Nat.cast_one, mul_one,
    one_mul, Fin.castSucc_one, Fin.succ_zero_eq_one]
  rw [show (fun x : ℝ ↦ x ^ 0 * (1 - x) ^ 1) = fun x ↦ 1 + (-1) * x + 0 * x ^ 2 by funext x; ring,
    show (fun x : ℝ ↦ x ^ 1 * (1 - x) ^ 0) = fun x ↦ 0 + 1 * x + 0 * x ^ 2 by funext x; ring,
    integral_poly_term, integral_poly_term]
  ring

/-- Symmetric 3-number cutoff strategy with level-2 cutoffs `![0, a, 1 - a, 1]` and equal
spacing at all other levels. -/
def sym3Strategy (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) : CutoffStrategy where
  cutoff k j := if hk : k = 2 then (![0, a, 1 - a, 1] : Fin 4 → ℝ) ⟨(j : ℕ), by omega⟩
    else (j : ℝ) / ((k : ℝ) + 1)
  isSubdivision k := by
    rw [Order.isIntervalSubdivision_iff]
    by_cases hk : k = 2
    · subst hk; refine ⟨?_, by simp, by simp⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    · simp only [hk, ↓reduceDIte]
      refine ⟨fun i j hij ↦ div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity),
        by simp, by
          simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; exact div_self (by positivity)⟩

@[simp] theorem sym3Strategy_cutoff_one (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    (sym3Strategy a ha0 ha1).cutoff 1 1 = 1 / 2 := by simp [sym3Strategy]; norm_num

@[simp] theorem sym3Strategy_cutoff_two (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    (sym3Strategy a ha0 ha1).cutoff 2 = ![0, a, 1 - a, 1] := by
  ext j; fin_cases j <;> simp [sym3Strategy]

@[simp] theorem optimalWinProb_two : optimalWinProb 2 = 3 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [← winProb_optimalCutoffStrategy 2, winProb_two_cutoff]
    nlinarith [sq_nonneg (optimalCutoffStrategy.cutoff 1 1 - 1 / 2)]
  · have hs := winProb_le_optimalWinProb 2
      (sym3Strategy (1 / 3) (by norm_num) (by norm_num)).toBlindStrategy
    rw [winProb_two_cutoff, sym3Strategy_cutoff_one] at hs; linarith

theorem rtCutoff_optimalWinProb_one : rtCutoff optimalWinProb 1 0 = 1 / 2 := by
  simp only [rtCutoff_def, Fin.val_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self,
    optimalWinProb_zero, optimalWinProb_one]
  norm_num

/-- Exact polynomial formula for `winProb 3 c.toBlindStrategy` for an arbitrary `CutoffStrategy`. -/
theorem winProb_three_cutoff_poly (c : CutoffStrategy) :
    winProb 3 c.toBlindStrategy =
      (3 / 4 - (c.cutoff 1 1 - 1 / 2) ^ 2) *
          ((1 - (1 - c.cutoff 2 1) ^ 3 + (1 - c.cutoff 2 2 ^ 3)) / 3) +
        (c.cutoff 2 2 ^ 2 - c.cutoff 2 1 ^ 2) - 2 / 3 * (c.cutoff 2 2 ^ 3 - c.cutoff 2 1 ^ 3) := by
  rw [winProb_cutoff_eq_sum 2 c, Fin.sum_univ_three]
  have hc0 : c.cutoff 2 (0 : Fin 3).castSucc = 0 := (c.isSubdivision 2).apply_zero
  have hc3 : c.cutoff 2 (2 : Fin 3).succ = 1 := (c.isSubdivision 2).apply_last
  have hc1a : c.cutoff 2 (0 : Fin 3).succ = c.cutoff 2 1 := rfl
  have hc1b : c.cutoff 2 (1 : Fin 3).castSucc = c.cutoff 2 1 := rfl
  have hc2a : c.cutoff 2 (1 : Fin 3).succ = c.cutoff 2 2 := rfl
  have hc2b : c.cutoff 2 (2 : Fin 3).castSucc = c.cutoff 2 2 := rfl
  have hw0 : winProb 0 c.toBlindStrategy = 1 := winProb_zero _
  have hw1 : winProb 1 c.toBlindStrategy = 1 := winProb_one _
  have hw2 := winProb_two_cutoff c
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, hw0, hw1, hw2, hc0, hc3, hc1a, hc1b, hc2a, hc2b,
    Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul]
  rw [show (fun x : ℝ ↦ x ^ 0 * (1 - x) ^ 2) = fun x ↦ 1 + (-2) * x + 1 * x ^ 2 by funext x; ring,
    show (fun x : ℝ ↦ x ^ 1 * (1 - x) ^ 1) = fun x ↦ 0 + 1 * x + (-1) * x ^ 2 by funext x; ring,
    show (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 0) = fun x ↦ 0 + 0 * x + 1 * x ^ 2 by funext x; ring,
    integral_poly_term, integral_poly_term, integral_poly_term]
  ring

/-- General 3-parameter optimality gap for `winProb 3 c.toBlindStrategy` against `377 / 726`. -/
theorem winProb_three_cutoff_gap (c : CutoffStrategy) :
    377 / 726 - winProb 3 c.toBlindStrategy =
      ((11 * c.cutoff 2 1 - 3) ^ 2 * (15 - 11 * c.cutoff 2 1) +
        (11 * (1 - c.cutoff 2 2) - 3) ^ 2 * (15 - 11 * (1 - c.cutoff 2 2))) / 1452 +
      (c.cutoff 1 1 - 1 / 2) ^ 2 *
        ((1 - (1 - c.cutoff 2 1) ^ 3) + (1 - c.cutoff 2 2 ^ 3)) / 3 := by
  rw [winProb_three_cutoff_poly c]; ring

/-- General 2-parameter formula (Section 4) when level 1 is optimal (`c.cutoff 1 1 = 1 / 2`). -/
theorem winProb_three_cutoff (c : CutoffStrategy) (hc1 : c.cutoff 1 1 = 1 / 2) :
    377 / 726 - winProb 3 c.toBlindStrategy =
      ((11 * c.cutoff 2 1 - 3) ^ 2 * (15 - 11 * c.cutoff 2 1) +
        (11 * (1 - c.cutoff 2 2) - 3) ^ 2 * (15 - 11 * (1 - c.cutoff 2 2))) / 1452 := by
  rw [winProb_three_cutoff_gap c, hc1]; ring

theorem winProb_sym3Strategy (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    winProb 3 (sym3Strategy a ha0 ha1).toBlindStrategy =
      11 / 6 * a ^ 3 - 7 / 2 * a ^ 2 + 3 / 2 * a + 1 / 3 := by
  rw [winProb_three_cutoff_poly, sym3Strategy_cutoff_one, sym3Strategy_cutoff_two]; simp; ring

private lemma winProb_three_cutoff_gap_terms (c : CutoffStrategy) :
    0 < 15 - 11 * c.cutoff 2 1 ∧ 0 < 15 - 11 * (1 - c.cutoff 2 2) ∧
      0 ≤ 1 - (1 - c.cutoff 2 1) ^ 3 ∧ 0 ≤ 1 - c.cutoff 2 2 ^ 3 := by
  have hm1 := (c.isSubdivision 2).mem_Icc 1; have hm2 := (c.isSubdivision 2).mem_Icc 2
  refine ⟨by linarith [hm1.2], by linarith [hm2.1], ?_, ?_⟩
  · have : (1 - c.cutoff 2 1) ^ 3 ≤ 1 ^ 3 :=
      pow_le_pow_left₀ (by linarith [hm1.2]) (by linarith [hm1.1]) 3
    linarith
  · have : c.cutoff 2 2 ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hm2.1 hm2.2 3; linarith

@[simp] theorem optimalWinProb_three : optimalWinProb 3 = 377 / 726 := by
  refine le_antisymm ?_ ?_
  · rw [← winProb_optimalCutoffStrategy 3]
    obtain ⟨hnn1, hnn2, hp1, hp2⟩ := winProb_three_cutoff_gap_terms optimalCutoffStrategy
    have hpos : 0 ≤ 377 / 726 - winProb 3 optimalCutoffStrategy.toBlindStrategy := by
      rw [winProb_three_cutoff_gap]
      exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hnn1.le)
        (mul_nonneg (sq_nonneg _) hnn2.le)) (by norm_num))
        (div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hp1 hp2)) (by norm_num))
    linarith
  · have hs := winProb_le_optimalWinProb 3
      (sym3Strategy (3 / 11) (by norm_num) (by norm_num)).toBlindStrategy
    rw [winProb_sym3Strategy] at hs; linarith

theorem rtCutoff_optimalWinProb_two_zero : rtCutoff optimalWinProb 2 ⟨0, by decide⟩ = 3 / 11 := by
  simp only [rtCutoff_def, Nat.zero_add, Nat.sub_zero, Nat.reduceSub,
    optimalWinProb_zero, optimalWinProb_one, optimalWinProb_two]
  norm_num

theorem rtCutoff_optimalWinProb_two_one : rtCutoff optimalWinProb 2 ⟨1, by decide⟩ = 8 / 11 := by
  simp only [rtCutoff_def, Nat.reduceAdd, Nat.reduceSub,
    optimalWinProb_zero, optimalWinProb_one, optimalWinProb_two]
  norm_num

theorem winProb_three_cutoff_eq_optimal_iff (c : CutoffStrategy) :
    winProb 3 c.toBlindStrategy = 377 / 726 ↔
      c.cutoff 1 1 = 1 / 2 ∧ c.cutoff 2 1 = 3 / 11 ∧ c.cutoff 2 2 = 8 / 11 := by
  constructor
  · intro heq
    have hgap := winProb_three_cutoff_gap c; rw [heq, sub_self] at hgap
    obtain ⟨hnn1, hnn2, hp1, hp2⟩ := winProb_three_cutoff_gap_terms c
    have ha_nn := mul_nonneg (sq_nonneg (11 * c.cutoff 2 1 - 3)) hnn1.le
    have hb_nn := mul_nonneg (sq_nonneg (11 * (1 - c.cutoff 2 2) - 3)) hnn2.le
    have hc_nn : 0 ≤ (c.cutoff 1 1 - 1 / 2) ^ 2 *
        ((1 - (1 - c.cutoff 2 1) ^ 3) + (1 - c.cutoff 2 2 ^ 3)) / 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hp1 hp2)) (by norm_num)
    have ha0 : (11 * c.cutoff 2 1 - 3) ^ 2 * (15 - 11 * c.cutoff 2 1) = 0 := by linarith
    have hb0 : (11 * (1 - c.cutoff 2 2) - 3) ^ 2 * (15 - 11 * (1 - c.cutoff 2 2)) = 0 := by linarith
    have ha1 : c.cutoff 2 1 = 3 / 11 := by
      linarith [sq_eq_zero_iff.1 ((mul_eq_zero.1 ha0).resolve_right hnn1.ne')]
    have ha2 : c.cutoff 2 2 = 8 / 11 := by
      linarith [sq_eq_zero_iff.1 ((mul_eq_zero.1 hb0).resolve_right hnn2.ne')]
    have hc0 : (c.cutoff 1 1 - 1 / 2) ^ 2 *
        ((1 - (1 - c.cutoff 2 1) ^ 3) + (1 - c.cutoff 2 2 ^ 3)) = 0 := by linarith
    rw [ha1, ha2] at hc0
    exact ⟨by linarith [sq_eq_zero_iff.1 ((mul_eq_zero.1 hc0).resolve_right (by norm_num))],
      ha1, ha2⟩
  · rintro ⟨hc1, ha1, ha2⟩
    have hgap := winProb_three_cutoff c hc1; rw [ha1, ha2] at hgap; linarith

theorem strictMono_rtCutoff_optimalWinProb_one : StrictMono (rtCutoff optimalWinProb 1) := by
  intro i j hij; rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact absurd hij (lt_irrefl _)

theorem strictMono_rtCutoff_optimalWinProb_two : StrictMono (rtCutoff optimalWinProb 2) := by
  rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
  change rtCutoff optimalWinProb 2 ⟨0, by decide⟩ < rtCutoff optimalWinProb 2 ⟨1, by decide⟩
  rw [rtCutoff_optimalWinProb_two_zero, rtCutoff_optimalWinProb_two_one]; norm_num

theorem strictMono_rtCutoff_optimalWinProb_three : StrictMono (rtCutoff optimalWinProb 3) := by
  rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;>
    simp only [rtCutoff_def, Fin.val_castSucc, Fin.val_succ, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceSub, optimalWinProb_zero, optimalWinProb_one, optimalWinProb_two,
      optimalWinProb_three] <;> norm_num

/-- Unconditional strict ordering of the Equation (3) cutoffs for the `5`-number game
(`n = 4`, Figure 1). -/
theorem strictMono_rtCutoff_optimalWinProb_four : StrictMono (rtCutoff optimalWinProb 4) := by
  have hp4_pos : 0 < optimalWinProb 4 := optimalWinProb_pos 4
  have hp4_le : optimalWinProb 4 ≤ 377 / 726 := by
    rw [← optimalWinProb_three]; exact optimalWinProb_antitone (by decide : 3 ≤ 4)
  have h01 : rtCutoff optimalWinProb 4 ⟨0, by decide⟩ <
      rtCutoff optimalWinProb 4 ⟨1, by decide⟩ := by
    rw [rtCutoff_def, rtCutoff_def]
    simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub,
      optimalWinProb_zero, optimalWinProb_one, optimalWinProb_two, optimalWinProb_three]
    have hr0_pos : 0 < (1 * (377 / 726 : ℝ)) / (1 * optimalWinProb 4) *
        ((4 + 1 : ℝ) / (0 + 1 : ℝ) - 1) := by positivity
    have hr1_pos : 0 < ((3 / 4 : ℝ) * (3 / 4 : ℝ)) / (1 * (377 / 726 : ℝ)) *
        ((4 + 1 : ℝ) / ((1 : ℕ) + 1 : ℝ) - 1) := by positivity
    rw [one_div_lt_one_div (by linarith) (by linarith)]
    have hlt_r : ((3 / 4 : ℝ) * (3 / 4 : ℝ)) / (1 * (377 / 726 : ℝ)) *
          ((4 + 1 : ℝ) / ((1 : ℕ) + 1 : ℝ) - 1) <
        (1 * (377 / 726 : ℝ)) / (1 * optimalWinProb 4) * ((4 + 1 : ℝ) / (0 + 1 : ℝ) - 1) := by
      rw [show ((3 / 4 : ℝ) * (3 / 4 : ℝ)) / (1 * (377 / 726 : ℝ)) *
          ((4 + 1 : ℝ) / ((1 : ℕ) + 1 : ℝ) - 1) = (27 * 726 : ℝ) / (32 * 377) by norm_num]
      rw [show (1 * (377 / 726 : ℝ)) / (1 * optimalWinProb 4) * ((4 + 1 : ℝ) / (0 + 1 : ℝ) - 1) =
          (4 * 377 / 726 : ℝ) / optimalWinProb 4 by ring]
      rw [div_lt_div_iff₀ (by norm_num) hp4_pos]
      nlinarith
    linarith
  have h12 : rtCutoff optimalWinProb 4 ⟨1, by decide⟩ <
      rtCutoff optimalWinProb 4 ⟨2, by decide⟩ := by
    rw [rtCutoff_def, rtCutoff_def]
    simp only [Nat.reduceAdd, Nat.reduceSub,
      optimalWinProb_one, optimalWinProb_two, optimalWinProb_three]
    norm_num
  have h23 : rtCutoff optimalWinProb 4 ⟨2, by decide⟩ <
      rtCutoff optimalWinProb 4 ⟨3, by decide⟩ := by
    have hrev1 : (⟨2, by decide⟩ : Fin 4) = Fin.rev ⟨1, by decide⟩ := Fin.ext (by decide)
    have hrev0 : (⟨3, by decide⟩ : Fin 4) = Fin.rev ⟨0, by decide⟩ := Fin.ext (by decide)
    rw [hrev1, hrev0, rtCutoff_symm (fun j _ ↦ optimalWinProb_pos j),
      rtCutoff_symm (fun j _ ↦ optimalWinProb_pos j)]
    linarith
  rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
  · exact h01
  · exact h12
  · exact h23

/-- Unconditional strict monotonicity of `rtCutoff optimalWinProb n` for all `n ≤ 4`
(games of length up to `5`, covering Figure 1). -/
theorem strictMono_rtCutoff_optimalWinProb_of_le_four {n : ℕ} (hn : n ≤ 4) :
    StrictMono (rtCutoff optimalWinProb n) := by
  match n with
  | 0 => intro i; exact Fin.elim0 i
  | 1 => exact strictMono_rtCutoff_optimalWinProb_one
  | 2 => exact strictMono_rtCutoff_optimalWinProb_two
  | 3 => exact strictMono_rtCutoff_optimalWinProb_three
  | 4 => exact strictMono_rtCutoff_optimalWinProb_four
  | n + 5 => omega

/-- Unconditional optimal slot characterization on open `rtNodes` subintervals for `n ≤ 4`. -/
theorem optimalSlot_eq_of_mem_rtNodes_Ioo_of_le_four {n : ℕ} (hn : n ≤ 4) {k : Fin (n + 1)}
    {x : ℝ} (hx : x ∈ Ioo (rtNodes optimalWinProb n k.castSucc) (rtNodes optimalWinProb n k.succ)) :
    optimalSlot n x = k :=
  optimalSlot_eq_of_mem_rtNodes_Ioo (strictMono_rtCutoff_optimalWinProb_of_le_four hn) hx

/-- Unconditional strict dominance of branch `k` on its `rtNodes` subinterval for `n ≤ 4`
(including Figure 1's `5`-number game). -/
theorem branchWinProb_lt_optimal_of_mem_rtNodes_Ioo_of_le_four {n : ℕ} (hn : n ≤ 4)
    {k j : Fin (n + 1)} (hjk : j ≠ k) {x : ℝ}
    (hx : x ∈ Ioo (rtNodes optimalWinProb n k.castSucc) (rtNodes optimalWinProb n k.succ)) :
    branchWinProb n optimalWinProb j x < branchWinProb n optimalWinProb k x :=
  branchWinProb_lt_of_mem_rtNodes_Ioo (fun i _ ↦ optimalWinProb_pos i)
    (strictMono_rtCutoff_optimalWinProb_of_le_four hn) hjk hx

/-- Unconditional Equation (3) identification `optimalCutoff n = rtNodes optimalWinProb n` for
all `n ≤ 4` (games of length up to `5`, including Figure 1). -/
theorem optimalCutoff_eq_rtNodes_of_le_four {n : ℕ} (hn : n ≤ 4) :
    optimalCutoff n = rtNodes optimalWinProb n :=
  optimalCutoff_eq_rtNodes (strictMono_rtCutoff_optimalWinProb_of_le_four hn)

/-- Unconditional Equation (1)+(3) optimal win-probability decomposition for `n ≤ 4`
(games of length up to `5`, including Figure 1). -/
theorem optimalWinProb_eq_sum_rtNodes_of_le_four {n : ℕ} (hn : n ≤ 4) :
    optimalWinProb (n + 1) =
      ∑ k : Fin (n + 1),
        (n.choose (k : ℕ) : ℝ) * optimalWinProb (k : ℕ) * optimalWinProb (n - (k : ℕ)) *
          ∫ x in (rtNodes optimalWinProb n k.castSucc)..(rtNodes optimalWinProb n k.succ),
            x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) :=
  optimalWinProb_eq_sum_rtNodes (strictMono_rtCutoff_optimalWinProb_of_le_four hn)

end Papers.arxiv_2311_16084
