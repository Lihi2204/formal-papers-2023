module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.CategoricalWeights

import Papers.arxiv_2304_07278.CategoricalConcentration
import Papers.arxiv_2304_07278.FrankWolfe
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pessimistic Model-Based Offline RL (VI-LCB)

This module formalizes the pessimistic model-based offline reinforcement learning algorithm
(value iteration with empirical Bernstein lower confidence bounds) from
`arXiv:2304.07278`:

1. **Totalized-division-safe Bernstein penalties**: `Papers.arxiv_2304_07278.bernsteinPenalty`
   and its reward-agnostic (`bernsteinPenaltyAgnostic`) and reward-free
   (`bernsteinPenaltyRewardFree`) specializations, together with nonnegativity, horizon clipping
   `≤ HVal`, and unclipped-to-clipped transfer for bounded value functions.
2. **Backward-induction VI-LCB and deterministic pessimism**:
   `Papers.arxiv_2304_07278.offlineValue`, `Papers.arxiv_2304_07278.offlinePenalty`,
   `Papers.arxiv_2304_07278.offlineQValue`, and `Papers.arxiv_2304_07278.offlinePolicy`, with
   `[0, H - j]` boundedness, strict future-step locality (`offlineValue_congr_of_le`), pointwise
   Bellman pessimism, and the `≤ 2 * offlinePenalty` upper Bellman error bound across both `m = 0`
   and `1 ≤ m`.

## Main declarations

- `Papers.arxiv_2304_07278.bernsteinPenalty`,
  `Papers.arxiv_2304_07278.bernsteinPenaltyAgnostic`,
  `Papers.arxiv_2304_07278.bernsteinPenaltyRewardFree`,
  `Papers.arxiv_2304_07278.abs_weightMean_sub_le_bernsteinPenalty`.
- `Papers.arxiv_2304_07278.offlineValue`, `Papers.arxiv_2304_07278.offlinePenalty`,
  `Papers.arxiv_2304_07278.offlineQValue`, `Papers.arxiv_2304_07278.offlinePolicy`,
  `Papers.arxiv_2304_07278.offlineQValue_offlinePolicy_eq_offlineValue`.
- `Papers.arxiv_2304_07278.offlineQValue_mem_Icc`,
  `Papers.arxiv_2304_07278.offlineValue_mem_Icc`,
  `Papers.arxiv_2304_07278.offlineValue_congr_of_le`,
  `Papers.arxiv_2304_07278.offlineQValue_le_bellman`,
  `Papers.arxiv_2304_07278.offlineValue_le_bellman_offlinePolicy`,
  `Papers.arxiv_2304_07278.bellman_sub_offlineQValue_le_two_mul_offlinePenalty`,
  `Papers.arxiv_2304_07278.bellman_sub_offlineValue_le_two_mul_offlinePenalty`.

## Source correspondence

Source files in `arXiv:2304.07278`:

- `offline-algorithm.tex`: `bernsteinPenalty`, `bernsteinPenaltyAgnostic`,
  `bernsteinPenaltyRewardFree`, `offlineValue`, `offlinePenalty`, `offlineQValue`, `offlinePolicy`.
- `analysis.tex`: `offlineQValue_le_bellman`,
  `bellman_sub_offlineQValue_le_two_mul_offlinePenalty`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Totalized-division-safe empirical Bernstein penalties -/

section BernsteinPenalties

/-- Totalized-division-safe empirical Bernstein penalty: returns `HVal` when `m = 0`, and
`min (√(αVar / m * varEmp) + αLin / m) HVal` when `1 ≤ m`. -/
def bernsteinPenalty (αVar αLin HVal : ℝ) (m : ℕ) (varEmp : ℝ) : ℝ :=
  if m = 0 then HVal else min (√(αVar / (m : ℝ) * varEmp) + αLin / (m : ℝ)) HVal

/-- Definitional unfolding of `Papers.arxiv_2304_07278.bernsteinPenalty`. -/
theorem bernsteinPenalty_def (αVar αLin HVal : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenalty αVar αLin HVal m varEmp =
      if m = 0 then HVal else min (√(αVar / (m : ℝ) * varEmp) + αLin / (m : ℝ)) HVal := by
  rfl

@[simp, grind =]
theorem bernsteinPenalty_zero (αVar αLin HVal varEmp : ℝ) :
    bernsteinPenalty αVar αLin HVal 0 varEmp = HVal := by
  simp [bernsteinPenalty_def]

/-- Evaluation of `bernsteinPenalty` for nonzero sample count `m ≠ 0`. -/
theorem bernsteinPenalty_ne_zero {m : ℕ} (hm : m ≠ 0) (αVar αLin HVal varEmp : ℝ) :
    bernsteinPenalty αVar αLin HVal m varEmp =
      min (√(αVar / (m : ℝ) * varEmp) + αLin / (m : ℝ)) HVal := by
  simp [bernsteinPenalty_def, hm]

/-- Evaluation of `bernsteinPenalty` for positive sample count `1 ≤ m`. -/
theorem bernsteinPenalty_of_one_le {m : ℕ} (hm : 1 ≤ m) (αVar αLin HVal varEmp : ℝ) :
    bernsteinPenalty αVar αLin HVal m varEmp =
      min (√(αVar / (m : ℝ) * varEmp) + αLin / (m : ℝ)) HVal :=
  bernsteinPenalty_ne_zero (by omega) αVar αLin HVal varEmp

/-- `bernsteinPenalty` is bounded above by the clipping threshold `HVal` for all `m : ℕ`. -/
theorem bernsteinPenalty_le (αVar αLin HVal : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenalty αVar αLin HVal m varEmp ≤ HVal := by
  rw [bernsteinPenalty_def]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- `bernsteinPenalty` is nonnegative whenever `0 ≤ HVal` and `0 ≤ αLin`. -/
theorem bernsteinPenalty_nonneg {HVal αLin : ℝ} (hH : 0 ≤ HVal) (hLin : 0 ≤ αLin)
    (αVar : ℝ) (m : ℕ) (varEmp : ℝ) :
    0 ≤ bernsteinPenalty αVar αLin HVal m varEmp := by
  rw [bernsteinPenalty_def]
  split_ifs
  · exact hH
  · exact le_min (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hLin (Nat.cast_nonneg m))) hH

/-- Monotonicity of `bernsteinPenalty` in its variance and linear coefficients when `0 ≤ varEmp`. -/
theorem bernsteinPenalty_mono_coeff {αVar₁ αVar₂ αLin₁ αLin₂ : ℝ} (hVar : αVar₁ ≤ αVar₂)
    (hLin : αLin₁ ≤ αLin₂) (HVal : ℝ) (m : ℕ) {varEmp : ℝ} (hve : 0 ≤ varEmp) :
    bernsteinPenalty αVar₁ αLin₁ HVal m varEmp ≤ bernsteinPenalty αVar₂ αLin₂ HVal m varEmp := by
  rw [bernsteinPenalty_def, bernsteinPenalty_def]
  split_ifs
  · exact le_rfl
  · refine min_le_min_right HVal
      (add_le_add ?_ (div_le_div_of_nonneg_right hLin (Nat.cast_nonneg m)))
    exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hVar (Nat.cast_nonneg m)) hve)

/-- For any two probability weight vectors `w, w'` on a finite state space `S`, any function
`V : S → [0, HVal]`, and `1 ≤ m`, an unclipped empirical Bernstein bound on
`|weightMean w V - weightMean w' V|` automatically implies the `HVal`-clipped `bernsteinPenalty`
bound. -/
theorem abs_weightMean_sub_le_bernsteinPenalty {S : Type*} [Fintype S] {w w' : S → ℝ}
    (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    (hw' : ∀ s', 0 ≤ w' s') (hw'_sum : ∑ s' : S, w' s' = 1)
    {HVal αVar αLin : ℝ} {V : S → ℝ} (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ HVal)
    {m : ℕ} (hm : 1 ≤ m)
    (hconc : |weightMean w V - weightMean w' V| ≤
      √(αVar / (m : ℝ) * weightVariance w V) + αLin / (m : ℝ)) :
    |weightMean w V - weightMean w' V| ≤
      bernsteinPenalty αVar αLin HVal m (weightVariance w V) := by
  rw [bernsteinPenalty_of_one_le hm]
  exact le_min hconc (by simpa only [sub_zero] using abs_weightMean_sub_le hw hw_sum hw' hw'_sum hV)

/-- Reward-agnostic empirical Bernstein penalty
`min (√(cb * L / m * varEmp) + cb * H * L / m) H` with `H` fallback at `m = 0`. -/
def bernsteinPenaltyAgnostic (cb : ℝ) (H : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) : ℝ :=
  bernsteinPenalty (cb * L) (cb * (H : ℝ) * L) (H : ℝ) m varEmp

/-- Definitional unfolding of `Papers.arxiv_2304_07278.bernsteinPenaltyAgnostic`. -/
theorem bernsteinPenaltyAgnostic_def (cb : ℝ) (H : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenaltyAgnostic cb H L m varEmp =
      bernsteinPenalty (cb * L) (cb * (H : ℝ) * L) (H : ℝ) m varEmp := by
  rfl

@[simp, grind =]
theorem bernsteinPenaltyAgnostic_zero (cb : ℝ) (H : ℕ) (L varEmp : ℝ) :
    bernsteinPenaltyAgnostic cb H L 0 varEmp = (H : ℝ) := by
  simp [bernsteinPenaltyAgnostic_def]

theorem bernsteinPenaltyAgnostic_ne_zero {m : ℕ} (hm : m ≠ 0) (cb : ℝ) (H : ℕ) (L varEmp : ℝ) :
    bernsteinPenaltyAgnostic cb H L m varEmp =
      min (√(cb * L / (m : ℝ) * varEmp) + cb * (H : ℝ) * L / (m : ℝ)) (H : ℝ) :=
  bernsteinPenalty_ne_zero hm _ _ _ _

theorem bernsteinPenaltyAgnostic_le (cb : ℝ) (H : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenaltyAgnostic cb H L m varEmp ≤ (H : ℝ) :=
  bernsteinPenalty_le _ _ _ _ _

theorem bernsteinPenaltyAgnostic_nonneg {cb L : ℝ} (hcb : 0 ≤ cb) (hL : 0 ≤ L) (H m : ℕ)
    (varEmp : ℝ) :
    0 ≤ bernsteinPenaltyAgnostic cb H L m varEmp :=
  bernsteinPenalty_nonneg (Nat.cast_nonneg H) (by positivity) _ _ _

/-- Reward-free empirical Bernstein penalty
`min (√(cb * SCard * L / m * varEmp) + cb * SCard * H * L / m) H` with `H` fallback at `m = 0`. -/
def bernsteinPenaltyRewardFree (cb : ℝ) (H SCard : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) : ℝ :=
  bernsteinPenalty (cb * (SCard : ℝ) * L) (cb * (SCard : ℝ) * (H : ℝ) * L) (H : ℝ) m varEmp

/-- Definitional unfolding of `Papers.arxiv_2304_07278.bernsteinPenaltyRewardFree`. -/
theorem bernsteinPenaltyRewardFree_def (cb : ℝ) (H SCard : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenaltyRewardFree cb H SCard L m varEmp =
      bernsteinPenalty (cb * (SCard : ℝ) * L) (cb * (SCard : ℝ) * (H : ℝ) * L)
        (H : ℝ) m varEmp := by
  rfl

@[simp, grind =]
theorem bernsteinPenaltyRewardFree_zero (cb : ℝ) (H SCard : ℕ) (L varEmp : ℝ) :
    bernsteinPenaltyRewardFree cb H SCard L 0 varEmp = (H : ℝ) := by
  simp [bernsteinPenaltyRewardFree_def]

theorem bernsteinPenaltyRewardFree_ne_zero {m : ℕ} (hm : m ≠ 0) (cb : ℝ) (H SCard : ℕ)
    (L varEmp : ℝ) :
    bernsteinPenaltyRewardFree cb H SCard L m varEmp =
      min (√(cb * (SCard : ℝ) * L / (m : ℝ) * varEmp) +
        cb * (SCard : ℝ) * (H : ℝ) * L / (m : ℝ)) (H : ℝ) :=
  bernsteinPenalty_ne_zero hm _ _ _ _

theorem bernsteinPenaltyRewardFree_le (cb : ℝ) (H SCard : ℕ) (L : ℝ) (m : ℕ) (varEmp : ℝ) :
    bernsteinPenaltyRewardFree cb H SCard L m varEmp ≤ (H : ℝ) :=
  bernsteinPenalty_le _ _ _ _ _

theorem bernsteinPenaltyRewardFree_nonneg {cb L : ℝ} (hcb : 0 ≤ cb) (hL : 0 ≤ L)
    (H SCard m : ℕ) (varEmp : ℝ) :
    0 ≤ bernsteinPenaltyRewardFree cb H SCard L m varEmp :=
  bernsteinPenalty_nonneg (Nat.cast_nonneg H) (by positivity) _ _ _

end BernsteinPenalties

/-! ### 2. Backward-induction pessimistic value iteration (VI-LCB) -/

section OfflineValueIteration

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Pessimistic value function `V̂ : Fin (H + 1) → S → ℝ` defined by backward induction from
`V̂ (Fin.last H) = 0` with clipped empirical Bernstein penalties. -/
def offlineValue (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (j : Fin (H + 1)) : S → ℝ :=
  Fin.reverseInduction
    (fun _ ↦ (0 : ℝ))
    (fun h Vnext s ↦
      Finset.univ.sup' Finset.univ_nonempty fun a ↦
        max (r h s a + weightMean (Phat h s a) Vnext -
          bernsteinPenalty αVar αLin (H : ℝ) (m h s a) (weightVariance (Phat h s a) Vnext)) 0)
    j

/-- Definitional unfolding of `Papers.arxiv_2304_07278.offlineValue`. -/
theorem offlineValue_def (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (j : Fin (H + 1)) :
    offlineValue Phat m r αVar αLin j =
      Fin.reverseInduction
        (fun _ ↦ (0 : ℝ))
        (fun h Vnext s ↦
          Finset.univ.sup' Finset.univ_nonempty fun a ↦
            max (r h s a + weightMean (Phat h s a) Vnext -
              bernsteinPenalty αVar αLin (H : ℝ) (m h s a)
                (weightVariance (Phat h s a) Vnext)) 0)
        j := by
  rfl

@[simp, grind =]
theorem offlineValue_last (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (s : S) :
    offlineValue Phat m r αVar αLin (Fin.last H) s = 0 := by
  simp [offlineValue_def]

/-- Empirical Bernstein penalty `b_h(s, a)` evaluated at `offlineValue Phat m r αVar αLin h.succ`.
-/
def offlinePenalty (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) (a : A) : ℝ :=
  bernsteinPenalty αVar αLin (H : ℝ) (m h s a)
    (weightVariance (Phat h s a) (offlineValue Phat m r αVar αLin h.succ))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.offlinePenalty`. -/
theorem offlinePenalty_def (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) (a : A) :
    offlinePenalty Phat m r αVar αLin h s a =
      bernsteinPenalty αVar αLin (H : ℝ) (m h s a)
        (weightVariance (Phat h s a) (offlineValue Phat m r αVar αLin h.succ)) := by
  rfl

/-- Pessimistic state-action value
`Q̂_h(s, a) = max (r_h(s, a) + P̂_{h,s,a} V̂_{h+1} - b_h(s, a)) 0`. -/
def offlineQValue (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) (a : A) : ℝ :=
  max (r h s a + weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
    offlinePenalty Phat m r αVar αLin h s a) 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.offlineQValue`. -/
theorem offlineQValue_def (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a =
      max (r h s a + weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
        offlinePenalty Phat m r αVar αLin h s a) 0 := by
  rfl

/-- Greedy deterministic policy `π̂_h(s) ∈ argmax_a Q̂_h(s, a)` returned by pessimistic model-based
offline RL. -/
def offlinePolicy (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ offlineQValue Phat m r αVar αLin h s a)).choose

/-- Definitional unfolding of `Papers.arxiv_2304_07278.offlinePolicy`. -/
theorem offlinePolicy_def (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ) (h : Fin H) (s : S) :
    offlinePolicy Phat m r αVar αLin h s =
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ offlineQValue Phat m r αVar αLin h s a)).choose := by
  rfl

section BasicOfflineValueLemmas

variable (Phat : Fin H → S → A → S → ℝ) (m : Fin H → S → A → ℕ) (r : Fin H → S → A → ℝ)
  (αVar αLin : ℝ)

/-- Backward-induction step equation for `offlineValue` at `h.castSucc`. -/
theorem offlineValue_castSucc (h : Fin H) (s : S) :
    offlineValue Phat m r αVar αLin h.castSucc s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ offlineQValue Phat m r αVar αLin h s a) := by
  rw [offlineValue_def, Fin.reverseInduction_castSucc, ← offlineValue_def]; rfl

/-- Every action `a : A` has `offlineQValue` bounded above by `offlineValue` at `h.castSucc`. -/
theorem offlineQValue_le_offlineValue (h : Fin H) (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a ≤ offlineValue Phat m r αVar αLin h.castSucc s := by
  rw [offlineValue_castSucc]
  exact Finset.le_sup' (fun a' ↦ offlineQValue Phat m r αVar αLin h s a') (Finset.mem_univ a)

@[simp, grind =]
theorem offlineQValue_offlinePolicy_eq_offlineValue (h : Fin H) (s : S) :
    offlineQValue Phat m r αVar αLin h s (offlinePolicy Phat m r αVar αLin h s) =
      offlineValue Phat m r αVar αLin h.castSucc s := by
  rw [offlineValue_castSucc, offlinePolicy_def]
  exact (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ offlineQValue Phat m r αVar αLin h s a)).choose_spec.2.symm

/-- `offlinePolicy` maximizes `offlineQValue` over all actions `a : A`. -/
theorem offlineQValue_le_offlineQValue_offlinePolicy (h : Fin H) (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a ≤
      offlineQValue Phat m r αVar αLin h s (offlinePolicy Phat m r αVar αLin h s) := by
  rw [offlineQValue_offlinePolicy_eq_offlineValue]
  exact offlineQValue_le_offlineValue Phat m r αVar αLin h s a

theorem offlinePenalty_le (h : Fin H) (s : S) (a : A) :
    offlinePenalty Phat m r αVar αLin h s a ≤ (H : ℝ) :=
  bernsteinPenalty_le _ _ _ _ _

/-- Nonnegativity of `offlineQValue` holds unconditionally due to clamping at `0`. -/
theorem offlineQValue_nonneg (h : Fin H) (s : S) (a : A) :
    0 ≤ offlineQValue Phat m r αVar αLin h s a :=
  le_max_right _ _

/-- Nonnegativity of `offlineValue` holds unconditionally at every stage `j : Fin (H + 1)`. -/
theorem offlineValue_nonneg (j : Fin (H + 1)) (s : S) :
    0 ≤ offlineValue Phat m r αVar αLin j s := by
  induction j using Fin.reverseInduction with
  | last => simp
  | cast i _ =>
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (offlineQValue_nonneg Phat m r αVar αLin i s a₀).trans
      (offlineQValue_le_offlineValue Phat m r αVar αLin i s a₀)

end BasicOfflineValueLemmas

theorem offlinePenalty_nonneg {αLin : ℝ} (hLin : 0 ≤ αLin) (Phat : Fin H → S → A → S → ℝ)
    (m : Fin H → S → A → ℕ) (r : Fin H → S → A → ℝ) (αVar : ℝ) (h : Fin H) (s : S) (a : A) :
    0 ≤ offlinePenalty Phat m r αVar αLin h s a :=
  bernsteinPenalty_nonneg (Nat.cast_nonneg H) hLin _ _ _

theorem offlinePenalty_eq_of_eq_zero {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ}
    {r : Fin H → S → A → ℝ} {αVar αLin : ℝ} {h : Fin H} {s : S} {a : A} (hm : m h s a = 0) :
    offlinePenalty Phat m r αVar αLin h s a = (H : ℝ) := by
  simp [offlinePenalty_def, hm]

/-! ### 3. Boundedness, future-step locality, and deterministic Bellman pessimism -/

private lemma offlineQValue_le_sub_of_succ_le {Phat : Fin H → S → A → S → ℝ}
    {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ} {αVar αLin : ℝ} {h : Fin H}
    (hr : ∀ s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hLin : 0 ≤ αLin)
    (hPhat : ∀ s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
    (hV : ∀ s', offlineValue Phat m r αVar αLin h.succ s' ≤ (H - h.succ.val : ℝ))
    (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a ≤ (H - h.val : ℝ) := by
  have hH_sub_nn : 0 ≤ (H - h.val : ℝ) := by
    have : (h.val : ℝ) ≤ (H : ℝ) := by exact_mod_cast h.isLt.le
    linarith
  have hH_succ_nn : 0 ≤ (H - h.succ.val : ℝ) := by
    have : (h.succ.val : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h.isLt)
    linarith
  have hpen_nn := offlinePenalty_nonneg hLin Phat m r αVar h s a
  have hmean_le : weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) ≤
      (H - h.succ.val : ℝ) := by
    rcases Nat.eq_zero_or_pos (m h s a) with hm0 | hm1
    · rw [funext ((hPhat s a).1 hm0), weightMean_zero_left]; exact hH_succ_nn
    · obtain ⟨hp_nn, hp_sum⟩ := (hPhat s a).2 hm1
      exact (weightMean_mem_Icc hp_nn hp_sum fun s' ↦
        ⟨offlineValue_nonneg Phat m r αVar αLin h.succ s', hV s'⟩).2
  rw [offlineQValue_def]
  refine max_le ?_ hH_sub_nn
  have hsucc_val : (h.succ.val : ℝ) = (h.val : ℝ) + 1 := by simp [Fin.val_succ]
  linarith [(hr s a).2]

section Boundedness

variable {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
  {αVar αLin : ℝ}

/-- **Stage-wise boundedness of `offlineValue`**: for rewards in `[0, 1]`, `0 ≤ αLin`, and valid
empirical transition weights (`0` when `m = 0` and probability distributions when `1 ≤ m`),
`0 ≤ offlineValue ... j s ≤ H - j.val` for all `j : Fin (H + 1)` and `s : S`. -/
theorem offlineValue_mem_Icc (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hLin : 0 ≤ αLin)
    (hPhat : ∀ h s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
    (j : Fin (H + 1)) (s : S) :
    0 ≤ offlineValue Phat m r αVar αLin j s ∧
      offlineValue Phat m r αVar αLin j s ≤ (H - j.val : ℝ) := by
  refine ⟨offlineValue_nonneg Phat m r αVar αLin j s, ?_⟩
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [offlineValue_castSucc]
    exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
      offlineQValue_le_sub_of_succ_le (hr h) hLin (hPhat h) ih s a

/-- Horizon upper bound `offlineValue Phat m r αVar αLin j s ≤ H` for all `j` and `s`. -/
theorem offlineValue_le_horizon (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hLin : 0 ≤ αLin)
    (hPhat : ∀ h s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
    (j : Fin (H + 1)) (s : S) :
    offlineValue Phat m r αVar αLin j s ≤ (H : ℝ) :=
  (offlineValue_mem_Icc hr hLin hPhat j s).2.trans (by linarith [Nat.cast_nonneg (α := ℝ) j.val])

/-- **Stage-wise boundedness of `offlineQValue`**: `0 ≤ offlineQValue ... h s a ≤ H - h.val`. -/
theorem offlineQValue_mem_Icc (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hLin : 0 ≤ αLin)
    (hPhat : ∀ h s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
    (h : Fin H) (s : S) (a : A) :
    0 ≤ offlineQValue Phat m r αVar αLin h s a ∧
      offlineQValue Phat m r αVar αLin h s a ≤ (H - h.val : ℝ) :=
  ⟨offlineQValue_nonneg Phat m r αVar αLin h s a,
    offlineQValue_le_sub_of_succ_le (hr h) hLin (hPhat h)
      (fun s' ↦ (offlineValue_mem_Icc hr hLin hPhat h.succ s').2) s a⟩

/-- Horizon upper bound `offlineQValue Phat m r αVar αLin h s a ≤ H` for all `h, s, a`. -/
theorem offlineQValue_le_horizon (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hLin : 0 ≤ αLin)
    (hPhat : ∀ h s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
    (h : Fin H) (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a ≤ (H : ℝ) :=
  (offlineQValue_mem_Icc hr hLin hPhat h s a).2.trans (by linarith [Nat.cast_nonneg (α := ℝ) h.val])

end Boundedness

/-- **Strict future-step locality of `offlineValue`**: `offlineValue Phat m r αVar αLin j` depends
only on `(Phat k, m k, r k)` at future steps `k : Fin H` with `j.val ≤ k.val`. -/
theorem offlineValue_congr_of_le {Phat₁ Phat₂ : Fin H → S → A → S → ℝ}
    {m₁ m₂ : Fin H → S → A → ℕ} {r₁ r₂ : Fin H → S → A → ℝ} {αVar αLin : ℝ} {j : Fin (H + 1)}
    (hP : ∀ k : Fin H, j.val ≤ k.val → Phat₁ k = Phat₂ k)
    (hm : ∀ k : Fin H, j.val ≤ k.val → m₁ k = m₂ k)
    (hr : ∀ k : Fin H, j.val ≤ k.val → r₁ k = r₂ k) :
    offlineValue Phat₁ m₁ r₁ αVar αLin j = offlineValue Phat₂ m₂ r₂ αVar αLin j := by
  induction j using Fin.reverseInduction with
  | last => ext s; simp
  | cast h ih =>
    have hsucc : offlineValue Phat₁ m₁ r₁ αVar αLin h.succ =
        offlineValue Phat₂ m₂ r₂ αVar αLin h.succ :=
      ih (fun k hk ↦ hP k (by simp [Fin.val_castSucc]; simp [Fin.val_succ] at hk; omega))
        (fun k hk ↦ hm k (by simp [Fin.val_castSucc]; simp [Fin.val_succ] at hk; omega))
        (fun k hk ↦ hr k (by simp [Fin.val_castSucc]; simp [Fin.val_succ] at hk; omega))
    have hle_self : h.castSucc.val ≤ h.val := by simp [Fin.val_castSucc]
    ext s
    rw [offlineValue_castSucc, offlineValue_castSucc]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
    simp only [offlineQValue_def, offlinePenalty_def, hsucc, hP h hle_self, hm h hle_self,
      hr h hle_self]

/-- `offlineValue Phat m r αVar αLin h.succ` depends only on strictly later steps `k` with
`h.val < k.val`, and never on `(Phat h, m h, r h)`. -/
theorem offlineValue_succ_congr_of_lt {Phat₁ Phat₂ : Fin H → S → A → S → ℝ}
    {m₁ m₂ : Fin H → S → A → ℕ} {r₁ r₂ : Fin H → S → A → ℝ} {αVar αLin : ℝ} {h : Fin H}
    (hP : ∀ k : Fin H, h.val < k.val → Phat₁ k = Phat₂ k)
    (hm : ∀ k : Fin H, h.val < k.val → m₁ k = m₂ k)
    (hr : ∀ k : Fin H, h.val < k.val → r₁ k = r₂ k) :
    offlineValue Phat₁ m₁ r₁ αVar αLin h.succ = offlineValue Phat₂ m₂ r₂ αVar αLin h.succ :=
  offlineValue_congr_of_le
    (fun k hk ↦ hP k (by simp [Fin.val_succ] at hk; omega))
    (fun k hk ↦ hm k (by simp [Fin.val_succ] at hk; omega))
    (fun k hk ↦ hr k (by simp [Fin.val_succ] at hk; omega))

section BellmanErrorBounds

variable {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
  {αVar αLin : ℝ} {P : Fin H → S → A → PMF S} {h : Fin H}

/-- Unclipped-to-clipped concentration bridge for `offlinePenalty` at active pairs `1 ≤ m h s a`. -/
theorem abs_weightMean_sub_le_offlinePenalty {s : S} {a : A}
    (hm : 1 ≤ m h s a) (hPhat_nn : ∀ s', 0 ≤ Phat h s a s')
    (hPhat_sum : ∑ s', Phat h s a s' = 1)
    (hV : ∀ s', 0 ≤ offlineValue Phat m r αVar αLin h.succ s' ∧
      offlineValue Phat m r αVar αLin h.succ s' ≤ (H : ℝ))
    (hconc : |weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ)| ≤
      √(αVar / (m h s a : ℝ) *
          weightVariance (Phat h s a) (offlineValue Phat m r αVar αLin h.succ)) +
        αLin / (m h s a : ℝ)) :
    |weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ)| ≤
      offlinePenalty Phat m r αVar αLin h s a := by
  rw [offlinePenalty_def]
  exact abs_weightMean_sub_le_bernsteinPenalty hPhat_nn hPhat_sum
    (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (P h s a)) hV hm hconc

/-- **Pointwise Q-pessimism from clipped penalty control** (for both `m = 0` and `1 ≤ m`). -/
theorem offlineQValue_le_bellman_of_penalty_bound {s : S} {a : A}
    (hr_nn : 0 ≤ r h s a) (hPhat_zero : m h s a = 0 → ∀ s', Phat h s a s' = 0)
    (hpen : 1 ≤ m h s a →
      |weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
          weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ)| ≤
        offlinePenalty Phat m r αVar αLin h s a) :
    offlineQValue Phat m r αVar αLin h s a ≤
      r h s a +
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ) := by
  set V := offlineValue Phat m r αVar αLin h.succ
  have hpw_nn : 0 ≤ weightMean (fun s' ↦ (P h s a s').toReal) V := by
    rw [weightMean_def]
    exact Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (offlineValue_nonneg Phat m r αVar αLin h.succ s')
  rw [offlineQValue_def]
  refine max_le ?_ (add_nonneg hr_nn hpw_nn)
  rcases Nat.eq_zero_or_pos (m h s a) with hm0 | hm1
  · rw [funext (hPhat_zero hm0), weightMean_zero_left, offlinePenalty_eq_of_eq_zero hm0]
    linarith [Nat.cast_nonneg (α := ℝ) H]
  · linarith [(abs_le.mp (hpen hm1)).2]

/-- **Upper Bellman error bound from clipped penalty control** (for both `m = 0` and `1 ≤ m`):
`r_h(s, a) + P_{h,s,a} V̂_{h+1} - Q̂_h(s, a) ≤ 2 * b_h(s, a)`. -/
theorem bellman_sub_offlineQValue_le_two_mul_offlinePenalty_of_penalty_bound {s : S} {a : A}
    (hr_le : r h s a ≤ 1)
    (hV_le : ∀ s', offlineValue Phat m r αVar αLin h.succ s' ≤ (H : ℝ))
    (hpen : 1 ≤ m h s a →
      |weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
          weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ)| ≤
        offlinePenalty Phat m r αVar αLin h s a) :
    r h s a +
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ) -
        offlineQValue Phat m r αVar αLin h s a ≤
      2 * offlinePenalty Phat m r αVar αLin h s a := by
  set V := offlineValue Phat m r αVar αLin h.succ
  rcases Nat.eq_zero_or_pos (m h s a) with hm0 | hm1
  · have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.one_le_of_lt h.isLt
    have hpw_le : weightMean (fun s' ↦ (P h s a s').toReal) V ≤ (H : ℝ) :=
      (weightMean_mem_Icc (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (P h s a))
        fun s' ↦ ⟨offlineValue_nonneg Phat m r αVar αLin h.succ s', hV_le s'⟩).2
    have hQ_nn := offlineQValue_nonneg Phat m r αVar αLin h s a
    rw [offlinePenalty_eq_of_eq_zero hm0]
    linarith
  · have hQ_ge : r h s a + weightMean (Phat h s a) V - offlinePenalty Phat m r αVar αLin h s a ≤
        offlineQValue Phat m r αVar αLin h s a := by
      rw [offlineQValue_def]; exact le_max_left _ _
    linarith [(abs_le.mp (hpen hm1)).1]

section UnclippedBellman

variable (hr : ∀ s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
  (hPhat : ∀ s a, (m h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
    (1 ≤ m h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1))
  (hV : ∀ s', 0 ≤ offlineValue Phat m r αVar αLin h.succ s' ∧
    offlineValue Phat m r αVar αLin h.succ s' ≤ (H : ℝ))
  (hconc : ∀ s a, 1 ≤ m h s a →
    |weightMean (Phat h s a) (offlineValue Phat m r αVar αLin h.succ) -
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ)| ≤
      √(αVar / (m h s a : ℝ) *
          weightVariance (Phat h s a) (offlineValue Phat m r αVar αLin h.succ)) +
        αLin / (m h s a : ℝ))
include hr hPhat hV hconc

/-- **Pointwise Q-pessimism** under unclipped empirical Bernstein concentration at active pairs
`1 ≤ m h s a`, valid simultaneously for all `(s, a)` including `m h s a = 0`. -/
theorem offlineQValue_le_bellman (s : S) (a : A) :
    offlineQValue Phat m r αVar αLin h s a ≤
      r h s a +
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ) :=
  offlineQValue_le_bellman_of_penalty_bound (hr s a).1 (hPhat s a).1 fun hm1 ↦
    abs_weightMean_sub_le_offlinePenalty hm1 ((hPhat s a).2 hm1).1 ((hPhat s a).2 hm1).2 hV
      (hconc s a hm1)

/-- **Pointwise V-pessimism along `offlinePolicy`**:
`V̂_h(s) ≤ r_h(s, π̂_h(s)) + P_{h,s,π̂_h(s)} V̂_{h+1}`. -/
theorem offlineValue_le_bellman_offlinePolicy (s : S) :
    let πhat := offlinePolicy Phat m r αVar αLin
    offlineValue Phat m r αVar αLin h.castSucc s ≤
      r h s (πhat h s) +
        weightMean (fun s' ↦ (P h s (πhat h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ) := by
  intro πhat
  rw [← offlineQValue_offlinePolicy_eq_offlineValue]
  exact offlineQValue_le_bellman hr hPhat hV hconc s (πhat h s)

/-- **Upper Bellman error bound** under unclipped empirical Bernstein concentration at active pairs
`1 ≤ m h s a`, valid simultaneously for all `(s, a)` including `m h s a = 0`:
`r_h(s, a) + P_{h,s,a} V̂_{h+1} - Q̂_h(s, a) ≤ 2 * b_h(s, a)`. -/
theorem bellman_sub_offlineQValue_le_two_mul_offlinePenalty (s : S) (a : A) :
    r h s a +
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ) -
        offlineQValue Phat m r αVar αLin h s a ≤
      2 * offlinePenalty Phat m r αVar αLin h s a :=
  bellman_sub_offlineQValue_le_two_mul_offlinePenalty_of_penalty_bound (hr s a).2
    (fun s' ↦ (hV s').2) fun hm1 ↦
      abs_weightMean_sub_le_offlinePenalty hm1 ((hPhat s a).2 hm1).1 ((hPhat s a).2 hm1).2 hV
        (hconc s a hm1)

/-- **Value-level upper Bellman error bound**:
`r_h(s, a) + P_{h,s,a} V̂_{h+1} - V̂_h(s) ≤ 2 * b_h(s, a)` for every `(s, a)`. -/
theorem bellman_sub_offlineValue_le_two_mul_offlinePenalty (s : S) (a : A) :
    r h s a +
        weightMean (fun s' ↦ (P h s a s').toReal) (offlineValue Phat m r αVar αLin h.succ) -
        offlineValue Phat m r αVar αLin h.castSucc s ≤
      2 * offlinePenalty Phat m r αVar αLin h s a := by
  have hle := offlineQValue_le_offlineValue Phat m r αVar αLin h s a
  linarith [bellman_sub_offlineQValue_le_two_mul_offlinePenalty hr hPhat hV hconc s a]

end UnclippedBellman

end BellmanErrorBounds

end OfflineValueIteration


end Papers.arxiv_2304_07278
