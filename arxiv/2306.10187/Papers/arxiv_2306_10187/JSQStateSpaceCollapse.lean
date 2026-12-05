module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10187.JSQModel

import Papers.arxiv_2306_10187.EssentialLemmas

/-!
# Exponential State-Space Collapse for the Continuous-Time JSQ System

This module formalizes Proposition 3 and its full appendix proof
(`JSQ_cont_appendix.tex`, lines 5–176) for the `n`-server continuous-time Join-the-Shortest-Queue
(JSQ) system from Jhunjhunwala, Hurtado-Lange, and Maguluri (`arXiv:2306.10187v1`).

Specifically, with `jsqKappaPerp = 128` and `jsqThetaPerp = 1 / 96`:
1. We establish the universal three-case zero-sum exponential inequality (`jsq_zero_sum_exp_bound`,
   `\eqref{eq: jsq_cont_sscproof_driftterm}`) for any `x : Fin n → ℝ` with `∑ i, x i = 0` and
   `θ > 0`, handling all parities of `n ≥ 1`.
2. We prove the generator drift bounds for `jsqVPerp θ q = ∑ i, exp(θ q_{⊥ i})`,
   `jsqUPerp θ q = ∑ i, exp(-θ q_{⊥ i})`, and `jsqWPerp θ q = jsqVPerp θ q + jsqUPerp θ q`
   (`\eqref{eq: jsq_cont_sscproof_vperp}`, `\eqref{eq: jsq_cont_sscproof_uperp}`).
3. We deduce uniform `t`-step moment bounds `∫ q, jsqWPerp θ q ∂((κ ^ t) ∘ₘ δ_0) ≤ 128 n`,
   steady-state exponential integrability, and the coordinatewise perpendicular MGF bound
   `∫ q, exp(θ |q_{⊥ i}|) ∂π_n ≤ 128` for all `ε ∈ (0, 1 / 2]` and `θ ∈ (0, 1 / 96]`
   (`\eqref{eq: jsq_cont_perpmgfbound}`).

## Main declarations

* Constants and exponential Lyapunov functions:
  `jsqKappaPerp`, `jsqKappaPerp_def`, `jsqThetaPerp`, `jsqThetaPerp_def`,
  `jsqVPerp`, `jsqUPerp`, `jsqWPerp`.
* Zero-sum algebraic inequality and generator drift bounds:
  `jsq_zero_sum_exp_bound`, `jsqDriftOp_jsqVPerp_le`, `jsqDriftOp_jsqUPerp_le`,
  `jsqDriftOp_jsqWPerp_le`.
* Finite-time and steady-state exponential State-Space Collapse (Proposition 3):
  `jsqWPerp_pow_comp_dirac_zero_le`, `integrable_jsqWPerp`, `jsq_ssc_sum_exp_perp_le`,
  `jsq_ssc_abs_perp_mgf_le`, `jsq_state_space_collapse`.

## Source correspondence

In `arXiv:2306.10187v1`:
* `JSQ_cont.tex` (`\label{sec: jsq_ssc}`, lines 157–180):
  `jsqKappaPerp`, `jsqThetaPerp`, `jsq_ssc_sum_exp_perp_le`, `jsq_ssc_abs_perp_mgf_le`,
  `jsq_state_space_collapse`.
* `JSQ_cont_appendix.tex` (`\label{app: jsq_cont}`, lines 5–176):
  `jsqVPerp`, `jsqUPerp`, `jsqWPerp`, `jsq_zero_sum_exp_bound`, `jsqDriftOp_jsqVPerp_le`,
  `jsqDriftOp_jsqUPerp_le`, `jsqDriftOp_jsqWPerp_le`, `jsqWPerp_pow_comp_dirac_zero_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. SSC Constants and Smooth Exponential Lyapunov Functions -/

/-- Pre-exponent State-Space Collapse constant `κ_⊥ = 128`. -/
def jsqKappaPerp : ℝ := 128

/-- Definitional expansion of `jsqKappaPerp`. -/
theorem jsqKappaPerp_def : jsqKappaPerp = 128 := by unfold jsqKappaPerp; rfl

/-- Strict positivity of `jsqKappaPerp`. -/
theorem jsqKappaPerp_pos : 0 < jsqKappaPerp := by rw [jsqKappaPerp_def]; norm_num

/-- Exponential-moment radius `θ_⊥ = 1 / 96` for JSQ State-Space Collapse. -/
def jsqThetaPerp : ℝ := 1 / 96

/-- Definitional expansion of `jsqThetaPerp`. -/
theorem jsqThetaPerp_def : jsqThetaPerp = 1 / 96 := by unfold jsqThetaPerp; rfl

/-- Strict positivity of `jsqThetaPerp`. -/
theorem jsqThetaPerp_pos : 0 < jsqThetaPerp := by rw [jsqThetaPerp_def]; norm_num

/-- Upper-tail perpendicular Lyapunov sum `V_⊥(q; θ) = ∑ i, exp(θ * jsqPerp q i)`. -/
def jsqVPerp {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, Real.exp (θ * jsqPerp q i)

/-- Definitional expansion of `jsqVPerp`. -/
theorem jsqVPerp_def {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) :
    jsqVPerp θ q = ∑ i : Fin n, Real.exp (θ * jsqPerp q i) := by unfold jsqVPerp; rfl

/-- Nonnegativity of `jsqVPerp`. -/
theorem jsqVPerp_nonneg {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : 0 ≤ jsqVPerp θ q := by
  rw [jsqVPerp_def]; exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Lower-tail perpendicular Lyapunov sum `U_⊥(q; θ) = ∑ i, exp(-θ * jsqPerp q i)`. -/
def jsqUPerp {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, Real.exp (-θ * jsqPerp q i)

/-- Definitional expansion of `jsqUPerp`. -/
theorem jsqUPerp_def {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) :
    jsqUPerp θ q = ∑ i : Fin n, Real.exp (-θ * jsqPerp q i) := by unfold jsqUPerp; rfl

/-- Nonnegativity of `jsqUPerp`. -/
theorem jsqUPerp_nonneg {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : 0 ≤ jsqUPerp θ q := by
  rw [jsqUPerp_def]; exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Combined symmetric perpendicular Lyapunov function `W_⊥(q; θ) = V_⊥(q; θ) + U_⊥(q; θ)`. -/
def jsqWPerp {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : ℝ := jsqVPerp θ q + jsqUPerp θ q

/-- Definitional expansion of `jsqWPerp`. -/
theorem jsqWPerp_def {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) :
    jsqWPerp θ q = jsqVPerp θ q + jsqUPerp θ q := by unfold jsqWPerp; rfl

/-- Nonnegativity of `jsqWPerp`. -/
theorem jsqWPerp_nonneg {n : ℕ} (θ : ℝ) (q : Fin n → ℕ) : 0 ≤ jsqWPerp θ q :=
  jsqWPerp_def θ q ▸ add_nonneg (jsqVPerp_nonneg θ q) (jsqUPerp_nonneg θ q)

@[simp, grind =] theorem jsqWPerp_zero (n : ℕ) (θ : ℝ) :
    jsqWPerp θ (0 : Fin n → ℕ) = 2 * (n : ℝ) := by
  simp only [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def, jsqPerp_zero, mul_zero, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ### 2. Three-Case Zero-Sum Algebraic Inequality -/

private lemma exists_subset_card_le_sdiff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    {k : ℕ} (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∀ i ∈ t, ∀ j ∈ s \ t, f i ≤ f j := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset s, Finset.card_empty, by simp⟩
  | succ k ih =>
    obtain ⟨t, hts, htcard, hord⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (s \ t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts]; omega
    obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image (s \ t) f hne
    obtain ⟨hms, hmt⟩ := Finset.mem_sdiff.mp hm
    refine ⟨insert m t, Finset.insert_subset_iff.mpr ⟨hms, hts⟩,
      Finset.card_insert_of_notMem hmt ▸ congrArg (· + 1) htcard, fun i hi j hj ↦ ?_⟩
    have hj_st : j ∈ s \ t := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
      fun hjt ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem hjt)⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hm_min j hj_st
    · exact hord i hit j hj_st

private lemma card_mul_exp_div_le_sum_exp {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) :
    (s.card : ℝ) * Real.exp ((∑ i ∈ s, g i) / (s.card : ℝ)) ≤ ∑ i ∈ s, Real.exp (g i) := by
  have hsc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  set m : ℝ := (∑ i ∈ s, g i) / (s.card : ℝ)
  have hpt (i : α) : Real.exp m * (1 + (g i - m)) ≤ Real.exp (g i) := by
    calc Real.exp m * (1 + (g i - m))
        ≤ Real.exp m * Real.exp (g i - m) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (g i - m)]) (Real.exp_pos m).le
      _ = Real.exp (g i) := by rw [← Real.exp_add, add_sub_cancel]
  calc (s.card : ℝ) * Real.exp m
      = Real.exp m * ((s.card : ℝ) + (∑ i ∈ s, g i) - (s.card : ℝ) * m) := by
          dsimp only [m]; field_simp [hsc.ne']; ring
    _ = ∑ i ∈ s, Real.exp m * (1 + (g i - m)) := by
          rw [← Finset.mul_sum]; congr 1
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    _ ≤ ∑ i ∈ s, Real.exp (g i) := Finset.sum_le_sum fun i _ ↦ hpt i

/-- **Three-case zero-sum exponential inequality**:
for any `n ≥ 1`, `x : Fin n → ℝ` with `∑ i, x i = 0`, and `θ > 0`,
`-exp(-θ x_min) + (1 / n) ∑_i exp(-θ x_i) - (1 / n) ∑_i exp(θ x_i) ≤`
`4 - (1 / (4 n)) ∑_i exp(-θ x_i) - (1 / (2 n)) ∑_i exp(θ x_i)`. -/
theorem jsq_zero_sum_exp_bound {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    -Real.exp (-θ * Finset.univ.inf' Finset.univ_nonempty x) +
        (1 / (n : ℝ)) * (∑ i : Fin n, Real.exp (-θ * x i)) -
        (1 / (n : ℝ)) * (∑ i : Fin n, Real.exp (θ * x i)) ≤
      4 - (1 / (4 * (n : ℝ))) * (∑ i : Fin n, Real.exp (-θ * x i)) -
        (1 / (2 * (n : ℝ))) * (∑ i : Fin n, Real.exp (θ * x i)) := by
  set xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set Sneg : ℝ := ∑ i : Fin n, Real.exp (-θ * x i)
  set Spos : ℝ := ∑ i : Fin n, Real.exp (θ * x i)
  have hSneg_nn : 0 ≤ Sneg := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hSpos_nn : 0 ≤ Spos := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hxmin_le (i : Fin n) : xmin ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
  have hxmin_nonpos : xmin ≤ 0 := by
    by_contra! hpos
    have hsum_pos : 0 < ∑ i : Fin n, x i :=
      Finset.sum_pos (fun i _ ↦ hpos.trans_le (hxmin_le i)) Finset.univ_nonempty
    linarith
  have hSneg_le_xmin : (1 / (n : ℝ)) * Sneg ≤ Real.exp (-θ * xmin) := by
    rw [one_div, inv_mul_le_iff₀ hn]
    calc Sneg ≤ ∑ _i : Fin n, Real.exp (-θ * xmin) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (by nlinarith [hxmin_le i])
      _ = (n : ℝ) * Real.exp (-θ * xmin) := by simp
  by_cases hcase2 : (1 / (n : ℝ)) * Sneg ≤
      (1 / 2) * Real.exp (-θ * xmin) + (1 / (2 * (n : ℝ))) * Spos
  · have h1 : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / 2) * ((1 / (n : ℝ)) * Sneg) := by
      have : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / (2 * (n : ℝ))) * Sneg :=
        mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hSneg_nn
      linarith [show (1 / (2 * (n : ℝ))) * Sneg = (1 / 2) * ((1 / (n : ℝ)) * Sneg) by ring]
    linarith [mul_le_mul_of_nonneg_left hSneg_le_xmin (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / (2 * (n : ℝ))) * Spos = (1 / 2) * ((1 / (n : ℝ)) * Spos) by ring]
  · push Not at hcase2
    let Ipos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 ≤ x i
    let Ineg : Finset (Fin n) := Finset.univ.filter fun i ↦ x i < 0
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext i; simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt 0 (x i)
    have hcard_sum : Ipos.card + Ineg.card = n := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    by_cases hcase1 : (n : ℝ) / 4 ≤ (Ipos.card : ℝ)
    · have hSneg_split : Sneg ≤ (Ipos.card : ℝ) + (Ineg.card : ℝ) * Real.exp (-θ * xmin) := by
        have h1 : ∑ i ∈ Ipos, Real.exp (-θ * x i) ≤ (Ipos.card : ℝ) := by
          calc ∑ i ∈ Ipos, Real.exp (-θ * x i) ≤ ∑ _i ∈ Ipos, (1 : ℝ) :=
                Finset.sum_le_sum fun i hi ↦ Real.exp_le_one_iff.mpr
                  (by nlinarith [(Finset.mem_filter.mp hi).2])
            _ = (Ipos.card : ℝ) := by simp
        have h2 : ∑ i ∈ Ineg, Real.exp (-θ * x i) ≤ (Ineg.card : ℝ) * Real.exp (-θ * xmin) := by
          calc ∑ i ∈ Ineg, Real.exp (-θ * x i) ≤ ∑ _i ∈ Ineg, Real.exp (-θ * xmin) :=
                Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by nlinarith [hxmin_le i])
            _ = (Ineg.card : ℝ) * Real.exp (-θ * xmin) := by simp
        have heq : Sneg = (∑ i ∈ Ipos, Real.exp (-θ * x i)) + ∑ i ∈ Ineg, Real.exp (-θ * x i) := by
          dsimp only [Sneg]; rw [← hunion, Finset.sum_union hdisj]
        linarith
      have hcard_real : (Ineg.card : ℝ) = (n : ℝ) - (Ipos.card : ℝ) := by
        have h : (Ipos.card : ℝ) + (Ineg.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_sum
        linarith
      have hdiv : -Real.exp (-θ * xmin) + (1 / (n : ℝ)) * Sneg ≤
          ((Ipos.card : ℝ) / (n : ℝ)) * (1 - Real.exp (-θ * xmin)) := by
        have hm := mul_le_mul_of_nonneg_left hSneg_split (one_div_nonneg.mpr hn.le)
        rw [hcard_real] at hm
        have hid : -Real.exp (-θ * xmin) +
            (1 / (n : ℝ)) * ((Ipos.card : ℝ) + ((n : ℝ) - (Ipos.card : ℝ)) * Real.exp (-θ * xmin)) =
            ((Ipos.card : ℝ) / (n : ℝ)) * (1 - Real.exp (-θ * xmin)) := by
          field_simp [hn.ne']; ring
        linarith
      have h1m_le : 1 - Real.exp (-θ * xmin) ≤ 0 := by
        have : 1 ≤ Real.exp (-θ * xmin) := Real.one_le_exp (by nlinarith)
        linarith
      have hquarter : (1 : ℝ) / 4 ≤ (Ipos.card : ℝ) / (n : ℝ) :=
        (div_le_div_iff₀ four_pos hn).mpr (by linarith)
      have hmul_q : ((Ipos.card : ℝ) / (n : ℝ)) * (1 - Real.exp (-θ * xmin)) ≤
          (1 / 4) * (1 - Real.exp (-θ * xmin)) :=
        mul_le_mul_of_nonpos_right hquarter h1m_le
      have hSpos_half : (1 / (2 * (n : ℝ))) * Spos ≤ (1 / (n : ℝ)) * Spos :=
        mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) hn]; linarith) hSpos_nn
      have hSneg_q : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / 4) * Real.exp (-θ * xmin) := by
        have := mul_le_mul_of_nonneg_left hSneg_le_xmin (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith [show (1 / 4 : ℝ) * ((1 / (n : ℝ)) * Sneg) = (1 / (4 * (n : ℝ))) * Sneg by ring]
      linarith
    · push Not at hcase1
      have hIpos_ne : Ipos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall_neg : ∀ i : Fin n, x i < 0 := fun i ↦ by
          have : i ∉ Ipos := by simp [hemp]
          simpa [Ipos] using this
        have hsum_neg : ∑ i : Fin n, x i < 0 :=
          Finset.sum_neg (fun i _ ↦ hall_neg i) Finset.univ_nonempty
        linarith
      have hIpos_pos : 1 ≤ Ipos.card := Finset.card_pos.mpr hIpos_ne
      have h4Ipos : 4 * Ipos.card < n := by
        have : (4 : ℝ) * (Ipos.card : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      have hn_half_le : n / 2 ≤ Ineg.card := by omega
      obtain ⟨Ineg1, hIneg1_sub, hIneg1_card, hIneg1_ord⟩ :=
        exists_subset_card_le_sdiff Ineg x hn_half_le
      let Ineg2 : Finset (Fin n) := Ineg \ Ineg1
      set B : ℝ := ∑ i ∈ Ipos, x i
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hB_neg : ∑ i ∈ Ineg, (-x i) = B := by
        have hsplit : (∑ i ∈ Ipos, x i) + ∑ i ∈ Ineg, x i = 0 := by
          rw [← Finset.sum_union hdisj, hunion, hx]
        rw [Finset.sum_neg_distrib]; linarith
      have hxj_bound {j : Fin n} (hj : j ∈ Ineg2) : -x j ≤ 2 * B / (n : ℝ) := by
        obtain ⟨hj_neg, hj_not1⟩ := Finset.mem_sdiff.mp hj
        let J : Finset (Fin n) := insert j Ineg1
        have hJ_sub : J ⊆ Ineg := Finset.insert_subset_iff.mpr ⟨hj_neg, hIneg1_sub⟩
        have hJ_card : J.card = n / 2 + 1 :=
          Finset.card_insert_of_notMem hj_not1 ▸ congrArg (· + 1) hIneg1_card
        have hn_lt_2J : (n : ℝ) / 2 ≤ (J.card : ℝ) := by
          rw [div_le_iff₀ two_pos]
          have : n ≤ J.card * 2 := by omega
          exact_mod_cast this
        have hxj_nn : 0 ≤ -x j := by linarith [(Finset.mem_filter.mp hj_neg).2]
        have hsum_J : (J.card : ℝ) * (-x j) ≤ B := by
          calc (J.card : ℝ) * (-x j)
              = ∑ _i ∈ J, (-x j) := by simp
            _ ≤ ∑ i ∈ J, (-x i) := Finset.sum_le_sum fun i hi ↦ by
                rcases Finset.mem_insert.mp hi with rfl | hi1
                · exact le_rfl
                · linarith [hIneg1_ord i hi1 j hj]
            _ ≤ ∑ i ∈ Ineg, (-x i) := Finset.sum_le_sum_of_subset_of_nonneg hJ_sub
                fun i hi _ ↦ by linarith [(Finset.mem_filter.mp hi).2]
            _ = B := hB_neg
        have hprod : ((n : ℝ) / 2) * (-x j) ≤ B :=
          (mul_le_mul_of_nonneg_right hn_lt_2J hxj_nn).trans hsum_J
        rw [le_div_iff₀ hn]
        linarith [show ((n : ℝ) / 2) * (-x j) = ((-x j) * (n : ℝ)) / 2 by ring]
      have hIneg1_div : (Ineg1.card : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn two_pos]
        have : Ineg1.card * 2 ≤ 1 * n := by omega
        exact_mod_cast this
      have hIneg2_div : (Ineg2.card : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn two_pos]
        have hcd : Ineg2.card = Ineg.card - Ineg1.card := Finset.card_sdiff_of_subset hIneg1_sub
        have : Ineg2.card * 2 ≤ 1 * n := by omega
        exact_mod_cast this
      have hSneg_case3 : (1 / (n : ℝ)) * Sneg ≤
          1 / 4 + (1 / 2) * Real.exp (2 * θ * B / (n : ℝ)) + (1 / 2) * Real.exp (-θ * xmin) := by
        have h1 : ∑ i ∈ Ipos, Real.exp (-θ * x i) ≤ (n : ℝ) / 4 := by
          calc ∑ i ∈ Ipos, Real.exp (-θ * x i) ≤ ∑ _i ∈ Ipos, (1 : ℝ) :=
                Finset.sum_le_sum fun i hi ↦ Real.exp_le_one_iff.mpr
                  (by nlinarith [(Finset.mem_filter.mp hi).2])
            _ = (Ipos.card : ℝ) := by simp
            _ ≤ (n : ℝ) / 4 := hcase1.le
        have h2 : ∑ i ∈ Ineg2, Real.exp (-θ * x i) ≤
            (Ineg2.card : ℝ) * Real.exp (2 * θ * B / (n : ℝ)) := by
          calc ∑ i ∈ Ineg2, Real.exp (-θ * x i)
              ≤ ∑ _i ∈ Ineg2, Real.exp (2 * θ * B / (n : ℝ)) := Finset.sum_le_sum fun j hj ↦
                Real.exp_le_exp.mpr (by
                  have hmul := mul_le_mul_of_nonneg_left (hxj_bound hj) hθ.le
                  linarith [show θ * (2 * B / (n : ℝ)) = 2 * θ * B / (n : ℝ) by ring])
            _ = (Ineg2.card : ℝ) * Real.exp (2 * θ * B / (n : ℝ)) := by simp
        have h3 : ∑ i ∈ Ineg1, Real.exp (-θ * x i) ≤
            (Ineg1.card : ℝ) * Real.exp (-θ * xmin) := by
          calc ∑ i ∈ Ineg1, Real.exp (-θ * x i) ≤ ∑ _i ∈ Ineg1, Real.exp (-θ * xmin) :=
                Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by nlinarith [hxmin_le i])
            _ = (Ineg1.card : ℝ) * Real.exp (-θ * xmin) := by simp
        have hpart : Sneg = (∑ i ∈ Ipos, Real.exp (-θ * x i)) +
            (∑ i ∈ Ineg2, Real.exp (-θ * x i)) + ∑ i ∈ Ineg1, Real.exp (-θ * x i) := by
          dsimp only [Sneg, Ineg2]
          rw [← hunion, Finset.sum_union hdisj, ← Finset.sum_sdiff hIneg1_sub, add_assoc]
        rw [one_div, inv_mul_le_iff₀ hn]
        have h2' : (Ineg2.card : ℝ) * Real.exp (2 * θ * B / (n : ℝ)) ≤
            ((n : ℝ) / 2) * Real.exp (2 * θ * B / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp hIneg2_div |>.trans_eq (by ring))
            (Real.exp_pos _).le
        have h3' : (Ineg1.card : ℝ) * Real.exp (-θ * xmin) ≤
            ((n : ℝ) / 2) * Real.exp (-θ * xmin) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp hIneg1_div |>.trans_eq (by ring))
            (Real.exp_pos _).le
        linarith
      have hexp_le_six : Real.exp (2 * θ * B / (n : ℝ)) ≤ 6 := by
        by_cases hθB : θ * B ≤ (n : ℝ) / 2
        · have harg : 2 * θ * B / (n : ℝ) ≤ 1 := (div_le_one hn).mpr (by linarith)
          have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
          have hexp1 : Real.exp 1 ≤ 6 := by
            have heq1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
              rw [← Real.exp_add]; norm_num
            rw [heq1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr harg).trans hexp1
        · push Not at hθB
          have hjensen : ((n : ℝ) / 4) * Real.exp (4 * θ * B / (n : ℝ)) ≤ Spos := by
            have hj1 := card_mul_exp_div_le_sum_exp Ipos hIpos_ne (fun i ↦ θ * x i)
            rw [← Finset.mul_sum] at hj1
            have hIp_pos : (0 : ℝ) < (Ipos.card : ℝ) := Nat.cast_pos.mpr hIpos_pos
            set c : ℝ := 4 * θ * B / (n : ℝ)
            set u : ℝ := (n : ℝ) / (4 * (Ipos.card : ℝ))
            have hc_gt2 : 2 < c := by
              dsimp only [c]; rw [lt_div_iff₀ hn]; linarith
            have hu_gt1 : 1 < u := by
              dsimp only [u]; rw [one_lt_div (by positivity)]; linarith
            have hexp_u : u ≤ Real.exp ((θ * B) / (Ipos.card : ℝ) - c) := by
              have harg_ge : 2 * (u - 1) ≤ (θ * B) / (Ipos.card : ℝ) - c := by
                have hid : (θ * B) / (Ipos.card : ℝ) - c = c * (u - 1) := by
                  dsimp only [c, u]; field_simp [hn.ne', hIp_pos.ne']
                rw [hid]; nlinarith
              calc u ≤ 2 * (u - 1) + 1 := by linarith
                _ ≤ Real.exp (2 * (u - 1)) := Real.add_one_le_exp _
                _ ≤ Real.exp ((θ * B) / (Ipos.card : ℝ) - c) := Real.exp_le_exp.mpr harg_ge
            have hstep : ((n : ℝ) / 4) * Real.exp c ≤
                (Ipos.card : ℝ) * Real.exp ((θ * B) / (Ipos.card : ℝ)) := by
              have hm := mul_le_mul_of_nonneg_left hexp_u
                (mul_nonneg hIp_pos.le (Real.exp_pos c).le)
              have hlhs : (Ipos.card : ℝ) * Real.exp c * u = ((n : ℝ) / 4) * Real.exp c := by
                dsimp only [u]; field_simp [hIp_pos.ne']
              have hrhs : (Ipos.card : ℝ) * Real.exp c *
                  Real.exp ((θ * B) / (Ipos.card : ℝ) - c) =
                  (Ipos.card : ℝ) * Real.exp ((θ * B) / (Ipos.card : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
              linarith
            exact hstep.trans (hj1.trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ Ipos) fun _ _ _ ↦ (Real.exp_pos _).le))
          set E : ℝ := Real.exp (2 * θ * B / (n : ℝ))
          have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
          have hE_sq : Real.exp (4 * θ * B / (n : ℝ)) = E ^ 2 := by
            dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; ring
          have hSpos_div : (1 / 8) * E ^ 2 ≤ (1 / (2 * (n : ℝ))) * Spos := by
            have hm := mul_le_mul_of_nonneg_left hjensen
              (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
            rw [hE_sq] at hm
            linarith [show (1 / (2 * (n : ℝ))) * (((n : ℝ) / 4) * E ^ 2) = (1 / 8) * E ^ 2 by
              field_simp [hn.ne']; ring]
          nlinarith
      have hSneg_le4 : (1 / (n : ℝ)) * Sneg ≤ 4 + (1 / 2) * Real.exp (-θ * xmin) := by linarith
      have hSpos_half : (1 / (2 * (n : ℝ))) * Spos ≤ (1 / (n : ℝ)) * Spos :=
        mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) hn]; linarith) hSpos_nn
      have hSneg_q : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / 2) * Real.exp (-θ * xmin) := by
        have h1 : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / 2) * ((1 / (n : ℝ)) * Sneg) := by
          have : (1 / (4 * (n : ℝ))) * Sneg ≤ (1 / (2 * (n : ℝ))) * Sneg :=
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hSneg_nn
          linarith [show (1 / (2 * (n : ℝ))) * Sneg = (1 / 2) * ((1 / (n : ℝ)) * Sneg) by ring]
        linarith [mul_le_mul_of_nonneg_left hSneg_le_xmin (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith

/-! ### 3. Generator Drift Bounds for `jsqVPerp`, `jsqUPerp`, and `jsqWPerp` -/

private lemma exp_neg_div_sub_one_div_le {n : ℕ} [NeZero n] {θ : ℝ} (hθ : 0 < θ) :
    (Real.exp (-θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ)) ≤ -1 / (n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set r : ℝ := Real.exp (-θ / (n : ℝ))
  have hr_le1 : r ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hrn : r ^ n = Real.exp (-θ) := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hn.ne']
  have hgeom : 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by
    have htel : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
      have h := geom_sum_mul_neg r n; linarith
    rw [← htel]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc ∑ k ∈ Finset.range n, r ^ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hr_nn hr_le1
      _ = (n : ℝ) := by simp
  rw [div_le_iff₀ h1m, ← hrn]
  have hm := (div_le_iff₀ hn).mpr (by linarith : 1 - r ^ n ≤ (1 - r) * (n : ℝ))
  linarith [show (-1 / (n : ℝ)) * (1 - r ^ n) = -((1 - r ^ n) / (n : ℝ)) by ring]

private lemma exp_div_sub_one_div_le {n : ℕ} [NeZero n] {θ : ℝ} (hθ : 0 < θ) :
    (Real.exp (θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ)) ≤ (1 / (n : ℝ)) * Real.exp θ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set s : ℝ := Real.exp (θ / (n : ℝ))
  have hs_ge1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have hsn : s ^ n = Real.exp θ := by
    dsimp only [s]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hn.ne']
  have hprod : (1 - Real.exp (-θ)) * Real.exp θ = s ^ n - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, hsn]
  have hgeom : (n : ℝ) * (s - 1) ≤ s ^ n - 1 := by
    rw [← geom_sum_mul s n]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range n, s ^ k := Finset.sum_le_sum fun k _ ↦ one_le_pow₀ hs_ge1
  rw [div_le_iff₀ h1m]
  have hm : s - 1 ≤ (1 / (n : ℝ)) * (s ^ n - 1) := by
    rw [one_div, le_inv_mul_iff₀ hn]; linarith
  rw [← hprod] at hm
  linarith [show (1 / (n : ℝ)) * Real.exp θ * (1 - Real.exp (-θ)) =
    (1 / (n : ℝ)) * ((1 - Real.exp (-θ)) * Real.exp θ) by ring]

private lemma exp_sub_one_le_mul_exp (θ : ℝ) : Real.exp θ - 1 ≤ θ * Real.exp θ := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-θ)) (Real.exp_pos θ).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- **Upper-tail perpendicular drift bound**: for `0 ≤ lam`, `0 ≤ mu`, `lam ≤ n * mu`, and `θ > 0`,
`(1 / (1 - exp(-θ))) * jsqDriftOp lam mu (jsqVPerp θ) q ≤`
`2 n mu exp θ + (-lam / n + mu θ exp θ) * jsqVPerp θ q`. -/
theorem jsqDriftOp_jsqVPerp_le {n : ℕ} [NeZero n] {lam mu θ : ℝ}
    (hlam0 : 0 ≤ lam) (hmu0 : 0 ≤ mu) (hstab : lam ≤ (n : ℝ) * mu) (hθ : 0 < θ)
    (q : Fin n → ℕ) :
    (1 / (1 - Real.exp (-θ))) * jsqDriftOp lam mu (jsqVPerp θ) q ≤
      2 * (n : ℝ) * mu * Real.exp θ +
        (-lam / (n : ℝ) + mu * θ * Real.exp θ) * jsqVPerp θ q := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have harr_step {k : Fin n} (hk : k ∈ jsqArgmin q) :
      jsqVPerp θ (q + Pi.single k 1) - jsqVPerp θ q =
        (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) * Real.exp (θ * jsqPerpMin q) +
          (Real.exp (-θ / (n : ℝ)) - 1) * jsqVPerp θ q := by
    simp only [jsqVPerp_def, ← Finset.sum_sub_distrib]
    have hpt (i : Fin n) :
        Real.exp (θ * jsqPerp (q + Pi.single k 1) i) - Real.exp (θ * jsqPerp q i) =
          (if i = k then (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) * Real.exp (θ * jsqPerp q i)
            else 0) + (Real.exp (-θ / (n : ℝ)) - 1) * Real.exp (θ * jsqPerp q i) := by
      rw [jsqPerp_add_single]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]
        rw [show θ * (jsqPerp q i + 1 - 1 / (n : ℝ)) =
          θ + (-θ / (n : ℝ)) + θ * jsqPerp q i by ring, Real.exp_add, Real.exp_add]; ring
      · simp only [hik, ↓reduceIte, add_zero, zero_add]
        rw [show θ * (jsqPerp q i - 1 / (n : ℝ)) = (-θ / (n : ℝ)) + θ * jsqPerp q i by ring,
          Real.exp_add]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp [jsqPerp_eq_jsqPerpMin_of_mem_jsqArgmin hk]
  have hdep_step (j : Fin n) :
      (if 0 < q j then jsqVPerp θ (q - Pi.single j 1) - jsqVPerp θ q else 0) ≤
        (1 - Real.exp (-θ)) + (Real.exp (-θ) - 1) * Real.exp (θ * jsqPerp q j) +
          (Real.exp (θ / (n : ℝ)) - 1) * jsqVPerp θ q := by
    have hexp_div_ge1 : 1 ≤ Real.exp (θ / (n : ℝ)) := Real.one_le_exp (by positivity)
    split_ifs with hj
    · have hid : jsqVPerp θ (q - Pi.single j 1) - jsqVPerp θ q =
          (Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) * Real.exp (θ * jsqPerp q j) +
            (Real.exp (θ / (n : ℝ)) - 1) * jsqVPerp θ q := by
        simp only [jsqVPerp_def, ← Finset.sum_sub_distrib]
        have hpt (i : Fin n) :
            Real.exp (θ * jsqPerp (q - Pi.single j 1) i) - Real.exp (θ * jsqPerp q i) =
              (if i = j then (Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) *
                Real.exp (θ * jsqPerp q i) else 0) +
                (Real.exp (θ / (n : ℝ)) - 1) * Real.exp (θ * jsqPerp q i) := by
          rw [jsqPerp_sub_single hj]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            rw [show θ * (jsqPerp q i - 1 + 1 / (n : ℝ)) =
              (-θ) + (θ / (n : ℝ)) + θ * jsqPerp q i by ring, Real.exp_add, Real.exp_add]; ring
          · simp only [hij, ↓reduceIte, sub_zero, zero_add]
            rw [show θ * (jsqPerp q i + 1 / (n : ℝ)) = (θ / (n : ℝ)) + θ * jsqPerp q i by ring,
              Real.exp_add]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_ite_eq' Finset.univ j]; simp
      rw [hid]
      have hneg : (Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) ≤ (Real.exp (-θ) - 1) * 1 :=
        mul_le_mul_of_nonpos_left hexp_div_ge1 (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (θ * jsqPerp q j)).le
      linarith
    · have hqj0 : q j = 0 := by omega
      have hexp_le1 : Real.exp (θ * jsqPerp q j) ≤ 1 := by
        rw [jsqPerp_eq_neg_jsqAvg_of_eq_zero hqj0]
        exact Real.exp_le_one_iff.mpr (by nlinarith [jsqAvg_nonneg q])
      have h1 : 0 ≤ (1 - Real.exp (-θ)) + (Real.exp (-θ) - 1) * Real.exp (θ * jsqPerp q j) := by
        nlinarith
      have h2 : 0 ≤ (Real.exp (θ / (n : ℝ)) - 1) * jsqVPerp θ q :=
        mul_nonneg (by linarith) (jsqVPerp_nonneg θ q)
      linarith
  have harr_sum : (lam / ((jsqArgmin q).card : ℝ)) *
      (∑ k ∈ jsqArgmin q, (jsqVPerp θ (q + Pi.single k 1) - jsqVPerp θ q)) ≤
      lam * (1 - Real.exp (-θ)) * Real.exp θ +
        lam * (Real.exp (-θ / (n : ℝ)) - 1) * jsqVPerp θ q := by
    rw [Finset.sum_congr rfl fun k hk ↦ harr_step hk, Finset.sum_const, nsmul_eq_mul]
    have hc := hcard.ne'
    rw [show (lam / ((jsqArgmin q).card : ℝ)) *
      (((jsqArgmin q).card : ℝ) * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) *
        Real.exp (θ * jsqPerpMin q) + (Real.exp (-θ / (n : ℝ)) - 1) * jsqVPerp θ q)) =
      lam * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) * Real.exp (θ * jsqPerpMin q) +
        (Real.exp (-θ / (n : ℝ)) - 1) * jsqVPerp θ q) by field_simp]
    have hexp_id : Real.exp θ - 1 = (1 - Real.exp (-θ)) * Real.exp θ := by
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_le1 : Real.exp (-θ / (n : ℝ)) * Real.exp (θ * jsqPerpMin q) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by
        have h1 : -θ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
        have h2 : θ * jsqPerpMin q ≤ 0 := by nlinarith [jsqPerpMin_le_zero q]
        linarith)
    have hm := mul_le_mul_of_nonneg_left hprod_le1
      (mul_nonneg hlam0 (mul_nonneg h1m.le (Real.exp_pos θ).le))
    linarith [show lam * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) *
      Real.exp (θ * jsqPerpMin q)) =
      (lam * (1 - Real.exp (-θ)) * Real.exp θ) *
        (Real.exp (-θ / (n : ℝ)) * Real.exp (θ * jsqPerpMin q)) by rw [hexp_id]; ring]
  have hdep_sum : mu * (∑ j : Fin n, if 0 < q j then
      jsqVPerp θ (q - Pi.single j 1) - jsqVPerp θ q else 0) ≤
      (n : ℝ) * mu * (1 - Real.exp (-θ)) +
        mu * ((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1)) * jsqVPerp θ q := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdep_step j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← jsqVPerp_def] at hs
    have hm := mul_le_mul_of_nonneg_left hs hmu0
    linarith
  have hraw : jsqDriftOp lam mu (jsqVPerp θ) q ≤
      (1 - Real.exp (-θ)) * (lam * Real.exp θ + (n : ℝ) * mu) +
        (lam * (Real.exp (-θ / (n : ℝ)) - 1) +
          mu * ((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1))) * jsqVPerp θ q := by
    rw [jsqDriftOp_def]; linarith
  have hdiv_raw := mul_le_mul_of_nonneg_left hraw (one_div_nonneg.mpr h1m.le)
  have hb1 : lam * ((Real.exp (-θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) ≤ -lam / (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left (exp_neg_div_sub_one_div_le (n := n) hθ) hlam0
    linarith [show lam * (-1 / (n : ℝ)) = -lam / (n : ℝ) by ring]
  have hb2 : ((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1)) /
      (1 - Real.exp (-θ)) ≤ θ * Real.exp θ := by
    have hsplit : ((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1)) /
        (1 - Real.exp (-θ)) = -1 + (n : ℝ) * ((Real.exp (θ / (n : ℝ)) - 1) /
          (1 - Real.exp (-θ))) := by field_simp [h1m.ne']; ring
    rw [hsplit]
    have hm := mul_le_mul_of_nonneg_left (exp_div_sub_one_div_le (n := n) hθ) hn.le
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * Real.exp θ) = Real.exp θ := by field_simp [hn.ne']
    linarith [exp_sub_one_le_mul_exp θ]
  have hc_le : lam * Real.exp θ + (n : ℝ) * mu ≤ 2 * (n : ℝ) * mu * Real.exp θ := by
    have hexp_ge1 : 1 ≤ Real.exp θ := Real.one_le_exp hθ.le
    nlinarith
  have hV_nn := jsqVPerp_nonneg θ q
  have h1m_ne := h1m.ne'
  have hrew : (1 / (1 - Real.exp (-θ))) *
      ((1 - Real.exp (-θ)) * (lam * Real.exp θ + (n : ℝ) * mu) +
        (lam * (Real.exp (-θ / (n : ℝ)) - 1) +
          mu * ((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1))) * jsqVPerp θ q) =
      (lam * Real.exp θ + (n : ℝ) * mu) +
        (lam * ((Real.exp (-θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) +
          mu * (((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1)) /
            (1 - Real.exp (-θ)))) * jsqVPerp θ q := by
    field_simp
  rw [hrew] at hdiv_raw
  have hcoeff : (lam * ((Real.exp (-θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) +
      mu * (((Real.exp (-θ) - 1) + (n : ℝ) * (Real.exp (θ / (n : ℝ)) - 1)) /
        (1 - Real.exp (-θ)))) * jsqVPerp θ q ≤
      (-lam / (n : ℝ) + mu * θ * Real.exp θ) * jsqVPerp θ q :=
    mul_le_mul_of_nonneg_right (by nlinarith) hV_nn
  linarith

/-- **Lower-tail perpendicular drift bound**: for `0 ≤ lam`, `0 ≤ mu`, `lam ≤ n * mu`, and `θ > 0`,
`(1 / (1 - exp(-θ))) * jsqDriftOp lam mu (jsqUPerp θ) q ≤`
`-lam * exp(-θ * jsqPerpMin q) + (lam / n + 2 * mu * θ * exp θ) * jsqUPerp θ q`. -/
theorem jsqDriftOp_jsqUPerp_le {n : ℕ} [NeZero n] {lam mu θ : ℝ}
    (hlam0 : 0 ≤ lam) (hmu0 : 0 ≤ mu) (hstab : lam ≤ (n : ℝ) * mu) (hθ : 0 < θ)
    (q : Fin n → ℕ) :
    (1 / (1 - Real.exp (-θ))) * jsqDriftOp lam mu (jsqUPerp θ) q ≤
      -lam * Real.exp (-θ * jsqPerpMin q) +
        (lam / (n : ℝ) + 2 * mu * θ * Real.exp θ) * jsqUPerp θ q := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have harr_step {k : Fin n} (hk : k ∈ jsqArgmin q) :
      jsqUPerp θ (q + Pi.single k 1) - jsqUPerp θ q =
        (Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) * Real.exp (-θ * jsqPerpMin q) +
          (Real.exp (θ / (n : ℝ)) - 1) * jsqUPerp θ q := by
    simp only [jsqUPerp_def, ← Finset.sum_sub_distrib]
    have hpt (i : Fin n) :
        Real.exp (-θ * jsqPerp (q + Pi.single k 1) i) - Real.exp (-θ * jsqPerp q i) =
          (if i = k then (Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) *
            Real.exp (-θ * jsqPerp q i) else 0) +
            (Real.exp (θ / (n : ℝ)) - 1) * Real.exp (-θ * jsqPerp q i) := by
      rw [jsqPerp_add_single]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]
        rw [show -θ * (jsqPerp q i + 1 - 1 / (n : ℝ)) =
          (-θ) + (θ / (n : ℝ)) + (-θ * jsqPerp q i) by ring, Real.exp_add, Real.exp_add]; ring
      · simp only [hik, ↓reduceIte, add_zero, zero_add]
        rw [show -θ * (jsqPerp q i - 1 / (n : ℝ)) = (θ / (n : ℝ)) + (-θ * jsqPerp q i) by ring,
          Real.exp_add]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp [jsqPerp_eq_jsqPerpMin_of_mem_jsqArgmin hk]
  have hdep_step (j : Fin n) :
      (if 0 < q j then jsqUPerp θ (q - Pi.single j 1) - jsqUPerp θ q else 0) ≤
        (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) * Real.exp (-θ * jsqPerp q j) +
          (Real.exp (-θ / (n : ℝ)) - 1) * jsqUPerp θ q := by
    split_ifs with hj
    · refine le_of_eq ?_
      simp only [jsqUPerp_def, ← Finset.sum_sub_distrib]
      have hpt (i : Fin n) :
          Real.exp (-θ * jsqPerp (q - Pi.single j 1) i) - Real.exp (-θ * jsqPerp q i) =
            (if i = j then (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) *
              Real.exp (-θ * jsqPerp q i) else 0) +
              (Real.exp (-θ / (n : ℝ)) - 1) * Real.exp (-θ * jsqPerp q i) := by
        rw [jsqPerp_sub_single hj]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          rw [show -θ * (jsqPerp q i - 1 + 1 / (n : ℝ)) =
            θ + (-θ / (n : ℝ)) + (-θ * jsqPerp q i) by ring, Real.exp_add, Real.exp_add]; ring
        · simp only [hij, ↓reduceIte, sub_zero, zero_add]
          rw [show -θ * (jsqPerp q i + 1 / (n : ℝ)) = (-θ / (n : ℝ)) + (-θ * jsqPerp q i) by ring,
            Real.exp_add]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_ite_eq' Finset.univ j]; simp
    · have hqj0 : q j = 0 := by omega
      rw [jsqPerp_eq_jsqPerpMin_of_eq_zero hqj0]
      have hU_le : jsqUPerp θ q ≤ (n : ℝ) * Real.exp (-θ * jsqPerpMin q) := by
        rw [jsqUPerp_def]
        calc ∑ i : Fin n, Real.exp (-θ * jsqPerp q i)
            ≤ ∑ _i : Fin n, Real.exp (-θ * jsqPerpMin q) := Finset.sum_le_sum fun i _ ↦
              Real.exp_le_exp.mpr (by nlinarith [jsqPerpMin_le_jsqPerp q i])
          _ = (n : ℝ) * Real.exp (-θ * jsqPerpMin q) := by simp
      have hexp_neg_le1 : Real.exp (-θ / (n : ℝ)) - 1 ≤ 0 := by
        have hle0 : -θ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
        have hexp1 : Real.exp (-θ / (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr hle0
        linarith
      have hmul_U := mul_le_mul_of_nonpos_left hU_le hexp_neg_le1
      set s : ℝ := Real.exp (θ / (n : ℝ))
      have hs_ge1 : 1 ≤ s := Real.one_le_exp (by positivity)
      have hs_pos : 0 < s := by positivity
      have hsn : s ^ n = Real.exp θ := by
        dsimp only [s]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hn.ne']
      have hsinv : Real.exp (-θ / (n : ℝ)) = s⁻¹ := by
        dsimp only [s]; rw [neg_div, Real.exp_neg]
      have hgeom : 0 ≤ (s ^ n - 1) - (n : ℝ) * (s - 1) := by
        rw [sub_nonneg, ← geom_sum_mul s n]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        calc (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Finset.range n, s ^ k := Finset.sum_le_sum fun k _ ↦ one_le_pow₀ hs_ge1
      have hpoly_nn : 0 ≤ (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
          (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1) := by
        rw [← hsn, hsinv]
        have hid : (s ^ n - 1) * s⁻¹ + (n : ℝ) * (s⁻¹ - 1) =
            s⁻¹ * ((s ^ n - 1) - (n : ℝ) * (s - 1)) := by field_simp [hs_pos.ne']; ring
        rw [hid]; exact mul_nonneg (inv_nonneg.mpr hs_pos.le) hgeom
      have hprod_nn := mul_nonneg hpoly_nn (Real.exp_pos (-θ * jsqPerpMin q)).le
      linarith
  have harr_sum : (lam / ((jsqArgmin q).card : ℝ)) *
      (∑ k ∈ jsqArgmin q, (jsqUPerp θ (q + Pi.single k 1) - jsqUPerp θ q)) ≤
      -lam * (1 - Real.exp (-θ)) * Real.exp (-θ * jsqPerpMin q) +
        lam * (Real.exp (θ / (n : ℝ)) - 1) * jsqUPerp θ q := by
    rw [Finset.sum_congr rfl fun k hk ↦ harr_step hk, Finset.sum_const, nsmul_eq_mul]
    have hc := hcard.ne'
    rw [show (lam / ((jsqArgmin q).card : ℝ)) *
      (((jsqArgmin q).card : ℝ) * ((Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) *
        Real.exp (-θ * jsqPerpMin q) + (Real.exp (θ / (n : ℝ)) - 1) * jsqUPerp θ q)) =
      lam * ((Real.exp (-θ) - 1) * Real.exp (θ / (n : ℝ)) * Real.exp (-θ * jsqPerpMin q) +
        (Real.exp (θ / (n : ℝ)) - 1) * jsqUPerp θ q) by field_simp]
    have hexp_ge1 : 1 ≤ Real.exp (θ / (n : ℝ)) := Real.one_le_exp (by positivity)
    have hm := mul_le_mul_of_nonneg_left hexp_ge1
      (mul_nonneg hlam0 (mul_nonneg h1m.le (Real.exp_pos (-θ * jsqPerpMin q)).le))
    linarith
  have hdep_sum : mu * (∑ j : Fin n, if 0 < q j then
      jsqUPerp θ (q - Pi.single j 1) - jsqUPerp θ q else 0) ≤
      mu * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
        (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1)) * jsqUPerp θ q := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdep_step j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← jsqUPerp_def] at hs
    have hm := mul_le_mul_of_nonneg_left hs hmu0
    linarith
  have hraw : jsqDriftOp lam mu (jsqUPerp θ) q ≤
      -lam * (1 - Real.exp (-θ)) * Real.exp (-θ * jsqPerpMin q) +
        (lam * (Real.exp (θ / (n : ℝ)) - 1) +
          mu * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
            (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1))) * jsqUPerp θ q := by
    rw [jsqDriftOp_def]; linarith
  have hdiv_raw := mul_le_mul_of_nonneg_left hraw (one_div_nonneg.mpr h1m.le)
  have hb1 : lam * ((Real.exp (θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) ≤
      lam / (n : ℝ) + mu * θ * Real.exp θ := by
    have hm := mul_le_mul_of_nonneg_left (exp_div_sub_one_div_le (n := n) hθ) hlam0
    have hlam_div : lam / (n : ℝ) ≤ mu := (div_le_iff₀ hn).mpr (by linarith)
    have hexp_ge0 : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ.le]
    have hprod : (lam / (n : ℝ)) * (Real.exp θ - 1) ≤ mu * (θ * Real.exp θ) :=
      (mul_le_mul_of_nonneg_right hlam_div hexp_ge0).trans
        (mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp θ) hmu0)
    linarith [show lam * ((1 / (n : ℝ)) * Real.exp θ) =
      lam / (n : ℝ) + (lam / (n : ℝ)) * (Real.exp θ - 1) by ring]
  have hb2 : ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
      (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1)) / (1 - Real.exp (-θ)) ≤ θ * Real.exp θ := by
    have hexp_id : (Real.exp θ - 1) / (1 - Real.exp (-θ)) = Real.exp θ := by
      rw [div_eq_iff h1m.ne', mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : (Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) / (1 - Real.exp (-θ)) ≤ Real.exp θ := by
      rw [mul_div_right_comm, hexp_id]
      exact mul_le_of_le_one_right (Real.exp_pos θ).le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le))
    have h2 : (n : ℝ) * ((Real.exp (-θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) ≤ -1 := by
      have hm := mul_le_mul_of_nonneg_left (exp_neg_div_sub_one_div_le (n := n) hθ) hn.le
      have hcancel : (n : ℝ) * (-1 / (n : ℝ)) = -1 := by field_simp [hn.ne']
      linarith
    rw [add_div, mul_div_assoc (n : ℝ)]
    linarith [exp_sub_one_le_mul_exp θ]
  have hU_nn := jsqUPerp_nonneg θ q
  have h1m_ne := h1m.ne'
  have hrew : (1 / (1 - Real.exp (-θ))) *
      (-lam * (1 - Real.exp (-θ)) * Real.exp (-θ * jsqPerpMin q) +
        (lam * (Real.exp (θ / (n : ℝ)) - 1) +
          mu * ((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
            (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1))) * jsqUPerp θ q) =
      -lam * Real.exp (-θ * jsqPerpMin q) +
        (lam * ((Real.exp (θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) +
          mu * (((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
            (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1)) / (1 - Real.exp (-θ)))) * jsqUPerp θ q := by
    field_simp
  rw [hrew] at hdiv_raw
  have hcoeff : (lam * ((Real.exp (θ / (n : ℝ)) - 1) / (1 - Real.exp (-θ))) +
      mu * (((Real.exp θ - 1) * Real.exp (-θ / (n : ℝ)) +
        (n : ℝ) * (Real.exp (-θ / (n : ℝ)) - 1)) / (1 - Real.exp (-θ)))) * jsqUPerp θ q ≤
      (lam / (n : ℝ) + 2 * mu * θ * Real.exp θ) * jsqUPerp θ q :=
    mul_le_mul_of_nonneg_right (by nlinarith) hU_nn
  linarith

private lemma inf'_jsqPerp_eq_jsqPerpMin {n : ℕ} [NeZero n] (q : Fin n → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (jsqPerp q) = jsqPerpMin q := by
  obtain ⟨i₀, hi₀⟩ := jsqArgmin_nonempty q
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ jsqPerpMin_le_jsqPerp q i)
  exact (Finset.inf'_le (jsqPerp q) (Finset.mem_univ i₀)).trans_eq
    (jsqPerp_eq_jsqPerpMin_of_mem_jsqArgmin hi₀)

/-- **Combined perpendicular Lyapunov negative-drift inequality**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, and `θ ∈ (0, jsqThetaPerp]`,
`jsqDriftOp lam mu (jsqWPerp θ) q ≤ (1 - exp(-θ)) * (8 n mu - (lam / (8 n)) * jsqWPerp θ q)`. -/
theorem jsqDriftOp_jsqWPerp_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ ∈ Set.Ioc 0 jsqThetaPerp) (q : Fin n → ℕ) :
    jsqDriftOp lam mu (jsqWPerp θ) q ≤
      (1 - Real.exp (-θ)) * (8 * (n : ℝ) * mu - (lam / (8 * (n : ℝ))) * jsqWPerp θ q) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (by linarith [hε.2])
  have hstab : lam ≤ (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
  have hlam_half : (n : ℝ) * mu / 2 ≤ lam := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.2]
  have hθ_le : θ ≤ 1 / 96 := hθ.2.trans_eq jsqThetaPerp_def
  have hexp_le2 : Real.exp θ ≤ 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos θ).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
  have hmuθ : mu * θ ≤ lam / (48 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hθ_le hmu.le
    nlinarith [mul_le_mul_of_nonneg_right hm hn.le]
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hθ.1]))
  have hV := jsqDriftOp_jsqVPerp_le (n := n) hlam_pos.le hmu.le hstab hθ.1 q
  have hU := jsqDriftOp_jsqUPerp_le (n := n) hlam_pos.le hmu.le hstab hθ.1 q
  have hD := jsq_zero_sum_exp_bound (x := jsqPerp q) (sum_jsqPerp_eq_zero q) hθ.1
  rw [inf'_jsqPerp_eq_jsqPerpMin q, ← jsqUPerp_def, ← jsqVPerp_def] at hD
  have hlamD := mul_le_mul_of_nonneg_left hD hlam_pos.le
  have hW_split : jsqDriftOp lam mu (jsqWPerp θ) q =
      jsqDriftOp lam mu (jsqVPerp θ) q + jsqDriftOp lam mu (jsqUPerp θ) q := by
    rw [show jsqWPerp θ = fun x ↦ jsqVPerp θ x + jsqUPerp θ x from funext (jsqWPerp_def θ)]
    exact jsqDriftOp_add lam mu (jsqVPerp θ) (jsqUPerp θ) q
  have hV_nn := jsqVPerp_nonneg θ q
  have hU_nn := jsqUPerp_nonneg θ q
  have hsum_div : (1 / (1 - Real.exp (-θ))) * jsqDriftOp lam mu (jsqWPerp θ) q ≤
      8 * (n : ℝ) * mu - (lam / (8 * (n : ℝ))) * jsqWPerp θ q := by
    rw [hW_split, mul_add, jsqWPerp_def, mul_add]
    have hc_le : 2 * (n : ℝ) * mu * Real.exp θ + 4 * lam ≤ 8 * (n : ℝ) * mu := by nlinarith
    have hcV : (-(lam / (2 * (n : ℝ))) + mu * θ * Real.exp θ) * jsqVPerp θ q ≤
        -(lam / (8 * (n : ℝ))) * jsqVPerp θ q := by
      refine mul_le_mul_of_nonneg_right ?_ hV_nn
      have h1 : mu * θ * Real.exp θ ≤ 2 * (mu * θ) :=
        (mul_le_mul_of_nonneg_left hexp_le2 (mul_nonneg hmu.le hθ.1.le)).trans_eq (by ring)
      have h2 : 2 * (lam / (48 * (n : ℝ))) - lam / (2 * (n : ℝ)) ≤ -(lam / (8 * (n : ℝ))) := by
        have hpos : 0 ≤ lam / (n : ℝ) := by positivity
        linarith [show 2 * (lam / (48 * (n : ℝ))) = (1 / 24) * (lam / (n : ℝ)) by ring,
          show lam / (2 * (n : ℝ)) = (1 / 2) * (lam / (n : ℝ)) by ring,
          show -(lam / (8 * (n : ℝ))) = -(1 / 8) * (lam / (n : ℝ)) by ring]
      linarith
    have hcU : (-(lam / (4 * (n : ℝ))) + 2 * mu * θ * Real.exp θ) * jsqUPerp θ q ≤
        -(lam / (8 * (n : ℝ))) * jsqUPerp θ q := by
      refine mul_le_mul_of_nonneg_right ?_ hU_nn
      have h1 : 2 * mu * θ * Real.exp θ ≤ 4 * (mu * θ) :=
        (mul_le_mul_of_nonneg_left hexp_le2
          (mul_nonneg (mul_nonneg two_pos.le hmu.le) hθ.1.le)).trans_eq (by ring)
      have h2 : 4 * (lam / (48 * (n : ℝ))) - lam / (4 * (n : ℝ)) ≤ -(lam / (8 * (n : ℝ))) := by
        have hpos : 0 ≤ lam / (n : ℝ) := by positivity
        linarith [show 4 * (lam / (48 * (n : ℝ))) = (1 / 12) * (lam / (n : ℝ)) by ring,
          show lam / (4 * (n : ℝ)) = (1 / 4) * (lam / (n : ℝ)) by ring,
          show -(lam / (8 * (n : ℝ))) = -(1 / 8) * (lam / (n : ℝ)) by ring]
      linarith
    rw [add_mul, neg_div] at hV
    rw [add_mul] at hU
    rw [add_mul, neg_mul] at hcV hcU
    rw [neg_mul] at hV
    have hlamD_exp : lam * (-Real.exp (-θ * jsqPerpMin q) + (1 / (n : ℝ)) * jsqUPerp θ q -
        (1 / (n : ℝ)) * jsqVPerp θ q) =
        -lam * Real.exp (-θ * jsqPerpMin q) + (lam / (n : ℝ)) * jsqUPerp θ q -
          (lam / (n : ℝ)) * jsqVPerp θ q := by ring
    have hlamD_rhs : lam * (4 - (1 / (4 * (n : ℝ))) * jsqUPerp θ q -
        (1 / (2 * (n : ℝ))) * jsqVPerp θ q) =
        4 * lam - (lam / (4 * (n : ℝ))) * jsqUPerp θ q -
          (lam / (2 * (n : ℝ))) * jsqVPerp θ q := by ring
    linarith
  have hm := mul_le_mul_of_nonneg_left hsum_div h1m.le
  rwa [← mul_assoc, mul_one_div_cancel h1m.ne', one_mul] at hm

/-! ### 4. Proposition 3: Uniform Finite-Time and Steady-State Exponential SSC -/

/-- **Uniform `t`-step exponential perpendicular moment bound**: starting from `0`, for all
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, `θ ∈ (0, jsqThetaPerp]`, and `t : ℕ`,
`∫ q, jsqWPerp θ q ∂(((jsqKernel hlam hmu) ^ t) ∘ₘ Measure.dirac 0) ≤ jsqKappaPerp * n`. -/
theorem jsqWPerp_pow_comp_dirac_zero_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hlam_pos : 0 < lam) (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2))
    (hlam : lam = (n : ℝ) * mu * (1 - ε)) (hθ : θ ∈ Set.Ioc 0 jsqThetaPerp) (t : ℕ) :
    ∫ q, jsqWPerp θ q ∂(((jsqKernel (n := n) hlam_pos hmu ^ t :
      Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ Measure.dirac 0)) ≤ jsqKappaPerp * (n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set Λ : ℝ := lam + (n : ℝ) * mu
  have hΛ : 0 < Λ := add_pos hlam_pos (mul_pos hn hmu)
  have h1m : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hθ.1]))
  have h1m_lt1 : 1 - Real.exp (-θ) < 1 := sub_lt_self 1 (Real.exp_pos (-θ))
  set γ : ℝ := (1 - Real.exp (-θ)) * (lam / (8 * (n : ℝ))) / Λ
  set C : ℝ := (1 - Real.exp (-θ)) * (8 * (n : ℝ) * mu) / Λ
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]; rw [div_lt_one hΛ]
    have hlam8 : lam / (8 * (n : ℝ)) ≤ lam :=
      div_le_self hlam_pos.le
        (by have : 1 ≤ n := NeZero.pos n; exact_mod_cast (by omega : 1 ≤ 8 * n))
    have hprod : (1 - Real.exp (-θ)) * (lam / (8 * (n : ℝ))) ≤ lam :=
      (mul_le_of_le_one_left (by positivity) h1m_lt1.le).trans hlam8
    linarith [mul_pos hn hmu]
  have hC_le : C ≤ γ * (jsqKappaPerp * (n : ℝ)) := by
    dsimp only [C, γ]; rw [jsqKappaPerp_def]
    have h64 : 8 * (n : ℝ) * mu ≤ (lam / (8 * (n : ℝ))) * (128 * (n : ℝ)) := by
      have hlam_half : (n : ℝ) * mu / 2 ≤ lam := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.2]
      have hid : (lam / (8 * (n : ℝ))) * (128 * (n : ℝ)) = 16 * lam := by
        field_simp [hn.ne']; ring
      rw [hid]; linarith
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h64 h1m.le) hΛ.le
    linarith [show (1 - Real.exp (-θ)) * ((lam / (8 * (n : ℝ))) * (128 * (n : ℝ))) / Λ =
      ((1 - Real.exp (-θ)) * (lam / (8 * (n : ℝ))) / Λ) * (128 * (n : ℝ)) by ring]
  induction t with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, integral_dirac, jsqWPerp_zero, jsqKappaPerp_def]
    linarith
  | succ t ih =>
    set κ := jsqKernel (n := n) hlam_pos hmu
    set μt := (κ ^ t : Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ Measure.dirac 0
    have hpow : ((κ ^ (t + 1) : Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ Measure.dirac 0) =
        (κ ∘ₖ Kernel.const Unit μt) () := by
      rw [Nat.add_comm t 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
        Measure.comp_eq_comp_const_apply]
    have hcomp : Integrable (jsqWPerp θ) ((κ ∘ₖ Kernel.const Unit μt) ()) := by
      rw [← hpow]
      exact integrable_jsqKernel_pow_comp_dirac_zero hlam_pos hmu (jsqWPerp θ) (t + 1)
    have hstep_eq : ∫ q, jsqWPerp θ q ∂((κ ^ (t + 1) : Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ
        Measure.dirac 0) = ∫ q, (∫ q', jsqWPerp θ q' ∂(κ q)) ∂μt := by
      rw [hpow]
      simpa only [Kernel.const_apply] using Kernel.integral_comp hcomp
    have hpt (q : Fin n → ℕ) :
        ∫ q', jsqWPerp θ q' ∂(κ q) ≤ (1 - γ) * jsqWPerp θ q + C := by
      have hid := integral_jsqKernel_sub_eq_jsqDriftOp_div hlam_pos hmu (jsqWPerp θ) q
      have hdr := div_le_div_of_nonneg_right (jsqDriftOp_jsqWPerp_le hmu hε hlam hθ q) hΛ.le
      have hrew : (1 - Real.exp (-θ)) * (8 * (n : ℝ) * mu -
          (lam / (8 * (n : ℝ))) * jsqWPerp θ q) / Λ = C - γ * jsqWPerp θ q := by
        dsimp only [C, γ]; ring
      linarith
    have hint_t := integrable_jsqKernel_pow_comp_dirac_zero (n := n) hlam_pos hmu (jsqWPerp θ) t
    have : IsProbabilityMeasure μt := by dsimp only [μt, κ]; infer_instance
    rw [hstep_eq]
    calc ∫ q, (∫ q', jsqWPerp θ q' ∂(κ q)) ∂μt
        ≤ ∫ q, ((1 - γ) * jsqWPerp θ q + C) ∂μt :=
          integral_mono (by simpa only [Kernel.const_apply] using hcomp.integral_comp)
            ((hint_t.const_mul (1 - γ)).add (integrable_const C)) hpt
      _ = (1 - γ) * (∫ q, jsqWPerp θ q ∂μt) + C := by
          rw [integral_add (hint_t.const_mul (1 - γ)) (integrable_const C), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (1 - γ) * (jsqKappaPerp * (n : ℝ)) + γ * (jsqKappaPerp * (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) hC_le
      _ = jsqKappaPerp * (n : ℝ) := by ring

/-- Steady-state integrability of `jsqWPerp θ` under `jsqStationaryMeasure` for `ε ∈ (0, 1 / 2]`
and `θ ∈ (0, jsqThetaPerp]`. -/
theorem integrable_jsqWPerp {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ ∈ Set.Ioc 0 jsqThetaPerp) :
    Integrable (jsqWPerp θ) (jsqStationaryMeasure n lam mu) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (by linarith [hε.2])
  have hstab : lam < (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
  exact (integrable_and_integral_le_of_forall_integral_pow_comp_le
    (jsqKernel (n := n) hlam_pos hmu) (jsqStationaryMeasure_invariant hlam_pos hmu hstab)
    (Measure.dirac 0) (jsqWPerp_nonneg θ)
    (integrable_jsqKernel_pow_comp_dirac_zero hlam_pos hmu (jsqWPerp θ))
    (mul_nonneg jsqKappaPerp_pos.le hn.le)
    (jsqWPerp_pow_comp_dirac_zero_le hlam_pos hmu hε hlam hθ)).1

/-- **Steady-state exponential perpendicular sum bound**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, and `θ ∈ (0, jsqThetaPerp]`,
`𝔼_{π_n}[∑_i exp(-θ q_{⊥ i}) + ∑_i exp(θ q_{⊥ i})] ≤ jsqKappaPerp * n`. -/
theorem jsq_ssc_sum_exp_perp_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ ∈ Set.Ioc 0 jsqThetaPerp) :
    ∫ q, ((∑ i : Fin n, Real.exp (-θ * jsqPerp q i)) + ∑ i : Fin n, Real.exp (θ * jsqPerp q i))
      ∂(jsqStationaryMeasure n lam mu) ≤ jsqKappaPerp * (n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (by linarith [hε.2])
  have hstab : lam < (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
  have hW_le := (integrable_and_integral_le_of_forall_integral_pow_comp_le
    (jsqKernel (n := n) hlam_pos hmu) (jsqStationaryMeasure_invariant hlam_pos hmu hstab)
    (Measure.dirac 0) (jsqWPerp_nonneg θ)
    (integrable_jsqKernel_pow_comp_dirac_zero hlam_pos hmu (jsqWPerp θ))
    (mul_nonneg jsqKappaPerp_pos.le hn.le)
    (jsqWPerp_pow_comp_dirac_zero_le hlam_pos hmu hε hlam hθ)).2
  have heq : (fun q : Fin n → ℕ ↦
      (∑ i : Fin n, Real.exp (-θ * jsqPerp q i)) + ∑ i : Fin n, Real.exp (θ * jsqPerp q i)) =
      jsqWPerp θ := funext fun q ↦ by
    rw [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def, add_comm]
  rwa [heq]

/-- **Coordinatewise steady-state perpendicular MGF bound**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, `θ ∈ (0, jsqThetaPerp]`, and every server `i : Fin n`,
`exp(θ |q_{⊥ i}|)` is integrable under `jsqStationaryMeasure` with
`𝔼_{π_n}[exp(θ |q_{⊥ i}|)] ≤ jsqKappaPerp`. -/
theorem jsq_ssc_abs_perp_mgf_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ ∈ Set.Ioc 0 jsqThetaPerp) (i : Fin n) :
    Integrable (fun q ↦ Real.exp (θ * |jsqPerp q i|)) (jsqStationaryMeasure n lam mu) ∧
      ∫ q, Real.exp (θ * |jsqPerp q i|) ∂(jsqStationaryMeasure n lam mu) ≤ jsqKappaPerp := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set ν := jsqStationaryMeasure n lam mu
  have hW_int := integrable_jsqWPerp hmu hε hlam hθ
  let w (j : Fin n) (q : Fin n → ℕ) : ℝ :=
    Real.exp (-θ * jsqPerp q j) + Real.exp (θ * jsqPerp q j)
  have hw_le_W (j : Fin n) (q : Fin n → ℕ) : w j q ≤ jsqWPerp θ q := by
    rw [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def, add_comm]
    exact add_le_add
      (Finset.single_le_sum (f := fun k ↦ Real.exp (-θ * jsqPerp q k))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun k ↦ Real.exp (θ * jsqPerp q k))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))
  have hw_int (j : Fin n) : Integrable (w j) ν :=
    hW_int.mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hw_le_W j q)
  have hw_sym (j : Fin n) : ∫ q, w j q ∂ν = ∫ q, w i q ∂ν :=
    (jsqStationaryMeasure_integral_coord_perp_eq n lam mu
      (fun _ y ↦ Real.exp (-θ * y) + Real.exp (θ * y)) j i).2
  have hsum_w : (n : ℝ) * (∫ q, w i q ∂ν) ≤ jsqKappaPerp * (n : ℝ) := by
    calc (n : ℝ) * (∫ q, w i q ∂ν)
        = ∑ j : Fin n, ∫ q, w j q ∂ν := by simp [hw_sym]
      _ = ∫ q, (∑ j : Fin n, w j q) ∂ν :=
            (integral_finsetSum Finset.univ fun j _ ↦ hw_int j).symm
      _ = ∫ q, ((∑ j : Fin n, Real.exp (-θ * jsqPerp q j)) +
            ∑ j : Fin n, Real.exp (θ * jsqPerp q j)) ∂ν := by
            congr 1; ext q; simp [w, Finset.sum_add_distrib]
      _ ≤ jsqKappaPerp * (n : ℝ) := jsq_ssc_sum_exp_perp_le hmu hε hlam hθ
  have hwi_le : ∫ q, w i q ∂ν ≤ jsqKappaPerp :=
    le_of_mul_le_mul_left (by linarith) hn
  have habs_le_w (q : Fin n → ℕ) : Real.exp (θ * |jsqPerp q i|) ≤ w i q := by
    dsimp only [w]
    rcases le_total 0 (jsqPerp q i) with hp | hp
    · rw [abs_of_nonneg hp]
      linarith [Real.exp_pos (-θ * jsqPerp q i)]
    · rw [abs_of_nonpos hp, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (θ * jsqPerp q i)]
  have habs_int : Integrable (fun q ↦ Real.exp (θ * |jsqPerp q i|)) ν :=
    (hw_int i).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact habs_le_w q)
  exact ⟨habs_int, (integral_mono habs_int (hw_int i) habs_le_w).trans hwi_le⟩

/-- **Exponential State-Space Collapse for the continuous-time JSQ system** on
`(0, jsqThetaPerp)`, combining uniform perpendicular sum integrability and coordinatewise
exponential moment bounds. -/
theorem jsq_state_space_collapse {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ ∈ Set.Ioo 0 jsqThetaPerp) :
    Integrable (jsqWPerp θ) (jsqStationaryMeasure n lam mu) ∧
      ∫ q, ((∑ i : Fin n, Real.exp (-θ * jsqPerp q i)) + ∑ i : Fin n, Real.exp (θ * jsqPerp q i))
        ∂(jsqStationaryMeasure n lam mu) ≤ jsqKappaPerp * (n : ℝ) ∧
      ∀ i : Fin n,
        Integrable (fun q ↦ Real.exp (θ * |jsqPerp q i|)) (jsqStationaryMeasure n lam mu) ∧
          ∫ q, Real.exp (θ * |jsqPerp q i|) ∂(jsqStationaryMeasure n lam mu) ≤ jsqKappaPerp :=
  have hθ_oc : θ ∈ Set.Ioc 0 jsqThetaPerp := ⟨hθ.1, hθ.2.le⟩
  ⟨integrable_jsqWPerp hmu hε hlam hθ_oc,
    jsq_ssc_sum_exp_perp_le hmu hε hlam hθ_oc,
    jsq_ssc_abs_perp_mgf_le hmu hε hlam hθ_oc⟩

end Papers.arxiv_2306_10187

end

end
