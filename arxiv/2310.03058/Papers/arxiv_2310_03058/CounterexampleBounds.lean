module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03058.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Carrying-Capacity Bounds and Trapping Helpers for the VNLM Counterexample

This module provides the specialized carrying capacity `ceK`, trigonometric and exponential
estimates, and generic comparison, trapping, and Stage 1–2 estimates for VNLM solutions with
$(a, r, k_{\max}, k_{\min}, d, x_0) = (2, 65, 2, 1, 1/15, 4000)$ in `arXiv:2310.03058v2`.

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Sections 2.2.2 and 2.2.4:
  Counterexample parameters $(a, r, k_{\max}, k_{\min}, d, x_0) = (2, 65, 2, 1, 1/15, 4000)$
  for `thm:t1` (`sn-article.tex:341-348`), `Lem:l12` (`sn-article.tex:355-363`), and `thm:t13`
  (`sn-article.tex:431-439`).
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2310_03058

/-! ### Carrying Capacity Specialization and Elementary Trig/Exp Bounds -/

/-- Counterexample carrying capacity $k(t) = \mathrm{carryingCapacity}\, 2\, 1\, (1/15)\, t$. -/
@[expose] noncomputable def ceK (t : ℝ) : ℝ :=
  carryingCapacity 2 1 (1 / 15) t

/-- Unfolding lemma for `ceK`. -/
theorem ceK_def (t : ℝ) :
    ceK t = (Real.cos (Real.pi * t / 15) + 3) / 2 := by
  simp only [ceK, carryingCapacity_def]
  ring_nf

/-- Lower bound $1 \le k(t)$ for the counterexample carrying capacity. -/
theorem ceK_ge_one (t : ℝ) : 1 ≤ ceK t := by
  simpa [ceK] using
    kmin_le_carryingCapacity (kmax := 2) (kmin := 1) (d := 1 / 15) (t := t) (by norm_num)

/-- Upper bound $k(t) \le 2$ for the counterexample carrying capacity. -/
theorem ceK_le_two (t : ℝ) : ceK t ≤ 2 := by
  simpa [ceK] using
    carryingCapacity_le_kmax (kmax := 2) (kmin := 1) (d := 1 / 15) (t := t) (by norm_num)

/-- Strict positivity $0 < k(t)$ for the counterexample carrying capacity. -/
theorem ceK_pos (t : ℝ) : 0 < ceK t := by
  linarith [ceK_ge_one t]

private lemma sqrt_three_lt_seven_div_four : √3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma six_div_seven_lt_sqrt_three_div_two : 6 / 7 < √3 / 2 := by
  have h : (12 / 7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma sqrt_five_lt_fiftySix_div_twentyFive : √5 < 56 / 25 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma cos_pi_mul_div_15_le_of_Icc {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 15)
    (ht : t ∈ Icc a b) :
    Real.cos (Real.pi * t / 15) ≤ Real.cos (Real.pi * a / 15) := by
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le ha) (by norm_num)) ?_ ?_
  · exact div_le_of_le_mul₀ (by norm_num) Real.pi_pos.le
      (by nlinarith [ht.2, hb, Real.pi_pos])
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le) (by norm_num)

private lemma cos_pi_mul_div_15_ge_of_Icc {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 15)
    (ht : t ∈ Icc a b) :
    Real.cos (Real.pi * b / 15) ≤ Real.cos (Real.pi * t / 15) := by
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le (le_trans ha ht.1)) (by norm_num)) ?_ ?_
  · exact div_le_of_le_mul₀ (by norm_num) Real.pi_pos.le (by nlinarith [hb, Real.pi_pos])
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le) (by norm_num)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -√3 / 2 := by
  have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_six]
  ring

private lemma ceK_le_31_16 {t : ℝ} (ht : t ∈ Icc (5 / 2 : ℝ) 5) : ceK t ≤ 31 / 16 := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_le_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (5 / 2 : ℝ) / 15 = Real.pi / 6 := by ring
  rw [harg, Real.cos_pi_div_six] at hcos
  linarith [sqrt_three_lt_seven_div_four]

private lemma ceK_le_7_4 {t : ℝ} (ht : t ∈ Icc (5 : ℝ) (15 / 2)) : ceK t ≤ 7 / 4 := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_le_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (5 : ℝ) / 15 = Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_div_three] at hcos
  linarith

private lemma ceK_le_3_2 {t : ℝ} (ht : t ∈ Icc (15 / 2 : ℝ) 10) : ceK t ≤ 3 / 2 := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_le_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (15 / 2 : ℝ) / 15 = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two] at hcos
  linarith

private lemma ceK_le_5_4_left {t : ℝ} (ht : t ∈ Icc (10 : ℝ) (25 / 2)) : ceK t ≤ 5 / 4 := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_le_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (10 : ℝ) / 15 = 2 * Real.pi / 3 := by ring
  rw [harg, cos_two_pi_div_three] at hcos
  linarith

private lemma ceK_le_15_14 {t : ℝ} (ht : t ∈ Icc (25 / 2 : ℝ) (35 / 2)) : ceK t ≤ 15 / 14 := by
  rw [ceK_def]
  rcases le_or_gt t 15 with ht15 | ht15
  · have hcos := cos_pi_mul_div_15_le_of_Icc (by norm_num) (by norm_num) ⟨ht.1, ht15⟩
    have harg : Real.pi * (25 / 2 : ℝ) / 15 = 5 * Real.pi / 6 := by ring
    rw [harg, cos_five_pi_div_six] at hcos
    linarith [six_div_seven_lt_sqrt_three_div_two]
  · have hcos : Real.cos (Real.pi * t / 15) = -Real.cos (Real.pi * t / 15 - Real.pi) := by
      have h : Real.pi * t / 15 = (Real.pi * t / 15 - Real.pi) + Real.pi := by ring
      calc
        Real.cos (Real.pi * t / 15) = Real.cos ((Real.pi * t / 15 - Real.pi) + Real.pi) :=
          congrArg Real.cos h
        _ = -Real.cos (Real.pi * t / 15 - Real.pi) := Real.cos_add_pi _
    have hle : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi * t / 15 - Real.pi) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · nlinarith [ht15, Real.pi_pos]
      · nlinarith [ht.2, Real.pi_pos]
      · nlinarith [ht.2, Real.pi_pos]
    rw [Real.cos_pi_div_six] at hle
    linarith [six_div_seven_lt_sqrt_three_div_two]

private lemma ceK_le_5_4_right {t : ℝ} (ht : t ∈ Icc (35 / 2 : ℝ) 20) : ceK t ≤ 5 / 4 := by
  rw [ceK_def]
  have hcos : Real.cos (Real.pi * t / 15) = Real.cos (2 * Real.pi - Real.pi * t / 15) :=
    (Real.cos_two_pi_sub (Real.pi * t / 15)).symm
  have hle : Real.cos (2 * Real.pi - Real.pi * t / 15) ≤ Real.cos (2 * Real.pi / 3) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith [ht.1, Real.pi_pos]
    · nlinarith [ht.2, Real.pi_pos]
  rw [cos_two_pi_div_three] at hle
  linarith

private lemma ceK_ge_27_14_init {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) : 27 / 14 ≤ ceK t := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_ge_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (5 / 2 : ℝ) / 15 = Real.pi / 6 := by ring
  rw [harg, Real.cos_pi_div_six] at hcos
  linarith [six_div_seven_lt_sqrt_three_div_two]

private lemma ceK_ge_7_4 {t : ℝ} (ht : t ∈ Icc (5 / 2 : ℝ) 5) : 7 / 4 ≤ ceK t := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_ge_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (5 : ℝ) / 15 = Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_div_three] at hcos
  linarith

private lemma ceK_ge_3_2 {t : ℝ} (ht : t ∈ Icc (5 : ℝ) (15 / 2)) : 3 / 2 ≤ ceK t := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_ge_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (15 / 2 : ℝ) / 15 = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two] at hcos
  linarith

private lemma ceK_ge_5_4 {t : ℝ} (ht : t ∈ Icc (15 / 2 : ℝ) 10) : 5 / 4 ≤ ceK t := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_ge_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (10 : ℝ) / 15 = 2 * Real.pi / 3 := by ring
  rw [harg, cos_two_pi_div_three] at hcos
  linarith

private lemma ceK_ge_17_16 {t : ℝ} (ht : t ∈ Icc (10 : ℝ) (25 / 2)) : 17 / 16 ≤ ceK t := by
  rw [ceK_def]
  have hcos := cos_pi_mul_div_15_ge_of_Icc (by norm_num) (by norm_num) ht
  have harg : Real.pi * (25 / 2 : ℝ) / 15 = 5 * Real.pi / 6 := by ring
  rw [harg, cos_five_pi_div_six] at hcos
  linarith [sqrt_three_lt_seven_div_four]

/-- Exact value $k(20) = 5 / 4$. -/
theorem ceK_at_20 : ceK 20 = 5 / 4 := by
  rw [ceK_def]
  have harg : Real.pi * (20 : ℝ) / 15 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
  rw [harg, Real.cos_two_pi_sub, cos_two_pi_div_three]
  norm_num

/-- Upper bound $k(263 / 10) \le 381 / 200$. -/
theorem ceK_263_div_10_le : ceK (263 / 10) ≤ 381 / 200 := by
  rw [ceK_def]
  have hcos : Real.cos (Real.pi * (263 / 10) / 15) =
      Real.cos (2 * Real.pi - Real.pi * (263 / 10) / 15) :=
    (Real.cos_two_pi_sub _).symm
  have hle : Real.cos (2 * Real.pi - Real.pi * (263 / 10) / 15) ≤ Real.cos (Real.pi / 5) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [Real.cos_pi_div_five] at hle
  linarith [sqrt_five_lt_fiftySix_div_twentyFive]

/-- Lower bound $27 / 14 \le k(t)$ on $[57 / 2, 65 / 2]$. -/
theorem ceK_ge_27_14_late {t : ℝ} (ht : t ∈ Icc (57 / 2 : ℝ) (65 / 2)) : 27 / 14 ≤ ceK t := by
  rw [ceK_def]
  rcases le_or_gt t 30 with ht30 | ht30
  · have hcos : Real.cos (Real.pi * t / 15) = Real.cos (2 * Real.pi - Real.pi * t / 15) :=
      (Real.cos_two_pi_sub _).symm
    have hge : Real.cos (Real.pi / 6) ≤ Real.cos (2 * Real.pi - Real.pi * t / 15) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · nlinarith [ht30, Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [ht.1, Real.pi_pos]
    rw [Real.cos_pi_div_six] at hge
    linarith [six_div_seven_lt_sqrt_three_div_two]
  · have hcos : Real.cos (Real.pi * t / 15) = Real.cos (Real.pi * t / 15 - 2 * Real.pi) := by
      have h : Real.pi * t / 15 = (Real.pi * t / 15 - 2 * Real.pi) + 2 * Real.pi := by ring
      calc
        Real.cos (Real.pi * t / 15) =
            Real.cos ((Real.pi * t / 15 - 2 * Real.pi) + 2 * Real.pi) := congrArg Real.cos h
        _ = Real.cos (Real.pi * t / 15 - 2 * Real.pi) := Real.cos_add_two_pi _
    have hge : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi * t / 15 - 2 * Real.pi) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · nlinarith [ht30, Real.pi_pos]
      · nlinarith [ht.2, Real.pi_pos]
      · nlinarith [ht.2, Real.pi_pos]
    rw [Real.cos_pi_div_six] at hge
    linarith [six_div_seven_lt_sqrt_three_div_two]

/-! ### First/Last Hitting Helpers and Generic Trapping/Growth/Decay Lemmas -/

/-- First hitting time $\tau \in (a, b]$ where a continuous function crosses $c$ from below. -/
theorem ce_first_hit {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a < c) (hfb : c ≤ f b) :
    ∃ τ ∈ Ioc a b, f τ = c ∧ ∀ u ∈ Icc a τ, f u ≤ c := by
  let A : Set ℝ := Icc a b ∩ f ⁻¹' Ici c
  have hb_mem : b ∈ A := ⟨⟨hab, le_rfl⟩, hfb⟩
  have hA_bdd : BddBelow A := ⟨a, fun v hv ↦ hv.1.1⟩
  have hA_closed : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ : ℝ := sInf A
  have hτ_mem : τ ∈ A := hA_closed.csInf_mem ⟨b, hb_mem⟩ hA_bdd
  have hτ_gt : a < τ := by
    rcases eq_or_lt_of_le hτ_mem.1.1 with hEq | hgt
    · exfalso
      have hτc : c ≤ f τ := hτ_mem.2
      rw [← hEq] at hτc
      linarith
    · exact hgt
  have hf_lt : ∀ u ∈ Ioo a τ, f u < c := by
    intro u hu
    by_contra hge
    push Not at hge
    have hu_mem : u ∈ A := ⟨⟨hu.1.le, le_trans hu.2.le hτ_mem.1.2⟩, hge⟩
    linarith [csInf_le hA_bdd hu_mem, hu.2]
  have hfτ_le : f τ ≤ c := by
    have hcont : ContinuousWithinAt f (Ioo a τ) τ :=
      (hf.continuousWithinAt hτ_mem.1).mono
        (fun u hu ↦ ⟨hu.1.le, le_trans hu.2.le hτ_mem.1.2⟩)
    have hne : (𝓝[Ioo a τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτ_gt.ne]
      exact right_mem_Icc.mpr hτ_gt.le
    exact le_of_tendsto hcont.tendsto
      (eventually_mem_nhdsWithin.mono fun w hw ↦ le_of_lt (hf_lt w hw))
  have hfτ_eq : f τ = c := le_antisymm hfτ_le hτ_mem.2
  refine ⟨τ, ⟨hτ_gt, hτ_mem.1.2⟩, hfτ_eq, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
  · exact hfa.le
  · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · exact hfτ_eq.le
    · exact (hf_lt u ⟨hu_gt, hu_lt⟩).le

/-- Last time $\tau \in [a, b)$ at which a continuous function satisfies $f(\tau) \le c$ before
exceeding $c$ at $b$. -/
theorem ce_last_le {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a ≤ c) (hfb : c < f b) :
    ∃ τ ∈ Ico a b, f τ = c ∧ ∀ u ∈ Ioo τ b, c < f u := by
  let A : Set ℝ := Icc a b ∩ f ⁻¹' Iic c
  have ha_mem : a ∈ A := ⟨⟨le_rfl, hab⟩, hfa⟩
  have hA_bdd : BddAbove A := ⟨b, fun v hv ↦ hv.1.2⟩
  have hA_closed : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let τ : ℝ := sSup A
  have hτ_mem : τ ∈ A := hA_closed.csSup_mem ⟨a, ha_mem⟩ hA_bdd
  have hτ_lt : τ < b := by
    rcases eq_or_lt_of_le hτ_mem.1.2 with hEq | hlt
    · exfalso
      have hτc : f τ ≤ c := hτ_mem.2
      rw [hEq] at hτc
      linarith
    · exact hlt
  have hf_gt : ∀ u ∈ Ioo τ b, c < f u := by
    intro u hu
    by_contra hle
    push Not at hle
    have hu_mem : u ∈ A := ⟨⟨le_trans hτ_mem.1.1 hu.1.le, hu.2.le⟩, hle⟩
    linarith [le_csSup hA_bdd hu_mem, hu.1]
  have hfτ_ge : c ≤ f τ := by
    have hcont : ContinuousWithinAt f (Ioo τ b) τ :=
      (hf.continuousWithinAt hτ_mem.1).mono
        (fun u hu ↦ ⟨le_trans hτ_mem.1.1 hu.1.le, hu.2.le⟩)
    have hne : (𝓝[Ioo τ b] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτ_lt.ne]
      exact left_mem_Icc.mpr hτ_lt.le
    exact ge_of_tendsto hcont.tendsto
      (eventually_mem_nhdsWithin.mono fun w hw ↦ le_of_lt (hf_gt w hw))
  exact ⟨τ, ⟨hτ_mem.1.1, hτ_lt⟩, le_antisymm hτ_mem.2 hfτ_ge, hf_gt⟩

/-- Interior differentiability specialized to the counterexample VNLM parameters. -/
theorem ce_deriv_of_mem {h x : ℝ → ℝ} {T t : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt h (2 * x t) t ∧
      HasDerivAt x ((65 - h t) * x t * (1 - x t / ceK t)) t := by
  simpa [ceK] using hsol.hasDerivAt_of_mem_Ioo ht

/-- Lower trapping: if $h \le 65$ on $[t_0, t_1]$ and $L \le \min(x(t_0), k(s))$, then
$L \le x(s)$ on $[t_0, t_1]$. -/
theorem vnlm_ce_lower_trap {h x : ℝ → ℝ} {T t₀ t₁ L : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hh_le : h t₁ ≤ 65) (hLx₀ : L ≤ x t₀)
    (hLk : ∀ s ∈ Icc t₀ t₁, L ≤ ceK s) :
    ∀ s ∈ Icc t₀ t₁, L ≤ x s := by
  intro s hs
  by_contra hnot
  push Not at hnot
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc t₀ s ⊆ Ico 0 T :=
    fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt (le_trans hu.2 hs.2) ht₁⟩
  obtain ⟨τ, hτ, hxτ_eq, hx_gt⟩ :=
    ce_last_le (f := fun u ↦ -x u) (c := -L) (hcx.mono hsub).neg hs.1
      (by linarith) (by linarith)
  have hx_le_L_Ioo : ∀ u ∈ Ioo τ s, x u ≤ L := fun u hu ↦ by linarith [hx_gt u hu]
  have hmono : MonotoneOn x (Icc τ s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ s)
      (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u))
      (hcx.mono (fun u hu ↦ hsub ⟨le_trans hτ.1 hu.1, hu.2⟩))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_Ioo : u ∈ Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₀ (lt_of_le_of_lt hτ.1 hu.1),
          lt_of_lt_of_le hu.2 (le_trans hs.2 ht₁.le)⟩
      exact (ce_deriv_of_mem hsol hu_Ioo).2.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_Ico : u ∈ Ico 0 T := hsub ⟨le_trans hτ.1 (le_of_lt hu.1), le_of_lt hu.2⟩
      have hh_u : h u ≤ 65 :=
        le_trans (hh_mono hu_Ico ⟨le_trans ht₀ ht₀₁, ht₁⟩ (le_trans (le_of_lt hu.2) hs.2)) hh_le
      have hx_u_pos : 0 < x u := hx_pos u hu_Ico
      have hx_u_le_k : x u ≤ ceK u :=
        le_trans (hx_le_L_Ioo u hu)
          (hLk u ⟨le_trans hτ.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) hs.2⟩)
      have h1sub : 0 ≤ 1 - x u / ceK u := sub_nonneg.mpr ((div_le_one (ceK_pos u)).mpr hx_u_le_k)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hh_u) hx_u_pos.le) h1sub
  have hxs_ge := hmono (left_mem_Icc.mpr hτ.2.le) (right_mem_Icc.mpr hτ.2.le) hτ.2.le
  linarith

/-- Upper trapping: if $h \le 65$ on $[t_0, t_1]$ and $\max(x(t_0), k(s)) \le M$, then
$x(s) \le M$ on $[t_0, t_1]$. -/
theorem vnlm_ce_upper_trap {h x : ℝ → ℝ} {T t₀ t₁ M : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hh_le : h t₁ ≤ 65) (hx₀M : x t₀ ≤ M)
    (hkM : ∀ s ∈ Icc t₀ t₁, ceK s ≤ M) :
    ∀ s ∈ Icc t₀ t₁, x s ≤ M := by
  intro s hs
  by_contra hnot
  push Not at hnot
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc t₀ s ⊆ Ico 0 T :=
    fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt (le_trans hu.2 hs.2) ht₁⟩
  obtain ⟨τ, hτ, hxτ_eq, hx_gt⟩ := ce_last_le (c := M) (hcx.mono hsub) hs.1 hx₀M hnot
  have hant : AntitoneOn x (Icc τ s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ s)
      (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u))
      (hcx.mono (fun u hu ↦ hsub ⟨le_trans hτ.1 hu.1, hu.2⟩))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_Ioo : u ∈ Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₀ (lt_of_le_of_lt hτ.1 hu.1),
          lt_of_lt_of_le hu.2 (le_trans hs.2 ht₁.le)⟩
      exact (ce_deriv_of_mem hsol hu_Ioo).2.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_Ico : u ∈ Ico 0 T := hsub ⟨le_trans hτ.1 (le_of_lt hu.1), le_of_lt hu.2⟩
      have hh_u : h u ≤ 65 :=
        le_trans (hh_mono hu_Ico ⟨le_trans ht₀ ht₀₁, ht₁⟩ (le_trans (le_of_lt hu.2) hs.2)) hh_le
      have hx_u_pos : 0 < x u := hx_pos u hu_Ico
      have hk_le_x : ceK u ≤ x u :=
        le_trans (hkM u ⟨le_trans hτ.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) hs.2⟩)
          (le_of_lt (hx_gt u hu))
      have h1sub : 1 - x u / ceK u ≤ 0 := sub_nonpos.mpr ((one_le_div (ceK_pos u)).mpr hk_le_x)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hh_u) hx_u_pos.le) h1sub
  have hxs_le := hant (left_mem_Icc.mpr hτ.2.le) (right_mem_Icc.mpr hτ.2.le) hτ.2.le
  linarith

/-- Lower growth estimate for $h$: if $L \le x(s)$ on $[t_0, t_1]$, then
$2 L (t_1 - t_0) \le h(t_1) - h(t_0)$. -/
theorem vnlm_ce_h_growth_ge {h x : ℝ → ℝ} {T t₀ t₁ L : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hxL : ∀ s ∈ Icc t₀ t₁, L ≤ x s) :
    2 * L * (t₁ - t₀) ≤ h t₁ - h t₀ := by
  obtain ⟨_, _, _, hch, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc t₀ t₁ ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt hu.2 ht₁⟩
  let φ : ℝ → ℝ := fun s ↦ h s - 2 * L * s
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
    (hch.mono hsub).sub (continuousOn_const.mul continuousOn_id)
  have hφ_mono : MonotoneOn φ (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁) (f' := fun u ↦ 2 * x u - 2 * L)
      hφ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have dh := (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ht₀ hu.1, lt_trans hu.2 ht₁⟩).1
      have dlin : HasDerivAt (fun s : ℝ ↦ 2 * L * s) (2 * L) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * L)
      exact (dh.sub dlin).hasDerivWithinAt
    · rw [interior_Icc] at hu
      linarith [hxL u (Ioo_subset_Icc_self hu)]
  have hle := hφ_mono (left_mem_Icc.mpr ht₀₁) (right_mem_Icc.mpr ht₀₁) ht₀₁
  dsimp only [φ] at hle
  linarith

/-- Upper growth estimate for $h$: if $x(s) \le M$ on $[t_0, t_1]$, then
$h(t_1) - h(t_0) \le 2 M (t_1 - t_0)$. -/
theorem vnlm_ce_h_growth_le {h x : ℝ → ℝ} {T t₀ t₁ M : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hxM : ∀ s ∈ Icc t₀ t₁, x s ≤ M) :
    h t₁ - h t₀ ≤ 2 * M * (t₁ - t₀) := by
  obtain ⟨_, _, _, hch, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc t₀ t₁ ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt hu.2 ht₁⟩
  let φ : ℝ → ℝ := fun s ↦ h s - 2 * M * s
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
    (hch.mono hsub).sub (continuousOn_const.mul continuousOn_id)
  have hφ_ant : AntitoneOn φ (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) (f' := fun u ↦ 2 * x u - 2 * M)
      hφ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have dh := (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ht₀ hu.1, lt_trans hu.2 ht₁⟩).1
      have dlin : HasDerivAt (fun s : ℝ ↦ 2 * M * s) (2 * M) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * M)
      exact (dh.sub dlin).hasDerivWithinAt
    · rw [interior_Icc] at hu
      linarith [hxM u (Ioo_subset_Icc_self hu)]
  have hle := hφ_ant (left_mem_Icc.mpr ht₀₁) (right_mem_Icc.mpr ht₀₁) ht₀₁
  dsimp only [φ] at hle
  linarith

/-- Generic one-step upper-bound decay lemma while $h \le 65$. -/
theorem vnlm_ce_decay_step {h x : ℝ → ℝ} {T t₀ t₁ K_ub M₀ M₁ : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hh_le : h t₁ ≤ 65) (hK_pos : 0 < K_ub) (hK_lt : K_ub < M₁)
    (hk_ub : ∀ s ∈ Icc t₀ t₁, ceK s ≤ K_ub) (_hx₀ : x t₀ ≤ M₀)
    (hstep : M₀ + (65 - h t₁) * M₁ * (1 - M₁ / K_ub) * (t₁ - t₀) ≤ M₁) :
    x t₁ ≤ M₁ := by
  by_cases hhit : ∃ s ∈ Icc t₀ t₁, x s ≤ M₁
  · obtain ⟨s, hs, hxs⟩ := hhit
    exact vnlm_ce_upper_trap hsol hx_pos hh_mono (le_trans ht₀ hs.1) hs.2 ht₁ hh_le hxs
      (fun u hu ↦ le_trans (hk_ub u ⟨le_trans hs.1 hu.1, hu.2⟩) hK_lt.le) t₁
      ⟨hs.2, le_rfl⟩
  · push Not at hhit
    obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
    have hsub : Icc t₀ t₁ ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt hu.2 ht₁⟩
    let C : ℝ := (65 - h t₁) * M₁ * (1 - M₁ / K_ub)
    let φ : ℝ → ℝ := fun s ↦ x s - C * s
    have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
      (hcx.mono hsub).sub (continuousOn_const.mul continuousOn_id)
    have hφ_ant : AntitoneOn φ (Icc t₀ t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
        (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u) - C)
        hφ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        have dx := (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ht₀ hu.1, lt_trans hu.2 ht₁⟩).2
        have dlin : HasDerivAt (fun s : ℝ ↦ C * s) C u := by
          simpa using (hasDerivAt_id u).const_mul C
        exact (dx.sub dlin).hasDerivWithinAt
      · rw [interior_Icc] at hu
        have hu_Icc : u ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hu
        have hu_Ico : u ∈ Ico 0 T := hsub hu_Icc
        have hM₁_lt_x : M₁ < x u := hhit u hu_Icc
        have hh_u_ge : 65 - h t₁ ≤ 65 - h u := by
          linarith [hh_mono hu_Ico ⟨le_trans ht₀ ht₀₁, ht₁⟩ hu_Icc.2]
        have hh_sub_nonneg : 0 ≤ 65 - h t₁ := sub_nonneg.mpr hh_le
        have hratio_le : M₁ / K_ub ≤ x u / ceK u := by
          have h1 : M₁ / K_ub ≤ x u / K_ub :=
            div_le_div_of_nonneg_right hM₁_lt_x.le hK_pos.le
          have h2 : x u / K_ub ≤ x u / ceK u :=
            div_le_div_of_nonneg_left (hx_pos u hu_Ico).le (ceK_pos u) (hk_ub u hu_Icc)
          exact le_trans h1 h2
        have h1_sub_neg : 1 - x u / ceK u ≤ 1 - M₁ / K_ub := sub_le_sub_left hratio_le 1
        have h1_sub_M : 1 - M₁ / K_ub < 0 := sub_neg.mpr ((one_lt_div hK_pos).mpr hK_lt)
        have hM₁_pos : 0 < M₁ := lt_trans hK_pos hK_lt
        have hprod1 : (65 - h t₁) * M₁ ≤ (65 - h u) * x u :=
          mul_le_mul hh_u_ge hM₁_lt_x.le hM₁_pos.le (le_trans hh_sub_nonneg hh_u_ge)
        have hstep1 : (65 - h u) * x u * (1 - x u / ceK u) ≤
            (65 - h u) * x u * (1 - M₁ / K_ub) :=
          mul_le_mul_of_nonneg_left h1_sub_neg
            (mul_nonneg (le_trans hh_sub_nonneg hh_u_ge) (hx_pos u hu_Ico).le)
        have hstep2 : (65 - h u) * x u * (1 - M₁ / K_ub) ≤ C :=
          mul_le_mul_of_nonpos_right hprod1 h1_sub_M.le
        linarith [le_trans hstep1 hstep2]
    have hle := hφ_ant (left_mem_Icc.mpr ht₀₁) (right_mem_Icc.mpr ht₀₁) ht₀₁
    dsimp only [φ] at hle
    linarith

/-! ### Stage 1: Bounds on $[0, 1/5]$ -/

private lemma exp_three_gt_ten : (10 : ℝ) < Real.exp 3 := by
  have h1 : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
    have h := Real.add_one_lt_exp (x := (1 / 10 : ℝ)) (by norm_num)
    linarith
  have hpow : (11 / 10 : ℝ) ^ 30 < (Real.exp (1 / 10 : ℝ)) ^ 30 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 10 : ℝ)) ^ 30 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (10 : ℝ) < (11 / 10 : ℝ) ^ 30 := by norm_num
  linarith

private lemma exp_eight_gt_2000 : (2000 : ℝ) < Real.exp 8 := by
  have h1 : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
    have h := Real.add_one_lt_exp (x := (1 / 10 : ℝ)) (by norm_num)
    linarith
  have hpow : (11 / 10 : ℝ) ^ 80 < (Real.exp (1 / 10 : ℝ)) ^ 80 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 10 : ℝ)) ^ 80 = Real.exp 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (2000 : ℝ) < (11 / 10 : ℝ) ^ 80 := by norm_num
  linarith

private lemma vnlm_ce_stage1_below_fifty {h x : ℝ → ℝ} {T t : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ s ∈ Ico 0 T, 0 < x s) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht0 : 0 ≤ t) (htT : t < T) (ht15 : t ≤ 1 / 5) (hh50 : h t ≤ 50) :
    h t < 3 ∧ ∀ s ∈ Icc 0 t, x s ≤ 2 / (1 - (1999 / 2000) * Real.exp (-15 * s)) := by
  obtain ⟨_, hh0, hx0, hch, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩
  let c : ℝ := 1999 / 2000
  have hx_bound : ∀ s ∈ Icc 0 t, x s ≤ 2 / (1 - c * Real.exp (-15 * s)) := by
    intro s hs
    have hden_pos : 0 < 1 - c * Real.exp (-15 * s) := by
      have hexp_le : Real.exp (-15 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hmul : c * Real.exp (-15 * s) ≤ c * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by norm_num [c])
      linarith [show c < 1 by norm_num [c]]
    by_cases hgt2 : ∀ u ∈ Icc 0 s, 2 < x u
    · let w : ℝ → ℝ := fun u ↦ (1 - 2 / x u) * Real.exp (15 * u)
      have hcx_s : ContinuousOn x (Icc 0 s) := hcx.mono (fun u hu ↦ hsub ⟨hu.1, le_trans hu.2 hs.2⟩)
      have hx_s_ne : ∀ u ∈ Icc 0 s, x u ≠ 0 :=
        fun u hu ↦ (hx_pos u (hsub ⟨hu.1, le_trans hu.2 hs.2⟩)).ne'
      have hw_cont : ContinuousOn w (Icc 0 s) :=
        (continuousOn_const.sub (continuousOn_const.div hcx_s hx_s_ne)).mul
          (continuous_const.mul continuous_id).rexp.continuousOn
      have hw_ant : AntitoneOn w (Icc 0 s) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
          (f' := fun u ↦ (2 * ((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2 +
            15 * (1 - 2 / x u)) * Real.exp (15 * u))
          hw_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [interior_Icc] at hu
          have hu_Ioo : u ∈ Ioo 0 T := ⟨hu.1, lt_of_lt_of_le hu.2 (le_trans hs.2 htT.le)⟩
          have dx := (ce_deriv_of_mem hsol hu_Ioo).2
          have hxu_ne : x u ≠ 0 := (hx_pos u ⟨hu.1.le, hu_Ioo.2⟩).ne'
          have dinv : HasDerivAt (fun v ↦ 1 - 2 / x v)
              (2 * ((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2) u := by
            have d1 : HasDerivAt (fun v ↦ (x v)⁻¹)
                (-((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2) u := dx.inv hxu_ne
            have d2 : HasDerivAt (fun v ↦ 1 - 2 * (x v)⁻¹)
                (-(2 * (-((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2))) u :=
              (d1.const_mul 2).const_sub 1
            convert d2 using 1
            · ext v; ring
            · ring
          have dexp : HasDerivAt (fun v ↦ Real.exp (15 * v)) (15 * Real.exp (15 * u)) u := by
            have hlin : HasDerivAt (fun v : ℝ ↦ 15 * v) 15 u := by
              simpa using (hasDerivAt_id u).const_mul 15
            exact hlin.exp.congr_deriv (mul_comm _ _)
          have hprod := dinv.mul dexp
          convert hprod.hasDerivWithinAt using 1
          ring
        · rw [interior_Icc] at hu
          have hu_Ico : u ∈ Ico 0 T := hsub ⟨hu.1.le, le_trans hu.2.le hs.2⟩
          have hhu : h u ≤ 50 := le_trans (hh_mono hu_Ico ⟨ht0, htT⟩ (le_trans hu.2.le hs.2)) hh50
          have hxu_gt2 : 2 < x u := hgt2 u (Ioo_subset_Icc_self hu)
          have hk_le2 : ceK u ≤ 2 := ceK_le_two u
          have hk_pos := ceK_pos u
          have h1x_le : 1 / x u - 1 / ceK u ≤ 1 / x u - 1 / 2 := by gcongr
          have h2 : 2 * ((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2 =
              2 * (65 - h u) * (1 / x u - 1 / ceK u) := by
            have hxne : x u ≠ 0 := (hx_pos u hu_Ico).ne'
            have hkne : ceK u ≠ 0 := hk_pos.ne'
            field_simp [hxne, hkne]
          have hneg : 1 / x u - 1 / 2 < 0 := by
            rw [sub_neg, one_div_lt_one_div (by positivity) (by norm_num)]
            exact hxu_gt2
          have hle1 : 2 * (65 - h u) * (1 / x u - 1 / ceK u) ≤
              2 * (65 - h u) * (1 / x u - 1 / 2) :=
            mul_le_mul_of_nonneg_left h1x_le (by linarith)
          have hle2 : 2 * (65 - h u) * (1 / x u - 1 / 2) ≤ 2 * 15 * (1 / x u - 1 / 2) := by
            have : 15 ≤ 65 - h u := by linarith
            nlinarith [hneg]
          have hsum : 2 * ((65 - h u) * x u * (1 - x u / ceK u)) / x u ^ 2 +
              15 * (1 - 2 / x u) ≤ 0 := by
            rw [h2]
            linarith [show 2 * 15 * (1 / x u - 1 / 2) + 15 * (1 - 2 / x u) = 0 by ring]
          exact mul_nonpos_of_nonpos_of_nonneg hsum (Real.exp_pos _).le
      have hw_le := hw_ant (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
      dsimp only [w] at hw_le
      rw [hx0, mul_zero, Real.exp_zero, mul_one] at hw_le
      have hc_eq : 1 - (2 : ℝ) / 4000 = c := by norm_num [c]
      rw [hc_eq] at hw_le
      have hdiv_le : 1 - 2 / x s ≤ c * Real.exp (-15 * s) := by
        have := mul_le_mul_of_nonneg_right hw_le (Real.exp_pos (-15 * s)).le
        rwa [mul_assoc, ← Real.exp_add, show 15 * s + -15 * s = 0 by ring,
          Real.exp_zero, mul_one] at this
      have h2x_ge : 1 - c * Real.exp (-15 * s) ≤ 2 / x s := by linarith
      rw [le_div_iff₀ hden_pos]
      have hxs_pos := hx_pos s (hsub hs)
      have := mul_le_mul_of_nonneg_left h2x_ge hxs_pos.le
      rwa [mul_div_cancel₀ _ hxs_pos.ne'] at this
    · push Not at hgt2
      obtain ⟨u, hu, hxu_le2⟩ := hgt2
      have hxs_le2 : x s ≤ 2 :=
        vnlm_ce_upper_trap hsol hx_pos hh_mono hu.1 hu.2 (lt_of_le_of_lt hs.2 htT)
          (le_trans (hh_mono (hsub hs) ⟨ht0, htT⟩ hs.2) (le_trans hh50 (by norm_num))) hxu_le2
          (fun v _ ↦ ceK_le_two v) s ⟨hu.2, le_rfl⟩
      have hexp_pos : 0 < c * Real.exp (-15 * s) := mul_pos (by norm_num [c]) (Real.exp_pos _)
      have hden_le1 : 1 - c * Real.exp (-15 * s) ≤ 1 := by linarith
      have h2_le : 2 ≤ 2 / (1 - c * Real.exp (-15 * s)) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      exact le_trans hxs_le2 h2_le
  let ψ : ℝ → ℝ := fun s ↦ h s - (4 / 15) * Real.log (Real.exp (15 * s) - c)
  have harg_pos : ∀ s ≥ 0, 0 < Real.exp (15 * s) - c := by
    intro s hs
    have : 1 ≤ Real.exp (15 * s) := Real.one_le_exp (by linarith)
    linarith [show c < 1 by norm_num [c]]
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := by
    refine (hch.mono hsub).sub (continuousOn_const.mul ?_)
    refine ContinuousOn.log ?_ (fun s hs ↦ (harg_pos s hs.1).ne')
    exact ((continuous_const.mul continuous_id).rexp.sub continuous_const).continuousOn
  have hψ_ant : AntitoneOn ψ (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun u ↦ 2 * x u - 4 * Real.exp (15 * u) / (Real.exp (15 * u) - c))
      hψ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have dh := (ce_deriv_of_mem hsol ⟨hu.1, lt_trans hu.2 htT⟩).1
      have dexp : HasDerivAt (fun v ↦ Real.exp (15 * v) - c) (15 * Real.exp (15 * u)) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ 15 * v) 15 u := by
          simpa using (hasDerivAt_id u).const_mul 15
        exact (hlin.exp.congr_deriv (mul_comm _ _)).sub_const c
      have dlog : HasDerivAt (fun v ↦ (4 / 15) * Real.log (Real.exp (15 * v) - c))
          (4 * Real.exp (15 * u) / (Real.exp (15 * u) - c)) u := by
        have h1 := ((Real.hasDerivAt_log (harg_pos u hu.1.le).ne').comp u dexp).const_mul (4 / 15)
        refine h1.congr_deriv ?_
        ring
      exact (dh.sub dlog).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hxu := hx_bound u (Ioo_subset_Icc_self hu)
      have hden_pos : 0 < 1 - c * Real.exp (-15 * u) := by
        have hexp_le : Real.exp (-15 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
        have hmul : c * Real.exp (-15 * u) ≤ c * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num [c])
        linarith [show c < 1 by norm_num [c]]
      have heq_den : 4 * Real.exp (15 * u) / (Real.exp (15 * u) - c) =
          4 / (1 - c * Real.exp (-15 * u)) := by
        have hexp_ne : Real.exp (15 * u) ≠ 0 := (Real.exp_pos _).ne'
        have hexp_neg : Real.exp (-15 * u) = (Real.exp (15 * u))⁻¹ := by
          rw [show (-15 * u : ℝ) = -(15 * u) by ring, Real.exp_neg]
        rw [hexp_neg]
        field_simp [hexp_ne, hden_pos.ne', (harg_pos u hu.1.le).ne']
      rw [heq_den]
      have h2xu : 2 * x u ≤ 4 / (1 - c * Real.exp (-15 * u)) := by
        calc
          2 * x u ≤ 2 * (2 / (1 - c * Real.exp (-15 * u))) := by linarith
          _ = 4 / (1 - c * Real.exp (-15 * u)) := by ring
      linarith
  have hle := hψ_ant (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  dsimp only [ψ] at hle
  rw [hh0, mul_zero, Real.exp_zero, zero_sub] at hle
  have hc_sub : (1 : ℝ) - c = (2000 : ℝ)⁻¹ := by norm_num [c]
  rw [hc_sub, Real.log_inv] at hle
  have hlog2000 : Real.log 2000 < 8 := by
    rw [← Real.log_exp 8]
    exact Real.log_lt_log (by norm_num) exp_eight_gt_2000
  have hlog_ub : Real.log (Real.exp (15 * t) - c) ≤ 3 := by
    have hpos1 : 0 < Real.exp (15 * t) - c := harg_pos t ht0
    have hle_exp : Real.exp (15 * t) - c ≤ Real.exp 3 := by
      have hc_pos : 0 < c := by norm_num [c]
      have h15t : Real.exp (15 * t) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
      linarith
    calc
      Real.log (Real.exp (15 * t) - c) ≤ Real.log (Real.exp 3) := Real.log_le_log hpos1 hle_exp
      _ = 3 := Real.log_exp 3
  have hht_lt : h t < 3 := by linarith
  exact ⟨hht_lt, hx_bound⟩

/-- Stage 1 uniform bounds on $[0, \min(T, 1/5)]$: $h(t) < 3$ and $x(t) \le 4000$, and if
$1/5 < T$, then $h(1/5) < 3$ and $x(1/5) \le 9/4$. -/
theorem vnlm_ce_stage1 {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T)) :
    (∀ t ∈ Ico 0 T, t ≤ 1 / 5 → h t < 3 ∧ x t ≤ 4000) ∧
      (1 / 5 < T → h (1 / 5) < 3 ∧ x (1 / 5) ≤ 9 / 4) := by
  have hh_lt3 : ∀ t ∈ Ico 0 T, t ≤ 1 / 5 → h t < 3 := by
    intro t ht ht15
    by_contra hnot
    push Not at hnot
    obtain ⟨_, hh0, _, hch, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
    have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
    by_cases h50 : 50 ≤ h t
    · obtain ⟨τ, hτ, hhτ_eq, _⟩ := ce_first_hit (hch.mono hsub) ht.1 (by linarith) h50
      have hlt3 := (vnlm_ce_stage1_below_fifty hsol hx_pos hh_mono hτ.1.le
        (lt_of_le_of_lt hτ.2 ht.2) (le_trans hτ.2 ht15) hhτ_eq.le).1
      linarith
    · push Not at h50
      exact absurd (vnlm_ce_stage1_below_fifty hsol hx_pos hh_mono ht.1 ht.2 ht15 h50.le).1
        (not_lt_of_ge hnot)
  have hmain : ∀ t ∈ Ico 0 T, t ≤ 1 / 5 → h t < 3 ∧ x t ≤ 4000 := by
    intro t ht ht15
    have hht := hh_lt3 t ht ht15
    obtain ⟨_, _, hx0, _, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
    have hxt : x t ≤ 4000 :=
      vnlm_ce_upper_trap hsol hx_pos hh_mono le_rfl ht.1 ht.2 (by linarith) (by rw [hx0])
        (fun u _ ↦ le_trans (ceK_le_two u) (by norm_num)) t ⟨ht.1, le_rfl⟩
    exact ⟨hht, hxt⟩
  refine ⟨hmain, fun h15 ↦ ?_⟩
  have hht := hh_lt3 (1 / 5) ⟨by norm_num, h15⟩ le_rfl
  have hbound := (vnlm_ce_stage1_below_fifty hsol hx_pos hh_mono (by norm_num) h15 le_rfl
    (by linarith)).2 (1 / 5) ⟨by norm_num, le_rfl⟩
  have hexp_neg3 : Real.exp (-15 * (1 / 5 : ℝ)) < 1 / 10 := by
    have heq : (-15 * (1 / 5 : ℝ)) = -3 := by ring
    rw [heq, Real.exp_neg]
    calc
      (Real.exp 3)⁻¹ < (10 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) exp_three_gt_ten
      _ = 1 / 10 := by norm_num
  have hden_ge : 9 / 10 ≤ 1 - (1999 / 2000) * Real.exp (-15 * (1 / 5 : ℝ)) := by
    linarith [Real.exp_pos (-15 * (1 / 5 : ℝ))]
  have hx15_le : 2 / (1 - (1999 / 2000) * Real.exp (-15 * (1 / 5 : ℝ))) ≤ 20 / 9 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hht, le_trans hbound (le_trans hx15_le (by norm_num))⟩

/-! ### Stage 2: Bounds on $[0, 20]$ and $h(263/10) > 65$ -/

private lemma ce_advance_decay {h x : ℝ → ℝ} {T τ : ℝ} (a b H_a H_b K_ub M₀ M₁ : ℝ)
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hτ_lt : τ < T) (hhτ : h τ ≤ 65)
    (hprev : (τ ≤ a → h τ ≤ H_a) ∧ (a ≤ τ → h a ≤ H_a ∧ x a ≤ M₀))
    (hH : H_b = H_a + 2 * M₀ * (b - a))
    (hK_pos : 0 < K_ub) (hK_lt : K_ub < M₁) (hM₁_le : M₁ ≤ M₀)
    (hk_ub : ∀ s ∈ Icc a b, ceK s ≤ K_ub)
    (hstep : M₀ + (65 - H_b) * M₁ * (1 - M₁ / K_ub) * (b - a) ≤ M₁) :
    (τ ≤ b → h τ ≤ H_b) ∧ (b ≤ τ → h b ≤ H_b ∧ x b ≤ M₁) := by
  have hM₀_nonneg : 0 ≤ M₀ := le_trans (le_trans hK_pos.le hK_lt.le) hM₁_le
  refine ⟨fun hτb ↦ ?_, fun hbτ ↦ ?_⟩
  · rcases le_or_gt τ a with hτa | haτ
    · have := hprev.1 hτa
      have hdt : 0 ≤ 2 * M₀ * (b - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
      linarith
    · obtain ⟨hha, hxa⟩ := hprev.2 haτ.le
      have hx_ub : ∀ s ∈ Icc a τ, x s ≤ M₀ :=
        vnlm_ce_upper_trap hsol hx_pos hh_mono ha haτ.le hτ_lt hhτ hxa
          (fun u hu ↦ le_trans (hk_ub u ⟨hu.1, le_trans hu.2 hτb⟩)
            (le_trans hK_lt.le hM₁_le))
      have hh_diff := vnlm_ce_h_growth_le hsol ha haτ.le hτ_lt hx_ub
      have hdiff_le : 2 * M₀ * (τ - a) ≤ 2 * M₀ * (b - a) := by gcongr
      linarith
  · have haτ : a ≤ τ := le_trans hab hbτ
    obtain ⟨hha, hxa⟩ := hprev.2 haτ
    have hb_lt : b < T := lt_of_le_of_lt hbτ hτ_lt
    have hh_b_le : h b ≤ 65 :=
      le_trans (hh_mono ⟨le_trans ha hab, hb_lt⟩ ⟨le_trans ha haτ, hτ_lt⟩ hbτ) hhτ
    have hx_ub : ∀ s ∈ Icc a b, x s ≤ M₀ :=
      vnlm_ce_upper_trap hsol hx_pos hh_mono ha hab hb_lt hh_b_le hxa
        (fun u hu ↦ le_trans (hk_ub u hu) (le_trans hK_lt.le hM₁_le))
    have hh_diff := vnlm_ce_h_growth_le hsol ha hab hb_lt hx_ub
    have hhb : h b ≤ H_b := by linarith
    have hneg_prod : M₁ * (1 - M₁ / K_ub) * (b - a) ≤ 0 := by
      have h1 : 1 - M₁ / K_ub < 0 := sub_neg.mpr ((one_lt_div hK_pos).mpr hK_lt)
      have hM₁_pos : 0 < M₁ := lt_trans hK_pos hK_lt
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hM₁_pos.le h1.le)
        (sub_nonneg.mpr hab)
    have hstep_b : M₀ + (65 - h b) * M₁ * (1 - M₁ / K_ub) * (b - a) ≤ M₁ := by
      have h65 : 65 - H_b ≤ 65 - h b := by linarith
      have hcmp : (65 - h b) * (M₁ * (1 - M₁ / K_ub) * (b - a)) ≤
          (65 - H_b) * (M₁ * (1 - M₁ / K_ub) * (b - a)) :=
        mul_le_mul_of_nonpos_right h65 hneg_prod
      linarith
    exact ⟨hhb, vnlm_ce_decay_step hsol hx_pos hh_mono ha hab hb_lt hh_b_le hK_pos hK_lt hk_ub
      hxa hstep_b⟩

private lemma ce_advance_trap {h x : ℝ → ℝ} {T τ : ℝ} (a b H_a H_b M₀ M₁ : ℝ)
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hτ_lt : τ < T) (hhτ : h τ ≤ 65)
    (hprev : (τ ≤ a → h τ ≤ H_a) ∧ (a ≤ τ → h a ≤ H_a ∧ x a ≤ M₀))
    (hH : H_b = H_a + 2 * M₁ * (b - a)) (hM₀_le : M₀ ≤ M₁) (hM₁_nonneg : 0 ≤ M₁)
    (hk_ub : ∀ s ∈ Icc a b, ceK s ≤ M₁) :
    (τ ≤ b → h τ ≤ H_b) ∧ (b ≤ τ → h b ≤ H_b ∧ x b ≤ M₁) := by
  refine ⟨fun hτb ↦ ?_, fun hbτ ↦ ?_⟩
  · rcases le_or_gt τ a with hτa | haτ
    · have := hprev.1 hτa
      have hdt : 0 ≤ 2 * M₁ * (b - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
      linarith
    · obtain ⟨hha, hxa⟩ := hprev.2 haτ.le
      have hx_ub : ∀ s ∈ Icc a τ, x s ≤ M₁ :=
        vnlm_ce_upper_trap hsol hx_pos hh_mono ha haτ.le hτ_lt hhτ (le_trans hxa hM₀_le)
          (fun u hu ↦ hk_ub u ⟨hu.1, le_trans hu.2 hτb⟩)
      have hh_diff := vnlm_ce_h_growth_le hsol ha haτ.le hτ_lt hx_ub
      have hdiff_le : 2 * M₁ * (τ - a) ≤ 2 * M₁ * (b - a) := by gcongr
      linarith
  · have haτ : a ≤ τ := le_trans hab hbτ
    obtain ⟨hha, hxa⟩ := hprev.2 haτ
    have hb_lt : b < T := lt_of_le_of_lt hbτ hτ_lt
    have hh_b_le : h b ≤ 65 :=
      le_trans (hh_mono ⟨le_trans ha hab, hb_lt⟩ ⟨le_trans ha haτ, hτ_lt⟩ hbτ) hhτ
    have hx_ub : ∀ s ∈ Icc a b, x s ≤ M₁ :=
      vnlm_ce_upper_trap hsol hx_pos hh_mono ha hab hb_lt hh_b_le (le_trans hxa hM₀_le) hk_ub
    have hh_diff := vnlm_ce_h_growth_le hsol ha hab hb_lt hx_ub
    exact ⟨by linarith, hx_ub b ⟨hab, le_rfl⟩⟩

private lemma vnlm_ce_sub20_chain {h x : ℝ → ℝ} {T τ : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (hτ0 : 0 ≤ τ) (hτ20 : τ ≤ 20) (hτT : τ < T) (hhτ : h τ ≤ 65) :
    h τ ≤ 6498 / 100 ∧ (τ = 20 → x 20 ≤ 5 / 4) := by
  have h1 := vnlm_ce_stage1 hsol hx_pos hh_mono
  have s0 : (τ ≤ 1 / 5 → h τ ≤ 3) ∧ (1 / 5 ≤ τ → h (1 / 5) ≤ 3 ∧ x (1 / 5) ≤ 9 / 4) := by
    refine ⟨fun hτ15 ↦ (h1.1 τ ⟨hτ0, hτT⟩ hτ15).1.le, fun h15τ ↦ ?_⟩
    have h15T : 1 / 5 < T := lt_of_le_of_lt h15τ hτT
    exact ⟨(h1.2 h15T).1.le, (h1.2 h15T).2⟩
  have s1 := ce_advance_decay (1 / 5) (6 / 5) 3 (15 / 2) 2 (9 / 4) (41 / 20)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun u _ ↦ ceK_le_two u) (by norm_num)
  have s2 := ce_advance_trap (6 / 5) (5 / 2) (15 / 2) (1283 / 100) (41 / 20) (41 / 20)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s1 (by norm_num) le_rfl
    (by norm_num) (fun u _ ↦ le_trans (ceK_le_two u) (by norm_num))
  have s3 := ce_advance_decay (5 / 2) (7 / 2) (1283 / 100) (1693 / 100) (31 / 16)
    (41 / 20) (39 / 20) hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u hu ↦ ceK_le_31_16 ⟨hu.1, le_trans hu.2 (by norm_num)⟩) (by norm_num)
  have s4 := ce_advance_trap (7 / 2) 5 (1693 / 100) (1139 / 50) (39 / 20) (39 / 20)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s3 (by norm_num) le_rfl
    (by norm_num) (fun u hu ↦ le_trans (ceK_le_31_16 ⟨le_trans (by norm_num) hu.1, hu.2⟩)
      (by norm_num))
  have s5 := ce_advance_decay 5 6 (1139 / 50) (667 / 25) (7 / 4) (39 / 20) (9 / 5)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s4 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu ↦ ceK_le_7_4 ⟨hu.1, le_trans hu.2 (by norm_num)⟩) (by norm_num)
  have s6 := ce_advance_trap 6 (15 / 2) (667 / 25) (802 / 25) (9 / 5) (9 / 5)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s5 (by norm_num) le_rfl
    (by norm_num) (fun u hu ↦ le_trans (ceK_le_7_4 ⟨le_trans (by norm_num) hu.1, hu.2⟩)
      (by norm_num))
  have s7 := ce_advance_decay (15 / 2) (17 / 2) (802 / 25) (892 / 25) (3 / 2) (9 / 5) (31 / 20)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s6 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu ↦ ceK_le_3_2 ⟨hu.1, le_trans hu.2 (by norm_num)⟩) (by norm_num)
  have s8 := ce_advance_trap (17 / 2) 10 (892 / 25) (4033 / 100) (31 / 20) (31 / 20)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s7 (by norm_num) le_rfl
    (by norm_num) (fun u hu ↦ le_trans (ceK_le_3_2 ⟨le_trans (by norm_num) hu.1, hu.2⟩)
      (by norm_num))
  have s9 := ce_advance_decay 10 11 (4033 / 100) (4343 / 100) (5 / 4) (31 / 20) (13 / 10)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu ↦ ceK_le_5_4_left ⟨hu.1, le_trans hu.2 (by norm_num)⟩) (by norm_num)
  have s10 := ce_advance_trap 11 (25 / 2) (4343 / 100) (4733 / 100) (13 / 10) (13 / 10)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s9 (by norm_num) le_rfl
    (by norm_num) (fun u hu ↦ le_trans (ceK_le_5_4_left ⟨le_trans (by norm_num) hu.1, hu.2⟩)
      (by norm_num))
  have s11 := ce_advance_decay (25 / 2) (27 / 2) (4733 / 100) (4993 / 100) (15 / 14)
    (13 / 10) (11 / 10) hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u hu ↦ ceK_le_15_14 ⟨hu.1, le_trans hu.2 (by norm_num)⟩) (by norm_num)
  have s12 := ce_advance_trap (27 / 2) (35 / 2) (4993 / 100) (5873 / 100) (11 / 10) (11 / 10)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s11 (by norm_num) le_rfl
    (by norm_num) (fun u hu ↦ le_trans (ceK_le_15_14 ⟨le_trans (by norm_num) hu.1, hu.2⟩)
      (by norm_num))
  have s13 := ce_advance_trap (35 / 2) 20 (5873 / 100) (6498 / 100) (11 / 10) (5 / 4)
    hsol hx_pos hh_mono (by norm_num) (by norm_num) hτT hhτ s12 (by norm_num) (by norm_num)
    (by norm_num) (fun _ hu ↦ ceK_le_5_4_right hu)
  exact ⟨s13.1 hτ20, fun hEq ↦ (s13.2 hEq.ge).2⟩

/-- Stage 2 uniform bounds on $[0, \min(T, 20)]$: $h(t) \le 6498 / 100 < 65$ and $x(t) \le 4000$,
and if $20 < T$, then $h(20) \le 6498 / 100 < 65$ and $x(20) \le 5 / 4 = k(20)$. -/
theorem vnlm_ce_stage2_le_20 {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T)) :
    (∀ t ∈ Ico 0 T, t ≤ 20 → h t ≤ 6498 / 100 ∧ x t ≤ 4000) ∧
      (20 < T → h 20 ≤ 6498 / 100 ∧ x 20 ≤ 5 / 4) := by
  have hh_lt65 : ∀ t ∈ Ico 0 T, t ≤ 20 → h t ≤ 6498 / 100 := by
    intro t ht ht20
    by_cases hh65 : 65 ≤ h t
    · obtain ⟨_, hh0, _, hch, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
      have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
      obtain ⟨τ, hτ, hhτ_eq, _⟩ := ce_first_hit (hch.mono hsub) ht.1 (by linarith) hh65
      have hbd := (vnlm_ce_sub20_chain hsol hx_pos hh_mono hτ.1.le (le_trans hτ.2 ht20)
        (lt_of_le_of_lt hτ.2 ht.2) hhτ_eq.le).1
      linarith
    · push Not at hh65
      exact (vnlm_ce_sub20_chain hsol hx_pos hh_mono ht.1 ht20 ht.2 hh65.le).1
  have hmain : ∀ t ∈ Ico 0 T, t ≤ 20 → h t ≤ 6498 / 100 ∧ x t ≤ 4000 := by
    intro t ht ht20
    have hht := hh_lt65 t ht ht20
    obtain ⟨_, _, hx0, _, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
    have hxt : x t ≤ 4000 :=
      vnlm_ce_upper_trap hsol hx_pos hh_mono le_rfl ht.1 ht.2 (by linarith) (by rw [hx0])
        (fun u _ ↦ le_trans (ceK_le_two u) (by norm_num)) t ⟨ht.1, le_rfl⟩
    exact ⟨hht, hxt⟩
  refine ⟨hmain, fun h20 ↦ ?_⟩
  have hh20 := hh_lt65 20 ⟨by norm_num, h20⟩ le_rfl
  exact ⟨hh20, (vnlm_ce_sub20_chain hsol hx_pos hh_mono (by norm_num) le_rfl h20
    (by linarith)).2 rfl⟩

/-- If $263 / 10 < T$, then $65 < h(263 / 10)$. -/
theorem vnlm_ce_h_gt_65_at_263_div_10 {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (hT : 263 / 10 < T) : 65 < h (263 / 10) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨_, hh0, hx0, _, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hx_ge1 : ∀ s ∈ Icc (0 : ℝ) (263 / 10), 1 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono le_rfl (by norm_num) hT hnot (by rw [hx0]; norm_num)
      (fun u _ ↦ ceK_ge_one u)
  have hx_1 : ∀ s ∈ Icc (0 : ℝ) (5 / 2), 27 / 14 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono le_rfl (by norm_num)
      (lt_trans (by norm_num) hT)
      (le_trans (hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩ ⟨by norm_num, hT⟩
        (by norm_num)) hnot)
      (by rw [hx0]; norm_num) (fun _ hu ↦ ceK_ge_27_14_init hu)
  have hx_2 : ∀ s ∈ Icc (5 / 2 : ℝ) 5, 7 / 4 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono (by norm_num) (by norm_num)
      (lt_trans (by norm_num) hT)
      (le_trans (hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩ ⟨by norm_num, hT⟩
        (by norm_num)) hnot)
      (le_trans (by norm_num) (hx_1 (5 / 2) ⟨by norm_num, le_rfl⟩)) (fun _ hu ↦ ceK_ge_7_4 hu)
  have hx_3 : ∀ s ∈ Icc (5 : ℝ) (15 / 2), 3 / 2 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono (by norm_num) (by norm_num)
      (lt_trans (by norm_num) hT)
      (le_trans (hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩ ⟨by norm_num, hT⟩
        (by norm_num)) hnot)
      (le_trans (by norm_num) (hx_2 5 ⟨by norm_num, le_rfl⟩)) (fun _ hu ↦ ceK_ge_3_2 hu)
  have hx_4 : ∀ s ∈ Icc (15 / 2 : ℝ) 10, 5 / 4 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono (by norm_num) (by norm_num)
      (lt_trans (by norm_num) hT)
      (le_trans (hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩ ⟨by norm_num, hT⟩
        (by norm_num)) hnot)
      (le_trans (by norm_num) (hx_3 (15 / 2) ⟨by norm_num, le_rfl⟩)) (fun _ hu ↦ ceK_ge_5_4 hu)
  have hx_5 : ∀ s ∈ Icc (10 : ℝ) (25 / 2), 17 / 16 ≤ x s :=
    vnlm_ce_lower_trap hsol hx_pos hh_mono (by norm_num) (by norm_num)
      (lt_trans (by norm_num) hT)
      (le_trans (hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩ ⟨by norm_num, hT⟩
        (by norm_num)) hnot)
      (le_trans (by norm_num) (hx_4 10 ⟨by norm_num, le_rfl⟩)) (fun _ hu ↦ ceK_ge_17_16 hu)
  have hx_6 : ∀ s ∈ Icc (25 / 2 : ℝ) (263 / 10), 1 ≤ x s :=
    fun s hs ↦ hx_ge1 s ⟨le_trans (by norm_num) hs.1, hs.2⟩
  have hg1 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) (lt_trans (by norm_num) hT) hx_1
  have hg2 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) (lt_trans (by norm_num) hT) hx_2
  have hg3 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) (lt_trans (by norm_num) hT) hx_3
  have hg4 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) (lt_trans (by norm_num) hT) hx_4
  have hg5 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) (lt_trans (by norm_num) hT) hx_5
  have hg6 := vnlm_ce_h_growth_ge hsol (by norm_num) (by norm_num) hT hx_6
  linarith

end Papers.arxiv_2310_03058
