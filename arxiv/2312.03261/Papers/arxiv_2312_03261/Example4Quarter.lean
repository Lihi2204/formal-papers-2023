module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.Example4
public import Papers.arxiv_2312_03261.HypergeometricSeries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Example 4 (`r = 1 / 4`): Closed-Form Hypergeometric Identity

This module formalizes the quarter-rational (`r = 1 / 4`) closed-form hypergeometric identity
(in terms of canonical `Complex.hypergeometric1F2`) in Example 4 of Alexey Kuznetsov,
*Series expansions for the Riemann zeta function* (`arXiv:2312.03261v2`), working under
standard Lean axioms.

## Main declarations

* **Quarter-rational `r = 1 / 4` closed-form hypergeometric identity**:
  `example_4_quarter_mellinKernelLog_eq`, `example_4_quarter_mellinKernel_eq`.

## Source correspondence

* Section 2, Example 4 (lines 531–540) of `arXiv:2312.03261v2`.
-/

public section

noncomputable section

open Complex Real Filter Finset Set MeasureTheory Topology
open scoped Nat

namespace Papers.arxiv_2312_03261

/-! ### Quarter-Rational (`r = 1 / 4`) Closed-Form Hypergeometric Identity -/

private def quarterDomain : Set ℂ :=
  {s : ℂ | -4 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)}

private lemma isOpen_quarterDomain : IsOpen quarterDomain := by
  rw [Metric.isOpen_iff]
  intro s ⟨hs_re, hs_even⟩
  set m : ℤ := round (s.re / 2)
  have hsm_pos : 0 < ‖s - 2 * (m : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hs_even m))
  set ρ : ℝ := min (min (s.re + 4) 1) ‖s - 2 * (m : ℂ)‖ / 2
  have hρ : 0 < ρ :=
    half_pos (lt_min (lt_min (by linarith) zero_lt_one) hsm_pos)
  refine ⟨ρ, hρ, fun w hw ↦ ?_⟩
  have hws : ‖w - s‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hρ1 : ρ ≤ (s.re + 4) / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hρ2 : ρ ≤ 1 / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hρ3 : ρ ≤ ‖s - 2 * (m : ℂ)‖ / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hre_diff : |w.re - s.re| < ρ :=
    (Complex.abs_re_le_norm (w - s)).trans_lt (by simpa [Complex.sub_re] using hws)
  refine ⟨by linarith [(abs_lt.mp hre_diff).1], fun k hk ↦ ?_⟩
  by_cases hkm : k = m
  · rw [hkm] at hk
    have : ‖s - 2 * (m : ℂ)‖ = ‖w - s‖ := by rw [hk, norm_sub_rev]
    linarith
  · have hround : |s.re / 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (s.re / 2)
    have hkm1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr hkm)
      exact_mod_cast this
    have htri : |(k : ℝ) - (m : ℝ)| - |s.re / 2 - (m : ℝ)| ≤ |s.re / 2 - (k : ℝ)| := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) - (m : ℝ)) (s.re / 2 - (m : ℝ))
      simpa [sub_sub_sub_cancel_right, abs_sub_comm] using this
    have hsk : (1 : ℝ) ≤ |s.re - 2 * (k : ℝ)| := by
      have : |s.re - 2 * (k : ℝ)| = 2 * |s.re / 2 - (k : ℝ)| := by
        rw [show s.re - 2 * (k : ℝ) = 2 * (s.re / 2 - (k : ℝ)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hwk : w.re = 2 * (k : ℝ) := by
      have := congrArg Complex.re hk; simpa using this
    rw [hwk, abs_sub_comm] at hre_diff
    linarith

private lemma isPreconnected_quarterDomain : IsPreconnected quarterDomain := by
  set Hpos : Set ℂ := {z : ℂ | -4 < z.re ∧ 0 < z.im}
  set Hneg : Set ℂ := {z : ℂ | -4 < z.re ∧ z.im < 0}
  set V0 : Set ℂ := {z : ℂ | z.re = -(1 / 4 : ℝ)}
  have hHpos_sub : Hpos ⊆ quarterDomain := fun z ⟨hre, him⟩ ↦ ⟨hre, fun k hk ↦ by
    have := congrArg Complex.im hk; simp at this; linarith⟩
  have hHneg_sub : Hneg ⊆ quarterDomain := fun z ⟨hre, him⟩ ↦ ⟨hre, fun k hk ↦ by
    have := congrArg Complex.im hk; simp at this; linarith⟩
  have hV0_sub : V0 ⊆ quarterDomain := fun z hz ↦ ⟨by rw [hz]; norm_num, fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
      Complex.intCast_im, mul_zero, sub_zero] at hre
    have hz' : z.re = -(1 / 4 : ℝ) := hz
    have hk_eq : (k : ℝ) = -(1 / 8 : ℝ) := by linarith
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have h2 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega⟩
  have hHpos_conn : IsPreconnected Hpos := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    refine ⟨?_, ?_⟩
    · change -4 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hx.1, hy.1]
    · change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hx.2, hy.2]
  have hHneg_conn : IsPreconnected Hneg := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    refine ⟨?_, ?_⟩
    · change -4 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hx.1, hy.1]
    · change (a • x + b • y).im < 0
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hx.2, hy.2]
  have hV0_conn : IsPreconnected V0 := by
    refine Convex.isPreconnected fun x hx y hy a b _ _ hab ↦ ?_
    change (a • x + b • y).re = -(1 / 4 : ℝ)
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re = -(1 / 4 : ℝ) := hx
    have hy' : y.re = -(1 / 4 : ℝ) := hy
    rw [hx', hy']; linarith
  set B : Set ℂ := (Hpos ∪ V0) ∪ Hneg
  have hB_conn : IsPreconnected B := by
    have h1 : IsPreconnected (Hpos ∪ V0) :=
      hHpos_conn.union (-(1 / 4 : ℂ) + Complex.I) (by simp [Hpos]; norm_num)
        (by simp [V0]) hV0_conn
    exact h1.union (-(1 / 4 : ℂ) - Complex.I) (Or.inr (by simp [V0]))
      (by simp [Hneg]; norm_num) hHneg_conn
  have hB_sub : B ⊆ quarterDomain := Set.union_subset (Set.union_subset hHpos_sub hV0_sub) hHneg_sub
  set s₀ : ℂ := -(1 / 4 : ℂ) + Complex.I
  have hs₀_B : s₀ ∈ B := Or.inl (Or.inl (by simp [s₀, Hpos]; norm_num))
  have hcover : ∀ s ∈ quarterDomain, ∃ C : Set ℂ,
      IsPreconnected C ∧ C ⊆ quarterDomain ∧ s₀ ∈ C ∧ s ∈ C := by
    intro s ⟨hs_re, hs_even⟩
    rcases lt_trichotomy s.im 0 with him | him | him
    · exact ⟨B, hB_conn, hB_sub, hs₀_B, Or.inr ⟨hs_re, him⟩⟩
    · set Vs : Set ℂ := {z : ℂ | z.re = s.re}
      have hVs_sub : Vs ⊆ quarterDomain := fun z hz ↦ ⟨by rw [hz]; exact hs_re, fun k hk ↦ by
        apply hs_even k
        apply Complex.ext
        · have := congrArg Complex.re hk; rw [hz] at this; exact this
        · simp [him]⟩
      have hVs_conn : IsPreconnected Vs := by
        refine Convex.isPreconnected fun x hx y hy a b _ _ hab ↦ ?_
        change (a • x + b • y).re = s.re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hx' : x.re = s.re := hx
        have hy' : y.re = s.re := hy
        rw [hx', hy', ← add_mul, hab, one_mul]
      refine ⟨B ∪ Vs, hB_conn.union ((s.re : ℂ) + Complex.I)
        (Or.inl (Or.inl (by simp [Hpos, hs_re]))) (by simp [Vs]) hVs_conn,
        Set.union_subset hB_sub hVs_sub, Or.inl hs₀_B, Or.inr rfl⟩
    · exact ⟨B, hB_conn, hB_sub, hs₀_B, Or.inl (Or.inl ⟨hs_re, him⟩)⟩
  choose C hC_conn hC_sub hs₀_C hs_C using hcover
  have heq : quarterDomain = ⋃ s : quarterDomain, C s.1 s.2 := by
    ext z
    simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun hz ↦ ⟨z, hz, hs_C z hz⟩, fun ⟨s, hs, hz⟩ ↦ hC_sub s hs hz⟩
  rw [heq]
  exact isPreconnected_iUnion ⟨s₀, Set.mem_iInter.mpr fun s ↦ hs₀_C s.1 s.2⟩
    (fun s ↦ hC_conn s.1 s.2)

private lemma quarter_half_sub_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (n : ℕ) :
    1 / 2 - s / 4 ≠ -(n : ℂ) := by
  intro h
  apply hs (2 * (n : ℤ) + 1)
  push_cast
  linear_combination -4 * h

private lemma quarter_one_sub_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (n : ℕ) :
    1 - s / 4 ≠ -(n : ℂ) := by
  intro h
  apply hs (2 * (n : ℤ) + 2)
  push_cast
  linear_combination -4 * h

private lemma analyticOnNhd_quarter_hypergeom (z : ℂ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) z)
      quarterDomain := by
  intro s₀ hs₀
  obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.mp isOpen_quarterDomain s₀ hs₀
  set ρ : ℝ := ρ' / 2
  have hρ : 0 < ρ := half_pos hρ'
  have hcb_sub : Metric.closedBall s₀ ρ ⊆ quarterDomain :=
    (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball'
  set f : ℕ → ℂ → ℂ := fun m s ↦
    z ^ m / ((ascPochhammer ℂ m).eval (1 / 2 - s / 4) * (ascPochhammer ℂ m).eval (1 - s / 4))
  have hf_diff : ∀ m : ℕ, DifferentiableOn ℂ (f m) (Metric.ball s₀ ρ) := by
    intro m s hs
    have hs_dom : s ∈ quarterDomain := hcb_sub (Metric.ball_subset_closedBall hs)
    have h1_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval (1 / 2 - w / 4)) s :=
      (Polynomial.differentiable (ascPochhammer ℂ m)).differentiableAt.comp s (by fun_prop)
    have h2_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval (1 - w / 4)) s :=
      (Polynomial.differentiable (ascPochhammer ℂ m)).differentiableAt.comp s (by fun_prop)
    have hden_ne : (ascPochhammer ℂ m).eval (1 / 2 - s / 4) *
        (ascPochhammer ℂ m).eval (1 - s / 4) ≠ 0 :=
      mul_ne_zero (ascPochhammer_eval_ne_zero (quarter_half_sub_ne_neg_nat hs_dom.2) m)
        (ascPochhammer_eval_ne_zero (quarter_one_sub_ne_neg_nat hs_dom.2) m)
    exact ((differentiableAt_const _).div (h1_diff.mul h2_diff) hden_ne).differentiableWithinAt
  -- Uniform M-test bound on `Metric.closedBall s₀ ρ`
  obtain ⟨M, hM⟩ := exists_nat_ge (‖1 / 2 - s₀ / 4‖ + ‖1 - s₀ / 4‖ + ρ / 4 + 2)
  have hcb_ne : (Metric.closedBall s₀ ρ).Nonempty := ⟨s₀, Metric.mem_closedBall_self hρ.le⟩
  have hcb_comp : IsCompact (Metric.closedBall s₀ ρ) := isCompact_closedBall s₀ ρ
  have hc1_ex : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ s ∈ Metric.closedBall s₀ ρ,
      c₁ ≤ ‖(ascPochhammer ℂ M).eval (1 / 2 - s / 4)‖ := by
    have hcont : ContinuousOn (fun s : ℂ ↦ ‖(ascPochhammer ℂ M).eval (1 / 2 - s / 4)‖)
        (Metric.closedBall s₀ ρ) :=
      ((Polynomial.continuous_aeval _).comp (by fun_prop)).norm.continuousOn
    obtain ⟨s₁, hs₁, hmin⟩ := hcb_comp.exists_isMinOn hcb_ne hcont
    exact ⟨‖(ascPochhammer ℂ M).eval (1 / 2 - s₁ / 4)‖,
      norm_pos_iff.mpr (ascPochhammer_eval_ne_zero
        (quarter_half_sub_ne_neg_nat (hcb_sub hs₁).2) M),
      fun s hs ↦ hmin hs⟩
  have hc2_ex : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s ∈ Metric.closedBall s₀ ρ,
      c₂ ≤ ‖(ascPochhammer ℂ M).eval (1 - s / 4)‖ := by
    have hcont : ContinuousOn (fun s : ℂ ↦ ‖(ascPochhammer ℂ M).eval (1 - s / 4)‖)
        (Metric.closedBall s₀ ρ) :=
      ((Polynomial.continuous_aeval _).comp (by fun_prop)).norm.continuousOn
    obtain ⟨s₂, hs₂, hmin⟩ := hcb_comp.exists_isMinOn hcb_ne hcont
    exact ⟨‖(ascPochhammer ℂ M).eval (1 - s₂ / 4)‖,
      norm_pos_iff.mpr (ascPochhammer_eval_ne_zero
        (quarter_one_sub_ne_neg_nat (hcb_sub hs₂).2) M),
      fun s hs ↦ hmin hs⟩
  obtain ⟨c₁, hc₁, hlb₁⟩ := hc1_ex
  obtain ⟨c₂, hc₂, hlb₂⟩ := hc2_ex
  have hpoch_step : ∀ {b : ℂ} {c : ℝ}, 0 < c → ‖b‖ + 1 ≤ (M : ℝ) →
      c ≤ ‖(ascPochhammer ℂ M).eval b‖ →
      ∀ k : ℕ, c * (k ! : ℝ) ≤ ‖(ascPochhammer ℂ (M + k)).eval b‖ := by
    intro b c hc hb hbase k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [← Nat.add_assoc, ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul]
      have hstep : ((k + 1 : ℕ) : ℝ) ≤ ‖b + ((M + k : ℕ) : ℂ)‖ := by
        have htri : ‖((M + k : ℕ) : ℂ)‖ - ‖b‖ ≤ ‖((M + k : ℕ) : ℂ) + b‖ := by
          have := norm_sub_norm_le (((M + k : ℕ) : ℂ)) (-b)
          simpa [norm_neg, sub_neg_eq_add] using this
        have hcomm : ((M + k : ℕ) : ℂ) + b = b + ((M + k : ℕ) : ℂ) := add_comm _ _
        rw [hcomm, Complex.norm_natCast] at htri
        push_cast at htri ⊢
        linarith
      calc c * (((k + 1 : ℕ) : ℝ) * (k ! : ℝ))
          = (c * (k ! : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
        _ ≤ ‖(ascPochhammer ℂ (M + k)).eval b‖ * ‖b + ((M + k : ℕ) : ℂ)‖ :=
            mul_le_mul ih hstep (by positivity) (norm_nonneg _)
  set R : ℝ := max ‖z‖ 1
  have htail_bound : ∀ k : ℕ, ∀ s ∈ Metric.closedBall s₀ ρ,
      ‖f (M + k) s‖ ≤ (R ^ M / (c₁ * c₂)) * (R ^ k / (k ! : ℝ)) := by
    intro k s hs
    have hdist : ‖s - s₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hb1 : ‖1 / 2 - s / 4‖ + 1 ≤ (M : ℝ) := by
      have : ‖1 / 2 - s / 4‖ ≤ ‖1 / 2 - s₀ / 4‖ + ρ / 4 := by
        have heq : 1 / 2 - s / 4 = (1 / 2 - s₀ / 4) - (s - s₀) / 4 := by ring
        rw [heq]
        calc ‖(1 / 2 - s₀ / 4) - (s - s₀) / 4‖
            ≤ ‖1 / 2 - s₀ / 4‖ + ‖(s - s₀) / 4‖ := norm_sub_le _ _
          _ = ‖1 / 2 - s₀ / 4‖ + ‖s - s₀‖ / 4 := by rw [norm_div]; norm_num
          _ ≤ ‖1 / 2 - s₀ / 4‖ + ρ / 4 := by linarith
      linarith [norm_nonneg (1 - s₀ / 4)]
    have hb2 : ‖1 - s / 4‖ + 1 ≤ (M : ℝ) := by
      have : ‖1 - s / 4‖ ≤ ‖1 - s₀ / 4‖ + ρ / 4 := by
        have heq : 1 - s / 4 = (1 - s₀ / 4) - (s - s₀) / 4 := by ring
        rw [heq]
        calc ‖(1 - s₀ / 4) - (s - s₀) / 4‖
            ≤ ‖1 - s₀ / 4‖ + ‖(s - s₀) / 4‖ := norm_sub_le _ _
          _ = ‖1 - s₀ / 4‖ + ‖s - s₀‖ / 4 := by rw [norm_div]; norm_num
          _ ≤ ‖1 - s₀ / 4‖ + ρ / 4 := by linarith
      linarith [norm_nonneg (1 / 2 - s₀ / 4)]
    have h1 := hpoch_step hc₁ hb1 (hlb₁ s hs) k
    have h2 := hpoch_step hc₂ hb2 (hlb₂ s hs) k
    have hfac1 : (1 : ℝ) ≤ (k ! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    have hden : c₁ * c₂ * (k ! : ℝ) ≤
        ‖(ascPochhammer ℂ (M + k)).eval (1 / 2 - s / 4) *
          (ascPochhammer ℂ (M + k)).eval (1 - s / 4)‖ := by
      rw [norm_mul]
      calc c₁ * c₂ * (k ! : ℝ)
          ≤ (c₁ * (k ! : ℝ)) * (c₂ * (k ! : ℝ)) := by
            have : 0 < c₁ * c₂ * (k ! : ℝ) := by positivity
            nlinarith
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hnum : ‖z ^ (M + k)‖ ≤ R ^ M * R ^ k := by
      rw [norm_pow, ← pow_add]
      exact pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) (M + k)
    simp only [f, norm_div]
    calc ‖z ^ (M + k)‖ /
            ‖(ascPochhammer ℂ (M + k)).eval (1 / 2 - s / 4) *
              (ascPochhammer ℂ (M + k)).eval (1 - s / 4)‖
        ≤ (R ^ M * R ^ k) / (c₁ * c₂ * (k ! : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (R ^ M / (c₁ * c₂)) * (R ^ k / (k ! : ℝ)) := by ring
  set u : ℕ → ℝ := fun k ↦ (R ^ M / (c₁ * c₂)) * (R ^ k / (k ! : ℝ))
  have hu_sum : Summable u := (Real.summable_pow_div_factorial R).mul_left _
  have hunif : TendstoUniformlyOn
      (fun N s ↦ ∑ m ∈ Finset.range N, f m s)
      (fun s ↦ Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) z)
      atTop (Metric.ball s₀ ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, u (k + K)) atTop (𝓝 0) := by
      have hsub : (fun K : ℕ ↦ ∑' k : ℕ, u (k + K)) =
          fun K ↦ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range K, u k := by
        ext K
        have := hu_sum.sum_add_tsum_nat_add K
        linarith
      rw [hsub]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu_sum.hasSum.tendsto_sum_nat
    obtain ⟨K₀, hK₀⟩ := (tendsto_order.mp htend).2 ε hε |>.exists_forall_of_atTop
    rw [Filter.eventually_atTop]
    refine ⟨M + K₀, fun N hN s hs ↦ ?_⟩
    set K : ℕ := N - M
    have hNM : M + K = N := by omega
    have hKK₀ : K₀ ≤ K := by omega
    have hf_norm_tail : Summable (fun k : ℕ ↦ ‖f (k + M) s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          rw [Nat.add_comm k M]
          exact htail_bound k s (Metric.ball_subset_closedBall hs))
        hu_sum
    have hf_norm_all : Summable (fun m : ℕ ↦ ‖f m s‖) :=
      (summable_nat_add_iff M).mp hf_norm_tail
    have hf_sum : Summable (fun m : ℕ ↦ f m s) := hf_norm_all.of_norm
    rw [hypergeometric1F2_one_eq_tsum, dist_eq_norm]
    have hdiff : (∑' m : ℕ, f m s) - ∑ m ∈ Finset.range N, f m s = ∑' k : ℕ, f (k + N) s :=
      (eq_sub_of_add_eq' (hf_sum.sum_add_tsum_nat_add N)).symm
    rw [hdiff]
    have hnorm_le : ‖∑' k : ℕ, f (k + N) s‖ ≤ ∑' k : ℕ, u (k + K) := by
      have hf_norm : Summable (fun k : ℕ ↦ ‖f (k + N) s‖) :=
        hf_norm_all.comp_injective (add_left_injective N)
      have hu_shift : Summable (fun k : ℕ ↦ u (k + K)) :=
        hu_sum.comp_injective (add_left_injective K)
      calc ‖∑' k : ℕ, f (k + N) s‖
          ≤ ∑' k : ℕ, ‖f (k + N) s‖ := norm_tsum_le_tsum_norm hf_norm
        _ ≤ ∑' k : ℕ, u (k + K) := by
            refine hf_norm.tsum_le_tsum (fun k ↦ ?_) hu_shift
            rw [show k + N = M + (k + K) by omega]
            exact htail_bound (k + K) s (Metric.ball_subset_closedBall hs)
    exact hnorm_le.trans_lt (hK₀ K hKK₀)
  have hdiff_ball : DifferentiableOn ℂ
      (fun s : ℂ ↦ Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) z)
      (Metric.ball s₀ ρ) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ ?_) Metric.isOpen_ball
    intro s hs
    have hfun : (fun s ↦ ∑ m ∈ Finset.range N, f m s) = ∑ m ∈ Finset.range N, f m := by
      ext x; simp
    rw [hfun]
    exact DifferentiableWithinAt.sum fun m _ ↦ hf_diff m s hs
  exact hdiff_ball.analyticAt (Metric.ball_mem_nhds s₀ hρ)

/-- **Example 4** (`r = 1 / 4`) closed-form hypergeometric identity on the universal logarithmic
sheet (`|Im u| < π`), extended by analytic continuation to the full half-plane `Re s > -4` away
from the even integers `s ∈ 2ℤ`:
`h(s, e^u) = -(π / 4) cos(e^u) / sin(π s / 4) + (π / 4) sin(e^u) / cos(π s / 4) +
  (1 / 2) Γ(s / 2) e^{-s u / 2} {}_1F_2(1; 1/2 - s/4, 1 - s/4; -(e^u)^2 / 4)`. -/
theorem example_4_quarter_mellinKernelLog_eq {s u : ℂ} (hs : -4 < s.re)
    (hs_even : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (hu : |u.im| < Real.pi) :
    mellinKernelLog 4 (ratCosecKernel (1 / 4)) s u =
      -(Real.pi / 4 : ℂ) * (Complex.cos (Complex.exp u) / Complex.sin ((Real.pi : ℂ) * s / 4)) +
        (Real.pi / 4 : ℂ) * (Complex.sin (Complex.exp u) / Complex.cos ((Real.pi : ℂ) * s / 4)) +
        (1 / 2 : ℂ) * Complex.Gamma (s / 2) * Complex.exp (-s * u / 2) *
          Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4)
            (-(Complex.exp u) ^ 2 / 4) := by
  set F : ℂ → ℂ := fun z ↦ mellinKernelLog 4 (ratCosecKernel (1 / 4)) z u
  set G : ℂ → ℂ := fun z ↦
    -(Real.pi / 4 : ℂ) * (Complex.cos (Complex.exp u) / Complex.sin ((Real.pi : ℂ) * z / 4)) +
      (Real.pi / 4 : ℂ) * (Complex.sin (Complex.exp u) / Complex.cos ((Real.pi : ℂ) * z / 4)) +
      (1 / 2 : ℂ) * Complex.Gamma (z / 2) * Complex.exp (-z * u / 2) *
        Complex.hypergeometric1F2 1 (1 / 2 - z / 4) (1 - z / 4) (-(Complex.exp u) ^ 2 / 4)
  have hF_an : AnalyticOnNhd ℂ F quarterDomain := by
    intro z hz
    have hdom : (z, u) ∈ kuznetsovLogDomain 4 (-(Real.pi / 2)) := by
      rw [mem_kuznetsovLogDomain]; exact ⟨hz.1, by linarith⟩
    have hpair : AnalyticAt ℂ (fun w : ℂ ↦ (w, u)) z :=
      analyticAt_id.prod analyticAt_const
    exact (analyticOnNhd_mellinKernelLog isKuznetsovKernel_cosecQuarter (z, u) hdom).comp_of_eq
      hpair rfl
  have hG_an : AnalyticOnNhd ℂ G quarterDomain := by
    intro z hz
    have hsin_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / 4)) z :=
      (Complex.differentiable_sin.analyticAt _).comp (by fun_prop)
    have hcos_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w / 4)) z :=
      (Complex.differentiable_cos.analyticAt _).comp (by fun_prop)
    have hG_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) quarterDomain := by
      intro w hw
      refine (Complex.differentiableAt_Gamma (w / 2) fun n hn ↦ ?_).comp w
        (by fun_prop) |>.differentiableWithinAt
      apply hw.2 (-(n : ℤ))
      push_cast; linear_combination 2 * hn
    have hGam_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      hG_diff.analyticAt (isOpen_quarterDomain.mem_nhds hz)
    have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ -w * u / 2) z :=
      ((analyticAt_id.neg.mul analyticAt_const).div analyticAt_const (by norm_num))
    have hexp_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w * u / 2)) z :=
      (analyticAt_cexp (z := -z * u / 2)).comp_of_eq hlin_an rfl
    have hhyp_an := analyticOnNhd_quarter_hypergeom (-(Complex.exp u) ^ 2 / 4) z hz
    have ht1 : AnalyticAt ℂ (fun w : ℂ ↦
        -(Real.pi / 4 : ℂ) *
          (Complex.cos (Complex.exp u) / Complex.sin ((Real.pi : ℂ) * w / 4))) z :=
      analyticAt_const.mul (analyticAt_const.div hsin_an (sin_pi_mul_div_four_ne_zero hz.2))
    have ht2 : AnalyticAt ℂ (fun w : ℂ ↦
        (Real.pi / 4 : ℂ) *
          (Complex.sin (Complex.exp u) / Complex.cos ((Real.pi : ℂ) * w / 4))) z :=
      analyticAt_const.mul (analyticAt_const.div hcos_an (cos_pi_mul_div_four_ne_zero hz.2))
    have ht3 : AnalyticAt ℂ (fun w : ℂ ↦
        (1 / 2 : ℂ) * Complex.Gamma (w / 2) * Complex.exp (-w * u / 2) *
          Complex.hypergeometric1F2 1 (1 / 2 - w / 4) (1 - w / 4)
            (-(Complex.exp u) ^ 2 / 4)) z :=
      ((analyticAt_const.mul hGam_an).mul hexp_an).mul hhyp_an
    exact (ht1.add ht2).add ht3
  -- Equality on the open strip `-1/2 < Re z < 0`
  have hstrip_eq : ∀ z : ℂ, -1 / 2 < z.re → z.re < 0 → F z = G z := by
    intro z hz_lo hz_hi
    have hz_even : ∀ k : ℤ, z ≠ 2 * (k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
        Complex.intCast_im, mul_zero, sub_zero] at hre
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      have h2 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
      omega
    have h4 := example_4_mellinKernelLog_eq (p := 1) (q := 4) (s := z) (u := u)
      le_rfl (by norm_num)
      (by norm_num : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < 2)
      (by simpa using hz_lo) hz_hi (by push_cast; linarith)
    have h14 : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    have h4eq : 1 / ((1 / 4 : ℝ)) = (4 : ℝ) := by norm_num
    rw [h14, h4eq] at h4
    have hfirst : ratCosecFirstSeriesLog (1 / 4) z u =
        -(Real.pi / 4 : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n /
          Complex.sin ((Real.pi : ℂ) * (2 * (n : ℂ) + z) / 4) *
            ((Complex.exp u) ^ n / (n ! : ℂ)) := by
      rw [ratCosecFirstSeriesLog_def]
      congr 1
      · push_cast; ring
      · refine tsum_congr fun n ↦ ?_
        congr 2; push_cast; ring
    have hsecond : ratCosecSecondSeriesLog (1 / 4) z u =
        (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-z * u / 2) * ∑' m : ℕ, (-1 : ℂ) ^ m /
          Complex.sin ((Real.pi : ℂ) * (z - 4 * (m : ℂ)) / 2) *
            (Complex.exp (2 * (m : ℂ) * u) / Complex.Gamma (1 - z / 2 + 2 * (m : ℂ))) := by
      rw [ratCosecSecondSeriesLog_def]
      congr 1
      refine tsum_congr fun m ↦ ?_
      have hdiv4 : (m : ℂ) / (((1 / 4 : ℝ) : ℂ)) = 4 * (m : ℂ) := by push_cast; ring
      have hdiv2 : (m : ℂ) / (2 * (((1 / 4 : ℝ) : ℂ))) = 2 * (m : ℂ) := by push_cast; ring
      rw [hdiv4, hdiv2]
    have hsq : -(Complex.exp u) ^ 2 / 4 = -Complex.exp (2 * u) / 4 := by
      rw [two_mul, Complex.exp_add, sq]
    simp only [F, G]
    rw [h4, hfirst, hsecond, hsq]
    exact ratCosec_quarter_seriesLog_eq_hypergeom hz_even u
  set z₀ : ℂ := -(1 / 4 : ℂ)
  have hz₀_mem : z₀ ∈ quarterDomain := ⟨by simp [z₀]; norm_num, fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [z₀, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im,
      mul_zero, sub_zero] at hre
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have h2 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega⟩
  have hev : F =ᶠ[𝓝 z₀] G := by
    have hopen : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z.re < 0} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : z₀ ∈ {z : ℂ | -1 / 2 < z.re ∧ z.re < 0} := by simp [z₀]; norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact hstrip_eq z hz.1 hz.2
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_quarterDomain
    hz₀_mem hev ⟨hs, hs_even⟩

/-- Principal-branch **Example 4** (`r = 1 / 4`) closed-form hypergeometric identity for all
`Re s > -4`, `s ∉ 2ℤ`, and `x ≠ 0` with `|arg x| < π`. -/
theorem example_4_quarter_mellinKernel_eq {s x : ℂ} (hs : -4 < s.re)
    (hs_even : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (hx : x ≠ 0) (hx_arg : |Complex.arg x| < Real.pi) :
    mellinKernel 4 (ratCosecKernel (1 / 4)) s x =
      -(Real.pi / 4 : ℂ) * (Complex.cos x / Complex.sin ((Real.pi : ℂ) * s / 4)) +
        (Real.pi / 4 : ℂ) * (Complex.sin x / Complex.cos ((Real.pi : ℂ) * s / 4)) +
        (1 / 2 : ℂ) * Complex.Gamma (s / 2) * x ^ (-s / 2) *
          Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-x ^ 2 / 4) := by
  have hu : |(Complex.log x).im| < Real.pi := by rwa [Complex.log_im]
  rw [mellinKernel_def, example_4_quarter_mellinKernelLog_eq hs hs_even hu, Complex.exp_log hx]
  have hpow : Complex.exp (-s * Complex.log x / 2) = x ^ (-s / 2) := by
    rw [Complex.cpow_def_of_ne_zero hx]; congr 1; ring
  rw [hpow]

end Papers.arxiv_2312_03261
