module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step Parameters and Asymptotic Expansions for Worst-Case Matching Pursuit

Formalizes the step-size sequence `qParam` (`q_n = √(n^{-1 + 2β} - (n + 1)^{-1 + 2β})`), the
auxiliary difference sequence `gammaParam` (`γ_n = q_n⁻¹ - q_{n-1}⁻¹`), and all asymptotic
expansions in Section 3.2 of Klusowski and Siegel (`arXiv:2307.07679v3`):
1. Positivity and exact square identities for `qParam` and `gammaParam`.
2. Sharp two-term asymptotic expansion `qParam_asymptotics` and leading-order bound
   `qParam_sub_leading_isBigO`.
3. Leading-order asymptotic expansions `gammaParam_asymptotics` and `rhs_condition_h_asymptotics`.
4. Consecutive quotient asymptotics `quotient_asymptotics`, algebraic factorization
   `inductive_factor_eq_quotient_mul`, and inductive factor asymptotics
   `inductive_factor_asymptotics`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `qParam`, `qParam_def`, `qParam_pos`, `qParam_ne_zero`, `qParam_sq`
* `gammaParam`, `gammaParam_def`, `gammaParam_pos`, `gammaParam_ne_zero`
* `qParam_asymptotics`, `qParam_sub_leading_isBigO`, `qParam_asymptotics_typo_counterexample`,
  `gammaParam_asymptotics`, `rhs_condition_h_asymptotics`, `rhs_condition_h_ratio_asymptotics`,
  `quotient_asymptotics`, `inductive_factor_eq_quotient_mul`, `inductive_factor_asymptotics`,
  `qParam_prev_div_sub_one_isBigO`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `q-definition` (line 384), `q-asymptotics` (line 500), `gamma-asymptotics` (line 505),
  `inner-product-h-asymptotics` (line 509), `quotient-asymptotics` (line 519),
  `inductive-factor-asymptotics` (line 523), `eq-716` (line 847).
-/

public section

noncomputable section

open scoped Topology
open Asymptotics Filter Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Step Parameters `q_n` and `γ_n` -/

/-- Residual step drop parameter `q_n = √(n^{-1 + 2β} - (n + 1)^{-1 + 2β})`. -/
def qParam (β : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ (-1 + 2 * β) - ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β))

/-- Definitional equation for `qParam`. -/
theorem qParam_def (β : ℝ) (n : ℕ) :
    qParam β n = Real.sqrt ((n : ℝ) ^ (-1 + 2 * β) - ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β)) := by
  simp only [qParam]

private lemma rpow_diff_pos {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) ^ (-1 + 2 * β) - ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β) := by
  have hlt : ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β) < (n : ℝ) ^ (-1 + 2 * β) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.lt_succ_self n) (by linarith)
  linarith

/-- Positivity of `qParam β n` for `β < 1 / 2` and `n ≥ 1`. -/
theorem qParam_pos {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 1 ≤ n) : 0 < qParam β n :=
  Real.sqrt_pos.mpr (rpow_diff_pos hβ hn)

/-- Nonvanishing of `qParam β n` for `β < 1 / 2` and `n ≥ 1`. -/
theorem qParam_ne_zero {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 1 ≤ n) : qParam β n ≠ 0 :=
  (qParam_pos hβ hn).ne'

/-- Exact square of `qParam β n` for `β < 1 / 2` and `n ≥ 1`. -/
theorem qParam_sq {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    qParam β n ^ 2 = (n : ℝ) ^ (-1 + 2 * β) - ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β) := by
  rw [qParam_def]
  exact Real.sq_sqrt (rpow_diff_pos hβ hn).le

/-- Auxiliary difference parameter `γ_n = q_n⁻¹ - q_{n-1}⁻¹`. -/
def gammaParam (β : ℝ) (n : ℕ) : ℝ := (qParam β n)⁻¹ - (qParam β (n - 1))⁻¹

/-- Definitional equation for `gammaParam`. -/
theorem gammaParam_def (β : ℝ) (n : ℕ) :
    gammaParam β n = (qParam β n)⁻¹ - (qParam β (n - 1))⁻¹ := by simp only [gammaParam]

/-- Positivity of `gammaParam β n` for `β < 1 / 2` and `n ≥ 2`. -/
theorem gammaParam_pos {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 2 ≤ n) : 0 < gammaParam β n := by
  set p : ℝ := -1 + 2 * β
  have hp : p < 0 := by dsimp [p]; linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmvt : ∀ a b : ℝ, 0 < a → b - a = 1 → ∃ c ∈ Ioo a b, b ^ p - a ^ p = p * c ^ (p - 1) := by
    intro a b ha hab
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ p) (Ioo a b) := fun x hx ↦
      (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1]))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ p) (by linarith) hcont hdiff
    have hd : deriv (fun x : ℝ ↦ x ^ p) c = p * c ^ (p - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hc.1]))).deriv
    rw [hd, hab, div_one] at hsl
    exact ⟨c, hc, hsl.symm⟩
  obtain ⟨c₁, hc₁, hs₁⟩ := hmvt ((n : ℝ) - 1) (n : ℝ) (by linarith) (by ring)
  obtain ⟨c₂, hc₂, hs₂⟩ := hmvt (n : ℝ) ((n : ℝ) + 1) (by linarith) (by ring)
  have hrpow_lt : c₂ ^ (p - 1) < c₁ ^ (p - 1) :=
    Real.rpow_lt_rpow_of_neg (by linarith [hc₁.1]) (by linarith [hc₁.2, hc₂.1]) (by linarith)
  have hsq_lt : qParam β n ^ 2 < qParam β (n - 1) ^ 2 := by
    rw [qParam_sq hβ (by omega), qParam_sq hβ (by omega), Nat.cast_sub (by omega), Nat.cast_one,
      show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) by congr 1; omega,
      show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    dsimp [p] at hp hs₁ hs₂ hrpow_lt ⊢
    nlinarith
  have hq_lt : qParam β n < qParam β (n - 1) := by
    nlinarith [qParam_pos hβ (by omega : 1 ≤ n), qParam_pos hβ (by omega : 1 ≤ n - 1)]
  rw [gammaParam_def, sub_pos]
  exact inv_strictAnti₀ (qParam_pos hβ (by omega)) hq_lt

/-- Nonvanishing of `gammaParam β n` for `β < 1 / 2` and `n ≥ 2`. -/
theorem gammaParam_ne_zero {β : ℝ} (hβ : β < 1 / 2) {n : ℕ} (hn : 2 ≤ n) :
    gammaParam β n ≠ 0 := (gammaParam_pos hβ hn).ne'

/-! ### 2. Taylor Remainder Helpers and Two-Term Asymptotic Algebra -/

private lemma lt_of_ceil_add_two_le {x : ℝ} {n : ℕ} (h : Nat.ceil x + 2 ≤ n) : x < (n : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast (by omega : Nat.ceil x < n))

private lemma cast_sub_one_real {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma norm_rpow_neg_one {x : ℝ} (hx : 0 < x) : ‖x ^ (-1 : ℝ)‖ = x⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg_one]

private lemma norm_rpow_neg_two {x : ℝ} (hx : 0 < x) : ‖x ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _),
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add3_le (a + b) c d, abs_add_le a b]

private lemma one_add_rpow_taylor3 (p : ℝ) :
    ∃ M ≥ 0, ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2 +
        (p * (p - 1) * (p - 2) / 6) * x ^ 3)| ≤ M * |x| ^ 4 := by
  let f₄ : ℝ → ℝ := fun t ↦ p * (p - 1) * (p - 2) * (p - 3) * ((1 : ℝ) + t) ^ (p - 4)
  have hcont₄ : ContinuousOn (fun t : ℝ ↦ |f₄ t|) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.abs (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id)
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
  obtain ⟨t₀, _, ht₀_max⟩ :=
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num)) hcont₄
  refine ⟨|f₄ t₀|, abs_nonneg _, fun x hx ↦ ?_⟩
  let R₀ : ℝ → ℝ := fun t ↦ (1 + t) ^ p -
    (1 + p * t + (p * (p - 1) / 2) * t ^ 2 + (p * (p - 1) * (p - 2) / 6) * t ^ 3)
  let R₁ : ℝ → ℝ := fun t ↦
    p * (1 + t) ^ (p - 1) - (p + p * (p - 1) * t + (p * (p - 1) * (p - 2) / 2) * t ^ 2)
  let R₂ : ℝ → ℝ := fun t ↦
    p * (p - 1) * (1 + t) ^ (p - 2) - (p * (p - 1) + p * (p - 1) * (p - 2) * t)
  let R₃ : ℝ → ℝ := fun t ↦ p * (p - 1) * (p - 2) * (1 + t) ^ (p - 3) - p * (p - 1) * (p - 2)
  have hsub : uIcc 0 x ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hx
  have hpos : ∀ t ∈ uIcc 0 x, (1 : ℝ) + t ≠ 0 := fun t ht ↦ by linarith [(hsub ht).1]
  have hd₃ : ∀ t ∈ uIcc 0 x, HasDerivAt R₃ (f₄ t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 := ((hlin.rpow_const (p := p - 3) (Or.inl (hpos t ht))).const_mul
      (p * (p - 1) * (p - 2))).sub_const (p * (p - 1) * (p - 2))
    exact h2.congr_deriv (by dsimp [f₄]; ring_nf)
  have hd₂ : ∀ t ∈ uIcc 0 x, HasDerivAt R₂ (R₃ t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 := (hlin.rpow_const (p := p - 2) (Or.inl (hpos t ht))).const_mul (p * (p - 1))
    have hp := ((hasDerivAt_id t).const_mul (p * (p - 1) * (p - 2))).const_add (p * (p - 1))
    exact (h2.sub hp).congr_deriv (by dsimp [R₃]; ring_nf)
  have hd₁ : ∀ t ∈ uIcc 0 x, HasDerivAt R₁ (R₂ t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 := (hlin.rpow_const (p := p - 1) (Or.inl (hpos t ht))).const_mul p
    have hp := (((hasDerivAt_id t).const_mul (p * (p - 1))).const_add p).add
      ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) * (p - 2) / 2))
    exact (h2.sub hp).congr_deriv (by dsimp [R₂]; ring_nf)
  have hd₀ : ∀ t ∈ uIcc 0 x, HasDerivWithinAt R₀ (R₁ t) (uIcc 0 x) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 := hlin.rpow_const (p := p) (Or.inl (hpos t ht))
    have hp := ((((hasDerivAt_id t).const_mul p).const_add (1 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (p * (p - 1) * (p - 2) / 6))
    exact ((h2.sub hp).congr_deriv (by dsimp [R₁]; ring)).hasDerivWithinAt
  have habs_le : ∀ t ∈ uIcc 0 x, |t| ≤ |x| := fun t ht ↦ by
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg h]
      exact ht.2
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h]
      linarith [ht.1]
  have hmvt_step : ∀ (R R' : ℝ → ℝ) (K : ℝ), 0 ≤ K → R 0 = 0 →
      (∀ t ∈ uIcc 0 x, HasDerivWithinAt R (R' t) (uIcc 0 x) t) →
      (∀ t ∈ uIcc 0 x, ‖R' t‖ ≤ K) → ∀ t ∈ uIcc 0 x, ‖R t‖ ≤ K * |x| := by
    intro R R' K hK hR0 hd hb t ht
    have hst : uIcc 0 t ⊆ uIcc 0 x := uIcc_subset_uIcc left_mem_uIcc ht
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hd u (hst hu)).mono hst) (fun u hu ↦ hb u (hst hu))
      (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (habs_le t ht) hK)
  have hb₃ := hmvt_step R₃ f₄ (|f₄ t₀|) (abs_nonneg _)
    (by simp [R₃]) (fun u hu ↦ (hd₃ u hu).hasDerivWithinAt)
    (fun u hu ↦ by rw [Real.norm_eq_abs]; exact ht₀_max (hsub hu))
  have hb₂ : ∀ t ∈ uIcc 0 x, ‖R₂ t‖ ≤ |f₄ t₀| * |x| ^ 2 := fun t ht ↦ by
    have h := hmvt_step R₂ R₃ (|f₄ t₀| * |x|) (by positivity) (by simp [R₂])
      (fun u hu ↦ (hd₂ u hu).hasDerivWithinAt) hb₃ t ht
    linarith [show (|f₄ t₀| * |x|) * |x| = |f₄ t₀| * |x| ^ 2 by ring]
  have hb₁ : ∀ t ∈ uIcc 0 x, ‖R₁ t‖ ≤ |f₄ t₀| * |x| ^ 3 := fun t ht ↦ by
    have h := hmvt_step R₁ R₂ (|f₄ t₀| * |x| ^ 2) (by positivity) (by simp [R₁])
      (fun u hu ↦ (hd₁ u hu).hasDerivWithinAt) hb₂ t ht
    linarith [show (|f₄ t₀| * |x| ^ 2) * |x| = |f₄ t₀| * |x| ^ 3 by ring]
  have h0 := hmvt_step R₀ R₁ (|f₄ t₀| * |x| ^ 3) (by positivity) (by simp [R₀]) hd₀ hb₁ x
    right_mem_uIcc
  rw [Real.norm_eq_abs] at h0
  linarith [show (|f₄ t₀| * |x| ^ 3) * |x| = |f₄ t₀| * |x| ^ 4 by ring]

private lemma one_add_rpow_taylor2 (p : ℝ) :
    ∃ M ≥ 0, ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2)| ≤ M * |x| ^ 3 := by
  obtain ⟨M₃, hM₃, h3⟩ := one_add_rpow_taylor3 p
  refine ⟨M₃ + |p * (p - 1) * (p - 2) / 6|, by positivity, fun x hx ↦ ?_⟩
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htri := abs_add_le
    ((1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2 + (p * (p - 1) * (p - 2) / 6) * x ^ 3))
    ((p * (p - 1) * (p - 2) / 6) * x ^ 3)
  have hsp : (1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2) =
      ((1 + x) ^ p -
        (1 + p * x + (p * (p - 1) / 2) * x ^ 2 + (p * (p - 1) * (p - 2) / 6) * x ^ 3)) +
      (p * (p - 1) * (p - 2) / 6) * x ^ 3 := by ring
  rw [abs_mul, abs_pow] at htri
  have hx4 : |x| ^ 4 ≤ |x| ^ 3 := by
    calc |x| ^ 4 = |x| ^ 3 * |x| := by ring
      _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = |x| ^ 3 := mul_one _
  calc |(1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2)|
      ≤ M₃ * |x| ^ 4 + |p * (p - 1) * (p - 2) / 6| * |x| ^ 3 := by
        rw [hsp]; linarith [h3 x hx]
    _ ≤ (M₃ + |p * (p - 1) * (p - 2) / 6|) * |x| ^ 3 := by nlinarith

private def HasExp2 (f : ℕ → ℝ) (b₁ b₂ : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ N₀ ≥ 2, ∀ n ≥ N₀,
    |f n - (1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3

private lemma hasExp2_rpow_ratio (p : ℝ) :
    HasExp2 (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ p) (-p) (p * (p - 1) / 2) := by
  obtain ⟨M, hM, htay⟩ := one_add_rpow_taylor2 p
  refine ⟨M, hM, 2, le_rfl, fun n hn ↦ ?_⟩
  dsimp only
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := -(n : ℝ)⁻¹
  have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hn_ge2
    dsimp [x]
    exact ⟨by linarith, by linarith [inv_pos.mpr hn_pos]⟩
  rw [show ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 + x by
        rw [cast_sub_one_real (by omega)]; dsimp [x]; field_simp [hn_pos.ne']; ring,
      show 1 + (-p) / (n : ℝ) + (p * (p - 1) / 2) / (n : ℝ) ^ 2 =
        1 + p * x + (p * (p - 1) / 2) * x ^ 2 by dsimp [x]; ring]
  calc |(1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2)| ≤ M * |x| ^ 3 := htay x hx_mem
    _ = M / (n : ℝ) ^ 3 := by dsimp [x]; rw [abs_neg, abs_of_pos (inv_pos.mpr hn_pos)]; ring

private lemma hasExp2_mul {f g : ℕ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (hf : HasExp2 f a₁ a₂) (hg : HasExp2 g b₁ b₂) :
    HasExp2 (fun n ↦ f n * g n) (a₁ + b₁) (a₂ + a₁ * b₁ + b₂) := by
  obtain ⟨C₁, hC₁, N₁, hN₁, hf_bound⟩ := hf
  obtain ⟨C₂, hC₂, N₂, hN₂, hg_bound⟩ := hg
  set A : ℝ := 1 + |a₁| + |a₂| + C₁ + 1
  set B : ℝ := 1 + |b₁| + |b₂| + C₂ + 1
  set C₃ : ℝ := A * C₂ + B * C₁ + |a₁ * b₂ + a₂ * b₁| + |a₂ * b₂|
  refine ⟨C₃, by positivity, max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun n hn ↦ ?_⟩
  dsimp only
  have hn_ge2 : 2 ≤ n := hN₁.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let Pf : ℝ := 1 + a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2
  let Pg : ℝ := 1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2
  let Rf : ℝ := f n - Pf
  let Rg : ℝ := g n - Pg
  have hRf : |Rf| ≤ C₁ / (n : ℝ) ^ 3 := hf_bound n ((le_max_left _ _).trans hn)
  have hRg : |Rg| ≤ C₂ / (n : ℝ) ^ 3 := hg_bound n ((le_max_right _ _).trans hn)
  have hPolyBnd : ∀ c₁ c₂ : ℝ, |1 + c₁ / (n : ℝ) + c₂ / (n : ℝ) ^ 2| ≤ 1 + |c₁| + |c₂| := by
    intro c₁ c₂
    have h1 : |c₁ / (n : ℝ)| ≤ |c₁| := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_self (abs_nonneg c₁) hn_ge1
    have h2 : |c₂ / (n : ℝ) ^ 2| ≤ |c₂| := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
      exact div_le_self (abs_nonneg c₂) (by nlinarith)
    have h1' : |(1 : ℝ)| = 1 := abs_one
    linarith [abs_add3_le (1 : ℝ) (c₁ / (n : ℝ)) (c₂ / (n : ℝ) ^ 2)]
  have hPf : |Pf| ≤ A := by dsimp [Pf, A]; linarith [hPolyBnd a₁ a₂]
  have hg_abs : |g n| ≤ B := by
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
    have hRg1 : |Rg| ≤ C₂ := hRg.trans (div_le_self hC₂ hpow1)
    rw [show g n = Pg + Rg by dsimp [Rg]; ring]
    dsimp [Pg, B]
    linarith [abs_add_le Pg Rg, hPolyBnd b₁ b₂]
  rw [show f n * g n - (1 + (a₁ + b₁) / (n : ℝ) + (a₂ + a₁ * b₁ + b₂) / (n : ℝ) ^ 2) =
      Rf * g n + Pf * Rg + (a₁ * b₂ + a₂ * b₁) / (n : ℝ) ^ 3 + (a₂ * b₂) / (n : ℝ) ^ 4 by
    dsimp [Rf, Rg, Pf, Pg]; field_simp [hn_pos.ne']; ring]
  have ht1 : |Rf * g n| ≤ (B * C₁) / (n : ℝ) ^ 3 := by
    rw [abs_mul, mul_comm]
    calc |g n| * |Rf| ≤ B * (C₁ / (n : ℝ) ^ 3) := by gcongr
      _ = (B * C₁) / (n : ℝ) ^ 3 := by ring
  have ht2 : |Pf * Rg| ≤ (A * C₂) / (n : ℝ) ^ 3 := by
    rw [abs_mul]
    calc |Pf| * |Rg| ≤ A * (C₂ / (n : ℝ) ^ 3) := by gcongr
      _ = (A * C₂) / (n : ℝ) ^ 3 := by ring
  have ht3 : |(a₁ * b₂ + a₂ * b₁) / (n : ℝ) ^ 3| = |a₁ * b₂ + a₂ * b₁| / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hn_pos 3)]
  have ht4 : |(a₂ * b₂) / (n : ℝ) ^ 4| ≤ |a₂ * b₂| / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hn_pos 4)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hn_pos 3)
      (pow_le_pow_right₀ hn_ge1 (by omega))
  have hsum : (B * C₁) / (n : ℝ) ^ 3 + (A * C₂) / (n : ℝ) ^ 3 +
      |a₁ * b₂ + a₂ * b₁| / (n : ℝ) ^ 3 + |a₂ * b₂| / (n : ℝ) ^ 3 = C₃ / (n : ℝ) ^ 3 := by
    dsimp [C₃]; ring
  linarith [abs_add4_le (Rf * g n) (Pf * Rg) ((a₁ * b₂ + a₂ * b₁) / (n : ℝ) ^ 3)
    ((a₂ * b₂) / (n : ℝ) ^ 4)]

private lemma hasExp2_shift_sub_one {f : ℕ → ℝ} {b₁ b₂ : ℝ} (hf : HasExp2 f b₁ b₂) :
    HasExp2 (fun n : ℕ ↦ f (n - 1)) b₁ (b₁ + b₂) := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hf
  refine ⟨8 * C + 2 * |b₁| + 8 * |b₂|, by positivity, N₀ + 1, by omega, fun n hn ↦ ?_⟩
  dsimp only
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hhalf : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
  have hb := hbound (n - 1) (by omega)
  rw [cast_sub_one_real (by omega)] at hb
  rw [show f (n - 1) - (1 + b₁ / (n : ℝ) + (b₁ + b₂) / (n : ℝ) ^ 2) =
      (f (n - 1) - (1 + b₁ / ((n : ℝ) - 1) + b₂ / ((n : ℝ) - 1) ^ 2)) +
        b₁ / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) +
        b₂ * (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) by
    field_simp [hn_pos.ne', hnm1_pos.ne']; ring]
  have ht1 : |f (n - 1) - (1 + b₁ / ((n : ℝ) - 1) + b₂ / ((n : ℝ) - 1) ^ 2)| ≤
      (8 * C) / (n : ℝ) ^ 3 := by
    refine hb.trans ((div_le_div_iff₀ (pow_pos hnm1_pos 3) (pow_pos hn_pos 3)).mpr ?_)
    have hpow3 : (n : ℝ) ^ 3 ≤ 8 * ((n : ℝ) - 1) ^ 3 := by
      calc (n : ℝ) ^ 3 ≤ (2 * ((n : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hn_pos.le hhalf 3
        _ = 8 * ((n : ℝ) - 1) ^ 3 := by ring
    nlinarith
  have ht2 : |b₁ / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))| ≤ (2 * |b₁|) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hn_pos) hnm1_pos),
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hnm1_pos) (pow_pos hn_pos 3)]
    have hmul : (n : ℝ) ^ 3 ≤ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
      nlinarith [sq_pos_of_pos hn_pos]
    nlinarith [abs_nonneg b₁]
  have ht3 : |b₂ * (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)| ≤
      (8 * |b₂|) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * (n : ℝ) - 1),
      abs_of_pos (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos hnm1_pos)),
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos hnm1_pos))
        (pow_pos hn_pos 3)]
    have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 := by nlinarith
    have h2n : (2 * (n : ℝ) - 1) * (n : ℝ) ^ 3 ≤
        8 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
      calc (2 * (n : ℝ) - 1) * (n : ℝ) ^ 3
          ≤ (2 * (n : ℝ)) * ((n : ℝ) * (4 * ((n : ℝ) - 1) ^ 2)) := by
            have h1 : 2 * (n : ℝ) - 1 ≤ 2 * (n : ℝ) := by linarith
            have h2 : (n : ℝ) ^ 3 ≤ (n : ℝ) * (4 * ((n : ℝ) - 1) ^ 2) := by
              rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hsq hn_pos.le
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 8 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by ring
    nlinarith [abs_nonneg b₂]
  have hsum : (8 * C) / (n : ℝ) ^ 3 + (2 * |b₁|) / (n : ℝ) ^ 3 + (8 * |b₂|) / (n : ℝ) ^ 3 =
      (8 * C + 2 * |b₁| + 8 * |b₂|) / (n : ℝ) ^ 3 := by ring
  linarith [abs_add3_le (f (n - 1) - (1 + b₁ / ((n : ℝ) - 1) + b₂ / ((n : ℝ) - 1) ^ 2))
    (b₁ / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)))
    (b₂ * (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))]

private lemma hasExp2_isBigO_two {f : ℕ → ℝ} {b₁ b₂ : ℝ} (hf : HasExp2 f b₁ b₂) :
    (fun n : ℕ ↦ f n - (1 + b₁ / (n : ℝ))) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hf
  refine IsBigO.of_bound (C + |b₂|) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hn2 : 2 ≤ n := hN₀.trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.norm_eq_abs, norm_rpow_neg_two hn_pos,
    show f n - (1 + b₁ / (n : ℝ)) = (f n - (1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2)) +
      b₂ / (n : ℝ) ^ 2 by ring, ← div_eq_mul_inv, add_div]
  have hb2 : |b₂ / (n : ℝ) ^ 2| = |b₂| / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  have hb1 : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn_ge1 (by omega))
  linarith [abs_add_le (f n - (1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2))
    (b₂ / (n : ℝ) ^ 2), hbound n hn]

private lemma qParam_sq_norm_expansion {β : ℝ} (hβ : β < 1 / 2) :
    HasExp2 (fun n : ℕ ↦ (qParam β n ^ 2) / ((1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β)))
      (β - 1) ((2 * β - 2) * (2 * β - 3) / 6) := by
  set p : ℝ := -1 + 2 * β
  have hp_pos : 0 < 1 - 2 * β := by linarith
  obtain ⟨M, hM, htay⟩ := one_add_rpow_taylor3 p
  refine ⟨M / (1 - 2 * β), by positivity, 2, le_rfl, fun n hn ↦ ?_⟩
  dsimp only
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hn_pos
  have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith, by rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hn_ge2⟩
  have h1x : ((n + 1 : ℕ) : ℝ) ^ p = (n : ℝ) ^ p * (1 + x) ^ p := by
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + x) by
          dsimp [x]; push_cast; field_simp [hn_pos.ne'],
      Real.mul_rpow hn_pos.le (by positivity)]
  have hq2 : qParam β n ^ 2 = (n : ℝ) ^ (-2 + 2 * β) * ((1 - (1 + x) ^ p) / x) := by
    rw [qParam_sq hβ (by omega), h1x]
    have hrpow : (n : ℝ) ^ p = (n : ℝ) ^ (-2 + 2 * β) * (n : ℝ) := by
      rw [show p = -2 + 2 * β + 1 by dsimp [p]; ring, Real.rpow_add hn_pos, Real.rpow_one]
    dsimp [p] at hrpow ⊢
    rw [hrpow]
    dsimp [x]
    field_simp [hn_pos.ne']
  have hu_eq :
      (qParam β n ^ 2) / ((1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β)) -
        (1 + (β - 1) / (n : ℝ) + ((2 * β - 2) * (2 * β - 3) / 6) / (n : ℝ) ^ 2) =
      -((1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2 +
        (p * (p - 1) * (p - 2) / 6) * x ^ 3)) / ((1 - 2 * β) * x) := by
    rw [hq2]
    have hrp_ne : (n : ℝ) ^ (-2 + 2 * β) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    dsimp [p, x]
    field_simp [hrp_ne, hp_pos.ne', hn_pos.ne']
    ring
  rw [hu_eq, abs_div, abs_neg, abs_of_pos (mul_pos hp_pos hx_pos)]
  have hb := htay x hx_mem
  rw [abs_of_pos hx_pos] at hb
  calc _ ≤ (M * x ^ 4) / ((1 - 2 * β) * x) := div_le_div_of_nonneg_right hb (by positivity)
    _ = (M / (1 - 2 * β)) / (n : ℝ) ^ 3 := by dsimp [x]; field_simp [hp_pos.ne', hn_pos.ne']

private lemma hasExp2_rpow_of_seq {u : ℕ → ℝ} {a₁ a₂ : ℝ}
    (hu : HasExp2 (fun n ↦ 1 + u n) a₁ a₂) (p : ℝ) :
    HasExp2 (fun n ↦ (1 + u n) ^ p) (p * a₁) (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) := by
  obtain ⟨Cu, hCu, Nu, hNu, hbu⟩ := hu
  obtain ⟨M, hM, htay⟩ := one_add_rpow_taylor2 p
  set A : ℝ := |a₁| + |a₂| + Cu + 1
  set Cbig : ℝ := M * A ^ 3 + |p| * Cu + |p * (p - 1) / 2| * (2 * |a₁ * a₂| + 4 * A ^ 2)
  refine ⟨Cbig, by positivity, max Nu (Nat.ceil (2 * A) + 2), le_trans hNu (le_max_left _ _),
    fun n hn ↦ ?_⟩
  dsimp only
  have hn_ge2 : 2 ≤ n := hNu.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_gt2A : 2 * A < (n : ℝ) := lt_of_ceil_add_two_le ((le_max_right _ _).trans hn)
  set δu : ℝ := u n - (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2)
  have hδu : |δu| ≤ Cu / (n : ℝ) ^ 3 := by
    have hb := hbu n ((le_max_left _ _).trans hn)
    dsimp only at hb
    rwa [show 1 + u n - (1 + a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) = δu by dsimp [δu]; ring] at hb
  have hCuA : Cu ≤ A := by dsimp [A]; linarith [abs_nonneg a₁, abs_nonneg a₂]
  have ha2A : |a₂| ≤ A := by dsimp [A]; linarith [abs_nonneg a₁]
  have hsub_u : |a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2| ≤ A := by
    have h1 : |a₁ / (n : ℝ)| ≤ |a₁| := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_self (abs_nonneg a₁) hn_ge1
    have h2 : |a₂ / (n : ℝ) ^ 2| ≤ |a₂| := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
      exact div_le_self (abs_nonneg a₂) (by nlinarith)
    dsimp [A]
    linarith [abs_add_le (a₁ / (n : ℝ)) (a₂ / (n : ℝ) ^ 2)]
  have hu_abs : |u n| ≤ A / (n : ℝ) := by
    have ha1 : |a₁ / (n : ℝ)| = |a₁| / (n : ℝ) := by rw [abs_div, abs_of_pos hn_pos]
    have ha2 : |a₂ / (n : ℝ) ^ 2| ≤ |a₂| / (n : ℝ) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg a₂) hn_pos (by nlinarith)
    have h3 : |δu| ≤ Cu / (n : ℝ) :=
      hδu.trans (div_le_div_of_nonneg_left hCu hn_pos
        (by simpa using pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ 3)))
    rw [show u n = a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2 + δu by dsimp [δu]; ring]
    calc |a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2 + δu|
        ≤ |a₁ / (n : ℝ)| + |a₂ / (n : ℝ) ^ 2| + |δu| := abs_add3_le _ _ _
      _ ≤ (|a₁| + |a₂| + Cu) / (n : ℝ) := by rw [add_div, add_div]; linarith
      _ ≤ A / (n : ℝ) := div_le_div_of_nonneg_right (by dsimp [A]; linarith) hn_pos.le
  have hu_mem : u n ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hAn : A / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hle := abs_le.mp (hu_abs.trans hAn)
    exact ⟨by linarith [hle.1], hle.2⟩
  have hpoly : (1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2) -
        (1 + (p * a₁) / (n : ℝ) + (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) / (n : ℝ) ^ 2) =
      p * δu + (p * (p - 1) / 2) * ((2 * a₁ * a₂) / (n : ℝ) ^ 3 + (a₂ ^ 2) / (n : ℝ) ^ 4 +
        2 * (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) * δu + δu ^ 2) := by
    rw [show u n = a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2 + δu by dsimp [δu]; ring]; ring
  have hδu3 : |δu| ≤ A / (n : ℝ) ^ 3 :=
    hδu.trans (div_le_div_of_nonneg_right hCuA (pow_nonneg hn_pos.le 3))
  have hδu_leA : |δu| ≤ A :=
    hδu.trans ((div_le_self hCu (one_le_pow₀ hn_ge1)).trans hCuA)
  have hq_term : |(2 * a₁ * a₂) / (n : ℝ) ^ 3 + (a₂ ^ 2) / (n : ℝ) ^ 4 +
        2 * (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) * δu + δu ^ 2| ≤
      (2 * |a₁ * a₂| + 4 * A ^ 2) / (n : ℝ) ^ 3 := by
    have ht1 : |(2 * a₁ * a₂) / (n : ℝ) ^ 3| = (2 * |a₁ * a₂|) / (n : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hn_pos 3), show 2 * a₁ * a₂ = 2 * (a₁ * a₂) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht2 : |(a₂ ^ 2) / (n : ℝ) ^ 4| ≤ A ^ 2 / (n : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hn_pos 4), abs_pow]
      calc |a₂| ^ 2 / (n : ℝ) ^ 4 ≤ A ^ 2 / (n : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha2A 2) (by positivity)
        _ ≤ A ^ 2 / (n : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (sq_nonneg A) (pow_pos hn_pos 3)
              (pow_le_pow_right₀ hn_ge1 (by omega))
    have ht3 : |2 * (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) * δu| ≤ (2 * A ^ 2) / (n : ℝ) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2| * |δu| ≤ 2 * A * (A / (n : ℝ) ^ 3) := by gcongr
        _ = (2 * A ^ 2) / (n : ℝ) ^ 3 := by ring
    have ht4 : |δu ^ 2| ≤ A ^ 2 / (n : ℝ) ^ 3 := by
      rw [abs_pow]
      calc |δu| ^ 2 = |δu| * |δu| := sq _
        _ ≤ A * (A / (n : ℝ) ^ 3) := by gcongr
        _ = A ^ 2 / (n : ℝ) ^ 3 := by ring
    have hsum : (2 * |a₁ * a₂|) / (n : ℝ) ^ 3 + A ^ 2 / (n : ℝ) ^ 3 +
        (2 * A ^ 2) / (n : ℝ) ^ 3 + A ^ 2 / (n : ℝ) ^ 3 =
        (2 * |a₁ * a₂| + 4 * A ^ 2) / (n : ℝ) ^ 3 := by ring
    linarith [abs_add4_le ((2 * a₁ * a₂) / (n : ℝ) ^ 3) ((a₂ ^ 2) / (n : ℝ) ^ 4)
      (2 * (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) * δu) (δu ^ 2)]
  have hu3 : |u n| ^ 3 ≤ A ^ 3 / (n : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg (u n)) hu_abs 3
    rwa [div_pow] at this
  conv_lhs => rw [show (1 + u n) ^ p -
      (1 + (p * a₁) / (n : ℝ) + (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) / (n : ℝ) ^ 2) =
    ((1 + u n) ^ p - (1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2)) +
      ((1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2) -
        (1 + (p * a₁) / (n : ℝ) + (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) / (n : ℝ) ^ 2)) by ring]
  have hrem_bound : |(1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2) -
        (1 + (p * a₁) / (n : ℝ) + (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) / (n : ℝ) ^ 2)| ≤
      (|p| * Cu + |p * (p - 1) / 2| * (2 * |a₁ * a₂| + 4 * A ^ 2)) / (n : ℝ) ^ 3 := by
    rw [hpoly, add_div]
    have htri := abs_add_le (p * δu) ((p * (p - 1) / 2) *
      ((2 * a₁ * a₂) / (n : ℝ) ^ 3 + (a₂ ^ 2) / (n : ℝ) ^ 4 +
        2 * (a₁ / (n : ℝ) + a₂ / (n : ℝ) ^ 2) * δu + δu ^ 2))
    rw [abs_mul, abs_mul] at htri
    calc _ ≤ |p| * (Cu / (n : ℝ) ^ 3) +
            |p * (p - 1) / 2| * ((2 * |a₁ * a₂| + 4 * A ^ 2) / (n : ℝ) ^ 3) := by
          linarith [mul_le_mul_of_nonneg_left hδu (abs_nonneg p),
            mul_le_mul_of_nonneg_left hq_term (abs_nonneg (p * (p - 1) / 2))]
      _ = _ := by ring
  have h1 := htay (u n) hu_mem
  have h2 : M * |u n| ^ 3 ≤ (M * A ^ 3) / (n : ℝ) ^ 3 := by
    calc M * |u n| ^ 3 ≤ M * (A ^ 3 / (n : ℝ) ^ 3) := by gcongr
      _ = (M * A ^ 3) / (n : ℝ) ^ 3 := by ring
  have hC_eq : (M * A ^ 3) / (n : ℝ) ^ 3 +
      (|p| * Cu + |p * (p - 1) / 2| * (2 * |a₁ * a₂| + 4 * A ^ 2)) / (n : ℝ) ^ 3 =
      Cbig / (n : ℝ) ^ 3 := by dsimp [Cbig]; ring
  linarith [abs_add_le ((1 + u n) ^ p - (1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2))
    ((1 + p * u n + (p * (p - 1) / 2) * (u n) ^ 2) -
      (1 + (p * a₁) / (n : ℝ) + (p * a₂ + (p * (p - 1) / 2) * a₁ ^ 2) / (n : ℝ) ^ 2))]

private lemma qNorm_hasExp2 {β : ℝ} (hβ : β < 1 / 2) :
    ∃ c₁ c₂ : ℝ,
      HasExp2 (fun n : ℕ ↦ qParam β n / (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1))) c₁ c₂ ∧
      HasExp2 (fun n : ℕ ↦ (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) / qParam β n)
        (-c₁) (c₁ ^ 2 - c₂) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  set a₁ : ℝ := β - 1
  set a₂ : ℝ := (2 * β - 2) * (2 * β - 3) / 6
  let u : ℕ → ℝ := fun n ↦ (qParam β n ^ 2) / ((1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β)) - 1
  have hu : HasExp2 (fun n ↦ 1 + u n) a₁ a₂ := by
    simpa [u, a₁, a₂] using qParam_sq_norm_expansion hβ
  have hpos := hasExp2_rpow_of_seq hu (1 / 2 : ℝ)
  have hneg := hasExp2_rpow_of_seq hu (-1 / 2 : ℝ)
  set c₁ : ℝ := (1 / 2 : ℝ) * a₁
  set c₂ : ℝ := (1 / 2 : ℝ) * a₂ + ((1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) / 2) * a₁ ^ 2
  have hratio_eq : ∀ n ≥ 2,
      qParam β n / (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) = (1 + u n) ^ (1 / 2 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hq_pos := qParam_pos hβ (by omega : 1 ≤ n)
    have hden_pos : 0 < (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) := by positivity
    have hsq : qParam β n ^ 2 = (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) * (1 + u n) := by
      dsimp [u]
      rw [add_sub_cancel, mul_div_cancel₀ _ hden_pos.ne']
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq hq_pos.le, Real.sqrt_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg hn_pos.le _)),
      Real.sqrt_mul hp_pos.le, show Real.sqrt ((n : ℝ) ^ (-2 + 2 * β)) = (n : ℝ) ^ (β - 1) by
        rw [show -2 + 2 * β = (β - 1) * 2 by ring, Real.rpow_mul hn_pos.le, Real.rpow_two,
          Real.sqrt_sq (Real.rpow_pos_of_pos hn_pos _).le]] at hrt
    rw [hrt, mul_div_cancel_left₀ _
      (mul_ne_zero (Real.sqrt_pos.mpr hp_pos).ne' (Real.rpow_pos_of_pos hn_pos _).ne'),
      Real.sqrt_eq_rpow]
  refine ⟨c₁, c₂, ?_, ?_⟩
  · obtain ⟨C, hC, N₀, hN₀, hb⟩ := hpos
    exact ⟨C, hC, N₀, hN₀, fun n hn ↦ by
      dsimp only; rw [hratio_eq n (hN₀.trans hn)]; exact hb n hn⟩
  · obtain ⟨C, hC, N₀, hN₀, hb⟩ := hneg
    refine ⟨C, hC, N₀, hN₀, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := hN₀.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1u_pos : 0 < 1 + u n := by
      dsimp [u]
      have := qParam_pos hβ (by omega : 1 ≤ n)
      have : 0 < (qParam β n ^ 2) / ((1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β)) := by positivity
      linarith
    have hinv := congrArg Inv.inv (hratio_eq n hn2)
    rw [inv_div, ← Real.rpow_neg h1u_pos.le] at hinv
    have hinv' : (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) / qParam β n =
        (1 + u n) ^ (-1 / 2 : ℝ) := by convert hinv using 2; norm_num
    dsimp only
    rw [hinv', show (-c₁ : ℝ) = (-1 / 2 : ℝ) * a₁ by dsimp [c₁]; ring,
      show c₁ ^ 2 - c₂ = (-1 / 2 : ℝ) * a₂ + ((-1 / 2 : ℝ) * ((-1 / 2 : ℝ) - 1) / 2) * a₁ ^ 2 by
        dsimp [c₁, c₂]; ring]
    exact hb n hn

private def HasExp1 (f : ℕ → ℝ) (b₁ : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ N₀ ≥ 2, ∀ n ≥ N₀, |f n - (1 + b₁ / (n : ℝ))| ≤ C / (n : ℝ) ^ 2

private lemma hasExp1_of_hasExp2 {f : ℕ → ℝ} {b₁ b₂ : ℝ} (hf : HasExp2 f b₁ b₂) :
    HasExp1 f b₁ := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hf
  refine ⟨C + |b₂|, by positivity, N₀, hN₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := hN₀.trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [show f n - (1 + b₁ / (n : ℝ)) =
      (f n - (1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2)) + b₂ / (n : ℝ) ^ 2 by ring, add_div]
  have hb2 : |b₂ / (n : ℝ) ^ 2| = |b₂| / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  have hb1 : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn_ge1 (by omega))
  linarith [abs_add_le (f n - (1 + b₁ / (n : ℝ) + b₂ / (n : ℝ) ^ 2))
    (b₂ / (n : ℝ) ^ 2), hbound n hn]

private lemma hasExp1_isBigO_one {f : ℕ → ℝ} {b₁ : ℝ} (hf : HasExp1 f b₁) :
    (fun n : ℕ ↦ f n - 1) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hf
  refine IsBigO.of_bound (C + |b₁|) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hn2 : 2 ≤ n := hN₀.trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.norm_eq_abs, norm_rpow_neg_one hn_pos,
    show f n - 1 = (f n - (1 + b₁ / (n : ℝ))) + b₁ / (n : ℝ) by ring, ← div_eq_mul_inv, add_div]
  have hb2 : |b₁ / (n : ℝ)| = |b₁| / (n : ℝ) := by rw [abs_div, abs_of_pos hn_pos]
  have hb1 : C / (n : ℝ) ^ 2 ≤ C / (n : ℝ) :=
    div_le_div_of_nonneg_left hC hn_pos (by nlinarith)
  linarith [abs_add_le (f n - (1 + b₁ / (n : ℝ))) (b₁ / (n : ℝ)), hbound n hn]

private lemma isLittleO_inv_of_isBigO_inv_sq {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ))) :
    g =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hg.bound
  filter_upwards [hM, eventually_ge_atTop 2,
    eventually_gt_atTop (Nat.ceil (max M 0 / ε) + 2)] with m hm hm2 hmε
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [Real.norm_eq_abs, norm_rpow_neg_two hm_pos] at hm
  rw [Real.norm_eq_abs, norm_rpow_neg_one hm_pos]
  have hm_gt : max M 0 / ε < (m : ℝ) := lt_of_ceil_add_two_le hmε.le
  calc |g m| ≤ max M 0 * ((m : ℝ) ^ 2)⁻¹ :=
        hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ = (max M 0 / (m : ℝ)) * (m : ℝ)⁻¹ := by ring
    _ ≤ ε * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hm_pos).mpr (by have := (div_lt_iff₀ hε).mp hm_gt; linarith))
        (by positivity)

private lemma hasExp1_ratio_isLittleO {f : ℕ → ℝ} {b₁ : ℝ} (hf : HasExp1 f b₁) :
    (fun m : ℕ ↦ f m / f (m - 1) - 1) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hf
  set K₀ : ℕ := max (N₀ + 1) (Nat.ceil (4 * (|b₁| + C + 1)) + 3)
  rw [isLittleO_iff]
  intro ε hε
  set B : ℝ := 20 * C + 8 * |b₁| + 1
  have hB_pos : 0 < B := by positivity
  filter_upwards [eventually_ge_atTop K₀,
    eventually_gt_atTop (Nat.ceil (2 * B / ε) + 2)] with m hmK hmε
  have hm_ge3 : 3 ≤ m := le_trans (by omega : 3 ≤ K₀) hmK
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge3
  have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hhalf : (m : ℝ) ≤ 2 * ((m : ℝ) - 1) := by linarith
  have hm_gt_4 : 4 * (|b₁| + C + 1) < (m : ℝ) - 1 := by
    have h1 : (Nat.ceil (4 * (|b₁| + C + 1)) : ℝ) + 1 < (m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hmK)
    linarith [Nat.le_ceil (4 * (|b₁| + C + 1))]
  have hbm := hbound m (by omega)
  have hbm1 := hbound (m - 1) (by omega)
  rw [cast_sub_one_real (by omega)] at hbm1
  have hfm1_close : |f (m - 1) - 1| ≤ 1 / 2 := by
    have ht1 : |f (m - 1) - (1 + b₁ / ((m : ℝ) - 1))| ≤ C / ((m : ℝ) - 1) :=
      hbm1.trans (div_le_div_of_nonneg_left hC hmm1_pos (by nlinarith))
    have ht2 : |b₁ / ((m : ℝ) - 1)| = |b₁| / ((m : ℝ) - 1) := by rw [abs_div, abs_of_pos hmm1_pos]
    have hsum : (C + |b₁|) / ((m : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hmm1_pos]; linarith [abs_nonneg b₁]
    rw [add_div] at hsum
    rw [show f (m - 1) - 1 =
      (f (m - 1) - (1 + b₁ / ((m : ℝ) - 1))) + b₁ / ((m : ℝ) - 1) by ring]
    linarith [abs_add_le (f (m - 1) - (1 + b₁ / ((m : ℝ) - 1))) (b₁ / ((m : ℝ) - 1))]
  have hfm1_ge_half : 1 / 2 ≤ f (m - 1) := by linarith [(abs_le.mp hfm1_close).1]
  have hfm1_pos : 0 < f (m - 1) := by linarith
  have ht2 : |f (m - 1) - (1 + b₁ / ((m : ℝ) - 1))| ≤ (4 * C) / (m : ℝ) ^ 2 := by
    refine hbm1.trans ((div_le_div_iff₀ (sq_pos_of_pos hmm1_pos) (sq_pos_of_pos hm_pos)).mpr ?_)
    have hsq : (m : ℝ) ^ 2 ≤ 4 * ((m : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith
  have ht3 : |b₁ / ((m : ℝ) * ((m : ℝ) - 1))| ≤ (2 * |b₁|) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hm_pos hmm1_pos),
      div_le_div_iff₀ (mul_pos hm_pos hmm1_pos) (sq_pos_of_pos hm_pos)]
    have hmul : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
    nlinarith [abs_nonneg b₁]
  have hnum : |f m - f (m - 1)| ≤ B / (m : ℝ) ^ 2 := by
    rw [show f m - f (m - 1) = (f m - (1 + b₁ / (m : ℝ))) -
        (f (m - 1) - (1 + b₁ / ((m : ℝ) - 1))) + -(b₁ / ((m : ℝ) * ((m : ℝ) - 1))) by
      field_simp [hm_pos.ne', hmm1_pos.ne']; ring]
    have htri1 := abs_add_le ((f m - (1 + b₁ / (m : ℝ))) -
      (f (m - 1) - (1 + b₁ / ((m : ℝ) - 1)))) (-(b₁ / ((m : ℝ) * ((m : ℝ) - 1))))
    have htri2 := abs_sub (f m - (1 + b₁ / (m : ℝ))) (f (m - 1) - (1 + b₁ / ((m : ℝ) - 1)))
    rw [abs_neg] at htri1
    have hsum : C / (m : ℝ) ^ 2 + (4 * C) / (m : ℝ) ^ 2 + (2 * |b₁|) / (m : ℝ) ^ 2 ≤
        B / (m : ℝ) ^ 2 := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by dsimp [B]; linarith [abs_nonneg b₁]) (by positivity)
    linarith
  rw [Real.norm_eq_abs, norm_rpow_neg_one hm_pos,
    show f m / f (m - 1) - 1 = (f m - f (m - 1)) / f (m - 1) by field_simp [hfm1_pos.ne'],
    abs_div, abs_of_pos hfm1_pos]
  have hm_gt_eps : 2 * B / ε < (m : ℝ) := lt_of_ceil_add_two_le hmε.le
  calc |f m - f (m - 1)| / f (m - 1) ≤ (B / (m : ℝ) ^ 2) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hfm1_ge_half
    _ = (2 * B / (m : ℝ)) * (m : ℝ)⁻¹ := by ring
    _ ≤ ε * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hm_pos).mpr (by have := (div_lt_iff₀ hε).mp hm_gt_eps; linarith))
        (by positivity)

private lemma mul_ratio_one_isLittleO {u v : ℕ → ℝ} {c : ℝ}
    (hu : (fun m : ℕ ↦ u m - (1 + c / (m : ℝ))) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)))
    (hv : (fun m : ℕ ↦ v m - 1) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ))) :
    (fun m : ℕ ↦ u m * v m - (1 + c / (m : ℝ))) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  set δ : ℝ := min (ε / (2 * (|c| + 2))) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [isLittleO_iff.mp hu hδ_pos, isLittleO_iff.mp hv hδ_pos,
    eventually_gt_atTop (Nat.ceil (|c| + 2) + 2)] with m hmu hmv hm_big
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [Real.norm_eq_abs, norm_rpow_neg_one hm_pos] at hmu hmv ⊢
  have hu_bound : |u m| ≤ |c| + 2 := by
    have h1 : |u m - (1 + c / (m : ℝ))| ≤ 1 / 2 :=
      hmu.trans (by
        nlinarith [min_le_right (ε / (2 * (|c| + 2))) (1 / 2), inv_le_one_of_one_le₀ hm_ge1])
    have h2 : |c / (m : ℝ)| ≤ |c| := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg c) hm_ge1
    have htri2 := abs_add_le (u m - (1 + c / (m : ℝ))) 1
    rw [abs_one] at htri2
    rw [show u m = (u m - (1 + c / (m : ℝ))) + 1 + c / (m : ℝ) by ring]
    linarith [abs_add_le ((u m - (1 + c / (m : ℝ))) + 1) (c / (m : ℝ))]
  rw [show u m * v m - (1 + c / (m : ℝ)) = u m * (v m - 1) + (u m - (1 + c / (m : ℝ))) by ring]
  have htri := abs_add_le (u m * (v m - 1)) (u m - (1 + c / (m : ℝ)))
  rw [abs_mul] at htri
  have h1 : |u m| * |v m - 1| ≤ (ε / 2) * (m : ℝ)⁻¹ := by
    calc |u m| * |v m - 1| ≤ (|c| + 2) * (δ * (m : ℝ)⁻¹) := by gcongr
      _ ≤ (|c| + 2) * ((ε / (2 * (|c| + 2))) * (m : ℝ)⁻¹) := by gcongr; exact min_le_left _ _
      _ = (ε / 2) * (m : ℝ)⁻¹ := by field_simp [show |c| + 2 ≠ 0 by positivity]
  have h2 : |u m - (1 + c / (m : ℝ))| ≤ (ε / 2) * (m : ℝ)⁻¹ :=
    hmu.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (div_le_div_of_nonneg_left hε.le (by norm_num)
        (by linarith [abs_nonneg c]))) (by positivity))
  linarith

private lemma gammaNorm_hasExp1 {β : ℝ} (hβ : β < 1 / 2) :
    ∃ g₁ : ℝ,
      HasExp1
        (fun n : ℕ ↦ gammaParam β n / (((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β))) g₁ := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have h1b_pos : 0 < 1 - β := by linarith
  obtain ⟨c₁, c₂, _, hqinv⟩ := qNorm_hasExp2 hβ
  have hprod := hasExp2_mul (hasExp2_rpow_ratio (1 - β)) (hasExp2_shift_sub_one hqinv)
  obtain ⟨C₁, hC₁, N₁, hN₁, hbf⟩ := hqinv
  obtain ⟨C₂, hC₂, N₂, hN₂, hbp⟩ := hprod
  set d₂ : ℝ := (1 - β) * (1 - β - 1) / 2 + -(1 - β) * -c₁ + (-c₁ + (c₁ ^ 2 - c₂))
  set g₁ : ℝ := (c₁ ^ 2 - c₂ - d₂) / (1 - β)
  refine ⟨g₁, (C₁ + C₂) / (1 - β), by positivity, max N₁ N₂, le_trans hN₁ (le_max_left _ _),
    fun n hn ↦ ?_⟩
  dsimp only
  have hn_ge2 : 2 ≤ n := hN₁.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]; linarith
  have hgamma_id :
      gammaParam β n / (((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β)) =
        ((n : ℝ) / (1 - β)) *
          ((Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) / qParam β n -
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (1 - β) *
              ((Real.sqrt (1 - 2 * β) * ((n - 1 : ℕ) : ℝ) ^ (β - 1)) / qParam β (n - 1))) := by
    have hrp_n : (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) / (n : ℝ) := by
      rw [eq_div_iff hn_pos.ne', ← Real.rpow_add_one hn_pos.ne']
      congr 1; ring
    have hrp_n_inv : (n : ℝ) ^ (β - 1) = ((n : ℝ) ^ (1 - β))⁻¹ := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hn_pos.le]
    have hrp_nm1_inv : ((n - 1 : ℕ) : ℝ) ^ (β - 1) = (((n - 1 : ℕ) : ℝ) ^ (1 - β))⁻¹ := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hnm1_pos.le]
    set S : ℝ := Real.sqrt (1 - 2 * β)
    have hsq_ne : S ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hq_ne := qParam_ne_zero hβ (by omega : 1 ≤ n)
    have hqm1_ne := qParam_ne_zero hβ (by omega : 1 ≤ n - 1)
    have hrp_ne : (n : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrpm1_ne : ((n - 1 : ℕ) : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hnm1_pos _).ne'
    rw [gammaParam_def, Real.div_rpow hnm1_pos.le hn_pos.le, hrp_n, hrp_n_inv, hrp_nm1_inv]
    field_simp [h1b_pos.ne', hsq_ne, hn_pos.ne', hrp_ne, hrpm1_ne, hq_ne, hqm1_ne]
  rw [hgamma_id]
  set F : ℝ := (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) / qParam β n
  set G : ℝ := (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (1 - β) *
    ((Real.sqrt (1 - 2 * β) * ((n - 1 : ℕ) : ℝ) ^ (β - 1)) / qParam β (n - 1))
  have hb1 := hbf n ((le_max_left _ _).trans hn)
  have hb2 := hbp n ((le_max_right _ _).trans hn)
  dsimp only at hb1 hb2
  have h1 : ((n : ℝ) / (1 - β)) * ((1 - β) / (n : ℝ) + (c₁ ^ 2 - c₂ - d₂) / (n : ℝ) ^ 2) =
      1 + g₁ / (n : ℝ) := by
    dsimp [g₁]
    field_simp [h1b_pos.ne', hn_pos.ne']
  have hpos_div : 0 < (n : ℝ) / (1 - β) := div_pos hn_pos h1b_pos
  rw [show ((n : ℝ) / (1 - β)) * (F - G) - (1 + g₁ / (n : ℝ)) = ((n : ℝ) / (1 - β)) *
      ((F - (1 + (-c₁) / (n : ℝ) + (c₁ ^ 2 - c₂) / (n : ℝ) ^ 2)) -
        (G - (1 + (-(1 - β) + -c₁) / (n : ℝ) + d₂ / (n : ℝ) ^ 2))) by rw [← h1]; ring,
    abs_mul, abs_of_pos hpos_div]
  have htri := abs_sub (F - (1 + (-c₁) / (n : ℝ) + (c₁ ^ 2 - c₂) / (n : ℝ) ^ 2))
    (G - (1 + (-(1 - β) + -c₁) / (n : ℝ) + d₂ / (n : ℝ) ^ 2))
  have hFG : |(F - (1 + (-c₁) / (n : ℝ) + (c₁ ^ 2 - c₂) / (n : ℝ) ^ 2)) -
      (G - (1 + (-(1 - β) + -c₁) / (n : ℝ) + d₂ / (n : ℝ) ^ 2))| ≤
      C₁ / (n : ℝ) ^ 3 + C₂ / (n : ℝ) ^ 3 := by
    dsimp [F, G, d₂] at hb1 hb2 htri ⊢
    linarith
  calc ((n : ℝ) / (1 - β)) * _ ≤ ((n : ℝ) / (1 - β)) * (C₁ / (n : ℝ) ^ 3 + C₂ / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hFG hpos_div.le
    _ = ((C₁ + C₂) / (1 - β)) / (n : ℝ) ^ 2 := by
        field_simp [h1b_pos.ne', hn_pos.ne']

private lemma isBigO_scale_of_ratio {f : ℕ → ℝ} {L p q : ℝ} (hL : 0 < L)
    (hO : (fun n : ℕ ↦ f n / (L * (n : ℝ) ^ p) - 1) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ q)) :
    (fun n : ℕ ↦ f n - L * (n : ℝ) ^ p) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (p + q)) := by
  obtain ⟨M, hM⟩ := hO.bound
  refine IsBigO.of_bound (L * max M 0) ?_
  filter_upwards [hM, eventually_ge_atTop 2] with n hmn hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsc : 0 < L * (n : ℝ) ^ p := mul_pos hL (Real.rpow_pos_of_pos hn_pos _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    show f n - L * (n : ℝ) ^ p = (L * (n : ℝ) ^ p) * (f n / (L * (n : ℝ) ^ p) - 1) by
      field_simp [hsc.ne'], abs_mul, abs_of_pos hsc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hmn
  calc (L * (n : ℝ) ^ p) * |f n / (L * (n : ℝ) ^ p) - 1|
      ≤ (L * (n : ℝ) ^ p) * (max M 0 * (n : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left (hmn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))) hsc.le
    _ = L * max M 0 * ((n : ℝ) ^ p * (n : ℝ) ^ q) := by ring
    _ = L * max M 0 * (n : ℝ) ^ (p + q) := by rw [← Real.rpow_add hn_pos]

/-! ### 3. Public Asymptotic Theorems -/

/-- Asymptotic expansion `\eqref{q-asymptotics}`:
`q_n = √(1 - 2β) n^{β - 1} (1 + c'/n + O(n^{-2}))`. -/
theorem qParam_asymptotics {β : ℝ} (hβ : β < 1 / 2) :
    ∃ c' : ℝ,
      (fun n : ℕ ↦
        qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1) * (1 + c' / (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β - 3)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  obtain ⟨c₁, _, hq, _⟩ := qNorm_hasExp2 hβ
  obtain ⟨M, hM⟩ := (hasExp2_isBigO_two hq).bound
  refine ⟨c₁, IsBigO.of_bound (Real.sqrt (1 - 2 * β) * max M 0) ?_⟩
  filter_upwards [hM, eventually_ge_atTop 2] with n hmn hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsc : 0 < Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1) :=
    mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.rpow_pos_of_pos hn_pos _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    show qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1) * (1 + c₁ / (n : ℝ)) =
      (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) *
        (qParam β n / (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) - (1 + c₁ / (n : ℝ))) by
      field_simp [hsc.ne'], abs_mul, abs_of_pos hsc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hmn
  have hrp : (n : ℝ) ^ (β - 1) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (β - 3) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc _ ≤ (Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) * (max M 0 * (n : ℝ) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))) hsc.le
    _ = Real.sqrt (1 - 2 * β) * max M 0 * ((n : ℝ) ^ (β - 1) * (n : ℝ) ^ (-2 : ℝ)) := by ring
    _ = Real.sqrt (1 - 2 * β) * max M 0 * (n : ℝ) ^ (β - 3) := by rw [hrp]

/-- Leading-order asymptotic bound `q_n - √(1 - 2β) n^{β - 1} = O(n^{β - 2})`. -/
theorem qParam_sub_leading_isBigO {β : ℝ} (hβ : β < 1 / 2) :
    (fun n : ℕ ↦ qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β - 2)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  obtain ⟨_, _, hq, _⟩ := qNorm_hasExp2 hβ
  have hO := isBigO_scale_of_ratio (Real.sqrt_pos.mpr hp_pos)
    (hasExp1_isBigO_one (hasExp1_of_hasExp2 hq))
  rwa [show β - 1 + -1 = β - 2 by ring] at hO

/-- Counterexample to the literal duplicated-factor display `\eqref{q-asymptotics}`: for every
`β < 1 / 2` and every `c' : ℝ`, `q_n` does not equal
`√(1 - 2β) n^{β - 1} (1 - 2β) n^{-2 + 2β} (1 + c'/n + O(n^{-2}))`. -/
theorem qParam_asymptotics_typo_counterexample {β : ℝ} (hβ : β < 1 / 2) (c' : ℝ) :
    ¬ ((fun n : ℕ ↦
          qParam β n -
            Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
              (1 + c' / (n : ℝ))) =O[atTop]
        (fun n : ℕ ↦
          Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
            (n : ℝ) ^ (-2 : ℝ))) := by
  intro hO
  have hp_pos : 0 < 1 - 2 * β := by linarith
  set S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  obtain ⟨C₁, hC₁⟩ := (qParam_sub_leading_isBigO hβ).bound
  obtain ⟨C₂, hC₂⟩ := hO.bound
  set K : ℝ := max C₁ 0 + S * (1 - 2 * β) * (1 + |c'| + max C₂ 0)
  have hK_nonneg : 0 ≤ K := by positivity
  obtain ⟨n, hn2, hb₁, hb₂, hnK⟩ :=
    ((eventually_ge_atTop 2).and (hC₁.and (hC₂.and
      (eventually_gt_atTop (Nat.ceil (K / S) + 2))))).exists
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hrp_pos : 0 < (n : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hb₁
  have hrhs_pos : 0 < S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
      (n : ℝ) ^ (-2 : ℝ) :=
    mul_pos (mul_pos (mul_pos (mul_pos hS_pos hrp_pos) hp_pos)
      (Real.rpow_pos_of_pos hn_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrhs_pos] at hb₂
  have hlo : (S - max C₁ 0 / (n : ℝ)) * (n : ℝ) ^ (β - 1) ≤ qParam β n := by
    have h1 : S * (n : ℝ) ^ (β - 1) - qParam β n ≤ max C₁ 0 * (n : ℝ) ^ (β - 2) :=
      (le_abs_self _).trans ((abs_sub_comm (qParam β n) (S * (n : ℝ) ^ (β - 1)) ▸ hb₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.rpow_pos_of_pos hn_pos _).le))
    have hrp2 : (n : ℝ) ^ (β - 2) = (n : ℝ)⁻¹ * (n : ℝ) ^ (β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [hrp2] at h1
    linarith [show (S - max C₁ 0 / (n : ℝ)) * (n : ℝ) ^ (β - 1) =
      S * (n : ℝ) ^ (β - 1) - max C₁ 0 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (β - 1)) by ring]
  have hrp_le_inv : (n : ℝ) ^ (-2 + 2 * β) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hrp_m2_le : (n : ℝ) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
  have h1c : |1 + c' / (n : ℝ)| ≤ 1 + |c'| := by
    have hc_le : |c' / (n : ℝ)| ≤ |c'| := by
      rw [abs_div, abs_of_pos hn_pos]; exact div_le_self (abs_nonneg c') hn_ge1
    linarith [abs_add_le 1 (c' / (n : ℝ)), (abs_one : |(1 : ℝ)| = 1)]
  have hhi : qParam β n ≤
      (S * (1 - 2 * β) * (1 + |c'| + max C₂ 0) / (n : ℝ)) * (n : ℝ) ^ (β - 1) := by
    have hsub : qParam β n - S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
          (1 + c' / (n : ℝ)) ≤
        max C₂ 0 * (S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
          (n : ℝ) ^ (-2 : ℝ)) :=
      (le_abs_self _).trans (hb₂.trans
        (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hrhs_pos.le))
    have ht1 : S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
          (1 + c' / (n : ℝ)) ≤
        S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ)⁻¹ * (1 + |c'|) := by
      have hpos_pre : 0 ≤ S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) := by positivity
      calc S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) * (1 + c' / (n : ℝ))
          ≤ S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) *
              |(n : ℝ) ^ (-2 + 2 * β) * (1 + c' / (n : ℝ))| := by
            rw [mul_assoc (S * (n : ℝ) ^ (β - 1) * (1 - 2 * β))]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hpos_pre
        _ = S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) *
              ((n : ℝ) ^ (-2 + 2 * β) * |1 + c' / (n : ℝ)|) := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
        _ ≤ S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * ((n : ℝ)⁻¹ * (1 + |c'|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hrp_le_inv h1c (abs_nonneg _) (by positivity)) hpos_pre
        _ = _ := by ring
    have ht2 : max C₂ 0 * (S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ) ^ (-2 + 2 * β) *
          (n : ℝ) ^ (-2 : ℝ)) ≤
        max C₂ 0 * (S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ)⁻¹ * 1) := by
      gcongr
    linarith [show S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ)⁻¹ * (1 + |c'|) +
        max C₂ 0 * (S * (n : ℝ) ^ (β - 1) * (1 - 2 * β) * (n : ℝ)⁻¹ * 1) =
      (S * (1 - 2 * β) * (1 + |c'| + max C₂ 0) / (n : ℝ)) * (n : ℝ) ^ (β - 1) by ring]
  have hineq : S - max C₁ 0 / (n : ℝ) ≤ S * (1 - 2 * β) * (1 + |c'| + max C₂ 0) / (n : ℝ) :=
    le_of_mul_le_mul_right (hlo.trans hhi) hrp_pos
  have hSn : S ≤ K / (n : ℝ) := by dsimp [K]; rw [add_div]; linarith
  have hn_gt : K / S < (n : ℝ) := lt_of_ceil_add_two_le hnK.le
  have := (div_lt_iff₀ hS_pos).mp hn_gt
  have := (le_div_iff₀ hn_pos).mp hSn
  linarith

/-- Asymptotic expansion `\eqref{gamma-asymptotics}`:
`γ_n = ((1 - β) / √(1 - 2β)) n^{-β} (1 + O(n^{-1}))`. -/
theorem gammaParam_asymptotics {β : ℝ} (hβ : β < 1 / 2) :
    (fun n : ℕ ↦
        gammaParam β n - ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-β - 1)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have h1b_pos : 0 < 1 - β := by linarith
  obtain ⟨_, hg⟩ := gammaNorm_hasExp1 hβ
  have hO := isBigO_scale_of_ratio (by positivity : 0 < (1 - β) / Real.sqrt (1 - 2 * β))
    (hasExp1_isBigO_one hg)
  rwa [show -β + -1 = -β - 1 by ring] at hO

/-- Asymptotic expansion `\eqref{inner-product-h-asymptotics}` of `<r_{n-1}, h_n>`:
`q_n - γ_n n^{-1 + 2β} = (-β / √(1 - 2β)) n^{β - 1} (1 + O(n^{-1}))`. -/
theorem rhs_condition_h_asymptotics {β : ℝ} (hβ : β < 1 / 2) :
    (fun n : ℕ ↦
        (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) -
          (-β / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (β - 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β - 2)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  obtain ⟨Mq, hMq⟩ := (qParam_sub_leading_isBigO hβ).bound
  obtain ⟨Mγ, hMγ⟩ := (gammaParam_asymptotics hβ).bound
  refine IsBigO.of_bound (max Mq 0 + max Mγ 0) ?_
  filter_upwards [hMq, hMγ, eventually_ge_atTop 2] with n hmq hmγ hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_ne : Real.sqrt (1 - 2 * β) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hcoeff :
      Real.sqrt (1 - 2 * β) - (1 - β) / Real.sqrt (1 - 2 * β) = -β / Real.sqrt (1 - 2 * β) := by
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hp_pos.le]
    ring
  have hrp1 : (n : ℝ) ^ (-β) * (n : ℝ) ^ (-1 + 2 * β) = (n : ℝ) ^ (β - 1) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hrp2 : (n : ℝ) ^ (-β - 1) * (n : ℝ) ^ (-1 + 2 * β) = (n : ℝ) ^ (β - 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    show (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) -
        (-β / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (β - 1) =
      (qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)) -
        (gammaParam β n - ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β)) *
          (n : ℝ) ^ (-1 + 2 * β) by rw [← hcoeff, ← hrp1]; ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hmq hmγ
  have htri := abs_sub (qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1))
    ((gammaParam β n - ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β)) *
      (n : ℝ) ^ (-1 + 2 * β))
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at htri
  have h1 : |qParam β n - Real.sqrt (1 - 2 * β) * (n : ℝ) ^ (β - 1)| ≤
      max Mq 0 * (n : ℝ) ^ (β - 2) :=
    hmq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : |gammaParam β n - ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β)| *
        (n : ℝ) ^ (-1 + 2 * β) ≤ max Mγ 0 * (n : ℝ) ^ (β - 2) := by
    calc _ ≤ (max Mγ 0 * (n : ℝ) ^ (-β - 1)) * (n : ℝ) ^ (-1 + 2 * β) :=
          mul_le_mul_of_nonneg_right
            (hmγ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity)
      _ = max Mγ 0 * (n : ℝ) ^ (β - 2) := by rw [mul_assoc, hrp2]
  rw [add_mul]
  linarith

/-- Consecutive parameter quotient asymptotics `\eqref{quotient-asymptotics}`:
`γ_m / γ_{m-1} = 1 - β / m + o(m^{-1})` and `q_{m-1} / q_{m-2} = 1 + (β - 1) / m + o(m^{-1})`. -/
theorem quotient_asymptotics {β : ℝ} (hβ : β < 1 / 2) :
    (fun m : ℕ ↦
        gammaParam β m / gammaParam β (m - 1) - (1 - β / (m : ℝ))) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) ∧
    (fun m : ℕ ↦
        qParam β (m - 1) / qParam β (m - 2) - (1 + (β - 1) / (m : ℝ))) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have h1b_pos : 0 < 1 - β := by linarith
  constructor
  · obtain ⟨_, hg⟩ := gammaNorm_hasExp1 hβ
    set L : ℝ := (1 - β) / Real.sqrt (1 - 2 * β)
    have hL_ne : L ≠ 0 := by positivity
    let u : ℕ → ℝ := fun m ↦ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ β
    let v : ℕ → ℝ := fun m ↦ (gammaParam β m / (L * (m : ℝ) ^ (-β))) /
      (gammaParam β (m - 1) / (L * ((m - 1 : ℕ) : ℝ) ^ (-β)))
    refine (mul_ratio_one_isLittleO
      (isLittleO_inv_of_isBigO_inv_sq (hasExp2_isBigO_two (hasExp2_rpow_ratio β)))
      (hasExp1_ratio_isLittleO hg)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 3] with m hm3
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      rw [cast_sub_one_real (by omega)]; linarith
    have hrp_ratio :
        (m : ℝ) ^ (-β) / ((m - 1 : ℕ) : ℝ) ^ (-β) = (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ β := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hmm1_pos.le, inv_div_inv,
        Real.div_rpow hmm1_pos.le hm_pos.le]
    have hprod : u m * v m = gammaParam β m / gammaParam β (m - 1) := by
      dsimp only [u, v]
      rw [← hrp_ratio]
      field_simp [hL_ne, gammaParam_ne_zero hβ (by omega : 2 ≤ m - 1),
        (Real.rpow_pos_of_pos hm_pos _).ne', (Real.rpow_pos_of_pos hmm1_pos _).ne']
    rw [hprod]; ring
  · obtain ⟨_, _, hq, _⟩ := qNorm_hasExp2 hβ
    set S : ℝ := Real.sqrt (1 - 2 * β)
    have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    let u : ℕ → ℝ := fun m ↦ (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (1 - β)
    let v : ℕ → ℝ := fun m ↦ (qParam β (m - 1) / (S * ((m - 1 : ℕ) : ℝ) ^ (β - 1))) /
      (qParam β (m - 2) / (S * ((m - 2 : ℕ) : ℝ) ^ (β - 1)))
    have hu : (fun m : ℕ ↦ u m - (1 + (β - 1) / (m : ℝ))) =o[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
      refine isLittleO_inv_of_isBigO_inv_sq
        ((hasExp2_isBigO_two (hasExp2_shift_sub_one (hasExp2_rpow_ratio (1 - β)))).congr' ?_
          EventuallyEq.rfl)
      filter_upwards [eventually_ge_atTop 3] with m hm3
      dsimp only [u]
      rw [show m - 1 - 1 = m - 2 by omega]
      ring
    have hv : (fun m : ℕ ↦ v m - 1) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
      have hrat := isLittleO_iff.mp (hasExp1_ratio_isLittleO (hasExp1_of_hasExp2 hq))
      rw [isLittleO_iff]
      intro ε hε
      obtain ⟨Nv, hNv⟩ := eventually_atTop.mp (hrat (by positivity : 0 < ε / 2))
      filter_upwards [eventually_ge_atTop (max (Nv + 1) 4)] with m hm4
      have hm_ge4 : 4 ≤ m := (le_max_right _ _).trans hm4
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm_ge4
      have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        rw [cast_sub_one_real (by omega)]; linarith
      have hhalf : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
        rw [cast_sub_one_real (by omega)]; linarith
      have hm := hNv (m - 1) (by have := (le_max_left _ _).trans hm4; omega)
      rw [show m - 1 - 1 = m - 2 by omega, norm_rpow_neg_one hmm1_pos] at hm
      rw [Real.norm_eq_abs, norm_rpow_neg_one hm_pos]
      have hinv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hmm1_pos hm_pos]
        linarith
      calc |v m - 1| ≤ (ε / 2) * ((m - 1 : ℕ) : ℝ)⁻¹ := hm
        _ ≤ (ε / 2) * (2 * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ε * (m : ℝ)⁻¹ := by ring
    refine (mul_ratio_one_isLittleO hu hv).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 3] with m hm3
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      rw [cast_sub_one_real (by omega)]; linarith
    have hmm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith
    have hrp_ratio : ((m - 1 : ℕ) : ℝ) ^ (β - 1) / ((m - 2 : ℕ) : ℝ) ^ (β - 1) =
        (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (1 - β) := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hmm1_pos.le, Real.rpow_neg hmm2_pos.le,
        inv_div_inv, Real.div_rpow hmm2_pos.le hmm1_pos.le]
    dsimp only [u, v]
    rw [← hrp_ratio]
    field_simp [hS_ne, qParam_ne_zero hβ (by omega : 1 ≤ m - 2),
      (Real.rpow_pos_of_pos hmm1_pos _).ne', (Real.rpow_pos_of_pos hmm2_pos _).ne']

/-- Exact algebraic factorization of the inductive coefficient:
`(γ_{m-1}⁻¹ - q_{m-1}) γ_m = (γ_m / γ_{m-1}) (q_{m-1} / q_{m-2})` for `m ≥ 3`. -/
theorem inductive_factor_eq_quotient_mul {β : ℝ} (hβ : β < 1 / 2) {m : ℕ} (hm : 3 ≤ m) :
    ((gammaParam β (m - 1))⁻¹ - qParam β (m - 1)) * gammaParam β m =
      (gammaParam β m / gammaParam β (m - 1)) * (qParam β (m - 1) / qParam β (m - 2)) := by
  have hqm1 : qParam β (m - 1) ≠ 0 := qParam_ne_zero hβ (by omega)
  have hγm1 : gammaParam β (m - 1) ≠ 0 := gammaParam_ne_zero hβ (by omega)
  have h1 : 1 - gammaParam β (m - 1) * qParam β (m - 1) = qParam β (m - 1) / qParam β (m - 2) := by
    rw [gammaParam_def, show m - 1 - 1 = m - 2 by omega, sub_mul, inv_mul_cancel₀ hqm1,
      div_eq_mul_inv]; ring
  calc ((gammaParam β (m - 1))⁻¹ - qParam β (m - 1)) * gammaParam β m
      = (gammaParam β m / gammaParam β (m - 1)) *
          (1 - gammaParam β (m - 1) * qParam β (m - 1)) := by field_simp [hγm1]
    _ = (gammaParam β m / gammaParam β (m - 1)) *
          (qParam β (m - 1) / qParam β (m - 2)) := by rw [h1]

/-- Inductive factor asymptotics `\eqref{inductive-factor-asymptotics}`:
`(γ_{m-1}⁻¹ - q_{m-1}) γ_m = 1 - (1 + o_m(1)) m^{-1}`. -/
theorem inductive_factor_asymptotics {β : ℝ} (hβ : β < 1 / 2) :
    (fun m : ℕ ↦
        ((gammaParam β (m - 1))⁻¹ - qParam β (m - 1)) * gammaParam β m -
          (1 - (m : ℝ)⁻¹)) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨hqγ, hqq⟩ := quotient_asymptotics hβ
  rw [isLittleO_iff]
  intro ε hε
  set δ : ℝ := min (ε / (3 * (|β| + |β - 1| + 3))) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [isLittleO_iff.mp hqγ hδ_pos, isLittleO_iff.mp hqq hδ_pos, eventually_ge_atTop 3,
    eventually_gt_atTop (Nat.ceil (3 * (|β| * |β - 1| + 1) / ε) + 2)] with m hm1 hm2 hm3 hmε
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  rw [Real.norm_eq_abs, norm_rpow_neg_one hm_pos] at hm1 hm2 ⊢
  set r₁ : ℝ := gammaParam β m / gammaParam β (m - 1) - (1 - β / (m : ℝ))
  set r₂ : ℝ := qParam β (m - 1) / qParam β (m - 2) - (1 + (β - 1) / (m : ℝ))
  have hδ_half : δ ≤ 1 / 2 := min_le_right (ε / (3 * (|β| + |β - 1| + 3))) (1 / 2)
  have hr₂_le1 : |r₂| ≤ 1 := hm2.trans (by nlinarith [hδ_half, inv_le_one_of_one_le₀ hm_ge1])
  have hb1 : |1 - β / (m : ℝ)| ≤ |β| + 1 := by
    have h1 : |β / (m : ℝ)| ≤ |β| := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg β) hm_ge1
    have htri := abs_sub (1 : ℝ) (β / (m : ℝ))
    rw [abs_one] at htri
    linarith
  have hb2 : |1 + (β - 1) / (m : ℝ) + r₂| ≤ |β - 1| + 2 := by
    have h1 : |(β - 1) / (m : ℝ)| ≤ |β - 1| := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg _) hm_ge1
    have htri2 := abs_add_le (1 : ℝ) ((β - 1) / (m : ℝ))
    rw [abs_one] at htri2
    linarith [abs_add_le (1 + (β - 1) / (m : ℝ)) r₂]
  rw [show ((gammaParam β (m - 1))⁻¹ - qParam β (m - 1)) * gammaParam β m - (1 - (m : ℝ)⁻¹) =
        r₁ * (1 + (β - 1) / (m : ℝ) + r₂) + (1 - β / (m : ℝ)) * r₂ +
          -((β * (β - 1)) / (m : ℝ) ^ 2) by
    rw [inductive_factor_eq_quotient_mul hβ hm3,
      show gammaParam β m / gammaParam β (m - 1) = (1 - β / (m : ℝ)) + r₁ by dsimp [r₁]; ring,
      show qParam β (m - 1) / qParam β (m - 2) = (1 + (β - 1) / (m : ℝ)) + r₂ by dsimp [r₂]; ring]
    field_simp [hm_pos.ne']; ring]
  have hδ_le : δ ≤ ε / (3 * (|β| + |β - 1| + 3)) := min_le_left _ _
  have ht1 : |r₁ * (1 + (β - 1) / (m : ℝ) + r₂)| ≤ (ε / 3) * (m : ℝ)⁻¹ := by
    rw [abs_mul, mul_comm]
    have hcoeff : (|β - 1| + 2) * (ε / (3 * (|β| + |β - 1| + 3))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg β, abs_nonneg (β - 1)]
    calc |1 + (β - 1) / (m : ℝ) + r₂| * |r₁|
        ≤ (|β - 1| + 2) * (δ * (m : ℝ)⁻¹) := by gcongr
      _ ≤ (|β - 1| + 2) * ((ε / (3 * (|β| + |β - 1| + 3))) * (m : ℝ)⁻¹) := by gcongr
      _ = ((|β - 1| + 2) * (ε / (3 * (|β| + |β - 1| + 3)))) * (m : ℝ)⁻¹ := by ring
      _ ≤ (ε / 3) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have ht2 : |(1 - β / (m : ℝ)) * r₂| ≤ (ε / 3) * (m : ℝ)⁻¹ := by
    rw [abs_mul]
    have hcoeff : (|β| + 1) * (ε / (3 * (|β| + |β - 1| + 3))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg β, abs_nonneg (β - 1)]
    calc |1 - β / (m : ℝ)| * |r₂| ≤ (|β| + 1) * (δ * (m : ℝ)⁻¹) := by gcongr
      _ ≤ (|β| + 1) * ((ε / (3 * (|β| + |β - 1| + 3))) * (m : ℝ)⁻¹) := by gcongr
      _ = ((|β| + 1) * (ε / (3 * (|β| + |β - 1| + 3)))) * (m : ℝ)⁻¹ := by ring
      _ ≤ (ε / 3) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have ht3 : |(β * (β - 1)) / (m : ℝ) ^ 2| ≤ (ε / 3) * (m : ℝ)⁻¹ := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hm_pos), abs_mul]
    have hmul : 3 * (|β| * |β - 1|) ≤ ε * (m : ℝ) := by
      have := (div_lt_iff₀ hε).mp (lt_of_ceil_add_two_le hmε.le); linarith
    rw [show |β| * |β - 1| / (m : ℝ) ^ 2 = (|β| * |β - 1| / (m : ℝ)) * (m : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr (by linarith)) (by positivity)
  have htri3 := abs_add3_le (r₁ * (1 + (β - 1) / (m : ℝ) + r₂))
    ((1 - β / (m : ℝ)) * r₂) (-((β * (β - 1)) / (m : ℝ) ^ 2))
  rw [abs_neg] at htri3
  linarith

/-- Consecutive step-parameter ratio bound `q_{n-1} / q_n - 1 = O(n^{-1})`. -/
theorem qParam_prev_div_sub_one_isBigO {β : ℝ} (hβ : β < 1 / 2) :
    (fun n : ℕ ↦ qParam β (n - 1) / qParam β n - 1) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  obtain ⟨c₁, c₂, hq, hqinv⟩ := qNorm_hasExp2 hβ
  have hprod := hasExp1_of_hasExp2
    (hasExp2_mul (hasExp2_rpow_ratio (β - 1)) (hasExp2_mul (hasExp2_shift_sub_one hq) hqinv))
  refine (hasExp1_isBigO_one hprod).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]; linarith
  let S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  change (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (β - 1) *
      ((qParam β (n - 1) / (S * ((n - 1 : ℕ) : ℝ) ^ (β - 1))) *
        ((S * (n : ℝ) ^ (β - 1)) / qParam β n)) - 1 =
    qParam β (n - 1) / qParam β n - 1
  rw [Real.div_rpow hnm1_pos.le hn_pos.le]
  field_simp [hS_ne, qParam_ne_zero hβ (by omega : 1 ≤ n),
    (Real.rpow_pos_of_pos hn_pos _).ne', (Real.rpow_pos_of_pos hnm1_pos _).ne']

private lemma hasExp1_affine {f g : ℕ → ℝ} {a₁ b₁ w₁ w₂ : ℝ} (hw : w₁ + w₂ = 1)
    (hf : HasExp1 f a₁) (hg : HasExp1 g b₁) :
    HasExp1 (fun n ↦ w₁ * f n + w₂ * g n) (w₁ * a₁ + w₂ * b₁) := by
  obtain ⟨C₁, hC₁, N₁, hN₁, hbf⟩ := hf
  obtain ⟨C₂, hC₂, N₂, hN₂, hbg⟩ := hg
  refine ⟨|w₁| * C₁ + |w₂| * C₂, by positivity, max N₁ N₂, le_trans hN₁ (le_max_left _ _),
    fun n hn ↦ ?_⟩
  dsimp only
  have hb1 := hbf n ((le_max_left _ _).trans hn)
  have hb2 := hbg n ((le_max_right _ _).trans hn)
  rw [show w₁ * f n + w₂ * g n - (1 + (w₁ * a₁ + w₂ * b₁) / (n : ℝ)) =
      w₁ * (f n - (1 + a₁ / (n : ℝ))) + w₂ * (g n - (1 + b₁ / (n : ℝ))) by
    rw [add_div, mul_div_assoc, mul_div_assoc]; linear_combination hw]
  have htri := abs_add_le (w₁ * (f n - (1 + a₁ / (n : ℝ)))) (w₂ * (g n - (1 + b₁ / (n : ℝ))))
  rw [abs_mul, abs_mul] at htri
  have h1 : |w₁| * |f n - (1 + a₁ / (n : ℝ))| ≤ (|w₁| * C₁) / (n : ℝ) ^ 2 := by
    calc |w₁| * |f n - (1 + a₁ / (n : ℝ))| ≤ |w₁| * (C₁ / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hb1 (abs_nonneg w₁)
      _ = (|w₁| * C₁) / (n : ℝ) ^ 2 := by ring
  have h2 : |w₂| * |g n - (1 + b₁ / (n : ℝ))| ≤ (|w₂| * C₂) / (n : ℝ) ^ 2 := by
    calc |w₂| * |g n - (1 + b₁ / (n : ℝ))| ≤ |w₂| * (C₂ / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (abs_nonneg w₂)
      _ = (|w₂| * C₂) / (n : ℝ) ^ 2 := by ring
  rw [add_div]
  linarith

/-- Consecutive ratio asymptotics for `q_n - γ_n n^{-1 + 2β}` (`\eqref{eq-716}`):
`(q_{n+1} - γ_{n+1} (n + 1)^{-1 + 2β}) / (q_n - γ_n n^{-1 + 2β}) = 1 + (β - 1) / n + o(n^{-1})`. -/
theorem rhs_condition_h_ratio_asymptotics {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) :
    (fun n : ℕ ↦
        (qParam β (n + 1) - gammaParam β (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β)) /
          (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) -
        (1 + (β - 1) / (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have h1b_pos : 0 < 1 - β := by linarith
  obtain ⟨c₁, _, hq2, _⟩ := qNorm_hasExp2 hβ₁
  obtain ⟨g₁, hg1⟩ := gammaNorm_hasExp1 hβ₁
  let S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  have hS_sq : S ^ 2 = 1 - 2 * β := Real.sq_sqrt hp_pos.le
  set w₁ : ℝ := -(1 - 2 * β) / β
  set w₂ : ℝ := (1 - β) / β
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hβ₀.ne']; ring
  let f : ℕ → ℝ := fun n ↦
    (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) /
      ((-β / S) * (n : ℝ) ^ (β - 1))
  have hf_exp1 : HasExp1 f (w₁ * c₁ + w₂ * g₁) := by
    obtain ⟨C, hC, N₀, hN₀, hb⟩ := hasExp1_affine hw (hasExp1_of_hasExp2 hq2) hg1
    refine ⟨C, hC, N₀, hN₀, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := hN₀.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmatch : f n =
        w₁ * (qParam β n / (S * (n : ℝ) ^ (β - 1))) +
          w₂ * (gammaParam β n / (((1 - β) / S) * (n : ℝ) ^ (-β))) := by
      have hrp : (n : ℝ) ^ (-1 + 2 * β) = (n : ℝ) ^ (β - 1) / (n : ℝ) ^ (-β) := by
        rw [← Real.rpow_sub hn_pos]
        congr 1; ring
      dsimp only [f, w₁, w₂]
      rw [hrp, ← hS_sq]
      field_simp [hβ₀.ne', hS_pos.ne', h1b_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
      ring
    dsimp only at hb ⊢
    rw [hmatch]
    exact hb n hn
  have ⟨Cf, hCf, Nf, hNf, hbf⟩ := hf_exp1
  set N_pos : ℕ := max Nf (Nat.ceil (2 * (|w₁ * c₁ + w₂ * g₁| + Cf + 1)) + 3)
  have hf_ne : ∀ n ≥ N_pos, f n ≠ 0 := by
    intro n hn
    have hn2 : 2 ≤ n := hNf.trans ((le_max_left _ _).trans hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_gt : 2 * (|w₁ * c₁ + w₂ * g₁| + Cf + 1) < (n : ℝ) :=
      lt_of_ceil_add_two_le (by have := (le_max_right _ _).trans hn; omega)
    have hb := hbf n ((le_max_left _ _).trans hn)
    have h1 : |f n - (1 + (w₁ * c₁ + w₂ * g₁) / (n : ℝ))| ≤ Cf / (n : ℝ) :=
      hb.trans (div_le_div_of_nonneg_left hCf hn_pos (by nlinarith))
    have h2 : |(w₁ * c₁ + w₂ * g₁) / (n : ℝ)| = |w₁ * c₁ + w₂ * g₁| / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]
    have hsum : (Cf + |w₁ * c₁ + w₂ * g₁|) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith [abs_nonneg (w₁ * c₁ + w₂ * g₁)]
    rw [add_div] at hsum
    have hclose : |f n - 1| ≤ 1 / 2 := by
      rw [show f n - 1 = (f n - (1 + (w₁ * c₁ + w₂ * g₁) / (n : ℝ))) +
        (w₁ * c₁ + w₂ * g₁) / (n : ℝ) by ring]
      linarith [abs_add_le (f n - (1 + (w₁ * c₁ + w₂ * g₁) / (n : ℝ)))
        ((w₁ * c₁ + w₂ * g₁) / (n : ℝ))]
    linarith [(abs_le.mp hclose).1]
  have hshift := mul_ratio_one_isLittleO
    (isLittleO_inv_of_isBigO_inv_sq (hasExp2_isBigO_two (hasExp2_rpow_ratio (1 - β))))
    (hasExp1_ratio_isLittleO hf_exp1)
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (isLittleO_iff.mp hshift (by positivity : 0 < ε / 2))
  filter_upwards [eventually_ge_atTop (max (max M₀ N_pos) 3),
    eventually_gt_atTop (Nat.ceil (2 * (|β - 1| + 1) / ε) + 2)] with n hn_ge hn_eps
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnp1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hm := hM₀ (n + 1) (by have := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge; omega)
  rw [Nat.add_sub_cancel, Real.norm_eq_abs, norm_rpow_neg_one hnp1_pos, neg_div,
    ← sub_eq_add_neg] at hm
  rw [Real.norm_eq_abs, norm_rpow_neg_one hn_pos]
  have hfn_ne : f n ≠ 0 := hf_ne n
    (((le_max_right _ _).trans (le_max_left _ _)).trans hn_ge)
  have hratio_id :
      (qParam β (n + 1) - gammaParam β (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β)) /
        (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) =
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) * (f (n + 1) / f n) := by
    have hrp_ratio : ((n + 1 : ℕ) : ℝ) ^ (β - 1) / (n : ℝ) ^ (β - 1) =
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hnp1_pos.le, Real.rpow_neg hn_pos.le,
        inv_div_inv, Real.div_rpow hn_pos.le hnp1_pos.le]
    have hnum1 : qParam β (n + 1) - gammaParam β (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β) =
        ((-β / S) * ((n + 1 : ℕ) : ℝ) ^ (β - 1)) * f (n + 1) := by
      dsimp only [f]
      rw [mul_div_cancel₀ _ (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hβ₀.ne') hS_pos.ne')
        (Real.rpow_pos_of_pos hnp1_pos _).ne')]
    have hnum0 : qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) =
        ((-β / S) * (n : ℝ) ^ (β - 1)) * f n := by
      dsimp only [f]
      rw [mul_div_cancel₀ _ (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hβ₀.ne') hS_pos.ne')
        (Real.rpow_pos_of_pos hn_pos _).ne')]
    rw [hnum1, hnum0, ← hrp_ratio]
    field_simp [hβ₀.ne', hS_pos.ne', hfn_ne, (Real.rpow_pos_of_pos hn_pos _).ne',
      (Real.rpow_pos_of_pos hnp1_pos _).ne']
  rw [hratio_id, show ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) * (f (n + 1) / f n) -
        (1 + (β - 1) / (n : ℝ)) =
      (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) * (f (n + 1) / f n) -
        (1 - (1 - β) / ((n + 1 : ℕ) : ℝ))) +
      -((β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by
    push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring]
  have h1 : |((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) * (f (n + 1) / f n) -
      (1 - (1 - β) / ((n + 1 : ℕ) : ℝ))| ≤ (ε / 2) * (n : ℝ)⁻¹ :=
    hm.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)) (by positivity))
  have h2 : |-(β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤ (ε / 2) * (n : ℝ)⁻¹ := by
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hn_pos hnp1_pos)]
    have hgt : 2 * (|β - 1| + 1) / ε < (n : ℝ) := lt_of_ceil_add_two_le hn_eps.le
    have hmul_eps : 2 * |β - 1| ≤ ε * ((n + 1 : ℕ) : ℝ) := by
      have hgt' := (div_lt_iff₀ hε).mp hgt
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith [abs_nonneg (β - 1)]
    rw [show |β - 1| / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      (|β - 1| / ((n + 1 : ℕ) : ℝ)) * (n : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hnp1_pos).mpr (by linarith)) (by positivity)
  have htri := abs_add_le
    (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 - β) * (f (n + 1) / f n) -
      (1 - (1 - β) / ((n + 1 : ℕ) : ℝ)))
    (-((β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))))
  rw [neg_div] at h2
  linarith

end Papers.arxiv_2307_07679

end
