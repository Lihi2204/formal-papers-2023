module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis,
   "Sharp upper bounds for integral quantities related to the Bellman function of
   three variables of the dyadic maximal operator", arXiv:2312.05498 (v1),
   https://arxiv.org/abs/2312.05498. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Real.MelasRoot

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4 Implicit Root Curve `t(β)`: Existence, Uniqueness, and Differentiability

This module formalizes the first half of Section 4 (`\label{sec:3}`, lines 380–615) of
Eleftherios N. Nikolidakis, *Sharp upper bounds for integral quantities related to the Bellman
function of three variables of the dyadic maximal operator* (`arXiv:2312.05498v1`):

1. **Right-hand side `T₁(β)` and Claims 1 & 3**: `secondApproachT1`, `secondApproachT1_eq_claim1`
   (`\label{eq:3p7}`), `secondApproach_claim3_le`, and `secondApproach_claim3` (lines 534–544).
2. **Existence, uniqueness, and strict lower bound of `t(β)` (`\label{eq:3p4}`)**:
   `existsUnique_secondApproachRoot`, `secondApproachRoot`, `secondApproachRoot_ge_one`,
   `secondApproachRoot_gt_one`, `secondApproachRoot_spec`, `secondApproachRoot_zero_spec`
   (`\label{eq:3p14}`), `secondApproach_conj_coeff_lt_one` (`\label{eq:3p16}`), and the constant
   boundary benchmark `secondApproachRoot_one_one_eq_one` at `(s₁, s₂) = (1, 1)`.
3. **Auxiliary function `ϑ(β)`, Claim 2 (`\label{eq:3p10}`), and differentiability of `t(β)`**:
   `secondApproachTheta`, `secondApproach_claim2`, quotient derivative identities
   `hasDerivAt_secondApproach_quotients` (`i)`–`iii)` on lines 403–417), continuity
   `continuousOn_secondApproachRoot`, interior implicit differentiation
   `hasDerivAt_secondApproachRoot` (`\label{eq:3p5}`, `\label{eq:3p15}`), closed-interval
   differentiability `hasDerivWithinAt_secondApproachRoot_Icc`, and strict positivity of the left
   endpoint derivative `secondApproachRootSlope_conj_pos` (`\label{eq:3p17}`).

## Main declarations

* `Papers.«arxiv-2312.05498».secondApproachT1`,
  `Papers.«arxiv-2312.05498».secondApproachT1_def`,
  `Papers.«arxiv-2312.05498».secondApproachT1_zero`,
  `Papers.«arxiv-2312.05498».secondApproachT1_eq_claim1`
* `Papers.«arxiv-2312.05498».secondApproach_s1_lt_one`,
  `Papers.«arxiv-2312.05498».secondApproach_div_lt_one`,
  `Papers.«arxiv-2312.05498».secondApproach_claim3_le`,
  `Papers.«arxiv-2312.05498».secondApproach_claim3`,
  `Papers.«arxiv-2312.05498».secondApproach_conj_coeff_lt_one`
* `Papers.«arxiv-2312.05498».existsUnique_secondApproachRoot`,
  `Papers.«arxiv-2312.05498».secondApproachRoot`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_def`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_ge_one`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_gt_one`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_spec`,
  `Papers.«arxiv-2312.05498».eq_secondApproachRoot_iff`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_zero_spec`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_one_one_eq_one`
* `Papers.«arxiv-2312.05498».secondApproachTheta`,
  `Papers.«arxiv-2312.05498».secondApproachTheta_def`,
  `Papers.«arxiv-2312.05498».secondApproachTheta_zero`,
  `Papers.«arxiv-2312.05498».secondApproachTheta_conj`,
  `Papers.«arxiv-2312.05498».secondApproachTheta_neg`,
  `Papers.«arxiv-2312.05498».strictMonoOn_secondApproachTheta`,
  `Papers.«arxiv-2312.05498».secondApproach_claim2`
* `Papers.«arxiv-2312.05498».hasDerivAt_secondApproach_quotients`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope_def`,
  `Papers.«arxiv-2312.05498».continuousOn_secondApproachRoot`,
  `Papers.«arxiv-2312.05498».secondApproachRoot_denom_pos`,
  `Papers.«arxiv-2312.05498».hasDerivAt_secondApproachRoot`,
  `Papers.«arxiv-2312.05498».continuousOn_secondApproachRootSlope`,
  `Papers.«arxiv-2312.05498».hasDerivWithinAt_secondApproachRoot_Icc`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope_conj_pos`

## Source correspondence

* `main.tex` (`\label{sec:3}`, lines 380–615):
  equations `\label{eq:3p2}`, `\label{eq:3p4}`, `\label{eq:3p5}`, `\label{eq:3p7}` (Claim 1),
  `\label{eq:3p10}` (Claim 2), `\label{eq:3p14}`, Claim 3 (lines 534–544), `\label{eq:3p15}`,
  `\label{eq:3p16}`, and `\label{eq:3p17}`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_05498

/-! ### Private Denominator and Ratio Bounds -/

private noncomputable def sec4G (p q β : ℝ) : ℝ :=
  q * (p - 1) * (β + 1) - p * (q - 1)

private lemma sec4G_zero (p q : ℝ) : sec4G p q 0 = p - q := by
  unfold sec4G; ring

private lemma sec4G_conj {p : ℝ} (hp : 1 < p) (q : ℝ) :
    sec4G p q (1 / (p - 1)) = p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  unfold sec4G; field_simp [hp1]; ring

private lemma sec4G_pos {p q β : ℝ} (hq : 1 < q) (hpq : q < p) (hβ : 0 ≤ β) :
    0 < sec4G p q β := by
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hslope : 0 ≤ q * (p - 1) * β := by positivity
  unfold sec4G; linarith

private lemma sec4G_sub_p_neg {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β < 1 / (p - 1)) : sec4G p q β - p < 0 := by
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hmul : (p - 1) * β < 1 := by
    have := (lt_div_iff₀ hp1).mp hβ; linarith
  have hqmul : q * ((p - 1) * β - 1) < 0 :=
    mul_neg_of_pos_of_neg hq0 (sub_neg.mpr hmul)
  unfold sec4G; linarith

private lemma rpow_q_sub_one_le_iff {p q s₁ s₂ : ℝ} (hpq : q < p) (hq : 1 < q)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) :
    s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ := by
  have hp1 : 0 < p - 1 := by linarith
  have h1 : (s₁ ^ (q - 1)) ^ (1 / (p - 1)) ≤ (s₂ ^ (p - 1)) ^ (1 / (p - 1)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hs₁.le _) hrel (by positivity)
  rw [← Real.rpow_mul hs₁.le, ← Real.rpow_mul hs₂.le] at h1
  field_simp [hp1.ne'] at h1
  simpa [Real.rpow_one] using h1

private lemma s1_le_one_of_rel {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    s₁ ≤ 1 := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := by linarith
  have hs1_pow : s₁ ^ (q - 1) ≤ 1 := hrel.trans (Real.rpow_le_one hs₂_pos.le hs₂ hp1.le)
  by_contra hgt
  push Not at hgt
  exact (Real.one_lt_rpow hgt hq1).not_ge hs1_pow

/-- Strict upper bound `s₁ < 1` deduced from `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)` and `0 < s₂ < 1`. -/
theorem secondApproach_s1_lt_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    s₁ < 1 := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := by linarith
  have hs1_pow : s₁ ^ (q - 1) < 1 := hrel.trans_lt (Real.rpow_lt_one hs₂_pos.le hs₂ hp1)
  by_contra hge
  push Not at hge
  exact (Real.one_le_rpow hge hq1.le).not_gt hs1_pow

private lemma s1_div_s2_le_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    s₁ / s₂ ≤ 1 := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 ≤ p - q := (sub_pos.mpr hpq).le
  have hpow : (s₁ / s₂) ^ (q - 1) ≤ 1 := by
    rw [Real.div_rpow hs₁.le hs₂_pos.le, div_le_one (Real.rpow_pos_of_pos hs₂_pos _)]
    have hs2_pow : s₂ ^ (p - 1) ≤ s₂ ^ (q - 1) := by
      calc
        s₂ ^ (p - 1) = s₂ ^ ((q - 1) + (p - q)) := by ring_nf
        _ = s₂ ^ (q - 1) * s₂ ^ (p - q) := Real.rpow_add hs₂_pos _ _
        _ ≤ s₂ ^ (q - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hs₂_pos.le hs₂ hpq0)
            (Real.rpow_nonneg hs₂_pos.le _)
        _ = s₂ ^ (q - 1) := mul_one _
    exact hrel.trans hs2_pow
  by_contra hgt
  push Not at hgt
  exact (Real.one_lt_rpow hgt hq1).not_ge hpow

/-- Strict upper bound `s₁ / s₂ < 1` deduced from `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)` and `0 < s₂ < 1`. -/
theorem secondApproach_div_lt_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    s₁ / s₂ < 1 := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hpow : (s₁ / s₂) ^ (q - 1) < 1 := by
    rw [Real.div_rpow hs₁.le hs₂_pos.le, div_lt_one (Real.rpow_pos_of_pos hs₂_pos _)]
    have hs2_pow : s₂ ^ (p - 1) < s₂ ^ (q - 1) := by
      calc
        s₂ ^ (p - 1) = s₂ ^ ((q - 1) + (p - q)) := by ring_nf
        _ = s₂ ^ (q - 1) * s₂ ^ (p - q) := Real.rpow_add hs₂_pos _ _
        _ < s₂ ^ (q - 1) * 1 :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_one hs₂_pos.le hs₂ hpq0)
            (Real.rpow_pos_of_pos hs₂_pos _)
        _ = s₂ ^ (q - 1) := mul_one _
    exact hrel.trans_lt hs2_pow
  by_contra hge
  push Not at hge
  exact (Real.one_le_rpow hge hq1.le).not_gt hpow

private lemma s1_div_rpow_le {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) :
    s₁ / s₂ ≤ s₁ ^ ((p - q) / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hs2_ge := rpow_q_sub_one_le_iff hpq hq hs₁ hs₂_pos hrel
  calc
    s₁ / s₂ ≤ s₁ / s₁ ^ ((q - 1) / (p - 1)) :=
      div_le_div_of_nonneg_left hs₁.le (Real.rpow_pos_of_pos hs₁ _) hs2_ge
    _ = s₁ ^ (1 : ℝ) / s₁ ^ ((q - 1) / (p - 1)) := by rw [Real.rpow_one]
    _ = s₁ ^ (1 - (q - 1) / (p - 1)) := (Real.rpow_sub hs₁ _ _).symm
    _ = s₁ ^ ((p - q) / (p - 1)) := by congr 1; field_simp [hp1.ne']; ring

/-! ### Section 4 Right-Hand Side `T₁(β)` and Claim 1 (`\label{eq:3p2}`, `\label{eq:3p7}`) -/

/-- The right-hand side `T₁(β)` in equation `(4.2)` (`\label{eq:3p2}`) of the second approach:
`((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) + p * (q - 1) * β * (s₁ / s₂) * ω_q(s₂)^q)
/ (q * (p - 1) * (β + 1) - p * (q - 1))`. -/
noncomputable def secondApproachT1 (p q s₁ s₂ β : ℝ) : ℝ :=
  ((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
      p * (q - 1) * β * (s₁ / s₂) * Real.melasOmega q s₂ ^ q) /
    (q * (p - 1) * (β + 1) - p * (q - 1))

/-- Definitional expansion of `secondApproachT1`. -/
theorem secondApproachT1_def (p q s₁ s₂ β : ℝ) :
    secondApproachT1 p q s₁ s₂ β =
      ((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
          p * (q - 1) * β * (s₁ / s₂) * Real.melasOmega q s₂ ^ q) /
        (q * (p - 1) * (β + 1) - p * (q - 1)) := rfl

/-- Evaluation of `secondApproachT1` at `β = 0` (`\label{eq:3p14}`): for `q < p`,
`secondApproachT1 p q s₁ s₂ 0 = s₁ - (p / (p - q)) * (s₁ / s₂)`. -/
theorem secondApproachT1_zero {p q : ℝ} (hpq : q < p) (s₁ s₂ : ℝ) :
    secondApproachT1 p q s₁ s₂ 0 = s₁ - (p / (p - q)) * (s₁ / s₂) := by
  have hpq_ne : p - q ≠ 0 := (sub_pos.mpr hpq).ne'
  rw [secondApproachT1_def]
  simp only [zero_add, Real.one_rpow, mul_one, mul_zero, zero_mul, add_zero]
  rw [show q * (p - 1) - p * (q - 1) = p - q by ring]
  field_simp [hpq_ne]

/-- Claim 1 (`\label{eq:3p7}`): whenever `G = q * (p - 1) * (β + 1) - p * (q - 1) ≠ 0` and
`s₂ ≠ 0`, `secondApproachT1 p q s₁ s₂ β` rewrites in terms of `Real.melasAlpha q s₂` as
`s₁ - (p * (β + 1) ^ q / G) * (s₁ / s₂) + p * (q - 1) * (β / G) * s₁ * Real.melasAlpha q s₂`. -/
theorem secondApproachT1_eq_claim1 {p q s₁ s₂ β : ℝ}
    (hG : q * (p - 1) * (β + 1) - p * (q - 1) ≠ 0) (hs₂ : s₂ ≠ 0) :
    secondApproachT1 p q s₁ s₂ β =
      s₁ -
        (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) * (s₁ / s₂) +
        p * (q - 1) * (β / (q * (p - 1) * (β + 1) - p * (q - 1))) * s₁ *
          Real.melasAlpha q s₂ := by
  rw [secondApproachT1_def, Real.melasAlpha_def]
  set G := q * (p - 1) * (β + 1) - p * (q - 1) with hG_def
  rw [show (p - q) * (β + 1) = G - p * (q - 1) * β by rw [hG_def]; ring]
  field_simp [hG, hs₂]; ring

/-! ### Claim 3 (Lines 534–544) -/

private lemma claim3_aux_strictAnti {p q : ℝ} (hq : 1 < q) (hpq : q < p) :
    StrictAntiOn (fun s : ℝ ↦ s - (p / (p - q)) * s ^ ((p - q) / (p - 1))) (Ioc 0 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hexp_pos : 0 < (p - q) / (p - 1) := div_pos hpq0 hp1
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1)
    (f' := fun s ↦ 1 - (p / (p - 1)) * s ^ (-(q - 1) / (p - 1)))
    (continuousOn_id.sub
      (continuousOn_const.mul (Real.continuous_rpow_const hexp_pos.le).continuousOn))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Ioc] at hs
    have hd := (hasDerivAt_id s).sub
      ((Real.hasDerivAt_rpow_const (p := (p - q) / (p - 1)) (Or.inl hs.1.ne')).const_mul
        (p / (p - q)))
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [show (p - q) / (p - 1) - 1 = -(q - 1) / (p - 1) by field_simp [hp1.ne']; ring]
    field_simp [hpq0.ne', hp1.ne']
  · rw [interior_Ioc] at hs
    have hpow_ge : 1 ≤ s ^ (-(q - 1) / (p - 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq1.le) hp1.le)
    have hmul_ge : p / (p - 1) ≤ (p / (p - 1)) * s ^ (-(q - 1) / (p - 1)) :=
      le_mul_of_one_le_right (div_nonneg hp0.le hp1.le) hpow_ge
    have hgt1 : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
    linarith

/-- Claim 3 (non-strict form on `s₂ ≤ 1`): for `1 < q < p`, `0 < s₁`, `0 < s₂ ≤ 1`, and
`s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`, we have `-q / (p - q) ≤ s₁ - (p / (p - q)) * (s₁ / s₂)`. -/
theorem secondApproach_claim3_le {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    -q / (p - q) ≤ s₁ - (p / (p - q)) * (s₁ / s₂) := by
  have hp0 : 0 < p := by linarith
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hs1_le : s₁ ≤ 1 := s1_le_one_of_rel hq hpq hs₂_pos hrel hs₂
  have hdiv_le := s1_div_rpow_le hq hpq hs₁ hs₂_pos hrel
  have hanti : (1 : ℝ) - (p / (p - q)) * (1 : ℝ) ^ ((p - q) / (p - 1)) ≤
      s₁ - (p / (p - q)) * s₁ ^ ((p - q) / (p - 1)) :=
    (claim3_aux_strictAnti hq hpq).antitoneOn ⟨hs₁, hs1_le⟩ ⟨zero_lt_one, le_rfl⟩ hs1_le
  rw [show (1 : ℝ) - (p / (p - q)) * (1 : ℝ) ^ ((p - q) / (p - 1)) = -q / (p - q) by
    rw [Real.one_rpow, mul_one]; field_simp [hpq0.ne']; ring] at hanti
  linarith [mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hp0.le hpq0.le)]

/-- Claim 3 (strict form when `s₂ < 1`): for `1 < q < p`, `0 < s₁`, `0 < s₂ < 1`, and
`s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`, we have `-q / (p - q) < s₁ - (p / (p - q)) * (s₁ / s₂)`. -/
theorem secondApproach_claim3 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    -q / (p - q) < s₁ - (p / (p - q)) * (s₁ / s₂) := by
  have hp0 : 0 < p := by linarith
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hs1_lt : s₁ < 1 := secondApproach_s1_lt_one hq hpq hs₂_pos hrel hs₂
  have hdiv_le := s1_div_rpow_le hq hpq hs₁ hs₂_pos hrel
  have hanti : (1 : ℝ) - (p / (p - q)) * (1 : ℝ) ^ ((p - q) / (p - 1)) <
      s₁ - (p / (p - q)) * s₁ ^ ((p - q) / (p - 1)) :=
    claim3_aux_strictAnti hq hpq ⟨hs₁, hs1_lt.le⟩ ⟨zero_lt_one, le_rfl⟩ hs1_lt
  rw [show (1 : ℝ) - (p / (p - q)) * (1 : ℝ) ^ ((p - q) / (p - 1)) = -q / (p - q) by
    rw [Real.one_rpow, mul_one]; field_simp [hpq0.ne']; ring] at hanti
  linarith [mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hp0.le hpq0.le)]

/-! ### Existence and Uniqueness of the Implicit Curve `t(β)` (`\label{eq:3p4}`, `\label{eq:3p16}`)
-/

private noncomputable def sec4Phi (p q s₁ s₂ β : ℝ) : ℝ :=
  (p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
    p * (q - 1) * β * (s₁ / s₂) * Real.melasOmega q s₂ ^ q - sec4G p q β + p * (β + 1) ^ q

private lemma sec4Phi_eq (p q s₁ s₂ β : ℝ) (hG : sec4G p q β ≠ 0) :
    sec4Phi p q s₁ s₂ β =
      sec4G p q β * (secondApproachT1 p q s₁ s₂ β - (1 - p * (β + 1) ^ q / sec4G p q β)) := by
  rw [secondApproachT1_def]
  change sec4Phi p q s₁ s₂ β = sec4G p q β *
    (((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
      p * (q - 1) * β * (s₁ / s₂) * Real.melasOmega q s₂ ^ q) /
      sec4G p q β - (1 - p * (β + 1) ^ q / sec4G p q β))
  unfold sec4Phi; field_simp [hG]; ring

private lemma sec4Phi_zero {p q : ℝ} (hpq : q < p) (s₁ s₂ : ℝ) :
    sec4Phi p q s₁ s₂ 0 = (p - q) * (s₁ - (p / (p - q)) * (s₁ / s₂) + q / (p - q)) := by
  have hpq_ne : p - q ≠ 0 := (sub_pos.mpr hpq).ne'
  unfold sec4Phi sec4G
  simp only [zero_add, Real.one_rpow, mul_one, mul_zero, zero_mul, add_zero]
  field_simp [hpq_ne]; ring

private lemma hasDerivAt_sec4Phi (p q s₁ s₂ : ℝ) {β : ℝ} (hβ : -1 < β) :
    HasDerivAt (sec4Phi p q s₁ s₂)
      ((p - q) * s₁ - q * (p - 1) + p * (q - 1) * (s₁ / s₂) * Real.melasOmega q s₂ ^ q +
        p * q * (1 - s₁ / s₂) * (β + 1) ^ (q - 1)) β := by
  have hβ1 : 0 < β + 1 := by linarith
  have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id' β).add_const (1 : ℝ)
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ q) (1 * q * (β + 1) ^ (q - 1)) β :=
    hd_add1.rpow_const (Or.inl hβ1.ne')
  have hcomb : HasDerivAt (sec4Phi p q s₁ s₂) _ β :=
    HasDerivAt.add
      (HasDerivAt.sub
        (HasDerivAt.add
          (HasDerivAt.sub ((hd_add1.const_mul (p - q)).mul_const s₁)
            ((hd_pow.const_mul p).mul_const (s₁ / s₂)))
          ((((hasDerivAt_id' β).const_mul (p * (q - 1))).mul_const (s₁ / s₂)).mul_const
            (Real.melasOmega q s₂ ^ q)))
        ((hd_add1.const_mul (q * (p - 1))).sub_const (p * (q - 1))))
      (hd_pow.const_mul p)
  exact hcomb.congr_deriv (by ring)

private lemma monotoneOn_sec4Phi_of_le_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    MonotoneOn (sec4Phi p q s₁ s₂) (Ici 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hdiv_pos : 0 < s₁ / s₂ := div_pos hs₁ hs₂_pos
  have hdiv_le1 : s₁ / s₂ ≤ 1 := s1_div_s2_le_one hq hpq hs₁ hs₂_pos hrel hs₂
  have hom_pow_ge1 : 1 ≤ Real.melasOmega q s₂ ^ q :=
    Real.one_le_rpow (Real.one_le_melasOmega hq ⟨hs₂_pos.le, hs₂⟩) hq0.le
  have hclaim3_exp : 0 ≤ (p - q) * s₁ - p * (s₁ / s₂) + q := by
    have hc3 := secondApproach_claim3_le hq hpq hs₁ hs₂_pos hrel hs₂
    have hmul : 0 ≤ (p - q) * (s₁ - p / (p - q) * (s₁ / s₂) + q / (p - q)) :=
      mul_nonneg hpq0.le (by linarith [show -q / (p - q) + q / (p - q) = 0 by ring])
    have heq : (p - q) * (s₁ - p / (p - q) * (s₁ / s₂) + q / (p - q)) =
        (p - q) * s₁ - p * (s₁ / s₂) + q := by field_simp [hpq0.ne']
    linarith
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (f' := fun β ↦ (p - q) * s₁ - q * (p - 1) +
      p * (q - 1) * (s₁ / s₂) * Real.melasOmega q s₂ ^ q +
      p * q * (1 - s₁ / s₂) * (β + 1) ^ (q - 1))
    (fun β hβ ↦
      (hasDerivAt_sec4Phi p q s₁ s₂
        (by linarith [show 0 ≤ β from hβ])).continuousAt.continuousWithinAt)
    (fun β hβ ↦ by
      rw [interior_Ici] at hβ
      exact (hasDerivAt_sec4Phi p q s₁ s₂ (by linarith [show 0 < β from hβ])).hasDerivWithinAt)
    (fun β hβ ↦ ?_)
  rw [interior_Ici] at hβ
  have hβ0 : 0 < β := hβ
  have hβ1_ge1 : 1 ≤ (β + 1) ^ (q - 1) := Real.one_le_rpow (by linarith) hq1.le
  have h1_sub : 0 ≤ 1 - s₁ / s₂ := sub_nonneg.mpr hdiv_le1
  have hterm1 : p * q * (1 - s₁ / s₂) ≤ p * q * (1 - s₁ / s₂) * (β + 1) ^ (q - 1) :=
    le_mul_of_one_le_right (by positivity) hβ1_ge1
  have hterm2 : p * (q - 1) * (s₁ / s₂) ≤ p * (q - 1) * (s₁ / s₂) * Real.melasOmega q s₂ ^ q :=
    le_mul_of_one_le_right (by positivity) hom_pow_ge1
  nlinarith

private lemma one_sub_le_secondApproachT1 {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : 0 ≤ β) :
    1 - p * (β + 1) ^ q / sec4G p q β ≤ secondApproachT1 p q s₁ s₂ β := by
  have hG : 0 < sec4G p q β := sec4G_pos hq hpq hβ
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hphi0 : 0 ≤ sec4Phi p q s₁ s₂ 0 := by
    rw [sec4Phi_zero hpq]
    have hc3 := secondApproach_claim3_le hq hpq hs₁ hs₂_pos hrel hs₂
    exact mul_nonneg hpq0.le (by linarith [show -q / (p - q) + q / (p - q) = 0 by ring])
  have hphi : 0 ≤ sec4Phi p q s₁ s₂ β :=
    hphi0.trans (monotoneOn_sec4Phi_of_le_one hq hpq hs₁ hs₂_pos hrel hs₂
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ) hβ)
  rw [sec4Phi_eq p q s₁ s₂ β hG.ne'] at hphi
  linarith [nonneg_of_mul_nonneg_right hphi hG]

private lemma one_sub_lt_secondApproachT1 {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : 0 ≤ β) :
    1 - p * (β + 1) ^ q / sec4G p q β < secondApproachT1 p q s₁ s₂ β := by
  have hG : 0 < sec4G p q β := sec4G_pos hq hpq hβ
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hphi0 : 0 < sec4Phi p q s₁ s₂ 0 := by
    rw [sec4Phi_zero hpq]
    have hc3 := secondApproach_claim3 hq hpq hs₁ hs₂_pos hrel hs₂
    exact mul_pos hpq0 (by linarith [show -q / (p - q) + q / (p - q) = 0 by ring])
  have hphi : 0 < sec4Phi p q s₁ s₂ β :=
    hphi0.trans_le (monotoneOn_sec4Phi_of_le_one hq hpq hs₁ hs₂_pos hrel hs₂.le
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ) hβ)
  rw [sec4Phi_eq p q s₁ s₂ β hG.ne'] at hphi
  linarith [pos_of_mul_pos_right hphi hG.le]

/-- Inequality `(4.16)` (`\label{eq:3p16}`): for `1 < q < p`,
`((p - q) / p) * (p / (p - 1)) ^ q < 1`. -/
theorem secondApproach_conj_coeff_lt_one {p q : ℝ} (hq : 1 < q) (hpq : q < p) :
    ((p - q) / p) * (p / (p - 1)) ^ q < 1 := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1p_pos : 0 < 1 / p := div_pos one_pos hp0
  have h1p_lt1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  let f : ℝ → ℝ := fun u ↦ (1 - u) ^ q - (1 - q * u)
  have hf_deriv : ∀ u, 0 < 1 - u → HasDerivAt f (q * (1 - (1 - u) ^ (q - 1))) u := by
    intro u h1u
    have hd1 := ((hasDerivAt_id' u).const_sub (1 : ℝ)).rpow_const (p := q) (Or.inl h1u.ne')
    have hd2 := ((hasDerivAt_id' u).const_mul q).const_sub (1 : ℝ)
    exact (HasDerivAt.sub hd1 hd2).congr_deriv (by ring)
  have hf_mono : StrictMonoOn f (Icc 0 (1 / p)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / p))
      (fun u hu ↦ (hf_deriv u (by linarith [hu.2])).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu; exact (hf_deriv u (by linarith [hu.2])).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact mul_pos (zero_lt_one.trans hq) (sub_pos.mpr
          (Real.rpow_lt_one (by linarith [hu.2]) (by linarith [hu.1]) (sub_pos.mpr hq))))
  have hf_pos : f 0 < f (1 / p) := hf_mono ⟨le_rfl, h1p_pos.le⟩ ⟨h1p_pos.le, le_rfl⟩ h1p_pos
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hf_pos
  have hbern : (p - q) / p < ((p - 1) / p) ^ q := by
    dsimp only [f] at hf_pos
    rw [show 1 - 1 / p = (p - 1) / p by field_simp [hp0.ne'],
      show 1 - q * (1 / p) = (p - q) / p by field_simp [hp0.ne']] at hf_pos
    linarith
  have hinv_pow : ((p - 1) / p) ^ q * (p / (p - 1)) ^ q = 1 := by
    rw [← Real.mul_rpow (div_nonneg hp1.le hp0.le) (div_nonneg hp0.le hp1.le),
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.one_rpow]
  calc
    ((p - q) / p) * (p / (p - 1)) ^ q < ((p - 1) / p) ^ q * (p / (p - 1)) ^ q :=
      mul_lt_mul_of_pos_right hbern (Real.rpow_pos_of_pos (div_pos hp0 hp1) q)
    _ = 1 := hinv_pow

private lemma coeff_p_sub_q_lt_one {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Ioc 0 (1 / (p - 1))) :
    (p - q) * (β + 1) ^ q / sec4G p q β < 1 := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1.le
  rw [div_lt_one hG_pos]
  let K : ℝ → ℝ := fun x ↦ sec4G p q x / (p * (x + 1) ^ q)
  have hK_deriv : ∀ x, 0 < x + 1 →
      HasDerivAt K (q * (q - 1) * (p - (p - 1) * (x + 1)) / (p * (x + 1) ^ (q + 1))) x := by
    intro x hx1
    have hden_ne : p * (x + 1) ^ q ≠ 0 := (mul_pos hp0 (Real.rpow_pos_of_pos hx1 q)).ne'
    have hd_add1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id' x).add_const (1 : ℝ)
    have hd_num : HasDerivAt (sec4G p q) (q * (p - 1) * 1) x :=
      (hd_add1.const_mul (q * (p - 1))).sub_const (p * (q - 1))
    have hd_den : HasDerivAt (fun y : ℝ ↦ p * (y + 1) ^ q) (p * (1 * q * (x + 1) ^ (q - 1))) x :=
      (hd_add1.rpow_const (Or.inl hx1.ne')).const_mul p
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    have hpow_q1 : (x + 1) ^ q = (x + 1) ^ (q - 1) * (x + 1) := by
      rw [← Real.rpow_add_one hx1.ne']; ring_nf
    have hpow_2q : ((x + 1) ^ q) ^ 2 = (x + 1) ^ (q - 1) * (x + 1) ^ (q + 1) := by
      rw [sq, ← Real.rpow_add hx1, ← Real.rpow_add hx1]; ring_nf
    have hpow_qm1_ne : (x + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
    have hpow_qp1_ne : (x + 1) ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
    unfold sec4G; rw [mul_pow, hpow_2q]; nth_rw 1 [hpow_q1]
    field_simp [hp0.ne', hpow_qm1_ne, hpow_qp1_ne]; ring
  have hK_mono : StrictMonoOn K (Icc 0 (1 / (p - 1))) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / (p - 1)))
      (fun x hx ↦ (hK_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hK_deriv x (by linarith [hx.1])).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx1 : 0 < x + 1 := by linarith [hx.1]
        have hlt_p : 0 < p - (p - 1) * (x + 1) := by
          have := (lt_div_iff₀ hp1).mp hx.2; linarith
        have hq0 : 0 < q := zero_lt_one.trans hq
        exact div_pos (by positivity) (mul_pos hp0 (Real.rpow_pos_of_pos hx1 _)))
  have h0_lt : K 0 < K β := hK_mono ⟨le_rfl, div_nonneg zero_le_one hp1.le⟩ ⟨hβ.1.le, hβ.2⟩ hβ.1
  have hK0 : K 0 = (p - q) / p := by
    dsimp only [K]; rw [sec4G_zero, zero_add, Real.one_rpow, mul_one]
  rw [hK0] at h0_lt
  have hpow_pos : 0 < p * (β + 1) ^ q := mul_pos hp0 (Real.rpow_pos_of_pos (by linarith [hβ.1]) q)
  have hmul := (lt_div_iff₀ hpow_pos).mp h0_lt
  have hsimp : (p - q) / p * (p * (β + 1) ^ q) = (p - q) * (β + 1) ^ q := by field_simp [hp0.ne']
  linarith

private lemma coeff_p_sub_q_le_one {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    (p - q) * (β + 1) ^ q / sec4G p q β ≤ 1 := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hpos
  · rw [sec4G_zero, zero_add, Real.one_rpow, mul_one, div_self (sub_pos.mpr hpq).ne']
  · exact (coeff_p_sub_q_lt_one hq hpq ⟨hpos, hβ.2⟩).le

private noncomputable def sec4LHS (p q β t : ℝ) : ℝ :=
  t ^ p - (p * (β + 1) ^ q / sec4G p q β) * t ^ (p - q)

private lemma hasDerivAt_sec4LHS (p q β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sec4LHS p q β)
      (p * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / sec4G p q β)) t := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ (p * (β + 1) ^ q / sec4G p q β) * y ^ (p - q))
      ((p * (β + 1) ^ q / sec4G p q β) * ((p - q) * t ^ (p - q - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _
  have hcomb : HasDerivAt (sec4LHS p q β) _ t := HasDerivAt.sub hd1 hd2
  refine hcomb.congr_deriv ?_
  rw [show t ^ (p - 1) = t ^ (p - q - 1) * t ^ q by rw [← Real.rpow_add ht]; ring_nf]
  ring

private lemma strictMonoOn_sec4LHS {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    StrictMonoOn (sec4LHS p q β) (Ici 1) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hcoeff := coeff_p_sub_q_le_one hq hpq hβ
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun t ht ↦
      (hasDerivAt_sec4LHS p q β (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hasDerivAt_sec4LHS p q β (zero_lt_one.trans ht)).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ici] at ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have htq_gt1 : 1 < t ^ q := Real.one_lt_rpow ht1 hq0
  have hpow_pos : 0 < t ^ (p - q - 1) := Real.rpow_pos_of_pos ht0 _
  have hdiff_pos : 0 < t ^ q - (p - q) * (β + 1) ^ q / sec4G p q β := by linarith
  positivity

/-- Existence and uniqueness of the root `t(β) ≥ 1` of equation `(4.4)` (`\label{eq:3p4}`):
for `1 < q < p`, `0 < s₁`, `0 < s₂ ≤ 1`, `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`, and
`β ∈ [0, 1 / (p - 1)]`, there exists a unique `t ≥ 1` satisfying
`t ^ p - (p * (β + 1) ^ q / G) * t ^ (p - q) = secondApproachT1 p q s₁ s₂ β`. -/
theorem existsUnique_secondApproachRoot {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    ∃! t : ℝ, 1 ≤ t ∧
      t ^ p - (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) * t ^ (p - q) =
        secondApproachT1 p q s₁ s₂ β := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1
  let c : ℝ := p * (β + 1) ^ q / sec4G p q β
  have hc_pos : 0 < c := div_pos (mul_pos hp0 (Real.rpow_pos_of_pos (by linarith [hβ.1]) q)) hG_pos
  have hlow : sec4LHS p q β 1 ≤ secondApproachT1 p q s₁ s₂ β := by
    simpa [sec4LHS] using one_sub_le_secondApproachT1 hq hpq hs₁ hs₂_pos hrel hs₂ hβ.1
  let M : ℝ := c + |secondApproachT1 p q s₁ s₂ β| + 1
  let T : ℝ := M ^ (1 / q) + 1
  have hM_pos : 0 < M := by linarith [abs_nonneg (secondApproachT1 p q s₁ s₂ β)]
  have hT_ge1 : 1 ≤ T := by linarith [Real.rpow_nonneg hM_pos.le (1 / q)]
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hTq_ge_M : M ≤ T ^ q := by
    calc
      M = (M ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      _ ≤ T ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) (by dsimp [T]; linarith) hq0.le
  have hTq_sub_c : |secondApproachT1 p q s₁ s₂ β| + 1 ≤ T ^ q - c := by
    dsimp only [M] at hTq_ge_M; linarith
  have hhigh : secondApproachT1 p q s₁ s₂ β ≤ sec4LHS p q β T := by
    have hfactor : sec4LHS p q β T = T ^ (p - q) * (T ^ q - c) := by
      dsimp only [sec4LHS, c]
      rw [show T ^ p = T ^ (p - q) * T ^ q by rw [← Real.rpow_add hT_pos]; ring_nf]
      ring
    have hprod_ge : T ^ q - c ≤ T ^ (p - q) * (T ^ q - c) :=
      le_mul_of_one_le_left (by linarith [abs_nonneg (secondApproachT1 p q s₁ s₂ β)])
        (Real.one_le_rpow hT_ge1 (sub_pos.mpr hpq).le)
    linarith [le_abs_self (secondApproachT1 p q s₁ s₂ β)]
  have hcont : ContinuousOn (sec4LHS p q β) (Icc 1 T) := fun t ht ↦
    (hasDerivAt_sec4LHS p q β (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hT_ge1 hcont ⟨hlow, hhigh⟩
  refine ⟨t, ⟨ht_mem.1, ht_eq⟩, fun w ⟨hw_ge1, hw_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_sec4LHS hq hpq hβ).injOn hw_ge1 ht_mem.1 (hw_eq.trans ht_eq.symm)

/-- The implicit root curve `t(β) ≥ 1` solving equation `(4.4)` (`\label{eq:3p4}`):
`t ^ p - (p * (β + 1) ^ q / G(β)) * t ^ (p - q) = secondApproachT1 p q s₁ s₂ β` for
`1 < q < p`, `0 < s₁`, `0 < s₂ ≤ 1`, `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`, and `β ∈ [0, 1 / (p - 1)]`
(totalized to `0` outside this domain). -/
noncomputable def secondApproachRoot (p q s₁ s₂ β : ℝ) : ℝ :=
  if hdom : 1 < q ∧ q < p ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₂ ≤ 1 ∧
      β ∈ Icc (0 : ℝ) (1 / (p - 1)) then
    Classical.choose
      (existsUnique_secondApproachRoot hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1
        hdom.2.2.2.2.1 hdom.2.2.2.2.2.1 hdom.2.2.2.2.2.2).exists
  else 0

/-- Definitional expansion of `secondApproachRoot`. -/
theorem secondApproachRoot_def (p q s₁ s₂ β : ℝ) :
    secondApproachRoot p q s₁ s₂ β =
      if hdom : 1 < q ∧ q < p ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₂ ≤ 1 ∧
          β ∈ Icc (0 : ℝ) (1 / (p - 1)) then
        Classical.choose
          (existsUnique_secondApproachRoot hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1
            hdom.2.2.2.2.1 hdom.2.2.2.2.2.1 hdom.2.2.2.2.2.2).exists
      else 0 := rfl

/-- Lower bound `1 ≤ secondApproachRoot p q s₁ s₂ β` across the admissible domain. -/
theorem secondApproachRoot_ge_one {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    1 ≤ secondApproachRoot p q s₁ s₂ β := by
  have hdom : 1 < q ∧ q < p ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₂ ≤ 1 ∧
      β ∈ Icc (0 : ℝ) (1 / (p - 1)) := ⟨hq, hpq, hs₁, hs₂_pos, hrel, hs₂, hβ⟩
  simp only [secondApproachRoot_def, hdom]
  exact (Classical.choose_spec
    (existsUnique_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂ hβ).exists).1

/-- Defining equation `(4.4)` (`\label{eq:3p4}`) satisfied by `secondApproachRoot`. -/
theorem secondApproachRoot_spec {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    secondApproachRoot p q s₁ s₂ β ^ p -
        (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
          secondApproachRoot p q s₁ s₂ β ^ (p - q) =
      secondApproachT1 p q s₁ s₂ β := by
  have hdom : 1 < q ∧ q < p ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₂ ≤ 1 ∧
      β ∈ Icc (0 : ℝ) (1 / (p - 1)) := ⟨hq, hpq, hs₁, hs₂_pos, hrel, hs₂, hβ⟩
  simp only [secondApproachRoot_def, hdom]
  exact (Classical.choose_spec
    (existsUnique_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂ hβ).exists).2

/-- Uniqueness characterization of `secondApproachRoot` among `t ≥ 1`. -/
theorem eq_secondApproachRoot_iff {p q s₁ s₂ β t : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) (ht : 1 ≤ t) :
    t = secondApproachRoot p q s₁ s₂ β ↔
      t ^ p - (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) * t ^ (p - q) =
        secondApproachT1 p q s₁ s₂ β := by
  constructor
  · rintro rfl; exact secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hβ
  · intro heq
    exact (existsUnique_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂ hβ).unique ⟨ht, heq⟩
      ⟨secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ,
        secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hβ⟩

/-- Equation `(4.14)` (`\label{eq:3p14}`) at `β = 0`:
`t(0) ^ p - (p / (p - q)) * t(0) ^ (p - q) = s₁ - (p / (p - q)) * (s₁ / s₂)`. -/
theorem secondApproachRoot_zero_spec {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    secondApproachRoot p q s₁ s₂ 0 ^ p -
        (p / (p - q)) * secondApproachRoot p q s₁ s₂ 0 ^ (p - q) =
      s₁ - (p / (p - q)) * (s₁ / s₂) := by
  have hp : 1 < p := hq.trans hpq
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  have hspec := secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ h0
  rw [secondApproachT1_zero hpq, zero_add, Real.one_rpow, mul_one] at hspec
  rwa [show q * (p - 1) * 1 - p * (q - 1) = p - q by ring] at hspec

/-- Strict lower bound `1 < secondApproachRoot p q s₁ s₂ β` whenever `s₂ < 1`. -/
theorem secondApproachRoot_gt_one {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    1 < secondApproachRoot p q s₁ s₂ β := by
  have hge1 := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂.le hβ
  have hlt_T1 := one_sub_lt_secondApproachT1 hq hpq hs₁ hs₂_pos hrel hs₂ hβ.1
  have hspec := secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂.le hβ
  by_contra hle
  have heq1 : secondApproachRoot p q s₁ s₂ β = 1 := le_antisymm (not_lt.mp hle) hge1
  rw [heq1, Real.one_rpow, Real.one_rpow, mul_one] at hspec
  exact hlt_T1.ne hspec

/-- Boundary sharpness at `(s₁, s₂) = (1, 1)` (constant-profile edge case for `\label{thm:3p1}`):
for every `1 < q < p` and `β ∈ [0, 1 / (p - 1)]`, `secondApproachRoot p q 1 1 β = 1`. -/
theorem secondApproachRoot_one_one_eq_one {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    secondApproachRoot p q 1 1 β = 1 := by
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1
  symm
  refine (eq_secondApproachRoot_iff hq hpq zero_lt_one zero_lt_one
    (by simp) le_rfl hβ le_rfl).mpr ?_
  rw [secondApproachT1_eq_claim1 hG_pos.ne' one_ne_zero, Real.melasAlpha_one hq]
  simp

/-! ### Auxiliary Function `ϑ(β)` and Claim 2 (`\label{eq:3p10}`) -/

/-- The auxiliary function `ϑ(β) = (p - 1) * (β + 1) ^ q - p * (β + 1) ^ (q - 1)` from `(4.5)`
(`\label{eq:3p5}`). -/
noncomputable def secondApproachTheta (p q β : ℝ) : ℝ :=
  (p - 1) * (β + 1) ^ q - p * (β + 1) ^ (q - 1)

/-- Definitional expansion of `secondApproachTheta`. -/
theorem secondApproachTheta_def (p q β : ℝ) :
    secondApproachTheta p q β = (p - 1) * (β + 1) ^ q - p * (β + 1) ^ (q - 1) := rfl

/-- Evaluation of `secondApproachTheta` at `β = 0`: `ϑ(0) = -1`. -/
@[simp, grind =]
theorem secondApproachTheta_zero (p q : ℝ) : secondApproachTheta p q 0 = -1 := by
  rw [secondApproachTheta_def]; simp

/-- Evaluation of `secondApproachTheta` at the right endpoint `β = 1 / (p - 1)`:
`ϑ(1 / (p - 1)) = 0` for `1 < p`. -/
theorem secondApproachTheta_conj {p : ℝ} (hp : 1 < p) (q : ℝ) :
    secondApproachTheta p q (1 / (p - 1)) = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpos : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
  rw [secondApproachTheta_def, show 1 / (p - 1) + 1 = p / (p - 1) by field_simp [hp1.ne']; ring]
  rw [show (p / (p - 1)) ^ q = (p / (p - 1)) ^ (q - 1) * (p / (p - 1)) by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf]
  field_simp [hp1.ne']; ring

private lemma mul_secondApproachTheta_eq {p q β : ℝ} (hβ : -1 < β) :
    q * secondApproachTheta p q β = (β + 1) ^ (q - 1) * (sec4G p q β - p) := by
  have hβ1 : 0 < β + 1 := by linarith
  rw [secondApproachTheta_def, show (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) by
    rw [← Real.rpow_add_one hβ1.ne']; ring_nf]
  unfold sec4G; ring

/-- Strict negativity `secondApproachTheta p q β < 0` for `-1 < β < 1 / (p - 1)` and `1 < q < p`. -/
theorem secondApproachTheta_neg {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ1 : -1 < β) (hβ2 : β < 1 / (p - 1)) :
    secondApproachTheta p q β < 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hprod_neg : q * secondApproachTheta p q β < 0 := by
    rw [mul_secondApproachTheta_eq hβ1]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith) _) (sec4G_sub_p_neg hq hpq hβ2)
  exact neg_of_mul_neg_right hprod_neg hq0.le

/-- Strict monotonicity of `secondApproachTheta p q` on `[0, 1 / (p - 1)]` for `1 < q < p`
(lines 435–440). -/
theorem strictMonoOn_secondApproachTheta {p q : ℝ} (hq : 1 < q) (hpq : q < p) :
    StrictMonoOn (secondApproachTheta p q) (Icc 0 (1 / (p - 1))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / (p - 1)))
    (f' := fun β ↦ (β + 1) ^ (q - 2) * sec4G p q β) ?_ ?_ ?_
  · intro β hβ
    have hβ1 : 0 < β + 1 := by linarith [hβ.1]
    have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id' β).add_const 1
    have hd_sub := HasDerivAt.sub
      ((hd_add1.rpow_const (p := q) (Or.inl hβ1.ne')).const_mul (p - 1))
      ((hd_add1.rpow_const (p := q - 1) (Or.inl hβ1.ne')).const_mul p)
    exact hd_sub.continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Icc] at hβ
    have hβ1 : 0 < β + 1 := by linarith [hβ.1]
    have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id' β).add_const 1
    have hcomb : HasDerivAt (secondApproachTheta p q) _ β :=
      HasDerivAt.sub ((hd_add1.rpow_const (p := q) (Or.inl hβ1.ne')).const_mul (p - 1))
        ((hd_add1.rpow_const (p := q - 1) (Or.inl hβ1.ne')).const_mul p)
    refine (hcomb.congr_deriv ?_).hasDerivWithinAt
    rw [show q - 1 - 1 = q - 2 by ring,
      show (β + 1) ^ (q - 1) = (β + 1) ^ (q - 2) * (β + 1) by
        rw [← Real.rpow_add_one hβ1.ne']; ring_nf]
    unfold sec4G; ring
  · intro β hβ
    rw [interior_Icc] at hβ
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hβ.1]) _) (sec4G_pos hq hpq hβ.1.le)

/-- Claim 2 (`\label{eq:3p10}`, lines 489–509): for `1 < q < p` and `β ∈ [0, 1 / (p - 1))`,
both expressions in `(4.10)` equal `-Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β)`. -/
theorem secondApproach_claim2 {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Ico 0 (1 / (p - 1))) :
    ((q - 1) * β - (p - q) * (β + 1) / (q * (p - 1) * (β + 1) - p * (q - 1) - p)) /
        (q * (p - 1) * (β + 1) - p * (q - 1)) =
      -Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β) ∧
    ((q - 1) * β - ((p - q) / q) * ((β + 1) ^ q / secondApproachTheta p q β)) /
        (q * (p - 1) * (β + 1) - p * (q - 1)) =
      -Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hβ1 : 0 < β + 1 := by linarith [hβ.1]
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1
  have hGp_neg : sec4G p q β - p < 0 := sec4G_sub_p_neg hq hpq hβ.2
  have hth_neg := secondApproachTheta_neg hq hpq (by linarith [hβ.1]) hβ.2
  have hpow_q : (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) := by
    rw [← Real.rpow_add_one hβ1.ne']; ring_nf
  have hpow_ne : (β + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 _).ne'
  have hth_fact := mul_secondApproachTheta_eq (p := p) (q := q) (β := β) (by linarith [hβ.1])
  have hsecond :
      ((q - 1) * β - ((p - q) / q) * ((β + 1) ^ q / secondApproachTheta p q β)) /
          sec4G p q β =
        -Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β) := by
    rw [div_eq_div_iff hG_pos.ne' (mul_ne_zero hq0.ne' hth_neg.ne)]
    rw [show ((q - 1) * β - ((p - q) / q) * ((β + 1) ^ q / secondApproachTheta p q β)) *
        (q * secondApproachTheta p q β) =
      q * (q - 1) * β * secondApproachTheta p q β - (p - q) * (β + 1) ^ q by
        field_simp [hq0.ne', hth_neg.ne]]
    rw [Real.melasFunc_def, secondApproachTheta_def, hpow_q]
    unfold sec4G; ring
  have hfirst_eq_second :
      ((q - 1) * β - (p - q) * (β + 1) / (sec4G p q β - p)) / sec4G p q β =
        ((q - 1) * β - ((p - q) / q) * ((β + 1) ^ q / secondApproachTheta p q β)) /
          sec4G p q β := by
    congr 2; rw [hpow_q]
    rw [show secondApproachTheta p q β = (β + 1) ^ (q - 1) * (sec4G p q β - p) / q by
      field_simp [hq0.ne']; linarith [hth_fact]]
    field_simp [hq0.ne', hpow_ne, hGp_neg.ne]
  exact ⟨hfirst_eq_second.trans hsecond, hsecond⟩

/-! ### Implicit Differentiation of `t(β)` (`\label{eq:3p5}`–`\label{eq:3p17}`) -/

/-- Derivative formulas `i)`, `ii)`, and `iii)` on lines 403–417 with respect to `β`:
for `-1 < β` and `G = q * (p - 1) * (β + 1) - p * (q - 1) ≠ 0`,
`((β + 1) / G)' = -p * (q - 1) / G ^ 2`, `(β / G)' = (p - q) / G ^ 2`, and
`((β + 1) ^ q / G)' = q * (q - 1) * secondApproachTheta p q β / G ^ 2`. -/
theorem hasDerivAt_secondApproach_quotients {p q β : ℝ} (hβ : -1 < β)
    (hG : q * (p - 1) * (β + 1) - p * (q - 1) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x + 1) / (q * (p - 1) * (x + 1) - p * (q - 1)))
        (-p * (q - 1) / (q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2) β ∧
      HasDerivAt (fun x : ℝ ↦ x / (q * (p - 1) * (x + 1) - p * (q - 1)))
        ((p - q) / (q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2) β ∧
      HasDerivAt (fun x : ℝ ↦ (x + 1) ^ q / (q * (p - 1) * (x + 1) - p * (q - 1)))
        (q * (q - 1) * secondApproachTheta p q β /
          (q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2) β := by
  have hβ1 : 0 < β + 1 := by linarith
  have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id' β).add_const (1 : ℝ)
  have hd_G : HasDerivAt (fun x : ℝ ↦ q * (p - 1) * (x + 1) - p * (q - 1))
      (q * (p - 1) * 1) β :=
    (hd_add1.const_mul (q * (p - 1))).sub_const (p * (q - 1))
  refine ⟨(hd_add1.div hd_G hG).congr_deriv (by congr 1; ring),
    ((hasDerivAt_id' β).div hd_G hG).congr_deriv (by congr 1; ring), ?_⟩
  refine ((hd_add1.rpow_const (p := q) (Or.inl hβ1.ne')).div hd_G hG).congr_deriv ?_
  rw [secondApproachTheta_def, show (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) by
    rw [← Real.rpow_add_one hβ1.ne']; ring_nf]
  congr 1; ring

/-- The derivative slope function `t'(β)` solving equation `(4.15)` (`\label{eq:3p15}`) across
`[0, 1 / (p - 1)]`. -/
noncomputable def secondApproachRootSlope (p q s₁ s₂ β : ℝ) : ℝ :=
  let t := secondApproachRoot p q s₁ s₂ β
  let G := q * (p - 1) * (β + 1) - p * (q - 1)
  ((q - 1) * (q * (t ^ (p - q) - s₁ / s₂) * secondApproachTheta p q β +
      (p - q) * s₁ * Real.melasAlpha q s₂)) /
    (G ^ 2 * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / G))

/-- Definitional expansion of `secondApproachRootSlope`. -/
theorem secondApproachRootSlope_def (p q s₁ s₂ β : ℝ) :
    secondApproachRootSlope p q s₁ s₂ β =
      let t := secondApproachRoot p q s₁ s₂ β
      let G := q * (p - 1) * (β + 1) - p * (q - 1)
      ((q - 1) * (q * (t ^ (p - q) - s₁ / s₂) * secondApproachTheta p q β +
          (p - q) * s₁ * Real.melasAlpha q s₂)) /
        (G ^ 2 * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / G)) := rfl

private lemma hasDerivAt_sec4_coeff (p q : ℝ) {β : ℝ} (hβ : -1 < β) (hG : sec4G p q β ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ p * (x + 1) ^ q / sec4G p q x)
      (p * q * (q - 1) * secondApproachTheta p q β / sec4G p q β ^ 2) β := by
  have hd := (hasDerivAt_secondApproach_quotients (p := p) (q := q) hβ hG).2.2.const_mul p
  have hfn : (fun x : ℝ ↦ p * ((x + 1) ^ q / (q * (p - 1) * (x + 1) - p * (q - 1)))) =
      fun x ↦ p * (x + 1) ^ q / sec4G p q x := by
    ext x; unfold sec4G; ring
  rw [hfn] at hd
  exact hd.congr_deriv (by unfold sec4G; ring)

private lemma hasDerivAt_secondApproachT1 (p q s₁ s₂ : ℝ) {β : ℝ} (hβ : -1 < β)
    (hG : sec4G p q β ≠ 0) (hs₂ : s₂ ≠ 0) :
    HasDerivAt (secondApproachT1 p q s₁ s₂)
      ((p * (q - 1) * (p - q) * s₁ * Real.melasAlpha q s₂ -
          p * q * (q - 1) * (s₁ / s₂) * secondApproachTheta p q β) /
        sec4G p q β ^ 2) β := by
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_secondApproach_quotients (p := p) (q := q) hβ hG
  have hfn : secondApproachT1 p q s₁ s₂ = fun x ↦
      (p - q) * s₁ * ((x + 1) / (q * (p - 1) * (x + 1) - p * (q - 1))) -
        p * (s₁ / s₂) * ((x + 1) ^ q / (q * (p - 1) * (x + 1) - p * (q - 1))) +
        p * (q - 1) * (s₁ / s₂) * Real.melasOmega q s₂ ^ q *
          (x / (q * (p - 1) * (x + 1) - p * (q - 1))) := by
    ext x; rw [secondApproachT1_def]; ring
  rw [hfn]
  have hcomb := HasDerivAt.add
    (HasDerivAt.sub (hd1.const_mul ((p - q) * s₁)) (hd3.const_mul (p * (s₁ / s₂))))
    (hd2.const_mul (p * (q - 1) * (s₁ / s₂) * Real.melasOmega q s₂ ^ q))
  refine hcomb.congr_deriv ?_
  rw [Real.melasAlpha_def]
  change _ = (p * (q - 1) * (p - q) * s₁ * (Real.melasOmega q s₂ ^ q / s₂ - 1) -
      p * q * (q - 1) * (s₁ / s₂) * secondApproachTheta p q β) /
    (q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2
  set G := q * (p - 1) * (β + 1) - p * (q - 1)
  have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hG
  field_simp [hG2, hs₂]; ring

/-- Continuity of `secondApproachRoot p q s₁ s₂` on `[0, 1 / (p - 1)]` across the entire
admissible domain `s₂ ≤ 1`. -/
theorem continuousOn_secondApproachRoot {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    ContinuousOn (secondApproachRoot p q s₁ s₂) (Icc 0 (1 / (p - 1))) := by
  intro β₀ hβ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set t₀ := secondApproachRoot p q s₁ s₂ β₀
  have ht₀_ge1 : 1 ≤ t₀ := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀
  have hup_lt : sec4LHS p q β₀ t₀ < sec4LHS p q β₀ (t₀ + ε / 2) :=
    strictMonoOn_sec4LHS hq hpq hβ₀ ht₀_ge1 (show 1 ≤ t₀ + ε / 2 by linarith) (by linarith)
  have hc_cont : ContinuousWithinAt (fun x ↦ p * (x + 1) ^ q / sec4G p q x)
      (Icc 0 (1 / (p - 1))) β₀ :=
    (hasDerivAt_sec4_coeff p q (by linarith [hβ₀.1])
      (sec4G_pos hq hpq hβ₀.1).ne').continuousAt.continuousWithinAt
  have hT1_cont : ContinuousWithinAt (secondApproachT1 p q s₁ s₂)
      (Icc 0 (1 / (p - 1))) β₀ :=
    (hasDerivAt_secondApproachT1 p q s₁ s₂ (by linarith [hβ₀.1])
      (sec4G_pos hq hpq hβ₀.1).ne' hs₂_pos.ne').continuousAt.continuousWithinAt
  have hL_up_cont : ContinuousWithinAt (fun x ↦ sec4LHS p q x (t₀ + ε / 2))
      (Icc 0 (1 / (p - 1))) β₀ :=
    continuousWithinAt_const.sub (hc_cont.mul continuousWithinAt_const)
  have hspec₀ : sec4LHS p q β₀ t₀ = secondApproachT1 p q s₁ s₂ β₀ :=
    secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀
  have hgap_up : 0 < sec4LHS p q β₀ (t₀ + ε / 2) - secondApproachT1 p q s₁ s₂ β₀ := by linarith
  have hev_up : ∀ᶠ x in 𝓝[Icc 0 (1 / (p - 1))] β₀,
      secondApproachT1 p q s₁ s₂ x < sec4LHS p q x (t₀ + ε / 2) := by
    have hdiff := (hL_up_cont.sub hT1_cont).eventually (Ioi_mem_nhds hgap_up)
    exact hdiff.mono fun x hx ↦ sub_pos.mp hx
  have hev_lo : ∀ᶠ x in 𝓝[Icc 0 (1 / (p - 1))] β₀,
      t₀ - ε / 2 < secondApproachRoot p q s₁ s₂ x := by
    rcases lt_or_ge (t₀ - ε / 2) 1 with hlt1 | hge1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      linarith [secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hx]
    · have hlo_lt : sec4LHS p q β₀ (t₀ - ε / 2) < secondApproachT1 p q s₁ s₂ β₀ := by
        rw [← hspec₀]
        exact strictMonoOn_sec4LHS hq hpq hβ₀ hge1 ht₀_ge1 (by linarith)
      have hL_lo_cont : ContinuousWithinAt (fun x ↦ sec4LHS p q x (t₀ - ε / 2))
          (Icc 0 (1 / (p - 1))) β₀ :=
        continuousWithinAt_const.sub (hc_cont.mul continuousWithinAt_const)
      have hdiff := (hT1_cont.sub hL_lo_cont).eventually (Ioi_mem_nhds (sub_pos.mpr hlo_lt))
      filter_upwards [self_mem_nhdsWithin, hdiff] with x hx hsub
      have hLx_lt :
          sec4LHS p q x (t₀ - ε / 2) < sec4LHS p q x (secondApproachRoot p q s₁ s₂ x) := by
        have hspec_x : sec4LHS p q x (secondApproachRoot p q s₁ s₂ x) =
            secondApproachT1 p q s₁ s₂ x :=
          secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hx
        rw [hspec_x]; exact sub_pos.mp hsub
      exact ((strictMonoOn_sec4LHS hq hpq hx).lt_iff_lt hge1
        (secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hx)).mp hLx_lt
  have hev_both : ∀ᶠ x in 𝓝[Icc 0 (1 / (p - 1))] β₀,
      t₀ - ε / 2 < secondApproachRoot p q s₁ s₂ x ∧
        secondApproachRoot p q s₁ s₂ x < t₀ + ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, hev_lo, hev_up] with x hx hlo hup
    refine ⟨hlo, ?_⟩
    have hspec_x : sec4LHS p q x (secondApproachRoot p q s₁ s₂ x) =
        secondApproachT1 p q s₁ s₂ x :=
      secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hx
    rw [← hspec_x] at hup
    exact ((strictMonoOn_sec4LHS hq hpq hx).lt_iff_lt
      (secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hx)
      (show 1 ≤ t₀ + ε / 2 by linarith)).mp hup
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev_both
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hδ_ball ⟨hdist, hx⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the implicit-derivative factor
`t(β) ^ q - (p - q) * (β + 1) ^ q / G(β)` on `[0, 1 / (p - 1)]` when `s₂ < 1`
(combining `t(β) > 1` with `(4.16)` `\label{eq:3p16}` and line 614). -/
theorem secondApproachRoot_denom_pos {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    0 < secondApproachRoot p q s₁ s₂ β ^ q -
      (p - q) * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1)) := by
  have htq_gt1 : 1 < secondApproachRoot p q s₁ s₂ β ^ q :=
    Real.one_lt_rpow (secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ)
      (zero_lt_one.trans hq)
  have hle1 : (p - q) * (β + 1) ^ q / sec4G p q β ≤ 1 := coeff_p_sub_q_le_one hq hpq hβ
  unfold sec4G at hle1; linarith

/-- Interior differentiability of `secondApproachRoot p q s₁ s₂` on `(0, 1 / (p - 1))` (`(4.5)`
/ `(4.15)`, `\label{eq:3p5}`, `\label{eq:3p15}`) for all `s₂ ≤ 1`. -/
theorem hasDerivAt_secondApproachRoot {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1)
    (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    HasDerivAt (secondApproachRoot p q s₁ s₂) (secondApproachRootSlope p q s₁ s₂ β) β := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ_Icc : β ∈ Icc 0 (1 / (p - 1)) := Ioo_subset_Icc_self hβ
  set t := secondApproachRoot p q s₁ s₂ β with ht_def
  have ht_ge1 : 1 ≤ t := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ_Icc
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1.le
  have hcoeff_lt1 := coeff_p_sub_q_lt_one hq hpq ⟨hβ.1, hβ.2.le⟩
  have htq_ge1 : 1 ≤ t ^ q := Real.one_le_rpow ht_ge1 (zero_lt_one.trans hq).le
  have hfac_pos : 0 < t ^ q - (p - q) * (β + 1) ^ q / sec4G p q β := by linarith
  let L' : ℝ := p * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / sec4G p q β)
  have hL'_pos : 0 < L' := mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos ht_pos _)) hfac_pos
  have hcont_at : ContinuousAt (secondApproachRoot p q s₁ s₂) β :=
    (continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂).continuousAt
      (Icc_mem_nhds hβ.1 hβ.2)
  let Q : ℝ → ℝ := Function.update (slope (sec4LHS p q β) t) t L'
  have hQ_cont : ContinuousAt Q t :=
    continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sec4LHS p q β ht_pos))
  have hQ_lim : Tendsto (fun x ↦ Q (secondApproachRoot p q s₁ s₂ x)) (𝓝[≠] β) (𝓝 L') := by
    have hQt : Q t = L' := by simp [Q]
    rw [← hQt]
    exact (hQ_cont.tendsto.comp (ht_def ▸ hcont_at.tendsto)).mono_left nhdsWithin_le_nhds
  let c : ℝ → ℝ := fun x ↦ p * (x + 1) ^ q / sec4G p q x
  let c' : ℝ := p * q * (q - 1) * secondApproachTheta p q β / sec4G p q β ^ 2
  let T1' : ℝ := (p * (q - 1) * (p - q) * s₁ * Real.melasAlpha q s₂ -
      p * q * (q - 1) * (s₁ / s₂) * secondApproachTheta p q β) / sec4G p q β ^ 2
  have hc_slope : Tendsto (slope c β) (𝓝[≠] β) (𝓝 c') :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sec4_coeff p q (by linarith [hβ.1]) hG_pos.ne')
  have hT1_slope : Tendsto (slope (secondApproachT1 p q s₁ s₂) β) (𝓝[≠] β) (𝓝 T1') :=
    hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_secondApproachT1 p q s₁ s₂ (by linarith [hβ.1]) hG_pos.ne' hs₂_pos.ne')
  have htpq_lim : Tendsto (fun x ↦ secondApproachRoot p q s₁ s₂ x ^ (p - q)) (𝓝[≠] β)
      (𝓝 (t ^ (p - q))) :=
    ((Real.continuousAt_rpow_const t (p - q) (Or.inl ht_pos.ne')).tendsto.comp
      hcont_at.tendsto).mono_left nhdsWithin_le_nhds
  have hquot_lim : Tendsto (fun x ↦ (slope (secondApproachT1 p q s₁ s₂) β x +
      slope c β x * secondApproachRoot p q s₁ s₂ x ^ (p - q)) /
      Q (secondApproachRoot p q s₁ s₂ x)) (𝓝[≠] β) (𝓝 ((T1' + c' * t ^ (p - q)) / L')) :=
    (hT1_slope.add (hc_slope.mul htpq_lim)).div hQ_lim hL'_pos.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  have htarget_eq : (T1' + c' * t ^ (p - q)) / L' = secondApproachRootSlope p q s₁ s₂ β := by
    rw [secondApproachRootSlope_def]
    dsimp only [T1', c', L', sec4G]
    rw [← ht_def]
    set G := q * (p - 1) * (β + 1) - p * (q - 1)
    have hG2_ne : G ^ 2 ≠ 0 := pow_ne_zero 2 hG_pos.ne'
    have htpqm1_ne : t ^ (p - q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have hfac_ne : t ^ q - (p - q) * (β + 1) ^ q / G ≠ 0 := hfac_pos.ne'
    have hnum_simp : T1' + c' * t ^ (p - q) =
        p * (q - 1) * (q * (t ^ (p - q) - s₁ / s₂) * secondApproachTheta p q β +
          (p - q) * s₁ * Real.melasAlpha q s₂) / G ^ 2 := by
      dsimp only [T1', c', sec4G]
      field_simp [hG2_ne]; ring
    change (T1' + c' * t ^ (p - q)) /
        (p * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / G)) =
      (q - 1) * (q * (t ^ (p - q) - s₁ / s₂) * secondApproachTheta p q β +
          (p - q) * s₁ * Real.melasAlpha q s₂) /
        (G ^ 2 * t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q / G))
    rw [hnum_simp, div_div]
    field_simp [hp0.ne', hG2_ne, htpqm1_ne, hfac_ne]
  rw [← htarget_eq]
  refine hquot_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hβ.1 hβ.2), self_mem_nhdsWithin] with x hx hne
  have hx_Icc : x ∈ Icc 0 (1 / (p - 1)) := Ioo_subset_Icc_self hx
  set tx := secondApproachRoot p q s₁ s₂ x
  have htx_ge1 : 1 ≤ tx := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂ hx_Icc
  have hQ_pos : 0 < Q tx := by
    dsimp only [Q]
    by_cases h_eq : tx = t
    · rw [h_eq, Function.update_self]; exact hL'_pos
    · rw [Function.update_of_ne h_eq, slope_def_field]
      rcases lt_or_gt_of_ne h_eq with hlt | hgt
      · exact div_pos_of_neg_of_neg
          (sub_neg.mpr (strictMonoOn_sec4LHS hq hpq hβ_Icc htx_ge1 ht_ge1 hlt))
          (sub_neg.mpr hlt)
      · exact div_pos
          (sub_pos.mpr (strictMonoOn_sec4LHS hq hpq hβ_Icc ht_ge1 htx_ge1 hgt))
          (sub_pos.mpr hgt)
  have hQ_mul : Q tx * (tx - t) = sec4LHS p q β tx - sec4LHS p q β t := by
    dsimp only [Q]
    by_cases h_eq : tx = t
    · simp [h_eq]
    · rw [Function.update_of_ne h_eq, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr h_eq)]
  have hLHS_diff : sec4LHS p q β tx - sec4LHS p q β t =
      (secondApproachT1 p q s₁ s₂ x - secondApproachT1 p q s₁ s₂ β) +
        (c x - c β) * tx ^ (p - q) := by
    have hspec_x : tx ^ p - c x * tx ^ (p - q) = secondApproachT1 p q s₁ s₂ x :=
      secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hx_Icc
    have hspec_b : t ^ p - c β * t ^ (p - q) = secondApproachT1 p q s₁ s₂ β :=
      secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂ hβ_Icc
    dsimp only [sec4LHS]; linarith
  have hx_ne : x - β ≠ 0 := sub_ne_zero.mpr hne
  simp only [slope_def_field]
  rw [div_eq_iff hQ_pos.ne']
  calc
    (secondApproachT1 p q s₁ s₂ x - secondApproachT1 p q s₁ s₂ β) / (x - β) +
        (c x - c β) / (x - β) * tx ^ (p - q)
        = ((secondApproachT1 p q s₁ s₂ x - secondApproachT1 p q s₁ s₂ β) +
            (c x - c β) * tx ^ (p - q)) / (x - β) := by field_simp [hx_ne]
    _ = (Q tx * (tx - t)) / (x - β) := by rw [← hLHS_diff, ← hQ_mul]
    _ = (tx - t) / (x - β) * Q tx := by ring

/-- Continuity of the derivative slope `secondApproachRootSlope p q s₁ s₂` on `[0, 1 / (p - 1)]`
when `s₂ < 1`. -/
theorem continuousOn_secondApproachRootSlope {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    ContinuousOn (secondApproachRootSlope p q s₁ s₂) (Icc 0 (1 / (p - 1))) := by
  have ht_cont := continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hq1 : 0 ≤ q - 1 := (sub_pos.mpr hq).le
  have hpq0 : 0 ≤ p - q := (sub_pos.mpr hpq).le
  have hth_cont : ContinuousOn (secondApproachTheta p q) (Icc 0 (1 / (p - 1))) := by
    rw [show secondApproachTheta p q =
        fun β ↦ (p - 1) * (β + 1) ^ q - p * (β + 1) ^ (q - 1) from rfl]
    exact (continuousOn_const.mul
      ((Real.continuous_rpow_const hq0).comp_continuousOn
        (continuousOn_id.add continuousOn_const))).sub
      (continuousOn_const.mul
        ((Real.continuous_rpow_const hq1).comp_continuousOn
          (continuousOn_id.add continuousOn_const)))
  have hG_cont : ContinuousOn (fun β ↦ q * (p - 1) * (β + 1) - p * (q - 1))
      (Icc 0 (1 / (p - 1))) :=
    (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).sub continuousOn_const
  have htpq_cont : ContinuousOn (fun β ↦ secondApproachRoot p q s₁ s₂ β ^ (p - q))
      (Icc 0 (1 / (p - 1))) :=
    (Real.continuous_rpow_const hpq0).comp_continuousOn ht_cont
  have htpqm1_cont : ContinuousOn (fun β ↦ secondApproachRoot p q s₁ s₂ β ^ (p - q - 1))
      (Icc 0 (1 / (p - 1))) := fun β hβ ↦
    (Real.continuousAt_rpow_const _ (p - q - 1) (Or.inl (zero_lt_one.trans
      (secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ)).ne')).comp_continuousWithinAt
      (ht_cont β hβ)
  have htq_cont : ContinuousOn (fun β ↦ secondApproachRoot p q s₁ s₂ β ^ q)
      (Icc 0 (1 / (p - 1))) :=
    (Real.continuous_rpow_const hq0).comp_continuousOn ht_cont
  have hc_cont : ContinuousOn
      (fun β ↦ (p - q) * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1)))
      (Icc 0 (1 / (p - 1))) :=
    ContinuousOn.div
      (continuousOn_const.mul ((Real.continuous_rpow_const hq0).comp_continuousOn
        (continuousOn_id.add continuousOn_const)))
      hG_cont fun _ hβ ↦ (sec4G_pos hq hpq hβ.1).ne'
  rw [show secondApproachRootSlope p q s₁ s₂ = fun β ↦
      ((q - 1) * (q * (secondApproachRoot p q s₁ s₂ β ^ (p - q) - s₁ / s₂) *
          secondApproachTheta p q β + (p - q) * s₁ * Real.melasAlpha q s₂)) /
        ((q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2 *
          secondApproachRoot p q s₁ s₂ β ^ (p - q - 1) *
          (secondApproachRoot p q s₁ s₂ β ^ q -
            (p - q) * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1)))) from rfl]
  refine ContinuousOn.div
    (continuousOn_const.mul
      (((continuousOn_const.mul (htpq_cont.sub continuousOn_const)).mul hth_cont).add
        continuousOn_const))
    (((hG_cont.pow 2).mul htpqm1_cont).mul (htq_cont.sub hc_cont)) ?_
  intro β hβ
  have hG_pos : 0 < sec4G p q β := sec4G_pos hq hpq hβ.1
  have ht_pos : 0 < secondApproachRoot p q s₁ s₂ β :=
    zero_lt_one.trans (secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG_pos.ne')
    (Real.rpow_pos_of_pos ht_pos _).ne')
    (secondApproachRoot_denom_pos hq hpq hs₁ hs₂_pos hrel hs₂ hβ).ne'

/-- Differentiability of `secondApproachRoot p q s₁ s₂` across the closed interval
`[0, 1 / (p - 1)]` (including right derivative at `0` and left derivative at `1 / (p - 1)`, lines
419 & 583–615) when `s₂ < 1`. -/
theorem hasDerivWithinAt_secondApproachRoot_Icc {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    HasDerivWithinAt (secondApproachRoot p q s₁ s₂)
      (secondApproachRootSlope p q s₁ s₂ β) (Icc 0 (1 / (p - 1))) β := by
  have hp : 1 < p := hq.trans hpq
  have hp1_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  have hcont := continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le
  have hslope_cont := continuousOn_secondApproachRootSlope hq hpq hs₁ hs₂_pos hrel hs₂
  have hdiff_Ioo : DifferentiableOn ℝ (secondApproachRoot p q s₁ s₂) (Ioo 0 (1 / (p - 1))) :=
    fun x hx ↦ (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le
      hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ x ∈ Ioo 0 (1 / (p - 1)),
      deriv (secondApproachRoot p q s₁ s₂) x = secondApproachRootSlope p q s₁ s₂ x :=
    fun x hx ↦ (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hx).deriv
  rcases eq_or_lt_of_le hβ.1 with rfl | hpos
  · have hIci : HasDerivWithinAt (secondApproachRoot p q s₁ s₂)
        (secondApproachRootSlope p q s₁ s₂ 0) (Ici 0) 0 := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv hdiff_Ioo
        ((hcont 0 hβ).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hp1_pos) ?_
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (1 / (p - 1))] 0 :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hp1_pos) Ioo_subset_Icc_self)
      refine ((hslope_cont 0 hβ).mono_left hle).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hp1_pos] with x hx
      exact (hderiv_eq x hx).symm
    exact hIci.mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hβ.2 with rfl | hlt
    · have hIic : HasDerivWithinAt (secondApproachRoot p q s₁ s₂)
          (secondApproachRootSlope p q s₁ s₂ (1 / (p - 1))) (Iic (1 / (p - 1))) (1 / (p - 1)) := by
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_Ioo
          ((hcont _ hβ).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hp1_pos) ?_
        have hle : 𝓝[<] (1 / (p - 1)) ≤ 𝓝[Icc 0 (1 / (p - 1))] (1 / (p - 1)) :=
          nhdsWithin_le_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsLT hp1_pos) Ioo_subset_Icc_self)
        refine ((hslope_cont _ hβ).mono_left hle).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hp1_pos] with x hx
        exact (hderiv_eq x hx).symm
      exact hIic.mono Icc_subset_Iic_self
    · exact (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le
        ⟨hpos, hlt⟩).hasDerivWithinAt

/-- Strict positivity of the left derivative `t'(1 / (p - 1)) > 0` (`(4.17)`, `\label{eq:3p17}`,
lines 604–613) whenever `s₂ < 1`. -/
theorem secondApproachRootSlope_conj_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    0 < secondApproachRootSlope p q s₁ s₂ (1 / (p - 1)) := by
  have hp : 1 < p := hq.trans hpq
  have hp1_mem : 1 / (p - 1) ∈ Icc (0 : ℝ) (1 / (p - 1)) :=
    ⟨div_nonneg zero_le_one (sub_pos.mpr hp).le, le_rfl⟩
  rw [secondApproachRootSlope_def, secondApproachTheta_conj hp q]
  simp only [mul_zero, zero_add]
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have halpha : 0 < Real.melasAlpha q s₂ := Real.melasAlpha_pos hq ⟨hs₂_pos, hs₂⟩
  have hnum_pos : 0 < (q - 1) * ((p - q) * s₁ * Real.melasAlpha q s₂) := by positivity
  have hG_pos : 0 < q * (p - 1) * (1 / (p - 1) + 1) - p * (q - 1) :=
    sec4G_pos hq hpq hp1_mem.1
  have ht_pos : 0 < secondApproachRoot p q s₁ s₂ (1 / (p - 1)) :=
    zero_lt_one.trans (secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ hp1_mem)
  have hden_fac := secondApproachRoot_denom_pos hq hpq hs₁ hs₂_pos hrel hs₂ hp1_mem
  have hden_pos : 0 < (q * (p - 1) * (1 / (p - 1) + 1) - p * (q - 1)) ^ 2 *
      secondApproachRoot p q s₁ s₂ (1 / (p - 1)) ^ (p - q - 1) *
      (secondApproachRoot p q s₁ s₂ (1 / (p - 1)) ^ q -
        (p - q) * (1 / (p - 1) + 1) ^ q /
          (q * (p - 1) * (1 / (p - 1) + 1) - p * (q - 1))) :=
    mul_pos (mul_pos (sq_pos_of_pos hG_pos) (Real.rpow_pos_of_pos ht_pos _)) hden_fac
  exact div_pos hnum_pos hden_pos

end Papers.arxiv_2312_05498
