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

public import Papers.arxiv_2312_05498.SecondApproachCurve

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4 Calculus: Critical-Point Equation `F_{s₁,s₂}(t) = 0` and Minimization of `t(β)`

This module completes the calculus and global minimization theory of Section 4 (`\label{sec:3}`,
lines 520–662) of Eleftherios N. Nikolidakis, *Sharp upper bounds for integral quantities related
to the Bellman function of three variables of the dyadic maximal operator* (`arXiv:2312.05498v1`):

1. **Auxiliary ratio `τ(t)` and critical-point function `F_{s₁,s₂}(t)`**:
   `secondApproachTau`, `secondApproachTau_at_zero`, `strictMonoOn_secondApproachTau`,
   `secondApproachF`, `secondApproachF_at_root_zero`, and `continuousOn_secondApproachF`.
2. **Piecewise sign and monotonicity structure of `F_{s₁,s₂}`**:
   - `secondApproachF_neg_of_conj_le_melasOmega`: `F_{s₁,s₂}(t) < 0` whenever
     `p / (p - 1) ≤ ω_q(τ(t))`.
   - `strictMonoOn_secondApproachF_of_melasOmega_le_conj`: `F_{s₁,s₂}` is strictly increasing on
     `{t ∈ [1, t(0)] | ω_q(τ(t)) ≤ p / (p - 1)}`.
   - `secondApproachF_lt_of_lt_of_nonneg`: unconditional root uniqueness and downward closure of
     `{t ∈ [1, t(0)] | F_{s₁,s₂}(t) ≤ 0}` without global monotonicity of `F_{s₁,s₂}`.
   - `secondApproachF_not_monotoneOn_witness`: concrete 2-step Hardy profile witness
     (`p = 8`, `q = 2`, `s₁ = 256 / 3281`, `s₂ = 4 / 5`) demonstrating that `F_{s₁,s₂}` is not
     globally monotone on `[1, t(0)]`.
3. **Critical-point characterization (`\label{thm:3p1}`) and endpoint sign equivalences
   (`\label{eq:3p18}`, `\label{eq:3p19}`)**:
   `secondApproach_critical_point`, `derivWithin_secondApproachRoot_Icc`,
   `derivWithin_secondApproachRoot_conj_pos`, `secondApproachRootSlope_zero_pos_iff`,
   `secondApproachRootSlope_zero_eq_zero_iff`, and `secondApproachRootSlope_zero_neg_iff`.
4. **Main optimization theorem (Cases I, II, III and `(4.20)`)**:
   `secondApproachOptRoot`, `isLeast_secondApproachRoot_Icc`, `isGreatest_secondApproachF_nonpos`,
   `secondApproach_case_I`, `secondApproach_case_II`, and `secondApproach_case_III`.

## Main declarations

* `Papers.«arxiv-2312.05498».secondApproachTau`,
  `Papers.«arxiv-2312.05498».secondApproachTau_def`,
  `Papers.«arxiv-2312.05498».secondApproachTau_at_zero`,
  `Papers.«arxiv-2312.05498».secondApproachTau_pos`,
  `Papers.«arxiv-2312.05498».strictMonoOn_secondApproachTau`,
  `Papers.«arxiv-2312.05498».continuousOn_secondApproachTau`,
  `Papers.«arxiv-2312.05498».secondApproachTau_mem_Ioc`
* `Papers.«arxiv-2312.05498».secondApproachF`,
  `Papers.«arxiv-2312.05498».secondApproachF_def`,
  `Papers.«arxiv-2312.05498».secondApproachF_at_root_zero`,
  `Papers.«arxiv-2312.05498».continuousOn_secondApproachF`,
  `Papers.«arxiv-2312.05498».secondApproachF_neg_of_conj_le_melasOmega`,
  `Papers.«arxiv-2312.05498».strictMonoOn_secondApproachF_of_melasOmega_le_conj`,
  `Papers.«arxiv-2312.05498».secondApproachF_lt_of_lt_of_nonneg`,
  `Papers.«arxiv-2312.05498».secondApproachF_not_monotoneOn_witness`
* `Papers.«arxiv-2312.05498».derivWithin_secondApproachRoot_Icc`,
  `Papers.«arxiv-2312.05498».derivWithin_secondApproachRoot_conj_pos`,
  `Papers.«arxiv-2312.05498».secondApproach_critical_point`,
  `Papers.«arxiv-2312.05498».secondApproach_not_critical_point_one_one`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope_zero_pos_iff`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope_zero_eq_zero_iff`,
  `Papers.«arxiv-2312.05498».secondApproachRootSlope_zero_neg_iff`
* `Papers.«arxiv-2312.05498».secondApproachOptRoot`,
  `Papers.«arxiv-2312.05498».secondApproachOptRoot_def`,
  `Papers.«arxiv-2312.05498».isLeast_secondApproachRoot_Icc`,
  `Papers.«arxiv-2312.05498».isGreatest_secondApproachF_nonpos`,
  `Papers.«arxiv-2312.05498».secondApproach_case_I`,
  `Papers.«arxiv-2312.05498».secondApproach_case_II`,
  `Papers.«arxiv-2312.05498».secondApproach_case_III`

## Source correspondence

* `main.tex` (`\label{sec:3}`, lines 520–662):
  equations `\label{eq:3p11}`–`\label{eq:3p13}`, `\label{thm:3p1}`, `\label{eq:3p17}`,
  `\label{eq:3p18}`, `\label{eq:3p19}`, Cases I–III (lines 616–654), and `\label{eq:3p20}`
  (lines 655–662).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_05498

/-! ### Auxiliary Ratio `τ(t)` and Critical-Point Function `F_{s₁,s₂}(t)` -/

/-- The auxiliary rational ratio `τ(t) = ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂))`
introduced on line 525. -/
noncomputable def secondApproachTau (p q s₁ s₂ t : ℝ) : ℝ :=
  ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂))

/-- Definitional expansion of `secondApproachTau`. -/
theorem secondApproachTau_def (p q s₁ s₂ t : ℝ) :
    secondApproachTau p q s₁ s₂ t =
      ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂)) := rfl

/-- Property `i)` of `τ(t)` (lines 547–549): when `s₂ < 1`,
`secondApproachTau p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) = 1`. -/
theorem secondApproachTau_at_zero {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    secondApproachTau p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) = 1 := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  have ht0_gt1 := secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ h0
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  have hden_pos : 0 < secondApproachRoot p q s₁ s₂ 0 ^ (p - q) - s₁ / s₂ := by
    linarith [Real.one_lt_rpow ht0_gt1 hpq0]
  have hspec := secondApproachRoot_zero_spec hq hpq hs₁ hs₂_pos hrel hs₂.le
  have hnum : secondApproachRoot p q s₁ s₂ 0 ^ p - s₁ =
      (p / (p - q)) * (secondApproachRoot p q s₁ s₂ 0 ^ (p - q) - s₁ / s₂) := by linarith
  rw [secondApproachTau_def, hnum, mul_div_cancel_right₀ _ hden_pos.ne']
  field_simp [hp0.ne', hpq0.ne']

/-- Strict positivity `0 < secondApproachTau p q s₁ s₂ t` for `t ≥ 1` when `s₂ < 1`. -/
theorem secondApproachTau_pos {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (ht : 1 ≤ t) :
    0 < secondApproachTau p q s₁ s₂ t := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hs1_lt1 := secondApproach_s1_lt_one hq hpq hs₂_pos hrel hs₂
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  have htp_ge1 : 1 ≤ t ^ p := Real.one_le_rpow ht hp0.le
  have htpq_ge1 : 1 ≤ t ^ (p - q) := Real.one_le_rpow ht hpq0.le
  rw [secondApproachTau_def]
  exact mul_pos (div_pos hpq0 hp0) (div_pos (by linarith) (by linarith))

/-- Property `ii)` of `τ(t)` (lines 550–566): `secondApproachTau p q s₁ s₂` is strictly increasing
on `[1, ∞)` whenever `s₂ < 1`. -/
theorem strictMonoOn_secondApproachTau {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    StrictMonoOn (secondApproachTau p q s₁ s₂) (Ici 1) := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  let mu : ℝ → ℝ := fun t ↦ q * t ^ p - p * (s₁ / s₂) * t ^ q + (p - q) * s₁
  have hmu_mono : StrictMonoOn mu (Ici 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (f' := fun t ↦ p * q * t ^ (q - 1) * (t ^ (p - q) - s₁ / s₂)) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hd1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')).const_mul q
      have hd2 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')).const_mul (p * (s₁ / s₂))
      exact ((HasDerivAt.sub hd1 hd2).add_const ((p - q) * s₁)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hd1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')).const_mul q
      have hd2 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')).const_mul (p * (s₁ / s₂))
      have hcomb : HasDerivAt mu _ t := (HasDerivAt.sub hd1 hd2).add_const ((p - q) * s₁)
      refine (hcomb.congr_deriv ?_).hasDerivWithinAt
      rw [show t ^ (p - 1) = t ^ (q - 1) * t ^ (p - q) by rw [← Real.rpow_add ht0]; ring_nf]
      ring
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsub_pos : 0 < t ^ (p - q) - s₁ / s₂ := by linarith [Real.one_lt_rpow ht hpq0]
      have hpow_pos : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht0 _
      positivity
  have hmu1_pos : 0 < mu 1 := by
    dsimp only [mu]; simp only [Real.one_rpow, mul_one]
    have hc3 := secondApproach_claim3 hq hpq hs₁ hs₂_pos hrel hs₂
    have hmul : 0 < (p - q) * (s₁ - p / (p - q) * (s₁ / s₂) + q / (p - q)) :=
      mul_pos hpq0 (by linarith [show -q / (p - q) + q / (p - q) = 0 by ring])
    have heq : (p - q) * (s₁ - p / (p - q) * (s₁ / s₂) + q / (p - q)) =
        q - p * (s₁ / s₂) + (p - q) * s₁ := by field_simp [hpq0.ne']; ring
    linarith
  have htau_deriv : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt (secondApproachTau p q s₁ s₂)
        (((p - q) / p) * (t ^ (p - q - 1) * mu t / (t ^ (p - q) - s₁ / s₂) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := by linarith [Real.one_le_rpow ht hpq0.le]
    have hd_num := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')).sub_const s₁
    have hd_den := (Real.hasDerivAt_rpow_const (p := p - q) (Or.inl ht0.ne')).sub_const (s₁ / s₂)
    have hcomb : HasDerivAt (secondApproachTau p q s₁ s₂) _ t :=
      (hd_num.div hd_den hden_pos.ne').const_mul ((p - q) / p)
    refine hcomb.congr_deriv ?_
    have hpow1 : t ^ (p - 1) = t ^ (p - q - 1) * t ^ q := by rw [← Real.rpow_add ht0]; ring_nf
    have hpow2 : t ^ q * t ^ (p - q) = t ^ p := by rw [← Real.rpow_add ht0]; ring_nf
    dsimp only [mu]; rw [hpow1]
    congr 1; congr 1
    calc
      p * (t ^ (p - q - 1) * t ^ q) * (t ^ (p - q) - s₁ / s₂) -
          (t ^ p - s₁) * ((p - q) * t ^ (p - q - 1))
          = t ^ (p - q - 1) * (p * (t ^ q * t ^ (p - q)) - p * (s₁ / s₂) * t ^ q -
              (p - q) * t ^ p + (p - q) * s₁) := by ring
      _ = t ^ (p - q - 1) * (q * t ^ p - p * (s₁ / s₂) * t ^ q + (p - q) * s₁) := by
        rw [hpow2]; ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun t ht ↦ (htau_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (htau_deriv t ht.le).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ici] at ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := by linarith [Real.one_lt_rpow ht hpq0]
  have hmu_pos : 0 < mu t := hmu1_pos.trans (hmu_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht)
  exact mul_pos (div_pos hpq0 hp0)
    (div_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) hmu_pos) (sq_pos_of_pos hden_pos))

/-- Continuity of `secondApproachTau p q s₁ s₂` on `[1, ∞)` when `s₂ < 1`. -/
theorem continuousOn_secondApproachTau {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    ContinuousOn (secondApproachTau p q s₁ s₂) (Ici 1) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans (hq.trans hpq)).le
  have hpq0 : 0 ≤ p - q := (sub_pos.mpr hpq).le
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  rw [show secondApproachTau p q s₁ s₂ =
      fun t ↦ ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂)) from rfl]
  refine continuousOn_const.mul (ContinuousOn.div
    (((Real.continuous_rpow_const hp0).continuousOn).sub continuousOn_const)
    (((Real.continuous_rpow_const hpq0).continuousOn).sub continuousOn_const) fun t ht ↦ ?_)
  linarith [Real.one_le_rpow ht hpq0]

/-- Enclosure `secondApproachTau p q s₁ s₂ t ∈ (0, 1]` for `t ∈ [1, t(0)]` when `s₂ < 1`. -/
theorem secondApproachTau_mem_Ioc {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (ht : t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0)) :
    secondApproachTau p q s₁ s₂ t ∈ Ioc 0 1 := by
  refine ⟨secondApproachTau_pos hq hpq hs₁ hs₂_pos hrel hs₂ ht.1, ?_⟩
  have hp : 1 < p := hq.trans hpq
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  rw [← secondApproachTau_at_zero hq hpq hs₁ hs₂_pos hrel hs₂]
  exact (strictMonoOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂).monotoneOn
    ht.1 (secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂.le h0) ht.2

/-- The critical-point scalar function `F_{s₁,s₂}(t)` defined on line 576:
`q * (p * ω_q(τ(t)) ^ (q - 1) - (p - 1) * ω_q(τ(t)) ^ q) * (t ^ (p - q) - s₁ / s₂)
- (p - q) * s₁ * α_q(s₂)`. -/
noncomputable def secondApproachF (p q s₁ s₂ t : ℝ) : ℝ :=
  q *
      (p * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ q) *
      (t ^ (p - q) - s₁ / s₂) -
    (p - q) * s₁ * Real.melasAlpha q s₂

/-- Definitional expansion of `secondApproachF`. -/
theorem secondApproachF_def (p q s₁ s₂ t : ℝ) :
    secondApproachF p q s₁ s₂ t =
      q *
          (p * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ (q - 1) -
            (p - 1) * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ q) *
          (t ^ (p - q) - s₁ / s₂) -
        (p - q) * s₁ * Real.melasAlpha q s₂ := rfl

/-- Evaluation of `secondApproachF` at `t(0)` when `s₂ < 1`:
`F_{s₁,s₂}(t(0)) = q * (t(0) ^ (p - q) - s₁ / s₂) - (p - q) * s₁ * α_q(s₂)`. -/
theorem secondApproachF_at_root_zero {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) =
      q * (secondApproachRoot p q s₁ s₂ 0 ^ (p - q) - s₁ / s₂) -
        (p - q) * s₁ * Real.melasAlpha q s₂ := by
  rw [secondApproachF_def, secondApproachTau_at_zero hq hpq hs₁ hs₂_pos hrel hs₂,
    Real.melasOmega_one hq, Real.one_rpow, Real.one_rpow]
  ring

/-- Continuity of `secondApproachF p q s₁ s₂` on `[1, t(0)]` when `s₂ < 1`. -/
theorem continuousOn_secondApproachF {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    ContinuousOn (secondApproachF p q s₁ s₂) (Icc 1 (secondApproachRoot p q s₁ s₂ 0)) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hq1 : 0 ≤ q - 1 := (sub_pos.mpr hq).le
  have hpq0 : 0 ≤ p - q := (sub_pos.mpr hpq).le
  have hom_cont : ContinuousOn
      (fun t ↦ Real.melasOmega q (secondApproachTau p q s₁ s₂ t))
      (Icc 1 (secondApproachRoot p q s₁ s₂ 0)) :=
    (Real.continuousOn_melasOmega hq).comp
      ((continuousOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂).mono fun _ ht ↦ ht.1)
      fun _ ht ↦ Ioc_subset_Icc_self (secondApproachTau_mem_Ioc hq hpq hs₁ hs₂_pos hrel hs₂ ht)
  rw [show secondApproachF p q s₁ s₂ =
      fun t ↦ q * (p * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ q) *
        (t ^ (p - q) - s₁ / s₂) - (p - q) * s₁ * Real.melasAlpha q s₂ from rfl]
  have hpsi_cont : ContinuousOn
      (fun t ↦ p * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ^ q)
      (Icc 1 (secondApproachRoot p q s₁ s₂ 0)) :=
    (continuousOn_const.mul ((Real.continuous_rpow_const hq1).comp_continuousOn hom_cont)).sub
      (continuousOn_const.mul ((Real.continuous_rpow_const hq0).comp_continuousOn hom_cont))
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (p - q) - s₁ / s₂)
      (Icc 1 (secondApproachRoot p q s₁ s₂ 0)) :=
    ((Real.continuous_rpow_const hpq0).continuousOn).sub continuousOn_const
  exact ((continuousOn_const.mul hpsi_cont).mul hpow_cont).sub continuousOn_const

/-! ### Piecewise Sign and Monotonicity Structure of `F_{s₁,s₂}` and Non-Monotonicity Witness -/

private lemma strictAntiOn_sec4Psi {p q : ℝ} (hq : 1 < q) (hpq : q < p) :
    StrictAntiOn (fun u : ℝ ↦ p * u ^ (q - 1) - (p - 1) * u ^ q) (Ici 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (f' := fun u ↦ u ^ (q - 2) * (p * (q - 1) - q * (p - 1) * u)) ?_ ?_ ?_
  · intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    exact (HasDerivAt.sub ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hu0.ne')).const_mul p)
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hu0.ne')).const_mul
        (p - 1))).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hcomb := HasDerivAt.sub
      ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hu0.ne')).const_mul p)
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hu0.ne')).const_mul (p - 1))
    refine (hcomb.congr_deriv ?_).hasDerivWithinAt
    rw [show q - 1 - 1 = q - 2 by ring,
      show u ^ (q - 1) = u ^ (q - 2) * u by rw [← Real.rpow_add_one hu0.ne']; ring_nf]
    ring
  · intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hp1 : 0 < p - 1 := by linarith
    have hqp1_pos : 0 < q * (p - 1) := mul_pos (zero_lt_one.trans hq) hp1
    have hlin_neg : p * (q - 1) - q * (p - 1) * u < 0 := by
      linarith [lt_mul_of_one_lt_right hqp1_pos hu]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu0 _) hlin_neg

/-- Strict negativity of `secondApproachF` on the region where
`p / (p - 1) ≤ Real.melasOmega q (secondApproachTau p q s₁ s₂ t)`: when `s₂ < 1`, no root of
`F_{s₁,s₂}` can occur outside `ω_q(τ(t)) < p / (p - 1)`. -/
theorem secondApproachF_neg_of_conj_le_melasOmega {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (ht : t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0))
    (hom : p / (p - 1) ≤ Real.melasOmega q (secondApproachTau p q s₁ s₂ t)) :
    secondApproachF p q s₁ s₂ t < 0 := by
  have hp : 1 < p := hq.trans hpq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  have hsub_pos : 0 < t ^ (p - q) - s₁ / s₂ := by linarith [Real.one_le_rpow ht.1 hpq0.le]
  set u := Real.melasOmega q (secondApproachTau p q s₁ s₂ t)
  have hu_pos : 0 < u := (div_pos (zero_lt_one.trans hp) hp1).trans_le hom
  have hpsi_nonpos : p * u ^ (q - 1) - (p - 1) * u ^ q ≤ 0 := by
    rw [show u ^ q = u ^ (q - 1) * u by rw [← Real.rpow_add_one hu_pos.ne']; ring_nf,
      show p * u ^ (q - 1) - (p - 1) * (u ^ (q - 1) * u) = u ^ (q - 1) * (p - (p - 1) * u) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu_pos.le _)
      (by linarith [(div_le_iff₀ hp1).mp hom])
  have hterm1_nonpos :
      q * (p * u ^ (q - 1) - (p - 1) * u ^ q) * (t ^ (p - q) - s₁ / s₂) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0.le hpsi_nonpos) hsub_pos.le
  have halpha_pos : 0 < Real.melasAlpha q s₂ := Real.melasAlpha_pos hq ⟨hs₂_pos, hs₂⟩
  have hterm2_pos : 0 < (p - q) * s₁ * Real.melasAlpha q s₂ := by positivity
  rw [secondApproachF_def]; linarith

/-- Strict monotonicity of `secondApproachF` on the active region
`{t ∈ [1, t(0)] | Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ≤ p / (p - 1)}`. -/
theorem strictMonoOn_secondApproachF_of_melasOmega_le_conj {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hpq : q < p) (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1))
    (hs₂ : s₂ < 1) :
    StrictMonoOn (secondApproachF p q s₁ s₂)
      {t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0) |
        Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ≤ p / (p - 1)} := by
  intro t₁ ⟨ht₁_Icc, hom₁_le⟩ t₂ ⟨ht₂_Icc, _⟩ hlt
  have hp : 1 < p := hq.trans hpq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  have htau₁_mem := Ioc_subset_Icc_self
    (secondApproachTau_mem_Ioc hq hpq hs₁ hs₂_pos hrel hs₂ ht₁_Icc)
  have htau₂_mem := Ioc_subset_Icc_self
    (secondApproachTau_mem_Ioc hq hpq hs₁ hs₂_pos hrel hs₂ ht₂_Icc)
  have htau_lt := strictMonoOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂ ht₁_Icc.1 ht₂_Icc.1 hlt
  set u₁ := Real.melasOmega q (secondApproachTau p q s₁ s₂ t₁)
  set u₂ := Real.melasOmega q (secondApproachTau p q s₁ s₂ t₂)
  have hu₁_ge1 : 1 ≤ u₁ := Real.one_le_melasOmega hq htau₁_mem
  have hu₂_ge1 : 1 ≤ u₂ := Real.one_le_melasOmega hq htau₂_mem
  have hpsi_lt := strictAntiOn_sec4Psi hq hpq hu₂_ge1 hu₁_ge1
    (Real.strictAntiOn_melasOmega hq htau₁_mem htau₂_mem htau_lt)
  have hpsi₁_nonneg : 0 ≤ p * u₁ ^ (q - 1) - (p - 1) * u₁ ^ q := by
    have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁_ge1
    rw [show u₁ ^ q = u₁ ^ (q - 1) * u₁ by rw [← Real.rpow_add_one hu₁_pos.ne']; ring_nf,
      show p * u₁ ^ (q - 1) - (p - 1) * (u₁ ^ (q - 1) * u₁) =
        u₁ ^ (q - 1) * (p - (p - 1) * u₁) by ring]
    exact mul_nonneg (Real.rpow_nonneg hu₁_pos.le _) (by linarith [(le_div_iff₀ hp1).mp hom₁_le])
  have hpsi₂_pos : 0 < p * u₂ ^ (q - 1) - (p - 1) * u₂ ^ q := hpsi₁_nonneg.trans_lt hpsi_lt
  have hpow₁_pos : 0 < t₁ ^ (p - q) - s₁ / s₂ := by linarith [Real.one_le_rpow ht₁_Icc.1 hpq0.le]
  have hpow_lt : t₁ ^ (p - q) - s₁ / s₂ < t₂ ^ (p - q) - s₁ / s₂ := by
    linarith [Real.rpow_lt_rpow (zero_le_one.trans ht₁_Icc.1) hlt hpq0]
  have hprod_lt :
      q * (p * u₁ ^ (q - 1) - (p - 1) * u₁ ^ q) * (t₁ ^ (p - q) - s₁ / s₂) <
        q * (p * u₂ ^ (q - 1) - (p - 1) * u₂ ^ q) * (t₂ ^ (p - q) - s₁ / s₂) :=
    calc
      q * (p * u₁ ^ (q - 1) - (p - 1) * u₁ ^ q) * (t₁ ^ (p - q) - s₁ / s₂)
          < q * (p * u₂ ^ (q - 1) - (p - 1) * u₂ ^ q) * (t₁ ^ (p - q) - s₁ / s₂) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpsi_lt hq0) hpow₁_pos
      _ < q * (p * u₂ ^ (q - 1) - (p - 1) * u₂ ^ q) * (t₂ ^ (p - q) - s₁ / s₂) :=
        mul_lt_mul_of_pos_left hpow_lt (mul_pos hq0 hpsi₂_pos)
  rw [secondApproachF_def, secondApproachF_def]
  exact sub_lt_sub_right hprod_lt _

/-- Unconditional order-separation property of `secondApproachF` on `[1, t(0)]`:
whenever `t₁, t₂ ∈ [1, t(0)]` satisfy `t₁ < t₂` and `0 ≤ secondApproachF p q s₁ s₂ t₁`, we have
`secondApproachF p q s₁ s₂ t₁ < secondApproachF p q s₁ s₂ t₂`. -/
theorem secondApproachF_lt_of_lt_of_nonneg {p q s₁ s₂ t₁ t₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (ht₁ : t₁ ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0))
    (ht₂ : t₂ ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0))
    (hlt : t₁ < t₂) (hF₁ : 0 ≤ secondApproachF p q s₁ s₂ t₁) :
    secondApproachF p q s₁ s₂ t₁ < secondApproachF p q s₁ s₂ t₂ := by
  have hom₁ : Real.melasOmega q (secondApproachTau p q s₁ s₂ t₁) < p / (p - 1) := by
    by_contra hge; push Not at hge
    exact (secondApproachF_neg_of_conj_le_melasOmega hq hpq hs₁ hs₂_pos hrel hs₂ ht₁ hge).not_ge hF₁
  have htau₁_mem := Ioc_subset_Icc_self
    (secondApproachTau_mem_Ioc hq hpq hs₁ hs₂_pos hrel hs₂ ht₁)
  have htau₂_mem := Ioc_subset_Icc_self
    (secondApproachTau_mem_Ioc hq hpq hs₁ hs₂_pos hrel hs₂ ht₂)
  have htau_lt := strictMonoOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂ ht₁.1 ht₂.1 hlt
  have hom₂ := (Real.strictAntiOn_melasOmega hq htau₁_mem htau₂_mem htau_lt).trans hom₁
  exact strictMonoOn_secondApproachF_of_melasOmega_le_conj hq hpq hs₁ hs₂_pos hrel hs₂
    ⟨ht₁, hom₁.le⟩ ⟨ht₂, hom₂.le⟩ hlt

/-- Concrete witness refuting global monotonicity of `secondApproachF` on `[1, t(0)]` (line 618):
for `p = 8`, `q = 2`, `s₁ = 256 / 3281`, `s₂ = 4 / 5` (arising from the non-increasing 2-step
function `h = 3` on `(0, 1 / 2]` and `h = 1` on `(1 / 2, 1]`), all moment constraints
`0 < s₁`, `0 < s₂ < 1`, and `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)` hold, `51 / 50 < t(0)`, yet
`secondApproachF 8 2 (256 / 3281) (4 / 5) (51 / 50) <
secondApproachF 8 2 (256 / 3281) (4 / 5) 1`. -/
theorem secondApproachF_not_monotoneOn_witness :
    let p : ℝ := 8
    let q : ℝ := 2
    let s₁ : ℝ := 256 / 3281
    let s₂ : ℝ := 4 / 5
    1 < q ∧ q < p ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₂ < 1 ∧
      (51 / 50 : ℝ) < secondApproachRoot p q s₁ s₂ 0 ∧
      secondApproachF p q s₁ s₂ (51 / 50) < secondApproachF p q s₁ s₂ 1 := by
  dsimp only
  have hq : (1 : ℝ) < 2 := by norm_num
  have hpq : (2 : ℝ) < 8 := by norm_num
  have hs₁ : (0 : ℝ) < 256 / 3281 := by norm_num
  have hs₂_pos : (0 : ℝ) < 4 / 5 := by norm_num
  have hrel : (256 / 3281 : ℝ) ^ ((2 : ℝ) - 1) ≤ (4 / 5 : ℝ) ^ ((8 : ℝ) - 1) := by
    rw [show (2 : ℝ) - 1 = (1 : ℕ) by norm_num, show (8 : ℝ) - 1 = (7 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hs₂ : (4 / 5 : ℝ) < 1 := by norm_num
  refine ⟨hq, hpq, hs₁, hs₂_pos, hrel, hs₂, ?_, ?_⟩
  · -- Prove 51 / 50 < t(0) via τ(51 / 50) < 1 = τ(t(0)) and strict monotonicity of τ!
    have htau2_lt1 : secondApproachTau 8 2 (256 / 3281) (4 / 5) (51 / 50) < 1 := by
      rw [secondApproachTau_def, show (8 : ℝ) - 2 = (6 : ℕ) by norm_num,
        show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    rw [← secondApproachTau_at_zero hq hpq hs₁ hs₂_pos hrel hs₂] at htau2_lt1
    have h0 : (0 : ℝ) ∈ Icc 0 (1 / (8 - 1)) := by norm_num
    exact ((strictMonoOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂).lt_iff_lt
      (by norm_num : (1 : ℝ) ≤ 51 / 50)
      (secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂.le h0)).mp htau2_lt1
  · -- Compare F(51 / 50) < F(1) using melasOmega_two and rational square-root bounds
    have htau1 : secondApproachTau 8 2 (256 / 3281) (4 / 5) 1 = 3025 / 3948 := by
      rw [secondApproachTau_def]; norm_num
    have htau2 : secondApproachTau 8 2 (256 / 3281) (4 / 5) (51 / 50) =
        420493878406457043 / 527334202750810000 := by
      rw [secondApproachTau_def, show (8 : ℝ) - 2 = (6 : ℕ) by norm_num,
        show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have hom1 : Real.melasOmega 2 (secondApproachTau 8 2 (256 / 3281) (4 / 5) 1) =
        1 + Real.sqrt (923 / 3948) := by
      rw [htau1, Real.melasOmega_two (by norm_num)]
      congr 2; norm_num
    have hom2 : Real.melasOmega 2 (secondApproachTau 8 2 (256 / 3281) (4 / 5) (51 / 50)) =
        1 + Real.sqrt (106840324344352957 / 527334202750810000) := by
      rw [htau2, Real.melasOmega_two (by norm_num)]
      congr 2; norm_num
    set r1 := Real.sqrt (923 / 3948)
    set r2 := Real.sqrt (106840324344352957 / 527334202750810000)
    have hr1_sq : r1 ^ 2 = 923 / 3948 := Real.sq_sqrt (by norm_num)
    have hr2_sq : r2 ^ 2 = 106840324344352957 / 527334202750810000 := Real.sq_sqrt (by norm_num)
    have hr1_hi : r1 ≤ 121 / 250 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 121 / 250)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hr2_lo : (9 / 20 : ℝ) ≤ r2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 20)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [secondApproachF_def, secondApproachF_def, hom1, hom2,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_two,
      show (8 : ℝ) - 2 = (6 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have hpsi1 : 8 * (1 + r1) - (8 - 1) * (1 + r1) ^ 2 = 1 - 6 * r1 - 7 * r1 ^ 2 := by ring
    have hpsi2 : 8 * (1 + r2) - (8 - 1) * (1 + r2) ^ 2 = 1 - 6 * r2 - 7 * r2 ^ 2 := by ring
    rw [hpsi1, hpsi2, hr1_sq, hr2_sq]
    linarith

/-! ### Critical-Point Theorem (`\label{thm:3p1}`) and Endpoint Sign Equivalences -/

/-- Closed-interval `derivWithin` formula for `secondApproachRoot` on `[0, 1 / (p - 1)]` when
`s₂ < 1`. -/
theorem derivWithin_secondApproachRoot_Icc {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : β ∈ Icc 0 (1 / (p - 1))) :
    derivWithin (secondApproachRoot p q s₁ s₂) (Icc 0 (1 / (p - 1))) β =
      secondApproachRootSlope p q s₁ s₂ β := by
  have hp : 1 < p := hq.trans hpq
  have hp1_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  exact (hasDerivWithinAt_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂ hβ).derivWithin
    (uniqueDiffOn_Icc hp1_pos β hβ)

/-- Strict positivity of the left derivative `derivWithin ... (1 / (p - 1)) > 0` (`(4.17)`,
`\label{eq:3p17}`). -/
theorem derivWithin_secondApproachRoot_conj_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    0 < derivWithin (secondApproachRoot p q s₁ s₂) (Icc 0 (1 / (p - 1))) (1 / (p - 1)) := by
  have hp : 1 < p := hq.trans hpq
  have hmem : 1 / (p - 1) ∈ Icc (0 : ℝ) (1 / (p - 1)) :=
    ⟨div_nonneg zero_le_one (sub_pos.mpr hp).le, le_rfl⟩
  rw [derivWithin_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂ hmem]
  exact secondApproachRootSlope_conj_pos hq hpq hs₁ hs₂_pos hrel hs₂

/-- Interior critical-point characterization (`\label{thm:3p1}`) under the non-constancy regime
`s₂ < 1`: if `β ∈ (0, 1 / (p - 1))` satisfies `deriv (secondApproachRoot p q s₁ s₂) β = 0`,
then `t = secondApproachRoot p q s₁ s₂ β` satisfies `secondApproachTau p q s₁ s₂ t = H_q(β + 1)`,
`β + 1 = ω_q(τ(t))`, `F_{s₁,s₂}(t) = 0`, `1 < t(0)`, and `t ∈ [1, t(0))`. -/
theorem secondApproach_critical_point {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hβ : β ∈ Ioo 0 (1 / (p - 1)))
    (hcrit : deriv (secondApproachRoot p q s₁ s₂) β = 0) :
    let t := secondApproachRoot p q s₁ s₂ β
    secondApproachTau p q s₁ s₂ t = Real.melasFunc q (β + 1) ∧
      β + 1 = Real.melasOmega q (secondApproachTau p q s₁ s₂ t) ∧
      secondApproachF p q s₁ s₂ t = 0 ∧
      1 < secondApproachRoot p q s₁ s₂ 0 ∧
      t ∈ Ico 1 (secondApproachRoot p q s₁ s₂ 0) := by
  dsimp only
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hβ_Icc : β ∈ Icc 0 (1 / (p - 1)) := Ioo_subset_Icc_self hβ
  have h0_Icc : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, div_nonneg zero_le_one hp1.le⟩
  set t := secondApproachRoot p q s₁ s₂ β
  have ht_ge1 : 1 ≤ t := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂.le hβ_Icc
  have ht0_gt1 : 1 < secondApproachRoot p q s₁ s₂ 0 :=
    secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ h0_Icc
  have hslope_zero : secondApproachRootSlope p q s₁ s₂ β = 0 := by
    rw [← (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hβ).deriv]
    exact hcrit
  -- Extract equation (4.6) from secondApproachRootSlope = 0
  have hden_pos : 0 < (q * (p - 1) * (β + 1) - p * (q - 1)) ^ 2 *
      t ^ (p - q - 1) * (t ^ q - (p - q) * (β + 1) ^ q /
        (q * (p - 1) * (β + 1) - p * (q - 1))) := by
    have hG_pos : 0 < q * (p - 1) * (β + 1) - p * (q - 1) := by
      have : 0 ≤ q * (p - 1) * β := mul_nonneg (mul_nonneg hq0.le hp1.le) hβ.1.le
      linarith
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
    exact mul_pos (mul_pos (sq_pos_of_pos hG_pos) (Real.rpow_pos_of_pos ht_pos _))
      (secondApproachRoot_denom_pos hq hpq hs₁ hs₂_pos hrel hs₂ hβ_Icc)
  rw [secondApproachRootSlope_def, div_eq_zero_iff] at hslope_zero
  have hnum_zero : q * (t ^ (p - q) - s₁ / s₂) * secondApproachTheta p q β +
      (p - q) * s₁ * Real.melasAlpha q s₂ = 0 := by
    rcases hslope_zero with hmul0 | hden0
    · exact (mul_eq_zero.mp hmul0).resolve_left hq1.ne'
    · exact False.elim (hden_pos.ne' hden0)
  have hth_neg : secondApproachTheta p q β < 0 :=
    secondApproachTheta_neg hq hpq (by linarith [hβ.1]) hβ.2
  have hdiv_lt1 := secondApproach_div_lt_one hq hpq hs₁ hs₂_pos hrel hs₂
  have htpq_sub_pos : 0 < t ^ (p - q) - s₁ / s₂ := by
    linarith [Real.one_le_rpow ht_ge1 hpq0.le]
  -- Equation (4.12): s₁ * α(s₂) / (q * ϑ(β)) = -(t^(p-q) - s₁/s₂) / (p - q)
  have heq_3p12 : s₁ * Real.melasAlpha q s₂ / (q * secondApproachTheta p q β) =
      -(t ^ (p - q) - s₁ / s₂) / (p - q) := by
    rw [div_eq_div_iff (mul_ne_zero hq0.ne' hth_neg.ne) hpq0.ne']
    linarith
  -- Equation (4.7) / Claim 1 + Claim 2 -> Equation (4.11) & (4.13)
  set G := q * (p - 1) * (β + 1) - p * (q - 1) with hG_def
  have hG_pos : 0 < G := by
    have : 0 ≤ q * (p - 1) * β := mul_nonneg (mul_nonneg hq0.le hp1.le) hβ.1.le
    linarith
  have hclaim1 : t ^ p - (p * (β + 1) ^ q / G) * t ^ (p - q) =
      s₁ - (p * (β + 1) ^ q / G) * (s₁ / s₂) +
        p * (q - 1) * (β / G) * s₁ * Real.melasAlpha q s₂ := by
    rw [← secondApproachT1_eq_claim1 hG_pos.ne' hs₂_pos.ne']
    exact secondApproachRoot_spec hq hpq hs₁ hs₂_pos hrel hs₂.le hβ_Icc
  have htp_sub_eq : t ^ p - s₁ =
      (p * (β + 1) ^ q / G) * (t ^ (p - q) - s₁ / s₂) +
        p * (q - 1) * (β / G) * s₁ * Real.melasAlpha q s₂ := by linarith
  have htpq_from_num : t ^ (p - q) - s₁ / s₂ =
      -(p - q) * s₁ * Real.melasAlpha q s₂ / (q * secondApproachTheta p q β) := by
    rw [eq_div_iff (mul_ne_zero hq0.ne' hth_neg.ne)]
    linarith
  have hclaim2 := (secondApproach_claim2 (p := p) hq hpq ⟨hβ.1.le, hβ.2⟩).2
  rw [← hG_def] at hclaim2
  have heq_3p11 : t ^ p - s₁ =
      p * s₁ * Real.melasAlpha q s₂ *
        (-Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β)) := by
    rw [htp_sub_eq, htpq_from_num, ← hclaim2]
    field_simp [hG_pos.ne', hq0.ne', hth_neg.ne]
    ring
  have htau_eq : secondApproachTau p q s₁ s₂ t = Real.melasFunc q (β + 1) := by
    rw [secondApproachTau_def, heq_3p11]
    have h1 : p * s₁ * Real.melasAlpha q s₂ *
        (-Real.melasFunc q (β + 1) / (q * secondApproachTheta p q β)) =
        -p * Real.melasFunc q (β + 1) *
          (s₁ * Real.melasAlpha q s₂ / (q * secondApproachTheta p q β)) := by ring
    rw [h1, heq_3p12]
    have hnum_cancel : -p * Real.melasFunc q (β + 1) * (-(t ^ (p - q) - s₁ / s₂) / (p - q)) /
        (t ^ (p - q) - s₁ / s₂) = (p / (p - q)) * Real.melasFunc q (β + 1) := by
      rw [show -p * Real.melasFunc q (β + 1) * (-(t ^ (p - q) - s₁ / s₂) / (p - q)) =
          ((p / (p - q)) * Real.melasFunc q (β + 1)) * (t ^ (p - q) - s₁ / s₂) by
        field_simp [hpq0.ne'],
        mul_div_cancel_right₀ _ htpq_sub_pos.ne']
    rw [hnum_cancel]
    field_simp [hp0.ne', hpq0.ne']
  -- Deduce β + 1 ∈ (1, q / (q - 1)) so H_q(β + 1) ∈ (0, 1) and ω_q(τ(t)) = β + 1!
  have hβ1_gt1 : 1 < β + 1 := by linarith [hβ.1]
  have hβ1_lt_pconj : β + 1 < p / (p - 1) := by
    have := (lt_div_iff₀ hp1).mp hβ.2
    rw [lt_div_iff₀ hp1]; linarith
  have hpconj_lt_qconj : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]; nlinarith
  have hβ1_mem : β + 1 ∈ Icc 1 (q / (q - 1)) :=
    ⟨hβ1_gt1.le, (hβ1_lt_pconj.trans hpconj_lt_qconj).le⟩
  have hom_eq : β + 1 = Real.melasOmega q (secondApproachTau p q s₁ s₂ t) := by
    rw [htau_eq, Real.melasOmega_melasFunc hq hβ1_mem]
  -- Deduce τ(t) = H_q(β + 1) < 1 = τ(t(0)), hence t < t(0)
  have htau_lt1 : secondApproachTau p q s₁ s₂ t < 1 := by
    rw [htau_eq]
    exact Real.melasFunc_lt_one_of_ne hq (by linarith) hβ1_gt1.ne'
  have ht_lt_t0 : t < secondApproachRoot p q s₁ s₂ 0 := by
    rw [← secondApproachTau_at_zero hq hpq hs₁ hs₂_pos hrel hs₂] at htau_lt1
    exact ((strictMonoOn_secondApproachTau hq hpq hs₁ hs₂_pos hrel hs₂).lt_iff_lt
      ht_ge1 ht0_gt1.le).mp htau_lt1
  -- Deduce F_{s₁,s₂}(t) = 0
  have hF_zero : secondApproachF p q s₁ s₂ t = 0 := by
    rw [secondApproachF_def, ← hom_eq]
    have hpsi_eq : p * (β + 1) ^ (q - 1) - (p - 1) * (β + 1) ^ q =
        -secondApproachTheta p q β := by
      rw [secondApproachTheta_def]; ring
    rw [hpsi_eq]
    linarith [hnum_zero]
  exact ⟨htau_eq, hom_eq, hF_zero, ht0_gt1, ⟨ht_ge1, ht_lt_t0⟩⟩

/-- Boundary refutation of the unguarded `(s₁, s₂) = (1, 1)` case in `\label{thm:3p1}`:
for any `1 < q < p` and `β ∈ (0, 1 / (p - 1))`, `deriv (secondApproachRoot p q 1 1) β = 0`, yet
`¬ (1 < secondApproachRoot p q 1 1 0)`. -/
theorem secondApproach_not_critical_point_one_one {p q β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    deriv (secondApproachRoot p q 1 1) β = 0 ∧ ¬ (1 < secondApproachRoot p q 1 1 0) := by
  have hp : 1 < p := hq.trans hpq
  have hev : secondApproachRoot p q 1 1 =ᶠ[𝓝 β] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Icc_mem_nhds hβ.1 hβ.2] with x hx
    exact secondApproachRoot_one_one_eq_one hq hpq hx
  have hderiv : deriv (secondApproachRoot p q 1 1) β = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) :=
    ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  rw [secondApproachRoot_one_one_eq_one hq hpq h0]
  exact ⟨hderiv, lt_irrefl 1⟩

private lemma secondApproachRootSlope_zero_num_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    let t0 := secondApproachRoot p q s₁ s₂ 0
    secondApproachRootSlope p q s₁ s₂ 0 =
      (-(q - 1) * secondApproachF p q s₁ s₂ t0) /
        ((p - q) ^ 2 * t0 ^ (p - q - 1) * (t0 ^ q - 1)) ∧
      0 < (p - q) ^ 2 * t0 ^ (p - q - 1) * (t0 ^ q - 1) := by
  dsimp only
  have hp : 1 < p := hq.trans hpq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  set t0 := secondApproachRoot p q s₁ s₂ 0
  have ht0_gt1 : 1 < t0 := secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ h0
  have ht0_pos : 0 < t0 := zero_lt_one.trans ht0_gt1
  have ht0q_gt1 : 1 < t0 ^ q := Real.one_lt_rpow ht0_gt1 (zero_lt_one.trans hq)
  have hden_pos : 0 < (p - q) ^ 2 * t0 ^ (p - q - 1) * (t0 ^ q - 1) :=
    mul_pos (mul_pos (sq_pos_of_pos hpq0) (Real.rpow_pos_of_pos ht0_pos _)) (sub_pos.mpr ht0q_gt1)
  refine ⟨?_, hden_pos⟩
  rw [secondApproachRootSlope_def, secondApproachTheta_zero,
    secondApproachF_at_root_zero hq hpq hs₁ hs₂_pos hrel hs₂]
  dsimp only
  have hG0 : q * (p - 1) * (0 + 1) - p * (q - 1) = p - q := by ring
  have hc0 : (p - q) * (0 + 1) ^ q / (p - q) = 1 := by
    rw [zero_add, Real.one_rpow, mul_one, div_self hpq0.ne']
  rw [hG0, hc0]
  congr 1; ring

/-- Sign equivalence `(4.18)`–`(4.19)` (`\label{eq:3p18}`, `\label{eq:3p19}`, lines 637–653):
when `s₂ < 1`, the right derivative `t'(0) > 0` iff `F_{s₁,s₂}(t(0)) < 0`. -/
theorem secondApproachRootSlope_zero_pos_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    0 < secondApproachRootSlope p q s₁ s₂ 0 ↔
      secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) < 0 := by
  obtain ⟨heq, hden_pos⟩ :=
    secondApproachRootSlope_zero_num_eq hq hpq hs₁ hs₂_pos hrel hs₂
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [heq, div_pos_iff_of_pos_right hden_pos]
  constructor <;> intro h <;> nlinarith

/-- Vanishing equivalence at `β = 0` (line 653): when `s₂ < 1`,
`t'(0) = 0 ↔ F_{s₁,s₂}(t(0)) = 0`. -/
theorem secondApproachRootSlope_zero_eq_zero_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    secondApproachRootSlope p q s₁ s₂ 0 = 0 ↔
      secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) = 0 := by
  obtain ⟨heq, hden_pos⟩ :=
    secondApproachRootSlope_zero_num_eq hq hpq hs₁ hs₂_pos hrel hs₂
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [heq, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · nlinarith
    · exact False.elim (hden_pos.ne' hden)
  · intro hF; left; rw [hF, mul_zero]

/-- Negativity equivalence at `β = 0`: when `s₂ < 1`, `t'(0) < 0 ↔ 0 < F_{s₁,s₂}(t(0))`. -/
theorem secondApproachRootSlope_zero_neg_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    secondApproachRootSlope p q s₁ s₂ 0 < 0 ↔
      0 < secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) := by
  obtain ⟨heq, hden_pos⟩ :=
    secondApproachRootSlope_zero_num_eq hq hpq hs₁ hs₂_pos hrel hs₂
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [heq, div_neg_iff]
  constructor
  · rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
    · linarith
    · nlinarith
  · intro hF; right; exact ⟨by nlinarith, hden_pos⟩

/-! ### Cases I, II, III and the Main Optimization Theorem (`\label{eq:3p20}`) -/

/-- Case I (lines 617–621): when `s₂ < 1` and `t'(0) < 0`, `t(β)` attains its global minimum on
`[0, 1 / (p - 1)]` at an interior critical point `β₀ ∈ (0, 1 / (p - 1))` with `t'(β₀) = 0` and
`F_{s₁,s₂}(t(β₀)) = 0`, and every interior critical point has the same root value `t(β₀)`. -/
theorem secondApproach_case_I {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hslope0 : secondApproachRootSlope p q s₁ s₂ 0 < 0) :
    ∃ β₀ ∈ Ioo 0 (1 / (p - 1)),
      deriv (secondApproachRoot p q s₁ s₂) β₀ = 0 ∧
      secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ β₀) = 0 ∧
      IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))
        (secondApproachRoot p q s₁ s₂ β₀) ∧
      ∀ β₁ ∈ Ioo 0 (1 / (p - 1)), deriv (secondApproachRoot p q s₁ s₂) β₁ = 0 →
        secondApproachRoot p q s₁ s₂ β₁ = secondApproachRoot p q s₁ s₂ β₀ := by
  have hp : 1 < p := hq.trans hpq
  have hp1_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  have hIcc_ne : (Icc (0 : ℝ) (1 / (p - 1))).Nonempty := ⟨0, le_rfl, hp1_pos.le⟩
  have hcont := continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont
  -- Show β₀ ≠ 0 because t'(0) < 0 implies t(x) < t(0) for small x > 0
  have hβ₀_ne0 : β₀ ≠ 0 := by
    intro h0_eq
    subst h0_eq
    have hd0 := hasDerivWithinAt_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀_mem
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd0
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (1 / (p - 1)) \ {0}] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hp1_pos)
        fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩)
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope (secondApproachRoot p q s₁ s₂) 0 x < 0 :=
      (hd0.mono_left hle).eventually (Iio_mem_nhds hslope0)
    obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hp1_pos)).exists
    rw [slope_def_field, sub_zero, div_lt_iff₀ hx_Ioo.1, zero_mul, sub_neg] at hx_slope
    exact hx_slope.not_ge (hβ₀_min (Ioo_subset_Icc_self hx_Ioo))
  -- Show β₀ ≠ 1 / (p - 1) because t'(1 / (p - 1)) > 0 implies t(x) < t(1/(p-1)) for x < 1/(p-1)
  have hβ₀_ne_conj : β₀ ≠ 1 / (p - 1) := by
    intro hconj_eq
    subst hconj_eq
    have hd_conj := hasDerivWithinAt_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀_mem
    have hpos_conj := secondApproachRootSlope_conj_pos hq hpq hs₁ hs₂_pos hrel hs₂
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd_conj
    have hle : 𝓝[<] (1 / (p - 1)) ≤ 𝓝[Icc 0 (1 / (p - 1)) \ {1 / (p - 1)}] (1 / (p - 1)) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hp1_pos)
        fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.2.ne⟩)
    have hev : ∀ᶠ x in 𝓝[<] (1 / (p - 1)),
        0 < slope (secondApproachRoot p q s₁ s₂) (1 / (p - 1)) x :=
      (hd_conj.mono_left hle).eventually (Ioi_mem_nhds hpos_conj)
    obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hp1_pos)).exists
    have hx_sub_neg : x - 1 / (p - 1) < 0 := sub_neg.mpr hx_Ioo.2
    rw [slope_def_field] at hx_slope
    have hnum_neg : secondApproachRoot p q s₁ s₂ x -
        secondApproachRoot p q s₁ s₂ (1 / (p - 1)) < 0 := by
      by_contra hge; push Not at hge
      exact hx_slope.not_ge (div_nonpos_of_nonneg_of_nonpos hge hx_sub_neg.le)
    exact (sub_neg.mp hnum_neg).not_ge (hβ₀_min (Ioo_subset_Icc_self hx_Ioo))
  have hβ₀_Ioo : β₀ ∈ Ioo 0 (1 / (p - 1)) :=
    ⟨lt_of_le_of_ne hβ₀_mem.1 hβ₀_ne0.symm, lt_of_le_of_ne hβ₀_mem.2 hβ₀_ne_conj⟩
  have hloc_min : IsLocalMin (secondApproachRoot p q s₁ s₂) β₀ :=
    hβ₀_min.isLocalMin (Icc_mem_nhds hβ₀_Ioo.1 hβ₀_Ioo.2)
  have hcrit₀ : deriv (secondApproachRoot p q s₁ s₂) β₀ = 0 := hloc_min.deriv_eq_zero
  obtain ⟨_, _, hF₀, _, ht₀_Ico⟩ :=
    secondApproach_critical_point hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀_Ioo hcrit₀
  refine ⟨β₀, hβ₀_Ioo, hcrit₀, hF₀, ⟨⟨β₀, hβ₀_mem, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hβ₀_min hx
  · intro β₁ hβ₁_Ioo hcrit₁
    obtain ⟨_, _, hF₁, _, ht₁_Ico⟩ :=
      secondApproach_critical_point hq hpq hs₁ hs₂_pos hrel hs₂ hβ₁_Ioo hcrit₁
    rcases lt_trichotomy (secondApproachRoot p q s₁ s₂ β₁)
      (secondApproachRoot p q s₁ s₂ β₀) with hlt | heq | hgt
    · have := secondApproachF_lt_of_lt_of_nonneg hq hpq hs₁ hs₂_pos hrel hs₂
        (Ico_subset_Icc_self ht₁_Ico) (Ico_subset_Icc_self ht₀_Ico) hlt hF₁.symm.le
      linarith
    · exact heq
    · have := secondApproachF_lt_of_lt_of_nonneg hq hpq hs₁ hs₂_pos hrel hs₂
        (Ico_subset_Icc_self ht₀_Ico) (Ico_subset_Icc_self ht₁_Ico) hgt hF₀.symm.le
      linarith

/-- Cases II & III combined (`0 ≤ t'(0)`, lines 622–653): when `s₂ < 1` and `0 ≤ t'(0)`,
`deriv (secondApproachRoot p q s₁ s₂) β > 0` for all `β ∈ (0, 1 / (p - 1))`, so `t(β)` is strictly
increasing on `[0, 1 / (p - 1)]` and attains its minimum at `β = 0` (`t(0)`). -/
private lemma strictMonoOn_secondApproachRoot_of_slope_zero_nonneg {p q s₁ s₂ : ℝ}
    (hq : 1 < q) (hpq : q < p) (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂)
    (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hslope0 : 0 ≤ secondApproachRootSlope p q s₁ s₂ 0) :
    (∀ β ∈ Ioo 0 (1 / (p - 1)), 0 < deriv (secondApproachRoot p q s₁ s₂) β) ∧
      StrictMonoOn (secondApproachRoot p q s₁ s₂) (Icc 0 (1 / (p - 1))) := by
  have hp : 1 < p := hq.trans hpq
  have hp1_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  have hF0_nonpos : secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) ≤ 0 := by
    rcases eq_or_lt_of_le hslope0 with heq0 | hpos0
    · exact ((secondApproachRootSlope_zero_eq_zero_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp
        heq0.symm).le
    · exact ((secondApproachRootSlope_zero_pos_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp hpos0).le
  have hno_crit : ∀ β ∈ Ioo 0 (1 / (p - 1)), deriv (secondApproachRoot p q s₁ s₂) β ≠ 0 := by
    intro β hβ hcrit
    obtain ⟨_, _, hFβ, _, htβ_Ico⟩ :=
      secondApproach_critical_point hq hpq hs₁ hs₂_pos hrel hs₂ hβ hcrit
    have h0_Icc : secondApproachRoot p q s₁ s₂ 0 ∈
        Icc 1 (secondApproachRoot p q s₁ s₂ 0) :=
      ⟨(secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ ⟨le_rfl, hp1_pos.le⟩).le, le_rfl⟩
    have hlt := secondApproachF_lt_of_lt_of_nonneg hq hpq hs₁ hs₂_pos hrel hs₂
      (Ico_subset_Icc_self htβ_Ico) h0_Icc htβ_Ico.2 hFβ.symm.le
    linarith
  have hpos_Ioo : ∀ β ∈ Ioo 0 (1 / (p - 1)),
      0 < deriv (secondApproachRoot p q s₁ s₂) β := by
    intro β hβ
    rw [(hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hβ).deriv]
    by_contra hle; push Not at hle
    have hne : secondApproachRootSlope p q s₁ s₂ β ≠ 0 := by
      rw [← (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hβ).deriv]
      exact hno_crit β hβ
    have hneg : secondApproachRootSlope p q s₁ s₂ β < 0 := lt_of_le_of_ne hle hne
    have hpos_end := secondApproachRootSlope_conj_pos hq hpq hs₁ hs₂_pos hrel hs₂
    have hcont_sub : ContinuousOn (secondApproachRootSlope p q s₁ s₂)
        (Icc β (1 / (p - 1))) :=
      (continuousOn_secondApproachRootSlope hq hpq hs₁ hs₂_pos hrel hs₂).mono
        (Icc_subset_Icc hβ.1.le le_rfl)
    obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc hβ.2.le hcont_sub ⟨hneg.le, hpos_end.le⟩
    have hc_Ioo : c ∈ Ioo 0 (1 / (p - 1)) := by
      refine ⟨hβ.1.trans_le hc_mem.1, lt_of_le_of_ne hc_mem.2 fun h_eq ↦ ?_⟩
      rw [h_eq] at hc_zero; exact hpos_end.ne' hc_zero
    apply hno_crit c hc_Ioo
    rw [(hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hc_Ioo).deriv]
    exact hc_zero
  refine ⟨hpos_Ioo, ?_⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / (p - 1)))
    (continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hx).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Icc] at hx
  have hd := hpos_Ioo x hx
  rwa [(hasDerivAt_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂.le hx).deriv] at hd

/-- Case II (lines 622–624 & 637–653): when `s₂ < 1` and `0 < t'(0)`, `F_{s₁,s₂}(t(0)) < 0`,
`deriv (secondApproachRoot p q s₁ s₂) > 0` on `(0, 1 / (p - 1))`, and `t(0)` is the strict global
minimum of `t(β)` on `[0, 1 / (p - 1)]`. -/
theorem secondApproach_case_II {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hslope0 : 0 < secondApproachRootSlope p q s₁ s₂ 0) :
    secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) < 0 ∧
      (∀ β ∈ Ioo 0 (1 / (p - 1)), 0 < deriv (secondApproachRoot p q s₁ s₂) β) ∧
      IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))
        (secondApproachRoot p q s₁ s₂ 0) := by
  have hp : 1 < p := hq.trans hpq
  have h0_mem : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) :=
    ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  obtain ⟨hpos_Ioo, hmono⟩ :=
    strictMonoOn_secondApproachRoot_of_slope_zero_nonneg hq hpq hs₁ hs₂_pos hrel hs₂ hslope0.le
  refine ⟨(secondApproachRootSlope_zero_pos_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp hslope0,
    hpos_Ioo, ⟨⟨0, h0_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmono.monotoneOn h0_mem hx hx.1

/-- Case III (lines 625–636): when `s₂ < 1` and `t'(0) = 0`, `F_{s₁,s₂}(t(0)) = 0`,
`deriv (secondApproachRoot p q s₁ s₂) > 0` on `(0, 1 / (p - 1))`, and `t(0)` is the global
minimum of `t(β)` on `[0, 1 / (p - 1)]`. -/
theorem secondApproach_case_III {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1)
    (hslope0 : secondApproachRootSlope p q s₁ s₂ 0 = 0) :
    secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) = 0 ∧
      (∀ β ∈ Ioo 0 (1 / (p - 1)), 0 < deriv (secondApproachRoot p q s₁ s₂) β) ∧
      IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))
        (secondApproachRoot p q s₁ s₂ 0) := by
  have hp : 1 < p := hq.trans hpq
  have h0_mem : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) :=
    ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  obtain ⟨hpos_Ioo, hmono⟩ :=
    strictMonoOn_secondApproachRoot_of_slope_zero_nonneg hq hpq hs₁ hs₂_pos hrel hs₂
      hslope0.symm.le
  refine ⟨(secondApproachRootSlope_zero_eq_zero_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp hslope0,
    hpos_Ioo, ⟨⟨0, h0_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmono.monotoneOn h0_mem hx hx.1

/-- The optimal Section 4 constant `t(s₁, s₂)` from `(4.20)` (`\label{eq:3p20}`, lines 655–662):
defined as `sInf (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))` and proved below to be
simultaneously the minimum of `t(β)` on `[0, 1 / (p - 1)]` and the greatest element of
`{t ∈ [1, t(0)] | F_{s₁,s₂}(t) ≤ 0}`. -/
noncomputable def secondApproachOptRoot (p q s₁ s₂ : ℝ) : ℝ :=
  sInf (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))

/-- Definitional expansion of `secondApproachOptRoot`. -/
theorem secondApproachOptRoot_def (p q s₁ s₂ : ℝ) :
    secondApproachOptRoot p q s₁ s₂ =
      sInf (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1))) := rfl

/-- First headline characterization of `secondApproachOptRoot` (`\label{eq:3p20}`, line 660):
for `1 < q < p`, `0 < s₁`, `0 < s₂ < 1`, and `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)` (and in fact across
all `s₂ ≤ 1` by compactness and continuity), `secondApproachOptRoot p q s₁ s₂` is the minimum of
`{t(β) | β ∈ [0, 1 / (p - 1)]}`. -/
theorem isLeast_secondApproachRoot_Icc {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ ≤ 1) :
    IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))
      (secondApproachOptRoot p q s₁ s₂) := by
  have hp : 1 < p := hq.trans hpq
  have hne : (Icc (0 : ℝ) (1 / (p - 1))).Nonempty :=
    ⟨0, le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
  have hcomp : IsCompact (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1))) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_secondApproachRoot hq hpq hs₁ hs₂_pos hrel hs₂)
  rw [secondApproachOptRoot_def]
  exact hcomp.isLeast_sInf (hne.image _)

/-- Second headline characterization of `secondApproachOptRoot` (`\label{eq:3p20}`, line 659):
for `1 < q < p`, `0 < s₁`, `0 < s₂ < 1`, and `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`,
`secondApproachOptRoot p q s₁ s₂` is the greatest element of
`{t ∈ [1, t(0)] | secondApproachF p q s₁ s₂ t ≤ 0}`. -/
theorem isGreatest_secondApproachF_nonpos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    IsGreatest
      {t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0) | secondApproachF p q s₁ s₂ t ≤ 0}
      (secondApproachOptRoot p q s₁ s₂) := by
  have hleast := isLeast_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂.le
  rcases lt_or_ge (secondApproachRootSlope p q s₁ s₂ 0) 0 with hneg | hnonneg
  · -- Case I: t'(0) < 0, so optRoot = t(β₀) ∈ [1, t(0)) with F(t(β₀)) = 0
    obtain ⟨β₀, hβ₀_Ioo, hcrit₀, hF₀, hleast₀, _⟩ :=
      secondApproach_case_I hq hpq hs₁ hs₂_pos hrel hs₂ hneg
    have heq_opt : secondApproachOptRoot p q s₁ s₂ = secondApproachRoot p q s₁ s₂ β₀ :=
      hleast.unique hleast₀
    obtain ⟨_, _, _, _, ht₀_Ico⟩ :=
      secondApproach_critical_point hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀_Ioo hcrit₀
    rw [heq_opt]
    refine ⟨⟨Ico_subset_Icc_self ht₀_Ico, hF₀.le⟩, fun t ⟨ht_Icc, hFt⟩ ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hlt_F := secondApproachF_lt_of_lt_of_nonneg hq hpq hs₁ hs₂_pos hrel hs₂
      (Ico_subset_Icc_self ht₀_Ico) ht_Icc hgt hF₀.symm.le
    linarith
  · -- Cases II & III: t'(0) ≥ 0, so optRoot = t(0) and F(t(0)) ≤ 0
    have hp : 1 < p := hq.trans hpq
    have h0_mem : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) :=
      ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hp).le⟩
    obtain ⟨_, hmono⟩ :=
      strictMonoOn_secondApproachRoot_of_slope_zero_nonneg hq hpq hs₁ hs₂_pos hrel hs₂ hnonneg
    have hleast₀ : IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1)))
        (secondApproachRoot p q s₁ s₂ 0) := by
      refine ⟨⟨0, h0_mem, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hmono.monotoneOn h0_mem hx hx.1
    have heq_opt : secondApproachOptRoot p q s₁ s₂ = secondApproachRoot p q s₁ s₂ 0 :=
      hleast.unique hleast₀
    have hF0_nonpos : secondApproachF p q s₁ s₂ (secondApproachRoot p q s₁ s₂ 0) ≤ 0 := by
      rcases eq_or_lt_of_le hnonneg with heq0 | hpos0
      · exact ((secondApproachRootSlope_zero_eq_zero_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp
          heq0.symm).le
      · exact ((secondApproachRootSlope_zero_pos_iff hq hpq hs₁ hs₂_pos hrel hs₂).mp hpos0).le
    rw [heq_opt]
    have ht0_ge1 := secondApproachRoot_ge_one hq hpq hs₁ hs₂_pos hrel hs₂.le h0_mem
    exact ⟨⟨⟨ht0_ge1, le_rfl⟩, hF0_nonpos⟩, fun t ⟨ht_Icc, _⟩ ↦ ht_Icc.2⟩

end Papers.arxiv_2312_05498
