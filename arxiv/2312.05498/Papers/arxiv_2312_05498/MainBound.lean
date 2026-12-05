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

public import Papers.arxiv_2312_05498.FirstApproach
public import Papers.arxiv_2312_05498.SecondApproachCalculus

import Papers.arxiv_2312_05498.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Headline Three-Variable Bellman Hardy-Averaging Bound (`\label{eq:3p20}`)

This module completes the main theorem of Eleftherios N. Nikolidakis, *Sharp upper bounds for
integral quantities related to the Bellman function of three variables of the dyadic maximal
operator* (`arXiv:2312.05498v1`, Section 1 lines 124–130 and Section 4 `\label{sec:3}`
lines 366–400 and 655–662):

1. **Moment-domain equivalence (lines 124 & 655)**:
   `secondApproach_ratio_rpow_le_iff`, `secondApproach_moment_domain_iff`, and
   `secondApproach_moment_ratios_of_domain` prove that for `1 < q < p`, `0 < κ`, and positive
   moments `(x, y, z)`, the moment constraints
   `0 < x ^ q / κ ^ (q - 1) < y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))`
   are equivalent to `0 < s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ < 1`, where
   `s₁ = x ^ p / (κ ^ (p - 1) * z)` and `s₂ = x ^ q / (κ ^ (q - 1) * y)`.
2. **Second-approach integral inequality chain (`\label{eq:3p1}`–`\label{eq:3p4}`)**:
   - `hardyAvg_secondApproach_holder_ineq` (`\label{eq:3p1}`): substitutes the sharp `ω_q(s₂)`
     bound (`\label{eq:2p2}`) and Hölder's inequality into the four-term `(p, q, β)` inequality.
   - `hardyAvg_secondApproach_ratio_ineq` (`\label{eq:3p2}`) and
     `hardyAvg_secondApproach_auxHbeta_ge` (`\label{eq:3p3}`): reformulates the bound in terms of
     `δ = (I / z) ^ (1 / p)` and `T₁(β)`.
   - `integral_rpow_hardyAvg_le_secondApproachRoot` (`\label{eq:3p4}` bound): establishes
     `∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ secondApproachRoot p q s₁ s₂ β ^ p *`
     `∫ t in Ioc 0 κ, h t ^ p` across the entire closed parameter interval
     `β ∈ [0, 1 / (p - 1)]` (including `β = 0` by continuity).
   - `secondApproachRoot_le_firstApproachRoot` and `secondApproachOptRoot_le_melasOmega` (line 400):
     shows `t(s₁, s₂) ≤ ω_p(s₁)`, so the three-variable bound improves upon or matches the
     two-variable Melas inequality (`\label{eq:2p20}`).
3. **Headline theorem (`\label{eq:3p20}`, lines 124–130 & 655–662) and joint non-vacuity**:
   `integral_rpow_hardyAvg_le_secondApproachOptRoot_of_ratios`,
   `integral_rpow_hardyAvg_le_secondApproachOptRoot`, and `secondApproach_twoStep_joint_witness`.

## Main declarations

* `Papers.«arxiv-2312.05498».secondApproach_ratio_rpow_le_iff`,
  `Papers.«arxiv-2312.05498».secondApproach_moment_domain_iff`,
  `Papers.«arxiv-2312.05498».secondApproach_moment_ratios_of_domain`
* `Papers.«arxiv-2312.05498».hardyAvg_secondApproach_holder_ineq`,
  `Papers.«arxiv-2312.05498».hardyAvg_secondApproach_ratio_ineq`,
  `Papers.«arxiv-2312.05498».hardyAvg_secondApproach_auxHbeta_ge`,
  `Papers.«arxiv-2312.05498».integral_rpow_hardyAvg_le_secondApproachRoot`
* `Papers.«arxiv-2312.05498».secondApproachRoot_le_firstApproachRoot`,
  `Papers.«arxiv-2312.05498».secondApproachOptRoot_le_melasOmega`
* `Papers.«arxiv-2312.05498».integral_rpow_hardyAvg_le_secondApproachOptRoot_of_ratios`,
  `Papers.«arxiv-2312.05498».integral_rpow_hardyAvg_le_secondApproachOptRoot`,
  `Papers.«arxiv-2312.05498».secondApproach_twoStep_joint_witness`

## Source correspondence

* `main.tex`:
  - Section 1 (Introduction, lines 124–130): `secondApproach_moment_domain_iff`,
    `integral_rpow_hardyAvg_le_secondApproachOptRoot`.
  - Section 4 (`\label{sec:3}`):
    - `\label{eq:3p1}`: `hardyAvg_secondApproach_holder_ineq`.
    - `\label{eq:3p2}`: `hardyAvg_secondApproach_ratio_ineq`.
    - `\label{eq:3p3}`: `hardyAvg_secondApproach_auxHbeta_ge`.
    - `\label{eq:3p4}` bound & `β = 0` extension (line 400):
      `integral_rpow_hardyAvg_le_secondApproachRoot`.
    - Comparison `t ≤ ω_p(s₁)` (line 400): `secondApproachRoot_le_firstApproachRoot`,
      `secondApproachOptRoot_le_melasOmega`.
    - `\label{eq:3p20}` (lines 655–662):
      `integral_rpow_hardyAvg_le_secondApproachOptRoot_of_ratios`,
      `integral_rpow_hardyAvg_le_secondApproachOptRoot`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_05498

open MeasureTheory

/-! ### Moment-Domain Equivalence (Lines 124, 385–386, and 655) -/

/-- For `1 < q < p` and `0 < s₁, s₂`, `s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ↔ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`
(line 386). -/
theorem secondApproach_ratio_rpow_le_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ↔ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hpq)
  constructor
  · intro h
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs₁.le _) h hp1.le
    rw [← Real.rpow_mul hs₁.le, div_mul_cancel₀ _ hp1.ne'] at hpow
    exact hpow
  · intro h
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs₁.le _) h (one_div_nonneg.mpr hp1.le)
    rw [← Real.rpow_mul hs₁.le, ← Real.rpow_mul hs₂.le, mul_one_div,
      mul_one_div_cancel hp1.ne', Real.rpow_one] at hpow
    exact hpow

/-- Equivalence of the triple-moment domain and the dimensionless `(s₁, s₂)` domain
(lines 124 and 655): for `1 < q < p`, `0 < κ`, `0 < x`, `0 < y`, `0 < z`,
`0 < x ^ q / κ ^ (q - 1) < y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))` iff
`0 < s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ < 1`, where `s₁ = x ^ p / (κ ^ (p - 1) * z)` and
`s₂ = x ^ q / (κ ^ (q - 1) * y)`. -/
theorem secondApproach_moment_domain_iff {p q κ x y z : ℝ} (hq : 1 < q) (hpq : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    (0 < x ^ q / κ ^ (q - 1) ∧ x ^ q / κ ^ (q - 1) < y ∧
        y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ↔
      (0 < s₁ ^ ((q - 1) / (p - 1)) ∧ s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ∧ s₂ < 1) := by
  intro s₁ s₂
  have hp : 1 < p := hq.trans hpq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hκq1 : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ (q - 1)
  have hκp1 : 0 < κ ^ (p - 1) := Real.rpow_pos_of_pos hκ (p - 1)
  have hs₁_pos : 0 < s₁ := div_pos (Real.rpow_pos_of_pos hx p) (mul_pos hκp1 hz)
  have hs₂_pos : 0 < s₂ := div_pos (Real.rpow_pos_of_pos hx q) (mul_pos hκq1 hy)
  have hy_lt_iff : x ^ q / κ ^ (q - 1) < y ↔ s₂ < 1 := by
    dsimp only [s₂]
    rw [div_lt_one (mul_pos hκq1 hy), div_lt_iff₀ hκq1, mul_comm y]
  have hy_le_iff : y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) ↔
      s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) := by
    have hrhs_pos : 0 < x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hz _)
    have h1 : y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) ↔
        y ^ (p - 1) ≤ (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ^ (p - 1) :=
      ⟨fun h ↦ Real.rpow_le_rpow hy.le h hp1.le, fun h ↦ by
        have h' := Real.rpow_le_rpow (Real.rpow_nonneg hy.le _) h (one_div_nonneg.mpr hp1.le)
        rwa [← Real.rpow_mul hy.le, ← Real.rpow_mul hrhs_pos.le, mul_one_div_cancel hp1.ne',
          Real.rpow_one, Real.rpow_one] at h'⟩
    have hrhs_simp : (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ^ (p - 1) =
        x ^ (p - q) * z ^ (q - 1) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hz.le _),
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hz.le,
        div_mul_cancel₀ _ hp1.ne', div_mul_cancel₀ _ hp1.ne']
    have hs1_simp : s₁ ^ (q - 1) = x ^ (p * (q - 1)) / (κ ^ ((p - 1) * (q - 1)) * z ^ (q - 1)) := by
      dsimp only [s₁]
      rw [Real.div_rpow (Real.rpow_nonneg hx.le _) (mul_nonneg hκp1.le hz.le),
        Real.mul_rpow hκp1.le hz.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hκ.le]
    have hs2_simp : s₂ ^ (p - 1) = x ^ (q * (p - 1)) / (κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1)) := by
      dsimp only [s₂]
      rw [Real.div_rpow (Real.rpow_nonneg hx.le _) (mul_nonneg hκq1.le hy.le),
        Real.mul_rpow hκq1.le hy.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hκ.le]
    have hκ_eq : κ ^ ((p - 1) * (q - 1)) = κ ^ ((q - 1) * (p - 1)) := by ring_nf
    have hx_split : x ^ (q * (p - 1)) = x ^ (p * (q - 1)) * x ^ (p - q) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hκ_pos : 0 < κ ^ ((q - 1) * (p - 1)) := Real.rpow_pos_of_pos hκ _
    have hxpq1_pos : 0 < x ^ (p * (q - 1)) := Real.rpow_pos_of_pos hx _
    have hzq1_pos : 0 < z ^ (q - 1) := Real.rpow_pos_of_pos hz _
    have hyp1_pos : 0 < y ^ (p - 1) := Real.rpow_pos_of_pos hy _
    rw [h1, hrhs_simp, hs1_simp, hs2_simp, hκ_eq, hx_split,
      div_le_div_iff₀ (mul_pos hκ_pos hzq1_pos) (mul_pos hκ_pos hyp1_pos)]
    constructor
    · intro h
      calc
        x ^ (p * (q - 1)) * (κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1))
            = x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1) := by ring
        _ ≤ x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * (x ^ (p - q) * z ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = x ^ (p * (q - 1)) * x ^ (p - q) * (κ ^ ((q - 1) * (p - 1)) * z ^ (q - 1)) := by ring
    · intro h
      have h' : x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1) ≤
          x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * (x ^ (p - q) * z ^ (q - 1)) := by
        linarith [show x ^ (p * (q - 1)) * (κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1)) =
            x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * y ^ (p - 1) by ring,
          show x ^ (p * (q - 1)) * x ^ (p - q) * (κ ^ ((q - 1) * (p - 1)) * z ^ (q - 1)) =
            x ^ (p * (q - 1)) * κ ^ ((q - 1) * (p - 1)) * (x ^ (p - q) * z ^ (q - 1)) by ring]
      exact le_of_mul_le_mul_left h' (mul_pos hxpq1_pos hκ_pos)
  rw [hy_lt_iff, hy_le_iff, secondApproach_ratio_rpow_le_iff hq hpq hs₁_pos hs₂_pos]
  exact ⟨fun ⟨_, hlt, hle⟩ ↦ ⟨Real.rpow_pos_of_pos hs₁_pos _, hle, hlt⟩,
    fun ⟨_, hle, hlt⟩ ↦ ⟨div_pos (Real.rpow_pos_of_pos hx q) hκq1, hlt, hle⟩⟩

/-- Dimensionless ratio consequences of the triple-moment domain assumptions. -/
theorem secondApproach_moment_ratios_of_domain {p q κ x y z : ℝ} (hq : 1 < q) (hpq : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ^ q / κ ^ (q - 1) < y)
    (hyz : y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) :
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    0 < s₁ ∧ 0 < s₂ ∧ s₂ < 1 ∧ s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) ∧ s₁ < 1 := by
  intro s₁ s₂
  have hp : 1 < p := hq.trans hpq
  have hs₁_pos : 0 < s₁ :=
    div_pos (Real.rpow_pos_of_pos hx p) (mul_pos (Real.rpow_pos_of_pos hκ (p - 1)) hz)
  have hs₂_pos : 0 < s₂ :=
    div_pos (Real.rpow_pos_of_pos hx q) (mul_pos (Real.rpow_pos_of_pos hκ (q - 1)) hy)
  obtain ⟨_, hle_rpow, hs₂_lt1⟩ :=
    (secondApproach_moment_domain_iff hq hpq hκ hx hy hz).mp
      ⟨div_pos (Real.rpow_pos_of_pos hx q) (Real.rpow_pos_of_pos hκ (q - 1)), hxy, hyz⟩
  have hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) :=
    (secondApproach_ratio_rpow_le_iff hq hpq hs₁_pos hs₂_pos).mp hle_rpow
  exact ⟨hs₁_pos, hs₂_pos, hs₂_lt1, hrel,
    secondApproach_s1_lt_one hq hpq hs₂_pos hrel hs₂_lt1⟩

/-! ### Section 4 Integral Inequality Chain (`\label{eq:3p1}`–`\label{eq:3p4}`) -/

/-- **Inequality `(4.1)`** (`\label{eq:3p1}`, lines 374–377): substituting the sharp `ω_q(s₂)` bound
and Hölder's inequality into the four-term `(p, q, β)` Hardy-averaging inequality. -/
theorem hardyAvg_secondApproach_holder_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let I := ∫ t in Ioc 0 κ, hardyAvg h t ^ p
    let x := ∫ t in Ioc 0 κ, h t
    let y := ∫ t in Ioc 0 κ, h t ^ q
    let z := ∫ t in Ioc 0 κ, h t ^ p
    I ≤ (p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) +
        ((p - q) / G) * (β + 1) * (x ^ p / κ ^ (p - 1)) -
        (p * (β + 1) ^ q / G) * (x ^ (p - q) * y / κ ^ (p - q)) +
        (p * (q - 1) * β / G) * (x ^ (p - q) * y / κ ^ (p - q)) *
          Real.melasOmega q (x ^ q / (κ ^ (q - 1) * y)) ^ q := by
  intro G I x y z
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hβ1 : 0 < β + 1 := by linarith
  have hG_pos : 0 < G := bellmanG_pos hq hqp hβ.le
  have hh_int := integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hq_int := integrableOn_rpow_of_integrableOn_rpow hq.le hqp.le hh_nn
    hh_int.aestronglyMeasurable hp_int
  have hx_nn : 0 ≤ x := setIntegral_nonneg measurableSet_Ioc hh_nn
  have hpre := hardyAvg_prelim_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  have hdiv_pow : (1 / κ * ∫ t in Ioc 0 κ, h t) ^ (p - q) =
      1 / κ ^ (p - q) * (∫ t in Ioc 0 κ, h t) ^ (p - q) := by
    rw [Real.mul_rpow (one_div_nonneg.mpr hκ.le) hx_nn, Real.div_rpow zero_le_one hκ.le,
      Real.one_rpow]
  rw [bellmanG_def, hdiv_pow] at hpre
  obtain ⟨_, hhold⟩ := integrableOn_and_holder_hardyAvg_rpow_sub hκ hq hqp hh_nn hh_anti hp_int
  have hstep1 := mul_le_mul_of_nonneg_left hhold
    (div_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hβ1.le q)) hG_pos.le)
  have hq_melas := integral_rpow_hardyAvg_le_melasOmega hκ hq hh_nn hh_anti hq_int
  have hcoeff_nn : 0 ≤ (p * (q - 1) * β / G) * ((1 / κ ^ (p - q)) * x ^ (p - q)) := by
    positivity
  have hstep2 := mul_le_mul_of_nonneg_left hq_melas hcoeff_nn
  dsimp only [G, I, x, y, z] at hstep1 hstep2 ⊢
  calc
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
        (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
            ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) ^ ((p - q) / p) *
              (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p)) +
          ((p - q) * (β + 1) / (q * (p - 1) * (β + 1) - p * (q - 1))) *
            (1 / κ ^ (p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p +
          (p * (q - 1) * β / (q * (p - 1) * (β + 1) - p * (q - 1))) *
              (1 / κ ^ (p - q) * (∫ t in Ioc 0 κ, h t) ^ (p - q)) *
            (Real.melasOmega q ((∫ t in Ioc 0 κ, h t) ^ q /
              (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ q *
              ∫ t in Ioc 0 κ, h t ^ q) -
          (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
              (1 / κ ^ (p - q) * (∫ t in Ioc 0 κ, h t) ^ (p - q)) *
            (∫ t in Ioc 0 κ, h t ^ q) := by
        linarith
    _ = (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
            (∫ t in Ioc 0 κ, hardyAvg h t ^ p) ^ ((p - q) / p) *
          (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p) +
          ((p - q) / (q * (p - 1) * (β + 1) - p * (q - 1))) * (β + 1) *
            ((∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1)) -
          (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
            ((∫ t in Ioc 0 κ, h t) ^ (p - q) * (∫ t in Ioc 0 κ, h t ^ q) / κ ^ (p - q)) +
          (p * (q - 1) * β / (q * (p - 1) * (β + 1) - p * (q - 1))) *
            ((∫ t in Ioc 0 κ, h t) ^ (p - q) * (∫ t in Ioc 0 κ, h t ^ q) / κ ^ (p - q)) *
            Real.melasOmega q ((∫ t in Ioc 0 κ, h t) ^ q /
              (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ q := by
        ring

/-- **Inequality `(4.2)`** (`\label{eq:3p2}`, lines 379–384): normalized ratio inequality for
`δ = (I / z) ^ (1 / p)` in terms of `secondApproachT1 p q s₁ s₂ β`. -/
theorem hardyAvg_secondApproach_ratio_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t) (hy_pos : 0 < ∫ t in Ioc 0 κ, h t ^ q)
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let x := ∫ t in Ioc 0 κ, h t
    let y := ∫ t in Ioc 0 κ, h t ^ q
    let z := ∫ t in Ioc 0 κ, h t ^ p
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    let δ := ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) / z) ^ (1 / p)
    δ ^ p ≤ (p * (β + 1) ^ q / G) * δ ^ (p - q) + secondApproachT1 p q s₁ s₂ β := by
  intro G x y z s₁ s₂ δ
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hG_pos : 0 < G := bellmanG_pos hq hqp hβ.le
  set I := ∫ t in Ioc 0 κ, hardyAvg h t ^ p
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg
    (hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
  have h41 := hardyAvg_secondApproach_holder_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  have hdiv := div_le_div_of_nonneg_right h41 hz_pos.le
  have hδ_p : δ ^ p = I / z := by
    dsimp only [δ, I, z]; rw [← Real.rpow_mul (div_nonneg hI_nn hz_pos.le),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hδ_pq : δ ^ (p - q) = I ^ ((p - q) / p) * z ^ (q / p) / z := by
    have hz_split : z = z ^ (1 - q / p) * z ^ (q / p) := by
      rw [← Real.rpow_add hz_pos, sub_add_cancel, Real.rpow_one]
    have hz_ne1 : z ^ (1 - q / p) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    have hz_ne2 : z ^ (q / p) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    dsimp only [δ, I, z] at hz_split hz_ne1 hz_ne2 ⊢
    rw [← Real.rpow_mul (div_nonneg hI_nn hz_pos.le),
      show 1 / p * (p - q) = 1 - q / p by field_simp [hp0.ne'], Real.div_rpow hI_nn hz_pos.le]
    calc
      I ^ (1 - q / p) / (∫ t in Ioc 0 κ, h t ^ p) ^ (1 - q / p) =
          I ^ ((p - q) / p) * (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p) /
            ((∫ t in Ioc 0 κ, h t ^ p) ^ (1 - q / p) * (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p)) := by
        rw [show 1 - q / p = (p - q) / p by field_simp [hp0.ne']]
        field_simp [hz_ne1, hz_ne2]
      _ = I ^ ((p - q) / p) * (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p) / ∫ t in Ioc 0 κ, h t ^ p := by
        rw [← hz_split]
  have hκ_split : κ ^ (p - 1) = κ ^ (p - q) * κ ^ (q - 1) := by
    rw [← Real.rpow_add hκ]; congr 1; ring
  have hx_split : x ^ p = x ^ (p - q) * x ^ q := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hκpq_ne : κ ^ (p - q) ≠ 0 := (Real.rpow_pos_of_pos hκ (p - q)).ne'
  have hκq1_ne : κ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (q - 1)).ne'
  have hxq_ne : x ^ q ≠ 0 := (Real.rpow_pos_of_pos hx_pos q).ne'
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hT1_eq :
      (((p - q) / G) * (β + 1) * (x ^ p / κ ^ (p - 1)) -
          (p * (β + 1) ^ q / G) * (x ^ (p - q) * y / κ ^ (p - q)) +
          (p * (q - 1) * β / G) * (x ^ (p - q) * y / κ ^ (p - q)) *
            Real.melasOmega q (x ^ q / (κ ^ (q - 1) * y)) ^ q) / z =
        secondApproachT1 p q s₁ s₂ β := by
    rw [secondApproachT1_def]
    dsimp only [s₁, s₂, G]
    rw [hκ_split, hx_split]
    field_simp [hG_pos.ne', hκpq_ne, hκq1_ne, hxq_ne, hy_ne, hz_pos.ne']
  rw [hδ_p, hδ_pq]
  calc
    I / z ≤ ((p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) +
        ((p - q) / G) * (β + 1) * (x ^ p / κ ^ (p - 1)) -
        (p * (β + 1) ^ q / G) * (x ^ (p - q) * y / κ ^ (p - q)) +
        (p * (q - 1) * β / G) * (x ^ (p - q) * y / κ ^ (p - q)) *
          Real.melasOmega q (x ^ q / (κ ^ (q - 1) * y)) ^ q) / z := hdiv
    _ = (p * (β + 1) ^ q / G) * (I ^ ((p - q) / p) * z ^ (q / p) / z) +
        (((p - q) / G) * (β + 1) * (x ^ p / κ ^ (p - 1)) -
          (p * (β + 1) ^ q / G) * (x ^ (p - q) * y / κ ^ (p - q)) +
          (p * (q - 1) * β / G) * (x ^ (p - q) * y / κ ^ (p - q)) *
            Real.melasOmega q (x ^ q / (κ ^ (q - 1) * y)) ^ q) / z := by ring
    _ = (p * (β + 1) ^ q / G) * (I ^ ((p - q) / p) * z ^ (q / p) / z) +
          secondApproachT1 p q s₁ s₂ β := by rw [hT1_eq]

/-- **Inequality `(4.3)`** (`\label{eq:3p3}`, lines 387–390): lower bound on `auxHbeta p q β δ`
for `δ = (I / z) ^ (1 / p) ≥ 1`. -/
theorem hardyAvg_secondApproach_auxHbeta_ge {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t) (hy_pos : 0 < ∫ t in Ioc 0 κ, h t ^ q)
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let x := ∫ t in Ioc 0 κ, h t
    let y := ∫ t in Ioc 0 κ, h t ^ q
    let z := ∫ t in Ioc 0 κ, h t ^ p
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    let δ := ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) / z) ^ (1 / p)
    1 ≤ δ ∧ -(G / (p * (β + 1) ^ q)) * secondApproachT1 p q s₁ s₂ β ≤ auxHbeta p q β δ := by
  intro G x y z s₁ s₂ δ
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ1 : 0 < β + 1 := by linarith
  have hG_pos : 0 < G := bellmanG_pos hq hqp hβ.le
  have hh_int := integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hHp_int := hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hδp_ge1 : 1 ≤ (∫ t in Ioc 0 κ, hardyAvg h t ^ p) / z := (one_le_div hz_pos).mpr
    (setIntegral_mono_on hp_int hHp_int measurableSet_Ioc fun t ht ↦
      Real.rpow_le_rpow (hh_nn t ht) (le_hardyAvg hh_anti hh_int ht) hp0.le)
  refine ⟨Real.one_le_rpow hδp_ge1 (one_div_nonneg.mpr hp0.le), ?_⟩
  have h42 := hardyAvg_secondApproach_ratio_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
    hx_pos hy_pos hz_pos
  have hβq_pos : 0 < (β + 1) ^ q := Real.rpow_pos_of_pos hβ1 q
  have hmul := mul_le_mul_of_nonneg_left h42 (div_pos hG_pos (mul_pos hp0 hβq_pos)).le
  rw [auxHbeta_def, coeffAbeta_def]
  have hcancel : (G / (p * (β + 1) ^ q)) * ((p * (β + 1) ^ q / G) * δ ^ (p - q) +
      secondApproachT1 p q s₁ s₂ β) =
      δ ^ (p - q) + (G / (p * (β + 1) ^ q)) * secondApproachT1 p q s₁ s₂ β := by
    field_simp [hG_pos.ne', hp0.ne', hβq_pos.ne']
  rw [hcancel] at hmul
  linarith

/-- **Parameterized Section 4 bound (`\label{eq:3p4}`, lines 394–400)**: for every
`β ∈ [0, 1 / (p - 1)]` (including the endpoint `β = 0`),
`∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤`
`secondApproachRoot p q s₁ s₂ β ^ p * ∫ t in Ioc 0 κ, h t ^ p`. -/
theorem integral_rpow_hardyAvg_le_secondApproachRoot {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : β ∈ Icc 0 (1 / (p - 1)))
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t)
    (hy_pos : 0 < ∫ t in Ioc 0 κ, h t ^ q)
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p)
    (hrel : ((∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)) ^ (q - 1) ≤
      ((∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ (p - 1)) :
    let s₁ := (∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)
    let s₂ := (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      secondApproachRoot p q s₁ s₂ β ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
  intro s₁ s₂
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1_pos : 0 < 1 / (p - 1) := div_pos one_pos hp1
  have hh_int := integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hq_int := integrableOn_rpow_of_integrableOn_rpow hq.le hqp.le hh_nn
    hh_int.aestronglyMeasurable hp_int
  obtain ⟨_, hs₂_mem⟩ := moment_ratio_mem_Ioc hκ hq hh_nn hh_anti hq_int hx_pos
  have hs₁_pos : 0 < s₁ :=
    div_pos (Real.rpow_pos_of_pos hx_pos p) (mul_pos (Real.rpow_pos_of_pos hκ (p - 1)) hz_pos)
  have hpos_case : ∀ γ ∈ Ioc 0 (1 / (p - 1)),
      ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
        secondApproachRoot p q s₁ s₂ γ ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
    intro γ hγ
    have hγ_Icc : γ ∈ Icc 0 (1 / (p - 1)) := ⟨hγ.1.le, hγ.2⟩
    have hγ1 : 0 < γ + 1 := by linarith [hγ.1]
    have hG_pos : 0 < q * (p - 1) * (γ + 1) - p * (q - 1) := bellmanG_pos hq hqp hγ.1.le
    obtain ⟨hδ_ge1, h43⟩ := hardyAvg_secondApproach_auxHbeta_ge hκ hq hqp hγ.1 hh_nn hh_anti hp_int
      hx_pos hy_pos hz_pos
    set δ := ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p) ^ (1 / p)
    set tγ := secondApproachRoot p q s₁ s₂ γ
    have htγ_ge1 : 1 ≤ tγ :=
      secondApproachRoot_ge_one hq hqp hs₁_pos hs₂_mem.1 hrel hs₂_mem.2 hγ_Icc
    have htγ_spec := secondApproachRoot_spec hq hqp hs₁_pos hs₂_mem.1 hrel hs₂_mem.2 hγ_Icc
    have haux_tγ : auxHbeta p q γ tγ =
        -((q * (p - 1) * (γ + 1) - p * (q - 1)) / (p * (γ + 1) ^ q)) *
          secondApproachT1 p q s₁ s₂ γ := by
      rw [auxHbeta_def, coeffAbeta_def]
      set G := q * (p - 1) * (γ + 1) - p * (q - 1)
      have hβq_pos : 0 < (γ + 1) ^ q := Real.rpow_pos_of_pos hγ1 q
      have hmul := congrArg (fun u ↦ -(G / (p * (γ + 1) ^ q)) * u) htγ_spec
      dsimp only [G] at hmul
      have hL : -(G / (p * (γ + 1) ^ q)) * (tγ ^ p - (p * (γ + 1) ^ q / G) * tγ ^ (p - q)) =
          tγ ^ (p - q) - (G / (p * (γ + 1) ^ q)) * tγ ^ p := by
        field_simp [hG_pos.ne', hp0.ne', hβq_pos.ne']; ring
      linarith
    have hδ_le_tγ : δ ≤ tγ := by
      by_contra hgt; push Not at hgt
      have hlt := strictAntiOn_auxHbeta hq hqp hγ htγ_ge1 hδ_ge1 hgt
      linarith
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hδ_ge1) hδ_le_tγ hp0.le
    have hI_nn : 0 ≤ ∫ t in Ioc 0 κ, hardyAvg h t ^ p := setIntegral_nonneg measurableSet_Ioc
      fun t ht ↦ Real.rpow_nonneg (hardyAvg_nonneg ht.1.le
        fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
    have hδp : δ ^ p = (∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p := by
      dsimp only [δ]; rw [← Real.rpow_mul (div_nonneg hI_nn hz_pos.le),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hδp, div_le_iff₀ hz_pos] at hpow
    exact hpow
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · have hcont : ContinuousOn (fun γ ↦ secondApproachRoot p q s₁ s₂ γ ^ p * ∫ t in Ioc 0 κ, h t ^ p)
        (Icc 0 (1 / (p - 1))) :=
      ((Real.continuous_rpow_const hp0.le).comp_continuousOn
        (continuousOn_secondApproachRoot hq hqp hs₁_pos hs₂_mem.1 hrel hs₂_mem.2)).mul
        continuousOn_const
    have h0_mem : (0 : ℝ) ∈ Icc 0 (1 / (p - 1)) := ⟨le_rfl, hp1_pos.le⟩
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (1 / (p - 1))] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hp1_pos) Ioo_subset_Icc_self)
    have htend : Tendsto (fun γ ↦ secondApproachRoot p q s₁ s₂ γ ^ p * ∫ t in Ioc 0 κ, h t ^ p)
        (𝓝[>] 0) (𝓝 (secondApproachRoot p q s₁ s₂ 0 ^ p * ∫ t in Ioc 0 κ, h t ^ p)) :=
      (hcont 0 h0_mem).mono_left hle_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hp1_pos] with γ hγ
    exact hpos_case γ ⟨hγ.1, hγ.2.le⟩
  · exact hpos_case β ⟨hβ_pos, hβ.2⟩

/-! ### Comparison `t(s₁, s₂) ≤ ω_p(s₁)` (Line 400) -/

/-- Comparison of the implicit curves (`line 400`): for `1 < q < p`, `0 < s₁ ≤ 1`, `0 < s₂ ≤ 1`,
and `β ∈ (0, 1 / (p - 1))`, `secondApproachRoot p q s₁ s₂ β ≤ firstApproachRoot p q s₁ β`. -/
theorem secondApproachRoot_le_firstApproachRoot {p q s₁ s₂ β : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hs₂ : s₂ ∈ Ioc 0 1) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1))
    (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    secondApproachRoot p q s₁ s₂ β ≤ firstApproachRoot p q s₁ β := by
  have hp : 1 < p := hq.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq0 : 0 < p - q := sub_pos.mpr hpq
  have hβ1 : 0 < β + 1 := by linarith [hβ.1]
  have hG_pos : 0 < q * (p - 1) * (β + 1) - p * (q - 1) := bellmanG_pos hq hpq hβ.1.le
  have hβ_Icc : β ∈ Icc 0 (1 / (p - 1)) := Ioo_subset_Icc_self hβ
  have ht2_ge1 : 1 ≤ secondApproachRoot p q s₁ s₂ β :=
    secondApproachRoot_ge_one hq hpq hs₁.1 hs₂.1 hrel hs₂.2 hβ_Icc
  have ht1_ge1 : 1 ≤ firstApproachRoot p q s₁ β :=
    one_le_firstApproachRoot hq hpq hs₁ hβ
  have hmelas_q := melasOmega_rpow_le_melas_rhs hq hs₂ hβ.1
  have hT1_le : secondApproachT1 p q s₁ s₂ β ≤
      ((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
        p * (q - 1) * β * (s₁ / s₂) *
          (((β + 1) / β) * (((β + 1) ^ (q - 1) - s₂) / (q - 1)))) /
        (q * (p - 1) * (β + 1) - p * (q - 1)) := by
    rw [secondApproachT1_def]
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    have hcoeff_nn : 0 ≤ p * (q - 1) * β * (s₁ / s₂) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp0.le hq1.le) hβ.1.le) (div_nonneg hs₁.1.le hs₂.1.le)
    linarith [mul_le_mul_of_nonneg_left hmelas_q hcoeff_nn]
  have hT1_rhs_eq :
      ((p - q) * (β + 1) * s₁ - p * (β + 1) ^ q * (s₁ / s₂) +
        p * (q - 1) * β * (s₁ / s₂) *
          (((β + 1) / β) * (((β + 1) ^ (q - 1) - s₂) / (q - 1)))) /
        (q * (p - 1) * (β + 1) - p * (q - 1)) =
      -((q / (q * (p - 1) * (β + 1) - p * (q - 1))) * (β + 1) * s₁) := by
    have hβ_split : (β + 1) ^ q = (β + 1) * (β + 1) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      exact (Real.rpow_add hβ1 1 (q - 1)).trans (by rw [Real.rpow_one])
    rw [hβ_split]
    field_simp [hG_pos.ne', hβ.1.ne', hq1.ne', hs₂.1.ne']
    ring
  rw [hT1_rhs_eq] at hT1_le
  have ht2_spec := secondApproachRoot_spec hq hpq hs₁.1 hs₂.1 hrel hs₂.2 hβ_Icc
  have ht1_spec := auxHbeta_firstApproachRoot hq hpq hs₁ hβ
  rw [auxHbeta_def, coeffAbeta_def] at ht1_spec
  set G := q * (p - 1) * (β + 1) - p * (q - 1)
  have hβq_pos : 0 < (β + 1) ^ q := Real.rpow_pos_of_pos hβ1 q
  have haux_t2 : (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤
      auxHbeta p q β (secondApproachRoot p q s₁ s₂ β) := by
    rw [auxHbeta_def, coeffAbeta_def]
    have hmul := mul_le_mul_of_nonneg_left hT1_le (div_pos hG_pos (mul_pos hp0 hβq_pos)).le
    have hL : (G / (p * (β + 1) ^ q)) *
        (secondApproachRoot p q s₁ s₂ β ^ p -
          (p * (β + 1) ^ q / G) * secondApproachRoot p q s₁ s₂ β ^ (p - q)) =
        (G / (p * (β + 1) ^ q)) * secondApproachRoot p q s₁ s₂ β ^ p -
          secondApproachRoot p q s₁ s₂ β ^ (p - q) := by
      field_simp [hG_pos.ne', hp0.ne', hβq_pos.ne']
    have hR : (G / (p * (β + 1) ^ q)) * (-((q / G) * (β + 1) * s₁)) =
        -((q / p) * (s₁ / (β + 1) ^ (q - 1))) := by
      have hβ_split : (β + 1) ^ q = (β + 1) * (β + 1) ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring]
        exact (Real.rpow_add hβ1 1 (q - 1)).trans (by rw [Real.rpow_one])
      have hβq1_ne : (β + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 (q - 1)).ne'
      rw [hβ_split]; field_simp [hG_pos.ne', hp0.ne', hβ1.ne', hβq1_ne]
    linarith [congrArg (fun u ↦ (G / (p * (β + 1) ^ q)) * u) ht2_spec]
  exact (le_firstApproachRoot_iff hq hpq hs₁ hβ ht2_ge1).mpr haux_t2

/-- Comparison with the two-variable Melas constant (line 400): under
`0 < s₁`, `0 < s₂ < 1`, and `s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)`,
`1 < secondApproachOptRoot p q s₁ s₂ ∧ secondApproachOptRoot p q s₁ s₂ ≤ Real.melasOmega p s₁`. -/
theorem secondApproachOptRoot_le_melasOmega {p q s₁ s₂ : ℝ} (hq : 1 < q) (hpq : q < p)
    (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1)) (hs₂ : s₂ < 1) :
    1 < secondApproachOptRoot p q s₁ s₂ ∧
      secondApproachOptRoot p q s₁ s₂ ≤ Real.melasOmega p s₁ := by
  have hp : 1 < p := hq.trans hpq
  have hs₁_lt1 : s₁ < 1 := secondApproach_s1_lt_one hq hpq hs₂_pos hrel hs₂
  have hleast := isLeast_secondApproachRoot_Icc hq hpq hs₁ hs₂_pos hrel hs₂.le
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := hleast.1
  have hgt1 : 1 < secondApproachOptRoot p q s₁ s₂ := by
    rw [← hβ₀_eq]
    exact secondApproachRoot_gt_one hq hpq hs₁ hs₂_pos hrel hs₂ hβ₀_mem
  obtain ⟨hω_mem, hω_eq⟩ := firstApproachRoot_at_melasOmega_sub_one hq hpq ⟨hs₁, hs₁_lt1⟩
  have hle_opt : secondApproachOptRoot p q s₁ s₂ ≤
      secondApproachRoot p q s₁ s₂ (Real.melasOmega p s₁ - 1) :=
    hleast.2 ⟨Real.melasOmega p s₁ - 1, Ioo_subset_Icc_self hω_mem, rfl⟩
  have hle_first := secondApproachRoot_le_firstApproachRoot hq hpq ⟨hs₁, hs₁_lt1.le⟩
    ⟨hs₂_pos, hs₂.le⟩ hrel hω_mem
  rw [hω_eq] at hle_first
  exact ⟨hgt1, hle_opt.trans hle_first⟩

/-! ### Headline Theorem (`\label{eq:3p20}`, Lines 124–130 & 655–662) -/

/-- **Main Theorem (`\label{eq:3p20}`, dimensionless `(s₁, s₂)` formulation)**: for `1 < q < p`,
`0 < κ`, and any nonnegative antitone `h ∈ L^p((0, κ])` whose moment ratios
`s₁ = (∫ h) ^ p / (κ ^ (p - 1) * ∫ h ^ p)` and `s₂ = (∫ h) ^ q / (κ ^ (q - 1) * ∫ h ^ q)` satisfy
`0 < s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ < 1`, the optimal constant `t(s₁, s₂) = secondApproachOptRoot`
satisfies:
1. `∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ t(s₁, s₂) ^ p * ∫ t in Ioc 0 κ, h t ^ p`;
2. `t(s₁, s₂) = min {t(β) | β ∈ [0, 1 / (p - 1)]}`;
3. `t(s₁, s₂)` is the greatest element of `{t ∈ [1, t(0)] | F_{s₁,s₂}(t) ≤ 0}`;
4. `1 < t(s₁, s₂) ≤ ω_p(s₁)`. -/
theorem integral_rpow_hardyAvg_le_secondApproachOptRoot_of_ratios {κ p q : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t)
    (hy_pos : 0 < ∫ t in Ioc 0 κ, h t ^ q)
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p)
    (hs_rpow : ((∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)) ^
        ((q - 1) / (p - 1)) ≤
      (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q))
    (hs₂_lt1 : (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q) < 1) :
    let s₁ := (∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)
    let s₂ := (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)
    let tOpt := secondApproachOptRoot p q s₁ s₂
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ tOpt ^ p * ∫ t in Ioc 0 κ, h t ^ p ∧
      IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1))) tOpt ∧
      IsGreatest {t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0) | secondApproachF p q s₁ s₂ t ≤ 0}
        tOpt ∧
      1 < tOpt ∧ tOpt ≤ Real.melasOmega p s₁ := by
  intro s₁ s₂ tOpt
  have hs₁_pos : 0 < s₁ :=
    div_pos (Real.rpow_pos_of_pos hx_pos p) (mul_pos (Real.rpow_pos_of_pos hκ (p - 1)) hz_pos)
  have hs₂_pos : 0 < s₂ :=
    div_pos (Real.rpow_pos_of_pos hx_pos q) (mul_pos (Real.rpow_pos_of_pos hκ (q - 1)) hy_pos)
  have hrel : s₁ ^ (q - 1) ≤ s₂ ^ (p - 1) :=
    (secondApproach_ratio_rpow_le_iff hq hqp hs₁_pos hs₂_pos).mp hs_rpow
  have hleast := isLeast_secondApproachRoot_Icc hq hqp hs₁_pos hs₂_pos hrel hs₂_lt1.le
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := hleast.1
  have hbound := integral_rpow_hardyAvg_le_secondApproachRoot hκ hq hqp hβ₀_mem hh_nn hh_anti
    hp_int hx_pos hy_pos hz_pos hrel
  dsimp only [s₁, s₂, tOpt] at hbound ⊢
  rw [hβ₀_eq] at hbound
  obtain ⟨hgt1, hle_ω⟩ := secondApproachOptRoot_le_melasOmega hq hqp hs₁_pos hs₂_pos hrel hs₂_lt1
  exact ⟨hbound, hleast,
    isGreatest_secondApproachF_nonpos hq hqp hs₁_pos hs₂_pos hrel hs₂_lt1, hgt1, hle_ω⟩

/-- **Main Theorem (`\label{eq:3p20}`, lines 124–130 & 655–662, triple-moment `(x, y, z)` form)**:
for `1 < q < p`, `0 < κ` (in particular `κ ∈ (0, 1]`), and any nonnegative antitone
`h ∈ L^p((0, κ])` with `∫ h = x`, `∫ h ^ q = y`, `∫ h ^ p = z` satisfying
`0 < x ^ q / κ ^ (q - 1) < y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))`, setting
`s₁ = x ^ p / (κ ^ (p - 1) * z)`, `s₂ = x ^ q / (κ ^ (q - 1) * y)`, and
`t(s₁, s₂) = secondApproachOptRoot p q s₁ s₂`:
1. `∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ t(s₁, s₂) ^ p * ∫ t in Ioc 0 κ, h t ^ p`;
2. `t(s₁, s₂) = min {t(β) | β ∈ [0, 1 / (p - 1)]}`;
3. `t(s₁, s₂)` is the greatest element of `{t ∈ [1, t(0)] | F_{s₁,s₂}(t) ≤ 0}`;
4. `1 < t(s₁, s₂) ≤ ω_p(s₁)`. -/
theorem integral_rpow_hardyAvg_le_secondApproachOptRoot {κ p q x y z : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hx : ∫ t in Ioc 0 κ, h t = x) (hy : ∫ t in Ioc 0 κ, h t ^ q = y)
    (hz : ∫ t in Ioc 0 κ, h t ^ p = z)
    (hxq_pos : 0 < x ^ q / κ ^ (q - 1))
    (hxy : x ^ q / κ ^ (q - 1) < y)
    (hyz : y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) :
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    let tOpt := secondApproachOptRoot p q s₁ s₂
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ tOpt ^ p * ∫ t in Ioc 0 κ, h t ^ p ∧
      IsLeast (secondApproachRoot p q s₁ s₂ '' Icc 0 (1 / (p - 1))) tOpt ∧
      IsGreatest {t ∈ Icc 1 (secondApproachRoot p q s₁ s₂ 0) | secondApproachF p q s₁ s₂ t ≤ 0}
        tOpt ∧
      1 < tOpt ∧ tOpt ≤ Real.melasOmega p s₁ := by
  intro s₁ s₂ tOpt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans hqp
  have hκq1 : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ (q - 1)
  have hxq : 0 < x ^ q := (div_pos_iff_of_pos_right hκq1).mp hxq_pos
  have hx_nn : 0 ≤ x := hx ▸ setIntegral_nonneg measurableSet_Ioc hh_nn
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_nn with rfl | hpos
    · rw [Real.zero_rpow hq0.ne'] at hxq; exact False.elim (lt_irrefl 0 hxq)
    · exact hpos
  have hy_pos : 0 < y := hxq_pos.trans hxy
  have hz_nn : 0 ≤ z := hz ▸ setIntegral_nonneg measurableSet_Ioc
    fun t ht ↦ Real.rpow_nonneg (hh_nn t ht) p
  have hz_pos : 0 < z := by
    rcases eq_or_lt_of_le hz_nn with rfl | hpos
    · rw [Real.zero_rpow (div_pos (sub_pos.mpr hq) (sub_pos.mpr (hq.trans hqp))).ne',
        mul_zero] at hyz
      linarith
    · exact hpos
  obtain ⟨_, hle_rpow, hs₂_lt1⟩ :=
    (secondApproach_moment_domain_iff hq hqp hκ hx_pos hy_pos hz_pos).mp ⟨hxq_pos, hxy, hyz⟩
  have hmain := integral_rpow_hardyAvg_le_secondApproachOptRoot_of_ratios hκ hq hqp hh_nn hh_anti
    hp_int (hx.symm ▸ hx_pos) (hy.symm ▸ hy_pos) (hz.symm ▸ hz_pos)
    (by rw [hx, hy, hz]; exact hle_rpow)
    (by rw [hx, hy]; exact hs₂_lt1)
  dsimp only [s₁, s₂, tOpt] at hmain ⊢
  rw [hx, hy, hz] at hmain
  exact ⟨(hz ▸ hmain.1 : ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      secondApproachOptRoot p q (x ^ p / (κ ^ (p - 1) * z)) (x ^ q / (κ ^ (q - 1) * y)) ^ p *
        ∫ t in Ioc 0 κ, h t ^ p),
    hmain.2⟩

/-! ### Joint Non-Vacuity Witness on `(0, 1]` -/

/-- Concrete intended-domain non-vacuity witness for
`integral_rpow_hardyAvg_le_secondApproachOptRoot`:
on `(0, 1]` (`κ = 1`) with exponents `p = 8` and `q = 2`, the non-increasing two-step profile
`h(t) = 3` on `(0, 1 / 2]` and `h(t) = 1` on `(1 / 2, 1]` satisfies **all** hypotheses of the
headline theorem simultaneously, with moments `x = 2`, `y = 5`, `z = 3281`, and dimensionless
ratios `s₁ = 256 / 3281`, `s₂ = 4 / 5`. -/
theorem secondApproach_twoStep_joint_witness :
    let h : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 3 else 1
    let κ : ℝ := 1
    let p : ℝ := 8
    let q : ℝ := 2
    let x : ℝ := ∫ t in Ioc 0 κ, h t
    let y : ℝ := ∫ t in Ioc 0 κ, h t ^ q
    let z : ℝ := ∫ t in Ioc 0 κ, h t ^ p
    let s₁ := x ^ p / (κ ^ (p - 1) * z)
    let s₂ := x ^ q / (κ ^ (q - 1) * y)
    0 < κ ∧ 1 < q ∧ q < p ∧
      (∀ t ∈ Ioc 0 κ, 0 ≤ h t) ∧ AntitoneOn h (Ioc 0 κ) ∧
      IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ) ∧
      x = 2 ∧ y = 5 ∧ z = 3281 ∧
      0 < x ^ q / κ ^ (q - 1) ∧ x ^ q / κ ^ (q - 1) < y ∧
      y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) ∧
      s₁ = 256 / 3281 ∧ s₂ = 4 / 5 ∧
      ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
        secondApproachOptRoot p q s₁ s₂ ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
  have hκ : (0 : ℝ) < 1 := zero_lt_one
  have hq : (1 : ℝ) < 2 := by norm_num
  have hpq : (2 : ℝ) < 8 := by norm_num
  let h : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 3 else 1
  have hh_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ h t := fun t _ ↦ by
    dsimp only [h]; split_ifs <;> norm_num
  have hh_anti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro a _ b _ hab
    dsimp only [h]; split_ifs with ha hb hb <;> linarith
  have h_step_int : ∀ c₀ c₁ : ℝ,
      ∫ t in Ioc (0 : ℝ) 1, (if t ≤ 1 / 2 then c₀ else c₁) = (c₀ + c₁) / 2 := by
    intro c₀ c₁
    have hsplit : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hi1 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 / 2 then c₀ else c₁) (Ioc (0 : ℝ) (1 / 2)) :=
      (integrableOn_const (C := c₀) (hs := by simp)).congr_fun
        (fun t ht ↦ by split_ifs with hle <;> [rfl; linarith [ht.2]]) measurableSet_Ioc
    have hi2 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 / 2 then c₀ else c₁) (Ioc (1 / 2) 1) :=
      (integrableOn_const (C := c₁) (hs := by simp)).congr_fun
        (fun t ht ↦ by split_ifs with hle <;> [linarith [ht.1]; rfl]) measurableSet_Ioc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
    have h1 : ∫ t in Ioc (0 : ℝ) (1 / 2), (if t ≤ 1 / 2 then c₀ else c₁) =
        ∫ _ in Ioc (0 : ℝ) (1 / 2), c₀ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        split_ifs with hle <;> [rfl; linarith [ht.2]]
    have h2 : ∫ t in Ioc (1 / 2) (1 : ℝ), (if t ≤ 1 / 2 then c₀ else c₁) =
        ∫ _ in Ioc (1 / 2) (1 : ℝ), c₁ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        split_ifs with hle <;> [linarith [ht.1]; rfl]
    rw [h1, h2, setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
      Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
    ring
  have hx_eq : ∫ t in Ioc (0 : ℝ) 1, h t = 2 := by
    rw [h_step_int]; norm_num
  have hy_eq : ∫ t in Ioc (0 : ℝ) 1, h t ^ (2 : ℝ) = 5 := by
    have hfn : (fun t : ℝ ↦ h t ^ (2 : ℝ)) = fun t ↦ if t ≤ 1 / 2 then 9 else 1 := by
      ext t; dsimp only [h]; split_ifs <;> norm_num
    rw [hfn, h_step_int]; norm_num
  have hp_fn : (fun t : ℝ ↦ h t ^ (8 : ℝ)) = fun t ↦ if t ≤ 1 / 2 then 6561 else 1 := by
    ext t
    rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp only [h]; split_ifs <;> norm_num
  have hp_int : IntegrableOn (fun t ↦ h t ^ (8 : ℝ)) (Ioc (0 : ℝ) 1) := by
    rw [hp_fn]
    have hsplit : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hp1 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 / 2 then (6561 : ℝ) else 1)
        (Ioc (0 : ℝ) (1 / 2)) :=
      (integrableOn_const (C := (6561 : ℝ)) (hs := by simp)).congr_fun
        (fun t ht ↦ by split_ifs with hle <;> [rfl; linarith [ht.2]]) measurableSet_Ioc
    have hp2 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 / 2 then (6561 : ℝ) else 1) (Ioc (1 / 2) 1) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
        (fun t ht ↦ by split_ifs with hle <;> [linarith [ht.1]; rfl]) measurableSet_Ioc
    rw [hsplit]
    exact hp1.union hp2
  have hz_eq : ∫ t in Ioc (0 : ℝ) 1, h t ^ (8 : ℝ) = 3281 := by
    rw [hp_fn, h_step_int]; norm_num
  have hxq_pos : 0 < (2 : ℝ) ^ (2 : ℝ) / (1 : ℝ) ^ ((2 : ℝ) - 1) := by norm_num
  have hxy : (2 : ℝ) ^ (2 : ℝ) / (1 : ℝ) ^ ((2 : ℝ) - 1) < 5 := by norm_num
  have hyz : (5 : ℝ) ≤
      (2 : ℝ) ^ (((8 : ℝ) - 2) / ((8 : ℝ) - 1)) * (3281 : ℝ) ^ (((2 : ℝ) - 1) / ((8 : ℝ) - 1)) := by
    have hpow : (5 : ℝ) ^ (7 : ℝ) ≤
        ((2 : ℝ) ^ (((8 : ℝ) - 2) / ((8 : ℝ) - 1)) *
          (3281 : ℝ) ^ (((2 : ℝ) - 1) / ((8 : ℝ) - 1))) ^ (7 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num),
        show (((8 : ℝ) - 2) / ((8 : ℝ) - 1)) * (7 : ℝ) = (6 : ℕ) by norm_num,
        show (((2 : ℝ) - 1) / ((8 : ℝ) - 1)) * (7 : ℝ) = (1 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast,
        show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hback := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rwa [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
      show (7 : ℝ) * (1 / 7) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hback
  have hs₁_eq : (2 : ℝ) ^ (8 : ℝ) / ((1 : ℝ) ^ ((8 : ℝ) - 1) * 3281) = 256 / 3281 := by
    rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hs₂_eq : (2 : ℝ) ^ (2 : ℝ) / ((1 : ℝ) ^ ((2 : ℝ) - 1) * 5) = 4 / 5 := by norm_num
  have hmain := (integral_rpow_hardyAvg_le_secondApproachOptRoot hκ hq hpq hh_nn hh_anti hp_int
    hx_eq hy_eq hz_eq hxq_pos hxy hyz).1
  rw [hz_eq] at hmain
  refine ⟨hκ, hq, hpq, hh_nn, hh_anti, hp_int, hx_eq, hy_eq, hz_eq, ?_⟩
  have hx' : ∫ t in Ioc (0 : ℝ) 1, (if t ≤ 1 / 2 then (3 : ℝ) else 1) = 2 := hx_eq
  have hy' : ∫ t in Ioc (0 : ℝ) 1, (if t ≤ 1 / 2 then (3 : ℝ) else 1) ^ (2 : ℝ) = 5 := hy_eq
  have hz' : ∫ t in Ioc (0 : ℝ) 1, (if t ≤ 1 / 2 then (3 : ℝ) else 1) ^ (8 : ℝ) = 3281 := hz_eq
  rw [hx', hy', hz']
  exact ⟨hxq_pos, hxy, hyz, hs₁_eq, hs₂_eq, hmain⟩

end Papers.arxiv_2312_05498
