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
public import PaperLib.MeasureTheory.Integral.HardyAveraging

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3: A First Approach

This module formalizes Section 3 ("A first approach") of Eleftherios N. Nikolidakis,
*Sharp upper bounds for integral quantities related to the Bellman function of three variables
of the dyadic maximal operator*, arXiv:2312.05498v1.

Starting from the four-term `(p, q, β)` Hardy-averaging inequality (`\label{eq:2p1}`) and the
two-stage Melas `L^q` chain (`\label{eq:2p2}`), substituting the upper `(q, β)` estimate cancels
the intermediate `L^q` moment `y = ∫_{(0, κ]} h^q` (`\label{eq:2p3}`–`\label{eq:2p6}`) and yields
the normalized inequality `h_β((I / z) ^ (1 / p)) ≥ (q / p) * s₁ / (β + 1) ^ (q - 1)`
(`\label{eq:2p7}`–`\label{eq:2p9}`), where `A_β = coeffAbeta p q β` and
`h_β(y) = auxHbeta p q β y = y ^ (p - q) - A_β * y ^ p`. Differentiating `β ↦ A_β` shows that
`A_β > (p - q) / p` for `β ∈ (0, 1 / (p - 1)]`, which makes `h_β` strictly decreasing on `[1, ∞)`
with `lim_{y → +∞} h_β(y) = -∞` (`\label{eq:2p10}`–`\label{eq:2p11}`). Together with Lemma 3.1
(`\label{lem:2p1}`, `\label{eq:2p17}`–`\label{eq:2p19}`), this yields a unique implicit root
`t₁(β) = firstApproachRoot p q s₁ β ≥ 1` (`\label{eq:2p12}`), proves the parameterized `L^p` bound
`∫_{(0, κ]} (hardyAvg h)^p ≤ t₁(β)^p * ∫_{(0, κ]} h^p` (`\label{eq:2p13}`), identifies the unique
minimizer `t₁(ω_p(s₁) - 1) = ω_p(s₁)` (`\label{eq:2p14}`–`\label{eq:2p16}`), and recovers the
sharp Melas `L^p` bound (`\label{eq:2p20}`).

## Main declarations

- `Papers.«arxiv-2312.05498».coeffAbeta`, `coeffAbeta_def`, `coeffAbeta_eq_sum`,
  `coeffAbeta_zero`, `hasDerivAt_coeffAbeta`, `continuousOn_coeffAbeta`, `strictMonoOn_coeffAbeta`,
  `coeffAbeta_gt_atZero`, `coeffAbeta_pos`: the coefficient `A_β` (`\label{eq:2p9}`), its two-term
  decomposition, derivative, and strict monotonicity on `[0, 1 / (p - 1)]`.
- `Papers.«arxiv-2312.05498».auxHbeta`, `auxHbeta_def`, `auxHbeta_one`,
  `hasDerivAt_auxHbeta`, `continuousOn_auxHbeta_Ici`, `strictAntiOn_auxHbeta`,
  `tendsto_auxHbeta_atTop_atBot`: the auxiliary profile `h_β(y) = y ^ (p - q) - A_β * y ^ p`, its
  derivative (`\label{eq:2p10}`–`\label{eq:2p11}`), strict decrease on `[1, ∞)`, and `-∞` limit.
- `Papers.«arxiv-2312.05498».hardyAvg_two_stage_melas_chain`,
  `hardyAvg_melas_rhs_eq_at_minimizer`: the two-stage `L^q` Melas chain (`\label{eq:2p2}`) and
  attainment of its minimum at `β = ω_q(s₂) - 1`.
- `Papers.«arxiv-2312.05498».hardyAvg_firstApproach_substituted_ineq`,
  `hardyAvg_firstApproach_holder_ineq`, `hardyAvg_firstApproach_cancelled_ineq`,
  `hardyAvg_firstApproach_ratio_ineq`, `hardyAvg_firstApproach_auxHbeta_ge`: the Section 3 chain of
  integral inequalities (`\label{eq:2p3}`–`\label{eq:2p8}`).
- `Papers.«arxiv-2312.05498».melasOmega_firstApproach_ineq`,
  `melasOmega_firstApproach_lt_of_ne`, `melasOmega_firstApproach_eq_iff`,
  `auxHbeta_melasOmega_at_sub_one`: Lemma 3.1 (`\label{lem:2p1}`,
  `\label{eq:2p17}`–`\label{eq:2p19}`) and equality characterization at `β = ω_p(s₁) - 1`.
- `Papers.«arxiv-2312.05498».existsUnique_firstApproachRoot`, `firstApproachRoot`,
  `firstApproachRoot_def`, `one_le_firstApproachRoot`, `auxHbeta_firstApproachRoot`,
  `eq_firstApproachRoot_iff`, `le_firstApproachRoot_iff`: unique existence and inversion API for
  `t₁(β)` (`\label{eq:2p12}`).
- `Papers.«arxiv-2312.05498».integral_rpow_hardyAvg_le_firstApproachRoot`,
  `firstApproachRoot_at_melasOmega_sub_one`, `melasOmega_le_firstApproachRoot`,
  `melasOmega_lt_firstApproachRoot_of_ne`, `isLeast_firstApproachRoot_image`,
  `integral_rpow_hardyAvg_le_melasOmega_firstApproach`, `integral_rpow_hardyAvg_le_melasOmega`:
  the parameterized `L^p` bound (`\label{eq:2p13}`), evaluation and strict global minimum of
  `t₁(β)` at `β₀ = ω_p(s₁) - 1` (`\label{eq:2p14}`–`\label{eq:2p16}`), and the resulting sharp
  Melas `L^p` inequality (`\label{eq:2p20}`).

## Source correspondence

- `\label{sec:2}` (Section 3, "A first approach"):
  - `\label{eq:2p1}`: four-term `(p, q, β)` Hardy-averaging starting inequality on `(0, κ]`.
  - `\label{eq:2p2}`: `hardyAvg_two_stage_melas_chain`, `hardyAvg_melas_rhs_eq_at_minimizer`.
  - `\label{eq:2p3}`: `hardyAvg_firstApproach_substituted_ineq`.
  - `\label{eq:2p4}`, `\label{eq:2p5}`: `hardyAvg_firstApproach_holder_ineq`.
  - `\label{eq:2p6}`: `hardyAvg_firstApproach_cancelled_ineq`.
  - `\label{eq:2p7}`: `hardyAvg_firstApproach_ratio_ineq`.
  - `\label{eq:2p8}`: `hardyAvg_firstApproach_auxHbeta_ge`.
  - `\label{eq:2p9}`: `coeffAbeta`, `coeffAbeta_eq_sum`, `coeffAbeta_zero`,
    `hasDerivAt_coeffAbeta`, `strictMonoOn_coeffAbeta`, `coeffAbeta_gt_atZero`.
  - `\label{eq:2p10}`, `\label{eq:2p11}`: `auxHbeta`, `hasDerivAt_auxHbeta`,
    `strictAntiOn_auxHbeta`, `tendsto_auxHbeta_atTop_atBot`.
  - `\label{eq:2p12}`: `existsUnique_firstApproachRoot`, `firstApproachRoot`,
    `auxHbeta_firstApproachRoot`, `eq_firstApproachRoot_iff`, `le_firstApproachRoot_iff`.
  - `\label{eq:2p13}`: `integral_rpow_hardyAvg_le_firstApproachRoot`.
  - `\label{eq:2p14}`: `auxHbeta_melasOmega_at_sub_one`, `firstApproachRoot_at_melasOmega_sub_one`.
  - `\label{eq:2p15}`, `\label{eq:2p16}`: `melasOmega_le_firstApproachRoot`,
    `melasOmega_lt_firstApproachRoot_of_ne`, `isLeast_firstApproachRoot_image`.
  - `\label{lem:2p1}` (`\label{eq:2p17}`–`\label{eq:2p19}`): `melasOmega_firstApproach_ineq`,
    `melasOmega_firstApproach_lt_of_ne`, `melasOmega_firstApproach_eq_iff`.
  - `\label{eq:2p20}`: `integral_rpow_hardyAvg_le_melasOmega_firstApproach`,
    `integral_rpow_hardyAvg_le_melasOmega`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2312_05498

open MeasureTheory

/-! ### Part 1: The Coefficient `coeffAbeta` and Auxiliary Profile `auxHbeta` -/

private def gDenom (p q β : ℝ) : ℝ :=
  q * (p - 1) * (β + 1) - p * (q - 1)

private lemma gDenom_pos {p q β : ℝ} (hq : 1 < q) (hqp : q < p) (hβ : 0 ≤ β) :
    0 < gDenom p q β := by
  have hsum : gDenom p q β = p * (q - 1) * β + (p - q) * (β + 1) := by dsimp only [gDenom]; ring
  have hp0 : 0 < p := (zero_lt_one.trans hq).trans hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hβ1 : 0 < β + 1 := by linarith
  rw [hsum]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hpq hβ1)

/-- The coefficient `A_β = (q * (p - 1) * (β + 1) - p * (q - 1)) / (p * (β + 1) ^ q)` (`(3.9)`). -/
noncomputable def coeffAbeta (p q β : ℝ) : ℝ :=
  (q * (p - 1) * (β + 1) - p * (q - 1)) / (p * (β + 1) ^ q)

/-- Definitional formula for `coeffAbeta`. -/
theorem coeffAbeta_def (p q β : ℝ) :
    coeffAbeta p q β = (q * (p - 1) * (β + 1) - p * (q - 1)) / (p * (β + 1) ^ q) := rfl

/-- Evaluation of `coeffAbeta` at `β = 0`: `coeffAbeta p q 0 = (p - q) / p`. -/
@[simp, grind =]
theorem coeffAbeta_zero (p q : ℝ) : coeffAbeta p q 0 = (p - q) / p := by
  rw [coeffAbeta_def, zero_add, Real.one_rpow, mul_one]; ring

/-- Two-term decomposition of `coeffAbeta` (`\label{eq:2p9}`) for `p ≠ 0` and `-1 < β`. -/
theorem coeffAbeta_eq_sum {p q β : ℝ} (hp : p ≠ 0) (hβ : -1 < β) :
    coeffAbeta p q β = ((p - q) / p) / (β + 1) ^ (q - 1) + (q - 1) * β / (β + 1) ^ q := by
  have hβ1 : 0 < β + 1 := by linarith
  have hβq : (β + 1) ^ q = (β + 1) * (β + 1) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    exact (Real.rpow_add hβ1 1 (q - 1)).trans (by rw [Real.rpow_one])
  have hβq1_ne : (β + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 (q - 1)).ne'
  rw [coeffAbeta_def, hβq]; field_simp [hp, hβ1.ne', hβq1_ne]; ring

/-- Exact derivative of `β ↦ coeffAbeta p q β` on `(-1, ∞)`:
`d/dβ coeffAbeta p q β = q * (q - 1) * (p - (p - 1) * (β + 1)) / (p * (β + 1) ^ (q + 1))`. -/
theorem hasDerivAt_coeffAbeta {p q β : ℝ} (hp : p ≠ 0) (hβ : -1 < β) :
    HasDerivAt (coeffAbeta p q)
      (q * (q - 1) * (p - (p - 1) * (β + 1)) / (p * (β + 1) ^ (q + 1))) β := by
  have hβ1 : 0 < β + 1 := by linarith
  have hshift : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id β).add_const 1
  have hnum : HasDerivAt (fun x : ℝ ↦ q * (p - 1) * (x + 1) - p * (q - 1)) (q * (p - 1)) β := by
    simpa only [mul_one, sub_zero] using (hshift.const_mul (q * (p - 1))).sub_const (p * (q - 1))
  have hpow : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ q) (q * (β + 1) ^ (q - 1)) β := by
    simpa only [one_mul] using hshift.rpow_const (p := q) (Or.inl hβ1.ne')
  have hquot : HasDerivAt (coeffAbeta p q)
      ((q * (p - 1) * (p * (β + 1) ^ q) -
          (q * (p - 1) * (β + 1) - p * (q - 1)) * (p * (q * (β + 1) ^ (q - 1)))) /
        (p * (β + 1) ^ q) ^ 2) β :=
    hnum.div (hpow.const_mul p) (mul_ne_zero hp (Real.rpow_pos_of_pos hβ1 q).ne')
  refine hquot.congr_deriv ?_
  have hq_split : (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    exact Real.rpow_add_one hβ1.ne' (q - 1)
  have hq1_split : (β + 1) ^ (q + 1) = (β + 1) ^ (q - 1) * (β + 1) * (β + 1) := by
    rw [Real.rpow_add_one hβ1.ne' q, hq_split]
  have hβq1_ne : (β + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 (q - 1)).ne'
  rw [hq_split, hq1_split]
  field_simp [hp, hβ1.ne', hβq1_ne]; ring

/-- Continuity of `β ↦ coeffAbeta p q β` on `(-1, ∞)`. -/
theorem continuousOn_coeffAbeta {p q : ℝ} (hp : p ≠ 0) :
    ContinuousOn (coeffAbeta p q) (Ioi (-1)) :=
  fun _ hβ ↦ (hasDerivAt_coeffAbeta hp hβ).continuousAt.continuousWithinAt

/-- Strict monotonicity of `β ↦ coeffAbeta p q β` on `[0, 1 / (p - 1)]` for `1 < q < p`
(lines 264–274). -/
theorem strictMonoOn_coeffAbeta {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (coeffAbeta p q) (Icc 0 (1 / (p - 1))) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / (p - 1)))
    (f' := fun β ↦ q * (q - 1) * (p - (p - 1) * (β + 1)) / (p * (β + 1) ^ (q + 1)))
    ((continuousOn_coeffAbeta hp0.ne').mono fun β hβ ↦ show -1 < β by linarith [hβ.1]) ?_ ?_
  · intro β hβ; rw [interior_Icc] at hβ
    exact (hasDerivAt_coeffAbeta hp0.ne' (by linarith [hβ.1])).hasDerivWithinAt
  · intro β hβ; rw [interior_Icc] at hβ
    have hβ1 : 0 < β + 1 := by linarith [hβ.1]
    have hlin_pos : 0 < p - (p - 1) * (β + 1) := by linarith [(lt_div_iff₀' hp1).mp hβ.2]
    have hpow_pos : 0 < (β + 1) ^ (q + 1) := Real.rpow_pos_of_pos hβ1 (q + 1)
    positivity

/-- Lower bound `coeffAbeta p q β > (p - q) / p` for `1 < q < p` and `β ∈ (0, 1 / (p - 1)]`. -/
theorem coeffAbeta_gt_atZero {p q β : ℝ} (hq : 1 < q) (hqp : q < p) (hβ : β ∈ Ioc 0 (1 / (p - 1))) :
    (p - q) / p < coeffAbeta p q β := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  rw [← coeffAbeta_zero p q]
  exact strictMonoOn_coeffAbeta hq hqp ⟨le_rfl, by positivity⟩ ⟨hβ.1.le, hβ.2⟩ hβ.1

/-- Strict positivity of `coeffAbeta p q β` for `1 < q < p` and `0 ≤ β`. -/
theorem coeffAbeta_pos {p q β : ℝ} (hq : 1 < q) (hqp : q < p) (hβ : 0 ≤ β) :
    0 < coeffAbeta p q β :=
  div_pos (gDenom_pos hq hqp hβ) (mul_pos ((zero_lt_one.trans hq).trans hqp)
    (Real.rpow_pos_of_pos (by linarith) q))

/-- The auxiliary Section 3 profile `h_β(y) = y ^ (p - q) - coeffAbeta p q β * y ^ p`. -/
noncomputable def auxHbeta (p q β y : ℝ) : ℝ := y ^ (p - q) - coeffAbeta p q β * y ^ p

/-- Definitional formula for `auxHbeta`. -/
theorem auxHbeta_def (p q β y : ℝ) : auxHbeta p q β y = y ^ (p - q) - coeffAbeta p q β * y ^ p :=
  rfl

/-- Evaluation of `auxHbeta` at `y = 1`: `auxHbeta p q β 1 = 1 - coeffAbeta p q β`. -/
@[simp, grind =]
theorem auxHbeta_one (p q β : ℝ) : auxHbeta p q β 1 = 1 - coeffAbeta p q β := by
  simp [auxHbeta_def]

/-- Exact derivative of `y ↦ auxHbeta p q β y` for `y > 0` (`\label{eq:2p10}`):
`h_β'(y) = (p - q) * y ^ (p - q - 1) - coeffAbeta p q β * p * y ^ (p - 1)`. -/
theorem hasDerivAt_auxHbeta (p q β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (auxHbeta p q β)
      ((p - q) * y ^ (p - q - 1) - coeffAbeta p q β * p * y ^ (p - 1)) y := by
  have hsub : HasDerivAt (auxHbeta p q β)
      ((p - q) * y ^ (p - q - 1) - coeffAbeta p q β * (p * y ^ (p - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (coeffAbeta p q β))
  exact hsub.congr_deriv (by ring)

/-- Continuity of `y ↦ auxHbeta p q β y` on `[0, ∞)` when `0 ≤ q ≤ p`. -/
theorem continuousOn_auxHbeta_Ici {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (β : ℝ) :
    ContinuousOn (auxHbeta p q β) (Ici 0) :=
  ((Real.continuous_rpow_const (sub_nonneg.mpr hqp)).continuousOn).sub
    (continuousOn_const.mul (Real.continuous_rpow_const (hq0.trans hqp)).continuousOn)

/-- Strict decrease of `auxHbeta p q β` on `[1, ∞)` for `1 < q < p` and `β ∈ (0, 1 / (p - 1)]`
(`\label{eq:2p10}`–`\label{eq:2p11}`, lines 253–275 and line 582). -/
theorem strictAntiOn_auxHbeta {p q β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hβ : β ∈ Ioc 0 (1 / (p - 1))) :
    StrictAntiOn (auxHbeta p q β) (Ici 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans hqp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hpA_gt : p - q < coeffAbeta p q β * p :=
    (div_lt_iff₀ hp0).mp (coeffAbeta_gt_atZero hq hqp hβ)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (f' := fun y ↦ (p - q) * y ^ (p - q - 1) - coeffAbeta p q β * p * y ^ (p - 1))
    ((continuousOn_auxHbeta_Ici hq0.le hqp.le β).mono (Ici_subset_Ici.mpr zero_le_one)) ?_ ?_
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_auxHbeta p q β (zero_lt_one.trans hy)).hasDerivWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hy_split : y ^ (p - q - 1) = y ^ (p - 1) * y ^ (-q) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have hynq_le : y ^ (-q) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hy.le (neg_nonpos.mpr hq0.le)
    rw [show (p - q) * y ^ (p - q - 1) - coeffAbeta p q β * p * y ^ (p - 1) =
      y ^ (p - 1) * ((p - q) * y ^ (-q) - coeffAbeta p q β * p) by rw [hy_split]; ring]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy0 (p - 1)) (by nlinarith)

/-- Asymptotic behavior `lim_{y → +∞} auxHbeta p q β y = -∞` for `1 < q < p` and `0 ≤ β`
(line 275 and line 393). -/
theorem tendsto_auxHbeta_atTop_atBot {p q β : ℝ} (hq : 1 < q) (hqp : q < p) (hβ : 0 ≤ β) :
    Tendsto (auxHbeta p q β) atTop atBot := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans hqp
  have hcongr : auxHbeta p q β =ᶠ[atTop] fun y : ℝ ↦ y ^ p * (y ^ (-q) - coeffAbeta p q β) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [auxHbeta_def, show y ^ (p - q) = y ^ p * y ^ (-q) by rw [sub_eq_add_neg, Real.rpow_add hy]]
    ring
  refine Tendsto.congr' hcongr.symm ?_
  have htend_neg : Tendsto (fun y : ℝ ↦ y ^ (-q) - coeffAbeta p q β) atTop
      (𝓝 (-coeffAbeta p q β)) := by
    simpa only [zero_sub] using (tendsto_rpow_neg_atTop hq0).sub tendsto_const_nhds
  exact Filter.Tendsto.atTop_mul_neg (neg_lt_zero.mpr (coeffAbeta_pos hq hqp hβ))
    (tendsto_rpow_atTop hp0) htend_neg

/-! ### Part 2: Lemma 3.1 and Implicit Root `firstApproachRoot` (`t₁(β)`) -/

private lemma melasOmega_firstApproach_diff_identity {p q lam β : ℝ}
    (hp : p ≠ 0) (hlam : 0 < lam) (hβ1 : 0 < β + 1) :
    (β + 1) ^ (q - 1) *
        (auxHbeta p q β lam - (q / p) * (Real.melasFunc p lam / (β + 1) ^ (q - 1))) =
      lam ^ (p - q) * (β + 1) ^ (q - 1) * (1 - Real.melasFunc q (lam / (β + 1))) := by
  rw [auxHbeta_def, coeffAbeta_def, Real.melasFunc_def, Real.melasFunc_def,
    Real.div_rpow hlam.le hβ1.le, Real.div_rpow hlam.le hβ1.le]
  have hβq_eq : (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    exact Real.rpow_add_one hβ1.ne' (q - 1)
  have hβq1_ne : (β + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 (q - 1)).ne'
  have hlam_p : lam ^ p = lam ^ (p - q) * lam ^ q := by rw [← Real.rpow_add hlam]; congr 1; ring
  have hlam_p1 : lam ^ (p - 1) = lam ^ (p - q) * lam ^ (q - 1) := by
    rw [← Real.rpow_add hlam]; congr 1; ring
  rw [hβq_eq, hlam_p, hlam_p1]
  field_simp [hp, hβ1.ne', hβq1_ne]; ring

/-- **Lemma 3.1** (`\label{lem:2p1}`, `\label{eq:2p17}`): for `1 < q < p`, `s₁ ∈ (0, 1]`, and
`β ∈ (0, 1 / (p - 1))`,
`(q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤ auxHbeta p q β (Real.melasOmega p s₁)`. -/
theorem melasOmega_firstApproach_ineq {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤ auxHbeta p q β (Real.melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hs₁_Icc : s₁ ∈ Icc 0 1 := ⟨hs₁.1.le, hs₁.2⟩
  set lam : ℝ := Real.melasOmega p s₁
  have hlam_pos : 0 < lam := zero_lt_one.trans_le (Real.one_le_melasOmega hp hs₁_Icc)
  have hβ1_pos : 0 < β + 1 := by linarith [hβ.1]
  have hβq1_pos : 0 < (β + 1) ^ (q - 1) := Real.rpow_pos_of_pos hβ1_pos (q - 1)
  have hid := melasOmega_firstApproach_diff_identity (q := q) hp0.ne' hlam_pos hβ1_pos
  rw [Real.melasFunc_melasOmega hp hs₁_Icc] at hid
  have h_prod_nn := mul_nonneg (mul_nonneg (Real.rpow_nonneg hlam_pos.le (p - q)) hβq1_pos.le)
    (sub_nonneg.mpr (Real.melasFunc_le_one hq (div_pos hlam_pos hβ1_pos)))
  rw [← hid] at h_prod_nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h_prod_nn hβq1_pos)

/-- Strict inequality in **Lemma 3.1** (`\label{lem:2p1}`) when `β ≠ Real.melasOmega p s₁ - 1`. -/
theorem melasOmega_firstApproach_lt_of_ne {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) (hne : β ≠ Real.melasOmega p s₁ - 1) :
    (q / p) * (s₁ / (β + 1) ^ (q - 1)) < auxHbeta p q β (Real.melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hs₁_Icc : s₁ ∈ Icc 0 1 := ⟨hs₁.1.le, hs₁.2⟩
  set lam : ℝ := Real.melasOmega p s₁
  have hlam_pos : 0 < lam := zero_lt_one.trans_le (Real.one_le_melasOmega hp hs₁_Icc)
  have hβ1_pos : 0 < β + 1 := by linarith [hβ.1]
  have hβq1_pos : 0 < (β + 1) ^ (q - 1) := Real.rpow_pos_of_pos hβ1_pos (q - 1)
  have hratio_ne : lam / (β + 1) ≠ 1 := fun h1 ↦
    hne (by linarith [(div_eq_one_iff_eq hβ1_pos.ne').mp h1])
  have hid := melasOmega_firstApproach_diff_identity (q := q) hp0.ne' hlam_pos hβ1_pos
  rw [Real.melasFunc_melasOmega hp hs₁_Icc] at hid
  have h_prod_pos := mul_pos (mul_pos (Real.rpow_pos_of_pos hlam_pos (p - q)) hβq1_pos)
    (sub_pos.mpr (Real.melasFunc_lt_one_of_ne hq (div_pos hlam_pos hβ1_pos) hratio_ne))
  rw [← hid] at h_prod_pos
  exact sub_pos.mp (pos_of_mul_pos_right h_prod_pos hβq1_pos.le)

/-- Exact identity `(3.14)` (`\label{eq:2p14}`) at `β₀ = Real.melasOmega p s₁ - 1` for
`1 < q < p` and `s₁ ∈ [0, 1]`. -/
theorem auxHbeta_melasOmega_at_sub_one {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Icc 0 1) :
    auxHbeta p q (Real.melasOmega p s₁ - 1) (Real.melasOmega p s₁) =
      (q / p) * (s₁ / (Real.melasOmega p s₁ - 1 + 1) ^ (q - 1)) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hlam_pos : 0 < Real.melasOmega p s₁ := zero_lt_one.trans_le (Real.one_le_melasOmega hp hs₁)
  have hid := melasOmega_firstApproach_diff_identity (q := q) hp0.ne' hlam_pos
    (by rwa [sub_add_cancel] : 0 < Real.melasOmega p s₁ - 1 + 1)
  rw [Real.melasFunc_melasOmega hp hs₁, sub_add_cancel, div_self hlam_pos.ne',
    Real.melasFunc_one, sub_self, mul_zero] at hid
  rw [sub_add_cancel]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left
    (Real.rpow_pos_of_pos hlam_pos (q - 1)).ne')

/-- Equality characterization in **Lemma 3.1** (`\label{lem:2p1}`). -/
theorem melasOmega_firstApproach_eq_iff {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    (q / p) * (s₁ / (β + 1) ^ (q - 1)) = auxHbeta p q β (Real.melasOmega p s₁) ↔
      β = Real.melasOmega p s₁ - 1 := by
  refine ⟨fun heq ↦ by_contra fun hne ↦
    (melasOmega_firstApproach_lt_of_ne hq hqp hs₁ hβ hne).ne heq, ?_⟩
  rintro rfl; exact (auxHbeta_melasOmega_at_sub_one hq hqp ⟨hs₁.1.le, hs₁.2⟩).symm

/-- Existence and uniqueness of the implicit Section 3 root `t₁(β) ≥ 1` (`\label{eq:2p12}`). -/
theorem existsUnique_firstApproachRoot {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    ∃! t₁ : ℝ, 1 ≤ t₁ ∧ auxHbeta p q β t₁ = (q / p) * (s₁ / (β + 1) ^ (q - 1)) := by
  have hp : 1 < p := hq.trans hqp; have hq0 : 0 < q := zero_lt_one.trans hq
  set L : ℝ := (q / p) * (s₁ / (β + 1) ^ (q - 1))
  have h_one_le_omega : 1 ≤ Real.melasOmega p s₁ := Real.one_le_melasOmega hp ⟨hs₁.1.le, hs₁.2⟩
  have hanti := strictAntiOn_auxHbeta hq hqp ⟨hβ.1, hβ.2.le⟩
  have hL_le_one : L ≤ auxHbeta p q β 1 := (melasOmega_firstApproach_ineq hq hqp hs₁ hβ).trans
    (hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h_one_le_omega) h_one_le_omega)
  obtain ⟨M, hM_lt, hM_ge1⟩ :=
    (((tendsto_auxHbeta_atTop_atBot hq hqp hβ.1.le).eventually (eventually_lt_atBot L)).and
      (eventually_ge_atTop 1)).exists
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' hM_ge1
    ((continuousOn_auxHbeta_Ici hq0.le hqp.le β).mono fun _ hy ↦ zero_le_one.trans hy.1)
    ⟨hM_lt.le, hL_le_one⟩
  exact ⟨t₁, ⟨ht₁_mem.1, ht₁_eq⟩, fun _ ⟨hw_ge1, hw_eq⟩ ↦
    hanti.injOn (mem_Ici.mpr hw_ge1) (mem_Ici.mpr ht₁_mem.1) (hw_eq.trans ht₁_eq.symm)⟩

/-- The implicit root `t₁(β) = firstApproachRoot p q s₁ β` (`\label{eq:2p12}`), defined as the
unique `t₁ ≥ 1` solving `auxHbeta p q β t₁ = (q / p) * (s₁ / (β + 1) ^ (q - 1))` for `1 < q < p`,
`s₁ ∈ (0, 1]`, and `β ∈ (0, 1 / (p - 1))` (and `0` outside that parameter domain). -/
noncomputable def firstApproachRoot (p q s₁ β : ℝ) : ℝ :=
  if h : 1 < q ∧ q < p ∧ s₁ ∈ Ioc (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) (1 / (p - 1)) then
    Classical.choose (existsUnique_firstApproachRoot h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

/-- Definitional expansion of `firstApproachRoot`. -/
theorem firstApproachRoot_def (p q s₁ β : ℝ) :
    firstApproachRoot p q s₁ β =
      if h : 1 < q ∧ q < p ∧ s₁ ∈ Ioc (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) (1 / (p - 1)) then
        Classical.choose (existsUnique_firstApproachRoot h.1 h.2.1 h.2.2.1 h.2.2.2).exists
      else 0 := rfl

/-- Lower bound `1 ≤ firstApproachRoot p q s₁ β` on the parameter domain (`\label{eq:2p12}`). -/
theorem one_le_firstApproachRoot {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    1 ≤ firstApproachRoot p q s₁ β := by
  have hcond : 1 < q ∧ q < p ∧ s₁ ∈ Ioc 0 1 ∧ β ∈ Ioo 0 (1 / (p - 1)) := ⟨hq, hqp, hs₁, hβ⟩
  simp only [firstApproachRoot_def, hcond]
  exact (Classical.choose_spec (existsUnique_firstApproachRoot hq hqp hs₁ hβ).exists).1

/-- Defining equation `(3.12)` (`\label{eq:2p12}`) for `firstApproachRoot`. -/
theorem auxHbeta_firstApproachRoot {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    auxHbeta p q β (firstApproachRoot p q s₁ β) = (q / p) * (s₁ / (β + 1) ^ (q - 1)) := by
  have hcond : 1 < q ∧ q < p ∧ s₁ ∈ Ioc 0 1 ∧ β ∈ Ioo 0 (1 / (p - 1)) := ⟨hq, hqp, hs₁, hβ⟩
  simp only [firstApproachRoot_def, hcond]
  exact (Classical.choose_spec (existsUnique_firstApproachRoot hq hqp hs₁ hβ).exists).2

/-- Uniqueness characterization of `firstApproachRoot` on `[1, ∞)`. -/
theorem eq_firstApproachRoot_iff {p q s₁ β t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) (ht : 1 ≤ t) :
    t = firstApproachRoot p q s₁ β ↔ auxHbeta p q β t = (q / p) * (s₁ / (β + 1) ^ (q - 1)) :=
  ⟨fun h ↦ h ▸ auxHbeta_firstApproachRoot hq hqp hs₁ hβ, fun heq ↦
    (existsUnique_firstApproachRoot hq hqp hs₁ hβ).unique ⟨ht, heq⟩
      ⟨one_le_firstApproachRoot hq hqp hs₁ hβ, auxHbeta_firstApproachRoot hq hqp hs₁ hβ⟩⟩

/-- Order inversion for `firstApproachRoot` on `[1, ∞)`: for `y ≥ 1`,
`y ≤ firstApproachRoot p q s₁ β ↔ (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤ auxHbeta p q β y`. -/
theorem le_firstApproachRoot_iff {p q s₁ β y : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) (hy : 1 ≤ y) :
    y ≤ firstApproachRoot p q s₁ β ↔
      (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤ auxHbeta p q β y := by
  rw [← auxHbeta_firstApproachRoot hq hqp hs₁ hβ]
  exact ((strictAntiOn_auxHbeta hq hqp ⟨hβ.1, hβ.2.le⟩).le_iff_ge
    (mem_Ici.mpr (one_le_firstApproachRoot hq hqp hs₁ hβ)) (mem_Ici.mpr hy)).symm

/-- Equation `(3.14)` (`\label{eq:2p14}`): for `1 < q < p` and `s₁ ∈ (0, 1)`, the choice
`β₀ = Real.melasOmega p s₁ - 1` lies in `(0, 1 / (p - 1))` and satisfies
`firstApproachRoot p q s₁ (Real.melasOmega p s₁ - 1) = Real.melasOmega p s₁`. -/
theorem firstApproachRoot_at_melasOmega_sub_one {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    Real.melasOmega p s₁ - 1 ∈ Ioo 0 (1 / (p - 1)) ∧
      firstApproachRoot p q s₁ (Real.melasOmega p s₁ - 1) = Real.melasOmega p s₁ := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have homega := Real.melasOmega_mem_Ioo hp hs₁
  have hβ₀_mem : Real.melasOmega p s₁ - 1 ∈ Ioo 0 (1 / (p - 1)) := by
    refine ⟨sub_pos.mpr homega.1, ?_⟩
    have hconj : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; ring
    linarith [homega.2]
  exact ⟨hβ₀_mem, ((eq_firstApproachRoot_iff hq hqp ⟨hs₁.1, hs₁.2.le⟩ hβ₀_mem homega.1.le).mpr
    (auxHbeta_melasOmega_at_sub_one hq hqp ⟨hs₁.1.le, hs₁.2.le⟩)).symm⟩

/-- Non-strict lower bound `Real.melasOmega p s₁ ≤ firstApproachRoot p q s₁ β` for all
`s₁ ∈ (0, 1]` and `β ∈ (0, 1 / (p - 1))` (`\label{eq:2p15}`–`\label{eq:2p16}`). -/
theorem melasOmega_le_firstApproachRoot {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1))) :
    Real.melasOmega p s₁ ≤ firstApproachRoot p q s₁ β :=
  (le_firstApproachRoot_iff hq hqp hs₁ hβ
    (Real.one_le_melasOmega (hq.trans hqp) ⟨hs₁.1.le, hs₁.2⟩)).mpr
    (melasOmega_firstApproach_ineq hq hqp hs₁ hβ)

/-- Strict lower bound `(3.15)` (`\label{eq:2p15}`): for `1 < q < p`, `s₁ ∈ (0, 1]`, and
`β ∈ (0, 1 / (p - 1))` with `β ≠ Real.melasOmega p s₁ - 1`,
`Real.melasOmega p s₁ < firstApproachRoot p q s₁ β`. -/
theorem melasOmega_lt_firstApproachRoot_of_ne {p q s₁ β : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioc 0 1) (hβ : β ∈ Ioo 0 (1 / (p - 1)))
    (hne : β ≠ Real.melasOmega p s₁ - 1) :
    Real.melasOmega p s₁ < firstApproachRoot p q s₁ β := by
  refine lt_of_le_of_ne (melasOmega_le_firstApproachRoot hq hqp hs₁ hβ) fun heq ↦ ?_
  have hval := auxHbeta_firstApproachRoot hq hqp hs₁ hβ
  rw [← heq] at hval
  exact (melasOmega_firstApproach_lt_of_ne hq hqp hs₁ hβ hne).ne hval.symm

/-- Global minimum characterization (`\label{eq:2p15}`): for `1 < q < p` and `s₁ ∈ (0, 1)`,
`Real.melasOmega p s₁` is the least element of
`firstApproachRoot p q s₁ '' Ioo 0 (1 / (p - 1))`. -/
theorem isLeast_firstApproachRoot_image {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    IsLeast (firstApproachRoot p q s₁ '' Ioo 0 (1 / (p - 1))) (Real.melasOmega p s₁) := by
  obtain ⟨hβ₀_mem, hβ₀_eq⟩ := firstApproachRoot_at_melasOmega_sub_one hq hqp hs₁
  refine ⟨⟨Real.melasOmega p s₁ - 1, hβ₀_mem, hβ₀_eq⟩, ?_⟩
  rintro _ ⟨β, hβ_mem, rfl⟩
  exact melasOmega_le_firstApproachRoot hq hqp ⟨hs₁.1, hs₁.2.le⟩ hβ_mem

/-! ### Part 3: Section 3 Integral Inequality Chain (`(3.2)`–`(3.8)`, `(3.13)`, `(3.20)`) -/

section IntegralChain

/-- Positivity of the `L^q` moment and enclosure `(∫ h) ^ q / (κ ^ (q - 1) * ∫ h ^ q) ∈ (0, 1]`
by Hölder's inequality (`1 < q`). -/
lemma moment_ratio_mem_Ioc {κ q : ℝ} {h : ℝ → ℝ} (hκ : 0 < κ) (hq : 1 < q)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hq_int : IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t) :
    0 < ∫ t in Ioc 0 κ, h t ^ q ∧
      (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q) ∈ Ioc 0 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 κ)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 κ) := integrableOn_const (by simp)
  have hwh_int : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * |h t| ^ q) (Ioc 0 κ) :=
    hq_int.congr_fun (fun t ht ↦ by rw [one_mul, abs_of_nonneg (hh_nn t ht)]) measurableSet_Ioc
  have hpm := MeasureTheory.integral_mul_abs_le_weighted_power_mean (μ := volume.restrict (Ioc 0 κ))
    hq.le (Eventually.of_forall fun _ ↦ zero_le_one) h1_int hh_meas hwh_int
  have hLHS : ∫ t in Ioc 0 κ, (1 : ℝ) * |h t| = ∫ t in Ioc 0 κ, h t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [one_mul, abs_of_nonneg (hh_nn t ht)]
  have hW : ∫ _ in Ioc 0 κ, (1 : ℝ) = κ := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hκ.le, smul_eq_mul, mul_one]
  have hRHS_int : ∫ t in Ioc 0 κ, (1 : ℝ) * |h t| ^ q = ∫ t in Ioc 0 κ, h t ^ q :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [one_mul, abs_of_nonneg (hh_nn t ht)]
  rw [hLHS, hW, hRHS_int] at hpm
  have hy_nn : 0 ≤ ∫ t in Ioc 0 κ, h t ^ q :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg (hh_nn t ht) q
  have hpow := Real.rpow_le_rpow hx_pos.le hpm hq0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hy_nn _),
    ← Real.rpow_mul hκ.le, ← Real.rpow_mul hy_nn,
    show (1 - 1 / q) * q = q - 1 by field_simp [hq0.ne'],
    one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hx_q_pos : 0 < (∫ t in Ioc 0 κ, h t) ^ q := Real.rpow_pos_of_pos hx_pos q
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ (q - 1)
  have hprod_pos : 0 < κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q := hx_q_pos.trans_le hpow
  exact ⟨pos_of_mul_pos_right hprod_pos hκ_pos.le, div_pos hx_q_pos hprod_pos,
    (div_le_one hprod_pos).mpr hpow⟩

/-- Pointwise upper bound
`Real.melasOmega q s ^ q ≤ ((β + 1) / β) * (((β + 1) ^ (q - 1) - s) / (q - 1))` for `1 < q`,
`s ∈ (0, 1]`, and `0 < β` (`\label{eq:2p2}`). -/
lemma melasOmega_rpow_le_melas_rhs {q s β : ℝ} (hq : 1 < q)
    (hs : s ∈ Ioc 0 1) (hβ : 0 < β) :
    Real.melasOmega q s ^ q ≤ ((β + 1) / β) * (((β + 1) ^ (q - 1) - s) / (q - 1)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs_Icc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  set w : ℝ := Real.melasOmega q s
  have hw_pos : 0 < w := zero_lt_one.trans_le (Real.one_le_melasOmega hq hs_Icc)
  have hβ1_pos : 0 < β + 1 := by linarith
  have hHq_le : Real.melasFunc q (w / (β + 1)) ≤ 1 :=
    Real.melasFunc_le_one hq (div_pos hw_pos hβ1_pos)
  rw [Real.melasFunc_def, Real.div_rpow hw_pos.le hβ1_pos.le,
    Real.div_rpow hw_pos.le hβ1_pos.le] at hHq_le
  have hβq_pos : 0 < (β + 1) ^ q := Real.rpow_pos_of_pos hβ1_pos q
  have hβq1_pos : 0 < (β + 1) ^ (q - 1) := Real.rpow_pos_of_pos hβ1_pos (q - 1)
  have hβq_eq : (β + 1) ^ q = (β + 1) ^ (q - 1) * (β + 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    exact Real.rpow_add_one hβ1_pos.ne' (q - 1)
  have hmul := mul_le_mul_of_nonneg_left hHq_le hβq_pos.le
  have hL : (β + 1) ^ q *
      (q * (w ^ (q - 1) / (β + 1) ^ (q - 1)) - (q - 1) * (w ^ q / (β + 1) ^ q)) =
      q * (β + 1) * w ^ (q - 1) - (q - 1) * w ^ q := by
    rw [hβq_eq]; field_simp [hβ1_pos.ne', hβq1_pos.ne']
  rw [hL, mul_one, hβq_eq] at hmul
  rw [← Real.melasFunc_melasOmega hq hs_Icc, Real.melasFunc_def]
  have hdiff : ((β + 1) / β) * (((β + 1) ^ (q - 1) - (q * w ^ (q - 1) - (q - 1) * w ^ q)) /
        (q - 1)) - w ^ q =
      ((β + 1) ^ (q - 1) * (β + 1) - (q * (β + 1) * w ^ (q - 1) - (q - 1) * w ^ q)) /
        (β * (q - 1)) := by
    field_simp [hβ.ne', hq1.ne']; ring
  linarith [div_nonneg (show 0 ≤ (β + 1) ^ (q - 1) * (β + 1) -
    (q * (β + 1) * w ^ (q - 1) - (q - 1) * w ^ q) by linarith) (mul_pos hβ hq1).le]

private lemma melas_rhs_eval_at_sub_one {q s : ℝ} (y : ℝ) (hq : 1 < q) (hs : s ∈ Ioo 0 1) :
    let w := Real.melasOmega q s
    (w / (w - 1)) * (((w ^ (q - 1) * y - s * y) / (q - 1))) = w ^ q * y := by
  intro w; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hw_gt1 : 1 < w := Real.one_lt_melasOmega hq ⟨hs.1.le, hs.2⟩
  have hw_pos : 0 < w := zero_lt_one.trans hw_gt1; have hw1_pos : 0 < w - 1 := sub_pos.mpr hw_gt1
  have hs_eq : s = Real.melasFunc q w := (Real.melasFunc_melasOmega hq ⟨hs.1.le, hs.2.le⟩).symm
  rw [hs_eq, Real.melasFunc_def, show w ^ q = w ^ (q - 1) * w by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]; exact Real.rpow_add_one hw_pos.ne' (q - 1)]
  field_simp [hw1_pos.ne', hq1.ne']; ring

/-- Sharp Melas `L^q` inequality on `(0, κ]`: for `1 < q`, `0 < κ`, and a nonnegative antitone
`h ∈ L^q((0, κ])`, `∫ t in Ioc 0 κ, hardyAvg h t ^ q ≤
  Real.melasOmega q ((∫ h) ^ q / (κ ^ (q - 1) * ∫ h ^ q)) ^ q * ∫ t in Ioc 0 κ, h t ^ q`. -/
theorem integral_rpow_hardyAvg_le_melasOmega {κ q : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hq_int : IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ q ≤ Real.melasOmega q
      ((∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ q *
        ∫ t in Ioc 0 κ, h t ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hh_int := MeasureTheory.integrableOn_of_integrableOn_rpow hq hh_nn hh_anti hq_int
  rcases eq_or_lt_of_le (setIntegral_nonneg measurableSet_Ioc hh_nn) with hx0 | hx_pos
  · have hh_ae0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hh_nn t ht) hh_int).mp hx0.symm
    have hy0 : ∫ t in Ioc 0 κ, h t ^ q = 0 :=
      integral_eq_zero_of_ae (hh_ae0.mono fun t ht ↦ by simp [ht, Real.zero_rpow hq0.ne'])
    have hH_ae0 : ∀ᵐ t ∂volume.restrict (Ioc 0 κ), hardyAvg h t ^ q = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_ae := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hh_ae0
      rw [MeasureTheory.hardyAvg_eq_div h ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        integral_eq_zero_of_ae ht_ae, mul_zero, Real.zero_rpow hq0.ne']
    rw [integral_eq_zero_of_ae hH_ae0, hy0, mul_zero]
  · obtain ⟨hy_pos, hs_mem⟩ := moment_ratio_mem_Ioc hκ hq hh_nn hh_anti hq_int hx_pos
    set s : ℝ := (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)
    rcases eq_or_lt_of_le hs_mem.2 with hs_eq1 | hs_lt1
    · have h_κ_rew : κ ^ (-(q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q = ∫ t in Ioc 0 κ, h t ^ q := by
        have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ (q - 1)
        rw [(div_eq_one_iff_eq (mul_pos hκ_pos hy_pos).ne').mp hs_eq1, Real.rpow_neg hκ.le,
          ← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]
      have h_lim : Tendsto (fun β : ℝ ↦ ((β + 1) / β) * (((β + 1) ^ (q - 1) *
          (∫ t in Ioc 0 κ, h t ^ q) - κ ^ (-(q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q) / (q - 1)))
          (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 κ, h t ^ q)) := by
        have hsh : HasDerivAt (fun β : ℝ ↦ β + 1) 1 0 := (hasDerivAt_id 0).add_const 1
        have hderiv : HasDerivAt (fun β : ℝ ↦ (β + 1) ^ (q - 1)) (q - 1) 0 := by
          simpa only [zero_add, Real.one_rpow, mul_one, one_mul] using
            hsh.rpow_const (p := q - 1) (Or.inl (by norm_num : (0 : ℝ) + 1 ≠ 0))
        have hslope : Tendsto (fun β : ℝ ↦ ((β + 1) ^ (q - 1) - 1) / β) (𝓝[>] 0) (𝓝 (q - 1)) := by
          simpa only [zero_add, Real.one_rpow, smul_eq_mul, inv_mul_eq_div] using
            hderiv.tendsto_slope_zero_right
        have hc : ContinuousAt (fun β : ℝ ↦ β + 1) 0 := (continuous_id.add_const 1).continuousAt
        have hfac1 : Tendsto (fun β : ℝ ↦ β + 1) (𝓝[>] 0) (𝓝 1) := by
          simpa only [zero_add] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hcongr_fn : (fun β : ℝ ↦ ((β + 1) / β) * (((β + 1) ^ (q - 1) *
            (∫ t in Ioc 0 κ, h t ^ q) - κ ^ (-(q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q) / (q - 1)))
            =ᶠ[𝓝[>] 0] fun β : ℝ ↦ (β + 1) * (((β + 1) ^ (q - 1) - 1) / β) *
              ((∫ t in Ioc 0 κ, h t ^ q) / (q - 1)) := by
          filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
          rw [h_κ_rew]; field_simp [hβ.ne', hq1.ne']
        refine Tendsto.congr' hcongr_fn.symm ?_
        have hprod := (hfac1.mul hslope).mul_const ((∫ t in Ioc 0 κ, h t ^ q) / (q - 1))
        rwa [show 1 * (q - 1) * ((∫ t in Ioc 0 κ, h t ^ q) / (q - 1)) =
          ∫ t in Ioc 0 κ, h t ^ q by field_simp [hq1.ne']] at hprod
      rw [hs_eq1, Real.melasOmega_one hq, Real.one_rpow, one_mul]
      exact ge_of_tendsto h_lim (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun β hβ ↦
        MeasureTheory.integral_rpow_hardyAvg_le_melas hκ hq hβ hh_nn hh_anti hq_int)
    · have hw1_pos : 0 < Real.melasOmega q s - 1 :=
        sub_pos.mpr (Real.one_lt_melasOmega hq ⟨hs_mem.1.le, hs_lt1⟩)
      have hmelas :=
        MeasureTheory.integral_rpow_hardyAvg_le_melas hκ hq hw1_pos hh_nn hh_anti hq_int
      have hκ_neg : κ ^ (-(q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q = s * ∫ t in Ioc 0 κ, h t ^ q := by
        dsimp only [s]; rw [Real.rpow_neg hκ.le]
        have hκ_ne : κ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (q - 1)).ne'
        field_simp [hκ_ne, hy_pos.ne']
      rw [sub_add_cancel, hκ_neg, melas_rhs_eval_at_sub_one _ hq ⟨hs_mem.1, hs_lt1⟩] at hmelas
      exact hmelas

/-- **Two-stage `L^q` Melas chain `(3.2)`** (`\label{eq:2p2}`, lines 210–214): for `1 < q`, `0 < κ`,
`0 < β`, and nonnegative antitone `h ∈ L^q((0, κ])` with `0 < ∫ t in Ioc 0 κ, h t`, the middle `ω_q`
bound sandwiches `∫ (hardyAvg h) ^ q` and is bounded above by the `(q, β)` expression. -/
theorem hardyAvg_two_stage_melas_chain {κ q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hq_int : IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ))
    (hx_pos : 0 < ∫ t in Ioc 0 κ, h t) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ q ≤ (∫ t in Ioc 0 κ, h t ^ q) * Real.melasOmega q
        ((∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ q ∧
      (∫ t in Ioc 0 κ, h t ^ q) * Real.melasOmega q
          ((∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)) ^ q ≤
        ((β + 1) / β) * (((β + 1) ^ (q - 1) * (∫ t in Ioc 0 κ, h t ^ q) -
          (1 / κ ^ (q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q) / (q - 1)) := by
  obtain ⟨hy_pos, hs_mem⟩ := moment_ratio_mem_Ioc hκ hq hh_nn hh_anti hq_int hx_pos
  refine ⟨by rw [mul_comm]; exact integral_rpow_hardyAvg_le_melasOmega hκ hq hh_nn hh_anti hq_int,
    (mul_le_mul_of_nonneg_left (melasOmega_rpow_le_melas_rhs hq hs_mem hβ) hy_pos.le).trans_eq ?_⟩
  have hκ_ne : κ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (q - 1)).ne'
  have hq1_ne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'; field_simp [hβ.ne', hq1_ne, hκ_ne, hy_pos.ne']

/-- Attainment of the minimum in `(3.2)` (`\label{eq:2p2}`, lines 213–214): when `s₂ ∈ (0, 1)`,
evaluating the right-hand side of `(3.2)` at `β = Real.melasOmega q s₂ - 1 > 0` yields the middle
term `(∫ h ^ q) * Real.melasOmega q s₂ ^ q`. -/
theorem hardyAvg_melas_rhs_eq_at_minimizer {κ q : ℝ} {h : ℝ → ℝ} (hκ : 0 < κ) (hq : 1 < q)
    (hs₂ : (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q) ∈ Ioo 0 1)
    (hy_pos : 0 < ∫ t in Ioc 0 κ, h t ^ q) :
    let s₂ := (∫ t in Ioc 0 κ, h t) ^ q / (κ ^ (q - 1) * ∫ t in Ioc 0 κ, h t ^ q)
    let β := Real.melasOmega q s₂ - 1
    0 < β ∧ ((β + 1) / β) * (((β + 1) ^ (q - 1) * (∫ t in Ioc 0 κ, h t ^ q) -
      (1 / κ ^ (q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q) / (q - 1)) =
        (∫ t in Ioc 0 κ, h t ^ q) * Real.melasOmega q s₂ ^ q := by
  intro s₂ β; refine ⟨sub_pos.mpr (Real.one_lt_melasOmega hq ⟨hs₂.1.le, hs₂.2⟩), ?_⟩
  have h_sub : (1 / κ ^ (q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q = s₂ * ∫ t in Ioc 0 κ, h t ^ q := by
    have hκ_ne : κ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (q - 1)).ne'
    dsimp only [s₂]; field_simp [hκ_ne, hy_pos.ne']
  have hβ_def : β = Real.melasOmega q s₂ - 1 := rfl
  rw [hβ_def, sub_add_cancel, h_sub, melas_rhs_eval_at_sub_one _ hq hs₂, mul_comm]

/-- Integrability and Hölder inequality for `(hardyAvg h) ^ (p - q) * h ^ q` on `(0, κ]`
(`1 < q < p`, `\label{eq:2p4}`). -/
lemma integrableOn_and_holder_hardyAvg_rpow_sub {κ p q : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn (fun t ↦ hardyAvg h t ^ (p - q) * h t ^ q) (Ioc 0 κ) ∧
      ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q ≤
        (∫ t in Ioc 0 κ, hardyAvg h t ^ p) ^ ((p - q) / p) *
          (∫ t in Ioc 0 κ, h t ^ p) ^ (q / p) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq; have hpq_pos : 0 < p - q := sub_pos.mpr hqp
  have hconj : (p / (p - q)).HolderConjugate (p / q) := by
    rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hpq_pos).mpr (by linarith), ?_⟩
    field_simp [hp0.ne', hpq_pos.ne', hq0.ne']; ring
  have hh_int := MeasureTheory.integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    MeasureTheory.hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hHp_int := MeasureTheory.hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hf_meas := ((MeasureTheory.aestronglyMeasurable_hardyAvg hκ hh_int).aemeasurable.pow_const
    (p - q)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun t ↦ h t ^ q) (volume.restrict (Ioc 0 κ)) :=
    ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).pow_const
      q).aestronglyMeasurable
  have hfp_ae : (fun t ↦ |hardyAvg h t ^ (p - q)| ^ (p / (p - q))) =ᵐ[volume.restrict (Ioc 0 κ)]
      fun t ↦ hardyAvg h t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [abs_of_nonneg (Real.rpow_nonneg (hH_nn t ht) _), ← Real.rpow_mul (hH_nn t ht),
      mul_div_cancel₀ _ hpq_pos.ne']
  have hgq_ae : (fun t ↦ |h t ^ q| ^ (p / q)) =ᵐ[volume.restrict (Ioc 0 κ)]
      fun t ↦ h t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [abs_of_nonneg (Real.rpow_nonneg (hh_nn t ht) _), ← Real.rpow_mul (hh_nn t ht),
      mul_div_cancel₀ _ hq0.ne']
  have hfg_ae : (fun t ↦ |hardyAvg h t ^ (p - q) * h t ^ q|) =ᵐ[volume.restrict (Ioc 0 κ)]
      fun t ↦ hardyAvg h t ^ (p - q) * h t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hH_nn t ht) _)
      (Real.rpow_nonneg (hh_nn t ht) _))
  have hfp := hHp_int.congr hfp_ae.symm
  have hgq := hp_int.congr hgq_ae.symm
  refine ⟨MeasureTheory.integrable_mul_of_integrable_rpow hconj hf_meas hg_meas hfp hgq, ?_⟩
  have hhold := MeasureTheory.integral_abs_mul_le_rpow_mul_rpow hconj hf_meas hg_meas hfp hgq
  rwa [integral_congr_ae hfg_ae, integral_congr_ae hfp_ae, integral_congr_ae hgq_ae,
    one_div_div, one_div_div] at hhold

/-- Pre-Hölder `(p, q, β)` Hardy averaging bound obtained from exact Hardy IBP and Young's
inequality on `(0, κ]`. -/
lemma hardyAvg_firstApproach_preHolder_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      (p * (β + 1) ^ q / (q * (p - 1) * (β + 1) - p * (q - 1))) *
        (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q) -
        (q / (q * (p - 1) * (β + 1) - p * (q - 1))) * (β + 1) *
          ((∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1)) := by
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq; have hβ1 : 0 < β + 1 := by linarith
  have hG_pos : 0 < gDenom p q β := gDenom_pos hq hqp hβ.le
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    MeasureTheory.hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hHp_int := MeasureTheory.hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hcross_p := MeasureTheory.integrableOn_hardyAvg_rpow_mul hκ hp hh_nn hh_anti hp_int
  obtain ⟨hcross_pq, _⟩ := integrableOn_and_holder_hardyAvg_rpow_sub hκ hq hqp hh_nn hh_anti hp_int
  have hptwise : ∀ t ∈ Ioc 0 κ,
      q * (β + 1) * (hardyAvg h t ^ (p - 1) * h t) ≤
        (β + 1) ^ q * (hardyAvg h t ^ (p - q) * h t ^ q) + (q - 1) * hardyAvg h t ^ p := by
    intro t ht; have hHt := hH_nn t ht; have hht := hh_nn t ht
    set A : ℝ := (β + 1) * hardyAvg h t ^ ((p - q) / q) * h t
    set B : ℝ := hardyAvg h t ^ (p * (q - 1) / q)
    have hconj_q : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
    have hy := Real.young_inequality_of_nonneg
      (mul_nonneg (mul_nonneg hβ1.le (Real.rpow_nonneg hHt _)) hht : 0 ≤ A)
      (Real.rpow_nonneg hHt _ : 0 ≤ B) hconj_q
    have hH_comb : hardyAvg h t ^ ((p - q) / q) * hardyAvg h t ^ (p * (q - 1) / q) =
        hardyAvg h t ^ (p - 1) := by
      rcases eq_or_lt_of_le hHt with h0 | hpos
      · rw [← h0, Real.zero_rpow (div_pos (sub_pos.mpr hqp) hq0).ne', zero_mul,
          Real.zero_rpow hp1.ne']
      · rw [← Real.rpow_add hpos]; congr 1; field_simp [hq0.ne']; ring
    have hAB : A * B = (β + 1) * (hardyAvg h t ^ (p - 1) * h t) := by
      dsimp only [A, B]; rw [← hH_comb]; ring
    have hAq : A ^ q = (β + 1) ^ q * (hardyAvg h t ^ (p - q) * h t ^ q) := by
      dsimp only [A]; rw [Real.mul_rpow (mul_nonneg hβ1.le (Real.rpow_nonneg hHt _)) hht,
        Real.mul_rpow hβ1.le (Real.rpow_nonneg hHt _), ← Real.rpow_mul hHt,
        div_mul_cancel₀ _ hq0.ne', mul_assoc]
    have hBq' : B ^ (q / (q - 1)) = hardyAvg h t ^ p := by
      dsimp only [B]; rw [← Real.rpow_mul hHt,
        show p * (q - 1) / q * (q / (q - 1)) = p by field_simp [hq0.ne', hq1.ne']]
    rw [hAB, hAq, hBq'] at hy
    have hy_q := mul_le_mul_of_nonneg_left hy hq0.le
    have hR : q * ((β + 1) ^ q * (hardyAvg h t ^ (p - q) * h t ^ q) / q +
        hardyAvg h t ^ p / (q / (q - 1))) =
        (β + 1) ^ q * (hardyAvg h t ^ (p - q) * h t ^ q) + (q - 1) * hardyAvg h t ^ p := by
      field_simp [hq0.ne', hq1.ne']
    linarith
  have hmono := setIntegral_mono_on (hcross_p.const_mul (q * (β + 1)))
    ((hcross_pq.const_mul ((β + 1) ^ q)).add (hHp_int.const_mul (q - 1))) measurableSet_Ioc hptwise
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hcross_pq.const_mul _) (hHp_int.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hibp := MeasureTheory.hardyAvg_ibp_identity hκ hp hh_nn hh_anti hp_int
  have hendpt : κ * hardyAvg h κ ^ p = (∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1) := by
    rw [MeasureTheory.hardyAvg_eq_div h hκ.le, intervalIntegral.integral_of_le hκ.le,
      Real.mul_rpow (inv_nonneg.mpr hκ.le) (setIntegral_nonneg measurableSet_Ioc hh_nn),
      Real.inv_rpow hκ.le, show κ ^ p = κ * κ ^ (p - 1) by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        exact (Real.rpow_add hκ 1 (p - 1)).trans (by rw [Real.rpow_one])]
    have hκp1_ne : κ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (p - 1)).ne'
    field_simp [hκ.ne', hκp1_ne]
  have hp_ineq := mul_le_mul_of_nonneg_left hmono hp0.le
  rw [show p * (q * (β + 1) * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) =
    q * (β + 1) * (p * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) by ring,
    ← hibp, hendpt] at hp_ineq
  exact ((le_div_iff₀' hG_pos).mpr (show gDenom p q β * ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
    p * (β + 1) ^ q * (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q) -
      q * (β + 1) * ((∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1)) by
    dsimp only [gDenom]; linarith)).trans_eq (by
      change (p * (β + 1) ^ q * (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q) -
          q * (β + 1) * ((∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1))) / gDenom p q β = _
      dsimp only [gDenom]; field_simp [hG_pos.ne'])

private lemma firstApproach_tail_cancel (κ p q β x y : ℝ)
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hx : 0 ≤ x) :
    ((p - q) * (β + 1) / gDenom p q β) * ((1 / κ ^ (p - 1)) * x ^ p) +
        (p * (q - 1) * β / gDenom p q β) * ((1 / κ ^ (p - q)) * x ^ (p - q)) *
          (((β + 1) / (β * (q - 1))) * ((β + 1) ^ (q - 1) * y - (1 / κ ^ (q - 1)) * x ^ q)) -
        (p * (β + 1) ^ q / gDenom p q β) * y * ((1 / κ ^ (p - q)) * x ^ (p - q)) =
      - ((q / gDenom p q β) * (β + 1) * (x ^ p / κ ^ (p - 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hp0 : 0 < p := hq0.trans hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq; have hβ1 : 0 < β + 1 := by linarith
  have hG_pos : 0 < gDenom p q β := gDenom_pos hq hqp hβ.le
  have hκpq_ne : κ ^ (p - q) ≠ 0 := (Real.rpow_pos_of_pos hκ (p - q)).ne'
  have hκq1_ne : κ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (q - 1)).ne'
  rw [show κ ^ (p - 1) = κ ^ (p - q) * κ ^ (q - 1) by rw [← Real.rpow_add hκ]; congr 1; ring,
    show x ^ p = x ^ (p - q) * x ^ q by
      rcases eq_or_lt_of_le hx with hx0 | hx_pos
      · rw [← hx0, Real.zero_rpow hq0.ne', mul_zero, Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_add hx_pos]; congr 1; ring,
    show (β + 1) ^ q = (β + 1) * (β + 1) ^ (q - 1) by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      exact (Real.rpow_add hβ1 1 (q - 1)).trans (by rw [Real.rpow_one])]
  field_simp [hG_pos.ne', hβ.ne', hq1.ne', hκpq_ne, hκq1_ne]; ring

/-- **Inequality `(3.6)`** (`\label{eq:2p6}`, line 236): for `1 < q < p`, `0 < κ`, `0 < β`, and a
nonnegative antitone function `h ∈ L^p((0, κ])`,
`I ≤ (p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) -
  (q / G) * (β + 1) * (x ^ p / κ ^ (p - 1))`. -/
theorem hardyAvg_firstApproach_cancelled_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let I := ∫ t in Ioc 0 κ, hardyAvg h t ^ p
    let z := ∫ t in Ioc 0 κ, h t ^ p
    let x := ∫ t in Ioc 0 κ, h t
    I ≤ (p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) -
      (q / G) * (β + 1) * (x ^ p / κ ^ (p - 1)) := by
  intro G I z x
  have hp0 : 0 < p := (zero_lt_one.trans hq).trans hqp; have hβ1 : 0 < β + 1 := by linarith
  have hpre := hardyAvg_firstApproach_preHolder_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  obtain ⟨_, hhold_pq⟩ := integrableOn_and_holder_hardyAvg_rpow_sub hκ hq hqp hh_nn hh_anti hp_int
  have hstep := mul_le_mul_of_nonneg_left hhold_pq
    (div_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hβ1.le q)) (gDenom_pos hq hqp hβ.le).le)
  change I ≤ (p * (β + 1) ^ q / gDenom p q β) * I ^ ((p - q) / p) * z ^ (q / p) -
    (q / gDenom p q β) * (β + 1) * (x ^ p / κ ^ (p - 1))
  rw [show q * (p - 1) * (β + 1) - p * (q - 1) = gDenom p q β from rfl] at hpre
  dsimp only [G, I, z, x] at hpre hstep ⊢; linarith

/-- **Inequality `(3.3)`** (`\label{eq:2p3}`, lines 216–220): four-term right-hand side obtained by
substituting the `(q, β)` bound `(3.2)` into `(3.1)`. -/
theorem hardyAvg_firstApproach_substituted_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      (p * (β + 1) ^ q / G) * (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q) +
        ((p - q) * (β + 1) / G) * ((1 / κ ^ (p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p) -
        (p * (β + 1) ^ q / G) * (∫ t in Ioc 0 κ, h t ^ q) *
          ((1 / κ ^ (p - q)) * (∫ t in Ioc 0 κ, h t) ^ (p - q)) +
        (p * (q - 1) * β / G) * ((1 / κ ^ (p - q)) * (∫ t in Ioc 0 κ, h t) ^ (p - q)) *
          (((β + 1) / (β * (q - 1))) * ((β + 1) ^ (q - 1) * (∫ t in Ioc 0 κ, h t ^ q) -
            (1 / κ ^ (q - 1)) * (∫ t in Ioc 0 κ, h t) ^ q)) := by
  intro G
  have hpre := hardyAvg_firstApproach_preHolder_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  have htail := firstApproach_tail_cancel κ p q β (∫ t in Ioc 0 κ, h t) (∫ t in Ioc 0 κ, h t ^ q)
    hκ hq hqp hβ (setIntegral_nonneg measurableSet_Ioc hh_nn)
  dsimp only [G]; rw [show q * (p - 1) * (β + 1) - p * (q - 1) = gDenom p q β from rfl] at hpre ⊢
  linarith

/-- **Inequality `(3.4)`–`(3.5)`** (`\label{eq:2p4}`, `\label{eq:2p5}`, lines 223–233): applying
Hölder's inequality to the first term on the right-hand side of `(3.3)`. -/
theorem hardyAvg_firstApproach_holder_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let I := ∫ t in Ioc 0 κ, hardyAvg h t ^ p; let x := ∫ t in Ioc 0 κ, h t
    let y := ∫ t in Ioc 0 κ, h t ^ q; let z := ∫ t in Ioc 0 κ, h t ^ p
    I ≤ (p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) +
        ((p - q) * (β + 1) / G) * ((1 / κ ^ (p - 1)) * x ^ p) +
        (p * (q - 1) * β / G) * ((1 / κ ^ (p - q)) * x ^ (p - q)) *
          (((β + 1) / (β * (q - 1))) * ((β + 1) ^ (q - 1) * y - (1 / κ ^ (q - 1)) * x ^ q)) -
        (p * (β + 1) ^ q / G) * y * ((1 / κ ^ (p - q)) * x ^ (p - q)) := by
  intro G I x y z
  have h6 : I ≤ (p * (β + 1) ^ q / gDenom p q β) * I ^ ((p - q) / p) * z ^ (q / p) -
      (q / gDenom p q β) * (β + 1) * (x ^ p / κ ^ (p - 1)) :=
    hardyAvg_firstApproach_cancelled_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  have htail := firstApproach_tail_cancel κ p q β x y hκ hq hqp hβ
    (setIntegral_nonneg measurableSet_Ioc hh_nn)
  rw [show G = gDenom p q β from rfl]; linarith

/-- **Inequality `(3.7)`** (`\label{eq:2p7}`, lines 238–241): normalized ratio form for
`J = (∫ (hardyAvg h)^p) / (∫ h^p)`. -/
theorem hardyAvg_firstApproach_ratio_ineq {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p) :
    let G := q * (p - 1) * (β + 1) - p * (q - 1)
    let J := (∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p
    J ≤ (p * (β + 1) ^ q / G) * J ^ (1 - q / p) - (q / G) * (β + 1) *
      ((∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)) := by
  intro G J
  have hp0 : 0 < p := (zero_lt_one.trans hq).trans hqp
  set I : ℝ := ∫ t in Ioc 0 κ, hardyAvg h t ^ p; set z : ℝ := ∫ t in Ioc 0 κ, h t ^ p
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg
    (MeasureTheory.hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
  have h6 : I ≤ (p * (β + 1) ^ q / G) * I ^ ((p - q) / p) * z ^ (q / p) -
      (q / G) * (β + 1) * ((∫ t in Ioc 0 κ, h t) ^ p / κ ^ (p - 1)) :=
    hardyAvg_firstApproach_cancelled_ineq hκ hq hqp hβ hh_nn hh_anti hp_int
  refine (div_le_div_of_nonneg_right h6 hz_pos.le).trans_eq ?_
  have hJ_pow : I ^ ((p - q) / p) * z ^ (q / p) / z = J ^ (1 - q / p) := by
    dsimp only [J]; rw [show (p - q) / p = 1 - q / p by field_simp [hp0.ne'],
      Real.div_rpow hI_nn hz_pos.le]
    have hz_ne1 : z ^ (1 - q / p) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    have hz_ne2 : z ^ (q / p) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    conv_lhs => rhs; rw [show z = z ^ (1 - q / p) * z ^ (q / p) by
      rw [← Real.rpow_add hz_pos, sub_add_cancel, Real.rpow_one]]
    field_simp [hz_ne1, hz_ne2]
  have hG_ne : G ≠ 0 := (gDenom_pos hq hqp hβ.le).ne'
  have hκ_ne : κ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (p - 1)).ne'
  rw [sub_div, show p * (β + 1) ^ q / G * I ^ ((p - q) / p) * z ^ (q / p) / z =
    (p * (β + 1) ^ q / G) * (I ^ ((p - q) / p) * z ^ (q / p) / z) by ring, hJ_pow]
  congr 1; field_simp [hG_ne, hκ_ne, hz_pos.ne']

/-- **Inequality `(3.8)`** (`\label{eq:2p8}`, lines 243–252): lower bound on `auxHbeta` evaluated at
`J' = ((∫ (hardyAvg h)^p) / (∫ h^p)) ^ (1 / p)`, paired with `1 ≤ J'`. -/
theorem hardyAvg_firstApproach_auxHbeta_ge {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (hz_pos : 0 < ∫ t in Ioc 0 κ, h t ^ p) :
    let s₁ := (∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)
    let J' := ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p) ^ (1 / p)
    1 ≤ J' ∧ (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤ auxHbeta p q β J' := by
  intro s₁ J'
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ1 : 0 < β + 1 := by linarith
  have hh_int := MeasureTheory.integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hHp_int := MeasureTheory.hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  set I : ℝ := ∫ t in Ioc 0 κ, hardyAvg h t ^ p; set z : ℝ := ∫ t in Ioc 0 κ, h t ^ p
  have hJ_ge1 : 1 ≤ I / z := (one_le_div hz_pos).mpr
    (setIntegral_mono_on hp_int hHp_int measurableSet_Ioc fun t ht ↦
      Real.rpow_le_rpow (hh_nn t ht) (MeasureTheory.le_hardyAvg hh_anti hh_int ht) hp0.le)
  refine ⟨Real.one_le_rpow hJ_ge1 (one_div_nonneg.mpr hp0.le), ?_⟩
  set G : ℝ := q * (p - 1) * (β + 1) - p * (q - 1)
  have hG_pos : 0 < G := gDenom_pos hq hqp hβ.le
  have h7 : I / z ≤ (p * (β + 1) ^ q / G) * (I / z) ^ (1 - q / p) - (q / G) * (β + 1) * s₁ :=
    hardyAvg_firstApproach_ratio_ineq hκ hq hqp hβ hh_nn hh_anti hp_int hz_pos
  have hβq_pos : 0 < (β + 1) ^ q := Real.rpow_pos_of_pos hβ1 q
  have hβq1_pos : 0 < (β + 1) ^ (q - 1) := Real.rpow_pos_of_pos hβ1 (q - 1)
  rw [auxHbeta_def, coeffAbeta_def,
    show J' ^ p = I / z by dsimp only [J']; rw [← Real.rpow_mul (zero_le_one.trans hJ_ge1),
      one_div_mul_cancel hp0.ne', Real.rpow_one],
    show J' ^ (p - q) = (I / z) ^ (1 - q / p) by dsimp only [J']; rw [
      ← Real.rpow_mul (zero_le_one.trans hJ_ge1)]; congr 1; field_simp [hp0.ne']]
  have hmul := mul_le_mul_of_nonneg_left h7 (div_pos hG_pos (mul_pos hp0 hβq_pos)).le
  have hR : (G / (p * (β + 1) ^ q)) *
      ((p * (β + 1) ^ q / G) * (I / z) ^ (1 - q / p) - (q / G) * (β + 1) * s₁) =
      (I / z) ^ (1 - q / p) - (q / p) * (s₁ / (β + 1) ^ (q - 1)) := by
    rw [show (β + 1) ^ q = (β + 1) * (β + 1) ^ (q - 1) by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      exact (Real.rpow_add hβ1 1 (q - 1)).trans (by rw [Real.rpow_one])]
    field_simp [hG_pos.ne', hp0.ne', hβ1.ne', hβq1_pos.ne']
  change (q / p) * (s₁ / (β + 1) ^ (q - 1)) ≤
    (I / z) ^ (1 - q / p) - (G / (p * (β + 1) ^ q)) * (I / z)
  linarith

/-- **Inequality `(3.13)`** (`\label{eq:2p13}`, lines 289–293): for `1 < q < p`, `0 < κ`,
`β ∈ (0, 1 / (p - 1))`, and a nonnegative antitone function `h ∈ L^p((0, κ])` with
`0 < ∫ t in Ioc 0 κ, h t`,
`∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ firstApproachRoot p q s₁ β ^ p * ∫ t in Ioc 0 κ, h t ^ p`. -/
theorem integral_rpow_hardyAvg_le_firstApproachRoot {κ p q β : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hβ : β ∈ Ioo 0 (1 / (p - 1)))
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) (hx_pos : 0 < ∫ t in Ioc 0 κ, h t) :
    let s₁ := (∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      firstApproachRoot p q s₁ β ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
  intro s₁
  have hp : 1 < p := hq.trans hqp; have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hz_pos, hs₁_mem⟩ := moment_ratio_mem_Ioc hκ hp hh_nn hh_anti hp_int hx_pos
  obtain ⟨hJ'_ge1, h8⟩ :=
    hardyAvg_firstApproach_auxHbeta_ge hκ hq hqp hβ.1 hh_nn hh_anti hp_int hz_pos
  set J' : ℝ := ((∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p) ^ (1 / p)
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hJ'_ge1)
    ((le_firstApproachRoot_iff hq hqp hs₁_mem hβ hJ'_ge1).mpr h8) hp0.le
  have hI_nn : 0 ≤ ∫ t in Ioc 0 κ, hardyAvg h t ^ p := setIntegral_nonneg measurableSet_Ioc
    fun t ht ↦ Real.rpow_nonneg (MeasureTheory.hardyAvg_nonneg ht.1.le
      fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
  rwa [show J' ^ p = (∫ t in Ioc 0 κ, hardyAvg h t ^ p) / ∫ t in Ioc 0 κ, h t ^ p by
    dsimp only [J']; rw [← Real.rpow_mul (div_nonneg hI_nn hz_pos.le), one_div_mul_cancel hp0.ne',
      Real.rpow_one], div_le_iff₀ hz_pos] at hpow

/-- **Inequality `(3.20)` via the Section 3 `firstApproachRoot` minimization**
(`\label{eq:2p20}`, lines 357–360): for `1 < q < p`, `0 < κ` (in particular `κ ∈ (0, 1]`), and any
nonnegative antitone function `h ∈ L^p((0, κ])`, minimizing `firstApproachRoot p q s₁ β` over
`β ∈ (0, 1 / (p - 1))` at `β₀ = ω_p(s₁) - 1` yields
`∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ Real.melasOmega p s₁ ^ p * ∫ t in Ioc 0 κ, h t ^ p`. -/
theorem integral_rpow_hardyAvg_le_melasOmega_firstApproach {κ p q : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ Real.melasOmega p
      ((∫ t in Ioc 0 κ, h t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, h t ^ p)) ^ p *
        ∫ t in Ioc 0 κ, h t ^ p := by
  have hp : 1 < p := hq.trans hqp
  rcases eq_or_lt_of_le (setIntegral_nonneg measurableSet_Ioc hh_nn) with _ | hx_pos
  · exact integral_rpow_hardyAvg_le_melasOmega hκ hp hh_nn hh_anti hp_int
  · obtain ⟨_, hs₁_mem⟩ := moment_ratio_mem_Ioc hκ hp hh_nn hh_anti hp_int hx_pos
    rcases eq_or_lt_of_le hs₁_mem.2 with _ | hs₁_lt1
    · exact integral_rpow_hardyAvg_le_melasOmega hκ hp hh_nn hh_anti hp_int
    · obtain ⟨hβ₀_mem, hβ₀_eq⟩ :=
        firstApproachRoot_at_melasOmega_sub_one hq hqp ⟨hs₁_mem.1, hs₁_lt1⟩
      have h13 := integral_rpow_hardyAvg_le_firstApproachRoot hκ hq hqp hβ₀_mem hh_nn hh_anti
        hp_int hx_pos
      dsimp only at h13; rwa [hβ₀_eq] at h13

end IntegralChain

end Papers.arxiv_2312_05498
