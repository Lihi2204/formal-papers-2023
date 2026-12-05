module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2302_07993.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Median Voter Theorem and Hotelling's Law without Abstentions

This module formalizes Section 3 (*The well-known benefits of centrism*) of `arXiv:2302.07993v2`
(`BBDH.tex`) under standard Lean axioms:

1. **The median voter theorem (`\label{prop:whowins}`)**: total vote share normalization
   `voteShareLeftNoAbst_add_right`, strict monotonicity of cumulative distribution functions on
   `VoterDensity`, and full equivalences linking $S_L > S_R$, $(\ell + r) / 2 > 0$, and
   $|r| > |\ell|$ when $\ell < r$.
2. **Partial derivatives without abstentions (`\label{dell}`, `\label{dr}`)**: exact derivatives
   `hasDerivAt_voteShareLeftNoAbst` and `hasDerivAt_voteShareRightNoAbst`.
3. **Hotelling ODE system**: `C¹` vector field `hotellingField`, global forward existence and
   uniqueness `existsUnique_hotelling_trajectory` via `ODE.exists_maximalSolutionOn_open` and
   `ODE.eqOn_Ici_of_contDiffOn_open`, conserved linear invariant `hotelling_invariant_linear`,
   finite-time transversal coalescence `hotelling_finite_time_coalescence`, midpoint constancy and
   linearity characterizations (`hotelling_midpoint_const_iff`,
   `hotelling_affine_of_alpha_eq_beta`, `hotelling_affine_iff_of_not_locally_const`), and
   Section 3.3 opportunism results.

## Main declarations

- `Papers.«arxiv-2302.07993».voteShareLeftNoAbst_add_right`,
  `Papers.«arxiv-2302.07993».medianVoter_winner_iff`
- `Papers.«arxiv-2302.07993».hasDerivAt_voteShareLeftNoAbst`,
  `Papers.«arxiv-2302.07993».hasDerivAt_voteShareRightNoAbst`
- `Papers.«arxiv-2302.07993».hotellingField`, `Papers.«arxiv-2302.07993».IsHotellingSolution`,
  `Papers.«arxiv-2302.07993».existsUnique_hotelling_trajectory`
- `Papers.«arxiv-2302.07993».hotelling_invariant_linear`,
  `Papers.«arxiv-2302.07993».hotelling_finite_time_coalescence`
- `Papers.«arxiv-2302.07993».hotelling_midpoint_const_iff`,
  `Papers.«arxiv-2302.07993».hotelling_affine_iff_of_not_locally_const`
- `Papers.«arxiv-2302.07993».hotelling_coalescence_right_of_midpoint`,
  `Papers.«arxiv-2302.07993».hotelling_left_never_wins_of_right_neg`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 3.1 (`\label{prop:whowins}`): `voteShareLeftNoAbst_add_right`,
    `voteShareLeftNoAbst_gt_half_iff`, `voteShareRightNoAbst_gt_half_iff`,
    `voteShareLeftNoAbst_gt_right_iff`, `medianVoter_winner_iff`
  - Section 3.2 (`\label{dell}`, `\label{dr}`, coalescence, linearity, invariant):
    `hasDerivAt_voteShareLeftNoAbst`, `hasDerivAt_voteShareRightNoAbst`, `hotellingField`,
    `IsHotellingSolution`, `existsUnique_hotelling_trajectory`, `hotelling_invariant_linear`,
    `hotelling_affine_relation`, `hotelling_finite_time_coalescence`,
    `hotelling_midpoint_const_iff`, `hotelling_affine_of_alpha_eq_beta`,
    `hotelling_affine_iff_of_not_locally_const`
  - Section 3.3 (opportunism and victory condition): `hotelling_strictMono_midpoint_of_gt`,
    `hotelling_coalescence_right_of_midpoint`, `hotelling_coalescence_displacement`,
    `hotelling_left_never_wins_of_right_neg`

## Formalization notes

Section 3.2 (lines 201–203) claims that $\ell$ and $r$ are affine functions of $t$ only if
$(\ell + r) / 2$ is constant; this requires assuming $f$ is not locally constant on any nonempty
open interval, as formalized in `hotelling_affine_iff_of_not_locally_const` (see `Errata.lean` and
`README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Metric Set Topology
open scoped Topology

/-! ### 1. The Median Voter Theorem without Abstentions -/

/-- Without abstentions, the left and right candidate vote shares sum to `1`. -/
theorem voteShareLeftNoAbst_add_right (f : VoterDensity) (ℓ r : ℝ) :
    voteShareLeftNoAbst f.pdf ℓ r + voteShareRightNoAbst f.pdf ℓ r = 1 := by
  rw [voteShareLeftNoAbst_apply, voteShareRightNoAbst_apply,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [intervalIntegral.integral_Iic_add_Ioi f.integrable.integrableOn
    f.integrable.integrableOn (b := (ℓ + r) / 2)]
  exact f.integral_eq_one

/-- For a `VoterDensity`, the cumulative integral `m ↦ ∫ x in Iic m, f.pdf x` is strictly
increasing on `ℝ`. -/
lemma VoterDensity.strictMono_integral_Iic (f : VoterDensity) :
    StrictMono (fun m : ℝ ↦ ∫ x in Iic m, f.pdf x) := by
  intro a b hab
  have hsub :
      (∫ x in Iic b, f.pdf x) - (∫ x in Iic a, f.pdf x) = ∫ x in a..b, f.pdf x :=
    intervalIntegral.integral_Iic_sub_Iic f.integrable.integrableOn f.integrable.integrableOn
  have hpos : 0 < ∫ x in a..b, f.pdf x :=
    intervalIntegral.intervalIntegral_pos_of_pos f.integrable.intervalIntegrable f.pos hab
  linarith

/-- For a `VoterDensity`, the tail integral `m ↦ ∫ x in Ici m, f.pdf x` is strictly decreasing
on `ℝ`. -/
lemma VoterDensity.strictAnti_integral_Ici (f : VoterDensity) :
    StrictAnti (fun m : ℝ ↦ ∫ x in Ici m, f.pdf x) := by
  intro a b hab
  have hsum : ∀ m : ℝ, (∫ x in Iic m, f.pdf x) + (∫ x in Ici m, f.pdf x) = 1 := fun m ↦ by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact (intervalIntegral.integral_Iic_add_Ioi f.integrable.integrableOn
      f.integrable.integrableOn (b := m)).trans f.integral_eq_one
  have hlt := f.strictMono_integral_Iic hab
  linarith [hsum a, hsum b]

/-- Without abstentions, `L` obtains more than half of the vote iff `(ℓ + r) / 2 > 0`. -/
theorem voteShareLeftNoAbst_gt_half_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareLeftNoAbst f.pdf ℓ r > 1 / 2 ↔ (ℓ + r) / 2 > 0 := by
  rw [voteShareLeftNoAbst_apply, ← f.median_zero]
  exact f.strictMono_integral_Iic.lt_iff_lt

/-- Without abstentions, `L` obtains less than half of the vote iff `(ℓ + r) / 2 < 0`. -/
theorem voteShareLeftNoAbst_lt_half_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareLeftNoAbst f.pdf ℓ r < 1 / 2 ↔ (ℓ + r) / 2 < 0 := by
  rw [voteShareLeftNoAbst_apply, ← f.median_zero]
  exact f.strictMono_integral_Iic.lt_iff_lt

/-- Without abstentions, `R` obtains more than half of the vote iff `(ℓ + r) / 2 < 0`. -/
theorem voteShareRightNoAbst_gt_half_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareRightNoAbst f.pdf ℓ r > 1 / 2 ↔ (ℓ + r) / 2 < 0 := by
  rw [voteShareRightNoAbst_apply, ← f.integral_Ici_zero]
  exact f.strictAnti_integral_Ici.lt_iff_gt

/-- Without abstentions, `R` obtains less than half of the vote iff `(ℓ + r) / 2 > 0`. -/
theorem voteShareRightNoAbst_lt_half_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareRightNoAbst f.pdf ℓ r < 1 / 2 ↔ (ℓ + r) / 2 > 0 := by
  rw [voteShareRightNoAbst_apply, ← f.integral_Ici_zero]
  exact f.strictAnti_integral_Ici.lt_iff_gt

/-- When `ℓ < r`, the midpoint `(ℓ + r) / 2` is positive iff `|r| > |ℓ|`. -/
theorem midpoint_pos_iff_abs_gt {ℓ r : ℝ} (hℓr : ℓ < r) :
    (ℓ + r) / 2 > 0 ↔ |r| > |ℓ| := by
  have hdiff : 0 < r - ℓ := sub_pos.mpr hℓr
  have hfac : r ^ 2 - ℓ ^ 2 = (ℓ + r) * (r - ℓ) := by ring
  rw [gt_iff_lt, gt_iff_lt, ← sq_lt_sq]
  constructor
  · intro hm
    have hmul : 0 < (ℓ + r) * (r - ℓ) := mul_pos (by linarith) hdiff
    linarith [hfac]
  · intro hsq
    have hmul : 0 < (ℓ + r) * (r - ℓ) := by linarith [hfac]
    have hsum : 0 < ℓ + r := (mul_pos_iff_of_pos_right hdiff).mp hmul
    linarith

/-- When `ℓ < r`, the midpoint `(ℓ + r) / 2` is negative iff `|r| < |ℓ|`. -/
theorem midpoint_neg_iff_abs_lt {ℓ r : ℝ} (hℓr : ℓ < r) :
    (ℓ + r) / 2 < 0 ↔ |r| < |ℓ| := by
  have hdiff : 0 < r - ℓ := sub_pos.mpr hℓr
  have hfac : r ^ 2 - ℓ ^ 2 = (ℓ + r) * (r - ℓ) := by ring
  rw [← sq_lt_sq]
  constructor
  · intro hm
    have hmul : (ℓ + r) * (r - ℓ) < 0 := mul_neg_of_neg_of_pos (by linarith) hdiff
    linarith [hfac]
  · intro hsq
    have hmul : (ℓ + r) * (r - ℓ) < 0 := by linarith [hfac]
    have hsum : ℓ + r < 0 := neg_of_mul_neg_left hmul hdiff.le
    linarith

/-- When `ℓ < r`, `L` obtains more than half of the vote iff `|r| > |ℓ|`. -/
theorem voteShareLeftNoAbst_gt_half_iff_abs (f : VoterDensity) {ℓ r : ℝ} (hℓr : ℓ < r) :
    voteShareLeftNoAbst f.pdf ℓ r > 1 / 2 ↔ |r| > |ℓ| :=
  (voteShareLeftNoAbst_gt_half_iff f ℓ r).trans (midpoint_pos_iff_abs_gt hℓr)

/-- When `ℓ < r`, `R` obtains more than half of the vote iff `|r| < |ℓ|`. -/
theorem voteShareRightNoAbst_gt_half_iff_abs (f : VoterDensity) {ℓ r : ℝ} (hℓr : ℓ < r) :
    voteShareRightNoAbst f.pdf ℓ r > 1 / 2 ↔ |r| < |ℓ| :=
  (voteShareRightNoAbst_gt_half_iff f ℓ r).trans (midpoint_neg_iff_abs_lt hℓr)

/-- Without abstentions, `L` beats `R` iff `(ℓ + r) / 2 > 0`. -/
theorem voteShareLeftNoAbst_gt_right_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareLeftNoAbst f.pdf ℓ r > voteShareRightNoAbst f.pdf ℓ r ↔ (ℓ + r) / 2 > 0 := by
  have hsum := voteShareLeftNoAbst_add_right f ℓ r
  exact (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
    voteShareLeftNoAbst f.pdf ℓ r > voteShareRightNoAbst f.pdf ℓ r ↔
      voteShareLeftNoAbst f.pdf ℓ r > 1 / 2).trans (voteShareLeftNoAbst_gt_half_iff f ℓ r)

/-- Without abstentions, `R` beats `L` iff `(ℓ + r) / 2 < 0`. -/
theorem voteShareRightNoAbst_gt_left_iff (f : VoterDensity) (ℓ r : ℝ) :
    voteShareRightNoAbst f.pdf ℓ r > voteShareLeftNoAbst f.pdf ℓ r ↔ (ℓ + r) / 2 < 0 := by
  have hsum := voteShareLeftNoAbst_add_right f ℓ r
  exact (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
    voteShareRightNoAbst f.pdf ℓ r > voteShareLeftNoAbst f.pdf ℓ r ↔
      voteShareRightNoAbst f.pdf ℓ r > 1 / 2).trans (voteShareRightNoAbst_gt_half_iff f ℓ r)

/-- Median voter theorem without abstentions: when `ℓ < r`, `L` wins iff `(ℓ + r) / 2 > 0` iff
`|r| > |ℓ|`, and `R` wins iff `(ℓ + r) / 2 < 0` iff `|r| < |ℓ|`. -/
theorem medianVoter_winner_iff (f : VoterDensity) {ℓ r : ℝ} (hℓr : ℓ < r) :
    (voteShareLeftNoAbst f.pdf ℓ r > voteShareRightNoAbst f.pdf ℓ r ↔ (ℓ + r) / 2 > 0) ∧
    ((ℓ + r) / 2 > 0 ↔ |r| > |ℓ|) ∧
    (voteShareRightNoAbst f.pdf ℓ r > voteShareLeftNoAbst f.pdf ℓ r ↔ (ℓ + r) / 2 < 0) ∧
    ((ℓ + r) / 2 < 0 ↔ |r| < |ℓ|) :=
  ⟨voteShareLeftNoAbst_gt_right_iff f ℓ r, midpoint_pos_iff_abs_gt hℓr,
    voteShareRightNoAbst_gt_left_iff f ℓ r, midpoint_neg_iff_abs_lt hℓr⟩

/-! ### 2. Partial Derivatives of Vote Shares without Abstentions -/

/-- Partial derivative of `voteShareLeftNoAbst` with respect to `ℓ`:
`∂S_L/∂ℓ (ℓ, r) = (1 / 2) * f ((ℓ + r) / 2)`. -/
theorem hasDerivAt_voteShareLeftNoAbst (f : VoterDensity) (ℓ r : ℝ) :
    HasDerivAt (fun x ↦ voteShareLeftNoAbst f.pdf x r)
      ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2)) ℓ := by
  let m₀ : ℝ := (ℓ + r) / 2
  have heq : (fun x ↦ voteShareLeftNoAbst f.pdf x r) =
      fun x ↦ voteShareLeftNoAbst f.pdf ℓ r + ∫ y in m₀..((x + r) / 2), f.pdf y := by
    ext x
    rw [voteShareLeftNoAbst_apply, voteShareLeftNoAbst_apply]
    have hsub := intervalIntegral.integral_Iic_sub_Iic f.integrable.integrableOn
      f.integrable.integrableOn (a := m₀) (b := (x + r) / 2)
    linarith
  have hm : HasDerivAt (fun x : ℝ ↦ (x + r) / 2) (1 / 2 : ℝ) ℓ := by
    simpa only [one_div] using ((hasDerivAt_id' ℓ).add_const r).div_const 2
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ y in m₀..u, f.pdf y) (f.pdf m₀) m₀ :=
    intervalIntegral.integral_hasDerivAt_right f.integrable.intervalIntegrable
      (f.continuous.stronglyMeasurableAtFilter volume (𝓝 m₀)) f.continuous.continuousAt
  have hcomp :
      HasDerivAt (fun x ↦ voteShareLeftNoAbst f.pdf ℓ r + ∫ y in m₀..((x + r) / 2), f.pdf y)
        ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2)) ℓ := by
    have h1 := (hftc.comp ℓ hm).const_add (voteShareLeftNoAbst f.pdf ℓ r)
    exact h1.congr_deriv (by dsimp only [m₀]; ring)
  rwa [heq]

/-- Partial derivative of `voteShareRightNoAbst` with respect to `r`:
`∂S_R/∂r (ℓ, r) = -(1 / 2) * f ((ℓ + r) / 2)`. -/
theorem hasDerivAt_voteShareRightNoAbst (f : VoterDensity) (ℓ r : ℝ) :
    HasDerivAt (fun x ↦ voteShareRightNoAbst f.pdf ℓ x)
      (-(1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2)) r := by
  have heq : (fun x ↦ voteShareRightNoAbst f.pdf ℓ x) =
      fun x ↦ 1 - voteShareLeftNoAbst f.pdf x ℓ := by
    ext x
    have hsum := voteShareLeftNoAbst_add_right f ℓ x
    have hsymm : voteShareLeftNoAbst f.pdf x ℓ = voteShareLeftNoAbst f.pdf ℓ x := by
      simp only [voteShareLeftNoAbst_apply, add_comm]
    linarith
  have hsub := (hasDerivAt_voteShareLeftNoAbst f r ℓ).const_sub (1 : ℝ)
  rw [← heq] at hsub
  exact hsub.congr_deriv (by rw [add_comm ℓ r]; ring)

/-! ### 3. The Hotelling ODE System and Global Solutions -/

/-- Autonomous vector field governing Hotelling candidate motion without abstentions:
`(ℓ, r) ↦ ((α / 2) * f ((ℓ + r) / 2), -(β / 2) * f ((ℓ + r) / 2))`. -/
noncomputable def hotellingField (f : PositiveC1Density) (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α / 2 * f.pdf ((p.1 + p.2) / 2), -β / 2 * f.pdf ((p.1 + p.2) / 2))

/-- Definitional unfolding of `hotellingField`. -/
theorem hotellingField_def (f : PositiveC1Density) (α β : ℝ) :
    hotellingField f α β =
      fun p ↦ (α / 2 * f.pdf ((p.1 + p.2) / 2), -β / 2 * f.pdf ((p.1 + p.2) / 2)) := by
  rfl

/-- Componentwise evaluation of `hotellingField`. -/
@[simp, grind =] theorem hotellingField_apply (f : PositiveC1Density) (α β : ℝ) (p : ℝ × ℝ) :
    hotellingField f α β p =
      (α / 2 * f.pdf ((p.1 + p.2) / 2), -β / 2 * f.pdf ((p.1 + p.2) / 2)) := by
  rfl

/-- The Hotelling vector field is continuously differentiable (`C¹`) on `ℝ × ℝ`. -/
theorem contDiff_hotellingField (f : PositiveC1Density) (α β : ℝ) :
    ContDiff ℝ 1 (hotellingField f α β) := by
  have hmid : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) :=
    (contDiff_fst.add contDiff_snd).div_const 2
  have hfmid : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f.pdf ((p.1 + p.2) / 2)) :=
    f.contDiff.comp hmid
  exact (contDiff_const.mul hfmid).prodMk (contDiff_const.mul hfmid)

/-- Global norm bound on the Hotelling vector field `hotellingField`. -/
theorem exists_bound_hotellingField (f : PositiveC1Density) (α β : ℝ) :
    ∃ C > 0, ∀ p : ℝ × ℝ, ‖hotellingField f α β p‖ ≤ C := by
  obtain ⟨M, hMpos, hM⟩ := f.exists_bound_pos
  refine ⟨(|α / 2| + |β / 2| + 1) * M, by positivity, fun p ↦ ?_⟩
  rw [hotellingField_apply, Prod.norm_def]
  have hf_bound : |f.pdf ((p.1 + p.2) / 2)| ≤ M := hM _
  have h1 : ‖α / 2 * f.pdf ((p.1 + p.2) / 2)‖ ≤ (|α / 2| + |β / 2| + 1) * M := by
    rw [Real.norm_eq_abs, abs_mul]
    have hm := mul_le_mul_of_nonneg_left hf_bound (abs_nonneg (α / 2))
    nlinarith [abs_nonneg (α / 2), abs_nonneg (β / 2)]
  have h2 : ‖-β / 2 * f.pdf ((p.1 + p.2) / 2)‖ ≤ (|α / 2| + |β / 2| + 1) * M := by
    rw [Real.norm_eq_abs, abs_mul, show -β / 2 = -(β / 2) by ring, abs_neg]
    have hm := mul_le_mul_of_nonneg_left hf_bound (abs_nonneg (β / 2))
    nlinarith [abs_nonneg (α / 2), abs_nonneg (β / 2)]
  exact max_le h1 h2

/-- A pair of candidate trajectories `(ℓ, r)` solves the Hotelling ODE system on `[0, ∞)` if for
every `t ≥ 0`, `ℓ'(t) = (α / 2) f((ℓ(t) + r(t)) / 2)` and
`r'(t) = -(β / 2) f((ℓ(t) + r(t)) / 2)`. -/
def IsHotellingSolution (f : PositiveC1Density) (α β : ℝ) (ℓ r : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivAt ℓ (α / 2 * f.pdf ((ℓ t + r t) / 2)) t ∧
    HasDerivAt r (-β / 2 * f.pdf ((ℓ t + r t) / 2)) t

/-- Definitional unfolding of `IsHotellingSolution`. -/
theorem isHotellingSolution_def (f : PositiveC1Density) (α β : ℝ) (ℓ r : ℝ → ℝ) :
    IsHotellingSolution f α β ℓ r =
      (∀ t ≥ 0,
        HasDerivAt ℓ (α / 2 * f.pdf ((ℓ t + r t) / 2)) t ∧
        HasDerivAt r (-β / 2 * f.pdf ((ℓ t + r t) / 2)) t) := by
  rfl

/-- Characterization of `IsHotellingSolution` as pointwise derivative conditions on `[0, ∞)`. -/
theorem isHotellingSolution_iff (f : PositiveC1Density) (α β : ℝ) (ℓ r : ℝ → ℝ) :
    IsHotellingSolution f α β ℓ r ↔
      ∀ t ≥ 0,
        HasDerivAt ℓ (α / 2 * f.pdf ((ℓ t + r t) / 2)) t ∧
        HasDerivAt r (-β / 2 * f.pdf ((ℓ t + r t) / 2)) t :=
  Iff.rfl

/-- Left component derivative along a Hotelling solution. -/
lemma IsHotellingSolution.hasDerivAt_left {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt ℓ (α / 2 * f.pdf ((ℓ t + r t) / 2)) t :=
  (hsol t ht).1

/-- Right component derivative along a Hotelling solution. -/
lemma IsHotellingSolution.hasDerivAt_right {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt r (-β / 2 * f.pdf ((ℓ t + r t) / 2)) t :=
  (hsol t ht).2

/-- Continuity of the left trajectory on `[0, ∞)`. -/
lemma IsHotellingSolution.continuousOn_left {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) : ContinuousOn ℓ (Ici 0) := fun _ ht ↦
  (hsol.hasDerivAt_left ht).continuousAt.continuousWithinAt

/-- Continuity of the right trajectory on `[0, ∞)`. -/
lemma IsHotellingSolution.continuousOn_right {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) : ContinuousOn r (Ici 0) := fun _ ht ↦
  (hsol.hasDerivAt_right ht).continuousAt.continuousWithinAt

/-- Global forward existence and uniqueness on `[0, ∞)` for the Hotelling ODE system from any
initial candidate positions `(ℓ₀, r₀)` and opportunism rates `α, β : ℝ`. -/
theorem existsUnique_hotelling_trajectory (f : PositiveC1Density) (α β ℓ₀ r₀ : ℝ) :
    ∃ ℓ r : ℝ → ℝ,
      ℓ 0 = ℓ₀ ∧ r 0 = r₀ ∧
      IsHotellingSolution f α β ℓ r ∧
      ∀ ℓ' r' : ℝ → ℝ, ℓ' 0 = ℓ₀ → r' 0 = r₀ →
        (∀ t ≥ 0,
          HasDerivWithinAt ℓ' (α / 2 * f.pdf ((ℓ' t + r' t) / 2)) (Ici 0) t ∧
          HasDerivWithinAt r' (-β / 2 * f.pdf ((ℓ' t + r' t) / 2)) (Ici 0) t) →
        EqOn ℓ' ℓ (Ici 0) ∧ EqOn r' r (Ici 0) := by
  let v := hotellingField f α β
  have hv : ContDiffOn ℝ 1 v univ := (contDiff_hotellingField f α β).contDiffOn
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (mem_univ (ℓ₀, r₀))
  obtain ⟨C, hCpos, hC⟩ := exists_bound_hotellingField f α β
  have hunb : ¬ BddAbove J := by
    intro hbdd
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
    have hT_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
    have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    let K : Set (ℝ × ℝ) := closedBall (ℓ₀, r₀) (C * sSup J)
    have htrap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K := by
      intro t ht
      have hIcc_sub : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hlip := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun s ↦ v (γ s))
        (fun s hs ↦ (hγ_sol s (hIcc_sub hs)).2.hasDerivWithinAt)
        (fun s _ ↦ hC (γ s))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rw [mem_closedBall, dist_eq_norm, ← hγ0]
      calc ‖γ t - γ 0‖ ≤ C * ‖t - 0‖ := hlip
        _ = C * t := by rw [sub_zero, Real.norm_of_nonneg ht.1]
        _ ≤ C * sSup J := mul_le_mul_of_nonneg_left ht.2.le hCpos.le
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
      (hescape hbdd K (isCompact_closedBall _ _) (subset_univ _))).exists
    exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  let ℓ : ℝ → ℝ := fun t ↦ (γ t).1
  let r : ℝ → ℝ := fun t ↦ (γ t).2
  refine ⟨ℓ, r, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, fun t ht ↦ ?_, ?_⟩
  · have hd := (hγ_sol t (hIci_sub ht)).2
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    exact ⟨h1, h2⟩
  · intro ℓ' r' hℓ'0 hr'0 hsol'
    let γ' : ℝ → ℝ × ℝ := fun t ↦ (ℓ' t, r' t)
    have heq : EqOn γ' γ (Ici 0) :=
      ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
        (fun t ht ↦ ⟨mem_univ _, (hsol' t ht).1.prodMk (hsol' t ht).2⟩)
        (fun t ht ↦ ⟨mem_univ _, (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
        (Prod.ext hℓ'0 hr'0 |>.trans hγ0.symm)
    exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- Any two Hotelling solutions with the same initial positions coincide on `[0, ∞)`. -/
theorem IsHotellingSolution.eqOn_Ici {f : PositiveC1Density} {α β : ℝ} {ℓ₁ r₁ ℓ₂ r₂ : ℝ → ℝ}
    (h1 : IsHotellingSolution f α β ℓ₁ r₁) (h2 : IsHotellingSolution f α β ℓ₂ r₂)
    (hℓ : ℓ₁ 0 = ℓ₂ 0) (hr : r₁ 0 = r₂ 0) :
    EqOn ℓ₁ ℓ₂ (Ici 0) ∧ EqOn r₁ r₂ (Ici 0) := by
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
    (contDiff_hotellingField f α β).contDiffOn
    (γ₁ := fun t ↦ (ℓ₁ t, r₁ t)) (γ₂ := fun t ↦ (ℓ₂ t, r₂ t))
    (fun t ht ↦ ⟨mem_univ _, (h1.hasDerivAt_left ht).hasDerivWithinAt.prodMk
      (h1.hasDerivAt_right ht).hasDerivWithinAt⟩)
    (fun t ht ↦ ⟨mem_univ _, (h2.hasDerivAt_left ht).hasDerivWithinAt.prodMk
      (h2.hasDerivAt_right ht).hasDerivWithinAt⟩)
    (Prod.ext hℓ hr)
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-! ### 4. Invariant, Monotonicity, and Finite-Time Transversal Coalescence -/

private lemma eq_const_on_Ici_of_hasDerivAt_zero {φ : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt φ 0 t) {t : ℝ} (ht : 0 ≤ t) : φ t = φ 0 := by
  have hcont : ContinuousOn φ (Ici 0) := fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Ici (0 : ℝ))) := fun s hs ↦
    (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hzero : ∀ s ∈ interior (Ici (0 : ℝ)), deriv φ s = 0 := fun s hs ↦
    (hd s (interior_subset hs)).deriv
  have hle := convex_Ici (0 : ℝ) |>.image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun s hs ↦ (hzero s hs).le) 0 (le_refl 0) t ht ht
  have hge := convex_Ici (0 : ℝ) |>.mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun s hs ↦ (hzero s hs).ge) 0 (le_refl 0) t ht ht
  linarith

/-- Conserved linear invariant along any Hotelling solution: `β * ℓ t + α * r t` is constant
for all `t ≥ 0`. -/
theorem hotelling_invariant_linear {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) {t : ℝ} (ht : 0 ≤ t) :
    β * ℓ t + α * r t = β * ℓ 0 + α * r 0 := by
  refine eq_const_on_Ici_of_hasDerivAt_zero (φ := fun s ↦ β * ℓ s + α * r s) ?_ ht
  intro s hs
  have h1 := ((hsol.hasDerivAt_left hs).const_mul β).add ((hsol.hasDerivAt_right hs).const_mul α)
  exact h1.congr_deriv (by ring)

/-- When `α ≠ 0` and `β ≠ 0`, `r` and `ℓ` are affine functions of each other along `[0, ∞)`. -/
theorem hotelling_affine_relation {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hα : α ≠ 0) (hβ : β ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    r t = -(β / α) * ℓ t + (β * ℓ 0 + α * r 0) / α ∧
    ℓ t = -(α / β) * r t + (β * ℓ 0 + α * r 0) / β := by
  have hinv := hotelling_invariant_linear hsol ht
  constructor
  · field_simp [hα]; linarith
  · field_simp [hβ]; linarith

/-- Derivative of the midpoint `(ℓ + r) / 2` along a Hotelling solution. -/
theorem hotelling_hasDerivAt_midpoint {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (ℓ s + r s) / 2)
      ((α - β) / 4 * f.pdf ((ℓ t + r t) / 2)) t := by
  have hd := ((hsol.hasDerivAt_left ht).add (hsol.hasDerivAt_right ht)).div_const 2
  exact hd.congr_deriv (by ring)

/-- Derivative of the gap `r - ℓ` along a Hotelling solution. -/
theorem hotelling_hasDerivAt_gap {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ r s - ℓ s) (-((α + β) / 2) * f.pdf ((ℓ t + r t) / 2)) t := by
  have hd := (hsol.hasDerivAt_right ht).sub (hsol.hasDerivAt_left ht)
  exact hd.congr_deriv (by ring)

/-- When `α > 0` and `β > 0`, the derivative of `r - ℓ` is strictly negative at every `t ≥ 0`. -/
theorem hotelling_deriv_gap_neg {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ r s - ℓ s) t < 0 := by
  rw [(hotelling_hasDerivAt_gap hsol ht).deriv]
  have hfpos := f.pos ((ℓ t + r t) / 2)
  nlinarith

/-- When `α > 0`, `ℓ` is strictly increasing on `[0, ∞)`. -/
theorem hotelling_strictMono_left {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hα : 0 < α) :
    StrictMonoOn ℓ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hsol.continuousOn_left fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Ici (0 : ℝ))
  rw [(hsol.hasDerivAt_left ht0).deriv]
  exact mul_pos (half_pos hα) (f.pos _)

/-- When `β > 0`, `r` is strictly decreasing on `[0, ∞)`. -/
theorem hotelling_strictAnti_right {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hβ : 0 < β) :
    StrictAntiOn r (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hsol.continuousOn_right fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Ici (0 : ℝ))
  rw [(hsol.hasDerivAt_right ht0).deriv]
  have hfpos := f.pos ((ℓ t + r t) / 2)
  nlinarith

/-- When `α > 0` and `β > 0`, the gap `r - ℓ` is strictly decreasing on `[0, ∞)`. -/
lemma hotelling_strictAnti_gap {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hα : 0 < α) (hβ : 0 < β) :
    StrictAntiOn (fun t ↦ r t - ℓ t) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (hsol.continuousOn_right.sub hsol.continuousOn_left) fun t ht ↦ ?_
  exact hotelling_deriv_gap_neg hsol hα hβ (interior_subset ht)

/-- Finite-time transversal coalescence: if `α > 0`, `β > 0`, and `ℓ 0 < r 0`, there exists a
unique coalescence time `T > 0` such that `ℓ t < r t` for `t ∈ [0, T)`, `ℓ T = r T`, and
`deriv (fun t ↦ r t - ℓ t) T < 0`. -/
theorem hotelling_finite_time_coalescence {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hα : 0 < α) (hβ : 0 < β) (hinit : ℓ 0 < r 0) :
    ∃! T : ℝ, 0 < T ∧ (∀ t ∈ Ico 0 T, ℓ t < r t) ∧ ℓ T = r T ∧
      deriv (fun t ↦ r t - ℓ t) T < 0 := by
  let g : ℝ → ℝ := fun t ↦ r t - ℓ t
  have hg_anti : StrictAntiOn g (Ici 0) := hotelling_strictAnti_gap hsol hα hβ
  have hg_cont : ContinuousOn g (Ici 0) := hsol.continuousOn_right.sub hsol.continuousOn_left
  obtain ⟨xmin, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hinit.le) f.continuous.continuousOn
  let c : ℝ := f.pdf xmin
  have hc_pos : 0 < c := f.pos xmin
  let k : ℝ := ((α + β) / 2) * c
  have hk_pos : 0 < k := mul_pos (half_pos (add_pos hα hβ)) hc_pos
  have hbound : ∀ t ≥ 0, g t ≥ 0 → g t ≤ g 0 - k * t := by
    intro t ht hgt
    have hderiv_le : ∀ s ∈ interior (Icc (0 : ℝ) t), deriv g s ≤ -k := by
      intro s hs
      have hs0 : 0 ≤ s := (interior_subset hs).1
      have hgs_nn : 0 ≤ g s := by
        rcases eq_or_lt_of_le (interior_subset hs).2 with rfl | hlt
        · exact hgt
        · exact hgt.trans (hg_anti hs0 ht hlt).le
      have hℓ_le : ℓ 0 ≤ ℓ s :=
        (hotelling_strictMono_left hsol hα).monotoneOn (le_refl 0) hs0 hs0
      have hr_le : r s ≤ r 0 :=
        (hotelling_strictAnti_right hsol hβ).antitoneOn (le_refl 0) hs0 hs0
      have hmid_mem : (ℓ s + r s) / 2 ∈ Icc (ℓ 0) (r 0) := by
        have hℓr_s : ℓ s ≤ r s := by dsimp only [g] at hgs_nn; linarith
        exact ⟨by linarith, by linarith⟩
      have hf_ge : c ≤ f.pdf ((ℓ s + r s) / 2) := hmin hmid_mem
      rw [(hotelling_hasDerivAt_gap hsol hs0).deriv]
      dsimp only [k]
      nlinarith
    have hmean := convex_Icc (0 : ℝ) t |>.image_sub_le_mul_sub_of_deriv_le
      (hg_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ ((hotelling_hasDerivAt_gap hsol (interior_subset hs).1).differentiableAt
        ).differentiableWithinAt)
      hderiv_le 0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
    linarith
  let T₁ : ℝ := g 0 / k + 1
  have hT₁_pos : 0 < T₁ := by
    have hg0_pos : 0 < g 0 := sub_pos.mpr hinit
    positivity
  have hgT₁_neg : g T₁ < 0 := by
    by_contra hnn
    push Not at hnn
    have hle := hbound T₁ hT₁_pos.le hnn
    have hmul : k * T₁ = g 0 + k := by dsimp only [T₁]; field_simp [hk_pos.ne']
    linarith
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc' hT₁_pos.le
    (hg_cont.mono Icc_subset_Ici_self) ⟨hgT₁_neg.le, sub_nonneg.mpr hinit.le⟩
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne hT_mem.1 (fun h ↦ ?_)
    have hg0_eq : g 0 = 0 := h ▸ hT_eq
    dsimp only [g] at hg0_eq; linarith
  have hℓr_eq : ℓ T = r T := by dsimp only [g] at hT_eq; linarith
  have hlt_before : ∀ t ∈ Ico 0 T, ℓ t < r t := fun t ht ↦ by
    have hgt : g T < g t := hg_anti ht.1 hT_mem.1 ht.2
    dsimp only [g] at hgt; linarith
  refine ⟨T, ⟨hT_pos, hlt_before, hℓr_eq, hotelling_deriv_gap_neg hsol hα hβ hT_mem.1⟩,
    fun T' hT' ↦ hg_anti.injOn hT'.1.le hT_mem.1 (by dsimp only [g]; linarith [hT'.2.2.1, hT_eq])⟩

/-! ### 5. Midpoint Constancy and Linearity Characterization -/

/-- Along any Hotelling solution, the midpoint `(ℓ t + r t) / 2` is constant on `[0, T]` (`T > 0`)
if and only if `α = β`. -/
theorem hotelling_midpoint_const_iff {f : PositiveC1Density} {α β T : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2) ↔ α = β := by
  constructor
  · intro hconst
    let t₀ : ℝ := T / 2
    have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    have hderiv0 : HasDerivAt (fun t ↦ (ℓ t + r t) / 2) 0 t₀ := by
      refine (hasDerivAt_const t₀ ((ℓ 0 + r 0) / 2)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2] with s hs
      exact hconst s hs
    have heq : (α - β) / 4 * f.pdf ((ℓ t₀ + r t₀) / 2) = 0 :=
      (hotelling_hasDerivAt_midpoint hsol ht₀_Ioo.1.le).unique hderiv0
    have hfpos : f.pdf ((ℓ t₀ + r t₀) / 2) ≠ 0 := (f.pos _).ne'
    rcases mul_eq_zero.mp heq with h | h
    · linarith
    · exact absurd h hfpos
  · intro hαβ t ht
    rw [hαβ] at hsol
    refine eq_const_on_Ici_of_hasDerivAt_zero (φ := fun s ↦ (ℓ s + r s) / 2) (fun s hs ↦ ?_) ht.1
    simpa only [sub_self, zero_div, zero_mul] using hotelling_hasDerivAt_midpoint hsol hs

/-- When `α = β`, `ℓ` and `r` are explicit affine functions of `t` on `[0, ∞)`. -/
theorem hotelling_affine_of_alpha_eq_beta {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hαβ : α = β) {t : ℝ} (ht : 0 ≤ t) :
    ℓ t = (α / 2 * f.pdf ((ℓ 0 + r 0) / 2)) * t + ℓ 0 ∧
    r t = (-β / 2 * f.pdf ((ℓ 0 + r 0) / 2)) * t + r 0 := by
  have hmid : ∀ s ≥ 0, (ℓ s + r s) / 2 = (ℓ 0 + r 0) / 2 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rfl
    · exact (hotelling_midpoint_const_iff hsol hs_pos).mpr hαβ s ⟨hs, le_rfl⟩
  let c₁ : ℝ := α / 2 * f.pdf ((ℓ 0 + r 0) / 2)
  let c₂ : ℝ := -β / 2 * f.pdf ((ℓ 0 + r 0) / 2)
  have hℓ_const : ℓ t - c₁ * t = ℓ 0 - c₁ * 0 := by
    refine eq_const_on_Ici_of_hasDerivAt_zero (φ := fun s ↦ ℓ s - c₁ * s) (fun s hs ↦ ?_) ht
    have hd := (hsol.hasDerivAt_left hs).sub ((hasDerivAt_id' s).const_mul c₁)
    rw [hmid s hs] at hd
    exact hd.congr_deriv (by dsimp only [c₁]; ring)
  have hr_const : r t - c₂ * t = r 0 - c₂ * 0 := by
    refine eq_const_on_Ici_of_hasDerivAt_zero (φ := fun s ↦ r s - c₂ * s) (fun s hs ↦ ?_) ht
    have hd := (hsol.hasDerivAt_right hs).sub ((hasDerivAt_id' s).const_mul c₂)
    rw [hmid s hs] at hd
    exact hd.congr_deriv (by dsimp only [c₂]; ring)
  dsimp only [c₁] at hℓ_const
  dsimp only [c₂] at hr_const
  constructor <;> linarith

/-- Sharp linearity characterization: if `f.pdf` is not constant on any nonempty open interval,
then `ℓ` and `r` are affine on `[0, T]` (`0 < T`) iff `(ℓ + r) / 2` is constant on `[0, T]` iff
`α = β`. -/
theorem hotelling_affine_iff_of_not_locally_const {f : PositiveC1Density} {α β T : ℝ}
    {ℓ r : ℝ → ℝ} (hsol : IsHotellingSolution f α β ℓ r) (hT : 0 < T)
    (hnlc : ∀ a b : ℝ, a < b → ¬ ∃ c : ℝ, ∀ x ∈ Ioo a b, f.pdf x = c) :
    ((∃ a₁ b₁ a₂ b₂ : ℝ, ∀ t ∈ Icc 0 T, ℓ t = a₁ * t + b₁ ∧ r t = a₂ * t + b₂) ↔
      (∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2)) ∧
    ((∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2) ↔ α = β) := by
  have hconst_iff := hotelling_midpoint_const_iff hsol hT
  refine ⟨⟨?_, ?_⟩, hconst_iff⟩
  · rintro ⟨a₁, b₁, a₂, b₂, haff⟩
    by_contra hnot
    have hαβ : α ≠ β := fun h ↦ hnot (hconst_iff.mpr h)
    let k : ℝ := (a₁ + a₂) / 2
    let m₀ : ℝ := (b₁ + b₂) / 2
    have hmid_aff : ∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = k * t + m₀ := fun t ht ↦ by
      have h1 := (haff t ht).1
      have h2 := (haff t ht).2
      dsimp only [k, m₀]; linarith
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hnot
      intro t ht
      rw [hmid_aff t ht, hmid_aff 0 ⟨le_rfl, hT.le⟩, hk0]
      ring
    have hderiv_const : ∀ t ∈ Ioo 0 T,
        α / 2 * f.pdf (k * t + m₀) = a₁ ∧ -β / 2 * f.pdf (k * t + m₀) = a₂ := by
      intro t ht
      have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hdℓ : HasDerivAt ℓ a₁ t := by
        refine (((hasDerivAt_id' t).const_mul a₁).add_const b₁).congr_deriv (by ring)
          |>.congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with s hs
        exact (haff s hs).1
      have hdr : HasDerivAt r a₂ t := by
        refine (((hasDerivAt_id' t).const_mul a₂).add_const b₂).congr_deriv (by ring)
          |>.congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with s hs
        exact (haff s hs).2
      have h1 := (hsol.hasDerivAt_left ht.1.le).unique hdℓ
      have h2 := (hsol.hasDerivAt_right ht.1.le).unique hdr
      rw [hmid_aff t (Ioo_subset_Icc_self ht)] at h1 h2
      exact ⟨h1, h2⟩
    let a : ℝ := min m₀ (k * T + m₀)
    let b : ℝ := max m₀ (k * T + m₀)
    have hrange : a < b ∧ ∀ x ∈ Ioo a b, ∃ t ∈ Ioo 0 T, k * t + m₀ = x := by
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · have hlt : k * T + m₀ < m₀ := by nlinarith
        have ha : a = k * T + m₀ := min_eq_right hlt.le
        have hb : b = m₀ := max_eq_left hlt.le
        refine ⟨by rw [ha, hb]; exact hlt, fun x hx ↦ ⟨(x - m₀) / k, ?_, ?_⟩⟩
        · rw [ha, hb, mem_Ioo] at hx
          exact ⟨div_pos_of_neg_of_neg (by linarith) hk_neg,
            (div_lt_iff_of_neg hk_neg).mpr (by linarith)⟩
        · field_simp [hk_ne]; ring
      · have hlt : m₀ < k * T + m₀ := by nlinarith
        have ha : a = m₀ := min_eq_left hlt.le
        have hb : b = k * T + m₀ := max_eq_right hlt.le
        refine ⟨by rw [ha, hb]; exact hlt, fun x hx ↦ ⟨(x - m₀) / k, ?_, ?_⟩⟩
        · rw [ha, hb, mem_Ioo] at hx
          exact ⟨div_pos (by linarith) hk_pos, (div_lt_iff₀ hk_pos).mpr (by linarith)⟩
        · field_simp [hk_ne]; ring
    by_cases hα0 : α ≠ 0
    · apply hnlc a b hrange.1
      refine ⟨2 * a₁ / α, fun x hx ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hrange.2 x hx
      have h1 := (hderiv_const t ht).1
      field_simp [hα0]; linarith
    · push Not at hα0
      have hβ0 : β ≠ 0 := by intro h; apply hαβ; linarith
      apply hnlc a b hrange.1
      refine ⟨-(2 * a₂ / β), fun x hx ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hrange.2 x hx
      have h2 := (hderiv_const t ht).2
      field_simp [hβ0]; linarith
  · intro hconst
    have hαβ := hconst_iff.mp hconst
    refine ⟨α / 2 * f.pdf ((ℓ 0 + r 0) / 2), ℓ 0, -β / 2 * f.pdf ((ℓ 0 + r 0) / 2), r 0,
      fun t ht ↦ hotelling_affine_of_alpha_eq_beta hsol hαβ ht.1⟩

/-! ### 6. Asymmetric Opportunism and Unwinnable Initial Conditions -/

/-- When `α > β`, the midpoint `(ℓ + r) / 2` is strictly increasing on `[0, ∞)`. -/
theorem hotelling_strictMono_midpoint_of_gt {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hgt : β < α) :
    StrictMonoOn (fun t ↦ (ℓ t + r t) / 2) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((hsol.continuousOn_left.add hsol.continuousOn_right).div_const 2) fun t ht ↦ ?_
  rw [(hotelling_hasDerivAt_midpoint hsol (interior_subset ht)).deriv]
  exact mul_pos (div_pos (sub_pos.mpr hgt) (by norm_num)) (f.pos _)

/-- When `α < β`, the midpoint `(ℓ + r) / 2` is strictly decreasing on `[0, ∞)`. -/
theorem hotelling_strictAnti_midpoint_of_lt {f : PositiveC1Density} {α β : ℝ} {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) (hlt : α < β) :
    StrictAntiOn (fun t ↦ (ℓ t + r t) / 2) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    ((hsol.continuousOn_left.add hsol.continuousOn_right).div_const 2) fun t ht ↦ ?_
  rw [(hotelling_hasDerivAt_midpoint hsol (interior_subset ht)).deriv]
  have hfpos := f.pos ((ℓ t + r t) / 2)
  nlinarith

/-- If `L` is the more eager opportunist (`α > β`), then at any positive coalescence time `T > 0`
with `ℓ T = r T`, the candidates meet strictly to the right of the initial midpoint. -/
theorem hotelling_coalescence_right_of_midpoint {f : PositiveC1Density} {α β T : ℝ}
    {ℓ r : ℝ → ℝ} (hsol : IsHotellingSolution f α β ℓ r) (hgt : β < α) (hT : 0 < T)
    (hmeet : ℓ T = r T) :
    (ℓ 0 + r 0) / 2 < ℓ T := by
  have hmono := hotelling_strictMono_midpoint_of_gt hsol hgt (le_refl 0) hT.le hT
  linarith

/-- At any coalescence time `T > 0` with `ℓ T = r T`, when `α > β`, the more eager opportunist `L`
moves farther than `R` (`r 0 - r T < ℓ T - ℓ 0`). -/
theorem hotelling_coalescence_displacement {f : PositiveC1Density} {α β T : ℝ}
    {ℓ r : ℝ → ℝ} (hsol : IsHotellingSolution f α β ℓ r) (hgt : β < α)
    (hT : 0 < T) (hmeet : ℓ T = r T) :
    r 0 - r T < ℓ T - ℓ 0 := by
  have hright := hotelling_coalescence_right_of_midpoint hsol hgt hT hmeet
  linarith

/-- If `r 0 < 0` and `α > 0`, `β > 0`, then throughout `[0, T]` up to coalescence (`ℓ T = r T`),
`r t < 0` and `(ℓ t + r t) / 2 < 0`, so `L` receives less than half of the vote regardless of
`α`. -/
theorem hotelling_left_never_wins_of_right_neg {f : VoterDensity} {α β T : ℝ}
    {ℓ r : ℝ → ℝ} (hsol : IsHotellingSolution f.toPositiveC1Density α β ℓ r)
    (hα : 0 < α) (hβ : 0 < β) (hr0 : r 0 < 0) (hT : 0 < T) (hmeet : ℓ T = r T) :
    ∀ t ∈ Icc 0 T,
      r t < 0 ∧ (ℓ t + r t) / 2 < 0 ∧
      voteShareLeftNoAbst f.pdf (ℓ t) (r t) < 1 / 2 ∧
      1 / 2 < voteShareRightNoAbst f.pdf (ℓ t) (r t) := by
  have hr_anti := hotelling_strictAnti_right hsol hβ
  have hgap_anti := hotelling_strictAnti_gap hsol hα hβ
  intro t ht
  have hrt_neg : r t < 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hr0
    · exact (hr_anti (le_refl 0) ht.1 ht_pos).trans hr0
  have hℓ_le_r : ℓ t ≤ r t := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact hmeet.le
    · have hgt : r T - ℓ T < r t - ℓ t := hgap_anti ht.1 hT.le ht_lt
      linarith [hmeet]
  have hmid_neg : (ℓ t + r t) / 2 < 0 := by linarith
  refine ⟨hrt_neg, hmid_neg, ?_, ?_⟩
  · exact (voteShareLeftNoAbst_lt_half_iff f (ℓ t) (r t)).mpr hmid_neg
  · exact (voteShareRightNoAbst_gt_half_iff f (ℓ t) (r t)).mpr hmid_neg

end Papers.arxiv_2302_07993
