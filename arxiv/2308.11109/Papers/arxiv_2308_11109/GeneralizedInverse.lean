module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Boudabra, Binghao Wu, "A note on a
   deterministic property to obtain the long run behavior of the range of a stochastic process",
   arXiv:2308.11109, https://arxiv.org/abs/2308.11109. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Renewal.Count

/-!
# Generalized Inverses, Asymptotic Inversion, and Renewal Processes

This module formalizes the theory of right-continuous and left-continuous generalized inverses
of real functions on `[0, ∞)` and their asymptotic inversion properties in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with applications to inverse
transform sampling and renewal counting processes.

## Main declarations

- `Papers.«arxiv-2308.11109».rightGenInv`, `Papers.«arxiv-2308.11109».leftGenInv`,
  `Papers.«arxiv-2308.11109».rightGenInvDual`: `ℝ≥0∞`-valued right-continuous and
  left-continuous generalized inverses and the `EReal`-valued dual right-continuous inverse.
- `Papers.«arxiv-2308.11109».monotone_rightGenInv`,
  `Papers.«arxiv-2308.11109».monotone_leftGenInv`,
  `Papers.«arxiv-2308.11109».leftGenInv_le_rightGenInv`,
  `Papers.«arxiv-2308.11109».rightGenInv_le_leftGenInv_of_lt`,
  `Papers.«arxiv-2308.11109».rightGenInv_lt_top_iff`,
  `Papers.«arxiv-2308.11109».leftGenInv_lt_top_iff`: monotonicity, interleaving, and finiteness.
- `Papers.«arxiv-2308.11109».continuousWithinAt_Ici_rightGenInv`,
  `Papers.«arxiv-2308.11109».continuousWithinAt_Iic_leftGenInv`,
  `Papers.«arxiv-2308.11109».countable_leftGenInv_ne_rightGenInv`,
  `Papers.«arxiv-2308.11109».leftGenInv_ae_eq_rightGenInv`: one-sided continuity and
  almost-everywhere coincidence.
- `Papers.«arxiv-2308.11109».rightGenInvDual_rightGenInv_eq_sInf_Ioi`,
  `Papers.«arxiv-2308.11109».rightGenInvDual_rightGenInv_ae_eq`: double generalized inverse as a
  right limit and almost-everywhere involution on `[0, ∞)`.
- `Papers.«arxiv-2308.11109».tendsto_rightGenInv_div_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_leftGenInv_div_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_rightGenInv_div_atTop_of_tendsto_zero`,
  `Papers.«arxiv-2308.11109».tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero`,
  `Papers.«arxiv-2308.11109».tendsto_rightGenInv_div_zero_of_tendsto_atTop`,
  `Papers.«arxiv-2308.11109».tendsto_leftGenInv_div_atTop_of_tendsto_zero`,
  `Papers.«arxiv-2308.11109».tendsto_leftGenInv_toReal_div_atTop_of_tendsto_zero`,
  `Papers.«arxiv-2308.11109».tendsto_leftGenInv_div_zero_of_tendsto_atTop`,
  `Papers.«arxiv-2308.11109».tendsto_div_of_tendsto_rightGenInv_div`,
  `Papers.«arxiv-2308.11109».tendsto_div_atTop_of_tendsto_rightGenInv_div_zero`,
  `Papers.«arxiv-2308.11109».tendsto_div_zero_of_tendsto_rightGenInv_div_nhds_top`,
  `Papers.«arxiv-2308.11109».tendsto_div_zero_of_tendsto_rightGenInv_toReal_div_atTop`:
  bidirectional asymptotic inversion for `ℓ ∈ (0, ∞)`, `ℓ = 0`, and `ℓ = +∞` (both right- and
  left-continuous generalized inverses).
- `Papers.«arxiv-2308.11109».counterexample_rightGenInv_zero_limit_sqrt`,
  `Papers.«arxiv-2308.11109».counterexample_rightGenInv_zero_limit_sqrt_two`: counterexample to
  the zero-limit upper squeeze using `Real.sqrt`.
- `Papers.«arxiv-2308.11109».quantile_eq_sInf`,
  `Papers.«arxiv-2308.11109».cdf_inverse_sampling`: quantile representation and inverse transform
  sampling.
- `Papers.«arxiv-2308.11109».renewalCount_eq_sSup`,
  `Papers.«arxiv-2308.11109».renewalCount_eq_tsum_ite`,
  `Papers.«arxiv-2308.11109».arrival_eq_sInf_renewalCount`,
  `Papers.«arxiv-2308.11109».renewalCount_eq_rightGenInv`,
  `Papers.«arxiv-2308.11109».renewalCountNat_eq_rightGenInv`,
  `Papers.«arxiv-2308.11109».tendsto_arrival_div_iff_tendsto_renewalCountNat_div`,
  `Papers.«arxiv-2308.11109».tendsto_arrival_div_atTop_iff_tendsto_renewalCountNat_div_zero`,
  `Papers.«arxiv-2308.11109».tendsto_arrival_div_zero_iff_tendsto_renewalCountNat_div_atTop`,
  `Papers.«arxiv-2308.11109».ae_tendsto_renewalCountNat_div_of_isErgodicProcess`:
  generalized-inverse characterization of renewal counts and ergodic renewal limit equivalence.

## Source correspondence

Corresponds to `Continuous_Range.tex` (`arXiv:2308.11109`):
- `\label{genearlized inverse}` and Remark (lines 355–370): `rightGenInv`, `leftGenInv`,
  `rightGenInvDual`, one-sided continuity, countable discrepancy set, a.e. involution, and
  `quantile_eq_sInf`, `cdf_inverse_sampling`.
- `\label{lemma}` and Remark (lines 317–370): `tendsto_rightGenInv_div_of_tendsto`,
  `tendsto_leftGenInv_div_of_tendsto`, `tendsto_rightGenInv_div_atTop_of_tendsto_zero`,
  `tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero`,
  `tendsto_rightGenInv_div_zero_of_tendsto_atTop`,
  `tendsto_leftGenInv_div_atTop_of_tendsto_zero`,
  `tendsto_leftGenInv_toReal_div_atTop_of_tendsto_zero`,
  `tendsto_leftGenInv_div_zero_of_tendsto_atTop`,
  `tendsto_div_of_tendsto_rightGenInv_div`,
  `tendsto_div_atTop_of_tendsto_rightGenInv_div_zero`,
  `tendsto_div_zero_of_tendsto_rightGenInv_div_nhds_top`,
  `tendsto_div_zero_of_tendsto_rightGenInv_toReal_div_atTop`.
- `\label{generalized}` (line 348): `counterexample_rightGenInv_zero_limit_sqrt`,
  `counterexample_rightGenInv_zero_limit_sqrt_two`.
- `\label{renewal}` (lines 402–422): `renewalCount_eq_sSup`, `renewalCount_eq_tsum_ite`,
  `arrival_eq_sInf_renewalCount`, `renewalCount_eq_rightGenInv`,
  `renewalCountNat_eq_rightGenInv`, `tendsto_arrival_div_iff_tendsto_renewalCountNat_div`,
  `tendsto_arrival_div_atTop_iff_tendsto_renewalCountNat_div_zero`,
  `tendsto_arrival_div_zero_iff_tendsto_renewalCountNat_div_atTop`,
  `ae_tendsto_renewalCountNat_div_of_isErgodicProcess`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2308_11109

section DefinitionsAndBasicProperties

/-- The right-continuous generalized inverse of `ξ : ℝ → ℝ` on `[0, ∞)`, taking values in
`ℝ≥0∞` so that empty threshold sets evaluate to `⊤` rather than `0`. -/
noncomputable def rightGenInv (ξ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y < ξ x})

/-- Definitional expansion of `rightGenInv`. -/
theorem rightGenInv_def (ξ : ℝ → ℝ) :
    rightGenInv ξ = fun y ↦ sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y < ξ x}) :=
  (rfl)

/-- Pointwise evaluation of `rightGenInv`. -/
@[simp, grind =]
theorem rightGenInv_apply (ξ : ℝ → ℝ) (y : ℝ) :
    rightGenInv ξ y = sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y < ξ x}) :=
  (rfl)

/-- The left-continuous generalized inverse of `ξ : ℝ → ℝ` on `[0, ∞)`, taking values in
`ℝ≥0∞` so that empty threshold sets evaluate to `⊤` rather than `0`. -/
noncomputable def leftGenInv (ξ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y ≤ ξ x})

/-- Definitional expansion of `leftGenInv`. -/
theorem leftGenInv_def (ξ : ℝ → ℝ) :
    leftGenInv ξ = fun y ↦ sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y ≤ ξ x}) :=
  (rfl)

/-- Pointwise evaluation of `leftGenInv`. -/
@[simp, grind =]
theorem leftGenInv_apply (ξ : ℝ → ℝ) (y : ℝ) :
    leftGenInv ξ y = sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y ≤ ξ x}) :=
  (rfl)

/-- The dual right-continuous generalized inverse of `ζ : ℝ → ℝ≥0∞` at `x : ℝ≥0`, taking
values in `EReal`. -/
noncomputable def rightGenInvDual (ζ : ℝ → ℝ≥0∞) (x : ℝ≥0) : EReal :=
  sInf ((fun y : ℝ ↦ (y : EReal)) '' {y : ℝ | (x : ℝ≥0∞) < ζ y})

/-- Definitional expansion of `rightGenInvDual`. -/
theorem rightGenInvDual_def (ζ : ℝ → ℝ≥0∞) :
    rightGenInvDual ζ =
      fun x : ℝ≥0 ↦ sInf ((fun y : ℝ ↦ (y : EReal)) '' {y : ℝ | (x : ℝ≥0∞) < ζ y}) :=
  (rfl)

/-- Pointwise evaluation of `rightGenInvDual`. -/
@[simp, grind =]
theorem rightGenInvDual_apply (ζ : ℝ → ℝ≥0∞) (x : ℝ≥0) :
    rightGenInvDual ζ x = sInf ((fun y : ℝ ↦ (y : EReal)) '' {y : ℝ | (x : ℝ≥0∞) < ζ y}) :=
  (rfl)

private lemma rightGenInv_le_coe_of_lt {ξ : ℝ → ℝ} {y : ℝ} {x : ℝ≥0} (hx : y < ξ x) :
    rightGenInv ξ y ≤ (x : ℝ≥0∞) :=
  sInf_le ⟨x, hx, rfl⟩

private lemma leftGenInv_le_coe_of_le {ξ : ℝ → ℝ} {y : ℝ} {x : ℝ≥0} (hx : y ≤ ξ x) :
    leftGenInv ξ y ≤ (x : ℝ≥0∞) :=
  sInf_le ⟨x, hx, rfl⟩

/-- The right-continuous generalized inverse of any function `ξ : ℝ → ℝ` is monotone. -/
theorem monotone_rightGenInv (ξ : ℝ → ℝ) : Monotone (rightGenInv ξ) := by
  intro y₁ y₂ hy
  refine sInf_le_sInf ?_
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hy.trans_lt hx, rfl⟩

/-- The left-continuous generalized inverse of any function `ξ : ℝ → ℝ` is monotone. -/
theorem monotone_leftGenInv (ξ : ℝ → ℝ) : Monotone (leftGenInv ξ) := by
  intro y₁ y₂ hy
  refine sInf_le_sInf ?_
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hy.trans hx, rfl⟩

/-- The left-continuous generalized inverse never exceeds the right-continuous generalized
inverse. -/
theorem leftGenInv_le_rightGenInv (ξ : ℝ → ℝ) (y : ℝ) : leftGenInv ξ y ≤ rightGenInv ξ y := by
  refine sInf_le_sInf ?_
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, le_of_lt (show y < ξ x from hx), rfl⟩

/-- The two generalized inverses interleave: for `y₁ < y₂`, the right-continuous generalized
inverse at `y₁` does not exceed the left-continuous generalized inverse at `y₂`. -/
theorem rightGenInv_le_leftGenInv_of_lt (ξ : ℝ → ℝ) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    rightGenInv ξ y₁ ≤ leftGenInv ξ y₂ := by
  refine sInf_le_sInf ?_
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hy.trans_le hx, rfl⟩

/-- The right-continuous generalized inverse at `y` is finite if and only if some nonnegative
`x` satisfies `y < ξ x`. -/
theorem rightGenInv_lt_top_iff (ξ : ℝ → ℝ) (y : ℝ) :
    rightGenInv ξ y < ⊤ ↔ ∃ x : ℝ≥0, y < ξ x := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hempty : ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y < ξ x}) = ∅ := by
      ext z
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      exact (hnone x).not_gt hx
    rw [rightGenInv_apply, hempty, sInf_empty] at h
    exact (lt_irrefl ⊤) h
  · rintro ⟨x, hx⟩
    exact (rightGenInv_le_coe_of_lt hx).trans_lt ENNReal.coe_lt_top

/-- The left-continuous generalized inverse at `y` is finite if and only if some nonnegative `x`
satisfies `y ≤ ξ x`. -/
theorem leftGenInv_lt_top_iff (ξ : ℝ → ℝ) (y : ℝ) :
    leftGenInv ξ y < ⊤ ↔ ∃ x : ℝ≥0, y ≤ ξ x := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hempty : ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' {x : ℝ≥0 | y ≤ ξ x}) = ∅ := by
      ext z
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      exact (hnone x).not_ge hx
    rw [leftGenInv_apply, hempty, sInf_empty] at h
    exact (lt_irrefl ⊤) h
  · rintro ⟨x, hx⟩
    exact (leftGenInv_le_coe_of_le hx).trans_lt ENNReal.coe_lt_top

/-- For any function `ξ : ℝ → ℝ`, `rightGenInv ξ` is right-continuous at every `y : ℝ`. -/
theorem continuousWithinAt_Ici_rightGenInv (ξ : ℝ → ℝ) (y : ℝ) :
    ContinuousWithinAt (rightGenInv ξ) (Set.Ici y) y := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y' hy'
    exact ha.trans_le (monotone_rightGenInv ξ hy')
  · have hex : ∃ x : ℝ≥0, y < ξ x ∧ (x : ℝ≥0∞) < b := by
      by_contra hno
      push Not at hno
      have hle : b ≤ rightGenInv ξ y := by
        rw [rightGenInv_apply]
        refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hno x hx
      exact hle.not_gt hb
    obtain ⟨x, hxy, hxb⟩ := hex
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxy)] with y' hy'
    exact (rightGenInv_le_coe_of_lt hy').trans_lt hxb

/-- For a function `ξ` monotone on `[0, ∞)`, `leftGenInv ξ` is left-continuous at every
`y : ℝ`. -/
theorem continuousWithinAt_Iic_leftGenInv {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0)) (y : ℝ) :
    ContinuousWithinAt (leftGenInv ξ) (Set.Iic y) y := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hex : ∃ x₀ : ℝ≥0, a < (x₀ : ℝ≥0∞) ∧ (x₀ : ℝ≥0∞) < leftGenInv ξ y := by
      have ha_top : a ≠ ⊤ := ha.ne_top
      lift a to ℝ≥0 using ha_top
      by_cases hz : leftGenInv ξ y = ⊤
      · refine ⟨a + 1, ENNReal.coe_lt_coe.2 (lt_add_one a), ?_⟩
        rw [hz]
        exact ENNReal.coe_lt_top
      · obtain ⟨z, hz_eq⟩ : ∃ z : ℝ≥0, leftGenInv ξ y = z := ⟨_, (ENNReal.coe_toNNReal hz).symm⟩
        rw [hz_eq] at ha ⊢
        obtain ⟨x₀, hax, hxz⟩ := exists_between (ENNReal.coe_lt_coe.1 ha)
        exact ⟨x₀, ENNReal.coe_lt_coe.2 hax, ENNReal.coe_lt_coe.2 hxz⟩
    obtain ⟨x₀, hax, hx₀⟩ := hex
    have hlt_y : ξ x₀ < y := by
      by_contra hy_le
      push Not at hy_le
      exact (leftGenInv_le_coe_of_le hy_le).not_gt hx₀
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_y)] with y' hy'
    have hle : (x₀ : ℝ≥0∞) ≤ leftGenInv ξ y' := by
      rw [leftGenInv_apply]
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ENNReal.coe_le_coe.2 ?_
      by_contra hxx₀
      push Not at hxx₀
      have hle_ξ : ξ x ≤ ξ x₀ := hξ x.coe_nonneg x₀.coe_nonneg (NNReal.coe_le_coe.2 hxx₀.le)
      exact (hy'.trans_le hx).not_ge hle_ξ
    exact hax.trans_le hle
  · filter_upwards [self_mem_nhdsWithin] with y' hy'
    exact (monotone_leftGenInv ξ hy').trans_lt hb

/-- The set of points where `leftGenInv ξ` and `rightGenInv ξ` differ is at most countable. -/
theorem countable_leftGenInv_ne_rightGenInv (ξ : ℝ → ℝ) :
    {y : ℝ | leftGenInv ξ y ≠ rightGenInv ξ y}.Countable := by
  refine (monotone_rightGenInv ξ).countable_not_continuousAt.mono ?_
  intro y hy hc
  apply hy
  refine le_antisymm (leftGenInv_le_rightGenInv ξ y) ?_
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio y)) ?_
  filter_upwards [self_mem_nhdsWithin] with y' hy'
  exact rightGenInv_le_leftGenInv_of_lt ξ hy'

/-- The left-continuous and right-continuous generalized inverses agree Lebesgue-almost
everywhere on `ℝ`. -/
theorem leftGenInv_ae_eq_rightGenInv (ξ : ℝ → ℝ) : leftGenInv ξ =ᵐ[volume] rightGenInv ξ := by
  filter_upwards [(countable_leftGenInv_ne_rightGenInv ξ).ae_notMem volume] with y hy
  exact not_not.mp hy

end DefinitionsAndBasicProperties

section DoubleInverse

/-- For any function `ξ : ℝ → ℝ` and `x : ℝ≥0`, `(ξ x : EReal)` is bounded above by the double
generalized inverse `rightGenInvDual (rightGenInv ξ) x`. -/
theorem coe_le_rightGenInvDual_rightGenInv (ξ : ℝ → ℝ) (x : ℝ≥0) :
    (ξ x : EReal) ≤ rightGenInvDual (rightGenInv ξ) x := by
  rw [rightGenInvDual_apply]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  refine EReal.coe_le_coe_iff.2 ?_
  by_contra hy_lt
  push Not at hy_lt
  exact (rightGenInv_le_coe_of_lt hy_lt).not_gt hy

/-- For a function `ξ` monotone on `[0, ∞)`, `rightGenInvDual (rightGenInv ξ) x ≤ ξ (x + δ)`
for every `x : ℝ≥0` and `δ > 0`. -/
theorem rightGenInvDual_rightGenInv_le_of_pos {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    (x : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    rightGenInvDual (rightGenInv ξ) x ≤ (ξ ((x : ℝ) + δ) : EReal) := by
  rw [rightGenInvDual_apply]
  refine sInf_le ⟨ξ ((x : ℝ) + δ), ?_, rfl⟩
  have hadd_le : (x : ℝ≥0∞) + ENNReal.ofReal δ ≤ rightGenInv ξ (ξ ((x : ℝ) + δ)) := by
    rw [rightGenInv_apply]
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    have hlt_u : (x : ℝ) + δ < (u : ℝ) := by
      by_contra hle
      push Not at hle
      have hxδ : (0 : ℝ) ≤ (x : ℝ) + δ := by linarith [x.coe_nonneg]
      exact hu.not_ge (hξ u.coe_nonneg hxδ hle)
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add x.coe_nonneg hδ.le]
    exact ENNReal.ofReal_le_ofReal hlt_u.le
  have hlt : (x : ℝ≥0∞) < (x : ℝ≥0∞) + ENNReal.ofReal δ :=
    ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.ofReal_pos.2 hδ).ne'
  exact hlt.trans_le hadd_le

/-- For a function `ξ` monotone on `[0, ∞)` and any `x : ℝ≥0`, the double generalized inverse
`rightGenInvDual (rightGenInv ξ) x` equals the right limit `(sInf (ξ '' Set.Ioi (x : ℝ)) : EReal)`
of `ξ` at `x`. -/
theorem rightGenInvDual_rightGenInv_eq_sInf_Ioi {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    (x : ℝ≥0) :
    rightGenInvDual (rightGenInv ξ) x = ((sInf (ξ '' Set.Ioi (x : ℝ)) : ℝ) : EReal) := by
  have hne : (ξ '' Set.Ioi (x : ℝ)).Nonempty :=
    ⟨ξ ((x : ℝ) + 1), (x : ℝ) + 1, lt_add_one (x : ℝ), rfl⟩
  have hbdd : BddBelow (ξ '' Set.Ioi (x : ℝ)) := by
    refine ⟨ξ x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hξ x.coe_nonneg (x.coe_nonneg.trans (le_of_lt hz)) (le_of_lt hz)
  refine le_antisymm ?_ ?_
  · have hle_all : ∀ z : ℝ, (x : ℝ) < z → rightGenInvDual (rightGenInv ξ) x ≤ (ξ z : EReal) := by
      intro z hz
      have h := rightGenInvDual_rightGenInv_le_of_pos hξ x (sub_pos.2 hz)
      simpa only [add_sub_cancel] using h
    have hbot : rightGenInvDual (rightGenInv ξ) x ≠ ⊥ := by
      intro hbot
      have h := (coe_le_rightGenInvDual_rightGenInv ξ x).trans_eq hbot
      exact (EReal.bot_lt_coe (ξ x)).not_ge h
    have htop : rightGenInvDual (rightGenInv ξ) x ≠ ⊤ := by
      intro htop
      have h := htop.symm.le.trans (rightGenInvDual_rightGenInv_le_of_pos hξ x zero_lt_one)
      exact (EReal.coe_lt_top (ξ ((x : ℝ) + 1))).not_ge h
    lift rightGenInvDual (rightGenInv ξ) x to ℝ using ⟨htop, hbot⟩ with r
    rw [EReal.coe_le_coe_iff]
    refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.1 (hle_all z hz)
  · rw [rightGenInvDual_apply]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hy_lt
    push Not at hy_lt
    have hle_all : ∀ δ : ℝ, 0 < δ → rightGenInv ξ y ≤ (x : ℝ≥0∞) + ENNReal.ofReal δ := by
      intro δ hδ
      have hlt_ξ : y < ξ ((x : ℝ) + δ) :=
        hy_lt.trans_le (csInf_le hbdd ⟨(x : ℝ) + δ, lt_add_of_pos_right _ hδ, rfl⟩)
      let xδ : ℝ≥0 := ⟨(x : ℝ) + δ, by linarith [x.coe_nonneg]⟩
      have hle := rightGenInv_le_coe_of_lt (x := xδ) hlt_ξ
      have hxδ_eq : (xδ : ℝ≥0∞) = (x : ℝ≥0∞) + ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add x.coe_nonneg hδ.le]
        rfl
      exact hle.trans_eq hxδ_eq
    have hle_x : rightGenInv ξ y ≤ (x : ℝ≥0∞) := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      by_cases hb_top : b = ⊤
      · subst hb_top; exact le_top
      lift b to ℝ≥0 using hb_top
      have hbx : (x : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hb)
      have hpos : 0 < (b : ℝ) - (x : ℝ) := sub_pos.2 hbx
      have h := hle_all ((b : ℝ) - (x : ℝ)) hpos
      have heq : (x : ℝ≥0∞) + ENNReal.ofReal ((b : ℝ) - (x : ℝ)) = (b : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add x.coe_nonneg hpos.le,
          add_sub_cancel, ENNReal.ofReal_coe_nnreal]
      exact h.trans_eq heq
    exact hle_x.not_gt hy

/-- For a function `ξ` monotone on `[0, ∞)`, `ξ t` converges in `EReal` from the right at
`x : ℝ≥0` to `rightGenInvDual (rightGenInv ξ) x`. -/
theorem tendsto_coe_nhdsGT_rightGenInvDual_rightGenInv {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (x : ℝ≥0) :
    Tendsto (fun t : ℝ ↦ (ξ t : EReal)) (𝓝[>] (x : ℝ))
      (𝓝 (rightGenInvDual (rightGenInv ξ) x)) := by
  rw [rightGenInvDual_rightGenInv_eq_sInf_Ioi hξ x, EReal.tendsto_coe]
  have hmono : MonotoneOn ξ (Set.Ioi (x : ℝ)) := fun a ha b hb hab ↦
    hξ (x.coe_nonneg.trans ha.le) (x.coe_nonneg.trans hb.le) hab
  have hbdd : BddBelow (ξ '' Set.Ioi (x : ℝ)) := by
    refine ⟨ξ x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hξ x.coe_nonneg (x.coe_nonneg.trans hz.le) hz.le
  exact hmono.tendsto_nhdsGT hbdd

/-- At every right-continuity point `x : ℝ≥0` of a function `ξ` monotone on `[0, ∞)`, the double
generalized inverse `rightGenInvDual (rightGenInv ξ) x` equals `(ξ x : EReal)`. -/
theorem rightGenInvDual_rightGenInv_eq_of_continuousWithinAt {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) {x : ℝ≥0}
    (hc : ContinuousWithinAt ξ (Set.Ici (x : ℝ)) (x : ℝ)) :
    rightGenInvDual (rightGenInv ξ) x = (ξ x : EReal) := by
  have h1 := tendsto_coe_nhdsGT_rightGenInvDual_rightGenInv hξ x
  have h2 : Tendsto (fun t : ℝ ↦ (ξ t : EReal)) (𝓝[>] (x : ℝ)) (𝓝 (ξ x : EReal)) := by
    rw [EReal.tendsto_coe]
    exact hc.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h1 h2

/-- For a function `ξ` monotone on `[0, ∞)`, the double generalized inverse
`rightGenInvDual (rightGenInv ξ)` coincides with `ξ` Lebesgue-almost everywhere on `[0, ∞)`. -/
theorem rightGenInvDual_rightGenInv_ae_eq {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0)) :
    (fun x : ℝ ↦ rightGenInvDual (rightGenInv ξ) x.toNNReal) =ᵐ[volume.restrict (Set.Ici 0)]
      (fun x ↦ (ξ x : EReal)) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hξ.countable_not_continuousWithinAt.ae_notMem volume] with x hx hx_mem
  have hc : ContinuousWithinAt ξ (Set.Ici 0) x := by
    by_contra hnc
    exact hx ⟨hx_mem, hnc⟩
  have hcx : ContinuousWithinAt ξ (Set.Ici (x.toNNReal : ℝ)) (x.toNNReal : ℝ) := by
    have hx_eq : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx_mem
    rw [hx_eq]
    exact hc.mono (Set.Ici_subset_Ici.2 hx_mem)
  have heq := rightGenInvDual_rightGenInv_eq_of_continuousWithinAt hξ hcx
  simpa only [Real.coe_toNNReal x hx_mem] using heq

end DoubleInverse

section AsymptoticInversion

private lemma rightGenInv_gt_of_lt_on_tail {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (htail : ∀ x : ℝ, M ≤ x → ξ x < c * x)
    {y : ℝ} (hy : max (ξ M) (c * M) < y) :
    ENNReal.ofReal (y / c) ≤ leftGenInv ξ y := by
  rw [leftGenInv_apply]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  have hMx : M < (x : ℝ) := by
    by_contra hle
    push Not at hle
    exact ((le_max_left (ξ M) (c * M)).trans_lt hy).not_ge
      (le_trans hx (hξ x.coe_nonneg hM hle))
  have hy_lt : y < c * (x : ℝ) := hx.trans_lt (htail (x : ℝ) hMx.le)
  have hdiv : y / c < (x : ℝ) := (div_lt_iff₀ hc).2 (by linarith)
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hdiv.le

private lemma leftGenInv_div_ge_of_tendsto_lt {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    {ℓ c : ℝ} (hc : 0 < c) (hℓc : ℓ < c) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 ℓ)) :
    ∀ᶠ y : ℝ in atTop, 0 < y ∧ ENNReal.ofReal (y / c) ≤ leftGenInv ξ y := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hℓc))
  let M := max T 1
  have hM : 0 ≤ M := by positivity
  have htail : ∀ x : ℝ, M ≤ x → ξ x < c * x := fun x hx ↦
    (div_lt_iff₀ (by linarith [le_max_right T 1] : 0 < x)).1 (hT x ((le_max_left T 1).trans hx))
  filter_upwards [eventually_gt_atTop (max (max (ξ M) (c * M)) 0)] with y hy
  exact ⟨(le_max_right _ 0).trans_lt hy,
    rightGenInv_gt_of_lt_on_tail hξ hc hM htail ((le_max_left _ 0).trans_lt hy)⟩

private lemma rightGenInv_le_div_of_eventually_lt {ξ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlim : ∀ᶠ x : ℝ in atTop, c < ξ x / x) :
    ∀ᶠ y : ℝ in atTop, 0 < y ∧ rightGenInv ξ y ≤ ENNReal.ofReal (y / c) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlim
  let M := max T 1
  filter_upwards [eventually_gt_atTop (max (c * M) 0)] with y hy
  have hy0 : 0 < y := (le_max_right _ 0).trans_lt hy
  have hyM : c * M < y := (le_max_left _ 0).trans_lt hy
  have hyM_div : max T 1 < y / c := (lt_div_iff₀ hc).2 (by simpa only [M, mul_comm] using hyM)
  let x₀ : ℝ≥0 := ⟨y / c, div_nonneg hy0.le hc.le⟩
  have hx₀_ge : T ≤ (x₀ : ℝ) := (le_max_left T 1).trans hyM_div.le
  have hx₀_pos : 0 < (x₀ : ℝ) :=
    (by positivity : (0 : ℝ) < 1).trans ((le_max_right T 1).trans_lt hyM_div)
  have hc_lt := (lt_div_iff₀ hx₀_pos).1 (hT x₀ hx₀_ge)
  have hmul : c * (x₀ : ℝ) = y := by
    change c * (y / c) = y
    exact mul_div_cancel₀ _ hc.ne'
  have hy_lt : y < ξ x₀ := by linarith
  refine ⟨hy0, (rightGenInv_le_coe_of_lt hy_lt).trans_eq ENNReal.ofReal_coe_nnreal.symm⟩

private lemma tendsto_ξ_atTop_of_div_pos {ξ : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 ℓ)) :
    Tendsto ξ atTop atTop := by
  have hhalf : ∀ᶠ x : ℝ in atTop, (ℓ / 2) * x ≤ ξ x := by
    filter_upwards [hlim.eventually (eventually_gt_nhds (by linarith : ℓ / 2 < ℓ)),
      eventually_gt_atTop (0 : ℝ)] with x hx hxp
    exact (le_div_iff₀ hxp).1 hx.le
  exact tendsto_atTop_mono' atTop hhalf (tendsto_id.const_mul_atTop (by positivity))

private lemma rightGenInv_lt_top_of_tendsto_atTop {ξ : ℝ → ℝ} (hlim : Tendsto ξ atTop atTop)
    (y : ℝ) : rightGenInv ξ y < ⊤ := by
  obtain ⟨x, hx0, hxy⟩ := ((hlim.eventually (eventually_gt_atTop y)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  exact (rightGenInv_lt_top_iff ξ y).2 ⟨⟨x, hxy⟩, hx0⟩

private lemma inv_lt_of_lt_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < b⁻¹) :
    b < a⁻¹ := by
  simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.2 hb) ha).2 h

private lemma lt_inv_of_inv_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a⁻¹ < b) :
    b⁻¹ < a := by
  simpa only [inv_inv] using (inv_lt_inv₀ hb (inv_pos.2 ha)).2 h

/-- **Asymptotic inversion for positive finite slope (right-continuous inverse).** If `ξ` is
monotone on `[0, ∞)` and `ξ(x) / x → ℓ > 0` as `x → ∞`, then `rightGenInv ξ y < ∞` for all `y`
and `(rightGenInv ξ y).toReal / y → ℓ⁻¹` as `y → ∞`. -/
theorem tendsto_rightGenInv_div_of_tendsto {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 ℓ)) :
    (∀ y, rightGenInv ξ y < ⊤) ∧
      Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop (𝓝 ℓ⁻¹) := by
  have hfin : ∀ y, rightGenInv ξ y < ⊤ :=
    rightGenInv_lt_top_of_tendsto_atTop (tendsto_ξ_atTop_of_div_pos hℓ hlim)
  refine ⟨hfin, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have ha' : max a (ℓ⁻¹ / 2) < ℓ⁻¹ := max_lt ha (by linarith [inv_pos.2 hℓ])
    have ha0 : 0 < max a (ℓ⁻¹ / 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨c, hℓc, hca⟩ := exists_between (inv_lt_of_lt_inv ha0 hℓ ha')
    have hc : 0 < c := hℓ.trans hℓc
    filter_upwards [leftGenInv_div_ge_of_tendsto_lt hξ hc hℓc hlim] with y ⟨hy0, hle_left⟩
    have hreal : y / c ≤ (rightGenInv ξ y).toReal :=
      (ENNReal.toReal_mono (hfin y).ne (hle_left.trans (leftGenInv_le_rightGenInv ξ y))).trans_eq'
        (ENNReal.toReal_ofReal (div_nonneg hy0.le hc.le))
    have hdiv : c⁻¹ ≤ (rightGenInv ξ y).toReal / y := by
      rw [inv_eq_one_div, le_div_iff₀ hy0]
      calc (1 : ℝ) / c * y = y / c := by ring
        _ ≤ (rightGenInv ξ y).toReal := hreal
    exact ((le_max_left a (ℓ⁻¹ / 2)).trans_lt (inv_lt_of_lt_inv hc ha0 hca)).trans_le hdiv
  · have hb0 : 0 < b := (inv_pos.2 hℓ).trans hb
    obtain ⟨c, hbc, hcℓ⟩ := exists_between (lt_inv_of_inv_lt hℓ hb0 hb)
    have hc : 0 < c := (inv_pos.2 hb0).trans hbc
    filter_upwards [rightGenInv_le_div_of_eventually_lt hc
      (hlim.eventually (eventually_gt_nhds hcℓ))] with y ⟨hy0, hle⟩
    have hreal : (rightGenInv ξ y).toReal ≤ y / c :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg hy0.le hc.le) hle
    have hdiv : (rightGenInv ξ y).toReal / y ≤ c⁻¹ := by
      rw [div_le_iff₀ hy0]
      calc (rightGenInv ξ y).toReal ≤ y / c := hreal
        _ = c⁻¹ * y := by ring
    exact hdiv.trans_lt (lt_inv_of_inv_lt hb0 hc hbc)

/-- **Asymptotic inversion for positive finite slope (left-continuous inverse).** If `ξ` is
monotone on `[0, ∞)` and `ξ(x) / x → ℓ > 0` as `x → ∞`, then `leftGenInv ξ y < ∞` for all `y`
and `(leftGenInv ξ y).toReal / y → ℓ⁻¹` as `y → ∞`. -/
theorem tendsto_leftGenInv_div_of_tendsto {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 ℓ)) :
    (∀ y, leftGenInv ξ y < ⊤) ∧
      Tendsto (fun y : ℝ ↦ (leftGenInv ξ y).toReal / y) atTop (𝓝 ℓ⁻¹) := by
  obtain ⟨hfin_r, hlim_r⟩ := tendsto_rightGenInv_div_of_tendsto hξ hℓ hlim
  have hfin_l : ∀ y, leftGenInv ξ y < ⊤ :=
    fun y ↦ (leftGenInv_le_rightGenInv ξ y).trans_lt (hfin_r y)
  refine ⟨hfin_l, ?_⟩
  have hshift : Tendsto (fun y : ℝ ↦ (rightGenInv ξ (y - 1)).toReal / (y - 1) * ((y - 1) / y))
      atTop (𝓝 (ℓ⁻¹ * 1)) := by
    refine (hlim_r.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).mul ?_
    have hratio : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at hratio
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne']
  rw [mul_one] at hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift hlim_r ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hy1 : 0 < y - 1 := sub_pos.2 hy
    have hle_real : (rightGenInv ξ (y - 1)).toReal ≤ (leftGenInv ξ y).toReal :=
      ENNReal.toReal_mono (hfin_l y).ne (rightGenInv_le_leftGenInv_of_lt ξ (sub_one_lt y))
    calc (rightGenInv ξ (y - 1)).toReal / (y - 1) * ((y - 1) / y)
        = (rightGenInv ξ (y - 1)).toReal / y := by field_simp [hy1.ne', hy0.ne']
      _ ≤ (leftGenInv ξ y).toReal / y := div_le_div_of_nonneg_right hle_real hy0.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hfin_r y).ne (leftGenInv_le_rightGenInv ξ y)) hy.le

/-- **Asymptotic inversion for zero slope (extended ratio).** If `ξ` is monotone on `[0, ∞)`
and `ξ(x) / x → 0` as `x → ∞`, then `rightGenInv ξ y / ENNReal.ofReal y → ⊤` in `ℝ≥0∞` as
`y → ∞`. -/
theorem tendsto_rightGenInv_div_atTop_of_tendsto_zero {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ rightGenInv ξ y / ENNReal.ofReal y) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  let c : ℝ := (2 * ((M : ℝ) + 1))⁻¹
  have hc : 0 < c := by positivity
  filter_upwards [leftGenInv_div_ge_of_tendsto_lt hξ hc hc hlim] with y ⟨hy0, hle_left⟩
  have hle_right : ENNReal.ofReal (y / c) ≤ rightGenInv ξ y :=
    hle_left.trans (leftGenInv_le_rightGenInv ξ y)
  have hdiv_eq : ENNReal.ofReal c⁻¹ = ENNReal.ofReal (y / c) / ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_div_of_pos hy0]
    congr 1
    field_simp [hy0.ne', hc.ne']
  have hM_lt : (M : ℝ≥0∞) < ENNReal.ofReal c⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    simp only [c, inv_inv]
    linarith [M.coe_nonneg]
  exact hM_lt.trans_le (hdiv_eq ▸ ENNReal.div_le_div_right hle_right (ENNReal.ofReal y))

/-- **Asymptotic inversion for zero slope (real ratio).** If `ξ` is monotone on `[0, ∞)`,
`ξ(x) / x → 0` as `x → ∞`, and `ξ` exceeds every real threshold on `[0, ∞)`, then
`(rightGenInv ξ y).toReal / y → ∞` as `y → ∞`. -/
theorem tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0))
    (hunbdd : ∀ y : ℝ, ∃ x : ℝ≥0, y < ξ x) :
    Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop atTop := by
  have hfin : ∀ y, rightGenInv ξ y < ⊤ := fun y ↦ (rightGenInv_lt_top_iff ξ y).2 (hunbdd y)
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  refine (tendsto_rightGenInv_div_atTop_of_tendsto_zero hξ hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_toReal (hfin y).ne]

/-- **Asymptotic inversion for infinite slope.** If `ξ(x) / x → ∞` as `x → ∞`, then
`rightGenInv ξ y < ∞` for all `y` and `(rightGenInv ξ y).toReal / y → 0` as `y → ∞`. -/
theorem tendsto_rightGenInv_div_zero_of_tendsto_atTop {ξ : ℝ → ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop atTop) :
    (∀ y, rightGenInv ξ y < ⊤) ∧
      Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop (𝓝 0) := by
  have hξ_atTop : Tendsto ξ atTop atTop := by
    have hge : ∀ᶠ x : ℝ in atTop, x ≤ ξ x := by
      filter_upwards [hlim.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with x hx hxp
      simpa only [one_mul] using (le_div_iff₀ hxp).1 hx
    exact tendsto_atTop_mono' atTop hge tendsto_id
  have hfin : ∀ y, rightGenInv ξ y < ⊤ := rightGenInv_lt_top_of_tendsto_atTop hξ_atTop
  refine ⟨hfin, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact ha.trans_le (div_nonneg ENNReal.toReal_nonneg hy.le)
  · let c : ℝ := 2 / b
    have hc : 0 < c := by positivity
    filter_upwards [rightGenInv_le_div_of_eventually_lt hc
      (hlim.eventually (eventually_gt_atTop c))] with y ⟨hy0, hle⟩
    have hreal : (rightGenInv ξ y).toReal ≤ y / c :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg hy0.le hc.le) hle
    have hdiv : (rightGenInv ξ y).toReal / y ≤ b / 2 := by
      rw [div_le_iff₀ hy0]
      calc (rightGenInv ξ y).toReal ≤ y / c := hreal
        _ = (b / 2) * y := by simp only [c]; field_simp [hb.ne']
    exact hdiv.trans_lt (by linarith)

/-- **Asymptotic inversion for zero slope (left-continuous inverse, extended ratio).** If `ξ`
is monotone on `[0, ∞)` and `ξ(x) / x → 0` as `x → ∞`, then
`leftGenInv ξ y / ENNReal.ofReal y → ⊤` in `ℝ≥0∞` as `y → ∞`. -/
theorem tendsto_leftGenInv_div_atTop_of_tendsto_zero {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ leftGenInv ξ y / ENNReal.ofReal y) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  let c : ℝ := (2 * ((M : ℝ) + 1))⁻¹
  have hc : 0 < c := by positivity
  filter_upwards [leftGenInv_div_ge_of_tendsto_lt hξ hc hc hlim] with y ⟨hy0, hle_left⟩
  have hdiv_eq : ENNReal.ofReal c⁻¹ = ENNReal.ofReal (y / c) / ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_div_of_pos hy0]
    congr 1
    field_simp [hy0.ne', hc.ne']
  have hM_lt : (M : ℝ≥0∞) < ENNReal.ofReal c⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    simp only [c, inv_inv]
    linarith [M.coe_nonneg]
  exact hM_lt.trans_le (hdiv_eq ▸ ENNReal.div_le_div_right hle_left (ENNReal.ofReal y))

/-- **Asymptotic inversion for zero slope (left-continuous inverse, real ratio).** If `ξ` is
monotone on `[0, ∞)`, `ξ(x) / x → 0` as `x → ∞`, and `ξ` eventually reaches every real
threshold on `[0, ∞)`, then `(leftGenInv ξ y).toReal / y → ∞` as `y → ∞`. -/
theorem tendsto_leftGenInv_toReal_div_atTop_of_tendsto_zero {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0))
    (hunbdd : ∀ y : ℝ, ∃ x : ℝ≥0, y ≤ ξ x) :
    Tendsto (fun y : ℝ ↦ (leftGenInv ξ y).toReal / y) atTop atTop := by
  have hfin : ∀ y, leftGenInv ξ y < ⊤ := fun y ↦ (leftGenInv_lt_top_iff ξ y).2 (hunbdd y)
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  refine (tendsto_leftGenInv_div_atTop_of_tendsto_zero hξ hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_toReal (hfin y).ne]

/-- **Asymptotic inversion for infinite slope (left-continuous inverse).** If `ξ(x) / x → ∞` as
`x → ∞`, then `leftGenInv ξ y < ∞` for all `y` and `(leftGenInv ξ y).toReal / y → 0` as
`y → ∞`. -/
theorem tendsto_leftGenInv_div_zero_of_tendsto_atTop {ξ : ℝ → ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop atTop) :
    (∀ y, leftGenInv ξ y < ⊤) ∧
      Tendsto (fun y : ℝ ↦ (leftGenInv ξ y).toReal / y) atTop (𝓝 0) := by
  obtain ⟨hfin_r, hlim_r⟩ := tendsto_rightGenInv_div_zero_of_tendsto_atTop hlim
  have hfin_l : ∀ y, leftGenInv ξ y < ⊤ :=
    fun y ↦ (leftGenInv_le_rightGenInv ξ y).trans_lt (hfin_r y)
  refine ⟨hfin_l, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_r ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact div_nonneg ENNReal.toReal_nonneg hy.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hfin_r y).ne (leftGenInv_le_rightGenInv ξ y)) hy.le

private lemma lt_apply_of_rightGenInv_toReal_lt {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    {y x : ℝ} (hx : 0 ≤ x) (hfin : rightGenInv ξ y < ⊤)
    (hlt : (rightGenInv ξ y).toReal < x) : y < ξ x := by
  let x₀ : ℝ≥0 := ⟨x, hx⟩
  have hpos : 0 < (x₀ : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  have hlt_enn : rightGenInv ξ y < (x₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt
  have hex : ∃ u : ℝ≥0, y < ξ u ∧ (u : ℝ≥0∞) < (x₀ : ℝ≥0∞) := by
    by_contra hno
    push Not at hno
    have hle : (x₀ : ℝ≥0∞) ≤ rightGenInv ξ y := by
      rw [rightGenInv_apply]
      refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hno u hu
    exact hle.not_gt hlt_enn
  obtain ⟨u, hyu, hux⟩ := hex
  exact hyu.trans_le (hξ u.coe_nonneg hx (NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hux).le))

private lemma apply_le_of_lt_rightGenInv_toReal {ξ : ℝ → ℝ} {y x : ℝ} (hx : 0 ≤ x)
    (hlt : x < (rightGenInv ξ y).toReal) : ξ x ≤ y := by
  let x₀ : ℝ≥0 := ⟨x, hx⟩
  have hne_top : rightGenInv ξ y ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hlt
    linarith
  have hlt_enn : (x₀ : ℝ≥0∞) < rightGenInv ξ y := by
    rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hx hlt)).2 hlt
  by_contra hy_lt
  push Not at hy_lt
  exact (rightGenInv_le_coe_of_lt (x := x₀) hy_lt).not_gt hlt_enn

private lemma eventually_div_gt_of_rightGenInv_div_lt {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hfin : ∀ y, rightGenInv ξ y < ⊤) {c : ℝ} (hc : 0 < c)
    (hlt : ∀ᶠ y : ℝ in atTop, (rightGenInv ξ y).toReal / y < c) :
    ∀ᶠ x : ℝ in atTop, c⁻¹ < ξ x / x := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hlt
  filter_upwards [eventually_gt_atTop (max (c * max Y 1) 0)] with x hx
  have hx0 : 0 < x := (le_max_right _ 0).trans_lt hx
  have hxY : max Y 1 < x / c := (lt_div_iff₀ hc).2 (by linarith [(le_max_left _ 0).trans_lt hx])
  let y : ℝ := x / c
  have hy0 : 0 < y := by linarith [le_max_right Y 1]
  have hy_ge : Y ≤ y := (le_max_left Y 1).trans hxY.le
  have hlt_real : (rightGenInv ξ y).toReal < x := by
    have h := (div_lt_iff₀ hy0).1 (hY y hy_ge)
    simpa only [y, mul_div_cancel₀ _ hc.ne'] using h
  have hy_lt : y < ξ x := lt_apply_of_rightGenInv_toReal_lt hξ hx0.le (hfin y) hlt_real
  rw [lt_div_iff₀ hx0]
  calc c⁻¹ * x = y := by simp only [y]; ring
    _ < ξ x := hy_lt

private lemma eventually_div_le_of_lt_rightGenInv_div {ξ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlt : ∀ᶠ y : ℝ in atTop, c < (rightGenInv ξ y).toReal / y) :
    ∀ᶠ x : ℝ in atTop, ξ x / x ≤ c⁻¹ := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hlt
  filter_upwards [eventually_gt_atTop (max (c * max Y 1) 0)] with x hx
  have hx0 : 0 < x := (le_max_right _ 0).trans_lt hx
  have hxY : max Y 1 < x / c := (lt_div_iff₀ hc).2 (by linarith [(le_max_left _ 0).trans_lt hx])
  let y : ℝ := x / c
  have hy0 : 0 < y := by linarith [le_max_right Y 1]
  have hy_ge : Y ≤ y := (le_max_left Y 1).trans hxY.le
  have hlt_real : x < (rightGenInv ξ y).toReal := by
    have h := (lt_div_iff₀ hy0).1 (hY y hy_ge)
    simpa only [y, mul_div_cancel₀ _ hc.ne'] using h
  have hle_y : ξ x ≤ y := apply_le_of_lt_rightGenInv_toReal hx0.le hlt_real
  rw [div_le_iff₀ hx0]
  calc ξ x ≤ y := hle_y
    _ = c⁻¹ * x := by simp only [y]; ring

/-- **Converse asymptotic inversion for positive finite slope.** If `ξ` is monotone on
`[0, ∞)`, `rightGenInv ξ y < ∞` for all `y`, and `(rightGenInv ξ y).toReal / y → r > 0` as
`y → ∞`, then `ξ(x) / x → r⁻¹` as `x → ∞`. -/
theorem tendsto_div_of_tendsto_rightGenInv_div {ξ : ℝ → ℝ} (hξ : MonotoneOn ξ (Set.Ici 0))
    (hfin : ∀ y, rightGenInv ξ y < ⊤) {r : ℝ} (hr : 0 < r)
    (hlim : Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop (𝓝 r)) :
    Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 r⁻¹) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha' : max a (r⁻¹ / 2) < r⁻¹ := max_lt ha (by linarith [inv_pos.2 hr])
    have ha0 : 0 < max a (r⁻¹ / 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨c, hrc, hca⟩ := exists_between (inv_lt_of_lt_inv ha0 hr ha')
    have hc : 0 < c := hr.trans hrc
    filter_upwards [eventually_div_gt_of_rightGenInv_div_lt hξ hfin hc
      (hlim.eventually (eventually_lt_nhds hrc))] with x hx
    exact ((le_max_left a (r⁻¹ / 2)).trans_lt (inv_lt_of_lt_inv hc ha0 hca)).trans hx
  · have hb0 : 0 < b := (inv_pos.2 hr).trans hb
    obtain ⟨c, hbc, hcr⟩ := exists_between (lt_inv_of_inv_lt hr hb0 hb)
    have hc : 0 < c := (inv_pos.2 hb0).trans hbc
    filter_upwards [eventually_div_le_of_lt_rightGenInv_div hc
      (hlim.eventually (eventually_gt_nhds hcr))] with x hx
    exact hx.trans_lt (lt_inv_of_inv_lt hb0 hc hbc)

/-- **Converse asymptotic inversion for infinite slope.** If `ξ` is monotone on `[0, ∞)`,
`rightGenInv ξ y < ∞` for all `y`, and `(rightGenInv ξ y).toReal / y → 0` as `y → ∞`, then
`ξ(x) / x → ∞` as `x → ∞`. -/
theorem tendsto_div_atTop_of_tendsto_rightGenInv_div_zero {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hfin : ∀ y, rightGenInv ξ y < ⊤)
    (hlim : Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ξ x / x) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  let c : ℝ := (M' + 1)⁻¹
  have hc : 0 < c := by positivity
  filter_upwards [eventually_div_gt_of_rightGenInv_div_lt hξ hfin hc
    (hlim.eventually (eventually_lt_nhds hc))] with x hx
  have hle : M ≤ c⁻¹ := by
    simp only [c, inv_inv]
    exact (le_max_left M 1).trans (by linarith)
  exact hle.trans hx.le

/-- **Converse asymptotic inversion for zero slope (extended ratio).** If `ξ` is monotone on
`[0, ∞)` and `rightGenInv ξ y / ENNReal.ofReal y → ⊤` in `ℝ≥0∞` as `y → ∞`, then `ξ(x) / x → 0`
as `x → ∞`. -/
theorem tendsto_div_zero_of_tendsto_rightGenInv_div_nhds_top {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0))
    (hlim : Tendsto (fun y : ℝ ↦ rightGenInv ξ y / ENNReal.ofReal y) atTop (𝓝 ⊤)) :
    Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlow : Tendsto (fun x : ℝ ↦ ξ 0 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [hlow.eventually (eventually_gt_nhds ha),
      eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (0 : ℝ)] with x hax hx0 hxp
    exact hax.trans_le (div_le_div_of_nonneg_right (hξ le_rfl hx0 hx0) hxp.le)
  · let M : ℝ≥0 := ⟨2 / b, by positivity⟩
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim M)
    filter_upwards [eventually_gt_atTop (max (2 * max Y 1 / b) 1)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans ((le_max_right _ 1).trans_lt hx)
    have hxy : max Y 1 < (b / 2) * x := by
      have h1 : 2 * max Y 1 / b < x := (le_max_left _ 1).trans_lt hx
      have h2 := (div_lt_iff₀ hb).1 h1
      linarith
    let y : ℝ := (b / 2) * x
    have hy_ge : Y ≤ y := (le_max_left Y 1).trans hxy.le
    have hy0 : 0 < y := mul_pos (half_pos hb) hx0
    by_contra hle
    push Not at hle
    have hlt_ξ : y < ξ x := by
      calc y = (b / 2) * x := rfl
        _ < b * x := mul_lt_mul_of_pos_right (half_lt_self hb) hx0
        _ ≤ ξ x := (le_div_iff₀ hx0).1 hle
    let x₀ : ℝ≥0 := ⟨x, hx0.le⟩
    have hle_inv : rightGenInv ξ y ≤ (x₀ : ℝ≥0∞) := rightGenInv_le_coe_of_lt hlt_ξ
    have hdiv_le : rightGenInv ξ y / ENNReal.ofReal y ≤ (M : ℝ≥0∞) := by
      have heq : (x₀ : ℝ≥0∞) / ENNReal.ofReal y = (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hy0,
          ← ENNReal.ofReal_coe_nnreal]
        congr 1
        change x / ((b / 2) * x) = 2 / b
        field_simp [hb.ne', hx0.ne']
      exact heq ▸ ENNReal.div_le_div_right hle_inv (ENNReal.ofReal y)
    exact (hY y hy_ge).not_ge hdiv_le

/-- **Converse asymptotic inversion for zero slope (real ratio).** If `ξ` is monotone on
`[0, ∞)`, `rightGenInv ξ y < ∞` for all `y`, and `(rightGenInv ξ y).toReal / y → ∞` as `y → ∞`,
then `ξ(x) / x → 0` as `x → ∞`. -/
theorem tendsto_div_zero_of_tendsto_rightGenInv_toReal_div_atTop {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Set.Ici 0)) (hfin : ∀ y, rightGenInv ξ y < ⊤)
    (hlim : Tendsto (fun y : ℝ ↦ (rightGenInv ξ y).toReal / y) atTop atTop) :
    Tendsto (fun x : ℝ ↦ ξ x / x) atTop (𝓝 0) := by
  refine tendsto_div_zero_of_tendsto_rightGenInv_div_nhds_top hξ ?_
  refine (ENNReal.tendsto_ofReal_nhds_top.2 hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_toReal (hfin y).ne]

end AsymptoticInversion

section ErratumCounterexample

/-- For `y ≥ 0`, the right-continuous generalized inverse of `Real.sqrt` is `y ^ 2`. -/
theorem rightGenInv_sqrt_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    rightGenInv Real.sqrt y = ENNReal.ofReal (y ^ 2) := by
  rw [rightGenInv_apply]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    by_cases hb_top : b = ⊤
    · subst hb_top; exact le_top
    lift b to ℝ≥0 using hb_top
    have hb_pos : 0 < (b : ℝ) := by
      by_contra hnb
      have hb0 : (b : ℝ) = 0 := le_antisymm (not_lt.1 hnb) b.coe_nonneg
      have hb_nn : b = 0 := NNReal.coe_injective hb0
      rw [hb_nn, ENNReal.coe_zero] at hb
      exact not_lt_bot hb
    have hb_gt : y ^ 2 < (b : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal] at hb
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).1 hb
    have hlt_sqrt : y < Real.sqrt b := Real.lt_sqrt_of_sq_lt hb_gt
    exact sInf_le ⟨b, hlt_sqrt, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsq : y ^ 2 ≤ (x : ℝ) := ((Real.lt_sqrt hy).1 hx).le
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hsq

/-- **Counterexample to the zero-limit upper squeeze.** The function `ξ(x) = √x` is monotone on
`[0, ∞)` and satisfies `ξ(x) / x → 0`, yet for every `ε > 0` and `T : ℝ` there exists `x ≥ T`
with `x > 0` and `x / ε < (rightGenInv Real.sqrt x).toReal`. -/
theorem counterexample_rightGenInv_zero_limit_sqrt :
    MonotoneOn Real.sqrt (Set.Ici 0) ∧
      Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ T : ℝ, ∃ x ≥ T, 0 < x ∧ x / ε < (rightGenInv Real.sqrt x).toReal := by
  refine ⟨fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h, ?_, ?_⟩
  · have heq : ∀ᶠ x : ℝ in atTop, Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
      calc Real.sqrt x / x = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
        _ = (Real.sqrt x)⁻¹ := by field_simp [hne]
    exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr'
      (heq.mono fun _ h ↦ h.symm)
  · intro ε hε T
    refine ⟨max T (1 / ε + 1), le_max_left _ _, ?_, ?_⟩
    · have hpos : 0 < 1 / ε + 1 := by positivity
      exact hpos.trans_le (le_max_right _ _)
    · let x := max T (1 / ε + 1)
      have hx_gt : 1 / ε < x := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hx0 : 0 ≤ x := (div_nonneg zero_le_one hε.le).trans hx_gt.le
      rw [rightGenInv_sqrt_of_nonneg hx0, ENNReal.toReal_ofReal (sq_nonneg x), sq]
      have hx_pos : 0 < x := (div_nonneg zero_le_one hε.le).trans_lt hx_gt
      have h1 : x / ε = x * (1 / ε) := by ring
      rw [h1]
      exact mul_lt_mul_of_pos_left hx_gt hx_pos

/-- Concrete witness at `ε = 1` and `x = 2` for `Real.sqrt`: `(rightGenInv Real.sqrt 2).toReal`
equals `4`, exceeding `2 / 1`. -/
theorem counterexample_rightGenInv_zero_limit_sqrt_two :
    (rightGenInv Real.sqrt 2).toReal = 4 ∧ (2 : ℝ) / 1 < (rightGenInv Real.sqrt 2).toReal := by
  have h4 : (rightGenInv Real.sqrt 2).toReal = 4 := by
    rw [rightGenInv_sqrt_of_nonneg (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact ⟨h4, by rw [h4]; norm_num⟩

end ErratumCounterexample

section InverseTransformSampling

/-- The quantile function of any measure `μ` on `ℝ` equals the infimum of points whose
cumulative distribution function reaches `y`. -/
theorem quantile_eq_sInf (μ : Measure ℝ) (y : ℝ) :
    μ.quantile y = sInf {x : ℝ | y ≤ ProbabilityTheory.cdf μ x} :=
  MeasureTheory.Measure.quantile_def μ y

/-- **Inverse transform sampling.** For any probability measure `μ` on `ℝ`, pushing the uniform
measure on `(0, 1)` forward along `μ.quantile` recovers `μ`. -/
theorem cdf_inverse_sampling (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile = μ :=
  MeasureTheory.Measure.map_quantile_volume_Ioo μ

end InverseTransformSampling

section RenewalEquivalence

/-- The renewal counting process `renewalCount T t ω` equals the supremum in `ℝ≥0∞` of arrival
indices `n` satisfying `arrival T n ω ≤ t`. -/
theorem renewalCount_eq_sSup {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.renewalCount T t ω =
      sSup ((fun n : ℕ ↦ (n : ℝ≥0∞)) '' {n : ℕ | TauCeti.Probability.arrival T n ω ≤ t}) := by
  by_cases htop : TauCeti.Probability.renewalCount T t ω = ⊤
  · rw [htop]
    refine le_antisymm ?_ le_top
    rw [le_sSup_iff]
    intro b hb
    by_contra hbt
    have hb_ne : b ≠ ⊤ := fun h ↦ hbt (le_of_eq h.symm)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb_ne
    have hmem : (n : ℝ≥0∞) ∈
        (fun n : ℕ ↦ (n : ℝ≥0∞)) '' {n : ℕ | TauCeti.Probability.arrival T n ω ≤ t} :=
      ⟨n, TauCeti.Probability.renewalCount_eq_top_iff.1 htop n, rfl⟩
    exact hn.not_ge (hb hmem)
  · obtain ⟨m, hm⟩ := TauCeti.Probability.exists_renewalCount_eq_natCast htop
    rw [hm]
    refine le_antisymm ?_ ?_
    · refine le_sSup ⟨m, ?_, rfl⟩
      exact TauCeti.Probability.natCast_le_renewalCount_iff.1 hm.ge
    · refine sSup_le ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hm ▸ TauCeti.Probability.natCast_le_renewalCount_iff.2 hn

/-- The renewal counting process `renewalCount T t ω` equals the indicator series
`∑' n, 1_{arrival T (n + 1) ω ≤ t}`. -/
theorem renewalCount_eq_tsum_ite {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.renewalCount T t ω =
      ∑' n : ℕ, if TauCeti.Probability.arrival T (n + 1) ω ≤ t then (1 : ℝ≥0∞) else 0 :=
  TauCeti.Probability.renewalCount_def T t ω

/-- The `n`-th arrival time `arrival T n ω` equals the infimum of nonnegative times `t` at which
the renewal count reaches `n`. -/
theorem arrival_eq_sInf_renewalCount {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    (TauCeti.Probability.arrival T n ω : ℝ≥0∞) =
      sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
        {t : ℝ≥0 | (n : ℝ≥0∞) ≤ TauCeti.Probability.renewalCount T t ω}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.coe_le_coe.2 (TauCeti.Probability.natCast_le_renewalCount_iff.1 ht)
  · refine sInf_le ⟨TauCeti.Probability.arrival T n ω, ?_, rfl⟩
    exact TauCeti.Probability.natCast_le_renewalCount_iff.2 le_rfl

/-- The renewal counting process `renewalCount T t ω` equals `rightGenInv` applied to the
ceiling-extended arrival time function `x ↦ arrival T ⌈x⌉₊ ω`. -/
theorem renewalCount_eq_rightGenInv {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.renewalCount T t ω =
      rightGenInv (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) t := by
  rw [rightGenInv_apply]
  by_cases htop : TauCeti.Probability.renewalCount T t ω = ⊤
  · rw [htop]
    have hempty : ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) ''
        {x : ℝ≥0 | (t : ℝ) < (TauCeti.Probability.arrival T ⌈(x : ℝ)⌉₊ ω : ℝ)}) = ∅ := by
      ext z
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      have hle := TauCeti.Probability.renewalCount_eq_top_iff.1 htop ⌈(x : ℝ)⌉₊
      exact hx.not_ge (NNReal.coe_le_coe.2 hle)
    rw [hempty, sInf_empty]
  · obtain ⟨m, hm⟩ := TauCeti.Probability.exists_renewalCount_eq_natCast htop
    obtain ⟨hm1, hm2⟩ := TauCeti.Probability.renewalCount_eq_natCast_iff.1 hm
    rw [hm]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ENNReal.coe_le_coe.2 ?_
      by_contra hlt
      push Not at hlt
      have hceil : ⌈(x : ℝ)⌉₊ ≤ m := Nat.ceil_le.2 (NNReal.coe_le_coe.2 hlt.le)
      have harr : TauCeti.Probability.arrival T ⌈(x : ℝ)⌉₊ ω ≤ t :=
        (TauCeti.Probability.monotone_arrival T ω hceil).trans hm1
      exact hx.not_ge (NNReal.coe_le_coe.2 harr)
    · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      by_cases hb_top : b = ⊤
      · subst hb_top; exact le_top
      lift b to ℝ≥0 using hb_top
      have hmb : (m : ℝ≥0) < b := ENNReal.coe_lt_coe.1 hb
      have hceil : m < ⌈(b : ℝ)⌉₊ := by
        rw [Nat.lt_ceil]
        exact NNReal.coe_lt_coe.2 hmb
      have harr : t < TauCeti.Probability.arrival T ⌈(b : ℝ)⌉₊ ω :=
        hm2.trans_le (TauCeti.Probability.monotone_arrival T ω hceil)
      exact sInf_le ⟨b, NNReal.coe_lt_coe.2 harr, rfl⟩

/-- On a nonexplosive path, the natural-valued renewal count `renewalCountNat T t ω` equals
`rightGenInv` applied to `x ↦ arrival T ⌈x⌉₊ ω`. -/
theorem renewalCountNat_eq_rightGenInv {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    (TauCeti.Probability.renewalCountNat T t ω : ℝ≥0∞) =
      rightGenInv (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) t :=
  (TauCeti.Probability.natCast_renewalCountNat hω t).trans
    (renewalCount_eq_rightGenInv T t ω)

private lemma monotoneOn_arrival_ceil {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    MonotoneOn (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦
    NNReal.coe_le_coe.2 (TauCeti.Probability.monotone_arrival T ω (Nat.ceil_mono hxy))

private lemma tendsto_ceil_div_atTop :
    Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ) / x) atTop (𝓝 1) := by
  have hup : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (one_le_div hx).2 (Nat.le_ceil x)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt := Nat.ceil_lt_add_one hx.le
    calc (⌈x⌉₊ : ℝ) / x ≤ (x + 1) / x := div_le_div_of_nonneg_right hlt.le hx.le
      _ = 1 + x⁻¹ := by field_simp [hx.ne']

private lemma tendsto_ceil_atTop : Tendsto (fun x : ℝ ↦ ⌈x⌉₊) atTop atTop :=
  tendsto_atTop.2 fun n ↦ eventually_atTop.2 ⟨(n : ℝ), fun _ hx ↦
    Nat.cast_le.1 (hx.trans (Nat.le_ceil _))⟩

private lemma tendsto_arrival_ceil_div_of_tendsto {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω} {γ : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival T n ω : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ) / x) atTop (𝓝 γ) := by
  have hmul : Tendsto
      (fun x : ℝ ↦ ((TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ) / ⌈x⌉₊) * ((⌈x⌉₊ : ℝ) / x))
      atTop (𝓝 (γ * 1)) := (h.comp tendsto_ceil_atTop).mul tendsto_ceil_div_atTop
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hceil_pos : (0 : ℝ) < ⌈x⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 hx)
  field_simp [hceil_pos.ne', hx.ne']

private lemma tendsto_renewalCountNat_div_iff_rightGenInv_div {Ω : Type*} {T : ℕ → Ω → ℝ≥0}
    {ω : Ω} (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    (l : Filter ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / t) atTop l ↔
      Tendsto (fun y : ℝ ↦
        (rightGenInv (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) y).toReal / y)
        atTop l := by
  have heq : ∀ t : ℝ≥0,
      (TauCeti.Probability.renewalCountNat T t ω : ℝ) =
        (rightGenInv (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) t).toReal :=
    fun t ↦ by
      have hcast := renewalCountNat_eq_rightGenInv hω t
      simpa only [ENNReal.toReal_natCast] using congrArg ENNReal.toReal hcast
  constructor
  · intro h
    refine (h.comp (Real.tendsto_toNNReal_atTop_iff.2 tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, id_eq, heq y.toNNReal, Real.coe_toNNReal y hy]
  · intro h
    refine (h.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr' ?_
    filter_upwards with t
    simp only [Function.comp_apply, id_eq, heq t]

private lemma rightGenInv_arrival_ceil_lt_top {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (y : ℝ) :
    rightGenInv (fun x : ℝ ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)) y < ⊤ := by
  rcases le_or_gt 0 y with hy | hy
  · let t : ℝ≥0 := ⟨y, hy⟩
    have hlt := TauCeti.Probability.tendsto_arrival_atTop_iff.1 hω t
    rwa [renewalCount_eq_rightGenInv T t ω] at hlt
  · have hlt0 : y < (TauCeti.Probability.arrival T ⌈(0 : ℝ)⌉₊ ω : ℝ) :=
      hy.trans_le (TauCeti.Probability.arrival T ⌈(0 : ℝ)⌉₊ ω).coe_nonneg
    exact (rightGenInv_le_coe_of_lt (x := 0) hlt0).trans_lt ENNReal.coe_lt_top

/-- **Bidirectional renewal limit equivalence.** For any `γ > 0`, the average arrival times
`arrival T n ω / n` converge to `γ` if and only if the renewal counting rate
`renewalCountNat T t ω / t` converges to `γ⁻¹`. -/
theorem tendsto_arrival_div_iff_tendsto_renewalCountNat_div {Ω : Type*} {T : ℕ → Ω → ℝ≥0}
    {ω : Ω} {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival T n ω : ℝ) / n) atTop (𝓝 γ) ↔
      Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / t)
        atTop (𝓝 γ⁻¹) := by
  let ξ : ℝ → ℝ := fun x ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)
  have hξ_mono := monotoneOn_arrival_ceil T ω
  constructor
  · intro h
    have hξ_lim := tendsto_arrival_ceil_div_of_tendsto h
    obtain ⟨hfin, hinv_lim⟩ := tendsto_rightGenInv_div_of_tendsto hξ_mono hγ hξ_lim
    have hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop := by
      rw [TauCeti.Probability.tendsto_arrival_atTop_iff]
      intro t
      rw [renewalCount_eq_rightGenInv T t ω]
      exact hfin t
    exact (tendsto_renewalCountNat_div_iff_rightGenInv_div hω (𝓝 γ⁻¹)).2 hinv_lim
  · intro h
    have hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop := by
      by_contra hnot
      have hzero : Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / t)
          atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun t ↦ by
          simp [TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hnot t]
      exact (inv_pos.2 hγ).ne' (tendsto_nhds_unique h hzero)
    have hfin := rightGenInv_arrival_ceil_lt_top hω
    have hinv_lim := (tendsto_renewalCountNat_div_iff_rightGenInv_div hω (𝓝 γ⁻¹)).1 h
    have hξ_lim := tendsto_div_of_tendsto_rightGenInv_div hξ_mono hfin (inv_pos.2 hγ) hinv_lim
    rw [inv_inv] at hξ_lim
    refine (hξ_lim.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp [Nat.ceil_natCast]

/-- **Infinite-mean renewal limit equivalence.** On a nonexplosive path, the average arrival times
`arrival T n ω / n` diverge to `+∞` if and only if the renewal counting rate
`renewalCountNat T t ω / t` converges to `0`. -/
theorem tendsto_arrival_div_atTop_iff_tendsto_renewalCountNat_div_zero {Ω : Type*}
    {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival T n ω : ℝ) / n) atTop atTop ↔
      Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / t)
        atTop (𝓝 0) := by
  let ξ : ℝ → ℝ := fun x ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)
  have hξ_mono := monotoneOn_arrival_ceil T ω
  have hfin := rightGenInv_arrival_ceil_lt_top hω
  constructor
  · intro h
    have hξ_lim : Tendsto (fun x : ℝ ↦ ξ x / x) atTop atTop := by
      have hmul : Tendsto
          (fun x : ℝ ↦ ((TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ) / ⌈x⌉₊) * ((⌈x⌉₊ : ℝ) / x))
          atTop atTop :=
        (h.comp tendsto_ceil_atTop).atTop_mul_pos zero_lt_one tendsto_ceil_div_atTop
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hceil_pos : (0 : ℝ) < ⌈x⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 hx)
      dsimp only [ξ]
      field_simp [hceil_pos.ne', hx.ne']
    exact (tendsto_renewalCountNat_div_iff_rightGenInv_div hω (𝓝 0)).2
      (tendsto_rightGenInv_div_zero_of_tendsto_atTop hξ_lim).2
  · intro h
    have hinv_lim := (tendsto_renewalCountNat_div_iff_rightGenInv_div hω (𝓝 0)).1 h
    have hξ_lim := tendsto_div_atTop_of_tendsto_rightGenInv_div_zero hξ_mono hfin hinv_lim
    refine (hξ_lim.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp [Nat.ceil_natCast]

/-- **Zero-mean renewal limit equivalence.** On a nonexplosive path, the average arrival times
`arrival T n ω / n` converge to `0` if and only if the renewal counting rate
`renewalCountNat T t ω / t` diverges to `+∞`. -/
theorem tendsto_arrival_div_zero_iff_tendsto_renewalCountNat_div_atTop {Ω : Type*}
    {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival T n ω : ℝ) / n) atTop (𝓝 0) ↔
      Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / t)
        atTop atTop := by
  let ξ : ℝ → ℝ := fun x ↦ (TauCeti.Probability.arrival T ⌈x⌉₊ ω : ℝ)
  have hξ_mono := monotoneOn_arrival_ceil T ω
  have hfin := rightGenInv_arrival_ceil_lt_top hω
  constructor
  · intro h
    have hξ_lim := tendsto_arrival_ceil_div_of_tendsto h
    have hunbdd : ∀ y : ℝ, ∃ x : ℝ≥0, y < ξ x := fun y ↦ by
      obtain ⟨x, hx⟩ := (rightGenInv_lt_top_iff ξ y).1 (hfin y)
      exact ⟨x, hx⟩
    exact (tendsto_renewalCountNat_div_iff_rightGenInv_div hω atTop).2
      (tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero hξ_mono hξ_lim hunbdd)
  · intro h
    have hinv_lim := (tendsto_renewalCountNat_div_iff_rightGenInv_div hω atTop).1 h
    have hξ_lim :=
      tendsto_div_zero_of_tendsto_rightGenInv_toReal_div_atTop hξ_mono hfin hinv_lim
    refine (hξ_lim.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp [Nat.ceil_natCast]

/-- **Ergodic renewal strong law.** If `Y : ℕ → Ω → ℝ≥0` is an ergodic process on a probability
space `(Ω, P)` with `Integrable (fun ω ↦ (Y 0 ω : ℝ)) P` and positive mean
`0 < ∫ ω, (Y 0 ω : ℝ) ∂P`, then almost surely `arrival Y n ω / n → ∫ ω', (Y 0 ω' : ℝ) ∂P` and
`renewalCountNat Y t ω / t → (∫ ω', (Y 0 ω' : ℝ) ∂P)⁻¹`. -/
theorem ae_tendsto_renewalCountNat_div_of_isErgodicProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ≥0}
    (hY : ProbabilityTheory.IsErgodicProcess Y P)
    (hY_int : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hY_pos : 0 < ∫ ω, (Y 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival Y n ω : ℝ) / n) atTop
          (𝓝 (∫ ω', (Y 0 ω' : ℝ) ∂P)) ∧
        Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat Y t ω : ℝ) / t) atTop
          (𝓝 (∫ ω', (Y 0 ω' : ℝ) ∂P)⁻¹) := by
  have hmeas : Measurable (fun x : ℝ≥0 ↦ (x : ℝ)) := measurable_coe_nnreal_real
  have hces := hY.ae_tendsto_cesaro_integral hmeas hY_int
  filter_upwards [hces] with ω hω
  have harr : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.arrival Y n ω : ℝ) / n) atTop
      (𝓝 (∫ ω', (Y 0 ω' : ℝ) ∂P)) := by
    refine hω.congr fun n ↦ ?_
    simp [TauCeti.Probability.arrival_def, div_eq_inv_mul]
  exact ⟨harr, (tendsto_arrival_div_iff_tendsto_renewalCountNat_div hY_pos).1 harr⟩

end RenewalEquivalence

end Papers.arxiv_2308_11109
