module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Foundational Definitions for Twisted Recurrence on `[0, 1]`

Foundational definitions and helper APIs for Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), formalized on the canonical unit interval `I := Set.Icc (0 : ℝ) 1` under
standard Lean axioms.

## Main declarations

- **Bounded variation norm**: `bvNorm`, `bvNorm_def`, `bvNorm_nonneg`, `abs_le_bvNorm`,
  `bvNorm_indicator_ordConnected_le_three`, `bvNorm_indicator_ball_le_three`,
  `bvNorm_le_three_of_unimodal`, `boundedVariationOn_measurable`, `boundedVariationOn_integrable`.
- **Decay of correlations (`L¹` vs `BV`)**: `HasL1BVCorrelationDecay`,
  `hasL1BVCorrelationDecay_def`, `hasL1BVCorrelationDecay_iff`, `HasL1BVCorrelationDecay.nonneg`,
  `measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay`.
- **Ahlfors regularity**: `IsUpperAhlforsRegular`, `IsAhlforsRegular`,
  `IsAhlforsRegular.isUpperAhlforsRegular`, `IsUpperAhlforsRegular.nullSingletonClass`,
  `IsUpperAhlforsRegular.dim_le_one`, `IsUpperAhlforsRegular.measure_ball_add_le`.
- **Target ball radius**: `HasBallRadiusProperty`, `targetRadius`,
  `HasBallRadiusProperty.nullSingletonClass`, `NullSingletonClass.hasBallRadiusProperty`,
  `nullSingletonClass_iff_hasBallRadiusProperty`, `targetRadius_mem_Ioo`,
  `measure_ball_targetRadius`, `targetRadius_le_of_le_measure_ball`, `targetRadius_lt_max_sub`,
  `not_mem_ball_targetRadius_zero_or_one`, `lipschitzWith_targetRadius`.
- **Recurrence sets and piecewise regularity**: `metricRecurrenceSet`, `twistedRecurrenceEvent`,
  `twistedRecurrenceSet`, `twistedRecurrenceEventSource`, `twistedRecurrenceSetSource`,
  `IsPiecewiseLipschitz`, `IsPiecewiseMonotone`, `IsPiecewiseLipschitz.measurable`,
  `measurableSet_twistedRecurrenceEvent`, `measurableSet_twistedRecurrenceEventSource`,
  `measurableSet_twistedRecurrenceSet`, `measurableSet_twistedRecurrenceSetSource`.

## Source correspondence

- `main.tex`:
  - Section 1 (`uar`, `def1`, Remark 1): `bvNorm`, `HasL1BVCorrelationDecay`,
    `measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay`, `IsUpperAhlforsRegular`,
    `IsAhlforsRegular`, `HasBallRadiusProperty`, `targetRadius`, `metricRecurrenceSet`,
    `twistedRecurrenceSet`, `twistedRecurrenceSetSource`, `IsPiecewiseLipschitz`,
    `IsPiecewiseMonotone`.
  - Section 3 (`lemma3`): `lipschitzWith_targetRadius`.
  Both `twistedRecurrenceSetSource` (target ball $B(f(x), r_n(x))$) and `twistedRecurrenceSet`
  (target ball $B(f(x), r_n(f(x)))$) are defined; see `README.md` for details.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Bounded Variation Norm on `[0, 1]` -/

section BoundedVariation

/-- Total variation plus supremum norm on `I := Set.Icc (0 : ℝ) 1`:
`‖g‖_{\mathrm{BV}} = V_0^1(g) + \sup_{x \in [0,1]} |g(x)|`. -/
noncomputable def bvNorm (g : I → ℝ) : ℝ :=
  (eVariationOn g Set.univ).toReal + ⨆ x : I, |g x|

/-- Definitional unfolding of `bvNorm`. -/
theorem bvNorm_def (g : I → ℝ) :
    bvNorm g = (eVariationOn g Set.univ).toReal + ⨆ x : I, |g x| := rfl

/-- The bounded variation norm `bvNorm g` is always nonnegative. -/
theorem bvNorm_nonneg (g : I → ℝ) : 0 ≤ bvNorm g :=
  add_nonneg ENNReal.toReal_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)

/-- Every constant function on `I` has bounded variation on `Set.univ`. -/
theorem boundedVariationOn_const (c : ℝ) : BoundedVariationOn (fun _ : I => c) Set.univ := by
  have hvar : eVariationOn (fun _ : I => c) Set.univ = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro _ _ _ _
    exact edist_self c
  rw [BoundedVariationOn, hvar]
  exact ENNReal.zero_ne_top

/-- The bounded variation norm of a constant function `c` on `I` equals `|c|`. -/
@[simp]
theorem bvNorm_const (c : ℝ) : bvNorm (fun _ : I => c) = |c| := by
  have hvar : eVariationOn (fun _ : I => c) Set.univ = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro _ _ _ _
    exact edist_self c
  simp [bvNorm, hvar]

/-- For a function of bounded variation on `I`, every pointwise absolute value is bounded above by
`bvNorm g`. -/
theorem abs_le_bvNorm {g : I → ℝ} (hg : BoundedVariationOn g Set.univ) (x : I) :
    |g x| ≤ bvNorm g := by
  have hbdd : BddAbove (Set.range (fun y : I => |g y|)) := by
    refine ⟨|g 0| + (eVariationOn g Set.univ).toReal, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hdist : |g y - g 0| ≤ (eVariationOn g Set.univ).toReal := by
      simpa only [Real.dist_eq] using hg.dist_le (Set.mem_univ y) (Set.mem_univ (0 : I))
    calc
      |g y| = |(g y - g 0) + g 0| := by ring_nf
      _ ≤ |g y - g 0| + |g 0| := abs_add_le _ _
      _ ≤ |g 0| + (eVariationOn g Set.univ).toReal := by linarith
  exact (le_ciSup hbdd x).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- Any metric ball in `I` is order-connected. -/
theorem ordConnected_ball (y : I) (r : ℝ) : (Metric.ball y r).OrdConnected := by
  refine ⟨fun a ha b hb x hx => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ha hb ⊢
  have hax : (a : ℝ) ≤ x := hx.1
  have hxb : (x : ℝ) ≤ b := hx.2
  constructor <;> linarith

/-- The indicator function of an order-connected subset of `I` has bounded variation and `bvNorm`
at most `3`. -/
theorem bvNorm_indicator_ordConnected_le_three {S : Set I} (hS : S.OrdConnected) :
    BoundedVariationOn (S.indicator (1 : I → ℝ)) Set.univ ∧
      bvNorm (S.indicator (1 : I → ℝ)) ≤ 3 := by
  classical
  let g : I → ℝ := S.indicator (1 : I → ℝ)
  have hevar : eVariationOn g Set.univ ≤ 2 := by
    refine iSup_le ?_
    rintro ⟨n, ⟨u, hu, -⟩⟩
    let A : Finset ℕ := (Finset.range n).filter (fun i => u i ∉ S ∧ u (i + 1) ∈ S)
    let B : Finset ℕ := (Finset.range n).filter (fun i => u i ∈ S ∧ u (i + 1) ∉ S)
    have hA_sub : (A : Set ℕ).Subsingleton := by
      intro i hi j hj
      dsimp only [A] at hi hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle1 : u (i + 1) ≤ u j := hu (Nat.succ_le_of_lt hlt)
        have hle2 : u j ≤ u (j + 1) := hu (Nat.le_succ j)
        exact hj.2.1 (hS.out hi.2.2 hj.2.2 ⟨hle1, hle2⟩)
      · have hle1 : u (j + 1) ≤ u i := hu (Nat.succ_le_of_lt hlt)
        have hle2 : u i ≤ u (i + 1) := hu (Nat.le_succ i)
        exact hi.2.1 (hS.out hj.2.2 hi.2.2 ⟨hle1, hle2⟩)
    have hB_sub : (B : Set ℕ).Subsingleton := by
      intro i hi j hj
      dsimp only [B] at hi hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle1 : u i ≤ u (i + 1) := hu (Nat.le_succ i)
        have hle2 : u (i + 1) ≤ u j := hu (Nat.succ_le_of_lt hlt)
        exact hi.2.2 (hS.out hi.2.1 hj.2.1 ⟨hle1, hle2⟩)
      · have hle1 : u j ≤ u (j + 1) := hu (Nat.le_succ j)
        have hle2 : u (j + 1) ≤ u i := hu (Nat.succ_le_of_lt hlt)
        exact hj.2.2 (hS.out hj.2.1 hi.2.1 ⟨hle1, hle2⟩)
    have hterm : ∀ i ∈ Finset.range n,
        edist (g (u (i + 1))) (g (u i)) ≤
          (if i ∈ A then (1 : ℝ≥0∞) else 0) + (if i ∈ B then 1 else 0) := by
      intro i hi
      by_cases h1 : u i ∈ S <;> by_cases h2 : u (i + 1) ∈ S
      · have hzero : g (u (i + 1)) = g (u i) := by simp [g, h1, h2]
        simp [hzero]
      · have hiB : i ∈ B := by
          dsimp only [B]
          exact Finset.mem_filter.mpr ⟨hi, h1, h2⟩
        have hdist : edist (g (u (i + 1))) (g (u i)) = 1 := by
          simp [g, h1, h2, edist_dist]
        simp [hiB, hdist]
      · have hiA : i ∈ A := by
          dsimp only [A]
          exact Finset.mem_filter.mpr ⟨hi, h1, h2⟩
        have hdist : edist (g (u (i + 1))) (g (u i)) = 1 := by
          simp [g, h1, h2, edist_dist]
        simp [hiA, hdist]
      · have hzero : g (u (i + 1)) = g (u i) := by simp [g, h1, h2]
        simp [hzero]
    calc
      ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
          ≤ ∑ i ∈ Finset.range n,
              ((if i ∈ A then (1 : ℝ≥0∞) else 0) + (if i ∈ B then 1 else 0)) :=
            Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range n, if i ∈ A then (1 : ℝ≥0∞) else 0) +
            (∑ i ∈ Finset.range n, if i ∈ B then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_add_distrib
      _ = (A.card : ℝ≥0∞) + (B.card : ℝ≥0∞) := by
          have hAsub : A ⊆ Finset.range n := Finset.filter_subset _ (Finset.range n)
          have hBsub : B ⊆ Finset.range n := Finset.filter_subset _ (Finset.range n)
          simp [Finset.inter_eq_right.mpr hAsub, Finset.inter_eq_right.mpr hBsub]
      _ ≤ 1 + 1 := by
          have hAc : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hA_sub ha hb
          have hBc : B.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hB_sub ha hb
          gcongr <;> exact_mod_cast (by assumption)
      _ = 2 := by norm_num
  have hbv : BoundedVariationOn g Set.univ := ne_top_of_le_ne_top (by simp) hevar
  refine ⟨hbv, ?_⟩
  have hsup : ⨆ x : I, |g x| ≤ 1 := by
    refine ciSup_le fun x => ?_
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hvar_real : (eVariationOn g Set.univ).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) hevar
  rw [bvNorm_def]
  linarith

/-- Every indicator function of a metric ball in `I` has bounded variation and `bvNorm` at most
`3`. -/
theorem bvNorm_indicator_ball_le_three (y : I) (r : ℝ) :
    BoundedVariationOn ((Metric.ball y r).indicator (1 : I → ℝ)) Set.univ ∧
      bvNorm ((Metric.ball y r).indicator (1 : I → ℝ)) ≤ 3 :=
  bvNorm_indicator_ordConnected_le_three (ordConnected_ball y r)

private lemma eVariationOn_neg (g : I → ℝ) (s : Set I) :
    eVariationOn (fun x => -g x) s = eVariationOn g s := by
  simp only [eVariationOn, edist_neg_neg]

private lemma eVariationOn_le_one_of_monotoneOn_Icc {g : I → ℝ} {a b : I}
    (hg : ∀ x : I, g x ∈ Set.Icc 0 1) (hmono : MonotoneOn g (Set.Icc a b)) :
    eVariationOn g (Set.Icc a b) ≤ 1 := by
  have ha : a ∈ Set.Icc a b ∨ b < a := by
    rcases le_or_gt a b with hab | hab
    · exact Or.inl ⟨le_rfl, hab⟩
    · exact Or.inr hab
  rcases ha with ha | hab
  · have hb : b ∈ Set.Icc a b := ⟨ha.2, le_rfl⟩
    have heq : Set.Icc a b ∩ Set.Icc a b = Set.Icc a b := Set.inter_self _
    have hvar := hmono.eVariationOn_eq ha hb
    rw [heq] at hvar
    rw [hvar]
    exact ENNReal.ofReal_le_one.mpr (by linarith [(hg a).1, (hg b).2])
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab.not_ge
    simp [hemp]

private lemma eVariationOn_le_one_of_antitoneOn_Icc {g : I → ℝ} {a b : I}
    (hg : ∀ x : I, g x ∈ Set.Icc 0 1) (hanti : AntitoneOn g (Set.Icc a b)) :
    eVariationOn g (Set.Icc a b) ≤ 1 := by
  rw [← eVariationOn_neg]
  have hmono : MonotoneOn (fun x => -g x) (Set.Icc a b) := fun x hx y hy hxy =>
    neg_le_neg (hanti hx hy hxy)
  have heq : Set.Icc a b ∩ Set.Icc a b = Set.Icc a b := Set.inter_self _
  rcases le_or_gt a b with hab | hab
  · have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hvar := hmono.eVariationOn_eq ha hb
    rw [heq] at hvar
    rw [hvar]
    exact ENNReal.ofReal_le_one.mpr (by linarith [(hg a).2, (hg b).1])
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab.not_ge
    simp [hemp]

/-- Any unimodal function `g : I → ℝ` taking values in `[0, 1]` has bounded variation and
`bvNorm g ≤ 3`. -/
theorem bvNorm_le_three_of_unimodal {g : I → ℝ} (hg_range : ∀ x : I, g x ∈ Set.Icc 0 1)
    (hg_unimodal : ∃ m : I,
      (MonotoneOn g (Set.Iic m) ∧ AntitoneOn g (Set.Ici m)) ∨
        (AntitoneOn g (Set.Iic m) ∧ MonotoneOn g (Set.Ici m))) :
    BoundedVariationOn g Set.univ ∧ bvNorm g ≤ 3 := by
  rcases hg_unimodal with ⟨m, hm⟩
  have hsplit :
      eVariationOn g Set.univ = eVariationOn g (Set.Iic m) + eVariationOn g (Set.Ici m) := by
    rw [← Set.Iic_union_Ici]
    exact eVariationOn.union g isGreatest_Iic isLeast_Ici
  have hIic : Set.Iic m = Set.Icc (0 : I) m := Icc_bot.symm
  have hIci : Set.Ici m = Set.Icc m (1 : I) := Icc_top.symm
  have hevar : eVariationOn g Set.univ ≤ 2 := by
    rw [hsplit, hIic, hIci]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hIic] at h1
      rw [hIci] at h2
      calc
        eVariationOn g (Set.Icc 0 m) + eVariationOn g (Set.Icc m 1)
            ≤ 1 + 1 := add_le_add (eVariationOn_le_one_of_monotoneOn_Icc hg_range h1)
              (eVariationOn_le_one_of_antitoneOn_Icc hg_range h2)
        _ = 2 := by norm_num
    · rw [hIic] at h1
      rw [hIci] at h2
      calc
        eVariationOn g (Set.Icc 0 m) + eVariationOn g (Set.Icc m 1)
            ≤ 1 + 1 := add_le_add (eVariationOn_le_one_of_antitoneOn_Icc hg_range h1)
              (eVariationOn_le_one_of_monotoneOn_Icc hg_range h2)
        _ = 2 := by norm_num
  have hbv : BoundedVariationOn g Set.univ := ne_top_of_le_ne_top (by simp) hevar
  refine ⟨hbv, ?_⟩
  have hsup : ⨆ x : I, |g x| ≤ 1 := by
    refine ciSup_le fun x => ?_
    rw [abs_of_nonneg (hg_range x).1]
    exact (hg_range x).2
  have hvar_real : (eVariationOn g Set.univ).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) hevar
  rw [bvNorm_def]
  linarith

/-- Any function of bounded variation on `I` is Borel measurable. -/
theorem boundedVariationOn_measurable {g : I → ℝ} (hg : BoundedVariationOn g Set.univ) :
    Measurable g :=
  hg.measurable

/-- Any function of bounded variation on `I` is integrable with respect to any finite measure on
`I`. -/
theorem boundedVariationOn_integrable {μ : Measure I} [IsFiniteMeasure μ] {g : I → ℝ}
    (hg : BoundedVariationOn g Set.univ) : Integrable g μ :=
  hg.integrable

end BoundedVariation

/-! ### Decay of Correlations (`L¹` against `BV`) -/

section CorrelationDecay

/-- Correlation decay at rate `p` for `L¹` observables against bounded variation observables on
`I`: for every `n`, every `μ`-integrable `f : I → ℝ`, and every `g : I → ℝ` of bounded variation,
`|\int (f ∘ T^n) g dμ - (\int f dμ)(\int g dμ)| ≤ ‖f‖_{L¹} ‖g‖_{\mathrm{BV}} p(n)`. -/
def HasL1BVCorrelationDecay (μ : Measure I) (T : I → I) (p : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ f g : I → ℝ, Integrable f μ → BoundedVariationOn g Set.univ →
    |∫ x, f (T^[n] x) * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
      (∫ x, |f x| ∂μ) * bvNorm g * p n

/-- Definitional unfolding of `HasL1BVCorrelationDecay`. -/
theorem hasL1BVCorrelationDecay_def (μ : Measure I) (T : I → I) (p : ℕ → ℝ) :
    HasL1BVCorrelationDecay μ T p =
      (∀ n : ℕ, ∀ f g : I → ℝ, Integrable f μ → BoundedVariationOn g Set.univ →
        |∫ x, f (T^[n] x) * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
          (∫ x, |f x| ∂μ) * bvNorm g * p n) := rfl

/-- Characterization of `HasL1BVCorrelationDecay`. -/
@[simp, grind =]
theorem hasL1BVCorrelationDecay_iff (μ : Measure I) (T : I → I) (p : ℕ → ℝ) :
    HasL1BVCorrelationDecay μ T p ↔
      ∀ n : ℕ, ∀ f g : I → ℝ, Integrable f μ → BoundedVariationOn g Set.univ →
        |∫ x, f (T^[n] x) * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
          (∫ x, |f x| ∂μ) * bvNorm g * p n := Iff.rfl

/-- For a probability measure, `L¹`-against-`BV` correlation decay forces the decay rate `p n` to
be nonnegative for every `n`. -/
theorem HasL1BVCorrelationDecay.nonneg {μ : Measure I} [IsProbabilityMeasure μ] {T : I → I}
    {p : ℕ → ℝ} (hp : HasL1BVCorrelationDecay μ T p) (n : ℕ) : 0 ≤ p n := by
  have h1 : Integrable (fun _ : I => (1 : ℝ)) μ := integrable_const 1
  have h2 : BoundedVariationOn (fun _ : I => (1 : ℝ)) Set.univ := boundedVariationOn_const 1
  have h := hp n (fun _ => 1) (fun _ => 1) h1 h2
  simp only [mul_one, abs_one, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, bvNorm_const] at h
  norm_num at h
  exact h

/-- Event-level mixing bound on metric balls deduced from `L¹`-against-`BV` correlation decay. -/
theorem measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay {μ : Measure I}
    [IsProbabilityMeasure μ] {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hp : HasL1BVCorrelationDecay μ T p) {E : Set I} (hE : MeasurableSet E) (y : I) (r : ℝ)
    (n : ℕ) :
    |μ.real (T^[n] ⁻¹' E ∩ Metric.ball y r) - μ.real E * μ.real (Metric.ball y r)| ≤
      3 * μ.real E * p n := by
  let f : I → ℝ := E.indicator (1 : I → ℝ)
  let g : I → ℝ := (Metric.ball y r).indicator (1 : I → ℝ)
  have hf : Integrable f μ := (integrable_indicator_iff hE).2 integrableOn_const
  obtain ⟨hg_bv, hg_norm⟩ := bvNorm_indicator_ball_le_three y r
  have hdecay := hp n f g hf hg_bv
  have hTn : Measurable (T^[n]) := hT.measurable.iterate n
  have hpre : MeasurableSet (T^[n] ⁻¹' E) := hE.preimage hTn
  have hball : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
  have hprod : (fun x => f (T^[n] x) * g x) =
      (T^[n] ⁻¹' E ∩ Metric.ball y r).indicator (1 : I → ℝ) := by
    ext x
    by_cases hx1 : T^[n] x ∈ E <;> by_cases hx2 : x ∈ Metric.ball y r <;>
      simp [f, g, hx1, hx2]
  have hf_abs : (fun x => |f x|) = E.indicator (1 : I → ℝ) := by
    ext x
    by_cases hx : x ∈ E <;> simp [f, hx]
  have hint_prod : ∫ x, f (T^[n] x) * g x ∂μ = μ.real (T^[n] ⁻¹' E ∩ Metric.ball y r) := by
    rw [hprod, integral_indicator_one (hpre.inter hball)]
  have hint_f : ∫ x, f x ∂μ = μ.real E := integral_indicator_one hE
  have hint_g : ∫ x, g x ∂μ = μ.real (Metric.ball y r) := integral_indicator_one hball
  have hint_fabs : ∫ x, |f x| ∂μ = μ.real E := by
    rw [hf_abs, integral_indicator_one hE]
  rw [hint_prod, hint_f, hint_g, hint_fabs] at hdecay
  have hpn : 0 ≤ p n := hp.nonneg n
  have hμE : 0 ≤ μ.real E := measureReal_nonneg
  calc
    |μ.real (T^[n] ⁻¹' E ∩ Metric.ball y r) - μ.real E * μ.real (Metric.ball y r)|
        ≤ μ.real E * bvNorm g * p n := hdecay
    _ ≤ μ.real E * 3 * p n := by
        gcongr
    _ = 3 * μ.real E * p n := by ring

end CorrelationDecay

/-! ### Ahlfors Regularity and Upper Ahlfors Regularity -/

section Ahlfors

/-- A measure `μ` on `I` is *upper Ahlfors `s`-regular* if `s > 0` and there exists `c > 0` such
that `μ (B(x, r)) ≤ c r^s` for all `x ∈ μ.support` and `r ∈ (0, 1]`. -/
def IsUpperAhlforsRegular (μ : Measure I) (s : ℝ) : Prop :=
  0 < s ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
    μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)

/-- Definitional unfolding of `IsUpperAhlforsRegular`. -/
theorem isUpperAhlforsRegular_def (μ : Measure I) (s : ℝ) :
    IsUpperAhlforsRegular μ s =
      (0 < s ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) := rfl

/-- Characterization of `IsUpperAhlforsRegular`. -/
@[simp, grind =]
theorem isUpperAhlforsRegular_iff (μ : Measure I) (s : ℝ) :
    IsUpperAhlforsRegular μ s ↔
      0 < s ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s) := Iff.rfl

/-- A measure `μ` on `I` is *Ahlfors `δ`-regular* if `δ > 0` and there exists `c > 0` such that
`c⁻¹ r^δ ≤ μ (B(x, r)) ≤ c r^δ` for all `x ∈ μ.support` and `r ∈ (0, 1]`. -/
def IsAhlforsRegular (μ : Measure I) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
    ENNReal.ofReal (c⁻¹ * r ^ δ) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ δ)

/-- Definitional unfolding of `IsAhlforsRegular`. -/
theorem isAhlforsRegular_def (μ : Measure I) (δ : ℝ) :
    IsAhlforsRegular μ δ =
      (0 < δ ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (c⁻¹ * r ^ δ) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ δ)) := rfl

/-- Characterization of `IsAhlforsRegular`. -/
@[simp, grind =]
theorem isAhlforsRegular_iff (μ : Measure I) (δ : ℝ) :
    IsAhlforsRegular μ δ ↔
      0 < δ ∧ ∃ c > 0, ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (c⁻¹ * r ^ δ) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ δ) := Iff.rfl

/-- Every Ahlfors `δ`-regular measure is upper Ahlfors `δ`-regular. -/
theorem IsAhlforsRegular.isUpperAhlforsRegular {μ : Measure I} {δ : ℝ}
    (h : IsAhlforsRegular μ δ) : IsUpperAhlforsRegular μ δ :=
  ⟨h.1, h.2.imp fun _ ⟨hc, hball⟩ => ⟨hc, fun x hx r hr => (hball x hx r hr).2⟩⟩

private theorem nullSingletonClass_of_upperAhlfors_bound {μ : Measure I} {s c : ℝ}
    (hs : 0 < s)
    (hμ : ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) :
    NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_cases hx : x ∈ μ.support
  · refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hpow : Tendsto (fun r : ℝ => r ^ s) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const hs.le).continuousAt (x := 0)
      simpa [hs.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (fun r : ℝ => c * r ^ s) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds.mul hpow)
    have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ s < (ε : ℝ) :=
      htend0.eventually (gt_mem_nhds hε)
    have hIoc : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨r, hr_lt, hr_mem⟩ := (hmem.and hIoc).exists
    calc
      μ {x} ≤ μ (Metric.ball x r) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr_mem.1))
      _ ≤ ENNReal.ofReal (c * r ^ s) := hμ x hx r hr_mem
      _ ≤ (ε : ℝ≥0∞) := ENNReal.ofReal_le_of_le_toReal (by simpa using hr_lt.le)
      _ = 0 + ε := (zero_add _).symm
  · obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hx
    exact measure_mono_null (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU_nhds)) hU_zero

/-- An upper Ahlfors `s`-regular measure has no atoms (`NullSingletonClass`). -/
theorem IsUpperAhlforsRegular.nullSingletonClass {μ : Measure I} {s : ℝ}
    (h : IsUpperAhlforsRegular μ s) : NullSingletonClass μ := by
  rcases h with ⟨hs, _, _, hμ⟩
  exact nullSingletonClass_of_upperAhlfors_bound hs hμ

/-- Any probability measure on `I` that is upper Ahlfors `s`-regular satisfies `s ≤ 1`. -/
theorem IsUpperAhlforsRegular.dim_le_one {μ : Measure I} {s : ℝ} [IsProbabilityMeasure μ]
    (h : IsUpperAhlforsRegular μ s) : s ≤ 1 := by
  rcases h with ⟨hs, c, hc, hμ⟩
  by_contra! hs1
  have hsupp_compl : μ μ.supportᶜ = 0 := Measure.support_mem_ae
  have htend : Tendsto (fun N : ℕ => c * (2 : ℝ) ^ s * (N : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
    have hneg : 0 < s - 1 := sub_pos.mpr hs1
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(s - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub, mul_zero] using (tendsto_const_nhds.mul hpow : Tendsto
      (fun N : ℕ => c * (2 : ℝ) ^ s * (N : ℝ) ^ (-(s - 1))) atTop (𝓝 (c * (2 : ℝ) ^ s * 0)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let N : ℕ := max N0 2
  have hN_ge : 2 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_bound : c * (2 : ℝ) ^ s * (N : ℝ) ^ (1 - s) < 1 := hN0 N (le_max_left _ _)
  let S : ℕ → Set I := fun k => {x : I | (k : ℝ) / N ≤ x ∧ (x : ℝ) ≤ ((k : ℝ) + 1) / N}
  have huniv : (Set.univ : Set I) ⊆ ⋃ k ∈ Finset.range N, S k := by
    intro x _
    by_cases hx1 : (x : ℝ) = 1
    · refine Set.mem_iUnion₂.mpr ⟨N - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [S, Set.mem_ofPred_eq, hx1]
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hN1]
      constructor
      · rw [div_le_one hN_pos]
        linarith
      · rw [sub_add_cancel, div_self hN_pos.ne']
    · have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
      let k := Nat.floor ((x : ℝ) * N)
      have hk_nonneg : 0 ≤ (x : ℝ) * N := mul_nonneg x.2.1 hN_pos.le
      have hk_lt_real : (k : ℝ) < N := by
        calc
          (k : ℝ) ≤ (x : ℝ) * N := Nat.floor_le hk_nonneg
          _ < 1 * N := mul_lt_mul_of_pos_right hx_lt hN_pos
          _ = N := one_mul _
      have hk_lt : k < N := by exact_mod_cast hk_lt_real
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le hk_nonneg)
      · exact (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one ((x : ℝ) * N)).le
  have hSk_bound : ∀ k ∈ Finset.range N,
      μ (S k) ≤ ENNReal.ofReal (c * (2 / (N : ℝ)) ^ s) := by
    intro k _
    by_cases hne : (S k ∩ μ.support).Nonempty
    · obtain ⟨y, hyS, hysupp⟩ := hne
      have hsub : S k ⊆ Metric.ball y (2 / (N : ℝ)) := by
        intro z hzS
        dsimp only [S, Set.mem_ofPred_eq] at hyS hzS
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hlen : (1 : ℝ) / N < 2 / N := by gcongr; norm_num
        have hdiff : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
        constructor <;> linarith [hyS.1, hyS.2, hzS.1, hzS.2, hlen, hdiff]
      have hr : 2 / (N : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩
        exact_mod_cast hN_ge
      exact (measure_mono hsub).trans (hμ y hysupp (2 / (N : ℝ)) hr)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : S k ⊆ μ.supportᶜ := fun z hz hzs => by
        have hmem : z ∈ S k ∩ μ.support := ⟨hz, hzs⟩
        rw [hne] at hmem
        exact hmem
      calc
        μ (S k) ≤ μ μ.supportᶜ := measure_mono hsub
        _ = 0 := hsupp_compl
        _ ≤ ENNReal.ofReal (c * (2 / (N : ℝ)) ^ s) := zero_le
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) * (c * (2 / (N : ℝ)) ^ s)) := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ k ∈ Finset.range N, S k) := measure_mono huniv
      _ ≤ ∑ k ∈ Finset.range N, μ (S k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (c * (2 / (N : ℝ)) ^ s) :=
          Finset.sum_le_sum hSk_bound
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (c * (2 / (N : ℝ)) ^ s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (c * (2 / (N : ℝ)) ^ s) := by
          simp
      _ = ENNReal.ofReal ((N : ℝ) * (c * (2 / (N : ℝ)) ^ s)) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have h1_real : 1 ≤ (N : ℝ) * (c * (2 / (N : ℝ)) ^ s) := ENNReal.one_le_ofReal.mp h1
  have hid : (N : ℝ) * (c * (2 / (N : ℝ)) ^ s) = c * (2 : ℝ) ^ s * (N : ℝ) ^ (1 - s) := by
    rw [Real.div_rpow (by norm_num) hN_pos.le]
    have hrpow : (N : ℝ) / (N : ℝ) ^ s = (N : ℝ) ^ (1 - s) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]
    calc
      (N : ℝ) * (c * ((2 : ℝ) ^ s / (N : ℝ) ^ s))
          = c * (2 : ℝ) ^ s * ((N : ℝ) / (N : ℝ) ^ s) := by ring
      _ = c * (2 : ℝ) ^ s * (N : ℝ) ^ (1 - s) := by rw [hrpow]
  linarith

/-- Annulus measure estimate for upper Ahlfors regular probability measures on `I`: for all
`z : I`, `r : ℝ`, and `ε > 0`, `μ (B(z, r + ε)) ≤ μ (B(z, r)) + 2 c ε^s`. -/
theorem IsUpperAhlforsRegular.measure_ball_add_le {μ : Measure I} [IsProbabilityMeasure μ]
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hμ : ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s))
    (z : I) {r ε : ℝ} (hε : 0 < ε) :
    μ (Metric.ball z (r + ε)) ≤ μ (Metric.ball z r) + ENNReal.ofReal (2 * c * ε ^ s) := by
  have hns : NullSingletonClass μ := nullSingletonClass_of_upperAhlfors_bound hs hμ
  have hsupp_compl : μ μ.supportᶜ = 0 := Measure.support_mem_ae
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsupp_compl
  have hc_ge_one : 1 ≤ c := by
    obtain ⟨x₀, hx₀⟩ := hsupp_ne
    have hcompl_sub : (Metric.ball x₀ 1)ᶜ ⊆ ({0, 1} : Set I) := by
      intro y hy
      rw [Set.mem_compl_iff, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt] at hy
      have h1 : |(y : ℝ) - x₀| = 1 :=
        le_antisymm (abs_le.mpr ⟨by linarith [y.2.1, x₀.2.2], by linarith [y.2.2, x₀.2.1]⟩) hy
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp h1 with hpos | hneg
      · right
        exact Subtype.ext (by change (y : ℝ) = 1; linarith [y.2.2, x₀.2.1])
      · left
        exact Subtype.ext (by change (y : ℝ) = 0; linarith [y.2.1, x₀.2.2])
    have hcompl_zero : μ (Metric.ball x₀ 1)ᶜ = 0 := by
      have hfin : ({0, 1} : Set I).Finite := Set.toFinite _
      exact measure_mono_null hcompl_sub (hfin.measure_zero μ)
    have hball1 : μ (Metric.ball x₀ 1) = 1 := by
      have hle : μ (Metric.ball x₀ 1) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hge : 1 ≤ μ (Metric.ball x₀ 1) := by
        calc
          (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
          _ = μ (Metric.ball x₀ 1 ∪ (Metric.ball x₀ 1)ᶜ) := by rw [Set.union_compl_self]
          _ ≤ μ (Metric.ball x₀ 1) + μ (Metric.ball x₀ 1)ᶜ := measure_union_le _ _
          _ = μ (Metric.ball x₀ 1) := by rw [hcompl_zero, add_zero]
      exact le_antisymm hle hge
    have hbound := hμ x₀ hx₀ 1 ⟨zero_lt_one, le_rfl⟩
    rw [hball1, Real.one_rpow, mul_one] at hbound
    exact ENNReal.one_le_ofReal.mp hbound
  by_cases hε1 : 1 ≤ ε
  · have hpow : 1 ≤ ε ^ s := Real.one_le_rpow hε1 hs.le
    have h2c : 1 ≤ 2 * c * ε ^ s := by nlinarith
    calc
      μ (Metric.ball z (r + ε)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (2 * c * ε ^ s) := ENNReal.one_le_ofReal.mpr h2c
      _ ≤ μ (Metric.ball z r) + ENNReal.ofReal (2 * c * ε ^ s) := le_add_self
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    have hε_Ioc : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε, hε_lt.le⟩
    let AL : Set I := {y : I | (z : ℝ) - r - ε < y ∧ (y : ℝ) ≤ z - r}
    let AR : Set I := {y : I | (z : ℝ) + r ≤ y ∧ (y : ℝ) < z + r + ε}
    have hcover : Metric.ball z (r + ε) ⊆ Metric.ball z r ∪ (AL ∪ AR) := by
      intro y hy
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
      by_cases hyr : y ∈ Metric.ball z r
      · exact Or.inl hyr
      · right
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt, le_abs] at hyr
        rcases le_or_gt (z : ℝ) y with hzy | hzy
        · right
          have hyz_ge : r ≤ (y : ℝ) - z := by
            rcases hyr with h1 | h1
            · exact h1
            · linarith
          exact ⟨by linarith, by linarith [hy.2]⟩
        · left
          have hzy_ge : r ≤ (z : ℝ) - y := by
            rcases hyr with h1 | h1
            · linarith
            · linarith
          exact ⟨by linarith [hy.1], by linarith⟩
    have hAL_le : μ AL ≤ ENNReal.ofReal (c * ε ^ s) := by
      by_cases hne : (AL ∩ μ.support).Nonempty
      · obtain ⟨x, hxAL, hxsupp⟩ := hne
        have hsub : AL ⊆ Metric.ball x ε := by
          intro y hyAL
          dsimp only [AL, Set.mem_ofPred_eq] at hxAL hyAL
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith [hxAL.1, hxAL.2, hyAL.1, hyAL.2]
        exact (measure_mono hsub).trans (hμ x hxsupp ε hε_Ioc)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hsub : AL ⊆ μ.supportᶜ := fun y hy hys => by
          have hmem : y ∈ AL ∩ μ.support := ⟨hy, hys⟩
          rw [hne] at hmem
          exact hmem
        exact (measure_mono hsub).trans (by rw [hsupp_compl]; exact zero_le)
    have hAR_le : μ AR ≤ ENNReal.ofReal (c * ε ^ s) := by
      by_cases hne : (AR ∩ μ.support).Nonempty
      · obtain ⟨x, hxAR, hxsupp⟩ := hne
        have hsub : AR ⊆ Metric.ball x ε := by
          intro y hyAR
          dsimp only [AR, Set.mem_ofPred_eq] at hxAR hyAR
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith [hxAR.1, hxAR.2, hyAR.1, hyAR.2]
        exact (measure_mono hsub).trans (hμ x hxsupp ε hε_Ioc)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hsub : AR ⊆ μ.supportᶜ := fun y hy hys => by
          have hmem : y ∈ AR ∩ μ.support := ⟨hy, hys⟩
          rw [hne] at hmem
          exact hmem
        exact (measure_mono hsub).trans (by rw [hsupp_compl]; exact zero_le)
    have htwo : ENNReal.ofReal (c * ε ^ s) + ENNReal.ofReal (c * ε ^ s) =
        ENNReal.ofReal (2 * c * ε ^ s) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    calc
      μ (Metric.ball z (r + ε))
          ≤ μ (Metric.ball z r ∪ (AL ∪ AR)) := measure_mono hcover
      _ ≤ μ (Metric.ball z r) + μ (AL ∪ AR) := measure_union_le _ _
      _ ≤ μ (Metric.ball z r) + (μ AL + μ AR) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ μ (Metric.ball z r) + (ENNReal.ofReal (c * ε ^ s) + ENNReal.ofReal (c * ε ^ s)) :=
          add_le_add le_rfl (add_le_add hAL_le hAR_le)
      _ = μ (Metric.ball z r) + ENNReal.ofReal (2 * c * ε ^ s) := by rw [htwo]

end Ahlfors

/-! ### Target Ball Radius Function and Lipschitz Continuity -/

section TargetRadius

/-- A measure `μ` on `I` satisfies the target ball radius property if for every sequence
`M : ℕ → (0, 1)`, there exist functions `r : ℕ → I → (0, 1)` with
`r n x = inf {ρ : μ (B(x, ρ)) = M n}`. -/
def HasBallRadiusProperty (μ : Measure I) : Prop :=
  ∀ M : ℕ → ℝ, (∀ n, M n ∈ Set.Ioo 0 1) →
    ∃ r : ℕ → I → ℝ, (∀ n x, r n x ∈ Set.Ioo 0 1) ∧
      ∀ n x, r n x = sInf {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal (M n)}

/-- Definitional unfolding of `HasBallRadiusProperty`. -/
theorem hasBallRadiusProperty_def (μ : Measure I) :
    HasBallRadiusProperty μ =
      (∀ M : ℕ → ℝ, (∀ n, M n ∈ Set.Ioo 0 1) →
        ∃ r : ℕ → I → ℝ, (∀ n x, r n x ∈ Set.Ioo 0 1) ∧
          ∀ n x, r n x = sInf {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal (M n)}) := rfl

/-- Characterization of `HasBallRadiusProperty`. -/
@[simp, grind =]
theorem hasBallRadiusProperty_iff (μ : Measure I) :
    HasBallRadiusProperty μ ↔
      ∀ M : ℕ → ℝ, (∀ n, M n ∈ Set.Ioo 0 1) →
        ∃ r : ℕ → I → ℝ, (∀ n x, r n x ∈ Set.Ioo 0 1) ∧
          ∀ n x, r n x = sInf {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal (M n)} := Iff.rfl

/-- The target ball radius `r(x) = inf {ρ : μ (B(x, ρ)) = m}`. -/
noncomputable def targetRadius (μ : Measure I) (m : ℝ) (x : I) : ℝ :=
  sInf {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal m}

/-- Definitional unfolding of `targetRadius`. -/
theorem targetRadius_def (μ : Measure I) (m : ℝ) (x : I) :
    targetRadius μ m x = sInf {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal m} := rfl

/-- Any probability measure on `I` satisfying `HasBallRadiusProperty` has no atoms
(`NullSingletonClass`). -/
theorem HasBallRadiusProperty.nullSingletonClass {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) : NullSingletonClass μ := by
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hle1 : μ {y} ≤ 1 :=
    (measure_mono (Set.subset_univ ({y} : Set I)) : μ {y} ≤ μ Set.univ).trans_eq measure_univ
  have hpos : 0 < (μ {y}).toReal :=
    ENNReal.toReal_pos hy (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
  have hle_real : (μ {y}).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  let m : ℝ := if (μ {y}).toReal < 1 then (μ {y}).toReal / 2 else 1 / 2
  have hm_mem : m ∈ Set.Ioo 0 1 := by
    dsimp [m]
    split_ifs <;> constructor <;> linarith
  have hm_lt : m < (μ {y}).toReal := by
    dsimp [m]
    split_ifs with hlt
    · linarith
    · have : (μ {y}).toReal = 1 := le_antisymm hle_real (not_lt.mp hlt)
      linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := hμ (fun _ => m) (fun _ => hm_mem)
  let S : Set ℝ := {ρ : ℝ | μ (Metric.ball y ρ) = ENNReal.ofReal m}
  have hr_pos : 0 < sInf S := by
    rw [← hr_eq 0 y]
    exact (hr_mem 0 y).1
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [S, hemp] at hr_pos
  obtain ⟨ρ, hρ⟩ := hS_ne
  change μ (Metric.ball y ρ) = ENNReal.ofReal m at hρ
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · have hball_empty : Metric.ball y ρ = ∅ := Metric.ball_eq_empty.mpr hρ0
    rw [hball_empty, measure_empty] at hρ
    exact (ENNReal.ofReal_pos.mpr hm_mem.1).ne hρ
  · have hy_mem : y ∈ Metric.ball y ρ := Metric.mem_ball_self hρ0
    have hsub : ({y} : Set I) ⊆ Metric.ball y ρ := Set.singleton_subset_iff.mpr hy_mem
    have hle_m : μ {y} ≤ ENNReal.ofReal m := hρ ▸ measure_mono hsub
    have hle_m_real : (μ {y}).toReal ≤ m := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle_m
      rwa [ENNReal.toReal_ofReal hm_mem.1.le] at h
    linarith

private lemma measure_ball_eq_closedBall_of_nullSingletonClass {μ : Measure I}
    [NullSingletonClass μ] (x : I) (ρ : ℝ) :
    μ (Metric.closedBall x ρ) = μ (Metric.ball x ρ) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · simp [Metric.closedBall_eq_empty.mpr hρ, Metric.ball_eq_empty.mpr hρ.le]
  · have hsphere_fin : (Metric.sphere x ρ).Finite := by
      have himg : Subtype.val '' Metric.sphere x ρ ⊆ ({(x : ℝ) + ρ, (x : ℝ) - ρ} : Set ℝ) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq] at hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases abs_eq hρ |>.mp hy with h1 | h1
        · left; linarith
        · right; linarith
      exact (Set.toFinite _ |>.subset himg).of_finite_image Subtype.val_injective.injOn
    have hsphere_zero : μ (Metric.sphere x ρ) = 0 := hsphere_fin.measure_zero μ
    have hunion : Metric.closedBall x ρ = Metric.ball x ρ ∪ Metric.sphere x ρ := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_union, Metric.mem_ball, Metric.mem_sphere]
      exact le_iff_lt_or_eq
    apply le_antisymm
    · rw [hunion]
      calc
        μ (Metric.ball x ρ ∪ Metric.sphere x ρ)
            ≤ μ (Metric.ball x ρ) + μ (Metric.sphere x ρ) := measure_union_le _ _
        _ = μ (Metric.ball x ρ) := by rw [hsphere_zero, add_zero]
    · exact measure_mono Metric.ball_subset_closedBall

private lemma continuous_measureReal_ball {μ : Measure I} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : I) :
    Continuous (fun ρ : ℝ => (μ (Metric.ball x ρ)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro ρ₀
  have hmeas_cont : ContinuousAt (fun ρ : ℝ => μ (Metric.ball x ρ)) ρ₀ := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · rw [ContinuousWithinAt]
      rcases le_or_gt ρ₀ 0 with hρ₀ | hρ₀
      · have heq : ∀ᶠ ρ in 𝓝[<] ρ₀, μ (Metric.ball x ρ) = μ (Metric.ball x ρ₀) := by
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          have hρ_le : ρ ≤ 0 := (le_of_lt hρ).trans hρ₀
          rw [Metric.ball_eq_empty.mpr hρ_le, Metric.ball_eq_empty.mpr hρ₀]
        exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
      · let s : ℕ → Set I := fun n => Metric.ball x (ρ₀ - ρ₀ / ((n : ℝ) + 2))
        have hs_mono : Monotone s := by
          intro m n hmn
          apply Metric.ball_subset_ball
          gcongr
        have hs_union : ⋃ n : ℕ, s n = Metric.ball x ρ₀ := by
          ext y
          simp only [Set.mem_iUnion, s, Metric.mem_ball]
          constructor
          · rintro ⟨n, hn⟩
            refine hn.trans_le ?_
            have hdiv : 0 ≤ ρ₀ / ((n : ℝ) + 2) := by positivity
            linarith
          · intro hy
            have hdiff : 0 < ρ₀ - dist y x := sub_pos.mpr hy
            obtain ⟨n, hn⟩ := exists_nat_gt (ρ₀ / (ρ₀ - dist y x))
            refine ⟨n, ?_⟩
            have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hlt1 : ρ₀ / (ρ₀ - dist y x) < (n : ℝ) + 2 := hn.trans (by linarith)
            have hlt2 : ρ₀ / ((n : ℝ) + 2) < ρ₀ - dist y x :=
              (div_lt_iff₀ hpos2).mpr ((div_lt_iff₀ hdiff).mp hlt1 |>.trans_eq (mul_comm _ _))
            linarith
        have htend_seq : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (Metric.ball x ρ₀))) := by
          rw [← hs_union]
          exact tendsto_measure_iUnion_atTop hs_mono
        refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨n, hn⟩ := (tendsto_order.1 htend_seq).1 a ha |>.exists
          have hlt_r : ρ₀ - ρ₀ / ((n : ℝ) + 2) < ρ₀ := by
            have : 0 < ρ₀ / ((n : ℝ) + 2) := by positivity
            linarith
          have hmem : Set.Ico (ρ₀ - ρ₀ / ((n : ℝ) + 2)) ρ₀ ∈ 𝓝[<] ρ₀ :=
            Ico_mem_nhdsLT hlt_r
          filter_upwards [hmem] with ρ hρ
          exact hn.trans_le (measure_mono (Metric.ball_subset_ball hρ.1))
        · filter_upwards [self_mem_nhdsWithin] with ρ hρ
          exact (measure_mono (Metric.ball_subset_ball (le_of_lt hρ))).trans_lt hb
    · rw [ContinuousWithinAt]
      have hinter : ⋂ r > ρ₀, Metric.ball x r = Metric.closedBall x ρ₀ := by
        rcases lt_or_ge ρ₀ 0 with hρ₀ | hρ₀
        · rw [Metric.closedBall_eq_empty.mpr hρ₀]
          ext y
          simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_empty_iff_false, iff_false,
            not_forall, not_lt]
          refine ⟨ρ₀ / 2, by linarith, ?_⟩
          exact le_trans (by linarith) dist_nonneg
        · ext y
          simp only [Set.mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
          constructor
          · intro h
            by_contra! hlt
            exact absurd (h ((dist y x + ρ₀) / 2) (by linarith)) (not_lt.mpr (by linarith))
          · intro h r hr
            exact lt_of_le_of_lt h hr
      have htend := tendsto_measure_biInter_gt (μ := μ)
        (s := fun r => Metric.ball x r) (a := ρ₀)
        (fun _ _ => Metric.isOpen_ball.nullMeasurableSet)
        (fun _ _ _ hij => Metric.ball_subset_ball hij)
        ⟨ρ₀ + 1, by linarith, measure_ne_top μ _⟩
      rwa [hinter, measure_ball_eq_closedBall_of_nullSingletonClass] at htend
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hmeas_cont

private lemma measure_ball_max_sub_eq_one {μ : Measure I} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : I) :
    μ (Metric.ball x (max (x : ℝ) (1 - x))) = 1 := by
  let R : ℝ := max (x : ℝ) (1 - x)
  have hcompl_sub : (Metric.ball x R)ᶜ ⊆ ({0, 1} : Set I) := by
    intro y hy
    rw [Set.mem_compl_iff, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt] at hy
    have hle : |(y : ℝ) - x| ≤ R :=
      abs_le.mpr ⟨by linarith [y.2.1, le_max_left (x : ℝ) (1 - x)],
        by linarith [y.2.2, le_max_right (x : ℝ) (1 - x)]⟩
    have heq : |(y : ℝ) - x| = R := le_antisymm hle hy
    have hR0 : 0 ≤ R := le_trans x.2.1 (le_max_left _ _)
    rcases abs_eq hR0 |>.mp heq with hpos | hneg
    · right
      exact Subtype.ext (by
        change (y : ℝ) = 1
        have h1 : (1 : ℝ) - x ≤ R := le_max_right _ _
        linarith [y.2.2])
    · left
      exact Subtype.ext (by
        change (y : ℝ) = 0
        have h0 : (x : ℝ) ≤ R := le_max_left _ _
        linarith [y.2.1])
  have hfin : ({0, 1} : Set I).Finite := Set.toFinite _
  have hzero : μ (Metric.ball x R)ᶜ = 0 := measure_mono_null hcompl_sub (hfin.measure_zero μ)
  have hle : μ (Metric.ball x R) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hge : 1 ≤ μ (Metric.ball x R) := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (Metric.ball x R ∪ (Metric.ball x R)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (Metric.ball x R) + μ (Metric.ball x R)ᶜ := measure_union_le _ _
      _ = μ (Metric.ball x R) := by rw [hzero, add_zero]
  exact le_antisymm hle hge

private lemma exists_measure_ball_eq_of_nullSingletonClass {μ : Measure I}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) (max (x : ℝ) (1 - x)), μ (Metric.ball x ρ) = ENNReal.ofReal m := by
  let R : ℝ := max (x : ℝ) (1 - x)
  have hR_pos : 0 < R := by
    rcases le_or_gt (x : ℝ) (1 / 2) with hx | hx
    · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (le_trans (by linarith) (le_max_right (x : ℝ) (1 - x)))
    · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (le_trans (by linarith) (le_max_left (x : ℝ) (1 - x)))
  let φ : ℝ → ℝ := fun ρ => (μ (Metric.ball x ρ)).toReal
  have hcont : Continuous φ := continuous_measureReal_ball x
  have h0 : φ 0 = 0 := by simp [φ]
  have hR : φ R = 1 := by
    dsimp [φ, R]
    rw [measure_ball_max_sub_eq_one x]
    simp
  have hm_mem : m ∈ Set.Icc (φ 0) (φ R) := by
    rw [h0, hR]
    exact Set.Ioo_subset_Icc_self hm
  obtain ⟨ρ, hρIcc, hρy⟩ := intermediate_value_Icc hR_pos.le hcont.continuousOn hm_mem
  have hρ_pos : 0 < ρ := by
    by_contra! hle
    have hρ0 : ρ = 0 := le_antisymm hle hρIcc.1
    rw [hρ0, h0] at hρy
    linarith [hm.1]
  have hρ_lt : ρ < R := by
    by_contra! hge
    have hρR : ρ = R := le_antisymm hρIcc.2 hge
    rw [hρR, hR] at hρy
    linarith [hm.2]
  refine ⟨ρ, ⟨hρ_pos, hρ_lt⟩, ?_⟩
  have htoReal : (μ (Metric.ball x ρ)).toReal = (ENNReal.ofReal m).toReal := by
    change φ ρ = (ENNReal.ofReal m).toReal
    rw [hρy, ENNReal.toReal_ofReal hm.1.le]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.ofReal_lt_top.ne).mp htoReal

private lemma targetRadius_lt_max_sub_of_nullSingletonClass {μ : Measure I}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    targetRadius μ m x < max (x : ℝ) (1 - x) := by
  obtain ⟨ρ₀, hρ₀_Ioo, hρ₀_mem⟩ := exists_measure_ball_eq_of_nullSingletonClass (μ := μ) hm x
  have hbdd : BddBelow {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal m} := by
    refine ⟨0, fun ρ hρ => ?_⟩
    by_contra! hneg
    change μ (Metric.ball x ρ) = ENNReal.ofReal m at hρ
    rw [Metric.ball_eq_empty.mpr hneg.le, measure_empty] at hρ
    exact (ENNReal.ofReal_pos.mpr hm.1).ne hρ
  exact (csInf_le hbdd hρ₀_mem).trans_lt hρ₀_Ioo.2

private lemma measure_ball_targetRadius_of_nullSingletonClass {μ : Measure I}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    μ (Metric.ball x (targetRadius μ m x)) = ENNReal.ofReal m := by
  let S : Set ℝ := {ρ : ℝ | μ (Metric.ball x ρ) = ENNReal.ofReal m}
  have hS_eq : S = (fun ρ : ℝ => (μ (Metric.ball x ρ)).toReal) ⁻¹' {m} := by
    ext ρ
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [h, ENNReal.toReal_ofReal hm.1.le]
    · intro h
      have htoReal : (μ (Metric.ball x ρ)).toReal = (ENNReal.ofReal m).toReal := by
        rw [h, ENNReal.toReal_ofReal hm.1.le]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.ofReal_lt_top.ne).mp htoReal
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_singleton.preimage (continuous_measureReal_ball x)
  have hbdd : BddBelow S := by
    refine ⟨0, fun ρ hρ => ?_⟩
    by_contra! hneg
    change μ (Metric.ball x ρ) = ENNReal.ofReal m at hρ
    rw [Metric.ball_eq_empty.mpr hneg.le, measure_empty] at hρ
    exact (ENNReal.ofReal_pos.mpr hm.1).ne hρ
  obtain ⟨ρ₀, _, hρ₀_mem⟩ := exists_measure_ball_eq_of_nullSingletonClass (μ := μ) hm x
  exact hS_closed.csInf_mem ⟨ρ₀, hρ₀_mem⟩ hbdd

private lemma targetRadius_mem_Ioo_of_nullSingletonClass {μ : Measure I}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    targetRadius μ m x ∈ Set.Ioo 0 1 := by
  constructor
  · by_contra! hle
    have heq := measure_ball_targetRadius_of_nullSingletonClass (μ := μ) hm x
    rw [Metric.ball_eq_empty.mpr hle, measure_empty] at heq
    exact (ENNReal.ofReal_pos.mpr hm.1).ne heq
  · have hlt := targetRadius_lt_max_sub_of_nullSingletonClass (μ := μ) hm x
    have hR_le : max (x : ℝ) (1 - x) ≤ 1 := max_le x.2.2 (by linarith [x.2.1])
    exact hlt.trans_le hR_le

/-- Any atomless (`NullSingletonClass`) probability measure on `I` satisfies
`HasBallRadiusProperty`. -/
theorem NullSingletonClass.hasBallRadiusProperty {μ : Measure I} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : HasBallRadiusProperty μ := by
  intro M hM
  exact ⟨fun n x => targetRadius μ (M n) x,
    fun n x => targetRadius_mem_Ioo_of_nullSingletonClass (hM n) x,
    fun _ _ => rfl⟩

/-- A probability measure on `I` has no atoms (`NullSingletonClass`) if and only if it satisfies
`HasBallRadiusProperty`. -/
theorem nullSingletonClass_iff_hasBallRadiusProperty {μ : Measure I} [IsProbabilityMeasure μ] :
    NullSingletonClass μ ↔ HasBallRadiusProperty μ :=
  ⟨fun _ => NullSingletonClass.hasBallRadiusProperty,
    fun h => h.nullSingletonClass⟩

/-- For `m ∈ (0, 1)`, `targetRadius μ m x` lies in `(0, 1)`. -/
theorem targetRadius_mem_Ioo {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    targetRadius μ m x ∈ Set.Ioo 0 1 := by
  have : NullSingletonClass μ := hμ.nullSingletonClass
  exact targetRadius_mem_Ioo_of_nullSingletonClass hm x

/-- The metric ball centered at `x` of radius `targetRadius μ m x` has `μ`-measure `m`. -/
theorem measure_ball_targetRadius {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    μ (Metric.ball x (targetRadius μ m x)) = ENNReal.ofReal m := by
  have : NullSingletonClass μ := hμ.nullSingletonClass
  exact measure_ball_targetRadius_of_nullSingletonClass hm x

/-- If `μ (B(x, ρ)) ≥ m`, then `targetRadius μ m x ≤ ρ`. -/
theorem targetRadius_le_of_le_measure_ball {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {x : I} {ρ : ℝ}
    (hρ : ENNReal.ofReal m ≤ μ (Metric.ball x ρ)) :
    targetRadius μ m x ≤ ρ := by
  have : NullSingletonClass μ := hμ.nullSingletonClass
  have hρ_pos : 0 < ρ := by
    by_contra! hle
    rw [Metric.ball_eq_empty.mpr hle, measure_empty] at hρ
    exact not_lt_of_ge hρ (ENNReal.ofReal_pos.mpr hm.1)
  let φ : ℝ → ℝ := fun r => (μ (Metric.ball x r)).toReal
  have hcont : Continuous φ := continuous_measureReal_ball x
  have h0 : φ 0 = 0 := by simp [φ]
  have hm_le : m ≤ φ ρ := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hρ
    rwa [ENNReal.toReal_ofReal hm.1.le] at h
  have hm_Icc : m ∈ Set.Icc (φ 0) (φ ρ) := ⟨by linarith [hm.1], hm_le⟩
  obtain ⟨ρ', hρ'Icc, hρ'eq⟩ := intermediate_value_Icc hρ_pos.le hcont.continuousOn hm_Icc
  have hρ'_mem : ρ' ∈ {r : ℝ | μ (Metric.ball x r) = ENNReal.ofReal m} := by
    change μ (Metric.ball x ρ') = ENNReal.ofReal m
    have htoReal : (μ (Metric.ball x ρ')).toReal = (ENNReal.ofReal m).toReal := by
      change φ ρ' = (ENNReal.ofReal m).toReal
      rw [hρ'eq, ENNReal.toReal_ofReal hm.1.le]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.ofReal_lt_top.ne).mp htoReal
  have hbdd : BddBelow {r : ℝ | μ (Metric.ball x r) = ENNReal.ofReal m} := by
    refine ⟨0, fun r hr => ?_⟩
    by_contra! hneg
    change μ (Metric.ball x r) = ENNReal.ofReal m at hr
    rw [Metric.ball_eq_empty.mpr hneg.le, measure_empty] at hr
    exact (ENNReal.ofReal_pos.mpr hm.1).ne hr
  exact (csInf_le hbdd hρ'_mem).trans hρ'Icc.2

/-- Strict endpoint distance bound: `targetRadius μ m x < max x (1 - x)` for all `x ∈ I`. -/
theorem targetRadius_lt_max_sub {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    targetRadius μ m x < max (x : ℝ) (1 - x) := by
  have : NullSingletonClass μ := hμ.nullSingletonClass
  exact targetRadius_lt_max_sub_of_nullSingletonClass hm x

/-- At least one endpoint `0` or `1` lies outside `B(x, targetRadius μ m x)`. -/
theorem not_mem_ball_targetRadius_zero_or_one {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    (0 : I) ∉ Metric.ball x (targetRadius μ m x) ∨
      (1 : I) ∉ Metric.ball x (targetRadius μ m x) := by
  have hlt := targetRadius_lt_max_sub hμ hm x
  rcases le_total (x : ℝ) (1 - x) with hle | hle
  · right
    rw [max_eq_right hle] at hlt
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    have hdist : |((1 : I) : ℝ) - x| = 1 - x := by
      rw [h1, abs_of_nonneg (by linarith [x.2.2])]
    linarith
  · left
    rw [max_eq_left hle] at hlt
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have hdist : |((0 : I) : ℝ) - x| = x := by
      rw [h0, zero_sub, abs_neg, abs_of_nonneg x.2.1]
    linarith

/-- For every `m ∈ (0, 1)`, the target ball radius `x ↦ targetRadius μ m x` is `1`-Lipschitz on
`I`. -/
theorem lipschitzWith_targetRadius {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    LipschitzWith 1 (targetRadius μ m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hxy : targetRadius μ m y ≤ targetRadius μ m x + dist x y := by
    have hsub : Metric.ball x (targetRadius μ m x) ⊆
        Metric.ball y (targetRadius μ m x + dist x y) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      exact (dist_triangle z x y).trans_lt (by linarith)
    have hmeas : ENNReal.ofReal m ≤ μ (Metric.ball y (targetRadius μ m x + dist x y)) := by
      calc
        ENNReal.ofReal m = μ (Metric.ball x (targetRadius μ m x)) :=
          (measure_ball_targetRadius hμ hm x).symm
        _ ≤ μ (Metric.ball y (targetRadius μ m x + dist x y)) := measure_mono hsub
    exact targetRadius_le_of_le_measure_ball hμ hm hmeas
  have hyx : targetRadius μ m x ≤ targetRadius μ m y + dist y x := by
    have hsub : Metric.ball y (targetRadius μ m y) ⊆
        Metric.ball x (targetRadius μ m y + dist y x) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      exact (dist_triangle z y x).trans_lt (by linarith)
    have hmeas : ENNReal.ofReal m ≤ μ (Metric.ball x (targetRadius μ m y + dist y x)) := by
      calc
        ENNReal.ofReal m = μ (Metric.ball y (targetRadius μ m y)) :=
          (measure_ball_targetRadius hμ hm y).symm
        _ ≤ μ (Metric.ball x (targetRadius μ m y + dist y x)) := measure_mono hsub
    exact targetRadius_le_of_le_measure_ball hμ hm hmeas
  rw [dist_comm y x] at hyx
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end TargetRadius

/-! ### Recurrence Sets and Piecewise Regularity -/

section RecurrenceAndPiecewise

/-- The metric twisted recurrence set `{x ∈ I : d(T^n x, f x) < ψ(n) for infinitely many n}`. -/
def metricRecurrenceSet (T : I → I) (ψ : ℕ → ℝ) (f : I → I) : Set I :=
  {x : I | ∃ᶠ n in Filter.atTop, dist (T^[n] x) (f x) < ψ n}

/-- Definitional unfolding of `metricRecurrenceSet`. -/
theorem metricRecurrenceSet_def (T : I → I) (ψ : ℕ → ℝ) (f : I → I) :
    metricRecurrenceSet T ψ f =
      {x : I | ∃ᶠ n in Filter.atTop, dist (T^[n] x) (f x) < ψ n} := rfl

/-- Membership characterization for `metricRecurrenceSet`. -/
@[simp, grind =]
theorem mem_metricRecurrenceSet_iff {T : I → I} {ψ : ℕ → ℝ} {f : I → I} {x : I} :
    x ∈ metricRecurrenceSet T ψ f ↔
      ∃ᶠ n in Filter.atTop, dist (T^[n] x) (f x) < ψ n := Iff.rfl

/-- The `n`-th twisted recurrence event `{x ∈ I : T^n x ∈ B(f x, r_n(f x))}` with target radius
evaluated at `f x`. -/
def twistedRecurrenceEvent (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I) (n : ℕ) : Set I :=
  {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) (f x))}

/-- Definitional unfolding of `twistedRecurrenceEvent`. -/
theorem twistedRecurrenceEvent_def (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I)
    (n : ℕ) :
    twistedRecurrenceEvent T μ M f n =
      {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) (f x))} := rfl

/-- Membership characterization for `twistedRecurrenceEvent`. -/
@[simp, grind =]
theorem mem_twistedRecurrenceEvent_iff {T : I → I} {μ : Measure I} {M : ℕ → ℝ} {f : I → I}
    {n : ℕ} {x : I} :
    x ∈ twistedRecurrenceEvent T μ M f n ↔
      T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) (f x)) := Iff.rfl

/-- The twisted recurrence set `limsup_{n → ∞} {x : T^n x ∈ B(f x, r_n(f x))}`. -/
def twistedRecurrenceSet (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I) : Set I :=
  Filter.limsup (twistedRecurrenceEvent T μ M f) Filter.atTop

/-- Definitional unfolding of `twistedRecurrenceSet`. -/
theorem twistedRecurrenceSet_def (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I) :
    twistedRecurrenceSet T μ M f =
      Filter.limsup (twistedRecurrenceEvent T μ M f) Filter.atTop := rfl

/-- Membership characterization for `twistedRecurrenceSet`. -/
@[simp, grind =]
theorem mem_twistedRecurrenceSet_iff {T : I → I} {μ : Measure I} {M : ℕ → ℝ} {f : I → I}
    {x : I} :
    x ∈ twistedRecurrenceSet T μ M f ↔
      ∃ᶠ n in Filter.atTop, T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) (f x)) := by
  rw [twistedRecurrenceSet_def, Filter.mem_limsup_iff_frequently_mem]
  rfl

/-- The twisted recurrence event `{x ∈ I : T^n x ∈ B(f x, r_n(x))}` with target radius evaluated
at the starting point `x`. -/
def twistedRecurrenceEventSource (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I)
    (n : ℕ) : Set I :=
  {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) x)}

/-- Definitional unfolding of `twistedRecurrenceEventSource`. -/
theorem twistedRecurrenceEventSource_def (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I)
    (n : ℕ) :
    twistedRecurrenceEventSource T μ M f n =
      {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) x)} := rfl

/-- Membership characterization for `twistedRecurrenceEventSource`. -/
@[simp, grind =]
theorem mem_twistedRecurrenceEventSource_iff {T : I → I} {μ : Measure I} {M : ℕ → ℝ}
    {f : I → I} {n : ℕ} {x : I} :
    x ∈ twistedRecurrenceEventSource T μ M f n ↔
      T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) x) := Iff.rfl

/-- The literal source display recurrence set `limsup_{n → ∞} {x : T^n x ∈ B(f x, r_n(x))}`. -/
def twistedRecurrenceSetSource (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I) : Set I :=
  Filter.limsup (twistedRecurrenceEventSource T μ M f) Filter.atTop

/-- Definitional unfolding of `twistedRecurrenceSetSource`. -/
theorem twistedRecurrenceSetSource_def (T : I → I) (μ : Measure I) (M : ℕ → ℝ) (f : I → I) :
    twistedRecurrenceSetSource T μ M f =
      Filter.limsup (twistedRecurrenceEventSource T μ M f) Filter.atTop := rfl

/-- Membership characterization for `twistedRecurrenceSetSource`. -/
@[simp, grind =]
theorem mem_twistedRecurrenceSetSource_iff {T : I → I} {μ : Measure I} {M : ℕ → ℝ} {f : I → I}
    {x : I} :
    x ∈ twistedRecurrenceSetSource T μ M f ↔
      ∃ᶠ n in Filter.atTop, T^[n] x ∈ Metric.ball (f x) (targetRadius μ (M n) x) := by
  rw [twistedRecurrenceSetSource_def, Filter.mem_limsup_iff_frequently_mem]
  rfl

/-- A map `f : I → I` is *piecewise Lipschitz* if `I` admits a countable partition into
order-connected pieces on each of which `f` is Lipschitz. -/
def IsPiecewiseLipschitz (f : I → I) : Prop :=
  ∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
    ∀ s ∈ S, s.OrdConnected ∧ ∃ C : ℝ≥0, LipschitzOnWith C f s

/-- Definitional unfolding of `IsPiecewiseLipschitz`. -/
theorem isPiecewiseLipschitz_def (f : I → I) :
    IsPiecewiseLipschitz f =
      (∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
        ∀ s ∈ S, s.OrdConnected ∧ ∃ C : ℝ≥0, LipschitzOnWith C f s) := rfl

/-- Characterization of `IsPiecewiseLipschitz`. -/
@[simp, grind =]
theorem isPiecewiseLipschitz_iff (f : I → I) :
    IsPiecewiseLipschitz f ↔
      ∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
        ∀ s ∈ S, s.OrdConnected ∧ ∃ C : ℝ≥0, LipschitzOnWith C f s := Iff.rfl

/-- A map `f : I → I` is *piecewise monotone* if `I` admits a countable partition into
order-connected pieces on each of which `f` is monotone or antitone. -/
def IsPiecewiseMonotone (f : I → I) : Prop :=
  ∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
    ∀ s ∈ S, s.OrdConnected ∧ (MonotoneOn f s ∨ AntitoneOn f s)

/-- Definitional unfolding of `IsPiecewiseMonotone`. -/
theorem isPiecewiseMonotone_def (f : I → I) :
    IsPiecewiseMonotone f =
      (∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
        ∀ s ∈ S, s.OrdConnected ∧ (MonotoneOn f s ∨ AntitoneOn f s)) := rfl

/-- Characterization of `IsPiecewiseMonotone`. -/
@[simp, grind =]
theorem isPiecewiseMonotone_iff (f : I → I) :
    IsPiecewiseMonotone f ↔
      ∃ S : Set (Set I), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
        ∀ s ∈ S, s.OrdConnected ∧ (MonotoneOn f s ∨ AntitoneOn f s) := Iff.rfl

private lemma finite_sdiff_interior_of_ordConnected {s : Set I} (hs : s.OrdConnected) :
    (s \ interior s).Finite := by
  by_cases hemp : (s \ interior s).Nonempty
  · obtain ⟨a, ha⟩ := hemp
    have hno3 : ∀ x ∈ s \ interior s, ∀ y ∈ s \ interior s, ∀ z ∈ s \ interior s,
        ¬ (x < y ∧ y < z) := by
      intro x hx y hy z hz ⟨hxy, hyz⟩
      have hsub : Set.Ioo x z ⊆ s := Set.Ioo_subset_Icc_self.trans (hs.out hx.1 hz.1)
      have hopen : IsOpen (Set.Ioo x z) := by
        have heq : Set.Ioo x z = Subtype.val ⁻¹' Set.Ioo (x : ℝ) (z : ℝ) := by
          ext w
          simp [Set.mem_Ioo]
        rw [heq]
        exact isOpen_Ioo.preimage continuous_subtype_val
      exact hy.2 (interior_maximal hsub hopen ⟨hxy, hyz⟩)
    have hleft_sub : {x ∈ s \ interior s | x < a}.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact hno3 x hx.1 y hy.1 a ha ⟨hlt, hy.2⟩
      · exact hno3 y hy.1 x hx.1 a ha ⟨hlt, hx.2⟩
    have hright_sub : {x ∈ s \ interior s | a < x}.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact hno3 a ha x hx.1 y hy.1 ⟨hx.2, hlt⟩
      · exact hno3 a ha y hy.1 x hx.1 ⟨hy.2, hlt⟩
    have hcov : s \ interior s ⊆
        {a} ∪ ({x ∈ s \ interior s | x < a} ∪ {x ∈ s \ interior s | a < x}) := by
      intro x hx
      rcases lt_trichotomy x a with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hx, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hx, hgt⟩)
    exact ((Set.finite_singleton a).union (hleft_sub.finite.union hright_sub.finite)).subset hcov
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp]

/-- Any piecewise Lipschitz function `f : I → I` is Borel measurable. -/
theorem IsPiecewiseLipschitz.measurable {f : I → I} (hf : IsPiecewiseLipschitz f) :
    Measurable f := by
  obtain ⟨S, hS_count, -, hS_union, hS_pieces⟩ := hf
  let U : Set I := ⋃ s ∈ S, interior s
  have hcont_U : ∀ x ∈ U, ContinuousAt f x := by
    intro x hx
    obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨_, C, hLip⟩ := hS_pieces s hsS
    have hcontOn : ContinuousOn f (interior s) :=
      hLip.continuousOn.mono interior_subset
    exact hcontOn.continuousAt (isOpen_interior.mem_nhds hxs)
  have hcompl_sub : {x : I | ¬ ContinuousAt f x} ⊆ ⋃ s ∈ S, (s \ interior s) := by
    intro x hx
    have hxU : x ∉ U := fun h => hx (hcont_U x h)
    have hx_univ : x ∈ ⋃₀ S := by rw [hS_union]; trivial
    obtain ⟨s, hsS, hxs⟩ := hx_univ
    refine Set.mem_iUnion₂.mpr ⟨s, hsS, hxs, fun hxi => hxU ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hsS, hxi⟩
  have hunion_count : (⋃ s ∈ S, (s \ interior s)).Countable :=
    hS_count.biUnion fun s hs =>
      (finite_sdiff_interior_of_ordConnected (hS_pieces s hs).1).countable
  exact measurable_of_countable_not_continuousAt (hunion_count.mono hcompl_sub)

/-- Every `twistedRecurrenceEvent` is Borel measurable when `T` is measurable, `f` is piecewise
Lipschitz, and `μ` has the ball radius property with `M n ∈ (0, 1)`. -/
theorem measurableSet_twistedRecurrenceEvent {T : I → I} {μ : Measure I} [IsProbabilityMeasure μ]
    {M : ℕ → ℝ} {f : I → I} (hT : Measurable T) (hf : IsPiecewiseLipschitz f)
    (hμ : HasBallRadiusProperty μ) {n : ℕ} (hMn : M n ∈ Set.Ioo 0 1) :
    MeasurableSet (twistedRecurrenceEvent T μ M f n) := by
  have hf_meas : Measurable f := hf.measurable
  have hTn_meas : Measurable (T^[n]) := hT.iterate n
  have hr_meas : Measurable (targetRadius μ (M n)) :=
    (lipschitzWith_targetRadius hμ hMn).continuous.measurable
  have hdist_meas : Measurable (fun x : I => dist (T^[n] x) (f x)) :=
    continuous_dist.measurable.comp (hTn_meas.prodMk hf_meas)
  have hrad_meas : Measurable (fun x : I => targetRadius μ (M n) (f x)) :=
    hr_meas.comp hf_meas
  change MeasurableSet {x : I | dist (T^[n] x) (f x) < targetRadius μ (M n) (f x)}
  exact measurableSet_lt hdist_meas hrad_meas

/-- Every `twistedRecurrenceEventSource` is Borel measurable when `T` is measurable, `f` is
piecewise Lipschitz, and `μ` has the ball radius property with `M n ∈ (0, 1)`. -/
theorem measurableSet_twistedRecurrenceEventSource {T : I → I} {μ : Measure I}
    [IsProbabilityMeasure μ] {M : ℕ → ℝ} {f : I → I} (hT : Measurable T)
    (hf : IsPiecewiseLipschitz f) (hμ : HasBallRadiusProperty μ) {n : ℕ}
    (hMn : M n ∈ Set.Ioo 0 1) :
    MeasurableSet (twistedRecurrenceEventSource T μ M f n) := by
  have hf_meas : Measurable f := hf.measurable
  have hTn_meas : Measurable (T^[n]) := hT.iterate n
  have hr_meas : Measurable (targetRadius μ (M n)) :=
    (lipschitzWith_targetRadius hμ hMn).continuous.measurable
  have hdist_meas : Measurable (fun x : I => dist (T^[n] x) (f x)) :=
    continuous_dist.measurable.comp (hTn_meas.prodMk hf_meas)
  change MeasurableSet {x : I | dist (T^[n] x) (f x) < targetRadius μ (M n) x}
  exact measurableSet_lt hdist_meas hr_meas

/-- The `twistedRecurrenceSet` is Borel measurable when `T` is measurable, `f` is piecewise
Lipschitz, and `μ` has the ball radius property with `M n ∈ (0, 1)` for all `n`. -/
theorem measurableSet_twistedRecurrenceSet {T : I → I} {μ : Measure I} [IsProbabilityMeasure μ]
    {M : ℕ → ℝ} {f : I → I} (hT : Measurable T) (hf : IsPiecewiseLipschitz f)
    (hμ : HasBallRadiusProperty μ) (hM : ∀ n, M n ∈ Set.Ioo 0 1) :
    MeasurableSet (twistedRecurrenceSet T μ M f) := by
  rw [twistedRecurrenceSet_def, Filter.limsup_eq_iInf_iSup_of_nat]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion (Set.to_countable _) fun m _ => ?_
  exact measurableSet_twistedRecurrenceEvent hT hf hμ (hM m)

/-- The `twistedRecurrenceSetSource` is Borel measurable when `T` is measurable, `f` is piecewise
Lipschitz, and `μ` has the ball radius property with `M n ∈ (0, 1)` for all `n`. -/
theorem measurableSet_twistedRecurrenceSetSource {T : I → I} {μ : Measure I}
    [IsProbabilityMeasure μ] {M : ℕ → ℝ} {f : I → I} (hT : Measurable T)
    (hf : IsPiecewiseLipschitz f) (hμ : HasBallRadiusProperty μ) (hM : ∀ n, M n ∈ Set.Ioo 0 1) :
    MeasurableSet (twistedRecurrenceSetSource T μ M f) := by
  rw [twistedRecurrenceSetSource_def, Filter.limsup_eq_iInf_iSup_of_nat]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion (Set.to_countable _) fun m _ => ?_
  exact measurableSet_twistedRecurrenceEventSource hT hf hμ (hM m)

end RecurrenceAndPiecewise

end Papers.arxiv_2301_04736
