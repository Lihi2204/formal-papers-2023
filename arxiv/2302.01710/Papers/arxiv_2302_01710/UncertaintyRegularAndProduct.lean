module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_01710.UncertaintySpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Regular Distributions, Critical Values, and Product Uncertainty Spaces

This module formalizes under standard Lean axioms regular uncertainty distributions, quantile
inverses, the measure inversion theorem, single-fold optimistic, pessimistic, and expected critical
values (including constant-variable evaluations, quantile-integral formulas, and compact-support
representations), Yang–Liu generalized uncertain measures, two-fold uncertainty distributions and
their open-value supports, and Liu's finite product uncertain measure realizing independent
uncertain variables with prescribed marginal distributions.

## Main declarations

* `Papers.arxiv_2302_01710.IsRegularUD`, `Papers.arxiv_2302_01710.invUD`,
  `Papers.arxiv_2302_01710.isRegularUD_iff_existsUnique_inv`,
  `Papers.arxiv_2302_01710.measure_ge_eq_one_sub_uncertaintyDist`: Regular uncertainty
  distributions, quantile inverses on `(0, 1)`, and the measure inversion theorem.
* `Papers.arxiv_2302_01710.optimisticVal`, `Papers.arxiv_2302_01710.pessimisticVal`,
  `Papers.arxiv_2302_01710.expectedVal`,
  `Papers.arxiv_2302_01710.expectedVal_eq_integral_invUD`,
  `Papers.arxiv_2302_01710.optimisticVal_const`,
  `Papers.arxiv_2302_01710.pessimisticVal_const`,
  `Papers.arxiv_2302_01710.expectedVal_const`: Single-fold critical values, quantile-integral
  representations, and constant uncertain variable evaluations.
* `Papers.arxiv_2302_01710.IsGeneralizedUncertainMeasure`,
  `Papers.arxiv_2302_01710.twoFoldUD`, `Papers.arxiv_2302_01710.twoFoldSupport`,
  `Papers.arxiv_2302_01710.IsUncertainIndependent`,
  `Papers.arxiv_2302_01710.productUncertainMeasure`,
  `Papers.arxiv_2302_01710.exists_independent_uncertainVars_of_isUncertaintyDist`: Generalized
  uncertain measures, two-fold uncertainty distributions and supports, Liu independence, and
  product realization of independent uncertain variables.

## Source correspondence

* `\label{def.7}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `IsRegularUD`, `isRegularUD_iff_existsUnique_inv`, and `invUD`.
* `\label{def.8}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `IsGeneralizedUncertainMeasure` and `exists_strict_generalizedUncertainMeasure`.
* `\label{def.9}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  Measurable real-valued functions over `(Γ, M)` with `[IsGeneralizedUncertainMeasure M]`.
* `\label{def.10}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `twoFoldUD` and `twoFoldSupport`.
* `\label{def.13}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `optimisticVal`, `pessimisticVal`, `expectedVal`, their quantile formulas, and
  `optimisticVal_const`, `pessimisticVal_const`, `expectedVal_const`.
* `\label{thm.2}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `measure_le_eq_uncertaintyDist` and `measure_ge_eq_one_sub_uncertaintyDist`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2302_01710

/-! ### 1. Regular Uncertainty Distributions, `invUD`, and Measure Inversion -/

/-- Liu's regularity predicate for an uncertainty distribution `Φ : ℝ → ℝ`: continuity, strict
monotonicity on `{x | 0 < Φ x ∧ Φ x < 1}`, and asymptotic limits `0` at `-∞` and `1` at `+∞`. -/
def IsRegularUD (Φ : ℝ → ℝ) : Prop :=
  Continuous Φ ∧
  StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
  Filter.Tendsto Φ Filter.atBot (nhds 0) ∧
  Filter.Tendsto Φ Filter.atTop (nhds 1)

theorem isRegularUD_def (Φ : ℝ → ℝ) :
    IsRegularUD Φ =
      (Continuous Φ ∧ StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
        Filter.Tendsto Φ Filter.atBot (nhds 0) ∧ Filter.Tendsto Φ Filter.atTop (nhds 1)) := by
  rfl

@[simp, grind =]
theorem isRegularUD_iff {Φ : ℝ → ℝ} :
    IsRegularUD Φ ↔
      Continuous Φ ∧ StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
      Filter.Tendsto Φ Filter.atBot (nhds 0) ∧ Filter.Tendsto Φ Filter.atTop (nhds 1) := by
  rfl

/-- Continuity of a regular uncertainty distribution. -/
theorem IsRegularUD.continuous {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ) : Continuous Φ :=
  hΦ.1

/-- Strict monotonicity of a regular uncertainty distribution on `{x | 0 < Φ x ∧ Φ x < 1}`. -/
theorem IsRegularUD.strictMonoOn {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ) :
    StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} :=
  hΦ.2.1

/-- Left asymptotic limit `Φ(x) → 0` as `x → -∞` for a regular uncertainty distribution. -/
theorem IsRegularUD.tendsto_atBot {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ) :
    Filter.Tendsto Φ Filter.atBot (nhds 0) :=
  hΦ.2.2.1

/-- Right asymptotic limit `Φ(x) → 1` as `x → +∞` for a regular uncertainty distribution. -/
theorem IsRegularUD.tendsto_atTop {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ) :
    Filter.Tendsto Φ Filter.atTop (nhds 1) :=
  hΦ.2.2.2

/-- Every monotone regular uncertainty distribution takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem IsRegularUD.mem_Icc {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ) (hmono : Monotone Φ) (x : ℝ) :
    Φ x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_contra! hneg
    rcases (((tendsto_order.mp hΦ.tendsto_atBot).1 (Φ x / 2) (by linarith)).and
      (Filter.eventually_le_atBot x)).exists with ⟨y, hy_gt, hyx⟩
    linarith [hmono hyx]
  · by_contra! hgt1
    rcases (((tendsto_order.mp hΦ.tendsto_atTop).2 ((Φ x + 1) / 2) (by linarith)).and
      (Filter.eventually_ge_atTop x)).exists with ⟨y, hy_lt, hxy⟩
    linarith [hmono hxy]

/-- Every `[0, 1]`-valued regular uncertainty distribution is globally monotone on `ℝ`. -/
theorem IsRegularUD.monotone {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) : Monotone Φ := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_contra! hyx
    have hx_pos : 0 < Φ x := lt_of_le_of_lt (hIcc y).1 hyx
    have hy_lt1 : Φ y < 1 := lt_of_lt_of_le hyx (hIcc x).2
    by_cases hx_lt1 : Φ x < 1
    · by_cases hy_pos : 0 < Φ y
      · exact (not_lt_of_ge hyx.le) (hΦ.strictMonoOn ⟨hx_pos, hx_lt1⟩ ⟨hy_pos, hy_lt1⟩ hlt)
      · have hy0 : Φ y = 0 := le_antisymm (not_lt.mp hy_pos) (hIcc y).1
        rcases intermediate_value_Icc' hxy hΦ.continuous.continuousOn
            (show Φ x / 2 ∈ Set.Icc (Φ y) (Φ x) from ⟨by linarith, by linarith⟩) with
          ⟨z, ⟨hxz, _⟩, hz_eq⟩
        have hz_mem : z ∈ {t | 0 < Φ t ∧ Φ t < 1} := ⟨by linarith, by linarith⟩
        have hxz_lt : x < z := lt_of_le_of_ne hxz (fun h ↦ by subst h; linarith)
        linarith [hΦ.strictMonoOn ⟨hx_pos, hx_lt1⟩ hz_mem hxz_lt]
    · have hx1 : Φ x = 1 := le_antisymm (hIcc x).2 (not_lt.mp hx_lt1)
      let v₁ := (1 + Φ y) / 2
      let v₂ := (1 + v₁) / 2
      have hv_ord : Φ y < v₁ ∧ 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < 1 :=
        ⟨by dsimp [v₁]; linarith, by dsimp [v₁]; linarith [(hIcc y).1],
          by dsimp [v₁, v₂]; linarith, by dsimp [v₁, v₂]; linarith⟩
      rcases intermediate_value_Icc' hxy hΦ.continuous.continuousOn
          (show v₂ ∈ Set.Icc (Φ y) (Φ x) from
            ⟨by linarith [hv_ord.1, hv_ord.2.2.1], by linarith [hv_ord.2.2.2]⟩) with
        ⟨z₂, ⟨_, hz₂y⟩, hz₂_eq⟩
      rcases intermediate_value_Icc' hz₂y hΦ.continuous.continuousOn
          (show v₁ ∈ Set.Icc (Φ y) (Φ z₂) from
            ⟨hv_ord.1.le, by linarith [hv_ord.2.2.1]⟩) with
        ⟨z₁, ⟨hz₂z₁, _⟩, hz₁_eq⟩
      have hz₂_m : z₂ ∈ {t | 0 < Φ t ∧ Φ t < 1} :=
        ⟨by linarith [hv_ord.2.1, hv_ord.2.2.1], by linarith [hv_ord.2.2.2]⟩
      have hz₁_m : z₁ ∈ {t | 0 < Φ t ∧ Φ t < 1} :=
        ⟨by linarith [hv_ord.2.1], by linarith [hv_ord.2.2.1, hv_ord.2.2.2]⟩
      have hlt_z : z₂ < z₁ := lt_of_le_of_ne hz₂z₁ (fun h ↦ by subst h; linarith [hv_ord.2.2.1])
      linarith [hΦ.strictMonoOn hz₂_m hz₁_m hlt_z, hv_ord.2.2.1]

/-- Every `[0, 1]`-valued regular uncertainty distribution is a single-fold uncertainty
distribution. -/
theorem IsRegularUD.isUncertaintyDist {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) : IsUncertaintyDist Φ := by
  rcases ((tendsto_order.mp hΦ.tendsto_atTop).1 (1 / 2) (by norm_num)).exists with ⟨x₁, hx₁⟩
  rcases ((tendsto_order.mp hΦ.tendsto_atBot).2 (1 / 2) (by norm_num)).exists with ⟨x₂, hx₂⟩
  exact isUncertaintyDist_of_continuous hIcc (hΦ.monotone hIcc) hΦ.continuous
    ⟨x₁, by linarith⟩ ⟨x₂, by linarith⟩

/-- Quantile characterization of regularity: for any monotone `[0, 1]`-valued function `Φ`,
`IsRegularUD Φ` holds if and only if every `α ∈ (0, 1)` has a unique preimage under `Φ`. -/
theorem isRegularUD_iff_existsUnique_inv {Φ : ℝ → ℝ}
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (hmono : Monotone Φ) :
    IsRegularUD Φ ↔ ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃! x : ℝ, Φ x = α := by
  constructor
  · rintro hΦ α ⟨hα0, hα1⟩
    rcases ((tendsto_order.mp hΦ.tendsto_atBot).2 α hα0).exists with ⟨a, ha⟩
    rcases (((tendsto_order.mp hΦ.tendsto_atTop).1 α hα1).and
      (Filter.eventually_ge_atTop a)).exists with ⟨b, hb, hab⟩
    rcases intermediate_value_Icc hab hΦ.continuous.continuousOn ⟨ha.le, hb.le⟩ with ⟨x, _, hx⟩
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    have hx_m : x ∈ {t | 0 < Φ t ∧ Φ t < 1} := ⟨hx.symm ▸ hα0, hx.symm ▸ hα1⟩
    have hy_m : y ∈ {t | 0 < Φ t ∧ Φ t < 1} := ⟨hy.symm ▸ hα0, hy.symm ▸ hα1⟩
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · linarith [hΦ.strictMonoOn hy_m hx_m hyx]
    · rfl
    · linarith [hΦ.strictMonoOn hx_m hy_m hxy]
  · intro hexu
    have hstrict : StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} :=
      fun _ ⟨hx0, hx1⟩ _ _ hxy ↦ lt_of_le_of_ne (hmono hxy.le) fun heq ↦
        hxy.ne ((hexu _ ⟨hx0, hx1⟩).unique rfl heq.symm)
    have hatBot : Filter.Tendsto Φ Filter.atBot (nhds 0) := by
      refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun x ↦ lt_of_lt_of_le hb (hIcc x).1,
        fun b hb ↦ ?_⟩
      let α := min (b / 2) (1 / 2)
      rcases (hexu α ⟨lt_min (by linarith) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩).exists with ⟨x₀, hx₀⟩
      filter_upwards [Filter.eventually_le_atBot x₀] with x hx
      exact (hx₀ ▸ hmono hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hatTop : Filter.Tendsto Φ Filter.atTop (nhds 1) := by
      refine tendsto_order.mpr ⟨fun b hb ↦ ?_,
        fun b hb ↦ .of_forall fun x ↦ (hIcc x).2.trans_lt hb⟩
      let α := max ((b + 1) / 2) (1 / 2)
      rcases (hexu α ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by norm_num)⟩).exists with ⟨x₀, hx₀⟩
      filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
      exact ((by linarith : b < (b + 1) / 2).trans_le (le_max_left _ _)).trans_le (hx₀ ▸ hmono hx)
    have hcont : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro x
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · by_cases hx0 : Φ x = 0
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have h0 : Φ y = 0 := le_antisymm ((hmono hy).trans_eq hx0) (hIcc y).1
          rw [h0, hx0]
        · have hx_pos : 0 < Φ x := lt_of_le_of_ne (hIcc x).1 (Ne.symm hx0)
          refine continuousWithinAt_left_of_monotoneOn_of_exists_between
            (hmono.monotoneOn Set.univ) Filter.univ_mem fun b hb ↦ ?_
          let α := (max b 0 + Φ x) / 2
          rcases (hexu α ⟨by dsimp [α]; linarith [le_max_right b 0],
            by dsimp [α]; linarith [(hIcc x).2, max_lt hb hx_pos]⟩).exists with ⟨c, hc⟩
          exact ⟨c, trivial, by dsimp [α] at hc; linarith [le_max_left b 0],
            by dsimp [α] at hc; linarith [max_lt hb hx_pos]⟩
      · by_cases hx1 : Φ x = 1
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have h1 : Φ y = 1 := le_antisymm (hIcc y).2 (hx1 ▸ hmono hy)
          rw [h1, hx1]
        · have hx_lt1 : Φ x < 1 := lt_of_le_of_ne (hIcc x).2 hx1
          refine continuousWithinAt_right_of_monotoneOn_of_exists_between
            (hmono.monotoneOn Set.univ) Filter.univ_mem fun b hb ↦ ?_
          let α := (Φ x + min b 1) / 2
          have hb_pos : 0 < min b 1 := lt_min (lt_of_le_of_lt (hIcc x).1 hb) zero_lt_one
          rcases (hexu α ⟨by dsimp [α]; linarith [(hIcc x).1],
            by dsimp [α]; linarith [min_le_right b 1]⟩).exists with ⟨c, hc⟩
          exact ⟨c, trivial, by dsimp [α] at hc; linarith [lt_min hb hx_lt1],
            by dsimp [α] at hc; linarith [min_le_left b 1]⟩
    exact ⟨hcont, hstrict, hatBot, hatTop⟩

/-- Quantile inverse `Φ⁻¹(α) = sInf {x : ℝ | α ≤ Φ x}` of an uncertainty distribution `Φ`. -/
noncomputable def invUD (Φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf {x : ℝ | α ≤ Φ x}

theorem invUD_def (Φ : ℝ → ℝ) : invUD Φ = fun α ↦ sInf {x : ℝ | α ≤ Φ x} := by rfl

@[simp, grind =]
theorem invUD_apply (Φ : ℝ → ℝ) (α : ℝ) : invUD Φ α = sInf {x : ℝ | α ≤ Φ x} := by rfl

section RegularQuantileAPI

variable {Φ : ℝ → ℝ}

/-- For a regular uncertainty distribution `Φ` and `α ∈ (0, 1)`, `{x | α ≤ Φ x}` is nonempty. -/
theorem nonempty_setOf_le_regularUD (hΦ : IsRegularUD Φ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x : ℝ | α ≤ Φ x}.Nonempty := by
  rcases ((tendsto_order.mp hΦ.tendsto_atTop).1 α hα.2).exists with ⟨b, hb⟩
  exact ⟨b, hb.le⟩

/-- For a `[0, 1]`-valued regular uncertainty distribution `Φ` and `α ∈ (0, 1)`, `{x | α ≤ Φ x}` is
bounded below. -/
theorem bddBelow_setOf_le_regularUD (hΦ : IsRegularUD Φ) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : BddBelow {x : ℝ | α ≤ Φ x} := by
  rcases ((tendsto_order.mp hΦ.tendsto_atBot).2 α hα.1).exists with ⟨a, ha⟩
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra! hxa
  have hle := (hΦ.monotone hIcc) hxa.le
  linarith [show α ≤ Φ x from hx]

/-- Right-inverse identity `Φ (invUD Φ α) = α` for any `[0, 1]`-valued regular uncertainty
distribution `Φ` and `α ∈ (0, 1)`. -/
theorem IsRegularUD.apply_invUD (hΦ : IsRegularUD Φ) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : Φ (invUD Φ α) = α := by
  have hmono := hΦ.monotone hIcc
  rcases ((isRegularUD_iff_existsUnique_inv hIcc hmono).mp hΦ α hα) with ⟨x₀, hx₀, _⟩
  have hle : invUD Φ α ≤ x₀ :=
    csInf_le (bddBelow_setOf_le_regularUD hΦ hIcc hα) (show α ≤ Φ x₀ from hx₀.ge)
  have hmem : invUD Φ α ∈ {x : ℝ | α ≤ Φ x} :=
    (isClosed_Ici.preimage hΦ.continuous).csInf_mem (nonempty_setOf_le_regularUD hΦ hα)
      (bddBelow_setOf_le_regularUD hΦ hIcc hα)
  exact le_antisymm ((hmono hle).trans_eq hx₀) hmem

/-- Unique-preimage equivalence `invUD Φ α = x ↔ Φ x = α` for `α ∈ (0, 1)`. -/
theorem IsRegularUD.invUD_eq_iff (hΦ : IsRegularUD Φ) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} : invUD Φ α = x ↔ Φ x = α := by
  refine ⟨fun h ↦ h ▸ hΦ.apply_invUD hIcc hα, fun hx ↦ ?_⟩
  exact ((isRegularUD_iff_existsUnique_inv hIcc (hΦ.monotone hIcc)).mp hΦ α hα).unique
    (hΦ.apply_invUD hIcc hα) hx

/-- Galois connection `invUD Φ α ≤ x ↔ α ≤ Φ x` for a `[0, 1]`-valued regular uncertainty
distribution and `α ∈ (0, 1)`. -/
theorem IsRegularUD.invUD_le_iff (hΦ : IsRegularUD Φ) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} : invUD Φ α ≤ x ↔ α ≤ Φ x :=
  ⟨fun hle ↦ (hΦ.apply_invUD hIcc hα).symm.le.trans ((hΦ.monotone hIcc) hle),
   csInf_le (bddBelow_setOf_le_regularUD hΦ hIcc hα)⟩

/-- Upper quantile equivalence `x ≤ invUD Φ α ↔ Φ x ≤ α` for a `[0, 1]`-valued regular uncertainty
distribution and `α ∈ (0, 1)`. -/
theorem IsRegularUD.le_invUD_iff (hΦ : IsRegularUD Φ) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} : x ≤ invUD Φ α ↔ Φ x ≤ α := by
  have hmono := hΦ.monotone hIcc
  refine ⟨fun hle ↦ (hmono hle).trans_eq (hΦ.apply_invUD hIcc hα), fun hle ↦ ?_⟩
  by_contra! hlt
  have hα_eq := hΦ.apply_invUD hIcc hα
  have himem : invUD Φ α ∈ {t | 0 < Φ t ∧ Φ t < 1} :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  by_cases hx1 : Φ x < 1
  · have hx0 : 0 < Φ x := by linarith [hα.1, hmono hlt.le]
    linarith [hΦ.strictMonoOn himem ⟨hx0, hx1⟩ hlt]
  · linarith [hα.2, not_lt.mp hx1]

/-- Left-inverse identity `invUD Φ (Φ x) = x` on `{x | 0 < Φ x ∧ Φ x < 1}`. -/
theorem IsRegularUD.invUD_apply_of_pos_lt_one (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx0 : 0 < Φ x) (hx1 : Φ x < 1) :
    invUD Φ (Φ x) = x :=
  (hΦ.invUD_eq_iff hIcc ⟨hx0, hx1⟩).mpr rfl

/-- The quantile inverse `invUD Φ` of a `[0, 1]`-valued regular uncertainty distribution is
strictly increasing on `Set.Ioo 0 1`. -/
theorem IsRegularUD.strictMonoOn_invUD (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) : StrictMonoOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hαβ
  by_contra! hge
  have hle : β ≤ α :=
    calc β = Φ (invUD Φ β) := (hΦ.apply_invUD hIcc hβ).symm
      _ ≤ Φ (invUD Φ α) := (hΦ.monotone hIcc) hge
      _ = α := hΦ.apply_invUD hIcc hα
  linarith

/-- The quantile inverse `invUD Φ` of a `[0, 1]`-valued regular uncertainty distribution is
continuous on `Set.Ioo 0 1`. -/
theorem IsRegularUD.continuousOn_invUD (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) := by
  intro α hα
  refine ContinuousAt.continuousWithinAt ?_
  refine (hΦ.strictMonoOn_invUD hIcc).continuousAt_of_exists_between (isOpen_Ioo.mem_nhds hα) ?_ ?_
  · intro b hb
    let c := max b (invUD Φ α - 1)
    have hc_lt : c < invUD Φ α := max_lt hb (by linarith)
    have hΦc_lt : Φ c < α := by
      by_contra! hge
      exact (not_le_of_gt hc_lt) ((hΦ.invUD_le_iff hIcc hα).mpr hge)
    let β := (Φ c + α) / 2
    have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [β]; linarith [(hIcc c).1, hα.1], by dsimp [β]; linarith [hΦc_lt, hα.2]⟩
    exact ⟨β, hβ,
      (le_max_left b _).trans ((hΦ.le_invUD_iff hIcc hβ).mpr (show Φ c ≤ β by dsimp [β]; linarith)),
      (hΦ.strictMonoOn_invUD hIcc hβ hα (by dsimp [β]; linarith))⟩
  · intro b hb
    let c := min b (invUD Φ α + 1)
    have hc_gt : invUD Φ α < c := lt_min hb (by linarith)
    have hΦc_gt : α < Φ c := by
      by_contra! hle
      exact (not_le_of_gt hc_gt) ((hΦ.le_invUD_iff hIcc hα).mpr hle)
    let β := (α + Φ c) / 2
    have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [β]; linarith [hα.1, hΦc_gt], by dsimp [β]; linarith [(hIcc c).2, hα.2]⟩
    exact ⟨β, hβ, (hΦ.strictMonoOn_invUD hIcc hα hβ (by dsimp [β]; linarith)),
      ((hΦ.invUD_le_iff hIcc hβ).mpr (show β ≤ Φ c by dsimp [β]; linarith)).trans
        (min_le_left b _)⟩

end RegularQuantileAPI

/-- Lower tail identity `M {γ | ξ γ ≤ r} = uncertaintyDist M ξ r`. -/
theorem measure_le_eq_uncertaintyDist {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (r : ℝ) :
    M {γ | ξ γ ≤ r} = uncertaintyDist M ξ r :=
  (uncertaintyDist_apply M ξ r).symm

/-- Measure inversion identity for upper tails of regular uncertain variables: if `ξ` is measurable
and `uncertaintyDist M ξ` is regular, then `M {γ | r ≤ ξ γ} = 1 - uncertaintyDist M ξ r` for every
`r : ℝ`. -/
theorem measure_ge_eq_one_sub_uncertaintyDist {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) (r : ℝ) :
    M {γ | r ≤ ξ γ} = 1 - uncertaintyDist M ξ r := by
  have hge_lb : 1 - uncertaintyDist M ξ r ≤ M {γ | r ≤ ξ γ} := by
    have hsub : {γ : Γ | r < ξ γ} ⊆ {γ : Γ | r ≤ ξ γ} := fun _ (h : r < ξ _) ↦ h.le
    have hcompl : {γ : Γ | r < ξ γ} = {γ : Γ | ξ γ ≤ r}ᶜ := by ext; simp [not_le]
    have hm := IsUncertainMeasure.mono (M := M) (hξ measurableSet_Ioi) (hξ measurableSet_Ici) hsub
    change M {γ | r < ξ γ} ≤ M {γ | r ≤ ξ γ} at hm
    rwa [hcompl, IsUncertainMeasure.compl_eq_one_sub (M := M) (A := {γ | ξ γ ≤ r})
      (hξ measurableSet_Iic), ← uncertaintyDist_apply M ξ r] at hm
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hge_lb
  rcases Metric.continuousAt_iff.mp (hreg.continuous.continuousAt (x := r)) ε hε with
    ⟨δ, hδ, hclose⟩
  have hsub : {γ : Γ | r ≤ ξ γ} ⊆ {γ : Γ | r - δ / 2 < ξ γ} := fun _ h ↦ by dsimp at *; linarith
  have hm := IsUncertainMeasure.mono (M := M) (hξ measurableSet_Ici) (hξ measurableSet_Ioi) hsub
  change M {γ | r ≤ ξ γ} ≤ M {γ | r - δ / 2 < ξ γ} at hm
  have hcompl : {γ : Γ | r - δ / 2 < ξ γ} = {γ : Γ | ξ γ ≤ r - δ / 2}ᶜ := by ext; simp [not_le]
  rw [hcompl, IsUncertainMeasure.compl_eq_one_sub (M := M) (A := {γ | ξ γ ≤ r - δ / 2})
    (hξ measurableSet_Iic), ← uncertaintyDist_apply M ξ (r - δ / 2)] at hm
  have hdist : dist (r - δ / 2) r < δ := by
    rw [Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hΦ := hclose hdist
  rw [Real.dist_eq] at hΦ
  linarith [(abs_lt.mp hΦ).1]

/-! ### 2. Critical Values of Single-Fold Uncertain Variables -/

/-- The `α`-optimistic value `sSup {r : ℝ | α ≤ M {γ | r ≤ ξ γ}}` of an uncertain variable `ξ`. -/
noncomputable def optimisticVal {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) : ℝ :=
  sSup {r : ℝ | α ≤ M {γ | r ≤ ξ γ}}

theorem optimisticVal_def {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    optimisticVal M ξ = fun α ↦ sSup {r : ℝ | α ≤ M {γ | r ≤ ξ γ}} := by rfl

@[simp, grind =]
theorem optimisticVal_apply {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) :
    optimisticVal M ξ α = sSup {r : ℝ | α ≤ M {γ | r ≤ ξ γ}} := by rfl

/-- The `α`-pessimistic value `sInf {r : ℝ | α ≤ M {γ | ξ γ ≤ r}}` of an uncertain variable `ξ`. -/
noncomputable def pessimisticVal {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) : ℝ :=
  sInf {r : ℝ | α ≤ M {γ | ξ γ ≤ r}}

theorem pessimisticVal_def {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    pessimisticVal M ξ = fun α ↦ sInf {r : ℝ | α ≤ M {γ | ξ γ ≤ r}} := by rfl

@[simp, grind =]
theorem pessimisticVal_apply {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) :
    pessimisticVal M ξ α = sInf {r : ℝ | α ≤ M {γ | ξ γ ≤ r}} := by rfl

/-- Liu's expected value `(∫ r in Ici 0, M {γ | r ≤ ξ γ}) - (∫ r in Iic 0, M {γ | ξ γ ≤ r})` of an
uncertain variable `ξ`. -/
noncomputable def expectedVal {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) : ℝ :=
  (∫ r in Set.Ici (0 : ℝ), M {γ | r ≤ ξ γ}) - (∫ r in Set.Iic (0 : ℝ), M {γ | ξ γ ≤ r})

theorem expectedVal_def {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    expectedVal M ξ =
      (∫ r in Set.Ici (0 : ℝ), M {γ | r ≤ ξ γ}) - (∫ r in Set.Iic (0 : ℝ), M {γ | ξ γ ≤ r}) := by
  rfl

@[simp, grind =]
theorem expectedVal_apply {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    expectedVal M ξ =
      (∫ r in Set.Ici (0 : ℝ), M {γ | r ≤ ξ γ}) - (∫ r in Set.Iic (0 : ℝ), M {γ | ξ γ ≤ r}) := by
  rfl

section CriticalValuesRegular

variable {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : Γ → ℝ}

/-- Nonemptiness of `{r | α ≤ M {γ | r ≤ ξ γ}}` for regular `ξ` and `α ∈ (0, 1)`. -/
theorem nonempty_optimisticSet (hξ : Measurable ξ) (hreg : IsRegularUD (uncertaintyDist M ξ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {r : ℝ | α ≤ M {γ | r ≤ ξ γ}}.Nonempty := by
  rcases ((tendsto_order.mp hreg.tendsto_atBot).2 (1 - α) (by linarith [hα.2])).exists with ⟨r, hr⟩
  exact ⟨r, by rw [Set.mem_ofPred_eq, measure_ge_eq_one_sub_uncertaintyDist hξ hreg r]; linarith⟩

/-- Boundedness above of `{r | α ≤ M {γ | r ≤ ξ γ}}` for regular `ξ` and `α ∈ (0, 1)`. -/
theorem bddAbove_optimisticSet (hξ : Measurable ξ) (hreg : IsRegularUD (uncertaintyDist M ξ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove {r : ℝ | α ≤ M {γ | r ≤ ξ γ}} := by
  rcases ((tendsto_order.mp hreg.tendsto_atTop).1 (1 - α) (by linarith [hα.1])).exists with ⟨b, hb⟩
  refine ⟨b, fun r hr ↦ ?_⟩
  rw [Set.mem_ofPred_eq, measure_ge_eq_one_sub_uncertaintyDist hξ hreg r] at hr
  by_contra! hbr
  linarith [monotone_uncertaintyDist (M := M) hξ hbr.le]

omit [MeasurableSpace Γ] [IsUncertainMeasure M] in
/-- Nonemptiness of `{r | α ≤ M {γ | ξ γ ≤ r}}` for regular `ξ` and `α ∈ (0, 1)`. -/
theorem nonempty_pessimisticSet (hreg : IsRegularUD (uncertaintyDist M ξ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {r : ℝ | α ≤ M {γ | ξ γ ≤ r}}.Nonempty := by
  simp_rw [← uncertaintyDist_apply]
  exact nonempty_setOf_le_regularUD hreg hα

/-- Boundedness below of `{r | α ≤ M {γ | ξ γ ≤ r}}` for regular `ξ` and `α ∈ (0, 1)`. -/
theorem bddBelow_pessimisticSet (hξ : Measurable ξ) (hreg : IsRegularUD (uncertaintyDist M ξ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {r : ℝ | α ≤ M {γ | ξ γ ≤ r}} := by
  simp_rw [← uncertaintyDist_apply]
  exact bddBelow_setOf_le_regularUD hreg (uncertaintyDist_mem_Icc hξ) hα

/-- Representation of `optimisticVal` via `1 - uncertaintyDist M ξ` for regular `ξ`. -/
theorem optimisticVal_eq_sSup_one_sub (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) (α : ℝ) :
    optimisticVal M ξ α = sSup {r : ℝ | α ≤ 1 - uncertaintyDist M ξ r} := by
  simp_rw [optimisticVal_apply, measure_ge_eq_one_sub_uncertaintyDist hξ hreg]

omit [MeasurableSpace Γ] [IsUncertainMeasure M] in
/-- Representation of `pessimisticVal` via `uncertaintyDist M ξ`. -/
theorem pessimisticVal_eq_sInf (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) :
    pessimisticVal M ξ α = sInf {r : ℝ | α ≤ uncertaintyDist M ξ r} := by
  simp_rw [pessimisticVal_apply, uncertaintyDist_apply]

/-- Representation of `expectedVal` in terms of `uncertaintyDist M ξ` for regular `ξ`. -/
theorem expectedVal_eq_integral_uncertaintyDist (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) :
    expectedVal M ξ =
      (∫ r in Set.Ici (0 : ℝ), (1 - uncertaintyDist M ξ r)) -
        (∫ r in Set.Iic (0 : ℝ), uncertaintyDist M ξ r) := by
  simp_rw [expectedVal_apply, measure_ge_eq_one_sub_uncertaintyDist hξ hreg, uncertaintyDist_apply]

/-- For regular `ξ` and `α ∈ (0, 1)`, `optimisticVal M ξ α = invUD (uncertaintyDist M ξ) (1 - α)`.
-/
theorem optimisticVal_eq_invUD_one_sub (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M ξ α = invUD (uncertaintyDist M ξ) (1 - α) := by
  have h1 : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hset : {r : ℝ | α ≤ 1 - uncertaintyDist M ξ r} =
      Set.Iic (invUD (uncertaintyDist M ξ) (1 - α)) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic,
      hreg.le_invUD_iff (uncertaintyDist_mem_Icc hξ) h1]
    constructor <;> intro h <;> linarith
  rw [optimisticVal_eq_sSup_one_sub hξ hreg, hset, csSup_Iic]

omit [MeasurableSpace Γ] [IsUncertainMeasure M] in
/-- Identity `pessimisticVal M ξ α = invUD (uncertaintyDist M ξ) α`. -/
theorem pessimisticVal_eq_invUD (M : Set Γ → ℝ) (ξ : Γ → ℝ) (α : ℝ) :
    pessimisticVal M ξ α = invUD (uncertaintyDist M ξ) α := by
  rw [pessimisticVal_eq_sInf, invUD_apply]

/-- Duality between optimistic and pessimistic critical values:
`optimisticVal M ξ α = pessimisticVal M ξ (1 - α)` for regular `ξ` and `α ∈ (0, 1)`. -/
theorem optimisticVal_eq_pessimisticVal_one_sub (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M ξ α = pessimisticVal M ξ (1 - α) := by
  rw [optimisticVal_eq_invUD_one_sub hξ hreg hα, pessimisticVal_eq_invUD]

private lemma pos_part_integral_invUD {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (hint : MeasureTheory.IntegrableOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    (∫ r in Set.Ici (0 : ℝ), (1 - Φ r)) =
      ∫ γ in Set.Ioo (0 : ℝ) 1, max (invUD Φ γ) 0 := by
  let μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  let ν := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦ if Φ p.2 ≤ p.1 then 1 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (hΦ.continuous.measurable.comp measurable_snd) measurable_fst
  have hslice_γ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ r, F (γ, r) ∂ν) = max (invUD Φ γ) 0 := by
    intro γ hγ
    have hset : (fun r : ℝ ↦ F (γ, r)) = (Set.Iic (invUD Φ γ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [F]; simp only [Set.indicator_apply, Set.mem_Iic]
      by_cases h : r ≤ invUD Φ γ
      · have h' : Φ r ≤ γ := (hΦ.le_invUD_iff hIcc hγ).mp h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ Φ r ≤ γ := fun hy ↦ h ((hΦ.le_invUD_iff hIcc hγ).mpr hy)
        simp only [h, h', ↓reduceIte]
    rw [hset, MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Iic,
      Set.Iic_inter_Ici, Real.volume_real_Icc, sub_zero]
  have hnorm_γ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ r, ‖F (γ, r)‖ ∂ν) = max (invUD Φ γ) 0 := by
    intro γ hγ
    have heq : (fun r ↦ ‖F (γ, r)‖) = fun r ↦ F (γ, r) := by
      ext r; dsimp [F]; split_ifs <;> simp
    rw [heq, hslice_γ γ hγ]
  have hF_int : MeasureTheory.Integrable F (μ.prod ν) := by
    refine (MeasureTheory.integrable_prod_iff hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      have hset : (fun r : ℝ ↦ F (γ, r)) = (Set.Iic (invUD Φ γ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r; dsimp [F]; simp only [Set.indicator_apply, Set.mem_Iic]
        by_cases h : r ≤ invUD Φ γ
        · have h' : Φ r ≤ γ := (hΦ.le_invUD_iff hIcc hγ).mp h
          simp only [h, h', ↓reduceIte]
        · have h' : ¬ Φ r ≤ γ := fun hy ↦ h ((hΦ.le_invUD_iff hIcc hγ).mpr hy)
          simp only [h, h', ↓reduceIte]
      rw [hset, MeasureTheory.integrable_indicator_iff measurableSet_Iic]
      refine MeasureTheory.integrableOn_const ?_
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    · have hint_max : MeasureTheory.Integrable (fun γ ↦ max (invUD Φ γ) 0) μ :=
        hint.integrable.sup (MeasureTheory.integrable_zero _ _ _)
      refine hint_max.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      exact (hnorm_γ γ hγ).symm
  have hslice_r : ∀ r : ℝ, (∫ γ, F (γ, r) ∂μ) = 1 - Φ r := by
    intro r
    have hset : (fun γ : ℝ ↦ F (γ, r)) = (Set.Ici (Φ r)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext γ; dsimp [F]; rw [Set.indicator_apply]; rfl
    rw [hset, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ici]
    by_cases h0 : Φ r = 0
    · have hinter : Set.Ici (Φ r) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext γ; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, h0]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, h1, h2⟩⟩
      rw [hinter, Real.volume_real_Ioo, h0]; norm_num
    · have hpos : 0 < Φ r := lt_of_le_of_ne (hIcc r).1 (Ne.symm h0)
      have hinter : Set.Ici (Φ r) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (Φ r) 1 := by
        ext γ; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le hpos h1, h2⟩⟩
      rw [hinter, Real.volume_real_Ico, max_eq_left (by linarith [(hIcc r).2])]
  change (∫ r, 1 - Φ r ∂ν) = ∫ γ in Set.Ioo (0 : ℝ) 1, max (invUD Φ γ) 0
  calc (∫ r, (1 - Φ r) ∂ν)
    _ = ∫ r, (∫ γ, F (γ, r) ∂μ) ∂ν := by simp_rw [hslice_r]
    _ = ∫ γ, (∫ r, F (γ, r) ∂ν) ∂μ := (MeasureTheory.integral_integral_swap hF_int).symm
    _ = ∫ γ in Set.Ioo (0 : ℝ) 1, max (invUD Φ γ) 0 :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hslice_γ

private lemma neg_part_integral_invUD {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (hint : MeasureTheory.IntegrableOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    (∫ r in Set.Iic (0 : ℝ), Φ r) =
      ∫ γ in Set.Ioo (0 : ℝ) 1, max (-invUD Φ γ) 0 := by
  let μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  let ν := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ Φ p.2 then 1 else 0
  have hG_meas : Measurable G := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_fst (hΦ.continuous.measurable.comp measurable_snd)
  have hslice_γ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ r, G (γ, r) ∂ν) = max (-invUD Φ γ) 0 := by
    intro γ hγ
    have hset : (fun r : ℝ ↦ G (γ, r)) = (Set.Ici (invUD Φ γ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [G]; simp only [Set.indicator_apply, Set.mem_Ici]
      by_cases h : invUD Φ γ ≤ r
      · have h' : γ ≤ Φ r := (hΦ.invUD_le_iff hIcc hγ).mp h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ γ ≤ Φ r := fun hy ↦ h ((hΦ.invUD_le_iff hIcc hγ).mpr hy)
        simp only [h, h', ↓reduceIte]
    rw [hset, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ici,
      Set.Ici_inter_Iic, Real.volume_real_Icc, zero_sub]
  have hnorm_γ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ r, ‖G (γ, r)‖ ∂ν) = max (-invUD Φ γ) 0 := by
    intro γ hγ
    have heq : (fun r ↦ ‖G (γ, r)‖) = fun r ↦ G (γ, r) := by
      ext r; dsimp [G]; split_ifs <;> simp
    rw [heq, hslice_γ γ hγ]
  have hG_int : MeasureTheory.Integrable G (μ.prod ν) := by
    refine (MeasureTheory.integrable_prod_iff hG_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      have hset : (fun r : ℝ ↦ G (γ, r)) = (Set.Ici (invUD Φ γ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r; dsimp [G]; simp only [Set.indicator_apply, Set.mem_Ici]
        by_cases h : invUD Φ γ ≤ r
        · have h' : γ ≤ Φ r := (hΦ.invUD_le_iff hIcc hγ).mp h
          simp only [h, h', ↓reduceIte]
        · have h' : ¬ γ ≤ Φ r := fun hy ↦ h ((hΦ.invUD_le_iff hIcc hγ).mpr hy)
          simp only [h, h', ↓reduceIte]
      rw [hset, MeasureTheory.integrable_indicator_iff measurableSet_Ici]
      refine MeasureTheory.integrableOn_const ?_
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ici, Set.Ici_inter_Iic,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    · have hint_max : MeasureTheory.Integrable (fun γ ↦ max (-invUD Φ γ) 0) μ :=
        hint.integrable.neg.sup (MeasureTheory.integrable_zero _ _ _)
      refine hint_max.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      exact (hnorm_γ γ hγ).symm
  have hslice_r : ∀ r : ℝ, (∫ γ, G (γ, r) ∂μ) = Φ r := by
    intro r
    have hset : (fun γ : ℝ ↦ G (γ, r)) = (Set.Iic (Φ r)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext γ; dsimp [G]; rw [Set.indicator_apply]; rfl
    rw [hset, MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Iic]
    by_cases h1 : Φ r = 1
    · have hinter : Set.Iic (Φ r) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext γ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, h1]
        exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨hb.le, ha, hb⟩⟩
      rw [hinter, Real.volume_real_Ioo, h1]; norm_num
    · have hlt1 : Φ r < 1 := lt_of_le_of_ne (hIcc r).2 h1
      have hinter : Set.Iic (Φ r) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (Φ r) := by
        ext γ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨hb, ha⟩, fun ⟨hb, ha⟩ ↦ ⟨ha, hb, lt_of_le_of_lt ha hlt1⟩⟩
      rw [hinter, Real.volume_real_Ioc, sub_zero, max_eq_left (hIcc r).1]
  change (∫ r, Φ r ∂ν) = ∫ γ in Set.Ioo (0 : ℝ) 1, max (-invUD Φ γ) 0
  calc (∫ r, Φ r ∂ν)
    _ = ∫ r, (∫ γ, G (γ, r) ∂μ) ∂ν := by simp_rw [hslice_r]
    _ = ∫ γ, (∫ r, G (γ, r) ∂ν) ∂μ := (MeasureTheory.integral_integral_swap hG_int).symm
    _ = ∫ γ in Set.Ioo (0 : ℝ) 1, max (-invUD Φ γ) 0 :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hslice_γ

/-- Quantile-integral representation of `expectedVal` over `Set.Ioo 0 1` for a regular uncertain
variable whose quantile inverse is integrable on `(0, 1)`. -/
theorem expectedVal_eq_integral_invUD (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ))
    (hint : MeasureTheory.IntegrableOn (invUD (uncertaintyDist M ξ)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume) :
    expectedVal M ξ = ∫ γ in Set.Ioo (0 : ℝ) 1, invUD (uncertaintyDist M ξ) γ := by
  have hIcc := uncertaintyDist_mem_Icc (M := M) hξ
  rw [expectedVal_eq_integral_uncertaintyDist hξ hreg,
    pos_part_integral_invUD hreg hIcc hint, neg_part_integral_invUD hreg hIcc hint]
  have hint1 : MeasureTheory.IntegrableOn (fun γ ↦ max (invUD (uncertaintyDist M ξ) γ) 0)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    hint.integrable.sup (MeasureTheory.integrable_zero _ _ _)
  have hint2 : MeasureTheory.IntegrableOn (fun γ ↦ max (-invUD (uncertaintyDist M ξ) γ) 0)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    hint.integrable.neg.sup (MeasureTheory.integrable_zero _ _ _)
  rw [← MeasureTheory.integral_sub hint1 hint2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rcases le_total 0 (invUD (uncertaintyDist M ξ) γ) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h0, max_eq_left (by linarith)]; ring

/-- Interval-integral form `expectedVal M ξ = ∫ γ in (0 : ℝ)..1, invUD (uncertaintyDist M ξ) γ`
for a regular uncertain variable with integrable quantile inverse. -/
theorem expectedVal_eq_intervalIntegral_invUD (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ))
    (hint : MeasureTheory.IntegrableOn (invUD (uncertaintyDist M ξ)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume) :
    expectedVal M ξ = ∫ γ in (0 : ℝ)..1, invUD (uncertaintyDist M ξ) γ := by
  rw [expectedVal_eq_integral_invUD hξ hreg hint, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- If `uncertaintyDist M ξ` vanishes on `(-∞, a]` and equals `1` on `[d, ∞)`, then
`invUD (uncertaintyDist M ξ)` maps `(0, 1)` into `[a, d]` and is integrable on `(0, 1)`. -/
theorem integrableOn_invUD_of_support_Icc (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) {a d : ℝ}
    (ha : ∀ x ≤ a, uncertaintyDist M ξ x = 0) (hd : ∀ x ≥ d, uncertaintyDist M ξ x = 1) :
    (∀ γ ∈ Set.Ioo (0 : ℝ) 1, invUD (uncertaintyDist M ξ) γ ∈ Set.Icc a d) ∧
      MeasureTheory.IntegrableOn (invUD (uncertaintyDist M ξ)) (Set.Ioo (0 : ℝ) 1)
        MeasureTheory.volume := by
  have hIcc := uncertaintyDist_mem_Icc (M := M) hξ
  have hmaps : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, invUD (uncertaintyDist M ξ) γ ∈ Set.Icc a d := by
    intro γ hγ
    refine ⟨?_, ?_⟩
    · rw [hreg.le_invUD_iff hIcc hγ, ha a le_rfl]; exact hγ.1.le
    · rw [hreg.invUD_le_iff hIcc hγ, hd d le_rfl]; exact hγ.2.le
  refine ⟨hmaps, ?_⟩
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ((hreg.continuousOn_invUD hIcc).aestronglyMeasurable measurableSet_Ioo) (max |a| |d|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
  rcases hmaps γ hγ with ⟨h1, h2⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |d|],
    by linarith [le_abs_self d, le_max_right |a| |d|]⟩

/-- Compact-support tail-integral formula `expectedVal M ξ = a + ∫ r in a..d, (1 - Φ r)` (and its
quantile-integral counterpart) when `Φ = uncertaintyDist M ξ` vanishes below `a` and equals `1`
above `d`. -/
theorem expectedVal_eq_add_intervalIntegral_of_support_Icc (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) {a d : ℝ}
    (ha : ∀ x ≤ a, uncertaintyDist M ξ x = 0) (hd : ∀ x ≥ d, uncertaintyDist M ξ x = 1) :
    expectedVal M ξ = a + ∫ r in a..d, (1 - uncertaintyDist M ξ r) ∧
      expectedVal M ξ = ∫ γ in (0 : ℝ)..1, invUD (uncertaintyDist M ξ) γ := by
  let Φ := uncertaintyDist M ξ
  have hhint := (integrableOn_invUD_of_support_Icc hξ hreg ha hd).2
  refine ⟨?_, expectedVal_eq_intervalIntegral_invUD hξ hreg hhint⟩
  have h1_cont : Continuous (fun r ↦ 1 - Φ r) := continuous_const.sub hreg.continuous
  have h0_cont : Continuous Φ := hreg.continuous
  have hpos_int : (∫ r in Set.Ici (0 : ℝ), (1 - Φ r)) =
      ∫ r in (0 : ℝ)..max d 0, (1 - Φ r) := by
    rw [intervalIntegral.integral_of_le (le_max_right d 0),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        (Set.Icc_subset_Ici_self)]
    rintro r ⟨hr0, hr_not⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hr_not
    rcases hr_not with hrlt0 | hrd
    · exact absurd hr0 (not_le_of_gt hrlt0)
    · have hdr : d ≤ r := (le_max_left d 0).trans hrd.le
      change 1 - uncertaintyDist M ξ r = 0
      rw [hd r hdr, sub_self]
  have hneg_int : (∫ r in Set.Iic (0 : ℝ), Φ r) =
      ∫ r in min a 0..(0 : ℝ), Φ r := by
    rw [intervalIntegral.integral_of_le (min_le_right a 0),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
        (Set.Icc_subset_Iic_self)]
    rintro r ⟨hr0, hr_not⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hr_not
    rcases hr_not with hra | hrgt0
    · exact ha r (hra.le.trans (min_le_left a 0))
    · exact absurd hr0 (not_le_of_gt hrgt0)
  rw [expectedVal_eq_integral_uncertaintyDist hξ hreg]
  change (∫ r in Set.Ici (0 : ℝ), (1 - Φ r)) - (∫ r in Set.Iic (0 : ℝ), Φ r) =
    a + ∫ r in a..d, (1 - Φ r)
  rw [hpos_int, hneg_int]
  have h_pos_split : (∫ r in (0 : ℝ)..max d 0, (1 - Φ r)) =
      (∫ r in (0 : ℝ)..a, (1 - Φ r)) + (∫ r in a..d, (1 - Φ r)) +
        (∫ r in d..max d 0, (1 - Φ r)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (h1_cont.intervalIntegrable _ _)
      (h1_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (h1_cont.intervalIntegrable _ _)
      (h1_cont.intervalIntegrable _ _)]
  have h_d_zero : (∫ r in d..max d 0, (1 - Φ r)) = 0 := by
    rcases le_total 0 d with hd0 | hd0
    · rw [max_eq_left hd0, intervalIntegral.integral_same]
    · rw [max_eq_right hd0]
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hd0] at hr
      change 1 - uncertaintyDist M ξ r = 0
      rw [hd r hr.1, sub_self]
  have h_min_zero : (∫ r in min a 0..a, Φ r) = 0 := by
    rcases le_total a 0 with ha0 | ha0
    · rw [min_eq_left ha0, intervalIntegral.integral_same]
    · rw [min_eq_right ha0]
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le ha0] at hr
      exact ha r hr.2
  have h_neg_split : (∫ r in min a 0..(0 : ℝ), Φ r) = ∫ r in a..(0 : ℝ), Φ r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h0_cont.intervalIntegrable _ _)
      (h0_cont.intervalIntegrable _ _), h_min_zero, zero_add]
  have h_combine : (∫ r in (0 : ℝ)..a, (1 - Φ r)) - (∫ r in a..(0 : ℝ), Φ r) = a := by
    rw [intervalIntegral.integral_symm (0 : ℝ) a, sub_neg_eq_add,
      ← intervalIntegral.integral_add (h1_cont.intervalIntegrable _ _)
        (h0_cont.intervalIntegrable _ _)]
    simp
  rw [h_pos_split, h_d_zero, add_zero, h_neg_split]
  linarith [h_combine]

end CriticalValuesRegular

private lemma measure_const_event {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    [IsUncertainMeasure M] (P : Prop) [Decidable P] :
    M (Set.ofPred fun _ : Γ ↦ P) = if P then 1 else 0 := by
  by_cases hP : P
  · have heq : (Set.ofPred fun _ : Γ ↦ P) = Set.univ := Set.eq_univ_of_forall fun _ ↦ hP
    rw [heq, IsUncertainMeasure.univ_eq_one (M := M), ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
  · have heq : (Set.ofPred fun _ : Γ ↦ P) = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hP
    rw [heq, IsUncertainMeasure.empty_eq_zero (M := M), ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]

section CriticalValuesConst

variable {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M]

/-- The `α`-optimistic critical value of a constant uncertain variable `fun _ ↦ c₀` equals `c₀`
for every `α ∈ (0, 1)`. -/
theorem optimisticVal_const {c₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M (fun _ ↦ c₀) α = c₀ := by
  classical
  have hset : {r : ℝ | α ≤ M (Set.ofPred fun _ : Γ ↦ r ≤ c₀)} = Set.Iic c₀ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, measure_const_event M]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hα.2.le⟩
    · exact ⟨fun hle ↦ absurd (hα.1.trans_le hle) (not_lt_of_ge le_rfl), fun hle ↦ absurd hle h⟩
  rw [optimisticVal_apply, hset, csSup_Iic]

/-- The `α`-pessimistic critical value of a constant uncertain variable `fun _ ↦ c₀` equals `c₀`
for every `α ∈ (0, 1)`. -/
theorem pessimisticVal_const {c₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pessimisticVal M (fun _ ↦ c₀) α = c₀ := by
  classical
  have hset : {r : ℝ | α ≤ M (Set.ofPred fun _ : Γ ↦ c₀ ≤ r)} = Set.Ici c₀ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, measure_const_event M]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hα.2.le⟩
    · exact ⟨fun hle ↦ absurd (hα.1.trans_le hle) (not_lt_of_ge le_rfl), fun hle ↦ absurd hle h⟩
  rw [pessimisticVal_apply, hset, csInf_Ici]

/-- The expected value of a constant uncertain variable `fun _ ↦ c₀` equals `c₀`. -/
theorem expectedVal_const (c₀ : ℝ) : expectedVal M (fun _ ↦ c₀) = c₀ := by
  classical
  have hpos : (fun r : ℝ ↦ M (Set.ofPred fun _ : Γ ↦ r ≤ c₀)) =
      (Set.Iic c₀).indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; rw [measure_const_event M, Set.indicator_apply]; rfl
  have hneg : (fun r : ℝ ↦ M (Set.ofPred fun _ : Γ ↦ c₀ ≤ r)) =
      (Set.Ici c₀).indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; rw [measure_const_event M, Set.indicator_apply]; rfl
  rw [expectedVal_apply, hpos, hneg,
    MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Iic,
    Set.Iic_inter_Ici, Real.volume_real_Icc, sub_zero,
    MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ici,
    Set.Ici_inter_Iic, Real.volume_real_Icc, zero_sub]
  rcases le_total 0 c₀ with hc₀ | hc₀
  · rw [max_eq_left hc₀, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hc₀, max_eq_left (by linarith)]; ring

end CriticalValuesConst

/-! ### 3. Generalized Uncertain Measure, Two-Fold Distributions, and Product Realization -/

/-- Yang and Liu's axioms for a generalized uncertain measure `M : Set Γ → ℝ` on a measurable space
`Γ`: nonnegativity on measurable events, `M ∅ = 0` and `M Set.univ = 1`, and sub-duality
`M A + M Aᶜ ≤ 1` on measurable events. -/
class IsGeneralizedUncertainMeasure {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ) : Prop where
  /-- Every measurable event has nonnegative generalized uncertain measure. -/
  nonneg : ∀ A, MeasurableSet A → 0 ≤ M A
  /-- The empty event has generalized uncertain measure `0`. -/
  empty_eq_zero : M ∅ = 0
  /-- The whole sample space has generalized uncertain measure `1`. -/
  univ_eq_one : M Set.univ = 1
  /-- Complementary measurable events have generalized uncertain measures summing to at most `1`. -/
  add_compl_le_one : ∀ A, MeasurableSet A → M A + M Aᶜ ≤ 1

@[simp, grind =]
theorem isGeneralizedUncertainMeasure_iff {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} :
    IsGeneralizedUncertainMeasure M ↔
      (∀ A, MeasurableSet A → 0 ≤ M A) ∧ M ∅ = 0 ∧ M Set.univ = 1 ∧
      (∀ A, MeasurableSet A → M A + M Aᶜ ≤ 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.empty_eq_zero, h.univ_eq_one, h.add_compl_le_one⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every measurable event has generalized uncertain measure at most `1`. -/
theorem IsGeneralizedUncertainMeasure.le_one {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsGeneralizedUncertainMeasure M] {A : Set Γ} (hA : MeasurableSet A) : M A ≤ 1 := by
  linarith [IsGeneralizedUncertainMeasure.add_compl_le_one (M := M) A hA,
    IsGeneralizedUncertainMeasure.nonneg (M := M) Aᶜ hA.compl]

/-- Every measurable event has generalized uncertain measure in `[0, 1]`. -/
theorem IsGeneralizedUncertainMeasure.mem_Icc {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsGeneralizedUncertainMeasure M] {A : Set Γ} (hA : MeasurableSet A) :
    M A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨IsGeneralizedUncertainMeasure.nonneg A hA, IsGeneralizedUncertainMeasure.le_one hA⟩

/-- Any space carrying a generalized uncertain measure is nonempty. -/
theorem IsGeneralizedUncertainMeasure.nonempty {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    [IsGeneralizedUncertainMeasure M] : Nonempty Γ := by
  by_contra! h
  have h1 : M Set.univ = 1 := IsGeneralizedUncertainMeasure.univ_eq_one (M := M)
  rw [Set.univ_eq_empty_iff.mpr h, IsGeneralizedUncertainMeasure.empty_eq_zero (M := M)] at h1
  norm_num at h1

/-- Every uncertain measure is a generalized uncertain measure. -/
instance instIsGeneralizedUncertainMeasureOfUncertain {Γ : Type*} [MeasurableSpace Γ]
    (M : Set Γ → ℝ) [IsUncertainMeasure M] : IsGeneralizedUncertainMeasure M where
  nonneg := IsUncertainMeasure.nonneg
  empty_eq_zero := IsUncertainMeasure.empty_eq_zero
  univ_eq_one := IsUncertainMeasure.univ_eq_one
  add_compl_le_one A hA := (IsUncertainMeasure.add_compl A hA).le

/-- Strict witness on `Bool` showing that `IsGeneralizedUncertainMeasure` is strictly weaker than
`IsUncertainMeasure`: `M ∅ = 0`, `M Set.univ = 1`, and `M A = 1 / 3` on proper nonempty subsets
satisfies `M A + M Aᶜ ≤ 1` strictly while `M {true} + M {true}ᶜ = 2 / 3 ≠ 1`. -/
theorem exists_strict_generalizedUncertainMeasure :
    ∃ M : Set Bool → ℝ, IsGeneralizedUncertainMeasure M ∧ ¬ IsUncertainMeasure M := by
  classical
  let M : Set Bool → ℝ := fun A ↦ if A = ∅ then 0 else if A = Set.univ then 1 else 1 / 3
  have huniv : (Set.univ : Set Bool) ≠ ∅ := Set.univ_nonempty.ne_empty
  refine ⟨M, ⟨?_, by simp [M], ?_, ?_⟩, ?_⟩
  · intro A _; dsimp [M]; split_ifs <;> norm_num
  · dsimp [M]; split_ifs <;> first | contradiction | rfl
  · intro A _
    by_cases h0 : A = ∅
    · subst h0; rw [Set.compl_empty]; dsimp [M]; split_ifs <;> first | contradiction | norm_num
    by_cases h1 : A = Set.univ
    · subst h1; rw [Set.compl_univ]; dsimp [M]; split_ifs <;> first | contradiction | norm_num
    have hc0 : Aᶜ ≠ ∅ := fun hc ↦ h1 (Set.compl_empty_iff.mp hc)
    have hc1 : Aᶜ ≠ Set.univ := fun hc ↦ h0 (Set.compl_univ_iff.mp hc)
    dsimp [M]; split_ifs; norm_num
  · intro hunc
    have h := IsUncertainMeasure.add_compl (M := M) {true} (MeasurableSet.singleton true)
    have ht0 : ({true} : Set Bool) ≠ ∅ := Set.singleton_ne_empty true
    have ht1 : ({true} : Set Bool) ≠ Set.univ := fun hu ↦ by
      have : false ∈ ({true} : Set Bool) := hu.symm ▸ Set.mem_univ false; simp at this
    have htc0 : ({true}ᶜ : Set Bool) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨false, by simp⟩
    have htc1 : ({true}ᶜ : Set Bool) ≠ Set.univ := fun hu ↦ by
      have : true ∈ ({true}ᶜ : Set Bool) := hu.symm ▸ Set.mem_univ true; simp at this
    dsimp [M] at h; split_ifs at h <;> first | contradiction | norm_num at h

/-- Two-fold uncertainty distribution `Φ̃_ξ̃(x, y) = Msec {ω | Φtilde x ω ≤ y}` associated with a
secondary set function `Msec : Set Ω → ℝ` and random primary distribution values
`Φtilde : ℝ → Ω → ℝ`. -/
def twoFoldUD {Ω : Type*} (Msec : Set Ω → ℝ) (Φtilde : ℝ → Ω → ℝ) (x y : ℝ) : ℝ :=
  uncertaintyDist Msec (Φtilde x) y

theorem twoFoldUD_def {Ω : Type*} (Msec : Set Ω → ℝ) (Φtilde : ℝ → Ω → ℝ) :
    twoFoldUD Msec Φtilde = fun x y ↦ uncertaintyDist Msec (Φtilde x) y := by rfl

@[simp, grind =]
theorem twoFoldUD_apply {Ω : Type*} (Msec : Set Ω → ℝ) (Φtilde : ℝ → Ω → ℝ) (x y : ℝ) :
    twoFoldUD Msec Φtilde x y = uncertaintyDist Msec (Φtilde x) y := by rfl

/-- Open-value support `S_x = {y ∈ [0, 1] | 0 < Φ₂(x, y) < 1}` of a two-fold uncertainty
distribution `Φ₂ : ℝ → ℝ → ℝ` at `x : ℝ`. -/
def twoFoldSupport (Φ₂ : ℝ → ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y ∈ Set.Icc (0 : ℝ) 1 | 0 < Φ₂ x y ∧ Φ₂ x y < 1}

theorem twoFoldSupport_def (Φ₂ : ℝ → ℝ → ℝ) :
    twoFoldSupport Φ₂ = fun x ↦ {y ∈ Set.Icc (0 : ℝ) 1 | 0 < Φ₂ x y ∧ Φ₂ x y < 1} := by rfl

@[simp, grind =]
theorem mem_twoFoldSupport_iff {Φ₂ : ℝ → ℝ → ℝ} {x y : ℝ} :
    y ∈ twoFoldSupport Φ₂ x ↔ y ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < Φ₂ x y ∧ Φ₂ x y < 1 := by rfl

/-- Liu's independence predicate for a family of uncertain variables `ξ : ι → Γ → ℝ`:
for all Borel sets `B i ⊆ ℝ`, `M (⋂ i, ξ i ⁻¹' B i) = ⨅ i, M (ξ i ⁻¹' B i)`. -/
def IsUncertainIndependent {ι Γ : Type*} (M : Set Γ → ℝ)
    (ξ : ι → Γ → ℝ) : Prop :=
  ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
    M (⋂ i, {γ | ξ i γ ∈ B i}) = ⨅ i, M {γ | ξ i γ ∈ B i}

theorem isUncertainIndependent_def {ι Γ : Type*} (M : Set Γ → ℝ)
    (ξ : ι → Γ → ℝ) :
    IsUncertainIndependent M ξ =
      (∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
        M (⋂ i, {γ | ξ i γ ∈ B i}) = ⨅ i, M {γ | ξ i γ ∈ B i}) := by rfl

@[simp, grind =]
theorem isUncertainIndependent_iff {ι Γ : Type*} {M : Set Γ → ℝ}
    {ξ : ι → Γ → ℝ} :
    IsUncertainIndependent M ξ ↔
      ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
        M (⋂ i, {γ | ξ i γ ∈ B i}) = ⨅ i, M {γ | ξ i γ ∈ B i} := by rfl

section ProductUncertainMeasure

private lemma pi_eq_inj_of_nonempty {ι : Type*} {Γ : ι → Type*} {B C : (i : ι) → Set (Γ i)}
    (hne : (Set.univ.pi B).Nonempty) (hBC : Set.univ.pi B = Set.univ.pi C) : B = C := by
  classical
  rcases hne with ⟨g₀, hg₀⟩
  have hg₀C : g₀ ∈ Set.univ.pi C := hBC ▸ hg₀
  funext i; ext x
  let gx : (j : ι) → Γ j := Function.update g₀ i x
  have hmB : gx ∈ Set.univ.pi B ↔ x ∈ B i := by
    simp only [Set.mem_univ_pi, gx]
    refine ⟨fun h ↦ by simpa using h i, fun hx j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · simp [Function.update_of_ne hji, hg₀ j trivial]
  have hmC : gx ∈ Set.univ.pi C ↔ x ∈ C i := by
    simp only [Set.mem_univ_pi, gx]
    refine ⟨fun h ↦ by simpa using h i, fun hx j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · simp [Function.update_of_ne hji, hg₀C j trivial]
  rw [← hmB, hBC, hmC]

/-- Auxiliary rectangle-and-complement cost function used to generate the outer measure underlying
`productUncertainMeasure`. -/
noncomputable def rectDualCost {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) (S : Set ((i : ι) → Γ i)) :
    ℝ≥0∞ := by
  classical
  exact if S = ∅ then 0
    else if S = Set.univ then 1
    else min 1 <| min
      (if h₁ : ∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ S = Set.univ.pi B then
        ⨅ i, ENNReal.ofReal (M i (h₁.choose i))
      else 1)
      (if h₂ : ∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ S = (Set.univ.pi B)ᶜ then
        ⨆ i, ENNReal.ofReal (M i (h₂.choose i)ᶜ)
      else 1)

/-- The rectangle-and-complement cost of the empty set is `0`. -/
theorem rectDualCost_empty {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) :
    rectDualCost M ∅ = 0 := by simp [rectDualCost]

private lemma rectDualCost_le_one {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) (S : Set ((i : ι) → Γ i)) :
    rectDualCost M S ≤ 1 := by
  classical
  dsimp [rectDualCost]
  by_cases h0 : S = ∅
  · simp [h0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    by_cases h1 : S = Set.univ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      exact min_le_left _ _

private lemma rectDualCost_pi_le {ι : Type*} [Nonempty ι] {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (B : (i : ι) → Set (Γ i)) (hB : ∀ i, MeasurableSet (B i)) :
    rectDualCost M (Set.univ.pi B) ≤ ⨅ i, ENNReal.ofReal (M i (B i)) := by
  classical
  dsimp [rectDualCost]
  by_cases h0 : Set.univ.pi B = ∅
  · simp [h0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    by_cases h1 : Set.univ.pi B = Set.univ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      have hall : ∀ i, B i = Set.univ := fun i ↦ Set.eq_univ_of_forall fun x ↦ by
        rcases Set.nonempty_iff_ne_empty.mpr h0 with ⟨g₀, _⟩
        have hmem : Function.update g₀ i x ∈ Set.univ.pi B := h1 ▸ Set.mem_univ _
        simpa using hmem i trivial
      simp [hall, IsUncertainMeasure.univ_eq_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      have hex : ∃ C : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (C i)) ∧
          Set.univ.pi B = Set.univ.pi C := ⟨B, hB, rfl⟩
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      split_ifs
      rw [← pi_eq_inj_of_nonempty (Set.nonempty_iff_ne_empty.mpr h0) hex.choose_spec.2]

private lemma rectDualCost_compl_pi_le {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (B : (i : ι) → Set (Γ i)) (hB : ∀ i, MeasurableSet (B i)) :
    rectDualCost M (Set.univ.pi B)ᶜ ≤ ⨆ i, ENNReal.ofReal (M i (B i)ᶜ) := by
  classical
  dsimp [rectDualCost]
  by_cases h0 : (Set.univ.pi B)ᶜ = ∅
  · simp [h0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    by_cases h1 : (Set.univ.pi B)ᶜ = Set.univ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      have hpi0 : Set.univ.pi B = ∅ := Set.compl_univ_iff.mp h1
      have hex_emp : ∃ i, B i = ∅ := by
        by_contra! hall
        choose g hg using hall
        exact Set.nonempty_iff_ne_empty.mp ⟨g, fun i _ ↦ hg i⟩ hpi0
      rcases hex_emp with ⟨i₀, hi₀⟩
      exact (show (1 : ℝ≥0∞) = ENNReal.ofReal (M i₀ (B i₀)ᶜ) by
        simp [hi₀, IsUncertainMeasure.univ_eq_one (M := M i₀)]) ▸ le_iSup
        (fun i ↦ ENNReal.ofReal (M i (B i)ᶜ)) i₀
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      have hpi_ne : (Set.univ.pi B).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hc ↦ h1 (hc ▸ Set.compl_empty)
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      split_ifs with h₂
      · rw [← pi_eq_inj_of_nonempty hpi_ne (compl_inj_iff.mp h₂.choose_spec.2)]
      · exact False.elim (h₂ ⟨B, hB, rfl⟩)

private lemma rectDualCost_cases_of_lt_one {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] {M : (i : ι) → Set (Γ i) → ℝ} [∀ i, IsUncertainMeasure (M i)]
    {S : Set ((i : ι) → Γ i)} (hlt : rectDualCost M S < 1) :
    S = ∅ ∨
      (∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ S = Set.univ.pi B ∧
        (⨅ i, ENNReal.ofReal (M i (B i))) = rectDualCost M S) ∨
      (∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ S = (Set.univ.pi B)ᶜ ∧
        (⨆ i, ENNReal.ofReal (M i (B i)ᶜ)) = rectDualCost M S) := by
  classical
  have : Nonempty ((i : ι) → Γ i) := ⟨fun i ↦ (IsUncertainMeasure.nonempty (M i)).some⟩
  by_cases h0 : S = ∅; · exact Or.inl h0
  have h1 : S ≠ Set.univ := fun hu ↦
    ((by simp [rectDualCost, hu] : rectDualCost M S = 1) ▸ hlt).false
  let v₁ := if h₁ : ∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ S = Set.univ.pi B then
      ⨅ i, ENNReal.ofReal (M i (h₁.choose i)) else 1
  let v₂ := if h₂ : ∃ B : (i : ι) → Set (Γ i),
        (∀ i, MeasurableSet (B i)) ∧ S = (Set.univ.pi B)ᶜ then
      ⨆ i, ENNReal.ofReal (M i (h₂.choose i)ᶜ) else 1
  have hdef : rectDualCost M S = min 1 (min v₁ v₂) := by
    dsimp [rectDualCost, v₁, v₂]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  have hmin_lt : min v₁ v₂ < 1 := by
    by_contra! hge
    have heq1 : rectDualCost M S = 1 := by rw [hdef]; exact min_eq_left hge
    exact (heq1 ▸ hlt).false
  have hcost_eq : rectDualCost M S = min v₁ v₂ := by rw [hdef]; exact min_eq_right hmin_lt.le
  rcases le_total v₁ v₂ with hv | hv
  · have hv₁_eq : rectDualCost M S = v₁ := hcost_eq.trans (min_eq_left hv)
    dsimp only [v₁] at hv₁_eq
    split_ifs at hv₁_eq with hex₁
    · exact Or.inr (Or.inl ⟨hex₁.choose, hex₁.choose_spec.1, hex₁.choose_spec.2, hv₁_eq.symm⟩)
    · exact False.elim (hlt.ne hv₁_eq)
  · have hv₂_eq : rectDualCost M S = v₂ := hcost_eq.trans (min_eq_right hv)
    dsimp only [v₂] at hv₂_eq
    split_ifs at hv₂_eq with hex₂
    · exact Or.inr (Or.inr ⟨hex₂.choose, hex₂.choose_spec.1, hex₂.choose_spec.2, hv₂_eq.symm⟩)
    · exact False.elim (hlt.ne hv₂_eq)

private lemma exists_coord_cover_of_pi_subset_iUnion {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → Type*} [∀ i, MeasurableSpace (Γ i)] {M : (i : ι) → Set (Γ i) → ℝ}
    [∀ i, IsUncertainMeasure (M i)] {E : (i : ι) → Set (Γ i)} {T : ℕ → Set ((i : ι) → Γ i)}
    (hcov : Set.univ.pi E ⊆ ⋃ n, T n) (hlt1 : (∑' n, rectDualCost M (T n)) < 1) :
    ∃ (i₁ : ι) (K : ℕ → Set (Γ i₁)),
      (∀ n, MeasurableSet (K n)) ∧ (E i₁ ⊆ ⋃ n, K n) ∧
      (∀ n, ENNReal.ofReal (M i₁ (K n)) ≤ rectDualCost M (T n)) := by
  classical
  have hn_lt : ∀ n, rectDualCost M (T n) < 1 := fun n ↦
    (le_tsum (fun k ↦ rectDualCost M (T k)) n).trans_lt hlt1
  let isPos : ℕ → Prop := fun n ↦
    ∃ B : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (B i)) ∧ T n = Set.univ.pi B ∧
      (⨅ i, ENNReal.ofReal (M i (B i))) = rectDualCost M (T n)
  let isNeg : ℕ → Prop := fun n ↦ ¬ isPos n ∧
    ∃ D : (i : ι) → Set (Γ i), (∀ i, MeasurableSet (D i)) ∧ T n = (Set.univ.pi D)ᶜ ∧
      (⨆ i, ENNReal.ofReal (M i (D i)ᶜ)) = rectDualCost M (T n)
  have htri : ∀ n, T n = ∅ ∨ isPos n ∨ isNeg n := fun n ↦ by
    rcases rectDualCost_cases_of_lt_one (hn_lt n) with h0 | hp | hn
    · exact Or.inl h0
    · exact Or.inr (Or.inl hp)
    · exact if hp : isPos n then Or.inr (Or.inl hp) else Or.inr (Or.inr ⟨hp, hn⟩)
  let jPos : (n : ℕ) → isPos n → ι := fun n hp ↦
    (exists_eq_ciInf_of_finite (f := fun i : ι ↦ ENNReal.ofReal (M i (hp.choose i)))).choose
  have hjPos : ∀ n (hp : isPos n),
      ENNReal.ofReal (M (jPos n hp) (hp.choose (jPos n hp))) = rectDualCost M (T n) := fun n hp ↦
    (exists_eq_ciInf_of_finite
      (f := fun i : ι ↦ ENNReal.ofReal (M i (hp.choose i)))).choose_spec.trans
      hp.choose_spec.2.2
  let Bsel : ℕ → (i : ι) → Set (Γ i) := fun n i ↦
    if hp : isPos n then (if jPos n hp = i then hp.choose i else ∅) else ∅
  let D : ℕ → (i : ι) → Set (Γ i) := fun n ↦ if hn : isNeg n then hn.2.choose else fun _ ↦ Set.univ
  let E' : (i : ι) → Set (Γ i) := fun i ↦ E i ∩ ⋂ n, D n i
  have hex_i : ∃ i₁, E' i₁ ⊆ ⋃ n, Bsel n i₁ := by
    by_contra hnot
    push Not at hnot
    simp_rw [Set.not_subset] at hnot
    choose x hxE' hxB using hnot
    rcases Set.mem_iUnion.mp (hcov (fun i _ ↦ (hxE' i).1)) with ⟨n, hxn⟩
    rcases htri n with h0 | hp | hn
    · rw [h0] at hxn; exact hxn
    · rw [hp.choose_spec.2.1] at hxn
      have hmem : x (jPos n hp) ∈ Bsel n (jPos n hp) := by
        dsimp [Bsel]; split_ifs with hj; exacts [hxn (jPos n hp) trivial, absurd rfl hj]
      exact hxB (jPos n hp) (Set.mem_iUnion.mpr ⟨n, hmem⟩)
    · have hgD : x ∈ Set.univ.pi (D n) := fun i _ ↦ Set.mem_iInter.mp (hxE' i).2 n
      dsimp [D] at hgD; split_ifs at hgD
      rw [← compl_compl (Set.univ.pi _), ← hn.2.choose_spec.2.1] at hgD
      exact hgD hxn
  rcases hex_i with ⟨i₁, hi₁⟩
  let K : ℕ → Set (Γ i₁) := fun n ↦
    if isPos n then Bsel n i₁ else if isNeg n then (D n i₁)ᶜ else ∅
  refine ⟨i₁, K, ?_, ?_, ?_⟩
  · intro n; dsimp [K, Bsel, D]; split_ifs with hp hj hn
    · exact hp.choose_spec.1 i₁
    · exact MeasurableSet.empty
    · exact (hn.2.choose_spec.1 i₁).compl
    · exact MeasurableSet.empty
  · intro x hxE
    by_cases hxD : ∀ n, x ∈ D n i₁
    · rcases Set.mem_iUnion.mp (hi₁ ⟨hxE, Set.mem_iInter.mpr hxD⟩) with ⟨n, hxn⟩
      have hp : isPos n := by
        by_contra hnp
        have hemp : Bsel n i₁ = ∅ := by dsimp [Bsel]; split_ifs; rfl
        rw [hemp] at hxn; exact hxn
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      dsimp [K]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]; exact hxn
    · push Not at hxD; rcases hxD with ⟨n, hxn⟩
      have hn : isNeg n := by
        dsimp [D] at hxn; split_ifs at hxn with hn; exacts [hn, False.elim (hxn trivial)]
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      dsimp [K]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.1), ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
      exact hxn
  · intro n; dsimp [K]; split_ifs with hp hn
    · dsimp [Bsel]; split_ifs with hj
      · subst hj; exact (hjPos n hp).le
      · simp [IsUncertainMeasure.empty_eq_zero (M := M i₁)]
    · dsimp [D]; split_ifs
      exact (le_iSup (fun i ↦ ENNReal.ofReal (M i (hn.2.choose i)ᶜ)) i₁).trans_eq
        hn.2.choose_spec.2.2
    · simp [IsUncertainMeasure.empty_eq_zero (M := M i₁)]

private lemma outerDual_pi_eq {ι : Type*} [Finite ι] [Nonempty ι] {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (A : (i : ι) → Set (Γ i)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M)
      (Set.univ.pi A) = ⨅ i, ENNReal.ofReal (M i (A i)) := by
  refine le_antisymm
    ((MeasureTheory.OuterMeasure.ofFunction_le _).trans (rectDualCost_pi_le M A hA))
    (le_iInf₂ fun T hcov ↦ ?_)
  by_cases hlt1 : (∑' n, rectDualCost M (T n)) < 1
  · rcases exists_coord_cover_of_pi_subset_iUnion hcov hlt1 with ⟨i₁, K, hKm, hEcov, hKcost⟩
    calc (⨅ i, ENNReal.ofReal (M i (A i)))
      _ ≤ ENNReal.ofReal (M i₁ (A i₁)) := iInf_le _ i₁
      _ ≤ ENNReal.ofReal (M i₁ (⋃ n, K n)) :=
          ENNReal.ofReal_le_ofReal (IsUncertainMeasure.mono (hA i₁) (.iUnion hKm) hEcov)
      _ ≤ ∑' n, ENNReal.ofReal (M i₁ (K n)) :=
          IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M i₁) K hKm
      _ ≤ ∑' n, rectDualCost M (T n) := tsum_le_tsum hKcost
  · rcases ‹Nonempty ι› with ⟨i₀⟩
    exact ((iInf_le _ i₀).trans
      (ENNReal.ofReal_le_one.mpr (IsUncertainMeasure.le_one (hA i₀)))).trans (le_of_not_gt hlt1)

private lemma outerDual_compl_pi_eq {ι : Type*} [Finite ι] [Nonempty ι] {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (A : (i : ι) → Set (Γ i)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M)
      (Set.univ.pi A)ᶜ = ⨆ i, ENNReal.ofReal (M i (A i)ᶜ) := by
  classical
  refine le_antisymm
    ((MeasureTheory.OuterMeasure.ofFunction_le _).trans (rectDualCost_compl_pi_le M A hA))
    (iSup_le fun i₀ ↦ le_iInf₂ fun T hcov ↦ ?_)
  by_cases hlt1 : (∑' n, rectDualCost M (T n)) < 1
  · let E : (i : ι) → Set (Γ i) := fun i ↦ if h : i = i₀ then h ▸ (A i₀)ᶜ else Set.univ
    have hsub : Set.univ.pi E ⊆ (Set.univ.pi A)ᶜ := fun g hg hm ↦ by
      have hgi : g i₀ ∈ (A i₀)ᶜ := by simpa [E] using hg i₀ trivial
      exact hgi (hm i₀ trivial)
    rcases exists_coord_cover_of_pi_subset_iUnion (hsub.trans hcov) hlt1 with
      ⟨i₁, K, hKm, hEcov, hKcost⟩
    by_cases hi₁ : i₁ = i₀
    · subst hi₁
      have hAc : (A i₁)ᶜ ⊆ ⋃ n, K n := by simpa [E] using hEcov
      calc ENNReal.ofReal (M i₁ (A i₁)ᶜ)
        _ ≤ ENNReal.ofReal (M i₁ (⋃ n, K n)) :=
            ENNReal.ofReal_le_ofReal (IsUncertainMeasure.mono (hA i₁).compl (.iUnion hKm) hAc)
        _ ≤ ∑' n, ENNReal.ofReal (M i₁ (K n)) :=
            IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M i₁) K hKm
        _ ≤ ∑' n, rectDualCost M (T n) := tsum_le_tsum hKcost
    · have huniv : (⋃ n, K n) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ hEcov (by simp [E, hi₁])
      calc ENNReal.ofReal (M i₀ (A i₀)ᶜ)
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr (IsUncertainMeasure.le_one (hA i₀).compl)
        _ = ENNReal.ofReal (M i₁ (⋃ n, K n)) := by
            rw [huniv, IsUncertainMeasure.univ_eq_one (M := M i₁), ENNReal.ofReal_one]
        _ ≤ ∑' n, ENNReal.ofReal (M i₁ (K n)) :=
            IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M i₁) K hKm
        _ ≤ ∑' n, rectDualCost M (T n) := tsum_le_tsum hKcost
  · exact (ENNReal.ofReal_le_one.mpr (IsUncertainMeasure.le_one (hA i₀).compl)).trans
      (le_of_not_gt hlt1)

/-- Liu's product uncertain measure on `(i : ι) → Γ i`, constructed via `selfDualize` on the outer
measure generated by measurable cylinder rectangles and their complements. -/
noncomputable def productUncertainMeasure {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) : Set ((i : ι) → Γ i) → ℝ :=
  selfDualize fun A ↦
    (MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M) A).toReal

theorem productUncertainMeasure_def {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) :
    productUncertainMeasure M =
      selfDualize fun A ↦
        (MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M) A).toReal :=
  rfl

@[simp, grind =]
theorem productUncertainMeasure_apply {ι : Type*} {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) (A : Set ((i : ι) → Γ i)) :
    productUncertainMeasure M A =
      selfDualize (fun S ↦
        (MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M) S).toReal)
        A :=
  rfl

/-- `productUncertainMeasure M` satisfies Liu's uncertain measure axioms whenever each `M i` is an
uncertain measure over a nonempty finite index type `ι`. -/
theorem isUncertainMeasure_productUncertainMeasure {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → Type*} [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ)
    [∀ i, IsUncertainMeasure (M i)] : IsUncertainMeasure (productUncertainMeasure M) := by
  let μ := MeasureTheory.OuterMeasure.ofFunction (rectDualCost M) (rectDualCost_empty M)
  have hμ_univ : μ Set.univ = 1 := by
    have hpi : (Set.univ : Set ((i : ι) → Γ i)) = Set.univ.pi (fun _ ↦ Set.univ) := by simp
    rw [hpi, outerDual_pi_eq M _ (fun _ ↦ MeasurableSet.univ)]
    simp [IsUncertainMeasure.univ_eq_one]
  have hμ_le1 : ∀ A, μ A ≤ 1 := fun A ↦ (μ.mono (Set.subset_univ A)).trans hμ_univ.le
  have hμ_fin : ∀ A, μ A ≠ ⊤ := fun A ↦ ((hμ_le1 A).trans_lt ENNReal.one_lt_top).ne
  exact isUncertainMeasure_selfDualize (by simp) (by change (μ Set.univ).toReal = 1; simp [hμ_univ])
    (fun A _ ↦ ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ_le1 A)⟩)
    (fun A B _ _ hAB ↦ ENNReal.toReal_mono (hμ_fin B) (μ.mono hAB))
    (fun A _ ↦ by
      change ENNReal.ofReal (μ (⋃ i, A i)).toReal ≤ ∑' i, ENNReal.ofReal (μ (A i)).toReal
      simp_rw [ENNReal.ofReal_toReal (hμ_fin _)]
      exact MeasureTheory.measure_iUnion_le A)

instance instIsUncertainMeasureProduct {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → Type*} [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ)
    [∀ i, IsUncertainMeasure (M i)] : IsUncertainMeasure (productUncertainMeasure M) :=
  isUncertainMeasure_productUncertainMeasure M

/-- Liu's product measure theorem on measurable rectangles:
`productUncertainMeasure M (Set.univ.pi A) = ⨅ i, M i (A i)`. -/
theorem productUncertainMeasure_pi {ι : Type*} [Finite ι] [Nonempty ι] {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (A : (i : ι) → Set (Γ i)) (hA : ∀ i, MeasurableSet (A i)) :
    productUncertainMeasure M (Set.univ.pi A) = ⨅ i, M i (A i) := by
  rcases exists_eq_ciInf_of_finite (f := fun i : ι ↦ M i (A i)) with ⟨i₀, hi₀⟩
  have hinf_enn : (⨅ i, ENNReal.ofReal (M i (A i))) = ENNReal.ofReal (M i₀ (A i₀)) := by
    refine le_antisymm (iInf_le _ i₀) (le_iInf fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [hi₀]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ IsUncertainMeasure.nonneg _ (hA j)⟩ i
  have hsup_enn : (⨆ i, ENNReal.ofReal (M i (A i)ᶜ)) = ENNReal.ofReal (1 - M i₀ (A i₀)) := by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [IsUncertainMeasure.compl_eq_one_sub (M := M i) (hA i)]
      refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ 1)
      rw [hi₀]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ IsUncertainMeasure.nonneg _ (hA j)⟩ i
    · rw [← IsUncertainMeasure.compl_eq_one_sub (M := M i₀) (hA i₀)]
      exact le_iSup (fun i ↦ ENNReal.ofReal (M i (A i)ᶜ)) i₀
  have hrect_meas : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
  rw [productUncertainMeasure_apply, selfDualize_eq_of_add_compl_eq_one hrect_meas]
  · rw [outerDual_pi_eq M A hA, hinf_enn,
      ENNReal.toReal_ofReal (IsUncertainMeasure.nonneg _ (hA i₀)), hi₀]
  · rw [outerDual_pi_eq M A hA, outerDual_compl_pi_eq M A hA, hinf_enn, hsup_enn,
      ENNReal.toReal_ofReal (IsUncertainMeasure.nonneg _ (hA i₀)),
      ENNReal.toReal_ofReal (by linarith [IsUncertainMeasure.le_one (M := M i₀) (hA i₀)])]
    ring

/-- Coordinate projections `ξ i (g) = ξ₀ i (g i)` on `(i : ι) → Γ i` are independent under
`productUncertainMeasure M` and preserve each marginal uncertainty distribution. -/
theorem isUncertainIndependent_coord {ι : Type*} [Finite ι] [Nonempty ι] {Γ : ι → Type*}
    [∀ i, MeasurableSpace (Γ i)] (M : (i : ι) → Set (Γ i) → ℝ) [∀ i, IsUncertainMeasure (M i)]
    (ξ : (i : ι) → Γ i → ℝ) (hξ : ∀ i, Measurable (ξ i)) :
    IsUncertainIndependent (productUncertainMeasure M) (fun i g ↦ ξ i (g i)) ∧
      ∀ i, uncertaintyDist (productUncertainMeasure M) (fun g ↦ ξ i (g i)) =
        uncertaintyDist (M i) (ξ i) := by
  classical
  have hcoord : ∀ (i : ι) (S : Set (Γ i)), MeasurableSet S →
      productUncertainMeasure M {g : (k : ι) → Γ k | g i ∈ S} = M i S := by
    intro i S hS
    let F : (k : ι) → Set (Γ k) := fun k ↦ if hki : k = i then hki ▸ S else Set.univ
    have hF_eq : {g : (k : ι) → Γ k | g i ∈ S} = Set.univ.pi F := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun hg k ↦ ?_, fun hg ↦ by simpa [F] using hg i⟩
      dsimp [F]; split_ifs with hki; · subst hki; exact hg
      · trivial
    have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦ by
      dsimp [F]; split_ifs with hki; · subst hki; exact hS
      · exact MeasurableSet.univ
    rw [hF_eq, productUncertainMeasure_pi M F hF_meas]
    refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
    · have hle := ciInf_le (f := fun k ↦ M k (F k))
        ⟨0, Set.forall_mem_range.mpr fun k ↦ IsUncertainMeasure.nonneg _ (hF_meas k)⟩ i
      simpa [F] using hle
    · dsimp [F]; split_ifs with hki
      · subst hki; exact le_rfl
      · rw [IsUncertainMeasure.univ_eq_one (M := M k)]; exact IsUncertainMeasure.le_one hS
  refine ⟨fun B hB ↦ ?_, fun i ↦ ?_⟩
  · have hpi : (⋂ j, {g : (k : ι) → Γ k | ξ j (g j) ∈ B j}) =
        Set.univ.pi (fun j ↦ ξ j ⁻¹' B j) := by ext g; simp
    change productUncertainMeasure M (⋂ j, {g : (k : ι) → Γ k | ξ j (g j) ∈ B j}) =
      ⨅ j, productUncertainMeasure M {g : (k : ι) → Γ k | ξ j (g j) ∈ B j}
    rw [hpi, productUncertainMeasure_pi M _ (fun j ↦ hξ j (hB j))]
    congr 1; ext j
    exact (hcoord j (ξ j ⁻¹' B j) (hξ j (hB j))).symm
  · ext x; simp only [uncertaintyDist_apply]
    exact hcoord i (ξ i ⁻¹' Set.Iic x) (hξ i measurableSet_Iic)

private lemma exists_independent_aux {ι : Type*}
    {κ : Type} [Finite κ] [Nonempty κ] (e : ι ≃ κ)
    {Γ' : κ → Type} [∀ k, MeasurableSpace (Γ' k)]
    (M' : (k : κ) → Set (Γ' k) → ℝ) [∀ k, IsUncertainMeasure (M' k)]
    (ξ' : (k : κ) → Γ' k → ℝ) (hξ' : ∀ k, Measurable (ξ' k))
    (Φ : ι → ℝ → ℝ) (hdist : ∀ i, uncertaintyDist (M' (e i)) (ξ' (e i)) = Φ i) :
    IsUncertainMeasure (productUncertainMeasure M') ∧
      (∀ i, Measurable (fun g : (k : κ) → Γ' k ↦ ξ' (e i) (g (e i)))) ∧
      IsUncertainIndependent (productUncertainMeasure M')
        (fun i (g : (k : κ) → Γ' k) ↦ ξ' (e i) (g (e i))) ∧
      ∀ i, uncertaintyDist (productUncertainMeasure M')
        (fun g : (k : κ) → Γ' k ↦ ξ' (e i) (g (e i))) = Φ i := by
  refine ⟨isUncertainMeasure_productUncertainMeasure M',
    fun i ↦ (hξ' (e i)).comp (measurable_pi_apply (e i)), ?_, ?_⟩
  · rcases isUncertainIndependent_coord M' ξ' hξ' with ⟨hind, _⟩
    intro B hB
    have heq1 : (⋂ i : ι, {g : (k : κ) → Γ' k | ξ' (e i) (g (e i)) ∈ B i}) =
        ⋂ k : κ, {g | ξ' k (g k) ∈ B (e.symm k)} := by
      ext g; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h k ↦ ?_, fun h i ↦ by simpa using h (e i)⟩
      rcases e.surjective k with ⟨i, rfl⟩
      simpa using h i
    have heq2 : (⨅ i : ι, productUncertainMeasure M'
        {g : (k : κ) → Γ' k | ξ' (e i) (g (e i)) ∈ B i}) =
        ⨅ k : κ, productUncertainMeasure M' {g | ξ' k (g k) ∈ B (e.symm k)} := by
      rw [← Equiv.iInf_comp
        (g := fun k ↦ productUncertainMeasure M' {g | ξ' k (g k) ∈ B (e.symm k)}) e]
      congr 1; ext i; simp
    rw [heq1, heq2]
    exact hind (fun k ↦ B (e.symm k)) (fun k ↦ hB (e.symm k))
  · intro i
    rcases isUncertainIndependent_coord M' ξ' hξ' with ⟨_, hmarg⟩
    exact (hmarg (e i)).trans (hdist i)

/-- Realization theorem for finite families of uncertainty distributions: given any nonempty finite
family `Φ : ι → ℝ → ℝ` satisfying `IsUncertaintyDist (Φ i)` for all `i`, there exists a single
uncertainty space `(Γ, M)` and measurable uncertain variables `ξ : ι → Γ → ℝ` that are independent
under `M` and satisfy `uncertaintyDist M (ξ i) = Φ i` for every `i`. -/
theorem exists_independent_uncertainVars_of_isUncertaintyDist {ι : Type*} [Finite ι] [Nonempty ι]
    {Φ : ι → ℝ → ℝ} (hΦ : ∀ i, IsUncertaintyDist (Φ i)) :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
      @IsUncertainMeasure Γ inst M ∧
      ∃ ξ : ι → Γ → ℝ, (∀ i, @Measurable Γ ℝ inst _ (ξ i)) ∧
        IsUncertainIndependent M ξ ∧ ∀ i, uncertaintyDist M (ξ i) = Φ i := by
  cases nonempty_fintype ι
  simp_rw [isUncertaintyDist_iff_exists] at hΦ
  choose Γi insti Mi hMi ξi hξi hdist using hΦ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hne : Nonempty (Fin (Fintype.card ι)) := Nonempty.map e ‹Nonempty ι›
  rcases @exists_independent_aux ι (Fin (Fintype.card ι)) inferInstance hne e
      (fun k ↦ Γi (e.symm k)) (fun k ↦ insti (e.symm k))
      (fun k ↦ Mi (e.symm k)) (fun k ↦ hMi (e.symm k))
      (fun k ↦ ξi (e.symm k)) (fun k ↦ hξi (e.symm k)) Φ
      (fun i ↦ by rw [Equiv.symm_apply_apply]; exact hdist i) with
    ⟨hMprod, hmeas, hind, hmarg⟩
  exact ⟨_, _, _, hMprod, _, hmeas, hind, hmarg⟩

end ProductUncertainMeasure

end Papers.arxiv_2302_01710
