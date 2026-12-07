module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Strawderman, Benjamin R. Baer,
   "On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit, Inverse
   Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
   Survival Function", arXiv:2301.09020 (v4), https://arxiv.org/abs/2301.09020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.ProductIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2301_09020.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volterra Integral Equations, Product-Limit Equivalence, and Tail Behavior

Formalization under standard Lean axioms of Section 2.2 and the
left-continuous self-consistency Remark of Section 2.1 in Robert L. Strawderman and
Benjamin R. Baer, *On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit,
Inverse Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
Survival Function* (`arXiv:2301.09020v4`).

## Main declarations

- `Papers.arxiv_2301_09020.naiveSurvival_eq_atRiskPlusCount_div`,
  `Papers.arxiv_2301_09020.sum_censor_div_eq_integral`,
  `Papers.arxiv_2301_09020.isSelfConsistent_iff_integral`,
  `Papers.arxiv_2301_09020.isSelfConsistent_ne_zero_of_lt_sup'`,
  `Papers.arxiv_2301_09020.khatFromSC`,
  `Papers.arxiv_2301_09020.div_selfConsistent_eq`: Lebesgue–Stieltjes reformulation of Efron's
  self-consistency equation, nonvanishing below $X_{(m)}$, and definition of $\widehat{K}(t)$.
- `Papers.arxiv_2301_09020.khatFromSC_eq_one_sub_integral` and
  `Papers.arxiv_2301_09020.prop_K2`: Proposition 1, showing that
  $\widehat{K}(t)$ solves the anticipating Volterra equation, uniquely identifies with
  `censorKaplanMeier` and its product integral over $Y^\dagger(u)$, and reduces to the swapped
  Kaplan–Meier product integral and non-anticipating Volterra equation when $\Delta N \Delta C = 0$
  below $X_{(m)}$.
- `Papers.arxiv_2301_09020.exists_common_discontinuity_lt_sup'` and
  `Papers.arxiv_2301_09020.ae_disjoint_event_censor_of_nullSingleton`: finite-sample three-point
  counterexample with simultaneous jumps $\Delta N(u)\Delta C(u) > 0$ and almost-sure disjointness
  of failure and censoring jumps when at least one marginal has no atoms.
- `Papers.arxiv_2301_09020.gill_identity`,
  `Papers.arxiv_2301_09020.eq_kaplanMeier_of_isSelfConsistent_on_Ioo`,
  `Papers.arxiv_2301_09020.eq_kaplanMeier_of_isSelfConsistent_on_Ico`,
  `Papers.arxiv_2301_09020.selfConsistentSurvival_eq_ite_kaplanMeier`, and
  `Papers.arxiv_2301_09020.prop_PL_KM`: Gill's identity and Proposition 2
  identifying any solution of the self-consistency equation on $(0, X_{(m)})$ with `kaplanMeier`
  and characterizing `selfConsistentSurvival` everywhere via $\widehat{S}_{\mathrm{PL}}(t)
  \mathbf{1}_{t < X_{(m)}}$.
- `Papers.arxiv_2301_09020.khatFromSC_kaplanMeier_eq_censorKaplanMeier`,
  `Papers.arxiv_2301_09020.rightContinuous_selfConsistentSurvival`,
  `Papers.arxiv_2301_09020.kaplanMeier_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq`,
  `Papers.arxiv_2301_09020.kaplanMeier_pos_of_eventCountAt_sup'_lt`, and
  `Papers.arxiv_2301_09020.selfConsistentSurvival_le_kmRange_le_kaplanMeier`: Remark after
  Proposition 2, right-continuity of `selfConsistentSurvival`, and right-tail comparisons against
  the Kaplan–Meier range.
- `Papers.arxiv_2301_09020.leftLim_selfConsistentSurvival_le_sup'`,
  `Papers.arxiv_2301_09020.leftLim_selfConsistentSurvival_gt_sup'`, and
  `Papers.arxiv_2301_09020.isLeftSelfConsistent_selfConsistentSurvival_of_untied`: left-limit
  behavior and verification of Efron's left-continuous self-consistency equation when no failure
  coincides with a censoring time.

## Source correspondence

Cited from compiled `main.tex` (`arXiv:2301.09020v4`):
- Section 2.2: overall section scope.
- `\eqref{SC2}`–`\eqref{SC2a}` and `\eqref{Khat}`: `naiveSurvival_eq_atRiskPlusCount_div`,
  `sum_censor_div_eq_integral`, `isSelfConsistent_iff_integral`,
  `isSelfConsistent_ne_zero_of_lt_sup'`, `khatFromSC`, `khatFromSC_at_zero`,
  `div_selfConsistent_eq`.
- `\eqref{VoltK}`, Proposition 1, `\eqref{PL-gen-K}`, `\eqref{K-PL}`, and the
  Remarks following Proposition 1: `khatFromSC_eq_one_sub_integral`, `prop_K2`,
  `exists_common_discontinuity_lt_sup'`, `ae_disjoint_event_censor_of_nullSingleton`.
- Gill's identity `\eqref{Gill-ident}`, Proposition 2,
  `\eqref{eq:fail-prod-lim}`, `\eqref{eq:fail-prod-lim-SC}`, Remark after Proposition 2, and
  right-tail comparisons: `gill_identity`, `eq_kaplanMeier_of_isSelfConsistent_on_Ioo`,
  `eq_kaplanMeier_of_isSelfConsistent_on_Ico`, `selfConsistentSurvival_eq_ite_kaplanMeier`,
  `prop_PL_KM`, `khatFromSC_kaplanMeier_eq_censorKaplanMeier`,
  `rightContinuous_selfConsistentSurvival`,
  `kaplanMeier_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq`,
  `kaplanMeier_pos_of_eventCountAt_sup'_lt`, `selfConsistentSurvival_le_kmRange_le_kaplanMeier`.
- Left-continuous Remark of Section 2.1: `leftLim_selfConsistentSurvival_le_sup'`,
  `leftLim_selfConsistentSurvival_gt_sup'`,
  `isLeftSelfConsistent_selfConsistentSurvival_of_untied`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2301_09020

/-! ### Stieltjes reformulation of self-consistency and `khatFromSC` -/

section StieltjesAndKhat

variable {ι : Type*} [Fintype ι]

/-- Rewrites `naiveSurvival X t` as `atRiskPlusCount X t / Fintype.card ι`. -/
theorem naiveSurvival_eq_atRiskPlusCount_div (X : ι → ℝ) (t : ℝ) :
    naiveSurvival X t = (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) := by
  rw [naiveSurvival_eq_card_filter_gt, atRiskPlusCount_def]

private lemma censorTimeFinset_pos {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool) :
    ∀ u ∈ censorTimeFinset X D, 0 < u := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := mem_censorTimeFinset_iff.mp hu
  exact hX i

private lemma censorMeasure_Ioc_sdiff_eq_zero (X : ι → ℝ) (D : ι → Bool) (a b : ℝ) :
    censorMeasure X D (Ioc a b \ (censorTimeFinset X D : Set ℝ)) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_left (Set.subset_univ _))
    (censorMeasure_sdiff_censorTimeFinset X D)

private lemma filter_Ioc_zero_censorTimeFinset_eq_filter_le {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) (t : ℝ) :
    (censorTimeFinset X D).filter (fun u ↦ 0 < u ∧ u ≤ t) =
      (censorTimeFinset X D).filter (· ≤ t) := by
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩,
    fun ⟨hu, hut⟩ ↦ ⟨hu, censorTimeFinset_pos hX D u hu, hut⟩⟩

private lemma integral_Ioc_censorMeasure_eq_sum_filter {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) (h : ℝ → ℝ) (t : ℝ) :
    ∫ u in Ioc 0 t, h u ∂(censorMeasure X D) =
      ∑ u ∈ (censorTimeFinset X D).filter (· ≤ t), (censorCountAt X D u : ℝ) * h u := by
  rw [setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (censorMeasure X D)
      (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : t ≤ t) (censorMeasure_Ioc_sdiff_eq_zero X D 0 t),
    filter_Ioc_zero_censorTimeFinset_eq_filter_le hX D t]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [censorMeasure_real_singleton]

private lemma sum_filter_censor_eq_sum_censorTimeFinset (X : ι → ℝ) (D : ι → Bool)
    (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) :
    ∑ i : ι, (if D i = false ∧ P (X i) then g (X i) else 0) =
      ∑ u ∈ (censorTimeFinset X D).filter P, (censorCountAt X D u : ℝ) * g u := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ D i = false ∧ P (X i)
  have hsumA : ∑ i : ι, (if D i = false ∧ P (X i) then g (X i) else 0) =
      ∑ i ∈ A, g (X i) := by
    rw [Finset.sum_filter]
  have himg : A.image X = (censorTimeFinset X D).filter P := by
    ext u
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_censorTimeFinset_iff]
    exact ⟨fun ⟨i, ⟨hD, hP⟩, hXeq⟩ ↦ ⟨⟨i, hD, hXeq⟩, hXeq ▸ hP⟩,
      fun ⟨⟨i, hD, hXeq⟩, hP⟩ ↦ ⟨i, ⟨hD, hXeq.symm ▸ hP⟩, hXeq⟩⟩
  rw [hsumA, ← himg]
  symm
  refine Finset.sum_image' _ fun i hi ↦ ?_
  have hP : P (X i) := (Finset.mem_filter.mp hi).2.2
  have hfib : A.filter (fun j ↦ X j = X i) =
      Finset.univ.filter fun j ↦ X j = X i ∧ (!D j) = true := by
    ext j
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
    exact ⟨fun ⟨⟨hDj, _⟩, hXeq⟩ ↦ ⟨hXeq, hDj⟩,
      fun ⟨hXeq, hDj⟩ ↦ ⟨⟨hDj, hXeq.symm ▸ hP⟩, hXeq⟩⟩
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
    nsmul_eq_mul, hfib, censorCountAt_def, eventCountAt_def]

/-- Rewrites the censored sum in Efron's self-consistency equation as a Lebesgue–Stieltjes
integral against the censoring counting measure `censorMeasure X D` over `Ioc 0 t` (holding for all
`t : ℝ`, in particular `0 ≤ t`, when all observed times are strictly positive). -/
theorem sum_censor_div_eq_integral (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ)
    (hX : ∀ i, 0 < X i) (t : ℝ) :
    ∑ i : ι, (if D i = false ∧ X i ≤ t then f t / f (X i) else 0) =
      f t * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by
  have hsum := sum_filter_censor_eq_sum_censorTimeFinset X D (· ≤ t) (fun u ↦ f t / f u)
  have hint := integral_Ioc_censorMeasure_eq_sum_filter hX D (fun u ↦ (f u)⁻¹) t
  calc
    ∑ i : ι, (if D i = false ∧ X i ≤ t then f t / f (X i) else 0)
        = ∑ u ∈ (censorTimeFinset X D).filter (· ≤ t),
            (censorCountAt X D u : ℝ) * (f t / f u) := hsum
    _ = f t * ∑ u ∈ (censorTimeFinset X D).filter (· ≤ t),
            (censorCountAt X D u : ℝ) * (f u)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [div_eq_mul_inv]
          ring
    _ = f t * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by rw [hint]

/-- Stieltjes integral form `\eqref{SC2}` of `IsSelfConsistent X D f t` for all `t : ℝ` (in
particular `0 ≤ t`) when all observed times are strictly positive. -/
theorem isSelfConsistent_iff_integral (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ)
    (hX : ∀ i, 0 < X i) (t : ℝ) :
    IsSelfConsistent X D f t ↔
      f t = (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) +
        (f t / (Fintype.card ι : ℝ)) * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by
  rw [isSelfConsistent_def, naiveSurvival_eq_atRiskPlusCount_div,
    sum_censor_div_eq_integral X D f hX t]
  have hmul : (Fintype.card ι : ℝ)⁻¹ * (f t * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D)) =
      (f t / (Fintype.card ι : ℝ)) * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by
    ring
  rw [hmul]

/-- Any function satisfying `IsSelfConsistent X D f t` at a point `t < sup' X` is nonzero at `t`.
Neither nonnegativity of `f` nor positivity of `X` is needed here. -/
theorem isSelfConsistent_ne_zero_of_lt_sup' [Nonempty ι] {X : ι → ℝ} {D : ι → Bool}
    {f : ℝ → ℝ} {t : ℝ} (htM : t < Finset.univ.sup' Finset.univ_nonempty X)
    (hSC : IsSelfConsistent X D f t) : f t ≠ 0 := by
  intro hf0
  rw [isSelfConsistent_def, hf0] at hSC
  have hsum0 : ∑ i : ι, (if D i = false ∧ X i ≤ t then (0 : ℝ) / f (X i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum0, mul_zero, add_zero] at hSC
  have hpos : 0 < naiveSurvival X t := (naiveSurvival_pos_iff_lt_sup' X t).mpr htM
  linarith

/-- The auxiliary censoring survival candidate
$\widehat{K}(t) := Y(t+) / (n \widehat{S}(t))$ defined in `\eqref{Khat}` from a candidate survival
function `f`. -/
noncomputable def khatFromSC (X : ι → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (atRiskPlusCount X t : ℝ) / ((Fintype.card ι : ℝ) * f t)

/-- Definitional expansion of `khatFromSC`. -/
theorem khatFromSC_def (X : ι → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    khatFromSC X f t = (atRiskPlusCount X t : ℝ) / ((Fintype.card ι : ℝ) * f t) := by rfl

/-- When all observations are strictly positive and `f 0 = 1`, `khatFromSC X f 0 = 1`. -/
theorem khatFromSC_at_zero [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) {f : ℝ → ℝ}
    (hf0 : f 0 = 1) : khatFromSC X f 0 = 1 := by
  have hat0 : atRiskPlusCount X 0 = Fintype.card ι := by
    rw [atRiskPlusCount_def, Finset.filter_true_of_mem (fun i _ ↦ hX i), Finset.card_univ]
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [khatFromSC_def, hat0, hf0, mul_one, div_self hcard_ne]

/-- Normalized Stieltjes equation `\eqref{SC2a}` obtained by dividing `\eqref{SC2}` through by
`f t` for `t < sup' X` (in particular for `t ∈ [0, sup' X)`). -/
theorem div_selfConsistent_eq [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool)
    {f : ℝ → ℝ} {t : ℝ} (htM : t < Finset.univ.sup' Finset.univ_nonempty X)
    (hSC : IsSelfConsistent X D f t) :
    1 = (atRiskPlusCount X t : ℝ) / ((Fintype.card ι : ℝ) * f t) +
      (Fintype.card ι : ℝ)⁻¹ * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by
  have hf_ne : f t ≠ 0 := isSelfConsistent_ne_zero_of_lt_sup' htM hSC
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isSelfConsistent_iff_integral X D f hX t] at hSC
  have hdiv := congrArg (fun x ↦ x / f t) hSC
  rw [div_self hf_ne] at hdiv
  calc
    1 = ((atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) +
          (f t / (Fintype.card ι : ℝ)) * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D)) /
          f t := hdiv
    _ = (atRiskPlusCount X t : ℝ) / ((Fintype.card ι : ℝ) * f t) +
          (Fintype.card ι : ℝ)⁻¹ * ∫ u in Ioc 0 t, (f u)⁻¹ ∂(censorMeasure X D) := by
          field_simp

end StieltjesAndKhat

/-! ### Anticipating Volterra equation and Proposition 1 -/

section PropositionK2

variable {ι : Type*} [Fintype ι]

private lemma atRiskPlusCount_pos_of_lt_sup' [Nonempty ι] (X : ι → ℝ) {u : ℝ}
    (hu : u < Finset.univ.sup' Finset.univ_nonempty X) : 0 < atRiskPlusCount X u := by
  have hpos : 0 < naiveSurvival X u := (naiveSurvival_pos_iff_lt_sup' X u).mpr hu
  rw [naiveSurvival_eq_atRiskPlusCount_div] at hpos
  exact Nat.cast_pos.mp (pos_of_mul_pos_left hpos (by positivity))

private lemma khatFromSC_integral_eq [Nonempty ι] {X : ι → ℝ} (D : ι → Bool)
    {f k : ℝ → ℝ} {s : ℝ} (hsM : s < Finset.univ.sup' Finset.univ_nonempty X)
    (hf : ∀ u ∈ Ioc 0 s, IsSelfConsistent X D f u)
    (hk : ∀ u ∈ Ioc 0 s, k u = khatFromSC X f u) :
    ∫ u in Ioc 0 s, k u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D) =
      (Fintype.card ι : ℝ)⁻¹ * ∫ u in Ioc 0 s, (f u)⁻¹ ∂(censorMeasure X D) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have huM : u < Finset.univ.sup' Finset.univ_nonempty X := hu.2.trans_lt hsM
  have hy_ne : (atRiskPlusCount X u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (atRiskPlusCount_pos_of_lt_sup' X huM).ne'
  have hf_ne : f u ≠ 0 := isSelfConsistent_ne_zero_of_lt_sup' huM (hf u hu)
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hk u hu, khatFromSC_def]
  field_simp

/-- Any solution `f` of `IsSelfConsistent` on `[0, sup' X)` induces a solution `khatFromSC X f`
of the anticipating Volterra integral equation `\eqref{VoltK}` with initial value `1` at `0`. -/
theorem khatFromSC_eq_one_sub_integral [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      IsSelfConsistent X D f t) :
    khatFromSC X f 0 = 1 ∧
      ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
        khatFromSC X f t =
          1 - ∫ u in Ioc 0 t,
            khatFromSC X f u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D) := by
  have hMpos : 0 < Finset.univ.sup' Finset.univ_nonempty X := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
    exact hi ▸ hX i
  have hf0 : f 0 = 1 := isSelfConsistent_at_zero hX D (hf 0 ⟨le_rfl, hMpos⟩)
  refine ⟨khatFromSC_at_zero hX hf0, fun t ht ↦ ?_⟩
  have hSC := div_selfConsistent_eq hX D ht.2 (hf t ht)
  rw [← khatFromSC_def,
    ← khatFromSC_integral_eq D ht.2 (fun u hu ↦ hf u ⟨hu.1.le, hu.2.trans_lt ht.2⟩)
      (fun _ _ ↦ rfl)] at hSC
  linarith

private lemma leftLim_eq_of_eq_on_Ioo {f g : ℝ → ℝ} {a u : ℝ}
    (hau : a < u) (heq : ∀ s ∈ Set.Ioo a u, f s = g s)
    (htend : Tendsto g (𝓝[<] u) (𝓝 (leftLim g u))) :
    leftLim f u = leftLim g u := by
  refine leftLim_eq_of_tendsto (htend.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hau] with s hs
  exact (heq s hs).symm

/-- Proposition 1: if `f` solves `IsSelfConsistent` on `[0, sup' X)`, then
`khatFromSC X f` equals `1` at `0`, solves the anticipating Volterra equation `\eqref{VoltK}` on
`[0, sup' X)`, agrees uniquely there with the right-continuous `censorKaplanMeier X D` and its
product integral `\eqref{PL-gen-K}` over `censorAtRiskCount`, and under no simultaneous failure and
censoring jumps below `sup' X` reduces to `kaplanMeier X (fun i ↦ !D i)`, the product integral
`\eqref{K-PL}` over `atRiskCount`, and the corresponding non-anticipating Volterra equation. -/
theorem prop_K2 [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      IsSelfConsistent X D f t) :
    khatFromSC X f 0 = 1 ∧
    (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      khatFromSC X f t =
        1 - ∫ u in Ioc 0 t,
          khatFromSC X f u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) ∧
    (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      khatFromSC X f t = censorKaplanMeier X D t ∧
      khatFromSC X f t =
        productIntegral
          (fun u v ↦ -∫ x in Ioc u v,
            (censorAtRiskCount X D x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 t ∧
      ContinuousWithinAt (censorKaplanMeier X D) (Set.Ici t) t) ∧
    (∀ g : ℝ → ℝ,
      (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
        g t = 1 - ∫ u in Ioc 0 t,
          g u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) →
      ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
        g t = censorKaplanMeier X D t) ∧
    ((∀ u < Finset.univ.sup' Finset.univ_nonempty X,
        eventCountAt X D u = 0 ∨ censorCountAt X D u = 0) →
      (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
        censorKaplanMeier X D t = kaplanMeier X (fun i ↦ !D i) t ∧
        censorKaplanMeier X D t =
          productIntegral
            (fun u v ↦ -∫ x in Ioc u v,
              (atRiskCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 t ∧
        censorKaplanMeier X D t =
          1 - ∫ u in Ioc 0 t,
            leftLim (censorKaplanMeier X D) u *
              (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D) ∧
        khatFromSC X f t =
          1 - ∫ u in Ioc 0 t,
            leftLim (khatFromSC X f) u *
              (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) ∧
      (∀ g : ℝ → ℝ,
        (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
          g t = 1 - ∫ u in Ioc 0 t,
            leftLim g u * (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) →
        ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
          g t = censorKaplanMeier X D t)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  obtain ⟨h0, hVolt⟩ := khatFromSC_eq_one_sub_integral hX D hf
  have huniq : ∀ g : ℝ → ℝ,
      (∀ t ∈ Set.Ico 0 M,
        g t = 1 - ∫ u in Ioc 0 t, g u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) →
      ∀ t ∈ Set.Ico 0 M, g t = censorKaplanMeier X D t := by
    intro g hg t ht
    refine eq_censorKaplanMeier_of_eq_one_sub_integral X D (fun i _ ↦ hX i)
      (fun u _ hut ↦ atRiskPlusCount_pos_of_lt_sup' X (hut.trans_lt ht.2))
      (fun s hs ↦ hg s ⟨hs.1, hs.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩
  have hKeq : ∀ t ∈ Set.Ico 0 M, khatFromSC X f t = censorKaplanMeier X D t :=
    huniq (khatFromSC X f) hVolt
  refine ⟨h0, hVolt, ?_, huniq, ?_⟩
  · intro t ht
    have h1 : khatFromSC X f t = censorKaplanMeier X D t := hKeq t ht
    have h2 : khatFromSC X f t =
        productIntegral
          (fun u v ↦ -∫ x in Ioc u v,
            (censorAtRiskCount X D x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 t :=
      h1.trans (censorKaplanMeier_eq_productIntegral X D (fun i _ ↦ hX i) ht.1)
    exact ⟨h1, h2, rightContinuous_censorKaplanMeier X D t⟩
  · intro hdisj
    have hzero : ∀ t < M, ∀ u ∈ censorTimeFinset X D, u ≤ t → eventCountAt X D u = 0 := by
      intro t ht u hu hut
      have h1 : 1 ≤ censorCountAt X D u := one_le_censorCountAt_of_mem_censorTimeFinset hu
      rcases hdisj u (hut.trans_lt ht) with h0ev | h0c
      · exact h0ev
      · omega
    have hCK_eq : ∀ t ∈ Set.Ico 0 M,
        censorKaplanMeier X D t = kaplanMeier X (fun i ↦ !D i) t :=
      fun t ht ↦ censorKaplanMeier_eq_kaplanMeier_not X D (hzero t ht.2)
    refine ⟨fun t ht ↦ ?_, fun g hg t ht ↦ ?_⟩
    · have hpi : censorKaplanMeier X D t =
          productIntegral
            (fun u v ↦ -∫ x in Ioc u v, (atRiskCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 t := by
        rw [hCK_eq t ht, kaplanMeier_eq_productIntegral X (fun i ↦ !D i) (fun i _ ↦ hX i) ht.1,
          ← censorMeasure_eq_eventMeasure]
      have hna : censorKaplanMeier X D t =
          1 - ∫ u in Ioc 0 t,
            leftLim (censorKaplanMeier X D) u *
              (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D) :=
        censorKaplanMeier_eq_one_sub_integral_leftLim X D (fun i _ ↦ hX i) ht.1 (hzero t ht.2)
      have hna_khat : khatFromSC X f t =
          1 - ∫ u in Ioc 0 t,
            leftLim (khatFromSC X f) u * (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D) := by
        rw [hKeq t ht, hna]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        have hll : leftLim (khatFromSC X f) u = leftLim (censorKaplanMeier X D) u := by
          refine leftLim_eq_of_eq_on_Ioo hu.1 (fun s ⟨hs1, hs2⟩ ↦
            hKeq s ⟨hs1.le, show s < M from lt_trans (lt_of_lt_of_le hs2 hu.2) ht.2⟩) ?_
          rw [leftLim_censorKaplanMeier]
          exact tendsto_censorKaplanMeier_nhdsLT X D u
        rw [hll]
      exact ⟨hCK_eq t ht, hpi, hna, hna_khat⟩
    · have hg_km : g t = kaplanMeier X (fun i ↦ !D i) t := by
        refine eq_kaplanMeier_of_eq_one_sub_integral_leftLim X (fun i ↦ !D i)
          (fun i _ ↦ hX i) (fun s hs ↦ ?_) t ⟨ht.1, le_rfl⟩
        rw [← censorMeasure_eq_eventMeasure]
        exact hg s ⟨hs.1, hs.2.trans_lt ht.2⟩
      exact hg_km.trans (hCK_eq t ht).symm

/-- Concrete three-observation witness where individual jump indicators are disjoint
(`ΔN_i ΔC_i = 0` for every `i`), yet `ΔN(1) ΔC(1) > 0` below `X_{(m)} = 2` and
`censorKaplanMeier` strictly differs from the swapped-indicator `kaplanMeier`. -/
theorem exists_common_discontinuity_lt_sup' :
    ∃ (X : Fin 3 → ℝ) (D : Fin 3 → Bool) (u t : ℝ),
      (∀ i, 0 < X i) ∧
      (∀ i v, (if X i = v ∧ D i = true then (1 : ℕ) else 0) *
        (if X i = v ∧ D i = false then 1 else 0) = 0) ∧
      u < Finset.univ.sup' Finset.univ_nonempty X ∧
      0 < eventCountAt X D u * censorCountAt X D u ∧
      t ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty X) ∧
      censorKaplanMeier X D t ≠ kaplanMeier X (fun i ↦ !D i) t := by
  let X : Fin 3 → ℝ := ![1, 1, 2]
  let D : Fin 3 → Bool := ![true, false, true]
  have hXpos : ∀ i : Fin 3, 0 < X i := by
    intro i
    fin_cases i <;> simp [X]
  have hsup : Finset.univ.sup' Finset.univ_nonempty X = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [X]
    · exact Finset.le_sup' X (Finset.mem_univ (2 : Fin 3))
  have hdisj_i : ∀ (i : Fin 3) (v : ℝ),
      (if X i = v ∧ D i = true then (1 : ℕ) else 0) *
        (if X i = v ∧ D i = false then 1 else 0) = 0 := by
    intro i v
    cases hDi : D i <;> simp
  have hev1 : eventCountAt X D 1 = 1 := by
    rw [eventCountAt_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ X i = 1 ∧ D i = true) = {0} := by
      ext i
      fin_cases i <;> simp [X, D]
    rw [hfilt, Finset.card_singleton]
  have hc1 : censorCountAt X D 1 = 1 := by
    rw [censorCountAt_def, eventCountAt_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ X i = 1 ∧ (!D i) = true) = {1} := by
      ext i
      fin_cases i <;> simp [X, D]
    rw [hfilt, Finset.card_singleton]
  have hy1 : atRiskCount X 1 = 3 := by
    rw [atRiskCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ) ≤ X i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [X]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hydag1 : censorAtRiskCount X D 1 = 2 := by
    rw [censorAtRiskCount_eq_sub_eventCountAt, hy1, hev1]
  have hct : censorTimeFinset X D = {1} := by
    ext v
    rw [mem_censorTimeFinset_iff]
    constructor
    · rintro ⟨i, hiD, rfl⟩
      fin_cases i <;> simp_all [X, D]
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨1, rfl, rfl⟩
  have hfilt1 : ({1} : Finset ℝ).filter (· ≤ (1 : ℝ)) = {1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
  have hck1 : censorKaplanMeier X D 1 = 1 / 2 := by
    rw [censorKaplanMeier_def, hct, hfilt1, Finset.prod_singleton, hc1, hydag1]
    norm_num
  have hkm1 : kaplanMeier X (fun i ↦ !D i) 1 = 2 / 3 := by
    rw [kaplanMeier_def, ← censorTimeFinset_def, hct, hfilt1, Finset.prod_singleton,
      ← censorCountAt_def, hc1, hy1]
    norm_num
  refine ⟨X, D, 1, 1, hXpos, hdisj_i, ?_, ?_, ?_, ?_⟩
  · rw [hsup]; norm_num
  · rw [hev1, hc1]; norm_num
  · rw [hsup]; exact ⟨zero_lt_one, by norm_num⟩
  · rw [hck1, hkm1]; norm_num

/-- Under pairwise independence of `T i` and `U j` for `i ≠ j` and atomlessness
(`NullSingletonClass`) of at least one of the two marginals on each distinct pair, observed
failure and censoring jumps are almost surely disjoint at every `u : ℝ`. -/
theorem ae_disjoint_event_censor_of_nullSingleton {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T U : ι → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (hU : ∀ j, Measurable (U j))
    (hIndep : ∀ i j, i ≠ j → IndepFun (T i) (U j) P)
    (hNull : ∀ i j, i ≠ j →
      NullSingletonClass (P.map (T i)) ∨ NullSingletonClass (P.map (U j))) :
    ∀ᵐ ω ∂P, ∀ u : ℝ,
      eventCountAt (fun i ↦ min (T i ω) (U i ω)) (fun i ↦ decide (T i ω ≤ U i ω)) u = 0 ∨
        censorCountAt (fun i ↦ min (T i ω) (U i ω)) (fun i ↦ decide (T i ω ≤ U i ω)) u = 0 := by
  have hpair_ae : ∀ i j : ι, ∀ᵐ ω ∂P, i ≠ j → T i ω ≠ U j ω := by
    intro i j
    by_cases hij : i = j
    · exact ae_of_all P fun _ hne ↦ absurd hij hne
    · have hΔ : MeasurableSet ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hmap : P.map (fun ω ↦ (T i ω, U j ω)) = (P.map (T i)).prod (P.map (U j)) :=
        (hIndep i j hij).map_prod_eq_prod_map_map (hT i).aemeasurable (hU j).aemeasurable
      have hmeas_eq : P {ω | T i ω = U j ω} = 0 := by
        have hpre : {ω | T i ω = U j ω} =
            (fun ω ↦ (T i ω, U j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
        rw [hpre, ← Measure.map_apply ((hT i).prodMk (hU j)) hΔ, hmap]
        rcases hNull i j hij with hNT | hNU
        · rw [Measure.prod_apply_symm hΔ]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
          have hset : (fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({y} : Set ℝ) := by
            ext x; simp
          change (P.map (T i)) ((fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
          rw [hset, measure_singleton]
        · rw [Measure.prod_apply hΔ]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
          have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
            ext y; simp [eq_comm]
          change (P.map (U j)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
          rw [hset, measure_singleton]
      have hne_ae : ∀ᵐ ω ∂P, T i ω ≠ U j ω := by
        rw [ae_iff]
        simpa [not_not] using hmeas_eq
      exact hne_ae.mono fun ω hne _ ↦ hne
  have hall : ∀ᵐ ω ∂P, ∀ i j : ι, i ≠ j → T i ω ≠ U j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair_ae i j
  refine hall.mono fun ω hω u ↦ ?_
  by_contra hnot
  rcases not_or.mp hnot with ⟨hev_ne, hc_ne⟩
  have hev_pos : 0 < eventCountAt (fun i ↦ min (T i ω) (U i ω))
      (fun i ↦ decide (T i ω ≤ U i ω)) u := Nat.pos_of_ne_zero hev_ne
  have hc_pos : 0 < censorCountAt (fun i ↦ min (T i ω) (U i ω))
      (fun i ↦ decide (T i ω ≤ U i ω)) u := Nat.pos_of_ne_zero hc_ne
  rw [eventCountAt_def, Finset.card_pos] at hev_pos
  rw [censorCountAt_def, eventCountAt_def, Finset.card_pos] at hc_pos
  obtain ⟨i, hi⟩ := hev_pos
  obtain ⟨j, hj⟩ := hc_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hi hj
  have hij : i ≠ j := by
    rintro rfl
    exact absurd hi.2 (not_le.mpr hj.2)
  have hTi : T i ω = u := by simpa [min_eq_left hi.2] using hi.1
  have hUj : U j ω = u := by simpa [min_eq_right hj.2.le] using hj.1
  exact hω i j hij (hTi.trans hUj.symm)

end PropositionK2

/-! ### Gill's identity, Proposition 2, and right-tail comparisons -/

section GillAndPropPLKM

variable {ι : Type*} [Fintype ι]

/-- Gill's finite-sample product identity `\eqref{Gill-ident}`:
`atRiskPlusCount X t / Fintype.card ι = kaplanMeier X D t * censorKaplanMeier X D t`. -/
theorem gill_identity [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) =
      kaplanMeier X D t * censorKaplanMeier X D t :=
  atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier X D t

/-- Uniqueness on `(0, sup' X)`: any function `f : ℝ → ℝ` solving `IsSelfConsistent X D f t` on
`Set.Ioo 0 (sup' X)` (without assuming monotonicity, nonnegativity, or `f 0 = 1`) agrees with
`kaplanMeier X D` on `Set.Ioo 0 (sup' X)`. -/
theorem eq_kaplanMeier_of_isSelfConsistent_on_Ioo [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty X),
      IsSelfConsistent X D f t) :
    ∀ t ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty X),
      f t = kaplanMeier X D t := by
  intro t ht
  let khat' : ℝ → ℝ := fun s ↦ if s = 0 then 1 else khatFromSC X f s
  have hplus : ∀ u ∈ censorTimeFinset X D, u ≤ t → 0 < atRiskPlusCount X u :=
    fun u _ hut ↦ atRiskPlusCount_pos_of_lt_sup' X (hut.trans_lt ht.2)
  have hg : ∀ s ∈ Set.Icc 0 t,
      khat' s = 1 - ∫ u in Ioc 0 s, khat' u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [khat']
    · have hsM : s < Finset.univ.sup' Finset.univ_nonempty X := hs.2.trans_lt ht.2
      have hSC := div_selfConsistent_eq hX D hsM (hf s ⟨hs0, hsM⟩)
      have hint_eq :
          ∫ u in Ioc 0 s, khat' u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D) =
            (Fintype.card ι : ℝ)⁻¹ * ∫ u in Ioc 0 s, (f u)⁻¹ ∂(censorMeasure X D) :=
        khatFromSC_integral_eq D hsM (fun u hu ↦ hf u ⟨hu.1, hu.2.trans_lt hsM⟩)
          (fun u hu ↦ ite_eq_right hu.1.ne')
      rw [← khatFromSC_def, ← hint_eq] at hSC
      have hkhat_s : khat' s = khatFromSC X f s := ite_eq_right hs0.ne'
      linarith
  have hk_eq : khat' t = censorKaplanMeier X D t :=
    eq_censorKaplanMeier_of_eq_one_sub_integral X D (fun i _ ↦ hX i) hplus hg t ⟨ht.1.le, le_rfl⟩
  have hk_val : khatFromSC X f t = censorKaplanMeier X D t := by
    rwa [show khat' t = khatFromSC X f t from ite_eq_right ht.1.ne'] at hk_eq
  have hgill := gill_identity X D t
  have hKpos : 0 < censorKaplanMeier X D t :=
    censorKaplanMeier_pos_of_atRiskPlusCount_pos hplus
  have hf_ne : f t ≠ 0 := isSelfConsistent_ne_zero_of_lt_sup' ht.2 (hf t ht)
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [khatFromSC_def] at hk_val
  have hmul : (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) =
      censorKaplanMeier X D t * f t := by
    rw [← hk_val]
    field_simp
  have hprod_eq : censorKaplanMeier X D t * f t =
      censorKaplanMeier X D t * kaplanMeier X D t := by
    rw [← hmul, hgill, mul_comm]
  exact mul_left_cancel₀ hKpos.ne' hprod_eq

/-- Uniqueness on `[0, sup' X)`: any function solving `IsSelfConsistent X D f t` on
`Set.Ico 0 (sup' X)` equals `kaplanMeier X D` on `Set.Ico 0 (sup' X)`. -/
theorem eq_kaplanMeier_of_isSelfConsistent_on_Ico [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      IsSelfConsistent X D f t) :
    ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      f t = kaplanMeier X D t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hf0 : f 0 = 1 := isSelfConsistent_at_zero hX D (hf 0 ht)
    have hkm0 : kaplanMeier X D 0 = 1 :=
      kaplanMeier_eq_one_of_forall_gt (fun i _ ↦ hX i)
    exact hf0.trans hkm0.symm
  · exact eq_kaplanMeier_of_isSelfConsistent_on_Ioo hX D
      (fun s hs ↦ hf s ⟨hs.1.le, hs.2⟩) t ⟨ht0, ht.2⟩

private lemma selfConsistentSurvival_eq_one_of_forall_lt {X : ι → ℝ} (D : ι → Bool)
    [Nonempty ι] {t : ℝ} (ht : ∀ i, t < X i) :
    selfConsistentSurvival X D t = 1 := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hiter : ∀ k : ℕ, iterScheme X D k t = 1 := by
    intro k
    induction k with
    | zero =>
      rw [iterScheme_zero, naiveSurvival_def]
      simp [ht]
    | succ k _ =>
      rw [iterScheme_succ]
      have hsum : ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i) = Fintype.card ι := by
        calc
          ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i)
              = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ efronPhi_of_lt _ (ht i) _
          _ = Fintype.card ι := by simp
      rw [hsum, inv_mul_cancel₀ hcard_ne]
  have htend : Tendsto (fun k ↦ iterScheme X D k t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (hiter k).symm
  exact tendsto_nhds_unique (tendsto_iterScheme X D t) htend

/-- For every `t < sup' X`, `selfConsistentSurvival X D t = kaplanMeier X D t`. -/
theorem selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) {t : ℝ}
    (ht : t < Finset.univ.sup' Finset.univ_nonempty X) :
    selfConsistentSurvival X D t = kaplanMeier X D t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hlt : ∀ i, t < X i := fun i ↦ ht0.trans (hX i)
    rw [selfConsistentSurvival_eq_one_of_forall_lt D hlt,
      kaplanMeier_eq_one_of_forall_gt (fun i _ ↦ hlt i)]
  · exact eq_kaplanMeier_of_isSelfConsistent_on_Ico hX D
      (fun s _ ↦ isSelfConsistent_selfConsistentSurvival X D s) t ⟨ht0, ht⟩

/-- Representation `\eqref{eq:fail-prod-lim-SC}` of `selfConsistentSurvival X D` as
`if t < sup' X then kaplanMeier X D t else 0` whenever all observed times are strictly positive. -/
theorem selfConsistentSurvival_eq_ite_kaplanMeier [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) (t : ℝ) :
    selfConsistentSurvival X D t =
      if t < Finset.univ.sup' Finset.univ_nonempty X then kaplanMeier X D t else 0 := by
  by_cases ht : t < Finset.univ.sup' Finset.univ_nonempty X
  · rw [ite_eq_left ht, selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D ht]
  · rw [ite_eq_right ht]
    have hS0 : naiveSurvival X t = 0 :=
      le_antisymm (not_lt.mp ((naiveSurvival_pos_iff_lt_sup' X t).not.mpr ht))
        (naiveSurvival_nonneg X t)
    exact selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero D hS0

/-- Proposition 2: when all observed times are strictly positive, any
solution `f` to `IsSelfConsistent X D f` on `(0, sup' X)` equals the product-limit estimator
`\eqref{eq:fail-prod-lim}`, and `selfConsistentSurvival X D t` equals `kaplanMeier X D t` for
`t < sup' X` and `0` for `t ≥ sup' X`. -/
theorem prop_PL_KM [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool) :
    (∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty X),
        IsSelfConsistent X D f t) →
      ∀ t ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty X),
        f t = kaplanMeier X D t ∧
        f t =
          productIntegral
            (fun u v ↦ -∫ x in Ioc u v, (atRiskCount X x : ℝ)⁻¹ ∂(eventMeasure X D))
            0 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      selfConsistentSurvival X D t =
        if t < Finset.univ.sup' Finset.univ_nonempty X then kaplanMeier X D t else 0) ∧
    (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      selfConsistentSurvival X D t =
        productIntegral
          (fun u v ↦ -∫ x in Ioc u v, (atRiskCount X x : ℝ)⁻¹ ∂(eventMeasure X D))
          0 t) := by
  refine ⟨fun f hf t ht ↦ ?_, fun t _ ↦ selfConsistentSurvival_eq_ite_kaplanMeier hX D t,
    fun t ht ↦ ?_⟩
  · have heq := eq_kaplanMeier_of_isSelfConsistent_on_Ioo hX D hf t ht
    exact ⟨heq, heq.trans (kaplanMeier_eq_productIntegral X D (fun i _ ↦ hX i) ht.1.le)⟩
  · rw [selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D ht.2,
      kaplanMeier_eq_productIntegral X D (fun i _ ↦ hX i) ht.1]

/-- Remark after Proposition 2: for every `t < sup' X`, plugging `kaplanMeier X D` into
`khatFromSC` recovers `censorKaplanMeier X D t`. -/
theorem khatFromSC_kaplanMeier_eq_censorKaplanMeier [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {t : ℝ} (ht : t < Finset.univ.sup' Finset.univ_nonempty X) :
    khatFromSC X (kaplanMeier X D) t = censorKaplanMeier X D t := by
  have hgill := gill_identity X D t
  have hpos_lhs : 0 < (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) := by
    rw [← naiveSurvival_eq_atRiskPlusCount_div]
    exact (naiveSurvival_pos_iff_lt_sup' X t).mpr ht
  rw [hgill] at hpos_lhs
  have hkm_pos : 0 < kaplanMeier X D t := by
    by_contra hnot
    have h0 : kaplanMeier X D t = 0 :=
      le_antisymm (not_lt.mp hnot) (kaplanMeier_nonneg X D t)
    simp [h0] at hpos_lhs
  rw [khatFromSC_def, ← censorKaplanMeier_eq_atRiskPlusCount_div_kaplanMeier X D hkm_pos]

/-- Right-continuity of `selfConsistentSurvival X D` at every `t : ℝ` when all observed times are
strictly positive. -/
theorem rightContinuous_selfConsistentSurvival [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) (t : ℝ) :
    ContinuousWithinAt (selfConsistentSurvival X D) (Set.Ici t) t := by
  by_cases ht : t < Finset.univ.sup' Finset.univ_nonempty X
  · rw [ContinuousWithinAt, selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D ht]
    refine (rightContinuous_kaplanMeier X D t).tendsto.congr' ?_
    filter_upwards [Ico_mem_nhdsGE ht] with s hs
    exact (selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D hs.2).symm
  · have htle : Finset.univ.sup' Finset.univ_nonempty X ≤ t := not_lt.mp ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    have hnot : ¬ s < Finset.univ.sup' Finset.univ_nonempty X := not_lt.mpr (htle.trans hs)
    rw [selfConsistentSurvival_eq_ite_kaplanMeier hX D t,
      selfConsistentSurvival_eq_ite_kaplanMeier hX D s, ite_eq_right ht, ite_eq_right hnot]

private lemma kaplanMeier_eq_kaplanMeier_sup'_of_ge [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {t : ℝ} (ht : Finset.univ.sup' Finset.univ_nonempty X ≤ t) :
    kaplanMeier X D t = kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  rw [kaplanMeier_def, kaplanMeier_def]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, _⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, huM⟩ ↦ ⟨hu, huM.trans ht⟩⟩
  obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  exact Finset.le_sup' X (Finset.mem_univ i)

private lemma atRiskCount_sup'_pos [Nonempty ι] (X : ι → ℝ) :
    0 < atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  rw [atRiskCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.le⟩⟩

/-- When all observations at the sample maximum `M = sup' X` are failures
(`eventCountAt X D M = atRiskCount X M`), `kaplanMeier X D` and `selfConsistentSurvival X D` agree
for all `t ≥ 0`, and both vanish for `t ≥ M`. -/
theorem kaplanMeier_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq [Nonempty ι]
    {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool)
    (heq : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    (∀ t : ℝ, 0 ≤ t → kaplanMeier X D t = selfConsistentSurvival X D t) ∧
      (∀ t : ℝ, Finset.univ.sup' Finset.univ_nonempty X ≤ t →
        kaplanMeier X D t = 0 ∧ selfConsistentSurvival X D t = 0) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hMpos : 0 < atRiskCount X M := atRiskCount_sup'_pos X
  have hM_mem : M ∈ eventTimeFinset X D := by
    rw [mem_eventTimeFinset_iff_one_le_eventCountAt, heq]
    exact hMpos
  have hkmM : kaplanMeier X D M = 0 := by
    rw [kaplanMeier_def]
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hM_mem, le_rfl⟩) ?_
    have hY_ne : (atRiskCount X M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    rw [heq, div_self hY_ne, sub_self]
  have htail : ∀ t : ℝ, M ≤ t → kaplanMeier X D t = 0 ∧ selfConsistentSurvival X D t = 0 := by
    intro t ht
    refine ⟨(kaplanMeier_eq_kaplanMeier_sup'_of_ge X D ht).trans hkmM, ?_⟩
    rw [selfConsistentSurvival_eq_ite_kaplanMeier hX D t, ite_eq_right (not_lt.mpr ht)]
  refine ⟨fun t _ ↦ ?_, htail⟩
  by_cases hlt : t < M
  · exact (selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D hlt).symm
  · have hge := htail t (not_lt.mp hlt)
    exact hge.1.trans hge.2.symm

/-- When some observation at the sample maximum `M = sup' X` is censored
(`eventCountAt X D M < atRiskCount X M`), `kaplanMeier X D t` remains strictly positive and constant
equal to `kaplanMeier X D M` for all `t ≥ M`, strictly exceeding `selfConsistentSurvival X D t = 0`.
-/
theorem kaplanMeier_pos_of_eventCountAt_sup'_lt [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    (hlt : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) <
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    ∀ t : ℝ, Finset.univ.sup' Finset.univ_nonempty X ≤ t →
      0 < kaplanMeier X D t ∧
      kaplanMeier X D t = kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) ∧
      selfConsistentSurvival X D t = 0 ∧
      selfConsistentSurvival X D t < kaplanMeier X D t := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hkmM_pos : 0 < kaplanMeier X D M := by
    rw [kaplanMeier_pos_iff]
    intro u _ huM
    rcases huM.lt_or_eq with hu_lt | rfl
    · have hp : 0 < atRiskPlusCount X u := atRiskPlusCount_pos_of_lt_sup' X hu_lt
      have hdecomp := atRiskCount_eq_add_eventCountAt_censorCountAt X D u
      omega
    · exact hlt
  intro t ht
  have hconst : kaplanMeier X D t = kaplanMeier X D M :=
    kaplanMeier_eq_kaplanMeier_sup'_of_ge X D ht
  have hpos : 0 < kaplanMeier X D t := hconst.symm ▸ hkmM_pos
  have hS0 : naiveSurvival X t = 0 :=
    le_antisymm (not_lt.mp ((naiveSurvival_pos_iff_lt_sup' X t).not.mpr (not_lt.mpr ht)))
      (naiveSurvival_nonneg X t)
  have hSC0 : selfConsistentSurvival X D t = 0 :=
    selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero D hS0
  exact ⟨hpos, hconst, hSC0, hSC0.symm ▸ hpos⟩

/-- Range comparison for any Kaplan–Meier convention `S_KM` agreeing with `kaplanMeier X D` on
`[0, sup' X)` and lying in `[0, kaplanMeier X D (sup' X)]` on `[sup' X, ∞)`:
`selfConsistentSurvival X D t ≤ S_KM t ≤ kaplanMeier X D t` for all `t ≥ 0`, with equality on
`[0, sup' X)` and for all `t ≥ 0` when `eventCountAt X D (sup' X) = atRiskCount X (sup' X)`. -/
theorem selfConsistentSurvival_le_kmRange_le_kaplanMeier [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) {sKM : ℝ → ℝ}
    (hagree : ∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      sKM t = kaplanMeier X D t)
    (hrange : ∀ t : ℝ, Finset.univ.sup' Finset.univ_nonempty X ≤ t →
      0 ≤ sKM t ∧ sKM t ≤ kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X)) :
    (∀ t : ℝ, 0 ≤ t → selfConsistentSurvival X D t ≤ sKM t ∧ sKM t ≤ kaplanMeier X D t) ∧
    (∀ t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty X),
      selfConsistentSurvival X D t = sKM t ∧ sKM t = kaplanMeier X D t) ∧
    (eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) →
      ∀ t : ℝ, 0 ≤ t →
        selfConsistentSurvival X D t = sKM t ∧ sKM t = kaplanMeier X D t) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hIco : ∀ t ∈ Set.Ico 0 M,
      selfConsistentSurvival X D t = sKM t ∧ sKM t = kaplanMeier X D t := by
    intro t ht
    have h1 := selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D ht.2
    have h2 := hagree t ht
    exact ⟨h1.trans h2.symm, h2⟩
  refine ⟨fun t ht0 ↦ ?_, hIco, fun heq t ht0 ↦ ?_⟩
  · by_cases hlt : t < M
    · have he := hIco t ⟨ht0, hlt⟩
      exact ⟨he.1.le, he.2.le⟩
    · have hge : M ≤ t := not_lt.mp hlt
      rw [selfConsistentSurvival_eq_ite_kaplanMeier hX D t, ite_eq_right hlt,
        kaplanMeier_eq_kaplanMeier_sup'_of_ge X D hge]
      exact hrange t hge
  · by_cases hlt : t < M
    · exact hIco t ⟨ht0, hlt⟩
    · have hge : M ≤ t := not_lt.mp hlt
      obtain ⟨_, htail⟩ := kaplanMeier_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq hX D heq
      have hkmM0 : kaplanMeier X D M = 0 := (htail M le_rfl).1
      have hkm0 : kaplanMeier X D t = 0 := (htail t hge).1
      have hsc0 : selfConsistentSurvival X D t = 0 := (htail t hge).2
      have hs0 : sKM t = 0 := by
        have hr := hrange t hge
        linarith [hkmM0]
      exact ⟨hsc0.trans hs0.symm, hs0.trans hkm0.symm⟩

end GillAndPropPLKM

/-! ### Left-continuous self-consistency Remark (Section 2.1) -/

section LeftContinuousRemark

variable {ι : Type*} [Fintype ι]

/-- For `t ≤ sup' X`, the left limit `leftLim (selfConsistentSurvival X D) t` coincides with
`leftLim (kaplanMeier X D) t`. -/
theorem leftLim_selfConsistentSurvival_le_sup' [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool) {t : ℝ}
    (ht : t ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    leftLim (selfConsistentSurvival X D) t = leftLim (kaplanMeier X D) t := by
  have htend : Tendsto (selfConsistentSurvival X D) (𝓝[<] t)
      (𝓝 (leftLim (kaplanMeier X D) t)) := by
    have hkm : Tendsto (kaplanMeier X D) (𝓝[<] t) (𝓝 (leftLim (kaplanMeier X D) t)) := by
      rw [leftLim_kaplanMeier]
      exact tendsto_kaplanMeier_nhdsLT X D t
    refine hkm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    exact (selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D (hs.trans_le ht)).symm
  exact leftLim_eq_of_tendsto htend

/-- For `sup' X < t`, the left limit `leftLim (selfConsistentSurvival X D) t` vanishes. -/
theorem leftLim_selfConsistentSurvival_gt_sup' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {t : ℝ} (ht : Finset.univ.sup' Finset.univ_nonempty X < t) :
    leftLim (selfConsistentSurvival X D) t = 0 := by
  have htend : Tendsto (selfConsistentSurvival X D) (𝓝[<] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have hS0 : naiveSurvival X s = 0 :=
      le_antisymm (not_lt.mp ((naiveSurvival_pos_iff_lt_sup' X s).not.mpr (not_lt.mpr hs.1.le)))
        (naiveSurvival_nonneg X s)
    exact (selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero D hS0).symm
  exact leftLim_eq_of_tendsto htend

private lemma atRiskCount_pos_of_le_sup' [Nonempty ι] (X : ι → ℝ) {u : ℝ}
    (hu : u ≤ Finset.univ.sup' Finset.univ_nonempty X) : 0 < atRiskCount X u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  rw [atRiskCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.trans hi.le⟩⟩

private lemma leftLim_censorKaplanMeier_eq_one_sub_sum {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool)
    (huntied : ∀ u : ℝ, eventCountAt X D u = 0 ∨ censorCountAt X D u = 0) (t : ℝ) :
    leftLim (censorKaplanMeier X D) t =
      1 - ∑ u ∈ (censorTimeFinset X D).filter (· < t),
        leftLim (censorKaplanMeier X D) u *
          ((censorCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
  let L : Finset ℝ := (censorTimeFinset X D).filter (· < t)
  rcases L.eq_empty_or_nonempty with hL | hL
  · rw [leftLim_censorKaplanMeier, show (censorTimeFinset X D).filter (· < t) = L from rfl, hL,
      Finset.prod_empty, Finset.sum_empty, sub_zero]
  · let s : ℝ := L.max' hL
    have hsL : s ∈ L := L.max'_mem hL
    have hsC : s ∈ censorTimeFinset X D := (Finset.mem_filter.mp hsL).1
    have hs_pos : 0 < s := censorTimeFinset_pos hX D s hsC
    have hfilt : (censorTimeFinset X D).filter (· ≤ s) = L := by
      ext u
      simp only [L, Finset.mem_filter]
      refine ⟨fun ⟨huC, hus⟩ ↦ ⟨huC, hus.trans_lt (Finset.mem_filter.mp hsL).2⟩,
        fun ⟨huC, hut⟩ ↦ ⟨huC, L.le_max' u (Finset.mem_filter.mpr ⟨huC, hut⟩)⟩⟩
    have hKeq : leftLim (censorKaplanMeier X D) t = censorKaplanMeier X D s := by
      rw [leftLim_censorKaplanMeier, censorKaplanMeier_def, hfilt]
    have hzero : ∀ u ∈ censorTimeFinset X D, u ≤ s → eventCountAt X D u = 0 := by
      intro u hu _
      have h1 : 1 ≤ censorCountAt X D u := one_le_censorCountAt_of_mem_censorTimeFinset hu
      rcases huntied u with hev0 | hc0
      · exact hev0
      · omega
    have hvol := censorKaplanMeier_eq_one_sub_integral_leftLim X D (fun i _ ↦ hX i) hs_pos.le hzero
    have hint :
        (∫ u in Ioc 0 s,
            leftLim (censorKaplanMeier X D) u *
              (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) =
          ∑ u ∈ L,
            leftLim (censorKaplanMeier X D) u *
              ((censorCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
      rw [integral_Ioc_censorMeasure_eq_sum_filter hX D
          (fun u ↦ leftLim (censorKaplanMeier X D) u * (atRiskCount X u : ℝ)⁻¹) s,
        hfilt]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hKeq, hvol, hint]

/-- Under strictly positive observed times and no coincident failure and censoring times,
`selfConsistentSurvival X D` satisfies Efron's left-continuous self-consistency equation
`IsLeftSelfConsistent` for every `t ≤ sup' X`. -/
theorem isLeftSelfConsistent_selfConsistentSurvival_of_untied [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool)
    (huntied : ∀ u : ℝ, eventCountAt X D u = 0 ∨ censorCountAt X D u = 0)
    {t : ℝ} (ht : t ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    IsLeftSelfConsistent X D (selfConsistentSurvival X D) t := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_eq : ∀ u ≤ M,
      (leftLim (kaplanMeier X D) u)⁻¹ =
        leftLim (censorKaplanMeier X D) u *
          ((Fintype.card ι : ℝ) / (atRiskCount X u : ℝ)) := by
    intro u hu
    have hgill := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D u
    have hy_ne : (atRiskCount X u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (atRiskCount_pos_of_le_sup' X hu).ne'
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      leftLim (kaplanMeier X D) u *
          (leftLim (censorKaplanMeier X D) u * ((Fintype.card ι : ℝ) / (atRiskCount X u : ℝ)))
          = (leftLim (kaplanMeier X D) u * leftLim (censorKaplanMeier X D) u) *
              ((Fintype.card ι : ℝ) / (atRiskCount X u : ℝ)) := by ring
      _ = ((atRiskCount X u : ℝ) / (Fintype.card ι : ℝ)) *
              ((Fintype.card ι : ℝ) / (atRiskCount X u : ℝ)) := by rw [← hgill]
      _ = 1 := by field_simp
  rw [isLeftSelfConsistent_def, leftLim_selfConsistentSurvival_le_sup' hX D ht,
    leftLim_naiveSurvival]
  have hsum_congr :
      (∑ i : ι,
          if D i = false ∧ X i < t then
            leftLim (kaplanMeier X D) t / leftLim (selfConsistentSurvival X D) (X i)
          else 0) =
        ∑ i : ι,
          if D i = false ∧ X i < t then
            leftLim (kaplanMeier X D) t / leftLim (kaplanMeier X D) (X i)
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [leftLim_selfConsistentSurvival_le_sup' hX D (Finset.le_sup' X (Finset.mem_univ i))]
    · rfl
  have hsum_fib := sum_filter_censor_eq_sum_censorTimeFinset X D (· < t)
    (fun u ↦ leftLim (kaplanMeier X D) t / leftLim (kaplanMeier X D) u)
  have hsum_K :
      (Fintype.card ι : ℝ)⁻¹ *
          ∑ u ∈ (censorTimeFinset X D).filter (· < t),
            (censorCountAt X D u : ℝ) *
              (leftLim (kaplanMeier X D) t / leftLim (kaplanMeier X D) u) =
        leftLim (kaplanMeier X D) t *
          ∑ u ∈ (censorTimeFinset X D).filter (· < t),
            leftLim (censorKaplanMeier X D) u *
              ((censorCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huC : u ∈ censorTimeFinset X D := (Finset.mem_filter.mp hu).1
    obtain ⟨i, _, rfl⟩ := mem_censorTimeFinset_iff.mp huC
    have hiM : X i ≤ M := Finset.le_sup' X (Finset.mem_univ i)
    rw [div_eq_mul_inv, hinv_eq (X i) hiM]
    field_simp
  have hK_vol := leftLim_censorKaplanMeier_eq_one_sub_sum hX D huntied t
  have hsum_val :
      (∑ u ∈ (censorTimeFinset X D).filter (· < t),
          leftLim (censorKaplanMeier X D) u *
            ((censorCountAt X D u : ℝ) / (atRiskCount X u : ℝ))) =
        1 - leftLim (censorKaplanMeier X D) t := by
    linarith [hK_vol]
  have hgill_t := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D t
  rw [hsum_congr, hsum_fib, hsum_K, hgill_t, hsum_val]
  ring

/-- Specialization of `isLeftSelfConsistent_selfConsistentSurvival_of_untied` when all observed
times `X i` are pairwise distinct (`Function.Injective X`). -/
theorem isLeftSelfConsistent_selfConsistentSurvival_of_injective [Nonempty ι] {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (hX_inj : Function.Injective X) (D : ι → Bool)
    {t : ℝ} (ht : t ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    IsLeftSelfConsistent X D (selfConsistentSurvival X D) t := by
  refine isLeftSelfConsistent_selfConsistentSurvival_of_untied hX D (fun u ↦ ?_) ht
  by_contra hnot
  rcases not_or.mp hnot with ⟨hev_ne, hc_ne⟩
  have hev_pos : 0 < eventCountAt X D u := Nat.pos_of_ne_zero hev_ne
  have hc_pos : 0 < censorCountAt X D u := Nat.pos_of_ne_zero hc_ne
  rw [eventCountAt_def, Finset.card_pos] at hev_pos
  rw [censorCountAt_def, eventCountAt_def, Finset.card_pos] at hc_pos
  obtain ⟨i, hi⟩ := hev_pos
  obtain ⟨j, hj⟩ := hc_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi hj
  have hij : i = j := hX_inj (hi.1.trans hj.1.symm)
  rw [hij, hj.2] at hi
  cases hi.2

end LeftContinuousRemark

end Papers.arxiv_2301_09020
