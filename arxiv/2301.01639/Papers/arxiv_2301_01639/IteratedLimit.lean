module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Multi-Parameter Iterated Convergence in Probability

This module develops outer-measure algebraic and distributional closure properties of convergence
in measure (`MeasureTheory.TendstoInMeasure`) together with the $N$-parameter iterated limit in
probability (`Papers.arxiv_2301_01639.IteratedTendstoInMeasure`) for random fields indexed by
$\mathbb{Z}^N$ and $\mathbb{N}^N$:

1. **Algebraic, Coordinatewise, and Distributional Closure of `TendstoInMeasure`**:
   measurability-free closure under constants, addition, negation, subtraction, scalar
   multiplication, finite sums, and finite coordinate tuples (`Fin n → ℝ`), preservation of
   `ProbabilityTheory.IdentDistrib` under convergence in probability, exponential boundary decay
   along `Filter.atBot` on `ℤ` for identically distributed sequences, and reindexing along
   `m : ℕ ↦ -(m : ℤ) - 1`.
2. **Multi-Parameter Iterated Limits in Probability (`IteratedTendstoInMeasure`)**:
   inductive definition of $\lim_{M_1 \to \infty} \dots \lim_{M_N \to \infty} S(M_1, \dots, M_N)$
   in probability, dimension-$0$/$1$/$2$ characterizations, almost-everywhere uniqueness and
   congruence, `AEMeasurable` inheritance, eventual stabilization, integer shift reindexing,
   algebraic closure, vanishing box-corner iterated limits (and coordinate-permuted variants),
   preservation of joint finite-dimensional distributions, and the absolute $L^1$ summability
   criterion.

## Main declarations

* `Papers.arxiv_2301_01639.tendstoInMeasure_const`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_add`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_neg`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_sub`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_const_mul`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_finset_sum`
* `Papers.arxiv_2301_01639.tendstoInMeasure_pi_iff`,
  `Papers.arxiv_2301_01639.identDistrib_of_tendstoInMeasure`
* `Papers.arxiv_2301_01639.tendstoInMeasure_exp_mul_atBot_of_identDistrib`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_neg_nat_sub_one_of_atBot`
* `Papers.arxiv_2301_01639.IteratedTendstoInMeasure`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_zero_iff`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_succ_iff`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_succ_of_forall`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_one_iff`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_two_iff`
* `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.ae_unique`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.congr`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.congr_left`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.congr_right`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.aemeasurable`
* `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_const`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.of_eventually`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_add_int_iff`
* `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.add`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.neg`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.sub`,
  `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.const_mul`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_finset_sum`
* `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_corner_eq_zero`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_perm_corner_eq_zero`
* `Papers.arxiv_2301_01639.identDistrib_pi_of_iteratedTendstoInMeasure`
* `Papers.arxiv_2301_01639.ae_summable_norm_of_summable_integral_norm`,
  `Papers.arxiv_2301_01639.ae_summable_of_summable_integral_norm`,
  `Papers.arxiv_2301_01639.integrable_tsum_of_summable_integral_norm`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_tsum_of_summable_integral_norm`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{defi:class}`, `\label{eq:glimitcondition}` ($N$-fold iterated limit in probability
    defining class $\mathcal{G}_{\Theta}$): `Papers.arxiv_2301_01639.IteratedTendstoInMeasure`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_two_iff`,
    `Papers.arxiv_2301_01639.IteratedTendstoInMeasure.ae_unique`.
  * `\label{rem:integrability}` ($L^1$ absolute summability implies convergence of the iterated
    series in probability): `Papers.arxiv_2301_01639.ae_summable_norm_of_summable_integral_norm`,
    `Papers.arxiv_2301_01639.integrable_tsum_of_summable_integral_norm`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_tsum_of_summable_integral_norm`.
  * `\label{theo:giff}` (exponential boundary vanishing as $m \to -\infty$ for stationary fields):
    `Papers.arxiv_2301_01639.tendstoInMeasure_exp_mul_atBot_of_identDistrib`,
    `Papers.arxiv_2301_01639.tendstoInMeasure_neg_nat_sub_one_of_atBot`.
  * `\label{theo:gchar1}` (vanishing boundary corners, shift reindexing, and equality in finite
    dimensional distribution across iterated limits in probability):
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_add_int_iff`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_corner_eq_zero`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_perm_corner_eq_zero`,
    `Papers.arxiv_2301_01639.identDistrib_of_tendstoInMeasure`,
    `Papers.arxiv_2301_01639.identDistrib_pi_of_iteratedTendstoInMeasure`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Algebraic, coordinatewise, and distributional closure of `TendstoInMeasure` -/

section TendstoInMeasureAlgebra

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A constant family of real-valued functions converges in measure to itself along any filter. -/
theorem tendstoInMeasure_const (P : Measure Ω) (l : Filter ι) (g : Ω → ℝ) :
    TendstoInMeasure P (fun _ ↦ g) l g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hempty : {ω : Ω | ε ≤ ‖g ω - g ω‖} = ∅ := by
    ext ω
    simp [not_le_of_gt hε]
  simpa only [hempty, measure_empty] using tendsto_const_nhds

/-- Pointwise addition of real-valued families preserves convergence in measure without
measurability assumptions. -/
theorem tendstoInMeasure_add {P : Measure Ω} {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ}
    {g₁ g₂ : Ω → ℝ} (h₁ : TendstoInMeasure P f₁ l g₁) (h₂ : TendstoInMeasure P f₂ l g₂) :
    TendstoInMeasure P (fun i ω ↦ f₁ i ω + f₂ i ω) l (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hsum :
      Tendsto (fun i ↦ P {ω | ε / 2 ≤ ‖f₁ i ω - g₁ ω‖} + P {ω | ε / 2 ≤ ‖f₂ i ω - g₂ ω‖})
        l (𝓝 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ by positivity) fun i ↦ ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hlt
  have htri : ‖(f₁ i ω + f₂ i ω) - (g₁ ω + g₂ ω)‖ ≤ ‖f₁ i ω - g₁ ω‖ + ‖f₂ i ω - g₂ ω‖ := by
    have heq : (f₁ i ω + f₂ i ω) - (g₁ ω + g₂ ω) = (f₁ i ω - g₁ ω) + (f₂ i ω - g₂ ω) := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith [hlt.1, hlt.2]

/-- Pointwise negation of a real-valued family preserves convergence in measure. -/
theorem tendstoInMeasure_neg {P : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ -f i ω) l (fun ω ↦ -g ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hset : ∀ i, {ω : Ω | ε ≤ ‖-f i ω - -g ω‖} = {ω : Ω | ε ≤ ‖f i ω - g ω‖} := by
    intro i
    ext ω
    simp only [Set.mem_ofPred_eq, neg_sub_neg, norm_sub_rev]
  simpa only [hset] using hf ε hε

/-- Pointwise subtraction of real-valued families preserves convergence in measure without
measurability assumptions. -/
theorem tendstoInMeasure_sub {P : Measure Ω} {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ}
    {g₁ g₂ : Ω → ℝ} (h₁ : TendstoInMeasure P f₁ l g₁) (h₂ : TendstoInMeasure P f₂ l g₂) :
    TendstoInMeasure P (fun i ω ↦ f₁ i ω - f₂ i ω) l (fun ω ↦ g₁ ω - g₂ ω) := by
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add h₁ (tendstoInMeasure_neg h₂)

/-- Multiplication by a real constant preserves convergence in measure without measurability
assumptions. -/
theorem tendstoInMeasure_const_mul {P : Measure Ω} {l : Filter ι} (c : ℝ)
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ c * f i ω) l (fun ω ↦ c * g ω) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_mul] using tendstoInMeasure_const P l (fun _ ↦ 0)
  · rw [tendstoInMeasure_iff_norm] at hf ⊢
    intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hset : ∀ i,
        {ω : Ω | ε ≤ ‖c * f i ω - c * g ω‖} = {ω : Ω | ε / |c| ≤ ‖f i ω - g ω‖} := by
      intro i
      ext ω
      simp only [Set.mem_ofPred_eq, ← mul_sub, norm_mul, Real.norm_eq_abs]
      rw [div_le_iff₀' hc_pos]
    simpa only [hset] using hf (ε / |c|) (div_pos hε hc_pos)

/-- Finite pointwise sums of real-valued families preserve convergence in measure without
measurability assumptions. -/
theorem tendstoInMeasure_finset_sum {κ : Type*} {P : Measure Ω} {l : Filter ι}
    {f : κ → ι → Ω → ℝ} {g : κ → Ω → ℝ} (s : Finset κ)
    (hf : ∀ k ∈ s, TendstoInMeasure P (f k) l (g k)) :
    TendstoInMeasure P (fun i ω ↦ ∑ k ∈ s, f k i ω) l (fun ω ↦ ∑ k ∈ s, g k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using tendstoInMeasure_const P l (fun _ ↦ 0)
  | insert a s ha ih =>
    have ha_lim : TendstoInMeasure P (f a) l (g a) := hf a (mem_insert_self a s)
    have hs_lim : TendstoInMeasure P (fun i ω ↦ ∑ k ∈ s, f k i ω) l (fun ω ↦ ∑ k ∈ s, g k ω) :=
      ih fun k hk ↦ hf k (mem_insert_of_mem hk)
    simpa only [sum_insert ha] using tendstoInMeasure_add ha_lim hs_lim

/-- Convergence in measure of an `ℝ^n`-valued family (`Fin n → ℝ` with the supremum norm) is
equivalent to coordinatewise convergence in measure. -/
theorem tendstoInMeasure_pi_iff {P : Measure Ω} {l : Filter ι} {n : ℕ}
    {F : Fin n → ι → Ω → ℝ} {G : Fin n → Ω → ℝ} :
    TendstoInMeasure P (fun i ω (k : Fin n) ↦ F k i ω) l (fun ω (k : Fin n) ↦ G k ω) ↔
      ∀ k : Fin n, TendstoInMeasure P (F k) l (G k) := by
  simp_rw [tendstoInMeasure_iff_norm]
  refine ⟨fun h k ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ by positivity) fun i ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (norm_le_pi_norm (fun k' ↦ F k' i ω - G k' ω) k)
  · have hsum_finset : ∀ s : Finset (Fin n),
        Tendsto (fun i ↦ ∑ k ∈ s, P {ω | ε ≤ ‖F k i ω - G k ω‖}) l (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [sum_empty] using tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [sum_insert ha]
        simpa using (h a ε hε).add ih
    have hsum : Tendsto (fun i ↦ ∑ k : Fin n, P {ω | ε ≤ ‖F k i ω - G k ω‖}) l (𝓝 0) :=
      hsum_finset Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ by positivity) fun i ↦ ?_
    have hsub : {ω : Ω | ε ≤ ‖(fun k ↦ F k i ω) - (fun k ↦ G k ω)‖} ⊆
        ⋃ k : Fin n, {ω : Ω | ε ≤ ‖F k i ω - G k ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hnorm : ‖(fun k ↦ F k i ω) - (fun k ↦ G k ω)‖ < ε :=
        (pi_norm_lt_iff hε).mpr hlt
      exact (not_le_of_gt hnorm) hω
    exact (measure_mono hsub).trans (measure_iUnion_fintype_le P _)

end TendstoInMeasureAlgebra

section TendstoInMeasureDistribution

/-- If two families `U` and `V` of random elements in a Borel normed group have the same
distribution at every index and converge in probability to `U₀` and `V₀` along a nontrivial
countably generated filter, then `U₀` and `V₀` are identically distributed. -/
theorem identDistrib_of_tendstoInMeasure {Ω ι E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {U V : ι → Ω → E} {U₀ V₀ : Ω → E}
    (hId : ∀ i, IdentDistrib (U i) (V i) P P)
    (hU : TendstoInMeasure P U l U₀) (hV : TendstoInMeasure P V l V₀) :
    IdentDistrib U₀ V₀ P P := by
  have hU_meas : ∀ i, AEMeasurable (U i) P := fun i ↦ (hId i).aemeasurable_fst
  have hV_meas : ∀ i, AEMeasurable (V i) P := fun i ↦ (hId i).aemeasurable_snd
  have hU₀_meas : AEMeasurable U₀ P := hU.aemeasurable hU_meas
  have hV₀_meas : AEMeasurable V₀ P := hV.aemeasurable hV_meas
  have hU_dist : TendstoInDistribution U l U₀ (fun _ ↦ P) P := hU.tendstoInDistribution hU_meas
  have hV_dist : TendstoInDistribution V l V₀ (fun _ ↦ P) P := hV.tendstoInDistribution hV_meas
  have hVU₀_dist : TendstoInDistribution V l U₀ (fun _ ↦ P) P := by
    refine ⟨hV_meas, hU₀_meas, ?_⟩
    have hseq :
        (fun n ↦ (⟨P.map (V n), inferInstance⟩ : ProbabilityMeasure E)) =
        (fun n ↦ ⟨P.map (U n), inferInstance⟩) := by
      ext1 n
      exact Subtype.ext (hId n).map_eq.symm
    rw [hseq]
    exact hU_dist.tendsto
  exact ⟨hU₀_meas, hV₀_meas, tendstoInDistribution_unique V hVU₀_dist hV_dist⟩

private lemma tendsto_measure_norm_ge_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) :
    Tendsto (fun R : ℝ ↦ P {ω | R ≤ ‖X₀ ω‖}) Filter.atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ≤ ‖X₀ ω‖}
  have hanti : Antitone A := by
    intro m n hmn ω hω
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    exact le_trans (Nat.cast_le.mpr hmn) hω
  have hnull : ∀ n, NullMeasurableSet (A n) P := fun n ↦
    nullMeasurableSet_le aemeasurable_const hX₀.norm
  have hinter : ⋂ n : ℕ, A n = ∅ := by
    ext ω
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_nat_gt ‖X₀ ω‖
  have hnat : Tendsto (fun n : ℕ ↦ P (A n)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, hinter, measure_empty] using
      tendsto_measure_iInter_atTop hnull hanti ⟨0, measure_ne_top P _⟩
  have hcomp : Tendsto (fun R : ℝ ↦ P (A ⌊R⌋₊)) Filter.atTop (𝓝 0) :=
    hnat.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
    (fun _ ↦ by positivity) ?_
  intro R
  by_cases hR : 0 ≤ R
  · exact measure_mono fun ω hω ↦ le_trans (Nat.floor_le hR) hω
  · push Not at hR
    have hfloor : ⌊R⌋₊ = 0 := Nat.floor_of_nonpos hR.le
    exact measure_mono fun ω _ ↦ by simp [A, hfloor]

/-- If a `ℤ`-indexed sequence of real random variables `X m` has a common marginal distribution
`X₀` and `θ > 0`, then `e^{m θ} X_m` converges in probability to `0` as `m → -∞`. -/
theorem tendstoInMeasure_exp_mul_atBot_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 < θ) {X : ℤ → Ω → ℝ}
    {X₀ : Ω → ℝ} (hId : ∀ m : ℤ, IdentDistrib (X m) X₀ P P) :
    TendstoInMeasure P (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * θ) * X m ω) Filter.atBot 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hmeas_eq : ∀ m : ℤ,
      P {ω | ε ≤ ‖Real.exp ((m : ℝ) * θ) * X m ω - 0‖} =
        P {ω | ε * Real.exp (-((m : ℝ) * θ)) ≤ ‖X₀ ω‖} := by
    intro m
    have hset :
        {ω : Ω | ε ≤ ‖Real.exp ((m : ℝ) * θ) * X m ω - 0‖} =
          (fun ω ↦ ‖X m ω‖) ⁻¹' Set.Ici (ε * Real.exp (-((m : ℝ) * θ))) := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Set.mem_preimage, Set.mem_Ici, Real.exp_neg]
      rw [mul_inv_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    rw [hset, (hId m).norm.measure_mem_eq measurableSet_Ici]
    rfl
  dsimp only [Pi.zero_apply]
  simp_rw [hmeas_eq]
  have hneg : Tendsto (fun m : ℤ ↦ -((m : ℝ) * θ)) Filter.atBot Filter.atTop := by
    have hcast : Tendsto (fun m : ℤ ↦ -(m : ℝ)) Filter.atBot Filter.atTop := by
      refine tendsto_atTop.mpr fun B ↦ eventually_atBot.mpr ⟨-⌈B⌉, fun m hm ↦ ?_⟩
      have hm' : (m : ℝ) ≤ ((-⌈B⌉ : ℤ) : ℝ) := Int.cast_le.mpr hm
      push_cast at hm'
      linarith [Int.le_ceil B]
    convert hcast.atTop_mul_const hθ using 1
    ext m
    ring
  have hR : Tendsto (fun m : ℤ ↦ ε * Real.exp (-((m : ℝ) * θ))) Filter.atBot Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hε (Real.tendsto_exp_atTop.comp hneg)
  exact (tendsto_measure_norm_ge_atTop (hId 0).aemeasurable_snd).comp hR

/-- If a `ℤ`-indexed family `f` converges in measure to `g` along `Filter.atBot`, then its
negative-integer reindexing `m : ℕ ↦ f (-(m : ℤ) - 1)` converges in measure to `g` along
`Filter.atTop`. -/
theorem tendstoInMeasure_neg_nat_sub_one_of_atBot {Ω E : Type*} [MeasurableSpace Ω] [EDist E]
    {P : Measure Ω} {f : ℤ → Ω → E} {g : Ω → E}
    (hf : TendstoInMeasure P f Filter.atBot g) :
    TendstoInMeasure P (fun m : ℕ ↦ f (-(m : ℤ) - 1)) Filter.atTop g := by
  have hidx : Tendsto (fun m : ℕ ↦ -(m : ℤ) - 1) Filter.atTop Filter.atBot :=
    tendsto_atTop_atBot.mpr fun b ↦ ⟨(-b).toNat, fun m hm ↦ by omega⟩
  exact hf.comp hidx

end TendstoInMeasureDistribution

/-! ### 2. Multi-parameter iterated convergence in probability (`IteratedTendstoInMeasure`) -/

/-- Literal $N$-fold iterated convergence in measure
$\lim_{M_1 \to \infty} \dots \lim_{M_N \to \infty} S(M_1, \dots, M_N) = L$ along `Filter.atTop` on
each coordinate: for $N = 0$, $S(!\text{[]})$ agrees $P$-almost everywhere with $L$; for $N + 1$,
there exists a sequence $Y : \mathbb{N} \to \Omega \to \mathbb{R}$ such that for all sufficiently
large $M_1$, the $N$-fold iterated limit of $S(M_1, \cdot)$ is $Y(M_1)$, and $Y(M_1)$ converges in
$P$-measure to $L$ as $M_1 \to \infty$. -/
def IteratedTendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    {N : ℕ} → ((Fin N → ℕ) → Ω → ℝ) → (Ω → ℝ) → Prop
  | 0, S, L => S ![] =ᵐ[P] L
  | _ + 1, S, L =>
      ∃ Y : ℕ → Ω → ℝ,
        (∀ᶠ M₁ : ℕ in Filter.atTop,
          IteratedTendstoInMeasure P (fun M_tail ↦ S (Fin.cons M₁ M_tail)) (Y M₁)) ∧
        TendstoInMeasure P Y Filter.atTop L

section IteratedTendstoInMeasureAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Zero-parameter iterated convergence in measure reduces to almost-everywhere equality at the
empty tuple `![]`. -/
@[simp, grind =]
theorem iteratedTendstoInMeasure_zero_iff {P : Measure Ω}
    {S : (Fin 0 → ℕ) → Ω → ℝ} {L : Ω → ℝ} :
    IteratedTendstoInMeasure P S L ↔ S ![] =ᵐ[P] L :=
  Iff.rfl

/-- Successor-dimension characterization of `IteratedTendstoInMeasure`: eventual inner `N`-fold
iterated convergence to an intermediate sequence `Y` together with outer convergence of `Y` to `L`
in measure along `Filter.atTop`. -/
theorem iteratedTendstoInMeasure_succ_iff {P : Measure Ω} {N : ℕ}
    {S : (Fin (N + 1) → ℕ) → Ω → ℝ} {L : Ω → ℝ} :
    IteratedTendstoInMeasure P S L ↔
      ∃ Y : ℕ → Ω → ℝ,
        (∀ᶠ M₁ : ℕ in Filter.atTop,
          IteratedTendstoInMeasure P (fun M_tail ↦ S (Fin.cons M₁ M_tail)) (Y M₁)) ∧
        TendstoInMeasure P Y Filter.atTop L :=
  Iff.rfl

/-- Sufficient condition for `(N + 1)`-parameter iterated convergence in measure when the inner
`N`-fold iterated limit exists for every `M₁ : ℕ`. -/
theorem iteratedTendstoInMeasure_succ_of_forall {P : Measure Ω} {N : ℕ}
    {S : (Fin (N + 1) → ℕ) → Ω → ℝ} {Y : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hY : ∀ M₁ : ℕ, IteratedTendstoInMeasure P (fun M_tail ↦ S (Fin.cons M₁ M_tail)) (Y M₁))
    (hlim : TendstoInMeasure P Y Filter.atTop L) :
    IteratedTendstoInMeasure P S L :=
  ⟨Y, Eventually.of_forall hY, hlim⟩

/-- One-parameter iterated convergence in measure coincides with ordinary convergence in measure
along `Filter.atTop`. -/
theorem iteratedTendstoInMeasure_one_iff {P : Measure Ω}
    {S : (Fin 1 → ℕ) → Ω → ℝ} {L : Ω → ℝ} :
    IteratedTendstoInMeasure P S L ↔
      TendstoInMeasure P (fun M₁ ↦ S ![M₁]) Filter.atTop L := by
  have hcons : ∀ M₁ : ℕ, Fin.cons M₁ (![] : Fin 0 → ℕ) = ![M₁] := fun M₁ ↦ by
    ext i
    fin_cases i
    rfl
  rw [iteratedTendstoInMeasure_succ_iff]
  simp_rw [iteratedTendstoInMeasure_zero_iff, hcons]
  refine ⟨?_, fun h ↦ ⟨fun M₁ ↦ S ![M₁], Eventually.of_forall fun _ ↦ EventuallyEq.rfl, h⟩⟩
  rintro ⟨Y, hY, hlim⟩
  exact hlim.congr' (hY.mono fun _ hM ↦ hM.symm) EventuallyEq.rfl

/-- Two-parameter iterated convergence in measure unfolds to inner convergence in measure along
the second index followed by outer convergence in measure along the first index. -/
theorem iteratedTendstoInMeasure_two_iff {P : Measure Ω}
    {S : (Fin 2 → ℕ) → Ω → ℝ} {L : Ω → ℝ} :
    IteratedTendstoInMeasure P S L ↔
      ∃ Y : ℕ → Ω → ℝ,
        (∀ᶠ M₁ : ℕ in Filter.atTop,
          TendstoInMeasure P (fun M₂ ↦ S ![M₁, M₂]) Filter.atTop (Y M₁)) ∧
        TendstoInMeasure P Y Filter.atTop L := by
  have hcons : ∀ M₁ M₂ : ℕ, Fin.cons M₁ ![M₂] = ![M₁, M₂] := fun M₁ M₂ ↦ by
    ext i
    fin_cases i <;> rfl
  rw [iteratedTendstoInMeasure_succ_iff]
  simp_rw [iteratedTendstoInMeasure_one_iff, hcons]

/-- The $N$-fold iterated limit in measure of a family `S` is almost everywhere unique. -/
theorem IteratedTendstoInMeasure.ae_unique {P : Measure Ω} {N : ℕ}
    {S : (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (h₁ : IteratedTendstoInMeasure P S L₁) (h₂ : IteratedTendstoInMeasure P S L₂) :
    L₁ =ᵐ[P] L₂ := by
  induction N generalizing L₁ L₂ with
  | zero =>
    exact h₁.symm.trans h₂
  | succ N ih =>
    obtain ⟨Y₁, hY₁, hlim₁⟩ := h₁
    obtain ⟨Y₂, hY₂, hlim₂⟩ := h₂
    have hY_eq : ∀ᶠ M₁ : ℕ in Filter.atTop, Y₁ M₁ =ᵐ[P] Y₂ M₁ :=
      (hY₁.and hY₂).mono fun M₁ ⟨hM₁, hM₂⟩ ↦ ih hM₁ hM₂
    exact tendstoInMeasure_ae_unique (hlim₁.congr' hY_eq EventuallyEq.rfl) hlim₂

/-- Iterated convergence in measure is invariant under almost-everywhere modification of the
indexed family and the limit. -/
theorem IteratedTendstoInMeasure.congr {P : Measure Ω} {N : ℕ}
    {S₁ S₂ : (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (hS : ∀ M, S₁ M =ᵐ[P] S₂ M) (hL : L₁ =ᵐ[P] L₂)
    (h : IteratedTendstoInMeasure P S₁ L₁) :
    IteratedTendstoInMeasure P S₂ L₂ := by
  induction N generalizing L₁ L₂ with
  | zero =>
    exact (hS ![]).symm.trans (h.trans hL)
  | succ N ih =>
    obtain ⟨Y, hY, hlim⟩ := h
    exact ⟨Y, hY.mono fun M₁ hM₁ ↦ ih (fun M_tail ↦ hS (Fin.cons M₁ M_tail)) EventuallyEq.rfl hM₁,
      hlim.congr_right hL⟩

/-- Left almost-everywhere congruence for `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.congr_left {P : Measure Ω} {N : ℕ}
    {S₁ S₂ : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (hS : ∀ M, S₁ M =ᵐ[P] S₂ M) (h : IteratedTendstoInMeasure P S₁ L) :
    IteratedTendstoInMeasure P S₂ L :=
  h.congr hS EventuallyEq.rfl

/-- Right almost-everywhere congruence for `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.congr_right {P : Measure Ω} {N : ℕ}
    {S : (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (hL : L₁ =ᵐ[P] L₂) (h : IteratedTendstoInMeasure P S L₁) :
    IteratedTendstoInMeasure P S L₂ :=
  h.congr (fun _ ↦ EventuallyEq.rfl) hL

/-- The iterated limit in measure of a family of `AEMeasurable` functions is `AEMeasurable`. -/
theorem IteratedTendstoInMeasure.aemeasurable {P : Measure Ω} {N : ℕ}
    {S : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (hS : ∀ M, AEMeasurable (S M) P) (h : IteratedTendstoInMeasure P S L) :
    AEMeasurable L P := by
  induction N generalizing L with
  | zero =>
    exact (hS ![]).congr h
  | succ N ih =>
    obtain ⟨Y, hY, hlim⟩ := h
    obtain ⟨K, hK⟩ := eventually_atTop.mp hY
    have hY_meas : ∀ m : ℕ, AEMeasurable (Y (m + K)) P := fun m ↦
      ih (fun M_tail ↦ hS (Fin.cons (m + K) M_tail)) (hK (m + K) (Nat.le_add_left K m))
    have hlim_shift : TendstoInMeasure P (fun m : ℕ ↦ Y (m + K)) Filter.atTop L :=
      hlim.comp (tendsto_add_atTop_nat K)
    exact hlim_shift.aemeasurable hY_meas

/-- A constant multi-indexed family converges to itself in the iterated sense. -/
theorem iteratedTendstoInMeasure_const (P : Measure Ω) {N : ℕ} (L : Ω → ℝ) :
    IteratedTendstoInMeasure P (fun (_ : Fin N → ℕ) ↦ L) L := by
  induction N with
  | zero => exact EventuallyEq.rfl
  | succ N ih =>
    exact iteratedTendstoInMeasure_succ_of_forall (fun _ ↦ ih)
      (tendstoInMeasure_const P Filter.atTop L)

/-- A multi-indexed family that eventually agrees almost everywhere with `L` on an orthant
`{M | ∀ l, M₀ l ≤ M l}` has iterated limit `L` in measure. -/
theorem IteratedTendstoInMeasure.of_eventually {P : Measure Ω} {N : ℕ}
    {S : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (h : ∃ M₀ : Fin N → ℕ, ∀ M : Fin N → ℕ, (∀ l : Fin N, M₀ l ≤ M l) → S M =ᵐ[P] L) :
    IteratedTendstoInMeasure P S L := by
  induction N with
  | zero =>
    obtain ⟨M₀, hM₀⟩ := h
    exact hM₀ ![] fun l ↦ Fin.elim0 l
  | succ N ih =>
    obtain ⟨M₀, hM₀⟩ := h
    refine ⟨fun _ ↦ L, ?_, tendstoInMeasure_const P Filter.atTop L⟩
    filter_upwards [Ici_mem_atTop (M₀ 0)] with M₁ hM₁
    refine ih ⟨Fin.tail M₀, fun M_tail htail ↦ hM₀ (Fin.cons M₁ M_tail) ?_⟩
    intro l
    refine Fin.cases hM₁ (fun i ↦ ?_) l
    simpa [Fin.tail] using htail i

private lemma iteratedTendstoInMeasure_of_add_int {P : Measure Ω} {N : ℕ} (t : Fin N → ℤ)
    {S T : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (hST : ∀ M K : Fin N → ℕ, (∀ l : Fin N, (K l : ℤ) = t l + (M l : ℤ)) → T K =ᵐ[P] S M)
    (hS : IteratedTendstoInMeasure P S L) :
    IteratedTendstoInMeasure P T L := by
  induction N generalizing L with
  | zero =>
    have heq : T ![] =ᵐ[P] S ![] := hST ![] ![] fun l ↦ Fin.elim0 l
    exact heq.trans hS
  | succ N ih =>
    obtain ⟨Y, hY, hlim⟩ := hS
    obtain ⟨B, hB⟩ := eventually_atTop.mp hY
    let Y' : ℕ → Ω → ℝ := fun K₁ ↦ Y ((K₁ : ℤ) - t 0).toNat
    have hidx : Tendsto (fun K₁ : ℕ ↦ ((K₁ : ℤ) - t 0).toNat) Filter.atTop Filter.atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨(t 0 + (b : ℤ)).toNat, fun K₁ hK₁ ↦ ?_⟩
      omega
    refine ⟨Y', ?_, hlim.comp hidx⟩
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hidx.eventually (Ici_mem_atTop B))
    refine eventually_atTop.mpr ⟨max K₀ (t 0).toNat, fun K₁ hK₁ ↦ ?_⟩
    have hK₁_B : B ≤ ((K₁ : ℤ) - t 0).toNat := hK₀ K₁ ((le_max_left _ _).trans hK₁)
    have hK₁_t : t 0 ≤ (K₁ : ℤ) := by
      have hle : (t 0).toNat ≤ K₁ := (le_max_right _ _).trans hK₁
      omega
    have hcast : (((K₁ : ℤ) - t 0).toNat : ℤ) = (K₁ : ℤ) - t 0 := Int.toNat_of_nonneg (by omega)
    refine ih (Fin.tail t) (fun M_tail K_tail htail ↦ ?_) (hB _ hK₁_B)
    refine hST (Fin.cons ((K₁ : ℤ) - t 0).toNat M_tail) (Fin.cons K₁ K_tail) fun l ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · simp only [Fin.cons_zero]
      omega
    · simpa [Fin.tail] using htail i

/-- Integer shift invariance of `IteratedTendstoInMeasure`: if `T K =ᵐ[P] S M` whenever
`K l = t l + M l` coordinatewise in `ℤ`, then `S` and `T` have the same iterated limits in
measure. -/
theorem iteratedTendstoInMeasure_add_int_iff {P : Measure Ω} {N : ℕ} (t : Fin N → ℤ)
    {S T : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (hST : ∀ M K : Fin N → ℕ, (∀ l : Fin N, (K l : ℤ) = t l + (M l : ℤ)) → T K =ᵐ[P] S M) :
    IteratedTendstoInMeasure P S L ↔ IteratedTendstoInMeasure P T L := by
  refine ⟨iteratedTendstoInMeasure_of_add_int t hST,
    iteratedTendstoInMeasure_of_add_int (-t) fun K M hMK ↦ ?_⟩
  refine (hST M K fun l ↦ ?_).symm
  have hl := hMK l
  simp only [Pi.neg_apply] at hl
  omega

/-- Pointwise addition preserves `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.add {P : Measure Ω} {N : ℕ}
    {S₁ S₂ : (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (h₁ : IteratedTendstoInMeasure P S₁ L₁) (h₂ : IteratedTendstoInMeasure P S₂ L₂) :
    IteratedTendstoInMeasure P (fun M ω ↦ S₁ M ω + S₂ M ω) (fun ω ↦ L₁ ω + L₂ ω) := by
  induction N generalizing L₁ L₂ with
  | zero =>
    exact EventuallyEq.add h₁ h₂
  | succ N ih =>
    obtain ⟨Y₁, hY₁, hlim₁⟩ := h₁
    obtain ⟨Y₂, hY₂, hlim₂⟩ := h₂
    exact ⟨fun M₁ ω ↦ Y₁ M₁ ω + Y₂ M₁ ω,
      (hY₁.and hY₂).mono fun M₁ ⟨hM₁, hM₂⟩ ↦ ih hM₁ hM₂,
      tendstoInMeasure_add hlim₁ hlim₂⟩

/-- Pointwise negation preserves `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.neg {P : Measure Ω} {N : ℕ}
    {S : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (h : IteratedTendstoInMeasure P S L) :
    IteratedTendstoInMeasure P (fun M ω ↦ -S M ω) (fun ω ↦ -L ω) := by
  induction N generalizing L with
  | zero =>
    exact EventuallyEq.neg h
  | succ N ih =>
    obtain ⟨Y, hY, hlim⟩ := h
    exact ⟨fun M₁ ω ↦ -Y M₁ ω, hY.mono fun _ hM₁ ↦ ih hM₁, tendstoInMeasure_neg hlim⟩

/-- Pointwise subtraction preserves `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.sub {P : Measure Ω} {N : ℕ}
    {S₁ S₂ : (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (h₁ : IteratedTendstoInMeasure P S₁ L₁) (h₂ : IteratedTendstoInMeasure P S₂ L₂) :
    IteratedTendstoInMeasure P (fun M ω ↦ S₁ M ω - S₂ M ω) (fun ω ↦ L₁ ω - L₂ ω) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication by a real constant preserves `IteratedTendstoInMeasure`. -/
theorem IteratedTendstoInMeasure.const_mul {P : Measure Ω} {N : ℕ} (c : ℝ)
    {S : (Fin N → ℕ) → Ω → ℝ} {L : Ω → ℝ}
    (h : IteratedTendstoInMeasure P S L) :
    IteratedTendstoInMeasure P (fun M ω ↦ c * S M ω) (fun ω ↦ c * L ω) := by
  induction N generalizing L with
  | zero =>
    exact h.const_smul c
  | succ N ih =>
    obtain ⟨Y, hY, hlim⟩ := h
    exact ⟨fun M₁ ω ↦ c * Y M₁ ω, hY.mono fun _ hM₁ ↦ ih hM₁, tendstoInMeasure_const_mul c hlim⟩

/-- Finite pointwise sums preserve `IteratedTendstoInMeasure`. -/
theorem iteratedTendstoInMeasure_finset_sum {κ : Type*} {P : Measure Ω} {N : ℕ}
    {S : κ → (Fin N → ℕ) → Ω → ℝ} {L : κ → Ω → ℝ} (s : Finset κ)
    (h : ∀ k ∈ s, IteratedTendstoInMeasure P (S k) (L k)) :
    IteratedTendstoInMeasure P (fun M ω ↦ ∑ k ∈ s, S k M ω) (fun ω ↦ ∑ k ∈ s, L k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using iteratedTendstoInMeasure_const P (fun _ ↦ 0)
  | insert a s ha ih =>
    have ha_lim := h a (mem_insert_self a s)
    have hs_lim := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    simpa only [sum_insert ha] using ha_lim.add hs_lim

/-! ### 3. Vanishing box-corner iterated limits -/

/-- If a random field `U` on `ℤ^N` vanishes in measure along every single-coordinate limit toward
`-∞` (holding all other `N - 1` coordinates fixed), then for every nonzero corner selector
`ε : Fin N → Fin 2`, the `N`-fold iterated limit of `U` at the corner sending coordinates with
`ε l ≠ 0` to `-M l - 1` (and keeping coordinates with `ε l = 0` at `t l`) is `0`. -/
theorem iteratedTendstoInMeasure_corner_eq_zero {P : Measure Ω} {N : ℕ}
    (U : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ε : Fin N → Fin 2) (hε : ε ≠ 0)
    (hvanish : ∀ (j : Fin N) (u : Fin N → ℤ),
      TendstoInMeasure P (fun m : ℕ ↦ U (Function.update u j (-(m : ℤ) - 1))) Filter.atTop 0) :
    IteratedTendstoInMeasure P
      (fun M ω ↦ U (fun l ↦ if (ε l : ℕ) = 0 then t l else -(M l : ℤ) - 1) ω) 0 := by
  induction N with
  | zero =>
    exact absurd (Subsingleton.elim ε 0) hε
  | succ N ih =>
    by_cases htail : Fin.tail ε = 0
    · have hε0 : (ε 0 : ℕ) ≠ 0 := by
        intro h0
        apply hε
        ext l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simpa using h0
        · simpa [Fin.tail] using congr_fun htail i
      refine iteratedTendstoInMeasure_succ_of_forall
        (Y := fun M₁ ↦ U (Function.update t 0 (-(M₁ : ℤ) - 1))) (fun M₁ ↦ ?_) (hvanish 0 t)
      have hconst : ∀ M_tail : Fin N → ℕ,
          (fun l : Fin (N + 1) ↦
              if (ε l : ℕ) = 0 then t l
              else -((Fin.cons (α := fun _ ↦ ℕ) M₁ M_tail) l : ℤ) - 1) =
            Function.update t 0 (-(M₁ : ℤ) - 1) := by
        intro M_tail
        ext l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simp [hε0]
        · have hi : ε i.succ = 0 := by simpa [Fin.tail] using congr_fun htail i
          simp [hi]
      simpa only [hconst] using
        iteratedTendstoInMeasure_const P (U (Function.update t 0 (-(M₁ : ℤ) - 1)))
    · refine iteratedTendstoInMeasure_succ_of_forall (Y := fun _ ↦ 0) (fun M₁ ↦ ?_)
        (tendstoInMeasure_const P Filter.atTop 0)
      let c : ℤ := if (ε 0 : ℕ) = 0 then t 0 else -(M₁ : ℤ) - 1
      let U' : (Fin N → ℤ) → Ω → ℝ := fun u_tail ↦ U (Fin.cons c u_tail)
      have hU'_vanish : ∀ (j : Fin N) (u_tail : Fin N → ℤ),
          TendstoInMeasure P
            (fun m : ℕ ↦ U' (Function.update u_tail j (-(m : ℤ) - 1))) Filter.atTop 0 := by
        intro j u_tail
        have hupd : ∀ m : ℕ,
            Fin.cons (α := fun _ ↦ ℤ) c (Function.update u_tail j (-(m : ℤ) - 1)) =
              Function.update (β := fun _ ↦ ℤ)
                (Fin.cons (α := fun _ ↦ ℤ) c u_tail) j.succ (-(m : ℤ) - 1) := by
          intro m
          ext l
          refine Fin.cases ?_ (fun i ↦ ?_) l
          · simp only [Fin.cons_zero]
            rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
          · by_cases hij : i = j
            · subst hij
              simp
            · have hsucc : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
              simp [hij, hsucc]
        simpa only [U', hupd] using hvanish j.succ (Fin.cons c u_tail)
      have heq : ∀ M_tail : Fin N → ℕ,
          (fun l : Fin (N + 1) ↦
              if (ε l : ℕ) = 0 then t l
              else -((Fin.cons (α := fun _ ↦ ℕ) M₁ M_tail) l : ℤ) - 1) =
            Fin.cons (α := fun _ ↦ ℤ) c (fun i : Fin N ↦
              if (Fin.tail ε i : ℕ) = 0 then Fin.tail t i else -(M_tail i : ℤ) - 1) := by
        intro M_tail
        ext l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simp [c]
        · simp [Fin.tail]
      simpa only [heq] using ih U' (Fin.tail t) (Fin.tail ε) htail hU'_vanish

/-- Coordinate-permuted version of `iteratedTendstoInMeasure_corner_eq_zero`: permuting the limit
indices `M` by any `σ : Equiv.Perm (Fin N)` preserves vanishing of every nonzero box-corner
iterated limit. -/
theorem iteratedTendstoInMeasure_perm_corner_eq_zero {P : Measure Ω} {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (U : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ)
    (ε : Fin N → Fin 2) (hε : ε ≠ 0)
    (hvanish : ∀ (j : Fin N) (u : Fin N → ℤ),
      TendstoInMeasure P (fun m : ℕ ↦ U (Function.update u j (-(m : ℤ) - 1))) Filter.atTop 0) :
    IteratedTendstoInMeasure P
      (fun M ω ↦ U (fun l ↦ if (ε l : ℕ) = 0 then t l else -(M (σ l) : ℤ) - 1) ω) 0 := by
  let U' : (Fin N → ℤ) → Ω → ℝ := fun u' ↦ U (fun l ↦ u' (σ l))
  let t' : Fin N → ℤ := fun k ↦ t (σ.symm k)
  let ε' : Fin N → Fin 2 := fun k ↦ ε (σ.symm k)
  have hε' : ε' ≠ 0 := by
    intro h0
    apply hε
    ext l
    simpa [ε'] using congr_fun h0 (σ l)
  have hvanish' : ∀ (j : Fin N) (u' : Fin N → ℤ),
      TendstoInMeasure P (fun m : ℕ ↦ U' (Function.update u' j (-(m : ℤ) - 1))) Filter.atTop 0 := by
    intro j u'
    have hupd : ∀ m : ℕ,
        (fun l ↦ Function.update u' j (-(m : ℤ) - 1) (σ l)) =
          Function.update (fun l ↦ u' (σ l)) (σ.symm j) (-(m : ℤ) - 1) := by
      intro m
      ext l
      by_cases hl : l = σ.symm j
      · subst hl
        simp
      · have hσl : σ l ≠ j := fun h ↦ hl (by simpa using congr_arg σ.symm h)
        simp [hl, hσl]
    simpa only [U', hupd] using hvanish (σ.symm j) (fun l ↦ u' (σ l))
  have hmain := iteratedTendstoInMeasure_corner_eq_zero U' t' ε' hε' hvanish'
  simpa only [U', t', ε', Equiv.symm_apply_apply] using hmain

/-! ### 4. Joint finite-dimensional distribution preservation across iterated limits -/

/-- If two `n`-tuples of `N`-indexed random variables `(S₁ k M)_{k < n}` and `(S₂ k M)_{k < n}`
have the same joint distribution for every multi-index `M : Fin N → ℕ` and each coordinate
converges in the `N`-fold iterated sense to `L₁ k` and `L₂ k`, respectively, then the limiting
`n`-tuples `(L₁ k)_{k < n}` and `(L₂ k)_{k < n}` have the same joint distribution. -/
theorem identDistrib_pi_of_iteratedTendstoInMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} {S₁ S₂ : Fin n → (Fin N → ℕ) → Ω → ℝ} {L₁ L₂ : Fin n → Ω → ℝ}
    (hId : ∀ M : Fin N → ℕ, IdentDistrib (fun ω k ↦ S₁ k M ω) (fun ω k ↦ S₂ k M ω) P P)
    (hL₁ : ∀ k : Fin n, IteratedTendstoInMeasure P (S₁ k) (L₁ k))
    (hL₂ : ∀ k : Fin n, IteratedTendstoInMeasure P (S₂ k) (L₂ k)) :
    IdentDistrib (fun ω k ↦ L₁ k ω) (fun ω k ↦ L₂ k ω) P P := by
  induction N generalizing L₁ L₂ with
  | zero =>
    have hae₁ : (fun ω k ↦ S₁ k ![] ω) =ᵐ[P] (fun ω k ↦ L₁ k ω) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      have hall : ∀ᵐ ω ∂P, ∀ k : Fin n, S₁ k ![] ω = L₁ k ω :=
        Filter.eventually_all.mpr fun k ↦ hL₁ k
      exact ⟨_, hall, fun _ hω ↦ funext hω⟩
    have hae₂ : (fun ω k ↦ S₂ k ![] ω) =ᵐ[P] (fun ω k ↦ L₂ k ω) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      have hall : ∀ᵐ ω ∂P, ∀ k : Fin n, S₂ k ![] ω = L₂ k ω :=
        Filter.eventually_all.mpr fun k ↦ hL₂ k
      exact ⟨_, hall, fun _ hω ↦ funext hω⟩
    exact (IdentDistrib.of_ae_eq (hId ![]).aemeasurable_fst hae₁).symm.trans
      ((hId ![]).trans (IdentDistrib.of_ae_eq (hId ![]).aemeasurable_snd hae₂))
  | succ N ih =>
    choose Y₁ hY₁ hlim₁ using hL₁
    choose Y₂ hY₂ hlim₂ using hL₂
    have hev : ∀ᶠ M₁ : ℕ in Filter.atTop, ∀ k : Fin n,
        IteratedTendstoInMeasure P (fun M_tail ↦ S₁ k (Fin.cons M₁ M_tail)) (Y₁ k M₁) ∧
          IteratedTendstoInMeasure P (fun M_tail ↦ S₂ k (Fin.cons M₁ M_tail)) (Y₂ k M₁) :=
      Filter.eventually_all.mpr fun k ↦ (hY₁ k).and (hY₂ k)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have hY_Id : ∀ m : ℕ,
        IdentDistrib (fun ω k ↦ Y₁ k (m + K) ω) (fun ω k ↦ Y₂ k (m + K) ω) P P := by
      intro m
      exact ih (fun M_tail ↦ hId (Fin.cons (m + K) M_tail))
        (fun k ↦ (hK (m + K) (Nat.le_add_left K m) k).1)
        (fun k ↦ (hK (m + K) (Nat.le_add_left K m) k).2)
    have hpi₁ :
        TendstoInMeasure P (fun m ω (k : Fin n) ↦ Y₁ k (m + K) ω) Filter.atTop
          (fun ω (k : Fin n) ↦ L₁ k ω) :=
      tendstoInMeasure_pi_iff.mpr fun k ↦ (hlim₁ k).comp (tendsto_add_atTop_nat K)
    have hpi₂ :
        TendstoInMeasure P (fun m ω (k : Fin n) ↦ Y₂ k (m + K) ω) Filter.atTop
          (fun ω (k : Fin n) ↦ L₂ k ω) :=
      tendstoInMeasure_pi_iff.mpr fun k ↦ (hlim₂ k).comp (tendsto_add_atTop_nat K)
    exact identDistrib_of_tendstoInMeasure hY_Id hpi₁ hpi₂

/-! ### 5. Absolute $L^1$ summability criterion for iterated series -/

private lemma tsum_lintegral_enorm_ne_top {P : Measure Ω} {N : ℕ}
    {F : (Fin N → ℕ) → Ω → ℝ} (hInt : ∀ m, Integrable (F m) P)
    (hSum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P)) :
    (∑' m : Fin N → ℕ, ∫⁻ ω, ‖F m ω‖ₑ ∂P) ≠ ∞ := by
  have hterm : ∀ m : Fin N → ℕ, ∫⁻ ω, ‖F m ω‖ₑ ∂P = ‖∫ ω, ‖F m ω‖ ∂P‖ₑ := by
    intro m
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hInt m)]
    have hnn : 0 ≤ ∫ ω, ‖F m ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    dsimp [eNorm]
    congr 1
    ext
    simp only [NNReal.coe_mk, coe_nnNorm]
    exact (Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)).symm
  simp_rw [hterm]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hSum.abs)

/-- If a multi-indexed family `F : (Fin N → ℕ) → Ω → ℝ` of integrable functions satisfies
`∑' m, ∫ ω, ‖F m ω‖ ∂P < ∞`, then `m ↦ ‖F m ω‖` is summable for `P`-almost every `ω`. -/
theorem ae_summable_norm_of_summable_integral_norm {P : Measure Ω} {N : ℕ}
    {F : (Fin N → ℕ) → Ω → ℝ} (hInt : ∀ m, Integrable (F m) P)
    (hSum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun m : Fin N → ℕ ↦ ‖F m ω‖) := by
  have hlt : ∫⁻ ω, ∑' m : Fin N → ℕ, ‖F m ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum fun m ↦ (hInt m).aestronglyMeasurable.eNorm]
    exact tsum_lintegral_enorm_ne_top hInt hSum
  have hae : ∀ᵐ ω ∂P, (∑' m : Fin N → ℕ, ‖F m ω‖ₑ) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun m ↦ (hInt m).aestronglyMeasurable.eNorm) hlt
  filter_upwards [hae] with ω hω
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)

/-- If a multi-indexed family `F : (Fin N → ℕ) → Ω → ℝ` of integrable functions satisfies
`∑' m, ∫ ω, ‖F m ω‖ ∂P < ∞`, then `m ↦ F m ω` is summable for `P`-almost every `ω`. -/
theorem ae_summable_of_summable_integral_norm {P : Measure Ω} {N : ℕ}
    {F : (Fin N → ℕ) → Ω → ℝ} (hInt : ∀ m, Integrable (F m) P)
    (hSum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun m : Fin N → ℕ ↦ F m ω) := by
  filter_upwards [ae_summable_norm_of_summable_integral_norm hInt hSum] with ω hω
  exact hω.of_norm

/-- If a multi-indexed family `F : (Fin N → ℕ) → Ω → ℝ` of integrable functions satisfies
`∑' m, ∫ ω, ‖F m ω‖ ∂P < ∞`, then the pointwise series `ω ↦ ∑' m, F m ω` is `P`-integrable. -/
theorem integrable_tsum_of_summable_integral_norm {P : Measure Ω} {N : ℕ}
    {F : (Fin N → ℕ) → Ω → ℝ} (hInt : ∀ m, Integrable (F m) P)
    (hSum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P)) :
    Integrable (fun ω ↦ ∑' m : Fin N → ℕ, F m ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' m : Fin N → ℕ, F m ω) P :=
    (AEMeasurable.tsum fun m ↦ (hInt m).aemeasurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hle : ∫⁻ ω, ‖∑' m : Fin N → ℕ, F m ω‖ₑ ∂P ≤
      ∫⁻ ω, ∑' m : Fin N → ℕ, ‖F m ω‖ₑ ∂P :=
    lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm
  rw [lintegral_tsum fun m ↦ (hInt m).aestronglyMeasurable.eNorm] at hle
  exact hle.trans_lt (tsum_lintegral_enorm_ne_top hInt hSum).lt_top

private def finConsNatEquiv (N : ℕ) : ℕ × (Fin N → ℕ) ≃ (Fin (N + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun m := (m 0, Fin.tail m)
  left_inv p := by ext <;> simp
  right_inv m := Fin.cons_self_tail m

private lemma sum_piFinset_range_succ {N : ℕ} (M₁ : ℕ) (M_tail : Fin N → ℕ)
    (g : (Fin (N + 1) → ℕ) → ℝ) :
    ∑ m ∈ Fintype.piFinset
          (fun l : Fin (N + 1) ↦ Finset.range ((Fin.cons (α := fun _ ↦ ℕ) M₁ M_tail) l + 1)),
        g m =
      ∑ j₁ ∈ Finset.range (M₁ + 1),
        ∑ m_tail ∈ Fintype.piFinset (fun l : Fin N ↦ Finset.range (M_tail l + 1)),
          g (Fin.cons j₁ m_tail) := by
  rw [← sum_product']
  refine Finset.sum_nbij' (fun m ↦ (m 0, Fin.tail m)) (fun p ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Fintype.mem_piFinset] at hm
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨by simpa using hm 0, fun i ↦ by simpa [Fin.tail] using hm i.succ⟩
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro l
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · simpa using hp.1
    · simpa using hp.2 i
  · intro m _
    exact Fin.cons_self_tail m
  · intro p _
    ext <;> simp
  · intro m _
    rw [Fin.cons_self_tail]

/-- Absolute $L^1$ summability criterion for multi-parameter iterated limits in probability: if
`F : (Fin N → ℕ) → Ω → ℝ` consists of `P`-integrable random variables on a probability space with
`∑' m, ∫ ω, ‖F m ω‖ ∂P < ∞`, then the rectangular partial sums
`∑_{0 ≤ m_l ≤ M_l} F(m)` converge in the `N`-fold iterated sense in probability to the unconditional
series `∑' m, F m`. -/
theorem iteratedTendstoInMeasure_tsum_of_summable_integral_norm
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {F : (Fin N → ℕ) → Ω → ℝ} (hInt : ∀ m, Integrable (F m) P)
    (hSum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P)) :
    IteratedTendstoInMeasure P
      (fun M ω ↦ ∑ m ∈ Fintype.piFinset (fun l ↦ Finset.range (M l + 1)), F m ω)
      (fun ω ↦ ∑' m : Fin N → ℕ, F m ω) := by
  induction N with
  | zero =>
    rw [iteratedTendstoInMeasure_zero_iff]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    have huniv : Fintype.piFinset (fun l : Fin 0 ↦ Finset.range ((![] : Fin 0 → ℕ) l + 1)) =
        {![]} := by
      ext m
      simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ l ↦ Fin.elim0 l⟩
    have huniv' : (Finset.univ : Finset (Fin 0 → ℕ)) = {![]} := by
      ext m
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [huniv, sum_singleton, tsum_fintype, huniv', sum_singleton]
  | succ N ih =>
    have hSum_prod :
        Summable (fun p : ℕ × (Fin N → ℕ) ↦ ∫ ω, ‖F (Fin.cons p.1 p.2) ω‖ ∂P) :=
      (finConsNatEquiv N).summable_iff.mpr hSum
    have hslice_sum : ∀ j₁ : ℕ,
        Summable (fun m_tail : Fin N → ℕ ↦ ∫ ω, ‖F (Fin.cons j₁ m_tail) ω‖ ∂P) :=
      fun j₁ ↦ hSum_prod.prod_factor j₁
    have hslice_int : ∀ j₁ : ℕ,
        Integrable (fun ω ↦ ∑' m_tail : Fin N → ℕ, F (Fin.cons j₁ m_tail) ω) P :=
      fun j₁ ↦ integrable_tsum_of_summable_integral_norm
        (fun m_tail ↦ hInt (Fin.cons j₁ m_tail)) (hslice_sum j₁)
    have hslice_lim : ∀ j₁ : ℕ,
        IteratedTendstoInMeasure P
          (fun M_tail ω ↦
            ∑ m_tail ∈ Fintype.piFinset (fun l : Fin N ↦ Finset.range (M_tail l + 1)),
              F (Fin.cons j₁ m_tail) ω)
          (fun ω ↦ ∑' m_tail : Fin N → ℕ, F (Fin.cons j₁ m_tail) ω) :=
      fun j₁ ↦ ih (fun m_tail ↦ hInt (Fin.cons j₁ m_tail)) (hslice_sum j₁)
    let Y : ℕ → Ω → ℝ := fun M₁ ω ↦
      ∑ j₁ ∈ Finset.range (M₁ + 1), ∑' m_tail : Fin N → ℕ, F (Fin.cons j₁ m_tail) ω
    refine iteratedTendstoInMeasure_succ_of_forall (Y := Y) (fun M₁ ↦ ?_) ?_
    · have hsplit :
          (fun M_tail ω ↦
              ∑ m ∈ Fintype.piFinset
                  (fun l : Fin (N + 1) ↦
                    Finset.range ((Fin.cons (α := fun _ ↦ ℕ) M₁ M_tail) l + 1)),
                F m ω) =
            (fun M_tail ω ↦
              ∑ j₁ ∈ Finset.range (M₁ + 1),
                ∑ m_tail ∈ Fintype.piFinset (fun l : Fin N ↦ Finset.range (M_tail l + 1)),
                  F (Fin.cons j₁ m_tail) ω) := by
        ext M_tail ω
        exact sum_piFinset_range_succ M₁ M_tail (fun m ↦ F m ω)
      rw [hsplit]
      exact iteratedTendstoInMeasure_finset_sum (Finset.range (M₁ + 1)) fun j₁ _ ↦ hslice_lim j₁
    · have hmeas_sum : ∀ s : Finset ℕ,
          AEStronglyMeasurable
            (fun ω ↦ ∑ j₁ ∈ s, ∑' m_tail : Fin N → ℕ, F (Fin.cons j₁ m_tail) ω) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [sum_empty] using aestronglyMeasurable_const
        | insert a s ha ihs =>
          simp_rw [sum_insert ha]
          exact (hslice_int a).aestronglyMeasurable.add ihs
      have hY_meas : ∀ M₁ : ℕ, AEStronglyMeasurable (Y M₁) P := fun M₁ ↦
        hmeas_sum (Finset.range (M₁ + 1))
      refine tendstoInMeasure_of_tendsto_ae hY_meas ?_
      filter_upwards [ae_summable_of_summable_integral_norm hInt hSum] with ω hω
      have hω_prod : Summable (fun p : ℕ × (Fin N → ℕ) ↦ F (Fin.cons p.1 p.2) ω) :=
        (finConsNatEquiv N).summable_iff.mpr hω
      have htsum_eq :
          (∑' m : Fin (N + 1) → ℕ, F m ω) =
            ∑' j₁ : ℕ, ∑' m_tail : Fin N → ℕ, F (Fin.cons j₁ m_tail) ω := by
        rw [← (finConsNatEquiv N).tsum_eq (fun m ↦ F m ω)]
        exact hω_prod.tsum_prod
      rw [htsum_eq]
      exact (hω_prod.prod.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

end IteratedTendstoInMeasureAPI

end Papers.arxiv_2301_01639
