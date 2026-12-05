module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Perturbed Evolution Systems and Classical Solutions

Formalizes the nonautonomous evolution family `S(t, s)` associated with a bounded,
time-dependent perturbation `A + B(t)` of the infinitesimal generator `A` of a `C₀`-semigroup
`T₀` on a real Banach space `X`, matching Section 0.1 and the setup of Lemma 2.1
of Levajković–Pilipović–Seleši–Žigić (`arXiv:2303.07348`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology

/-! ### 1. Classical solution predicates for bounded-perturbation Cauchy problems -/

section SolutionPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical solution on `[s, T]` of `u'(t) = (A + B(t)) u(t) + g(t)`, `u(s) = x`, requiring
`u ∈ C([s, T], X) ∩ C^1((s, T], X)` and `u(t) ∈ A.domain` for `t ∈ (s, T]`. -/
def IsPerturbedClassicalSolution (A : X →ₗ.[ℝ] X) (B : ℝ → X →L[ℝ] X) (g : ℝ → X)
    (s T : ℝ) (x : X) (u : ℝ → X) : Prop :=
  ContinuousOn u (Set.Icc s T) ∧ u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ioc s T) ∧
    ∀ t ∈ Set.Ioc s T, ∃ hut : u t ∈ A.domain,
      HasDerivWithinAt u (u' t) (Set.Ioc s T) t ∧ u' t = A ⟨u t, hut⟩ + B t (u t) + g t

/-- Equational unfolding of `IsPerturbedClassicalSolution`. -/
theorem isPerturbedClassicalSolution_def (A : X →ₗ.[ℝ] X) (B : ℝ → X →L[ℝ] X) (g : ℝ → X)
    (s T : ℝ) (x : X) (u : ℝ → X) :
    IsPerturbedClassicalSolution A B g s T x u =
      (ContinuousOn u (Set.Icc s T) ∧ u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ioc s T) ∧
        ∀ t ∈ Set.Ioc s T, ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Ioc s T) t ∧
            u' t = A ⟨u t, hut⟩ + B t (u t) + g t) := by rw [IsPerturbedClassicalSolution]

/-- Logical unfolding of `IsPerturbedClassicalSolution`. -/
@[simp, grind =]
theorem isPerturbedClassicalSolution_iff {A : X →ₗ.[ℝ] X} {B : ℝ → X →L[ℝ] X} {g : ℝ → X}
    {s T : ℝ} {x : X} {u : ℝ → X} :
    IsPerturbedClassicalSolution A B g s T x u ↔
      ContinuousOn u (Set.Icc s T) ∧ u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ioc s T) ∧
        ∀ t ∈ Set.Ioc s T, ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Ioc s T) t ∧
            u' t = A ⟨u t, hut⟩ + B t (u t) + g t := Iff.rfl

/-- A `C^1([s, T], X)` classical solution of `u'(t) = (A + B(t)) u(t) + g(t)`, `u(s) = x`,
with `u(t) ∈ A.domain` and continuous derivative on the closed interval `[s, T]`. -/
def IsC1PerturbedClassicalSolution (A : X →ₗ.[ℝ] X) (B : ℝ → X →L[ℝ] X) (g : ℝ → X)
    (s T : ℝ) (x : X) (u : ℝ → X) : Prop :=
  u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc s T) ∧
    ∀ t ∈ Set.Icc s T, ∃ hut : u t ∈ A.domain,
      HasDerivWithinAt u (u' t) (Set.Icc s T) t ∧ u' t = A ⟨u t, hut⟩ + B t (u t) + g t

/-- Equational unfolding of `IsC1PerturbedClassicalSolution`. -/
theorem isC1PerturbedClassicalSolution_def (A : X →ₗ.[ℝ] X) (B : ℝ → X →L[ℝ] X) (g : ℝ → X)
    (s T : ℝ) (x : X) (u : ℝ → X) :
    IsC1PerturbedClassicalSolution A B g s T x u =
      (u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc s T) ∧
        ∀ t ∈ Set.Icc s T, ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Icc s T) t ∧
            u' t = A ⟨u t, hut⟩ + B t (u t) + g t) := by rw [IsC1PerturbedClassicalSolution]

/-- Logical unfolding of `IsC1PerturbedClassicalSolution`. -/
@[simp, grind =]
theorem isC1PerturbedClassicalSolution_iff {A : X →ₗ.[ℝ] X} {B : ℝ → X →L[ℝ] X} {g : ℝ → X}
    {s T : ℝ} {x : X} {u : ℝ → X} :
    IsC1PerturbedClassicalSolution A B g s T x u ↔
      u s = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc s T) ∧
        ∀ t ∈ Set.Icc s T, ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Icc s T) t ∧
            u' t = A ⟨u t, hut⟩ + B t (u t) + g t := Iff.rfl

/-- Every `C^1([s, T], X)` classical solution is a classical solution on `[s, T]`. -/
theorem IsC1PerturbedClassicalSolution.isPerturbedClassicalSolution {A : X →ₗ.[ℝ] X}
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsC1PerturbedClassicalSolution A B g s T x u) :
    IsPerturbedClassicalSolution A B g s T x u := by
  obtain ⟨h0, u', hu', hd⟩ := isC1PerturbedClassicalSolution_iff.mp hu
  exact ⟨fun t ht ↦ (hd t ht).choose_spec.1.continuousWithinAt, h0, u',
    hu'.mono Ioc_subset_Icc_self, fun t ht ↦
      let ⟨hut, hdt, heq⟩ := hd t (Ioc_subset_Icc_self ht)
      ⟨hut, hdt.mono Ioc_subset_Icc_self, heq⟩⟩

/-- Continuity of a `IsPerturbedClassicalSolution` on `[s, T]`. -/
theorem IsPerturbedClassicalSolution.continuousOn {A : X →ₗ.[ℝ] X} {B : ℝ → X →L[ℝ] X}
    {g : ℝ → X} {s T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsPerturbedClassicalSolution A B g s T x u) : ContinuousOn u (Set.Icc s T) := hu.1

/-- Initial condition `u s = x` of a `IsPerturbedClassicalSolution`. -/
theorem IsPerturbedClassicalSolution.apply_start {A : X →ₗ.[ℝ] X} {B : ℝ → X →L[ℝ] X}
    {g : ℝ → X} {s T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsPerturbedClassicalSolution A B g s T x u) : u s = x := hu.2.1

/-- The difference of two `IsPerturbedClassicalSolution`s with the same forcing solves the
homogeneous perturbed problem with zero initial data. -/
theorem IsPerturbedClassicalSolution.sub_same_forcing {A : X →ₗ.[ℝ] X} {B : ℝ → X →L[ℝ] X}
    {g : ℝ → X} {s T : ℝ} {x : X} {u v : ℝ → X}
    (hu : IsPerturbedClassicalSolution A B g s T x u)
    (hv : IsPerturbedClassicalSolution A B g s T x v) :
    IsPerturbedClassicalSolution A B 0 s T 0 (u - v) := by
  obtain ⟨huc, hu0, u', hu'c, hud⟩ := hu; obtain ⟨hvc, hv0, v', hv'c, hvd⟩ := hv
  refine ⟨huc.sub hvc, by simp [hu0, hv0], u' - v', hu'c.sub hv'c, fun t ht ↦ ?_⟩
  obtain ⟨hut, hd1, he1⟩ := hud t ht; obtain ⟨hvt, hd2, he2⟩ := hvd t ht
  refine ⟨A.domain.sub_mem hut hvt, hd1.sub hd2, ?_⟩
  have hsub : A ⟨(u - v) t, A.domain.sub_mem hut hvt⟩ = A ⟨u t, hut⟩ - A ⟨v t, hvt⟩ :=
    A.map_sub ⟨u t, hut⟩ ⟨v t, hvt⟩
  rw [hsub, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, add_zero, (B t).map_sub, he1, he2]
  abel

end SolutionPredicates

/-! ### 2. Clamping, continuity, FTC, dominated series, and Fubini helpers -/

section Helpers

private def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq {a b t : ℝ} (ht : t ∈ Icc a b) : clampIcc a b t = t := by
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma exists_bound_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc a b, ‖f r‖ ≤ M :=
  let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  ⟨max M 0, le_max_right _ 0, fun r hr ↦ (hM r hr).trans (le_max_left _ 0)⟩

private lemma continuous_param_intervalIntegral {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : Y → ℝ → E}
    (hΦ : Continuous (fun p : Y × ℝ ↦ Φ p.1 p.2)) {α β : Y → ℝ} (hα : Continuous α)
    (hβ : Continuous β) : Continuous (fun y ↦ ∫ r in α y..β y, Φ y r) :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ hβ).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ hα)).congr fun y ↦
    (Pi.sub_apply _ _ y).trans (intervalIntegral.integral_interval_sub_left
      ((hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 _)
      ((hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 _))

private lemma continuousOn_param_integral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ → ℝ → E} {a b : ℝ} {α β : ℝ → ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hαm : ∀ t ∈ Icc a b, α t ∈ Icc a b) (hβm : ∀ t ∈ Icc a b, β t ∈ Icc a b) :
    ContinuousOn (fun t ↦ ∫ r in α t..β t, Φ t r) (Icc a b) := by
  let Φ₀ : ℝ → ℝ → E := fun t r ↦ Φ (clampIcc a b t) (clampIcc a b r)
  have hΦ₀ : Continuous (fun p : ℝ × ℝ ↦ Φ₀ p.1 p.2) := hΦ.comp_continuous
    ((continuous_clampIcc a b).prodMap (continuous_clampIcc a b))
    fun p ↦ ⟨clampIcc_mem hab p.1, clampIcc_mem hab p.2⟩
  refine (continuous_param_intervalIntegral hΦ₀
    (hα.comp_continuous (continuous_clampIcc a b) (clampIcc_mem hab))
    (hβ.comp_continuous (continuous_clampIcc a b) (clampIcc_mem hab))).continuousOn.congr
      fun t ht ↦ ?_
  simp only [Function.comp_apply, clampIcc_eq ht]
  exact intervalIntegral.integral_congr fun r hr ↦ by
    simp only [Φ₀, clampIcc_eq ht, clampIcc_eq (uIcc_subset_Icc (hαm t ht) (hβm t ht) hr)]

private lemma continuousOn_param_primitive_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ r in a..t, Φ t r) (Icc a b) :=
  continuousOn_param_integral_Icc hab hΦ continuousOn_const continuousOn_id
    (fun _ _ ↦ left_mem_Icc.mpr hab) fun _ ht ↦ ht

private lemma hasDerivWithinAt_primitive_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ η in a..r, f η) (f t) (Icc a b) t := by
  have hbase := ((hf.comp_continuous (continuous_clampIcc a b)
    (clampIcc_mem hab)).integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  simp only [Function.comp_apply, clampIcc_eq ht] at hbase
  refine hbase.congr (fun r hr ↦ intervalIntegral.integral_congr fun η hη ↦ ?_)
    (intervalIntegral.integral_congr fun η hη ↦ ?_)
  · rw [uIcc_of_le hr.1] at hη; simp [clampIcc_eq ⟨hη.1, hη.2.trans hr.2⟩]
  · rw [uIcc_of_le ht.1] at hη; simp [clampIcc_eq ⟨hη.1, hη.2.trans ht.2⟩]

private lemma tendsto_inv_smul_integral_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} (hF : Continuous F) (τ : ℝ) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ • ∫ ρ in (τ - δ)..τ, F ρ) (𝓝[>] 0) (𝓝 (F τ)) := by
  have hcomp : Tendsto (fun δ : ℝ ↦ τ - δ) (𝓝[>] 0) (𝓝[≠] τ) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp),
      eventually_nhdsWithin_of_forall fun _ (hδ : 0 < _) ↦ (sub_lt_self τ hδ).ne⟩
  refine (((hF.integral_hasStrictDerivAt 0 τ).hasDerivAt.tendsto_slope).comp hcomp).congr'
    (Eventually.of_forall fun δ ↦ ?_)
  simp only [Function.comp_apply, slope_def_module, sub_sub_cancel_left, inv_neg, neg_smul,
    ← neg_sub (∫ x in 0..τ, F x), smul_neg, neg_neg, intervalIntegral.integral_interval_sub_left
      (hF.intervalIntegrable 0 τ) (hF.intervalIntegrable 0 (τ - δ))]

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b))
    (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) : IntervalIntegrable f volume c d :=
  (hf.mono (uIcc_of_le hcd ▸ Icc_subset_Icc hc hd)).intervalIntegrable

private lemma intervalIntegrable_realOperator_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (T₀ : StronglyContinuousSemigroup X) {φ : ℝ → X}
    {a b c d t : ℝ} (hφ : ContinuousOn φ (Icc a b)) (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    IntervalIntegrable (fun r ↦ T₀.realOperator (t - r) (φ r)) volume c d :=
  intervalIntegrable_Icc
    (T₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn hφ)
    hc hcd hd

private lemma intervalIntegral_tsum_of_continuousOn_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → ℝ → E} {u : ℕ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hu : Summable u)
    (hbd : ∀ n, ∀ r ∈ Icc a b, ‖f n r‖ ≤ u n) :
    (∫ r in c..d, ∑' n : ℕ, f n r) = ∑' n : ℕ, ∫ r in c..d, f n r := by
  let F : ℕ → C(ℝ, E) := fun n ↦
    ⟨fun r ↦ f n (clampIcc a b r),
      (hf n).comp_continuous (continuous_clampIcc a b) (clampIcc_mem hab)⟩
  have hsum : Summable fun n ↦
      ‖(F n).restrict (⟨uIcc c d, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (ContinuousMap.norm_le _
      ((norm_nonneg _).trans (hbd n a (left_mem_Icc.mpr hab)))).mpr
      fun r ↦ hbd n _ (clampIcc_mem hab r)) hu
  have hfc : ∀ n r, r ∈ uIcc c d → f n r = F n r := fun n r hr ↦ by
    rw [uIcc_of_le hcd] at hr; simp [F, clampIcc_eq ⟨hac.trans hr.1, hr.2.trans hdb⟩]
  have heq := (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := c) (b := d) hsum).symm
  simp_rw [show ∀ n, (∫ r in c..d, F n r) = ∫ r in c..d, f n r from
    fun n ↦ intervalIntegral.integral_congr fun r hr ↦ (hfc n r hr).symm] at heq
  exact (intervalIntegral.integral_congr fun r hr ↦ tsum_congr fun n ↦ hfc n r hr).trans heq

private lemma intervalIntegral_triangle_swap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    (∫ ξ in a..b, ∫ r in a..ξ, F ξ r) = ∫ r in a..b, ∫ ξ in r..b, F ξ r := by
  let K : ℝ → ℝ → E := fun ξ r ↦ if r < ξ then F ξ r else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [show Function.uncurry K = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ F p.1 p.2) from
        funext fun ⟨_, _⟩ ↦ by simp [K, indicator_apply],
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hL : (∫ ξ in a..b, ∫ r in a..ξ, F ξ r) = ∫ ξ in Ioc a b, ∫ r in Ioc a b, K ξ r := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    rw [intervalIntegral.integral_of_le hξ.1.le, integral_Ioc_eq_integral_Ioo,
      show (fun r ↦ K ξ r) = (Iio ξ).indicator (F ξ) from funext fun _ ↦ by
        simp [K, indicator_apply],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio ξ ∩ Ioc a b = Ioo a ξ from
        Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hξ.2⟩⟩]
  have hR : (∫ r in a..b, ∫ ξ in r..b, F ξ r) = ∫ r in Ioc a b, ∫ ξ in Ioc a b, K ξ r := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le hr.2,
      show (fun ξ ↦ K ξ r) = (Ioi r).indicator (fun ξ ↦ F ξ r) from
        funext fun _ ↦ by simp [K, indicator_apply],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi r ∩ Ioc a b = Ioc r b from
        Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hr.1.trans h.1, h.2⟩⟩]
  exact hL.trans ((integral_integral_swap hK_int).trans hR.symm)

private lemma intervalIntegral_sub_triangle_swap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ → ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc s t ×ˢ Icc 0 (t - s))) :
    (∫ r in s..t, ∫ u in (0 : ℝ)..(t - r), G r u) =
      ∫ u in (0 : ℝ)..(t - s), ∫ r in s..(t - u), G r u := by
  have hF : ContinuousOn (fun p : ℝ × ℝ ↦ G (t - p.1) p.2) (Icc 0 (t - s) ×ˢ Icc 0 (t - s)) :=
    hG.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun _ hp ↦ by
      simp only [Pi.sub_apply]; exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have h1 := intervalIntegral.integral_comp_sub_left (fun v ↦ ∫ u in (0 : ℝ)..v, G (t - v) u)
    t (a := s) (b := t)
  simp only [sub_self] at h1
  rw [(intervalIntegral.integral_congr fun r _ ↦ by simp).trans h1,
    intervalIntegral_triangle_swap (sub_nonneg.mpr hst) hF]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simpa [sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left (fun r ↦ G r u) t (a := u) (b := t - s)

private lemma integral_sub_left_pow_div_factorial (s t C : ℝ) (n : ℕ) :
    (∫ r in s..t, C ^ n / (n.factorial : ℝ) * (r - s) ^ n) =
      C ^ n * (t - s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (· ^ n) s,
    sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
  push_cast; field_simp

end Helpers

/-! ### 3. Dyson series, Volterra equation, Grönwall uniqueness, and evolution family -/

section DysonSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_realOperator_clm_apply_le (T₀ : StronglyContinuousSemigroup X)
    {w m : ℝ} (hb : T₀.HasGrowthBound w m) {t r : ℝ} (hrt : r ≤ t) (L : X →L[ℝ] X) (x : X) :
    ‖T₀.realOperator (t - r) (L x)‖ ≤ m * Real.exp (w * (t - r)) * (‖L‖ * ‖x‖) :=
  ((T₀.realOperator (t - r)).le_opNorm _).trans <| mul_le_mul
    (hb.bound (t - r) (sub_nonneg.mpr hrt)) (L.le_opNorm x) (norm_nonneg _)
    (by have := hb.one_le; positivity)

/-- `n`-th term in the Volterra–Duhamel–Picard Dyson expansion for the perturbed evolution
system associated with `T₀` and `B`. -/
def dysonTerm (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) : ℕ → ℝ → ℝ → X → X
  | 0, t, s, x => T₀.realOperator (t - s) x
  | n + 1, t, s, x => ∫ r in s..t, T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x))

/-- Base-case evaluation of `dysonTerm` at `n = 0`. -/
@[simp]
theorem dysonTerm_zero (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X)
    (t s : ℝ) (x : X) : dysonTerm T₀ B 0 t s x = T₀.realOperator (t - s) x := by rw [dysonTerm]

/-- Inductive step unfolding of `dysonTerm` at `n + 1`. -/
theorem dysonTerm_succ (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X)
    (n : ℕ) (t s : ℝ) (x : X) :
    dysonTerm T₀ B (n + 1) t s x =
      ∫ r in s..t, T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x)) := by rw [dysonTerm]

private lemma dysonTerm_step_norm_le (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {w m M T : ℝ} (hb : T₀.HasGrowthBound w m) (hM : ∀ r ∈ Icc 0 T, ‖B r‖ ≤ M)
    (hM0 : 0 ≤ M) {n : ℕ} {t s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc s t) (ht : t ≤ T) {x : X}
    (hdr : ‖dysonTerm T₀ B n r s x‖ ≤
      m * Real.exp (w * (r - s)) * ((m * M * (r - s)) ^ n / (n.factorial : ℝ)) * ‖x‖) :
    ‖T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x))‖ ≤
      (m * Real.exp (w * (t - s)) * (m * M) * ‖x‖) *
        ((m * M) ^ n / (n.factorial : ℝ) * (r - s) ^ n) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  have hexp : Real.exp (w * (t - r)) * Real.exp (w * (r - s)) = Real.exp (w * (t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbd := norm_realOperator_clm_apply_le T₀ hb hr.2 (B r) (dysonTerm T₀ B n r s x)
  have hBr := hM r ⟨hs.trans hr.1, hr.2.trans ht⟩
  exact hbd.trans ((by gcongr : m * Real.exp (w * (t - r)) *
      (‖B r‖ * ‖dysonTerm T₀ B n r s x‖) ≤
    m * Real.exp (w * (t - r)) * (M * (m * Real.exp (w * (r - s)) *
      ((m * M * (r - s)) ^ n / (n.factorial : ℝ)) * ‖x‖))).trans_eq
    (by rw [mul_pow, ← hexp]; ring))

omit [NormedSpace ℝ X] in
/-- Grönwall uniqueness for homogeneous Volterra norm inequalities on `[s, T]`. -/
theorem volterra_eq_zero_of_norm_le {C w s T : ℝ} (hsT : s ≤ T)
    {h : ℝ → X} (hh : ContinuousOn h (Set.Icc s T))
    (hineq : ∀ t ∈ Set.Icc s T, ‖h t‖ ≤ C * ∫ r in s..t, Real.exp (w * (t - r)) * ‖h r‖) :
    ∀ t ∈ Set.Icc s T, h t = 0 := by
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-w * r) * ‖h (clampIcc s T r)‖
  have hψ : Continuous ψ := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hh.comp_continuous (continuous_clampIcc s T) (clampIcc_mem hsT)).norm
  let F : ℝ → ℝ := fun t ↦ ∫ r in s..t, ψ r
  have hF_d (t : ℝ) : HasDerivAt F (ψ t) t := intervalIntegral.integral_hasDerivAt_right
    (hψ.intervalIntegrable s t) hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  have hint_eq : ∀ t ∈ Icc s T,
      (∫ r in s..t, Real.exp (w * (t - r)) * ‖h r‖) = Real.exp (w * t) * F t := fun t ht ↦ by
    have hF_eq : F t = ∫ r in s..t, Real.exp (-w * r) * ‖h r‖ :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht.1] at hr; simp [ψ, clampIcc_eq ⟨hr.1, hr.2.trans ht.2⟩]
    rw [hF_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hF_z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t _ ↦ (hF_d t).continuousAt.continuousWithinAt) (fun t _ ↦ (hF_d t).hasDerivWithinAt)
    intervalIntegral.integral_same fun t ht ↦ by
      have ht' := Ico_subset_Icc_self ht
      have hF_nn : 0 ≤ F t := nonneg_of_mul_nonneg_right
        ((hint_eq t ht') ▸ intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
        (Real.exp_pos _)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ψ t), Real.norm_of_nonneg hF_nn]
      calc ψ t = Real.exp (-w * t) * ‖h t‖ := by simp [ψ, clampIcc_eq ht']
        _ ≤ Real.exp (-w * t) * (C * (Real.exp (w * t) * F t)) := mul_le_mul_of_nonneg_left
            ((hineq t ht').trans_eq (congrArg (C * ·) (hint_eq t ht'))) (Real.exp_pos _).le
        _ = C * F t := by rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add]; simp
  intro t ht; rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
  calc ‖h t‖ ≤ C * ∫ r in s..t, Real.exp (w * (t - r)) * ‖h r‖ := hineq t ht
    _ = 0 := by rw [hint_eq t ht, hF_z t ht, mul_zero, mul_zero]

variable [CompleteSpace X]

/-- Volterra uniqueness: any continuous `h : [s, T] → X` solving the homogeneous Volterra
equation `h t = ∫ r in s..t, T₀.realOperator (t - r) (B r (h r))` vanishes on `[s, T]`. -/
theorem volterra_unique (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hB : ContinuousOn B (Set.Icc 0 T))
    {h : ℝ → X} (hh : ContinuousOn h (Set.Icc s T))
    (heq : ∀ t ∈ Set.Icc s T, h t = ∫ r in s..t, T₀.realOperator (t - r) (B r (h r))) :
    ∀ t ∈ Set.Icc s T, h t = 0 := by
  obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound; obtain ⟨M, _, hM⟩ := exists_bound_Icc hB
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  refine volterra_eq_zero_of_norm_le (C := m * M) (w := w) hsT hh fun t ht ↦ ?_
  rw [heq t ht, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_realOperator_sub T₀ ((hB.mono (Icc_subset_Icc hs ht.2)).clm_apply
        (hh.mono (Icc_subset_Icc_right ht.2))) le_rfl ht.1 le_rfl).norm
      (intervalIntegrable_Icc ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hh.norm)
        le_rfl ht.1 ht.2 |>.const_mul (m * M)) fun r hr ↦ ?_)
  have hbd := norm_realOperator_clm_apply_le T₀ hb hr.2 (B r) (h r)
  have hBr := hM r ⟨hs.trans hr.1, hr.2.trans ht.2⟩
  exact hbd.trans ((by gcongr : m * Real.exp (w * (t - r)) * (‖B r‖ * ‖h r‖) ≤
    m * Real.exp (w * (t - r)) * (M * ‖h r‖)).trans_eq (by ring))

private lemma dysonTerm_continuousOn (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {T : ℝ} (hB : ContinuousOn B (Icc 0 T)) (n : ℕ) (x : X) :
    ContinuousOn (fun p : ℝ × ℝ ↦ dysonTerm T₀ B n p.1 p.2 x)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  by_cases hT : 0 ≤ T
  · have hex : ∀ n : ℕ, ∃ F : C(ℝ × ℝ, X),
        ∀ {t s : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → F (t, s) = dysonTerm T₀ B n t s x := by
      intro n; induction n with
      | zero => exact ⟨⟨fun p ↦ T₀.realOperator (p.1 - p.2) x, continuousOn_univ.mp <|
          T₀.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
            continuousOn_const⟩, fun _ _ _ ↦ rfl⟩
      | succ n ih =>
        obtain ⟨Fn, hFn⟩ := ih
        have hPhi : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
            T₀.realOperator (q.1.1 - q.2) (B (clampIcc 0 T q.2) (Fn (q.2, q.1.2)))) :=
          continuousOn_univ.mp <| T₀.continuousOn_realOperator_apply
            ((continuous_fst.comp continuous_fst).sub continuous_snd).continuousOn
            (((hB.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT)).comp
              continuous_snd).continuousOn.clm_apply (Fn.continuous.comp
                (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn)
        refine ⟨⟨fun p ↦ ∫ r in p.2..p.1,
            T₀.realOperator (p.1 - r) (B (clampIcc 0 T r) (Fn (r, p.2))),
            continuous_param_intervalIntegral hPhi continuous_snd continuous_fst⟩,
          fun {t s} hs hst ht ↦ ?_⟩
        rw [dysonTerm_succ]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hst] at hr
        rw [clampIcc_eq ⟨hs.trans hr.1, hr.2.trans ht⟩, hFn hs hr.1 (hr.2.trans ht)]
    obtain ⟨F, hF⟩ := hex n
    exact F.continuous.continuousOn.congr fun p hp ↦ (hF hp.1 hp.2.1 hp.2.2).symm
  · exact fun p hp ↦ absurd (hp.1.trans (hp.2.1.trans hp.2.2)) hT

private lemma dysonTerm_add_smul_bound (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {w m M T : ℝ} (hb : T₀.HasGrowthBound w m) (hB : ContinuousOn B (Icc 0 T))
    (hM : ∀ r ∈ Icc 0 T, ‖B r‖ ≤ M) (hM0 : 0 ≤ M) (n : ℕ) :
    ∀ {t s : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      (∀ x y : X,
        dysonTerm T₀ B n t s (x + y) = dysonTerm T₀ B n t s x + dysonTerm T₀ B n t s y) ∧
      (∀ (c : ℝ) (x : X), dysonTerm T₀ B n t s (c • x) = c • dysonTerm T₀ B n t s x) ∧
      (∀ x : X, ‖dysonTerm T₀ B n t s x‖ ≤
        m * Real.exp (w * (t - s)) * ((m * M * (t - s)) ^ n / (n.factorial : ℝ)) * ‖x‖) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  induction n with
  | zero =>
    intro t s _ hst _
    refine ⟨fun x y ↦ map_add _ x y, fun c x ↦ map_smul _ c x, fun x ↦ ?_⟩
    simpa only [dysonTerm_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      using ((T₀.realOperator (t - s)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb.bound (t - s) (sub_nonneg.mpr hst)) (norm_nonneg x))
  | succ n ih =>
    intro t s hs hst ht
    have hint (x : X) : IntervalIntegrable
        (fun r ↦ T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x))) volume s t :=
      intervalIntegrable_realOperator_sub T₀ ((hB.mono (Icc_subset_Icc hs ht)).clm_apply
        ((dysonTerm_continuousOn T₀ hB n x).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun r hr ↦ ⟨hs, hr.1, hr.2.trans ht⟩)) le_rfl hst le_rfl
    refine ⟨fun x y ↦ ?_, fun c x ↦ ?_, fun x ↦ ?_⟩
    · simp only [dysonTerm_succ]; rw [← intervalIntegral.integral_add (hint x) (hint y)]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hst] at hr; rw [(ih hs hr.1 (hr.2.trans ht)).1 x y, map_add, map_add]
    · simp only [dysonTerm_succ, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hst] at hr; rw [(ih hs hr.1 (hr.2.trans ht)).2.1 c x, map_smul, map_smul]
    · rw [dysonTerm_succ]
      refine ((intervalIntegral.norm_integral_le_integral_norm hst).trans
        (intervalIntegral.integral_mono_on hst (hint x).norm
          (Continuous.intervalIntegrable (by fun_prop) s t) fun r hr ↦
            dysonTerm_step_norm_le T₀ hb hM hM0 hs hr ht
              ((ih hs hr.1 (hr.2.trans ht)).2.2 x))).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_sub_left_pow_div_factorial]
      simp only [mul_pow, pow_succ]; ring

/-- Bounded linear operator corresponding to `dysonTerm T₀ B n t s` on `[0, T]` when `B` is
continuous on `[0, T]` and `0 ≤ s ≤ t ≤ T` (defaulting to `id` / `0` outside). -/
def dysonOp (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) (T : ℝ)
    (n : ℕ) (t s : ℝ) : X →L[ℝ] X := by
  classical
  exact if h : ContinuousOn B (Icc 0 T) ∧ 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
    let w := T₀.existsGrowthBound.choose
    let m := T₀.existsGrowthBound.choose_spec.choose
    have hb : T₀.HasGrowthBound w m := T₀.existsGrowthBound.choose_spec.choose_spec
    let M := max (isCompact_Icc.exists_bound_of_continuousOn h.1).choose 0
    have hM : ∀ r ∈ Icc 0 T, ‖B r‖ ≤ M := fun r hr ↦
      ((isCompact_Icc.exists_bound_of_continuousOn h.1).choose_spec r hr).trans (le_max_left _ 0)
    have hlin := dysonTerm_add_smul_bound T₀ hb h.1 hM (le_max_right _ 0) n h.2.1 h.2.2.1 h.2.2.2
    LinearMap.mkContinuous
      { toFun := dysonTerm T₀ B n t s, map_add' := hlin.1, map_smul' := hlin.2.1 }
      (m * Real.exp (w * (t - s)) * ((m * M * (t - s)) ^ n / (n.factorial : ℝ))) hlin.2.2
  else if n = 0 then ContinuousLinearMap.id ℝ X else 0

/-- Evaluation of `dysonOp` on `0 ≤ s ≤ t ≤ T` equals `dysonTerm`. -/
theorem dysonOp_apply (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X} {T : ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (n : ℕ) (x : X) : dysonOp T₀ B T n t s x = dysonTerm T₀ B n t s x := by
  classical
  rw [dysonOp]; split_ifs with h <;> first | rfl | exact absurd ⟨hB, hs, hst, ht⟩ h

/-- Operator norm estimate for `dysonOp` under any growth bound `(w, m)` and perturbation
bound `M`. -/
theorem norm_dysonOp_le (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {w m M T : ℝ} (hb : T₀.HasGrowthBound w m) (hB : ContinuousOn B (Set.Icc 0 T))
    (hM : ∀ r ∈ Set.Icc 0 T, ‖B r‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n : ℕ) :
    ‖dysonOp T₀ B T n t s‖ ≤
      m * Real.exp (w * (t - s)) * ((m * M * (t - s)) ^ n / (n.factorial : ℝ)) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [dysonOp_apply T₀ hB hs hst ht n x]
  exact (dysonTerm_add_smul_bound T₀ hb hB hM hM0 n hs hst ht).2.2 x

/-- At equal times `t = s`, the zeroth Dyson operator is the identity and higher terms vanish. -/
theorem dysonOp_self (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) (T : ℝ)
    (n : ℕ) (t : ℝ) :
    dysonOp T₀ B T n t t = if n = 0 then ContinuousLinearMap.id ℝ X else 0 := by
  classical
  by_cases h : ContinuousOn B (Icc 0 T) ∧ 0 ≤ t ∧ t ≤ t ∧ t ≤ T
  · ext x; rw [dysonOp_apply T₀ h.1 h.2.1 le_rfl h.2.2.2 n x]
    cases n <;> simp [dysonTerm_succ]
  · rw [dysonOp]; split_ifs with h' <;> first | exact absurd h' h | rfl

private lemma summable_dysonOp (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X)
    (T t s : ℝ) : Summable (fun n ↦ dysonOp T₀ B T n t s) := by
  classical
  by_cases h : ContinuousOn B (Icc 0 T) ∧ 0 ≤ s ∧ s ≤ t ∧ t ≤ T
  · obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound; obtain ⟨M, hM0, hM⟩ := exists_bound_Icc h.1
    exact Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (m * M * (t - s))).mul_left (m * Real.exp (w * (t - s))))
      fun n ↦ norm_dysonOp_le T₀ hb h.1 hM hM0 h.2.1 h.2.2.1 h.2.2.2 n
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn; rw [dysonOp]; split_ifs with h' <;> simp_all

/-- Perturbed evolution operator `S(t, s) = ∑' n, dysonOp T₀ B T n t s` on `[0, T]` associated
with `T₀` and the bounded time-dependent perturbation `B`. -/
def pertEvolOp (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) (T t s : ℝ) :
    X →L[ℝ] X :=
  ∑' n : ℕ, dysonOp T₀ B T n t s

/-- Function-level unfolding of `pertEvolOp`. -/
theorem pertEvolOp_def (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) (T : ℝ) :
    pertEvolOp T₀ B T = fun t s ↦ ∑' n : ℕ, dysonOp T₀ B T n t s := by ext t s x; rw [pertEvolOp]

/-- Pointwise evaluation of `pertEvolOp` as a strongly convergent Dyson series. -/
@[simp]
theorem pertEvolOp_apply (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X)
    (T t s : ℝ) (x : X) : pertEvolOp T₀ B T t s x = ∑' n : ℕ, dysonOp T₀ B T n t s x := by
  rw [pertEvolOp]; exact (ContinuousLinearMap.apply ℝ X x).map_tsum (summable_dysonOp T₀ B T t s)

/-- On `0 ≤ s ≤ t ≤ T`, `pertEvolOp T₀ B T t s x` sums the Dyson terms `dysonTerm`. -/
theorem pertEvolOp_apply_eq_tsum (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {T : ℝ} (hB : ContinuousOn B (Set.Icc 0 T)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (x : X) : pertEvolOp T₀ B T t s x = ∑' n : ℕ, dysonTerm T₀ B n t s x := by
  rw [pertEvolOp_apply]; exact tsum_congr fun n ↦ dysonOp_apply T₀ hB hs hst ht n x

/-- At equal times `t = s`, `pertEvolOp T₀ B T t t` is the identity operator. -/
@[simp]
theorem pertEvolOp_self (T₀ : StronglyContinuousSemigroup X) (B : ℝ → X →L[ℝ] X) (T t : ℝ) :
    pertEvolOp T₀ B T t t = ContinuousLinearMap.id ℝ X := by
  rw [pertEvolOp]; simp_rw [dysonOp_self]; exact tsum_ite_eq 0 _

/-- Exponential growth bound `‖S t s‖ ≤ m * Real.exp ((w + m * M) * (t - s))`. -/
theorem norm_pertEvolOp_le (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {w m M T : ℝ} (hb : T₀.HasGrowthBound w m) (hB : ContinuousOn B (Set.Icc 0 T))
    (hM : ∀ r ∈ Set.Icc 0 T, ‖B r‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖pertEvolOp T₀ B T t s‖ ≤ m * Real.exp ((w + m * M) * (t - s)) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  have hsum := (Real.summable_pow_div_factorial (m * M * (t - s))).mul_left
    (m * Real.exp (w * (t - s)))
  have hpt := norm_dysonOp_le T₀ hb hB hM hM0 hs hst ht
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hsum
  calc ‖pertEvolOp T₀ B T t s‖ ≤ ∑' n : ℕ, ‖dysonOp T₀ B T n t s‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, m * Real.exp (w * (t - s)) * ((m * M * (t - s)) ^ n / (n.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hpt hsum
    _ = m * Real.exp ((w + m * M) * (t - s)) := by
        rw [tsum_mul_left, ← congr_fun NormedSpace.exp_eq_tsum_div _, ← Real.exp_eq_exp_ℝ,
          mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Joint strong continuity of `(t, s) ↦ pertEvolOp T₀ B T t s v` on `0 ≤ s ≤ t ≤ T`. -/
theorem pertEvolOp_continuousOn_joint (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {T : ℝ} (hB : ContinuousOn B (Set.Icc 0 T)) (v : X) :
    ContinuousOn (fun p : ℝ × ℝ ↦ pertEvolOp T₀ B T p.1 p.2 v)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  by_cases hT : 0 ≤ T
  · obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound; obtain ⟨M, hM0, hM⟩ := exists_bound_Icc hB
    have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
    set C : ℝ := m * Real.exp (max w 0 * T) * ‖v‖
    refine (continuousOn_tsum (fun n ↦ dysonTerm_continuousOn T₀ hB n v)
      ((Real.summable_pow_div_factorial (m * M * T)).mul_left C) fun n p hp ↦ ?_).congr
      fun p hp ↦ pertEvolOp_apply_eq_tsum T₀ hB hp.1 hp.2.1 hp.2.2 v
    have hbd := (dysonTerm_add_smul_bound T₀ hb hB hM hM0 n hp.1 hp.2.1 hp.2.2).2.2 v
    have hexp : Real.exp (w * (p.1 - p.2)) ≤ Real.exp (max w 0 * T) := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (le_max_left w 0) (sub_nonneg.mpr hp.2.1)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hp.1, hp.2.2]) (le_max_right w 0))
    have hsub : p.1 - p.2 ≤ T := by linarith [hp.1, hp.2.2]
    have hp_nn : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hp.2.1
    exact hbd.trans ((by gcongr : m * Real.exp (w * (p.1 - p.2)) *
        ((m * M * (p.1 - p.2)) ^ n / (n.factorial : ℝ)) * ‖v‖ ≤
      m * Real.exp (max w 0 * T) * ((m * M * T) ^ n / (n.factorial : ℝ)) * ‖v‖).trans_eq
      (by dsimp [C]; ring))
  · exact fun p hp ↦ absurd (hp.1.trans (hp.2.1.trans hp.2.2)) hT

private lemma continuousOn_pertEvolOp_comp {Y : Type*} [TopologicalSpace Y]
    (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X} {T : ℝ}
    (hB : ContinuousOn B (Icc 0 T)) {K : Set Y} {α β : Y → ℝ} {φ : Y → X}
    (hα : ContinuousOn α K) (hβ : ContinuousOn β K) (hφ : ContinuousOn φ K)
    (hK : ∀ y ∈ K, 0 ≤ β y ∧ β y ≤ α y ∧ α y ≤ T) :
    ContinuousOn (fun y ↦ pertEvolOp T₀ B T (α y) (β y) (φ y)) K := by
  by_cases hT : 0 ≤ T
  · obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound; obtain ⟨M, hM0, hM⟩ := exists_bound_Icc hB
    have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
    intro y₀ hy₀
    refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (C := m * Real.exp (max (w + m * M) 0 * T)) ?_
      ((pertEvolOp_continuousOn_joint T₀ hB (φ y₀)).comp (hα.prodMk hβ) hK y₀ hy₀) (hφ y₀ hy₀)
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine (norm_pertEvolOp_le T₀ hb hB hM hM0 (hK y hy).1 (hK y hy).2.1 (hK y hy).2.2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm0)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (sub_nonneg.mpr (hK y hy).2.1)).trans
      (mul_le_mul_of_nonneg_left (by linarith [(hK y hy).1, (hK y hy).2.2]) (le_max_right _ 0))
  · exact fun y hy ↦ absurd ((hK y hy).1.trans ((hK y hy).2.1.trans (hK y hy).2.2)) hT

private lemma continuousOn_pertEvolOp_left (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {T s a b : ℝ} (hB : ContinuousOn B (Icc 0 T))
    (hs : 0 ≤ s) (hsa : s ≤ a) (hbT : b ≤ T) (x : X) :
    ContinuousOn (fun r ↦ pertEvolOp T₀ B T r s x) (Icc a b) :=
  continuousOn_pertEvolOp_comp T₀ hB continuousOn_id continuousOn_const continuousOn_const
    fun _ hr ↦ ⟨hs, hsa.trans hr.1, hr.2.trans hbT⟩

/-- Volterra integral equation satisfied by `pertEvolOp`: for `0 ≤ s ≤ t ≤ T`,
`S t s x = T₀.realOperator (t - s) x + ∫ r in s..t, T₀.realOperator (t - r) (B r (S r s x))`. -/
theorem pertEvolOp_volterra_eq (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X} {T : ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (x : X) :
    pertEvolOp T₀ B T t s x =
      T₀.realOperator (t - s) x +
        ∫ r in s..t, T₀.realOperator (t - r) (B r (pertEvolOp T₀ B T r s x)) := by
  obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound; obtain ⟨M, hM0, hM⟩ := exists_bound_Icc hB
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  have hsum_d : Summable (fun n ↦ dysonTerm T₀ B n t s x) :=
    ((ContinuousLinearMap.apply ℝ X x).summable (summable_dysonOp T₀ B T t s)).congr
      fun n ↦ dysonOp_apply T₀ hB hs hst ht n x
  rw [pertEvolOp_apply_eq_tsum T₀ hB hs hst ht x, hsum_d.tsum_eq_zero_add, dysonTerm_zero]
  congr 1
  let F : ℕ → ℝ → X := fun n r ↦ T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x))
  have hF_bd : ∀ n : ℕ, ∀ r ∈ Icc s t, ‖F n r‖ ≤
      (m * Real.exp (w * (t - s)) * (m * M) * ‖x‖) *
        ((m * M * (t - s)) ^ n / (n.factorial : ℝ)) := fun n r hr ↦ by
    have hr_nn : 0 ≤ r - s := sub_nonneg.mpr hr.1
    have hrs : r - s ≤ t - s := sub_le_sub_right hr.2 s
    exact (dysonTerm_step_norm_le T₀ hb hM hM0 hs hr ht
      ((dysonTerm_add_smul_bound T₀ hb hB hM hM0 n hs hr.1 (hr.2.trans ht)).2.2 x)).trans
      ((by gcongr : (m * Real.exp (w * (t - s)) * (m * M) * ‖x‖) *
          ((m * M) ^ n / (n.factorial : ℝ) * (r - s) ^ n) ≤
        (m * Real.exp (w * (t - s)) * (m * M) * ‖x‖) *
          ((m * M) ^ n / (n.factorial : ℝ) * (t - s) ^ n)).trans_eq
        (by rw [mul_pow (m * M) (t - s) n]; ring))
  have hswap : (∑' n : ℕ, dysonTerm T₀ B (n + 1) t s x) =
      ∫ r in s..t, ∑' n : ℕ, T₀.realOperator (t - r) (B r (dysonTerm T₀ B n r s x)) := by
    simp_rw [dysonTerm_succ]
    exact (intervalIntegral_tsum_of_continuousOn_le (f := F) hst le_rfl hst le_rfl (fun n ↦
      T₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        ((hB.mono (Icc_subset_Icc hs ht)).clm_apply
          ((dysonTerm_continuousOn T₀ hB n x).comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun r hr ↦ ⟨hs, hr.1, hr.2.trans ht⟩)))
      ((Real.summable_pow_div_factorial (m * M * (t - s))).mul_left _) hF_bd).symm
  rw [hswap]; refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le hst] at hr
  have hsum_r : Summable (fun n ↦ dysonTerm T₀ B n r s x) :=
    ((ContinuousLinearMap.apply ℝ X x).summable (summable_dysonOp T₀ B T r s)).congr
      fun n ↦ dysonOp_apply T₀ hB hs hr.1 (hr.2.trans ht) n x
  rw [pertEvolOp_apply_eq_tsum T₀ hB hs hr.1 (hr.2.trans ht) x,
    (B r).map_tsum hsum_r, (T₀.realOperator (t - r)).map_tsum ((B r).summable hsum_r)]

/-- Cocycle (semigroupoid) law `(S t s).comp (S s r) = S t r` for `0 ≤ r ≤ s ≤ t ≤ T`. -/
theorem pertEvolOp_comp (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X} {T : ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) {t s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    (pertEvolOp T₀ B T t s).comp (pertEvolOp T₀ B T s r) = pertEvolOp T₀ B T t r := by
  ext x; simp only [ContinuousLinearMap.comp_apply]
  set y := pertEvolOp T₀ B T s r x
  let h : ℝ → X := fun τ ↦ pertEvolOp T₀ B T τ s y - pertEvolOp T₀ B T τ r x
  refine sub_eq_zero.mp (volterra_unique T₀ (hr.trans hrs) (hst.trans ht) hB
    ((continuousOn_pertEvolOp_left T₀ hB (hr.trans hrs) le_rfl le_rfl y).sub
      (continuousOn_pertEvolOp_left T₀ hB hr hrs le_rfl x)) (fun τ hτ ↦ ?_) t ⟨hst, ht⟩)
  have hSx : ContinuousOn (fun u ↦ B u (pertEvolOp T₀ B T u r x)) (Icc r τ) :=
    (hB.mono (Icc_subset_Icc hr hτ.2)).clm_apply
      (continuousOn_pertEvolOp_left T₀ hB hr le_rfl hτ.2 x)
  have hSy : ContinuousOn (fun u ↦ B u (pertEvolOp T₀ B T u s y)) (Icc s τ) :=
    (hB.mono (Icc_subset_Icc (hr.trans hrs) hτ.2)).clm_apply
      (continuousOn_pertEvolOp_left T₀ hB (hr.trans hrs) le_rfl hτ.2 y)
  have hfront : T₀.realOperator (τ - s) y = T₀.realOperator (τ - r) x +
      ∫ u in r..s, T₀.realOperator (τ - u) (B u (pertEvolOp T₀ B T u r x)) := by
    rw [show y = T₀.realOperator (s - r) x +
        ∫ u in r..s, T₀.realOperator (s - u) (B u (pertEvolOp T₀ B T u r x)) from
          pertEvolOp_volterra_eq T₀ hB hr hrs (hτ.1.trans hτ.2) x,
      map_add, ← T₀.realOperator_add_apply (τ - s) (s - r) (sub_nonneg.mpr hτ.1)
        (sub_nonneg.mpr hrs) x, show (τ - s) + (s - r) = τ - r by ring,
      ← (T₀.realOperator (τ - s)).intervalIntegral_comp_comm
        (intervalIntegrable_realOperator_sub T₀ hSx (t := s) le_rfl hrs hτ.1)]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [uIcc_of_le hrs] at hu
    rw [← T₀.realOperator_add_apply (τ - s) (s - u) (sub_nonneg.mpr hτ.1)
      (sub_nonneg.mpr hu.2) _, show (τ - s) + (s - u) = τ - u by ring]
  change pertEvolOp T₀ B T τ s y - pertEvolOp T₀ B T τ r x =
    ∫ u in s..τ, T₀.realOperator (τ - u) (B u (h u))
  rw [pertEvolOp_volterra_eq T₀ hB (hr.trans hrs) hτ.1 hτ.2 y,
    pertEvolOp_volterra_eq T₀ hB hr (hrs.trans hτ.1) hτ.2 x,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_realOperator_sub T₀ hSx (t := τ) le_rfl hrs hτ.1)
      (intervalIntegrable_realOperator_sub T₀ hSx (t := τ) hrs hτ.1 le_rfl),
    hfront, show ∀ a b c d : X, ((a + c) + b) - (a + (c + d)) = b - d by intro _ _ _ _; abel,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_realOperator_sub T₀ hSy (t := τ) le_rfl hτ.1 le_rfl)
      (intervalIntegrable_realOperator_sub T₀ hSx (t := τ) hrs hτ.1 le_rfl)]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp only [h, map_sub]

/-- `pertEvolOp T₀ B T` defines a continuous-time linear evolution family on `Set.Icc 0 T`. -/
theorem isEvolutionFamilyOn_pertEvolOp (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X}
    {T : ℝ} (hB : ContinuousOn B (Set.Icc 0 T)) :
    Dynamics.IsEvolutionFamilyOn (Set.Icc 0 T) (pertEvolOp T₀ B T) :=
  ⟨fun t _ ↦ pertEvolOp_self T₀ B T t,
    fun _ ht _ _ _ hr hrs hst ↦ pertEvolOp_comp T₀ hB hr.1 hrs hst ht.2,
    fun _ hs v ↦ (continuousOn_pertEvolOp_left T₀ hB hs.1 le_rfl le_rfl v).mono
      fun _ h ↦ ⟨h.2, h.1.2⟩⟩

end DysonSeries

/-! ### 4. Variation of constants, `C^1` classical solutions, and uniqueness -/

section VariationDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Variation-of-constants trajectory `u(t) = S(t, s) x + ∫ r in s..t, S(t, r) (g r)` for
an evolution family `S`. -/
def pertVariationOfConstants (S : ℝ → ℝ → X →L[ℝ] X) (g : ℝ → X) (s : ℝ) (x : X)
    (t : ℝ) : X :=
  S t s x + ∫ r in s..t, S t r (g r)

/-- Function-level unfolding of `pertVariationOfConstants`. -/
theorem pertVariationOfConstants_def (S : ℝ → ℝ → X →L[ℝ] X) (g : ℝ → X) (s : ℝ) (x : X) :
    pertVariationOfConstants S g s x = fun t ↦ S t s x + ∫ r in s..t, S t r (g r) := by
  ext t; rw [pertVariationOfConstants]

/-- Pointwise evaluation of `pertVariationOfConstants`. -/
@[simp, grind =]
theorem pertVariationOfConstants_apply (S : ℝ → ℝ → X →L[ℝ] X) (g : ℝ → X) (s : ℝ) (x : X)
    (t : ℝ) : pertVariationOfConstants S g s x t = S t s x + ∫ r in s..t, S t r (g r) := by
  rw [pertVariationOfConstants]

end VariationDef

section VariationOfConstants

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma eqOn_of_volterra_perturbed (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g u v : ℝ → X} {s T : ℝ} {x : X} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Icc 0 T)) (hg : ContinuousOn g (Icc s T))
    (hu : ContinuousOn u (Icc s T)) (hv : ContinuousOn v (Icc s T))
    (hu_eq : ∀ t ∈ Icc s T,
      u t = T₀.realOperator (t - s) x + ∫ r in s..t, T₀.realOperator (t - r) (B r (u r) + g r))
    (hv_eq : ∀ t ∈ Icc s T,
      v t = T₀.realOperator (t - s) x + ∫ r in s..t, T₀.realOperator (t - r) (B r (v r) + g r)) :
    Set.EqOn u v (Icc s T) := by
  have hint (w : ℝ → X) (hw : ContinuousOn w (Icc s T)) {t : ℝ} (ht : t ∈ Icc s T) :
      IntervalIntegrable (fun r ↦ T₀.realOperator (t - r) (B r (w r) + g r)) volume s t :=
    intervalIntegrable_realOperator_sub T₀ (((hB.mono (Icc_subset_Icc hs ht.2)).clm_apply
      (hw.mono (Icc_subset_Icc_right ht.2))).add (hg.mono (Icc_subset_Icc_right ht.2)))
      le_rfl ht.1 le_rfl
  refine fun t ht ↦ sub_eq_zero.mp (volterra_unique T₀ hs hsT hB (hu.sub hv) (fun τ hτ ↦ ?_) t ht)
  simp only [Pi.sub_apply]
  rw [hu_eq τ hτ, hv_eq τ hτ, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hint u hu hτ) (hint v hv hτ)]
  exact intervalIntegral.integral_congr fun r _ ↦ by
    rw [← map_sub, add_sub_add_right_eq_sub, ← (B r).map_sub]

private lemma continuousOn_pertDuhamel (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Icc 0 T)) (hg : ContinuousOn g (Icc s T)) :
    ContinuousOn (fun t ↦ ∫ r in s..t, pertEvolOp T₀ B T t r (g r)) (Icc s T) :=
  (continuousOn_param_primitive_Icc (Φ := fun t r ↦ pertEvolOp T₀ B T (max t r) r (g r)) hsT
    (continuousOn_pertEvolOp_comp T₀ hB (continuous_fst.max continuous_snd).continuousOn
      continuousOn_snd (hg.comp continuousOn_snd fun _ hp ↦ hp.2)
      fun _ hp ↦ ⟨hs.trans hp.2.1, le_max_right _ _, max_le hp.1.2 hp.2.2⟩)).congr
    fun t ht ↦ intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; rw [max_eq_left hr.2]

/-- Continuity of `pertVariationOfConstants (pertEvolOp T₀ B T) g s x` on `[s, T]`. -/
theorem pertVariationOfConstants_continuousOn (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc s T)) (x : X) :
    ContinuousOn (pertVariationOfConstants (pertEvolOp T₀ B T) g s x) (Set.Icc s T) :=
  ((continuousOn_pertEvolOp_left T₀ hB hs le_rfl le_rfl x).add
    (continuousOn_pertDuhamel T₀ hs hsT hB hg)).congr fun _ _ ↦ pertVariationOfConstants_apply ..

/-- Volterra integral identity for `u = pertVariationOfConstants (pertEvolOp T₀ B T) g s x` on
`[s, T]`. -/
theorem pertVariationOfConstants_volterra_eq (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc s T)) (x : X)
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    pertVariationOfConstants (pertEvolOp T₀ B T) g s x t =
      T₀.realOperator (t - s) x +
        ∫ r in s..t, T₀.realOperator (t - r)
          (B r (pertVariationOfConstants (pertEvolOp T₀ B T) g s x r) + g r) := by
  let G : ℝ → ℝ → X :=
    fun τ r ↦ T₀.realOperator (t - r) (B r (pertEvolOp T₀ B T (max τ r) τ (g τ)))
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc s t ×ˢ Icc s t) :=
    T₀.continuousOn_realOperator_apply (continuous_const.sub continuous_snd).continuousOn
      ((hB.comp continuousOn_snd
          fun _ (hp : _ ∈ Icc s t ×ˢ Icc s t) ↦ ⟨hs.trans hp.2.1, hp.2.2.trans ht.2⟩).clm_apply
        (continuousOn_pertEvolOp_comp T₀ hB (continuous_fst.max continuous_snd).continuousOn
          continuousOn_fst (hg.comp continuousOn_fst fun _ hp ↦ ⟨hp.1.1, hp.1.2.trans ht.2⟩)
          fun _ hp ↦ ⟨hs.trans hp.1.1, le_max_left _ _,
            max_le (hp.1.2.trans ht.2) (hp.2.2.trans ht.2)⟩))
  have hLHS : (∫ τ in s..t, pertEvolOp T₀ B T t τ (g τ)) =
      (∫ τ in s..t, T₀.realOperator (t - τ) (g τ)) +
        ∫ r in s..t,
          T₀.realOperator (t - r) (B r (∫ τ in s..r, pertEvolOp T₀ B T r τ (g τ))) := by
    have hsplit : (∫ τ in s..t, pertEvolOp T₀ B T t τ (g τ)) =
        ∫ τ in s..t, (T₀.realOperator (t - τ) (g τ) + ∫ r in τ..t, G τ r) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le ht.1] at hτ
      rw [pertEvolOp_volterra_eq T₀ hB (hs.trans hτ.1) hτ.2 ht.2 (g τ)]
      exact congrArg (_ + ·) (intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hτ.2] at hr; simp only [G, max_eq_right hr.1])
    rw [hsplit, intervalIntegral.integral_add
        (intervalIntegrable_realOperator_sub T₀ (t := t) hg le_rfl ht.1 ht.2)
        (uIcc_of_le ht.1 ▸ continuousOn_param_integral_Icc ht.1 hG_cont continuousOn_id
          continuousOn_const (fun _ hτ ↦ hτ) fun _ _ ↦ right_mem_Icc.mpr ht.1).intervalIntegrable,
      ← intervalIntegral_triangle_swap (F := fun r τ ↦ G τ r) ht.1
        (hG_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)]
    refine congrArg (_ + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
    rw [uIcc_of_le ht.1] at hr
    have hint_in : IntervalIntegrable (fun τ ↦ pertEvolOp T₀ B T r τ (g τ)) volume s r :=
      intervalIntegrable_Icc (continuousOn_pertEvolOp_comp T₀ hB continuousOn_const
        continuousOn_id (hg.mono (Icc_subset_Icc_right (hr.2.trans ht.2)))
        fun _ hτ ↦ ⟨hs.trans hτ.1, hτ.2, hr.2.trans ht.2⟩) le_rfl hr.1 le_rfl
    rw [← ContinuousLinearMap.comp_apply (T₀.realOperator (t - r)) (B r),
      ← ((T₀.realOperator (t - r)).comp (B r)).intervalIntegral_comp_comm hint_in]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ; simp only [G, max_eq_right hτ.2, ContinuousLinearMap.comp_apply]
  have hintA := intervalIntegrable_realOperator_sub T₀ (t := t)
    ((hB.mono (Icc_subset_Icc hs ht.2)).clm_apply
      (continuousOn_pertEvolOp_left T₀ hB hs le_rfl ht.2 x)) le_rfl ht.1 le_rfl
  have hintB := intervalIntegrable_realOperator_sub T₀ (t := t)
    ((hB.mono (Icc_subset_Icc hs ht.2)).clm_apply
      ((continuousOn_pertDuhamel T₀ hs hsT hB hg).mono (Icc_subset_Icc_right ht.2)))
    le_rfl ht.1 le_rfl
  rw [pertVariationOfConstants_apply, pertEvolOp_volterra_eq T₀ hB hs ht.1 ht.2 x, hLHS,
    show ∀ a b c d : X, (a + b) + (d + c) = a + (b + c + d) by intro _ _ _ _; abel,
    ← intervalIntegral.integral_add hintA hintB, ← intervalIntegral.integral_add (hintA.add hintB)
      (intervalIntegrable_realOperator_sub T₀ (t := t) hg le_rfl ht.1 ht.2)]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun r _ ↦ by
    simp only [pertVariationOfConstants_apply, map_add])

private lemma exists_derivative_volterra_fixedPoint (T₀ : StronglyContinuousSemigroup X)
    {B B' : ℝ → X →L[ℝ] X} (g : ℝ → X) {g' : ℝ → X} {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Icc 0 T)) (hB' : ContinuousOn B' (Icc 0 T))
    (hg' : ContinuousOn g' (Icc s T)) {x : X} (hx : x ∈ T₀.domain) :
    ∃ v : ℝ → X, ContinuousOn v (Icc s T) ∧ ∀ t ∈ Icc s T,
      v t = T₀.realOperator (t - s) (T₀.generator ⟨x, T₀.generator_domain.symm ▸ hx⟩ + B s x +
        g s) +
        ∫ r in s..t, T₀.realOperator (t - r) (B r (v r) + B' r (x + ∫ η in s..r, v η) + g' r) := by
  obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound
  obtain ⟨M, hM0, hM⟩ := exists_bound_Icc hB; obtain ⟨M', hM'0, hM'⟩ := exists_bound_Icc hB'
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  let y₀ : X := T₀.generator ⟨x, T₀.generator_domain.symm ▸ hx⟩ + B s x + g s
  let v₀ : ℝ → X := fun t ↦ T₀.realOperator (t - s) y₀ +
    ∫ r in s..t, T₀.realOperator (t - r) (B' r x + g' r)
  let L : (ℝ → X) → (ℝ → X) := fun h t ↦
    ∫ r in s..t, T₀.realOperator (t - r) (B r (h r) + B' r (∫ η in s..r, h η))
  have hB_sub := hB.mono (Icc_subset_Icc hs le_rfl)
  have hB'_sub := hB'.mono (Icc_subset_Icc hs le_rfl)
  have hv₀_cont : ContinuousOn v₀ (Icc s T) :=
    (T₀.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
      continuousOn_const).add (continuousOn_param_primitive_Icc hsT
      (T₀.continuousOn_realOperator_apply (continuousOn_fst.sub continuousOn_snd)
        (((hB'_sub.clm_apply (continuousOn_const (c := x))).add hg').comp continuousOn_snd
          fun _ hp ↦ hp.2)))
  have hL_ic {h : ℝ → X} (hh : ContinuousOn h (Icc s T)) :
      ContinuousOn (fun r ↦ B r (h r) + B' r (∫ η in s..r, h η)) (Icc s T) :=
    (hB_sub.clm_apply hh).add (hB'_sub.clm_apply
      (continuousOn_param_primitive_Icc hsT (hh.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hL_cont {h : ℝ → X} (hh : ContinuousOn h (Icc s T)) : ContinuousOn (L h) (Icc s T) :=
    continuousOn_param_primitive_Icc hsT (T₀.continuousOn_realOperator_apply
      (continuousOn_fst.sub continuousOn_snd) ((hL_ic hh).comp continuousOn_snd fun _ hp ↦ hp.2))
  obtain ⟨K, hK0, hK⟩ := exists_bound_Icc hv₀_cont
  set C : ℝ := m * Real.exp (max w 0 * (T - s)) * (M + M' * (T - s))
  have hC0 : 0 ≤ C := by positivity
  have hstep : ∀ {h : ℝ → X} {n : ℕ}, ContinuousOn h (Icc s T) →
      (∀ t ∈ Icc s T, ‖h t‖ ≤ K * ((C * (t - s)) ^ n / (n.factorial : ℝ))) →
      ∀ {t r : ℝ}, t ∈ Icc s T → r ∈ Icc s t →
        ‖T₀.realOperator (t - r) (B r (h r) + B' r (∫ η in s..r, h η))‖ ≤
          C * K * C ^ n / (n.factorial : ℝ) * (r - s) ^ n := by
    intro h n hh hbd t r ht hr
    have hr_icc : r ∈ Icc s T := ⟨hr.1, hr.2.trans ht.2⟩
    have hr_nn : 0 ≤ r - s := sub_nonneg.mpr hr.1
    have hbd_int : ‖∫ η in s..r, h η‖ ≤
        (T - s) * (K * ((C * (r - s)) ^ n / (n.factorial : ℝ))) := by
      have h1 := (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1
          (intervalIntegrable_Icc hh le_rfl hr.1 hr_icc.2).norm
          (intervalIntegrable_const (c := K * ((C * (r - s)) ^ n / (n.factorial : ℝ))))
          fun η hη ↦ (hbd η ⟨hη.1, hη.2.trans hr_icc.2⟩).trans (by
            have := sub_nonneg.mpr hη.1; have := sub_le_sub_right hη.2 s; gcongr))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans (by have := sub_le_sub_right hr_icc.2 s; gcongr)
    have hT0 := hb.norm_le_mul_exp_max_zero_mul_of_le (t₀ := T - s)
      (sub_nonneg.mpr hr.2) (by linarith [hr.1, ht.2])
    have hBr := hM r ⟨hs.trans hr_icc.1, hr_icc.2⟩
    have hB'r := hM' r ⟨hs.trans hr_icc.1, hr_icc.2⟩
    have hhr := hbd r hr_icc
    refine (((T₀.realOperator (t - r)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((B r).le_opNorm _) ((B' r).le_opNorm _))) (norm_nonneg _))).trans
      ((by gcongr : ‖T₀.realOperator (t - r)‖ * (‖B r‖ * ‖h r‖ + ‖B' r‖ * ‖∫ η in s..r, h η‖) ≤
        m * Real.exp (max w 0 * (T - s)) * (M * (K * ((C * (r - s)) ^ n / (n.factorial : ℝ))) +
          M' * ((T - s) * (K * ((C * (r - s)) ^ n / (n.factorial : ℝ)))))).trans_eq ?_)
    rw [mul_pow C (r - s) n]
    change _ = (m * Real.exp (max w 0 * (T - s)) * (M + M' * (T - s))) *
      K * C ^ n / (n.factorial : ℝ) * (r - s) ^ n
    ring
  have hiter : ∀ n : ℕ, ContinuousOn (L^[n] v₀) (Icc s T) ∧
      ∀ t ∈ Icc s T, ‖(L^[n] v₀) t‖ ≤ K * ((C * (t - s)) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => exact ⟨hv₀_cont, fun t ht ↦ by simpa using hK t ht⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hL_cont ih.1, fun t ht ↦ ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_realOperator_sub T₀ (t := t) (hL_ic ih.1) le_rfl ht.1 ht.2).norm
          (Continuous.intervalIntegrable (by fun_prop) s t)
          fun r hr ↦ hstep ih.1 ih.2 ht hr)).trans_eq ?_⟩
      rw [show (fun r ↦ C * K * C ^ n / (n.factorial : ℝ) * (r - s) ^ n) =
          fun r ↦ (C * K) * (C ^ n / (n.factorial : ℝ) * (r - s) ^ n) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, integral_sub_left_pow_div_factorial,
        mul_pow C (t - s) (n + 1), pow_succ C n]
      ring
  let v : ℝ → X := fun t ↦ ∑' n : ℕ, (L^[n] v₀) t
  have hv_sum (t : ℝ) (ht : t ∈ Icc s T) : Summable (fun n ↦ (L^[n] v₀) t) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C * (t - s))).mul_left K)
      fun n ↦ (hiter n).2 t ht
  have hv_cont : ContinuousOn v (Icc s T) := continuousOn_tsum (fun n ↦ (hiter n).1)
    ((Real.summable_pow_div_factorial (C * (T - s))).mul_left K) fun n t ht ↦
      ((hiter n).2 t ht).trans (by
        have := sub_nonneg.mpr ht.1; have := sub_le_sub_right ht.2 s; gcongr)
  refine ⟨v, hv_cont, fun t ht ↦ ?_⟩
  have hLv_eq : L v t = ∑' n : ℕ, (L^[n + 1] v₀) t := by
    let F : ℕ → ℝ → X := fun n r ↦
      T₀.realOperator (t - r) (B r ((L^[n] v₀) r) + B' r (∫ η in s..r, (L^[n] v₀) η))
    have hF_bd : ∀ n, ∀ r ∈ Icc s t,
        ‖F n r‖ ≤ (C * K) * ((C * (T - s)) ^ n / (n.factorial : ℝ)) := fun n r hr ↦ by
      have := sub_nonneg.mpr hr.1; have := sub_le_sub_right (hr.2.trans ht.2) s
      exact (hstep (hiter n).1 (hiter n).2 ht hr).trans
        ((by gcongr : C * K * C ^ n / (n.factorial : ℝ) * (r - s) ^ n ≤
          C * K * C ^ n / (n.factorial : ℝ) * (T - s) ^ n).trans_eq (by rw [mul_pow C]; ring))
    have hswap := (intervalIntegral_tsum_of_continuousOn_le (f := F) ht.1 le_rfl ht.1 le_rfl
      (fun n ↦ T₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        ((hL_ic (hiter n).1).mono (Icc_subset_Icc_right ht.2)))
      ((Real.summable_pow_div_factorial (C * (T - s))).mul_left (C * K)) hF_bd).symm
    rw [tsum_congr fun n ↦ (congrFun (Function.iterate_succ_apply' L n v₀) t :
      (L^[n + 1] v₀) t = ∫ r in s..t, F n r), hswap]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le ht.1] at hr
    have hr_icc : r ∈ Icc s T := ⟨hr.1, hr.2.trans ht.2⟩
    have hr_bd : ∀ n, ∀ η ∈ Icc s r,
        ‖(L^[n] v₀) η‖ ≤ K * ((C * (T - s)) ^ n / (n.factorial : ℝ)) := fun n η hη ↦ by
      have := sub_nonneg.mpr hη.1; have := sub_le_sub_right (hη.2.trans hr_icc.2) s
      exact ((hiter n).2 η ⟨hη.1, hη.2.trans hr_icc.2⟩).trans (by gcongr)
    have hr_int_eq := intervalIntegral_tsum_of_continuousOn_le hr.1 le_rfl hr.1 le_rfl
      (fun n ↦ (hiter n).1.mono (Icc_subset_Icc_right hr_icc.2))
      ((Real.summable_pow_div_factorial (C * (T - s))).mul_left K) hr_bd
    have hsum_int : Summable (fun n ↦ ∫ η in s..r, (L^[n] v₀) η) :=
      Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C * (T - s))).mul_left
        (K * (T - s))) fun n ↦ by
          have hrs : r - s ≤ T - s := sub_le_sub_right hr_icc.2 s
          have h1 := (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
            (intervalIntegral.integral_mono_on hr.1 (intervalIntegrable_Icc
              ((hiter n).1.mono (Icc_subset_Icc_right hr_icc.2)) le_rfl hr.1 le_rfl).norm
              intervalIntegrable_const (hr_bd n))
          rw [intervalIntegral.integral_const, smul_eq_mul] at h1
          exact h1.trans ((by gcongr : (r - s) * (K * ((C * (T - s)) ^ n / (n.factorial : ℝ))) ≤
            (T - s) * (K * ((C * (T - s)) ^ n / (n.factorial : ℝ)))).trans_eq (by ring))
    have hB1 := (B r).summable (hv_sum r hr_icc); have hB2 := (B' r).summable hsum_int
    change T₀.realOperator (t - r) (B r (v r) + B' r (∫ η in s..r, v η)) = ∑' n, F n r
    rw [hr_int_eq, (B r).map_tsum (hv_sum r hr_icc), (B' r).map_tsum hsum_int,
      ← hB1.tsum_add hB2, (T₀.realOperator (t - r)).map_tsum (hB1.add hB2)]
  have hfp : v t = v₀ t + L v t := by
    dsimp only [v]; rw [hLv_eq, (hv_sum t ht).tsum_eq_zero_add, Function.iterate_zero_apply]
  rw [hfp]; dsimp only [y₀, v₀, L]
  have hint1 : IntervalIntegrable
      (fun r ↦ T₀.realOperator (t - r) (B' r x + g' r)) volume s t :=
    intervalIntegrable_realOperator_sub T₀
      (((hB'.mono (Icc_subset_Icc hs ht.2)).clm_apply (continuousOn_const (c := x))).add
        (hg'.mono (Icc_subset_Icc_right ht.2))) le_rfl ht.1 le_rfl
  have hint2 : IntervalIntegrable
      (fun r ↦ T₀.realOperator (t - r) (B r (v r) + B' r (∫ η in s..r, v η))) volume s t :=
    intervalIntegrable_realOperator_sub T₀ (t := t)
      ((hL_ic hv_cont).mono (Icc_subset_Icc_right ht.2)) le_rfl ht.1 le_rfl
  rw [add_assoc, ← intervalIntegral.integral_add hint1 hint2]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun r _ ↦ by
    rw [← map_add (T₀.realOperator (t - r)), map_add (B' r)]; congr 1; abel)

private lemma duhamel_mem_domain_of_hasDerivWithinAt (T₀ : StronglyContinuousSemigroup X)
    {h u : ℝ → X} {x : X} {L : ℝ} (hL : 0 ≤ L) (hh : ContinuousOn h (Icc 0 L))
    (hu_eq : ∀ σ ∈ Icc 0 L, u σ = T₀.duhamel h x σ) {τ : ℝ} (hτ : τ ∈ Ioc 0 L)
    {v' : X} (hderiv : HasDerivWithinAt u v' (Icc 0 L) τ) :
    ∃ hdom : u τ ∈ T₀.domain,
      T₀.generator ⟨u τ, T₀.generator_domain.symm ▸ hdom⟩ = v' - h τ := by
  let h_ext : ℝ → X := fun σ ↦ h (clampIcc 0 L σ)
  have hh_ext : Continuous h_ext := hh.comp_continuous (continuous_clampIcc 0 L) (clampIcc_mem hL)
  let u_ext : ℝ → X := T₀.duhamel h_ext x
  have hu_ext_eq : ∀ σ ∈ Icc 0 L, u_ext σ = u σ := fun σ hσ ↦ by
    dsimp only [u_ext]
    rw [hu_eq σ hσ, T₀.duhamel_eq_add_intervalIntegral h_ext x hσ.1,
      T₀.duhamel_eq_add_intervalIntegral h x hσ.1]
    exact congrArg (_ + ·) (intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [uIcc_of_le hσ.1] at hρ; simp [h_ext, clampIcc_eq ⟨hρ.1, hρ.2.trans hσ.2⟩])
  have hmild := T₀.isInhomogeneousMildSolution_duhamel hh_ext.continuousOn x
  have hdom_int : ∀ σ ∈ Icc 0 L,
      ∃ hdom : (∫ ρ in (0 : ℝ)..σ, u_ext ρ) ∈ T₀.generator.domain,
        T₀.generator ⟨∫ ρ in (0 : ℝ)..σ, u_ext ρ, hdom⟩ =
          u_ext σ - x - ∫ ρ in (0 : ℝ)..σ, h_ext ρ := fun σ hσ ↦
    have heq_u : (∫ ρ in (0 : ℝ)..σ, u_ext ρ) = ∫ ρ in Ioc 0 σ, T₀.duhamel h_ext x ρ :=
      intervalIntegral.integral_of_le hσ.1
    ⟨heq_u ▸ hmild.integral_mem_domain hσ.1, (congrArg T₀.generator (Subtype.ext heq_u)).trans
      ((hmild.map_integral_eq hσ.1).trans (by
        dsimp only [u_ext]; rw [intervalIntegral.integral_of_le hσ.1]))⟩
  let φ : ℝ → X := fun δ ↦ δ⁻¹ • ∫ ρ in (τ - δ)..τ, u_ext ρ
  let ψ : ℝ → X := fun δ ↦ δ⁻¹ • (u_ext τ - u_ext (τ - δ)) - δ⁻¹ • ∫ ρ in (τ - δ)..τ, h_ext ρ
  have hgraph_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (φ δ, ψ δ) ∈ T₀.generator.graph := by
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with δ hδ
    have hτδ_icc : τ - δ ∈ Icc 0 L := ⟨by linarith [hδ.2], by linarith [hδ.1, hτ.2]⟩
    obtain ⟨hd1, he1⟩ := hdom_int τ (Ioc_subset_Icc_self hτ)
    obtain ⟨hd2, he2⟩ := hdom_int (τ - δ) hτδ_icc
    have hint_u : ContinuousOn u_ext (Icc 0 L) := hmild.continuousOn.mono fun _ h ↦ h.1
    have hint_split := (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_Icc hint_u le_rfl hτ.1.le hτ.2)
      (intervalIntegrable_Icc hint_u le_rfl hτδ_icc.1 hτδ_icc.2)).symm
    have hint_hsplit := (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hh_ext.intervalIntegrable 0 τ) (hh_ext.intervalIntegrable 0 (τ - δ))).symm
    have hdom_φ : φ δ ∈ T₀.generator.domain :=
      T₀.generator.domain.smul_mem δ⁻¹ (hint_split ▸ T₀.generator.domain.sub_mem hd1 hd2)
    refine (LinearPMap.mem_graph_iff T₀.generator).mpr ⟨⟨φ δ, hdom_φ⟩, rfl, ?_⟩
    rw [show (⟨φ δ, hdom_φ⟩ : T₀.generator.domain) = δ⁻¹ • (⟨_, hd1⟩ - ⟨_, hd2⟩) from
        Subtype.ext (by simp [φ, hint_split]),
      T₀.generator.map_smul, T₀.generator.map_sub, he1, he2]
    simp only [ψ, hint_hsplit, smul_sub]; abel
  have hφ_lim : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (u τ)) := by
    have hlim := tendsto_inv_smul_integral_sub (hmild.continuousOn.comp_continuous
      (continuous_clampIcc 0 L) fun σ ↦ (clampIcc_mem hL σ).1) τ
    simp only [Function.comp_apply, clampIcc_eq (Ioc_subset_Icc_self hτ)] at hlim
    change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (u_ext τ)) at hlim
    rw [hu_ext_eq τ (Ioc_subset_Icc_self hτ)] at hlim
    refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hτ.1] with δ hδ
    refine congrArg (δ⁻¹ • ·) (intervalIntegral.integral_congr fun ρ hρ ↦ ?_)
    rw [uIcc_of_le (by linarith [hδ.1])] at hρ
    exact congrArg u_ext
      (clampIcc_eq (a := 0) (b := L) ⟨by linarith [hδ.2, hρ.1], hρ.2.trans hτ.2⟩)
  have hψ_lim : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (v' - h τ)) := by
    have hcomp_τ : Tendsto (fun δ ↦ τ - δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 L \ {τ}] τ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp),
          mem_of_superset (Ioo_mem_nhdsGT hτ.1) fun δ hδ ↦
            ⟨⟨by linarith [hδ.2], by linarith [hδ.1, hτ.2]⟩, (sub_lt_self τ hδ.1).ne⟩⟩
    have h1 : Tendsto (fun δ ↦ δ⁻¹ • (u_ext τ - u_ext (τ - δ))) (𝓝[>] (0 : ℝ)) (𝓝 v') := by
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv).comp hcomp_τ).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hτ.1] with δ hδ
      simp only [Function.comp_apply, slope_def_module, hu_ext_eq τ (Ioc_subset_Icc_self hτ),
        hu_ext_eq (τ - δ) ⟨by linarith [hδ.2], by linarith [hδ.1, hτ.2]⟩,
        sub_sub_cancel_left, inv_neg, neg_smul, ← smul_neg, neg_sub]
    exact h1.sub (by simpa [h_ext, clampIcc_eq (Ioc_subset_Icc_self hτ)] using
      tendsto_inv_smul_integral_sub hh_ext τ)
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff T₀.generator).mp
    (T₀.isClosed_generator.mem_of_tendsto (hφ_lim.prodMk_nhds hψ_lim) hgraph_mem)
  change (z : X) = u τ at hz1; change T₀.generator z = v' - h τ at hz2
  exact ⟨by rw [← T₀.generator_domain, ← hz1]; exact z.property,
    (congrArg T₀.generator (Subtype.ext hz1.symm)).trans hz2⟩

/-- Existence of a `C^1([s, T], X)` classical solution via variation of constants: when
`0 ≤ s ≤ T`, `x ∈ T₀.domain`, `B` is `C^1` on `[0, T]`, and `g` is `C^1` on `[s, T]`,
`pertVariationOfConstants` yields a `IsC1PerturbedClassicalSolution` for `T₀.generator`. -/
theorem isC1PerturbedClassicalSolution_pertVariationOfConstants
    (T₀ : StronglyContinuousSemigroup X) {B B' : ℝ → X →L[ℝ] X} {g g' : ℝ → X}
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt B (B' t) (Set.Icc 0 T) t)
    (hB' : ContinuousOn B' (Set.Icc 0 T))
    (hg_deriv : ∀ t ∈ Set.Icc s T, HasDerivWithinAt g (g' t) (Set.Icc s T) t)
    (hg' : ContinuousOn g' (Set.Icc s T)) {x : X} (hx : x ∈ T₀.domain) :
    IsC1PerturbedClassicalSolution T₀.generator B g s T x
      (pertVariationOfConstants (pertEvolOp T₀ B T) g s x) := by
  have hB : ContinuousOn B (Icc 0 T) := fun t ht ↦ (hB_deriv t ht).continuousWithinAt
  have hg : ContinuousOn g (Icc s T) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  obtain ⟨v, hv_cont, hv_eq⟩ := exists_derivative_volterra_fixedPoint T₀ g hs hsT hB hB' hg' hx
  let w : ℝ → X := fun t ↦ x + ∫ η in s..t, v η
  have hw_deriv (t : ℝ) (ht : t ∈ Icc s T) : HasDerivWithinAt w (v t) (Icc s T) t :=
    (hasDerivWithinAt_primitive_Icc hsT hv_cont ht).const_add x
  have hw_cont : ContinuousOn w (Icc s T) := fun t ht ↦ (hw_deriv t ht).continuousWithinAt
  let h : ℝ → X := fun r ↦ B r (w r) + g r
  let h' : ℝ → X := fun r ↦ B r (v r) + B' r (w r) + g' r
  have hh_deriv : ∀ r ∈ Icc s T, HasDerivWithinAt h (h' r) (Icc s T) r := fun r hr ↦ by
    convert (((hB_deriv r ⟨hs.trans hr.1, hr.2⟩).mono (Icc_subset_Icc hs le_rfl)).clm_apply
      (hw_deriv r hr)).add (hg_deriv r hr) using 1
    simp only [h']; abel
  have hh_cont : ContinuousOn h (Icc s T) := fun r hr ↦ (hh_deriv r hr).continuousWithinAt
  have hh'_cont : ContinuousOn h' (Icc s T) :=
    ((hB.mono (Icc_subset_Icc hs le_rfl)).clm_apply hv_cont).add
      ((hB'.mono (Icc_subset_Icc hs le_rfl)).clm_apply hw_cont) |>.add hg'
  have hw_volterra : ∀ t ∈ Icc s T, w t = T₀.realOperator (t - s) x +
      ∫ r in s..t, T₀.realOperator (t - r) (B r (w r) + g r) := fun t ht ↦ by
    let z : X := T₀.generator ⟨x, T₀.generator_domain.symm ▸ hx⟩
    have hF1 : ContinuousOn (fun p : ℝ × ℝ ↦ T₀.realOperator (p.1 - p.2) (h' p.2))
        (Icc s t ×ˢ Icc s t) :=
      T₀.continuousOn_realOperator_apply (continuousOn_fst.sub continuousOn_snd)
        (hh'_cont.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans ht.2⟩)
    have hterm (y : X) : IntervalIntegrable (fun ξ ↦ T₀.realOperator (ξ - s) y) volume s t :=
      (T₀.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
        continuousOn_const).intervalIntegrable
    have hint_w : (∫ ξ in s..t, v ξ) = (∫ ξ in s..t, T₀.realOperator (ξ - s) z) +
        (∫ ξ in s..t, T₀.realOperator (ξ - s) (h s)) +
        ∫ ξ in s..t, ∫ r in s..ξ, T₀.realOperator (ξ - r) (h' r) := by
      have hcongr : (∫ ξ in s..t, v ξ) = ∫ ξ in s..t,
          ((T₀.realOperator (ξ - s) z + T₀.realOperator (ξ - s) (h s)) +
            ∫ r in s..ξ, T₀.realOperator (ξ - r) (h' r)) :=
        intervalIntegral.integral_congr fun ξ hξ ↦ by
          rw [uIcc_of_le ht.1] at hξ; rw [hv_eq ξ ⟨hξ.1, hξ.2.trans ht.2⟩]
          simp [z, h, h', w, add_assoc, map_add]
      rw [hcongr, intervalIntegral.integral_add ((hterm z).add (hterm (h s)))
          (uIcc_of_le ht.1 ▸ continuousOn_param_primitive_Icc ht.1 hF1).intervalIntegrable,
        intervalIntegral.integral_add (hterm z) (hterm (h s))]
    have hpiece1 : (∫ ξ in s..t, T₀.realOperator (ξ - s) z) = T₀.realOperator (t - s) x - x := by
      rw [intervalIntegral.integral_comp_sub_right (fun u ↦ T₀.realOperator u z) s, sub_self]
      simpa only [z, T₀.realOperator_zero_apply] using
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (sub_nonneg.mpr ht.1)
          ((T₀.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self)
          (fun u hu ↦ (T₀.realOperator_hasDerivWithinAt_map_generator ⟨x, hx⟩ hu.1.le).mono
            Ioi_subset_Ici_self) ((T₀.continuous_realOperator_apply z).intervalIntegrable 0 _)
    have hpiece3 : (∫ ξ in s..t, ∫ r in s..ξ, T₀.realOperator (ξ - r) (h' r)) =
        (∫ r in s..t, T₀.realOperator (t - r) (h r)) -
          ∫ u in (0 : ℝ)..(t - s), T₀.realOperator u (h s) := by
      rw [intervalIntegral_triangle_swap ht.1 hF1,
        intervalIntegral.integral_congr fun r _ ↦ by
          rw [intervalIntegral.integral_comp_sub_right (fun u ↦ T₀.realOperator u (h' r)) r,
            sub_self],
        intervalIntegral_sub_triangle_swap ht.1 (T₀.continuousOn_realOperator_apply continuousOn_snd
          (hh'_cont.comp (f := fun p : ℝ × ℝ ↦ p.1) continuousOn_fst
            fun _ (hp : _ ∈ Icc s t ×ˢ Icc 0 (t - s)) ↦ ⟨hp.1.1, hp.1.2.trans ht.2⟩))]
      have hftc_in : (∫ u in (0 : ℝ)..(t - s), ∫ r in s..(t - u), T₀.realOperator u (h' r)) =
          ∫ u in (0 : ℝ)..(t - s), (T₀.realOperator u (h (t - u)) - T₀.realOperator u (h s)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr ht.1)] at hu
        have htu : s ≤ t - u := by linarith [hu.2]
        have hint_h' := intervalIntegrable_Icc hh'_cont le_rfl htu (by linarith [hu.1, ht.2])
        rw [(T₀.realOperator u).intervalIntegral_comp_comm hint_h',
          intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htu
            (hh_cont.mono (Icc_subset_Icc_right (by linarith [hu.1, ht.2])))
            (fun r hr ↦ ((hh_deriv r ⟨hr.1.le, hr.2.le.trans (by linarith [hu.1, ht.2])⟩
              ).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le
                (by linarith [hu.1, ht.2])))).hasDerivWithinAt) hint_h', map_sub]
      have hint_ht : IntervalIntegrable (fun u ↦ T₀.realOperator u (h (t - u))) volume 0 (t - s) :=
        intervalIntegrable_Icc (T₀.continuousOn_realOperator_apply continuousOn_id
          (hh_cont.comp (continuous_const.sub continuous_id).continuousOn
            fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩))
          le_rfl (sub_nonneg.mpr ht.1) le_rfl
      rw [hftc_in, intervalIntegral.integral_sub hint_ht
        ((T₀.continuous_realOperator_apply (h s)).intervalIntegrable 0 (t - s))]
      congr 1; simpa only [sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (fun r ↦ T₀.realOperator (t - r) (h r)) t (a := (0 : ℝ)) (b := t - s)
    calc w t = x + ∫ ξ in s..t, v ξ := rfl
      _ = T₀.realOperator (t - s) x + ∫ r in s..t, T₀.realOperator (t - r) (h r) := by
          rw [hint_w, hpiece1, hpiece3,
            intervalIntegral.integral_comp_sub_right (fun u ↦ T₀.realOperator u (h s)) s,
            sub_self]
          abel
  let u := pertVariationOfConstants (pertEvolOp T₀ B T) g s x
  have hu_cont := pertVariationOfConstants_continuousOn T₀ hs hsT hB hg x
  have hw_eq_u := eqOn_of_volterra_perturbed T₀ hs hsT hB hg hw_cont hu_cont hw_volterra
    (fun _ ht ↦ pertVariationOfConstants_volterra_eq T₀ hs hsT hB hg x ht)
  have hu_deriv (t : ℝ) (ht : t ∈ Icc s T) : HasDerivWithinAt u (v t) (Icc s T) t :=
    (hw_deriv t ht).congr (fun _ hr ↦ (hw_eq_u hr).symm) (hw_eq_u ht).symm
  have hu_start : u s = x := by simp [u]
  refine ⟨hu_start, v, hv_cont, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | hst
  · have hdom_x : x ∈ T₀.generator.domain := T₀.generator_domain.symm ▸ hx
    have hdom_s : u s ∈ T₀.generator.domain := hu_start ▸ hdom_x
    refine ⟨hdom_s, hu_deriv s ⟨le_rfl, hsT⟩, ?_⟩
    change v s = T₀.generator ⟨u s, hdom_s⟩ + B s (u s) + g s
    rw [congrArg T₀.generator (Subtype.ext hu_start : (⟨u s, hdom_s⟩ : T₀.generator.domain) =
      ⟨x, hdom_x⟩), hu_start]
    simpa only [sub_self, T₀.realOperator_zero_apply, intervalIntegral.integral_same, add_zero]
      using hv_eq s ⟨le_rfl, hsT⟩
  · let u_sh : ℝ → X := fun σ ↦ u (s + σ)
    let h_sh : ℝ → X := fun σ ↦ B (s + σ) (u_sh σ) + g (s + σ)
    have hshift : ContinuousOn (fun σ : ℝ ↦ s + σ) (Icc 0 (T - s)) :=
      (continuous_const.add continuous_id).continuousOn
    have hmaps : ∀ σ ∈ Icc 0 (T - s), s + σ ∈ Icc s T := fun σ hσ ↦
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hh_sh_cont : ContinuousOn h_sh (Icc 0 (T - s)) :=
      ((hB.comp hshift fun σ hσ ↦ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).clm_apply
        (hu_cont.comp hshift hmaps)).add (hg.comp hshift hmaps)
    have hu_sh_eq : ∀ σ ∈ Icc 0 (T - s), u_sh σ = T₀.duhamel h_sh x σ := fun σ hσ ↦ by
      change pertVariationOfConstants (pertEvolOp T₀ B T) g s x (s + σ) = T₀.duhamel h_sh x σ
      rw [pertVariationOfConstants_volterra_eq T₀ hs hsT hB hg x (hmaps σ hσ),
        T₀.duhamel_eq_add_intervalIntegral h_sh x hσ.1, add_sub_cancel_left]
      have hshift_int := intervalIntegral.integral_comp_add_left
        (fun r ↦ T₀.realOperator (s + σ - r)
          (B r (pertVariationOfConstants (pertEvolOp T₀ B T) g s x r) + g r))
        s (a := 0) (b := σ)
      rw [add_zero] at hshift_int; rw [← hshift_int]
      exact congrArg (_ + ·) (intervalIntegral.integral_congr fun ρ _ ↦ by
        simp [h_sh, u_sh, u, show s + σ - (s + ρ) = σ - ρ by ring])
    have hcomp_d : HasDerivWithinAt u_sh (v t) (Icc 0 (T - s)) (t - s) := by
      have hd := hu_deriv t ht; rw [show t = s + (t - s) by ring] at hd
      exact ((hd.scomp (t - s) ((hasDerivAt_id (t - s)).const_add s).hasDerivWithinAt
        hmaps).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by simp [show s + (t - s) = t by ring])
    obtain ⟨hdom_τ, hgen_τ⟩ := duhamel_mem_domain_of_hasDerivWithinAt T₀ (sub_nonneg.mpr hsT)
      hh_sh_cont hu_sh_eq ⟨sub_pos.mpr hst, sub_le_sub_right ht.2 s⟩ hcomp_d
    have hut : u t ∈ T₀.generator.domain := by rw [T₀.generator_domain]; simpa [u_sh] using hdom_τ
    refine ⟨hut, hu_deriv t ht, ?_⟩
    rw [show T₀.generator ⟨u t, hut⟩ = v t - (B t (u t) + g t) by simpa [u_sh, h_sh] using hgen_τ]
    abel

/-- Invariance of `T₀.domain` under the perturbed evolution operator `pertEvolOp T₀ B T t s`
when `B` is `C^1` on `[0, T]`. -/
theorem pertEvolOp_mem_domain (T₀ : StronglyContinuousSemigroup X) {B B' : ℝ → X →L[ℝ] X}
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hB_deriv : ∀ r ∈ Set.Icc 0 T, HasDerivWithinAt B (B' r) (Set.Icc 0 T) r)
    (hB' : ContinuousOn B' (Set.Icc 0 T)) {x : X} (hx : x ∈ T₀.domain) :
    pertEvolOp T₀ B T t s x ∈ T₀.domain := by
  obtain ⟨_, _, _, hderiv⟩ := isC1PerturbedClassicalSolution_pertVariationOfConstants T₀ hs
    (hst.trans ht) hB_deriv hB' (fun r _ ↦ hasDerivWithinAt_const r (Icc s T) (0 : X))
    continuousOn_const hx
  rw [← T₀.generator_domain]; simpa using (hderiv t ⟨hst, ht⟩).choose

private lemma isPerturbedClassicalSolution_eq_volterra (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} (hs : 0 ≤ s)
    (hB : ContinuousOn B (Icc 0 T)) (hg : ContinuousOn g (Icc s T))
    {x : X} {u : ℝ → X} (hu : IsPerturbedClassicalSolution T₀.generator B g s T x u)
    {t : ℝ} (ht : t ∈ Icc s T) :
    u t = T₀.realOperator (t - s) x + ∫ r in s..t, T₀.realOperator (t - r) (B r (u r) + g r) := by
  rcases ht.1.eq_or_lt with rfl | hst
  · simp [hu.apply_start]
  obtain ⟨hu_cont, hu_start, u', _, hu_d⟩ := hu
  let F : ℝ → X := fun r ↦ T₀.realOperator (t - r) (B r (u r) + g r)
  have hF_cont : ContinuousOn F (Icc s t) :=
    T₀.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (((hB.mono (Icc_subset_Icc hs ht.2)).clm_apply
        (hu_cont.mono (Icc_subset_Icc_right ht.2))).add (hg.mono (Icc_subset_Icc_right ht.2)))
  have hsub_eq : ∀ a ∈ Ioo s t, u t - T₀.realOperator (t - a) (u a) = ∫ r in a..t, F r := by
    intro a ha
    let φ : ℝ → X := fun r ↦ T₀.realOperator (t - r) (u r)
    have hφ_deriv : ∀ r ∈ Ioo a t, HasDerivWithinAt φ (F r) (Ioi r) r := fun r hr ↦ by
      obtain ⟨hur, hud, hueq⟩ := hu_d r ⟨ha.1.trans hr.1, hr.2.le.trans ht.2⟩
      have hdom_r : u r ∈ T₀.domain := T₀.generator_domain ▸ hur
      have hT_back : HasDerivWithinAt (fun ρ ↦ T₀.realOperator (t - ρ) (u r))
          (-T₀.realOperator (t - r) (T₀.generator ⟨u r, hur⟩)) (Ioi r) r := by
        have hfull := T₀.realOperator_hasDerivWithinAt_Ici ⟨u r, hdom_r⟩ (sub_pos.mpr hr.2).le
        rw [T₀.realOperator_generator_map ⟨u r, hdom_r⟩] at hfull
        exact (((hfull.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hr.2))).scomp r
          ((hasDerivAt_id r).const_sub t)).hasDerivWithinAt (s := Ioi r)).congr_deriv (by simp)
      rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self self_notMem_Ioi] at hT_back ⊢
      have hlim := (T₀.tendsto_realOperator_apply
        (((continuous_sub_left t).tendsto r).mono_left nhdsWithin_le_nhds)
        (((hud.hasDerivAt (Ioc_mem_nhds (ha.1.trans hr.1) (hr.2.trans_le ht.2))).tendsto_slope
          ).mono_left (nhdsWithin_mono (s := Ioi r) r fun _ h ↦ ne_of_gt h))).add hT_back
      rw [show T₀.realOperator (t - r) (u' r) +
          (-T₀.realOperator (t - r) (T₀.generator ⟨u r, hur⟩)) = F r by
        rw [hueq, map_add, map_add]; dsimp only [F]; rw [map_add]; abel] at hlim
      exact hlim.congr fun ρ ↦ by
        simp only [φ, slope_def_module, map_smul, map_sub, smul_sub]; abel
    simpa [φ] using (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha.2.le
      (T₀.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hu_cont.mono (Icc_subset_Icc ha.1.le ht.2)))
      hφ_deriv (intervalIntegrable_Icc hF_cont ha.1.le ha.2.le le_rfl)).symm
  have hLHS_lim : Tendsto (fun a ↦ u t - T₀.realOperator (t - a) (u a)) (𝓝[Ioo s t] s)
      (𝓝 (u t - T₀.realOperator (t - s) x)) := tendsto_const_nhds.sub
    (T₀.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
      (((hu_cont s ⟨le_rfl, hst.le.trans ht.2⟩).mono_left
        (nhdsWithin_mono s (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))).trans_eq
          (congrArg 𝓝 hu_start)))
  have hRHS_lim : Tendsto (fun a ↦ ∫ r in a..t, F r) (𝓝[Ioo s t] s) (𝓝 (∫ r in s..t, F r)) :=
    ((continuousOn_param_integral_Icc hst.le
      (hF_cont.comp (f := fun p : ℝ × ℝ ↦ p.2) continuousOn_snd
        fun _ (hp : _ ∈ Icc s t ×ˢ Icc s t) ↦ hp.2)
      continuousOn_id continuousOn_const
      (fun _ ha ↦ ha) (fun _ _ ↦ right_mem_Icc.mpr hst.le)) s
        (left_mem_Icc.mpr hst.le)).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  have hne : NeBot (𝓝[Ioo s t] s) :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hst.ne ▸ left_mem_Icc.mpr hst.le)
  exact eq_add_of_sub_eq' <| tendsto_nhds_unique
    (hLHS_lim.congr' (eventually_nhdsWithin_of_forall hsub_eq)) hRHS_lim

/-- Every classical solution on `[s, T]` with continuous forcing `g` is given by the
variation-of-constants formula `pertVariationOfConstants (pertEvolOp T₀ B T) g s x`. -/
theorem isPerturbedClassicalSolution_eq_pertVariationOfConstants
    (T₀ : StronglyContinuousSemigroup X) {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hB : ContinuousOn B (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc s T)) {x : X} {u : ℝ → X}
    (hu : IsPerturbedClassicalSolution T₀.generator B g s T x u) :
    Set.EqOn u (pertVariationOfConstants (pertEvolOp T₀ B T) g s x) (Set.Icc s T) :=
  eqOn_of_volterra_perturbed T₀ hs hsT hB hg hu.continuousOn
    (pertVariationOfConstants_continuousOn T₀ hs hsT hB hg x)
    (fun _ ht ↦ isPerturbedClassicalSolution_eq_volterra T₀ hs hB hg hu ht)
    (fun _ ht ↦ pertVariationOfConstants_volterra_eq T₀ hs hsT hB hg x ht)

/-- Uniqueness of classical solutions on `[s, T]` for `u'(t) = (A + B(t)) u(t) + g(t)`,
`u(s) = x`, without requiring continuity of `g`. -/
theorem isPerturbedClassicalSolution_unique (T₀ : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {g : ℝ → X} {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hB : ContinuousOn B (Set.Icc 0 T)) {x : X} {u v : ℝ → X}
    (hu : IsPerturbedClassicalSolution T₀.generator B g s T x u)
    (hv : IsPerturbedClassicalSolution T₀.generator B g s T x v) :
    Set.EqOn u v (Set.Icc s T) := fun t ht ↦ by
  have hz := isPerturbedClassicalSolution_eq_pertVariationOfConstants T₀ hs hsT hB
    continuousOn_const (hu.sub_same_forcing hv) ht
  change u t - v t = pertVariationOfConstants (pertEvolOp T₀ B T) 0 s 0 t at hz
  simpa [pertVariationOfConstants_apply, sub_eq_zero] using hz

end VariationOfConstants

end Papers.arxiv_2303_07348
