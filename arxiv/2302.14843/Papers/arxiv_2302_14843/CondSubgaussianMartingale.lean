module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2302_14843.SubgaussianHelpers

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Conditional Sub-Gaussian Martingale Concentration and Rademacher Witnesses

This module builds the conditional sub-Gaussian martingale framework required across all convex
and non-convex sections of `arXiv:2302.14843`:

- `Papers.arxiv_2302_14843.IsCondSubgaussian`: conditional `σ`-sub-Gaussianity given a
  sub-σ-algebra `m`.
- `Papers.arxiv_2302_14843.ae_const_condExpKernel` and
  `Papers.arxiv_2302_14843.IsCondSubgaussian.ae_isSubgaussian_condExpKernel`: disintegration
  of `m`-measurable vectors and conditional sub-Gaussianity onto the regular conditional
  probability kernel `condExpKernel P m`.
- `Papers.arxiv_2302_14843.condExp_exp_dual_le`,
  `Papers.arxiv_2302_14843.condExp_exp_inner_le`,
  `Papers.arxiv_2302_14843.condExp_exp_inner_zero_sharp_le`,
  `Papers.arxiv_2302_14843.condExp_exp_scalar_zero_sharp_le`: one-step conditional exponential
  moment bounds without boundedness assumptions on the iterates.
- `Papers.arxiv_2302_14843.integrable_mul_of_nonneg_condExp_le`,
  `Papers.arxiv_2302_14843.condExp_exp_sum_Icc_le`,
  `Papers.arxiv_2302_14843.measureReal_sum_Icc_le_prob`: backward-inductive MGF propagation and
  Markov tail bounds.
- `Papers.arxiv_2302_14843.supermartingale_exp_prefix_sum`,
  `Papers.arxiv_2302_14843.measureReal_forall_prefix_sum_le`: Ville maximal inequality for
  running exponential prefix sums.
- `Papers.arxiv_2302_14843.isCondSubgaussian_sum_error_naive`: `lem:sum-error-naive-bound`.
- `Papers.arxiv_2302_14843.rademacherProdMeasure`,
  `Papers.arxiv_2302_14843.rademacherFiltration`,
  `Papers.arxiv_2302_14843.rademacherNoise`: concrete Rademacher product witness for
  non-vacuity and statement-discrepancy counterexamples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Conditional Sub-Gaussian Definition and API -/

section CondSubgaussianDef

/-- A real random variable `X` is conditionally `σ`-sub-Gaussian given a sub-σ-algebra `m`
under `P` if `0 < σ` and for all `|lam| ≤ 1 / σ`, `exp (lam ^ 2 * X ^ 2)` is `P`-integrable
with `P[exp (lam ^ 2 * X ^ 2) | m] ≤ᵐ[P] exp (lam ^ 2 * σ ^ 2)`. -/
@[expose] def IsCondSubgaussian {Ω : Type*} (X : Ω → ℝ) (σ : ℝ) (m : MeasurableSpace Ω)
    [m0 : MeasurableSpace Ω] (P : Measure[m0] Ω) : Prop :=
  0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
      P[fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) | m] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2)

/-- Definitional unfolding of `IsCondSubgaussian`. -/
theorem isCondSubgaussian_def {Ω : Type*} (X : Ω → ℝ) (σ : ℝ) (m : MeasurableSpace Ω)
    [m0 : MeasurableSpace Ω] (P : Measure[m0] Ω) :
    IsCondSubgaussian X σ m P =
      (0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
          P[fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) | m] ≤ᵐ[P]
            fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2)) :=
  rfl

/-- Logical equivalence characterizing `IsCondSubgaussian`. -/
@[simp]
theorem isCondSubgaussian_iff {Ω : Type*} {X : Ω → ℝ} {σ : ℝ} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {P : Measure[m0] Ω} :
    IsCondSubgaussian X σ m P ↔
      0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
          P[fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) | m] ≤ᵐ[P]
            fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2) :=
  Iff.rfl

namespace IsCondSubgaussian

variable {Ω : Type*} {X : Ω → ℝ} {σ : ℝ} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
  {P : Measure[m0] Ω}

/-- The sub-Gaussian parameter `σ` is strictly positive. -/
theorem pos (h : IsCondSubgaussian X σ m P) : 0 < σ := h.1

/-- For any `|lam| ≤ 1 / σ`, `exp (lam ^ 2 * X ^ 2)` is `P`-integrable. -/
theorem integrable_exp (h : IsCondSubgaussian X σ m P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P :=
  (h.2 lam hlam).1

/-- For any `|lam| ≤ 1 / σ`, `P[exp (lam ^ 2 * X ^ 2) | m] ≤ᵐ[P] exp (lam ^ 2 * σ ^ 2)`. -/
theorem condExp_exp_le (h : IsCondSubgaussian X σ m P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    P[fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2) :=
  (h.2 lam hlam).2

/-- Conditioning on a sub-σ-algebra `m ≤ m0` under a probability measure `P` recovers marginal
`σ`-sub-Gaussianity `IsSubgaussian X σ P`. -/
theorem isSubgaussian [IsProbabilityMeasure P] (hm : m ≤ m0)
    (h : IsCondSubgaussian X σ m P) : IsSubgaussian X σ P := by
  refine ⟨h.pos, fun lam hlam ↦ ?_⟩
  have hint := h.integrable_exp hlam
  have hcond := h.condExp_exp_le hlam
  refine ⟨hint, ?_⟩
  calc
    ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P
        = ∫ ω, P[fun y ↦ Real.exp (lam ^ 2 * X y ^ 2) | m] ω ∂P :=
          (integral_condExp (μ := P) (m := m) hm).symm
    _ ≤ ∫ _ω : Ω, Real.exp (lam ^ 2 * σ ^ 2) ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) hcond
    _ = Real.exp (lam ^ 2 * σ ^ 2) := by
        rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_mul]

/-- Negating a conditionally `σ`-sub-Gaussian random variable preserves `IsCondSubgaussian`. -/
theorem neg (h : IsCondSubgaussian X σ m P) : IsCondSubgaussian (-X) σ m P := by
  refine ⟨h.pos, fun lam hlam ↦ ?_⟩
  simpa only [Pi.neg_apply, neg_sq] using h.2 lam hlam

/-- `X` is `P`-integrable when conditionally `σ`-sub-Gaussian and a.e. strongly measurable. -/
theorem integrable [IsProbabilityMeasure P] (hm : m ≤ m0)
    (h : IsCondSubgaussian X σ m P) (hXm : AEStronglyMeasurable X P) : Integrable X P :=
  (h.isSubgaussian hm).integrable hXm

/-- `X ^ 2` is `P`-integrable when conditionally `σ`-sub-Gaussian. -/
theorem integrable_sq [IsProbabilityMeasure P] (hm : m ≤ m0)
    (h : IsCondSubgaussian X σ m P) : Integrable (fun ω ↦ X ω ^ 2) P :=
  (h.isSubgaussian hm).integrable_sq

end IsCondSubgaussian

/-- A `σ`-sub-Gaussian `m₁`-measurable random variable independent of `m` is conditionally
`σ`-sub-Gaussian given `m`. -/
theorem IsSubgaussian.isCondSubgaussian_of_indep {Ω : Type*} {m m₁ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) (hm₁ : m₁ ≤ m0)
    {X : Ω → ℝ} {σ : ℝ} (hXm : StronglyMeasurable[m₁] X)
    (hind : Indep m₁ m P) (hX : IsSubgaussian X σ P) :
    IsCondSubgaussian X σ m P := by
  refine ⟨hX.pos, fun lam hlam ↦ ?_⟩
  refine ⟨hX.integrable_exp hlam, ?_⟩
  have hsm : StronglyMeasurable[m₁] (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) :=
    (Real.continuous_exp.comp ((continuous_pow 2).const_mul (lam ^ 2))).comp_stronglyMeasurable hXm
  have hcond : P[fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) | m] =ᵐ[P]
      fun _ ↦ ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P :=
    condExp_indep_eq hm₁ hm hsm hind
  filter_upwards [hcond] with ω hω
  rw [hω]
  exact hX.integral_exp_le hlam

end CondSubgaussianDef

/-! ### Measurability and Conditional Kernel Disintegration -/

section KernelDisintegration

/-- Composition of a `ContinuousOn` map with an `m`-strongly measurable function taking values
inside the domain `𝒳` remains `m`-strongly measurable in any pseudo-metric space without
assuming second countability. -/
theorem ContinuousOn.comp_stronglyMeasurable_of_mem {Ω E F : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] [TopologicalSpace F] {𝒳 : Set E} {g : E → F} {x : Ω → E}
    (hx : StronglyMeasurable[m] x) (hx_mem : ∀ ω, x ω ∈ 𝒳) (hg : ContinuousOn g 𝒳) :
    StronglyMeasurable[m] (fun ω ↦ g (x ω)) := by
  classical
  by_cases hΩ : IsEmpty Ω
  · have : Countable Ω := inferInstance
    exact StronglyMeasurable.of_discrete
  have : Nonempty Ω := not_isEmpty_iff.mp hΩ
  let s : ℕ → @SimpleFunc Ω m E := hx.approx
  let rep : ℕ → E → Ω := fun n c ↦
    if h : ∃ ω, s n ω = c ∧ dist (x ω) c ≤
        sInf ((fun ω' ↦ dist (x ω') c) '' {ω' | s n ω' = c}) + 1 / ((n : ℝ) + 1)
    then h.choose else Classical.arbitrary Ω
  let fs : ℕ → @SimpleFunc Ω m F := fun n ↦ (s n).map (fun c ↦ g (x (rep n c)))
  refine ⟨fs, fun ω ↦ ?_⟩
  have hrep : Tendsto (fun n ↦ x (rep n (s n ω))) atTop (𝓝 (x ω)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ :=
      Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp (hx.tendsto_approx ω)) (ε / 4)
        (by positivity))
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_of_max_le_left hn
    have hn2 : N₂ ≤ n := le_of_max_le_right hn
    have hsn : dist (s n ω) (x ω) < ε / 4 := hN₁ n hn1
    have hdiv : 1 / ((n : ℝ) + 1) < ε / 4 :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn2 1)).trans_lt hN₂
    let c := s n ω
    let S : Set ℝ := (fun ω' ↦ dist (x ω') c) '' {ω' | s n ω' = c}
    have hS_ne : S.Nonempty := ⟨dist (x ω) c, ω, rfl, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
    have hex : ∃ ω', s n ω' = c ∧ dist (x ω') c ≤ sInf S + 1 / ((n : ℝ) + 1) := by
      have hlt : sInf S < sInf S + 1 / ((n : ℝ) + 1) := by
        linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨r, ⟨ω', hω', rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
      exact ⟨ω', hω', hr.le⟩
    have hspec := hex.choose_spec
    have hrep_eq : rep n c = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    have hsInf_le : sInf S ≤ dist (x ω) c := csInf_le hS_bdd ⟨ω, rfl, rfl⟩
    have hdist_rep : dist (x (rep n c)) c ≤ dist (x ω) c + 1 / ((n : ℝ) + 1) := by
      rw [hrep_eq]
      linarith [hspec.2]
    calc
      dist (x (rep n (s n ω))) (x ω)
          ≤ dist (x (rep n c)) c + dist c (x ω) := dist_triangle _ _ _
      _ = dist (x (rep n c)) c + dist (s n ω) (x ω) := rfl
      _ ≤ (dist (x ω) c + 1 / ((n : ℝ) + 1)) + dist (s n ω) (x ω) := by gcongr
      _ = 2 * dist (s n ω) (x ω) + 1 / ((n : ℝ) + 1) := by rw [dist_comm (x ω) c]; ring
      _ < 2 * (ε / 4) + ε / 4 := by linarith
      _ < ε := by linarith
  have hmem : ∀ n, x (rep n (s n ω)) ∈ 𝒳 := fun n ↦ hx_mem _
  have hg_cont : ContinuousWithinAt g 𝒳 (x ω) := hg (x ω) (hx_mem ω)
  have hlim : Tendsto (g ∘ fun n ↦ x (rep n (s n ω))) atTop (𝓝 (g (x ω))) :=
    hg_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hrep, Eventually.of_forall hmem⟩)
  simpa only [fs, SimpleFunc.coe_map, Function.comp_def] using hlim

variable {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω}

/-- Auxiliary: an `m`-measurable set has constant indicator `P.trim hm`-almost everywhere under
`condExpKernel P m`. -/
private lemma ae_mem_iff_condExpKernel [IsProbabilityMeasure P]
    (hm : m ≤ m0) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∀ᵐ ω ∂(P.trim hm), ∀ᵐ y ∂(condExpKernel P m ω), y ∈ s ↔ ω ∈ s := by
  have hs0 : MeasurableSet[m0] s := hm s hs
  have hker := condExpKernel_ae_eq_trim_condExp (μ := P) hm hs0
  have hind : P⟦s | m⟧ =ᵐ[P] s.indicator (fun _ ↦ (1 : ℝ)) := by
    have h1 := MeasureTheory.condExp_indicator (μ := P) (integrable_const (1 : ℝ)) hs
    rwa [condExp_const hm (1 : ℝ)] at h1
  have hind_trim : P⟦s | m⟧ =ᵐ[P.trim hm] s.indicator (fun _ ↦ (1 : ℝ)) :=
    (MeasureTheory.StronglyMeasurable.ae_eq_trim_iff hm stronglyMeasurable_condExp
      (stronglyMeasurable_const.indicator hs)).mpr hind
  filter_upwards [hker, hind_trim] with ω hω₁ hω₂
  have hreal : (condExpKernel P m ω).real s = s.indicator (fun _ ↦ (1 : ℝ)) ω :=
    hω₁.trans hω₂
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω] at hreal
    have hcompl : (condExpKernel P m ω) sᶜ = 0 := by
      have h1 : (condExpKernel P m ω).real sᶜ = 0 := by
        rw [measureReal_compl hs0, measureReal_def, measure_univ, ENNReal.toReal_one, hreal,
          sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h1
    have hae : ∀ᵐ y ∂(condExpKernel P m ω), y ∈ s := ae_iff.mpr hcompl
    filter_upwards [hae] with y hy
    exact ⟨fun _ ↦ hω, fun _ ↦ hy⟩
  · rw [Set.indicator_of_notMem hω] at hreal
    have hzero : (condExpKernel P m ω) s = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
    have hae : ∀ᵐ y ∂(condExpKernel P m ω), y ∉ s := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hae] with y hy
    exact ⟨fun hy' ↦ (hy hy').elim, fun hω' ↦ (hω hω').elim⟩

/-- Any `m`-strongly measurable function `f : Ω → F` into a `NormedAddCommGroup` is
`(P.trim hm)`-almost surely `condExpKernel P m ω`-a.e. equal to its value `f ω`. -/
theorem ae_const_condExpKernel [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : Type*} [NormedAddCommGroup F] {f : Ω → F} (hf : StronglyMeasurable[m] f) :
    ∀ᵐ ω ∂(P.trim hm), f =ᵐ[condExpKernel P m ω] fun _ ↦ f ω := by
  have hsimple : ∀ (g : @SimpleFunc Ω m F),
      ∀ᵐ ω ∂(P.trim hm), ∀ᵐ y ∂(condExpKernel P m ω), g y = g ω := by
    intro g
    let rng : Finset F := @SimpleFunc.range Ω F m g
    have hfib : ∀ c ∈ rng, ∀ᵐ ω ∂(P.trim hm),
        ∀ᵐ y ∂(condExpKernel P m ω), y ∈ g ⁻¹' {c} ↔ ω ∈ g ⁻¹' {c} :=
      fun c _ ↦ ae_mem_iff_condExpKernel hm (@SimpleFunc.measurableSet_fiber Ω F m g c)
    have hfin : ∀ᵐ ω ∂(P.trim hm), ∀ c ∈ rng,
        ∀ᵐ y ∂(condExpKernel P m ω), y ∈ g ⁻¹' {c} ↔ ω ∈ g ⁻¹' {c} :=
      (ae_ball_iff rng.countable_toSet).mpr hfib
    filter_upwards [hfin] with ω hω
    have hmem_range : g ω ∈ rng := @SimpleFunc.mem_range_self Ω F m g ω
    filter_upwards [hω (g ω) hmem_range] with y hy
    exact hy.mpr rfl
  have hall : ∀ᵐ ω ∂(P.trim hm), ∀ n : ℕ,
      ∀ᵐ y ∂(condExpKernel P m ω), hf.approx n y = hf.approx n ω :=
    ae_all_iff.mpr fun n ↦ hsimple (hf.approx n)
  filter_upwards [hall] with ω hω
  have hae : ∀ᵐ y ∂(condExpKernel P m ω), ∀ n : ℕ, hf.approx n y = hf.approx n ω :=
    ae_all_iff.mpr hω
  filter_upwards [hae] with y hy
  exact tendsto_nhds_unique
    ((hf.tendsto_approx y).congr fun n ↦ hy n) (hf.tendsto_approx ω)

private lemma ae_integrable_condExpKernel_of_integrable [IsProbabilityMeasure P]
    (hm : m ≤ m0) {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    (hf : Integrable f P) :
    ∀ᵐ ω ∂(P.trim hm), Integrable f (condExpKernel P m ω) := by
  let κ := condExpKernel P m
  let f₀ : Ω → F := hf.1.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.1.stronglyMeasurable_mk
  have hae_meas : ∀ᵐ ω ∂(P.trim hm), f =ᵐ[κ ω] f₀ :=
    aestronglyMeasurable_trim_condExpKernel hm hf.1
  have hf₀_int : Integrable f₀ P := hf.congr hf.1.ae_eq_mk
  have hlin : ∫⁻ ω, ∫⁻ y, ‖f₀ y‖ₑ ∂(κ ω) ∂(P.trim hm) = ∫⁻ y, ‖f₀ y‖ₑ ∂P := by
    have hae_comp : AEMeasurable (fun y ↦ ‖f₀ y‖ₑ) (⇑κ ∘ₘ P.trim hm) := by
      rw [condExpKernel_comp_trim (μ := P) hm]
      exact hf₀_sm.eNorm.aemeasurable
    have h := Measure.lintegral_bind (m := P.trim hm) (μ := κ) (κ.aemeasurable) hae_comp
    rw [condExpKernel_comp_trim (μ := P) hm] at h
    exact h.symm
  have hfin_outer : ∫⁻ ω, (∫⁻ y, ‖f₀ y‖ₑ ∂(κ ω)) ∂(P.trim hm) < ⊤ := by
    rw [hlin]
    exact hf₀_int.hasFiniteIntegral
  have hmeas_int : Measurable[m] (fun ω ↦ ∫⁻ y, ‖f₀ y‖ₑ ∂(κ ω)) :=
    Measurable.lintegral_kernel (κ := κ) hf₀_sm.eNorm
  have hfin_ae : ∀ᵐ ω ∂(P.trim hm), ∫⁻ y, ‖f₀ y‖ₑ ∂(κ ω) < ⊤ :=
    ae_lt_top hmeas_int hfin_outer.ne
  filter_upwards [hae_meas, hfin_ae] with ω hω_eq hω_fin
  have hf_int_κ : Integrable f₀ (κ ω) := ⟨hf₀_sm.aestronglyMeasurable, hω_fin⟩
  exact hf_int_κ.congr hω_eq.symm

/-- Disintegration of conditional sub-Gaussianity onto the conditional probability kernel: if
`IsCondSubgaussian X σ m P` and `AEStronglyMeasurable X P`, then for `(P.trim hm)`-a.e. `ω`,
`IsSubgaussian X σ (condExpKernel P m ω)`. -/
theorem IsCondSubgaussian.ae_isSubgaussian_condExpKernel [IsProbabilityMeasure P]
    (hm : m ≤ m0) {X : Ω → ℝ} {σ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hX : IsCondSubgaussian X σ m P) :
    ∀ᵐ ω ∂(P.trim hm), IsSubgaussian X σ (condExpKernel P m ω) := by
  let κ := condExpKernel P m
  have hσ : 0 < σ := hX.pos
  let fam : ℕ → ℝ := fun n ↦
    if n = 0 then 1 / σ
    else
      match Encodable.decode (α := ℚ) (n - 1) with
      | some r => if |(r : ℝ)| ≤ 1 / σ then (r : ℝ) else 0
      | none => 0
  have hfam_le : ∀ n : ℕ, |fam n| ≤ 1 / σ := by
    intro n
    dsimp [fam]
    split_ifs with hn
    · rw [abs_of_pos (one_div_pos.mpr hσ)]
    · cases hdec : Encodable.decode (α := ℚ) (n - 1) with
      | none => simp only [abs_zero]; positivity
      | some r =>
        dsimp only
        split_ifs with hr
        · exact hr
        · simp only [abs_zero]; positivity
  have hgood_n : ∀ n : ℕ, ∀ᵐ ω ∂(P.trim hm),
      Integrable (fun y ↦ Real.exp (fam n ^ 2 * X y ^ 2)) (κ ω) ∧
        ∫ y, Real.exp (fam n ^ 2 * X y ^ 2) ∂(κ ω) ≤ Real.exp (fam n ^ 2 * σ ^ 2) := by
    intro n
    have hint := hX.integrable_exp (hfam_le n)
    have hker_int := ae_integrable_condExpKernel_of_integrable hm hint
    have hcond_eq := condExp_ae_eq_trim_integral_condExpKernel hm hint
    have hcond_le : P[fun y ↦ Real.exp (fam n ^ 2 * X y ^ 2) | m] ≤ᵐ[P.trim hm]
        fun _ ↦ Real.exp (fam n ^ 2 * σ ^ 2) :=
      (StronglyMeasurable.ae_le_trim_iff hm stronglyMeasurable_condExp
        stronglyMeasurable_const).mpr (hX.condExp_exp_le (hfam_le n))
    filter_upwards [hker_int, hcond_eq, hcond_le] with ω hω_int hω_eq hω_le
    refine ⟨hω_int, ?_⟩
    rw [← hω_eq]
    exact hω_le
  have hX_ae : ∀ᵐ ω ∂(P.trim hm), X =ᵐ[κ ω] hXm.mk X :=
    aestronglyMeasurable_trim_condExpKernel hm hXm
  have hall : ∀ᵐ ω ∂(P.trim hm), ∀ n : ℕ,
      Integrable (fun y ↦ Real.exp (fam n ^ 2 * X y ^ 2)) (κ ω) ∧
        ∫ y, Real.exp (fam n ^ 2 * X y ^ 2) ∂(κ ω) ≤ Real.exp (fam n ^ 2 * σ ^ 2) :=
    ae_all_iff.mpr hgood_n
  filter_upwards [hX_ae, hall] with ω hω_X hω_fam
  have hXm_κ : AEStronglyMeasurable X (κ ω) :=
    ⟨hXm.mk X, hXm.stronglyMeasurable_mk, hω_X⟩
  have hfam0 := hω_fam 0
  have hfam0_eq : fam 0 = 1 / σ := by simp [fam]
  rw [hfam0_eq] at hfam0
  refine ⟨hσ, fun lam hlam ↦ ?_⟩
  have hint_lam : Integrable (fun y ↦ Real.exp (lam ^ 2 * X y ^ 2)) (κ ω) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ Real.exp (lam ^ 2 * X y ^ 2)) (κ ω) :=
      (Real.continuous_exp.comp ((continuous_pow 2).const_mul (lam ^ 2))).comp_aestronglyMeasurable
        hXm_κ
    refine hfam0.1.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsq : lam ^ 2 ≤ (1 / σ) ^ 2 := by
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine ⟨hint_lam, ?_⟩
  rcases eq_or_lt_of_le hlam with h_eq | h_lt
  · have hsq_eq : lam ^ 2 = (1 / σ) ^ 2 := by rw [← sq_abs lam, h_eq]
    simpa only [hsq_eq] using hfam0.2
  · have hq_seq : ∀ k : ℕ, ∃ q : ℚ, |lam| < (q : ℝ) ∧
        (q : ℝ) < min (|lam| + 1 / ((k : ℝ) + 1)) (1 / σ) := by
      intro k
      refine exists_rat_btwn (lt_min ?_ h_lt)
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    choose q hq_lo hq_hi using hq_seq
    have hq_le_inv : ∀ k : ℕ, |(q k : ℝ)| ≤ 1 / σ := fun k ↦ by
      have hpos : 0 < (q k : ℝ) := (abs_nonneg lam).trans_lt (hq_lo k)
      rw [abs_of_pos hpos]
      exact (hq_hi k).le.trans (min_le_right _ _)
    have hbound_k : ∀ k : ℕ,
        ∫ y, Real.exp (lam ^ 2 * X y ^ 2) ∂(κ ω) ≤ Real.exp ((q k : ℝ) ^ 2 * σ ^ 2) := by
      intro k
      let n := Encodable.encode (q k) + 1
      have hfam_n : fam n = (q k : ℝ) := by
        dsimp [fam, n]
        simp only [Encodable.encodek]
        split_ifs with h_abs
        · rfl
        · exact (h_abs (hq_le_inv k)).elim
      have hn_spec := hω_fam n
      rw [hfam_n] at hn_spec
      have hmono : ∫ y, Real.exp (lam ^ 2 * X y ^ 2) ∂(κ ω) ≤
          ∫ y, Real.exp ((q k : ℝ) ^ 2 * X y ^ 2) ∂(κ ω) := by
        refine integral_mono hint_lam hn_spec.1 fun y ↦ ?_
        rw [Real.exp_le_exp]
        have hsq : lam ^ 2 ≤ (q k : ℝ) ^ 2 := by
          rw [← sq_abs lam]
          exact pow_le_pow_left₀ (abs_nonneg _) (hq_lo k).le 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      exact hmono.trans hn_spec.2
    have hq_tend : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 |lam|) := by
      have hhi : Tendsto (fun k : ℕ ↦ |lam| + 1 / ((k : ℝ) + 1)) atTop (𝓝 |lam|) := by
        have h := tendsto_const_nhds (x := |lam|).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [one_div, add_zero] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun k ↦ (hq_lo k).le) (fun k ↦ (hq_hi k).le.trans (min_le_left _ _))
    have hexp_tend :
        Tendsto (fun k : ℕ ↦ Real.exp ((q k : ℝ) ^ 2 * σ ^ 2)) atTop
          (𝓝 (Real.exp (lam ^ 2 * σ ^ 2))) := by
      have hcont : Continuous (fun r : ℝ ↦ Real.exp (r ^ 2 * σ ^ 2)) := by fun_prop
      have hcomp := (hcont.tendsto |lam|).comp hq_tend
      simpa only [Function.comp_def, sq_abs] using hcomp
    exact ge_of_tendsto hexp_tend (Eventually.of_forall hbound_k)

end KernelDisintegration

/-! ### Conditional Exponential-Moment Step Lemmas -/

section CondExpStep

variable {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω}

private lemma condExp_exp_of_kernel_le [IsProbabilityMeasure P]
    (hm : m ≤ m0) {rhs ub Z : Ω → ℝ} {c₀ : ℝ}
    (hrhs_meas : AEStronglyMeasurable rhs P) (hrhs_pos : ∀ ω, 0 ≤ rhs ω)
    (hub_meas : StronglyMeasurable[m] ub) (hc₀ : ∀ᵐ ω ∂P, ub ω ≤ c₀)
    (hker_rhs : ∀ᵐ ω ∂(P.trim hm),
      Integrable rhs (condExpKernel P m ω) ∧
        ∫ y, rhs y ∂(condExpKernel P m ω) ≤ Real.exp (ub ω))
    (hZm : AEStronglyMeasurable Z P) (hZ_le : ∀ᵐ ω ∂P, Real.exp (Z ω) ≤ rhs ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P] fun ω ↦ Real.exp (ub ω) := by
  let κ := condExpKernel P m
  have hc₀_trim : ∀ᵐ ω ∂(P.trim hm), ub ω ≤ c₀ :=
    (StronglyMeasurable.ae_le_trim_iff hm hub_meas stronglyMeasurable_const).mpr hc₀
  have hrhs_int : Integrable rhs P := by
    have hlin : ∫⁻ y, ENNReal.ofReal (rhs y) ∂P ≤ ENNReal.ofReal (Real.exp c₀) := by
      have hbind := Measure.lintegral_bind (m := P.trim hm) (μ := κ) (κ.aemeasurable)
        ((condExpKernel_comp_trim (μ := P) hm).symm ▸ hrhs_meas.aemeasurable.ennreal_ofReal)
      rw [condExpKernel_comp_trim (μ := P) hm] at hbind
      rw [hbind]
      have hinner : ∀ᵐ ω ∂(P.trim hm),
          ∫⁻ y, ENNReal.ofReal (rhs y) ∂(κ ω) ≤ ENNReal.ofReal (Real.exp c₀) := by
        filter_upwards [hker_rhs, hc₀_trim] with ω hω hω_c
        rw [← ofReal_integral_eq_lintegral_ofReal hω.1 (ae_of_all _ hrhs_pos)]
        exact ENNReal.ofReal_le_ofReal (hω.2.trans (Real.exp_le_exp.mpr hω_c))
      calc
        ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (rhs y) ∂(κ ω) ∂(P.trim hm)
            ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp c₀) ∂(P.trim hm) := lintegral_mono_ae hinner
        _ = ENNReal.ofReal (Real.exp c₀) := by
            rw [lintegral_const, trim_measurableSet_eq hm MeasurableSet.univ,
              measure_univ, mul_one]
    have hfin : HasFiniteIntegral rhs P := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hrhs_pos)]
      exact hlin.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hrhs_meas, hfin⟩
  have hZ_exp_int : Integrable (fun ω ↦ Real.exp (Z ω)) P := by
    refine hrhs_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable hZm) ?_
    filter_upwards [hZ_le] with ω hω
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hZ_exp_int, ?_⟩
  have hmono_exp : P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P] P[rhs | m] :=
    condExp_mono hZ_exp_int hrhs_int hZ_le
  have hrhs_cond : P[rhs | m] ≤ᵐ[P] fun ω ↦ Real.exp (ub ω) := by
    refine ae_of_ae_trim hm ?_
    filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm hrhs_int, hker_rhs]
      with ω hω₁ hω₂
    exact hω₁.le.trans hω₂.2
  exact hmono_exp.trans hrhs_cond

private lemma ae_condExpKernel_mean_zero [IsProbabilityMeasure P]
    (hm : m ≤ m0) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {X : Ω → F} (hX_int : Integrable X P) (hXmean : P[X | m] =ᵐ[P] 0) :
    ∀ᵐ ω ∂(P.trim hm), ∫ y, X y ∂(condExpKernel P m ω) = 0 := by
  have h1 := condExp_ae_eq_trim_integral_condExpKernel hm hX_int
  have h2 : P[X | m] =ᵐ[P.trim hm] 0 :=
    (StronglyMeasurable.ae_eq_trim_iff hm stronglyMeasurable_condExp stronglyMeasurable_zero).mpr
      hXmean
  filter_upwards [h1, h2] with ω hω₁ hω₂
  exact hω₁.symm.trans hω₂

private lemma condExp_exp_kernel_mgf_step [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E]
    {X : Ω → F} {σ c₀ : ℝ} (hXm : AEStronglyMeasurable X P) (hXmean : P[X | m] =ᵐ[P] 0)
    (hX : IsCondSubgaussian (fun ω ↦ ‖X ω‖) σ m P)
    {a : Ω → E} (ha : StronglyMeasurable[m] a)
    {v : Ω → ℝ} (hv : StronglyMeasurable[m] v)
    (phi : F → E → ℝ) (B : E → ℝ)
    (hphi_meas : AEStronglyMeasurable (fun ω ↦ phi (X ω) (a ω)) P)
    (hB_meas : StronglyMeasurable[m] (fun ω ↦ B (a ω)))
    (hc₀ : ∀ᵐ ω ∂P, B (a ω) - v ω ≤ c₀)
    (hmgf : ∀ (κω : Measure Ω) [IsProbabilityMeasure κω] (a₀ : E),
      AEStronglyMeasurable X κω →
      ∫ y, X y ∂κω = 0 →
      IsSubgaussian (fun y ↦ ‖X y‖) σ κω →
      Integrable (fun y ↦ Real.exp (phi (X y) a₀)) κω ∧
        ∫ y, Real.exp (phi (X y) a₀) ∂κω ≤ Real.exp (B a₀))
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : Z ≤ᵐ[P] fun ω ↦ phi (X ω) (a ω) - v ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P] fun ω ↦ Real.exp (B (a ω) - v ω) := by
  let κ := condExpKernel P m
  let rhs : Ω → ℝ := fun ω ↦ Real.exp (phi (X ω) (a ω) - v ω)
  let ub : Ω → ℝ := fun ω ↦ B (a ω) - v ω
  have hrhs_meas : AEStronglyMeasurable rhs P :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (hphi_meas.sub (hv.mono hm).aestronglyMeasurable)
  have hX_int : Integrable X P :=
    (isSubgaussian_norm_iff_hasNormSubgaussian (X := X) (P := P).mp
      (hX.isSubgaussian hm)).integrable hXm
  have hX_ker_mean := ae_condExpKernel_mean_zero hm hX_int hXmean
  have hX_ker_sg := hX.ae_isSubgaussian_condExpKernel hm hXm.norm
  have hX_ker_meas := aestronglyMeasurable_trim_condExpKernel hm hXm
  have ha_const := ae_const_condExpKernel (P := P) hm ha
  have hv_const := ae_const_condExpKernel (P := P) hm hv
  have hub_meas : StronglyMeasurable[m] ub := hB_meas.sub hv
  have hker_rhs : ∀ᵐ ω ∂(P.trim hm),
      Integrable rhs (κ ω) ∧ ∫ y, rhs y ∂(κ ω) ≤ Real.exp (ub ω) := by
    filter_upwards [hX_ker_mean, hX_ker_sg, hX_ker_meas, ha_const, hv_const]
      with ω hmean hsg hmeas ha_eq hv_eq
    have hXm_κ : AEStronglyMeasurable X (κ ω) := ⟨hXm.mk X, hXm.stronglyMeasurable_mk, hmeas⟩
    have hbase := hmgf (κ ω) (a ω) hXm_κ hmean hsg
    have hcongr : rhs =ᵐ[κ ω]
        fun y ↦ Real.exp (-v ω) * Real.exp (phi (X y) (a ω)) := by
      filter_upwards [ha_eq, hv_eq] with y hy_a hy_v
      dsimp only [rhs]
      rw [hy_a, hy_v, ← Real.exp_add]
      congr 1
      ring
    refine ⟨(hbase.1.const_mul (Real.exp (-v ω))).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_const_mul]
    calc
      Real.exp (-v ω) * ∫ y, Real.exp (phi (X y) (a ω)) ∂(κ ω)
          ≤ Real.exp (-v ω) * Real.exp (B (a ω)) :=
        mul_le_mul_of_nonneg_left hbase.2 (Real.exp_pos _).le
      _ = Real.exp (ub ω) := by rw [← Real.exp_add]; dsimp [ub]; congr 1; ring
  exact condExp_exp_of_kernel_le hm hrhs_meas (fun _ ↦ (Real.exp_pos _).le) hub_meas hc₀
    hker_rhs hZm (hZ.mono fun _ h ↦ Real.exp_le_exp.mpr h)

/-- Conditional MGF step lemma for dual pairings (`StrongDual ℝ E`) without boundedness
assumptions on `a` or `v`, assuming only a deterministic-constant upper bound
`3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v ω ≤ᵐ[P] c₀`. -/
theorem condExp_exp_dual_le [IsProbabilityMeasure P] (hm : m ≤ m0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → StrongDual ℝ E} {σ b c₀ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hXmean : P[X | m] =ᵐ[P] 0)
    (hX : IsCondSubgaussian (fun ω ↦ ‖X ω‖) σ m P)
    {a : Ω → E} (ha : StronglyMeasurable[m] a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ))
    {v : Ω → ℝ} (hv : StronglyMeasurable[m] v)
    (hc₀ : ∀ᵐ ω ∂P, 3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v ω ≤ c₀)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : Z ≤ᵐ[P] fun ω ↦ (X ω) (a ω) + b ^ 2 * ‖X ω‖ ^ 2 - v ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v ω) := by
  have hXa_meas : AEStronglyMeasurable (fun ω ↦ (X ω) (a ω)) P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hXm.prodMk (ha.mono hm).aestronglyMeasurable)
  exact condExp_exp_kernel_mgf_step hm hXm hXmean hX ha hv
    (fun x y ↦ x y + b ^ 2 * ‖x‖ ^ 2) (fun y ↦ 3 * (‖y‖ ^ 2 + b ^ 2) * σ ^ 2)
    (hXa_meas.add ((hXm.norm.pow 2).const_mul (b ^ 2)))
    ((((ha.norm.pow 2).add stronglyMeasurable_const).const_mul 3).mul_const (σ ^ 2))
    hc₀ (fun _ _ a₀ hXκ hmean hsg ↦ helper_taylor_vector_dual hXκ hmean hsg hb0 hb1 a₀) hZm hZ

/-- Conditional MGF step lemma for real inner product spaces (`H`). -/
theorem condExp_exp_inner_le [IsProbabilityMeasure P] (hm : m ≤ m0)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} {σ b c₀ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hXmean : P[X | m] =ᵐ[P] 0)
    (hX : IsCondSubgaussian (fun ω ↦ ‖X ω‖) σ m P)
    {a : Ω → H} (ha : StronglyMeasurable[m] a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ))
    {v : Ω → ℝ} (hv : StronglyMeasurable[m] v)
    (hc₀ : ∀ᵐ ω ∂P, 3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v ω ≤ c₀)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : Z ≤ᵐ[P] fun ω ↦ ⟪a ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2 - v ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v ω) := by
  have hXa_meas : AEStronglyMeasurable (fun ω ↦ ⟪a ω, X ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable ((ha.mono hm).aestronglyMeasurable.prodMk hXm)
  exact condExp_exp_kernel_mgf_step hm hXm hXmean hX ha hv
    (fun x y ↦ ⟪y, x⟫_ℝ + b ^ 2 * ‖x‖ ^ 2) (fun y ↦ 3 * (‖y‖ ^ 2 + b ^ 2) * σ ^ 2)
    (hXa_meas.add ((hXm.norm.pow 2).const_mul (b ^ 2)))
    ((((ha.norm.pow 2).add stronglyMeasurable_const).const_mul 3).mul_const (σ ^ 2))
    hc₀ (fun _ _ a₀ hXκ hmean hsg ↦ helper_taylor_vector_inner hXκ hmean hsg hb0 hb1 a₀) hZm hZ

/-- Sharp (`b = 0`, constant `1`) conditional MGF step lemma for real inner product spaces (`H`). -/
theorem condExp_exp_inner_zero_sharp_le [IsProbabilityMeasure P]
    (hm : m ≤ m0) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} {σ c₀ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hXmean : P[X | m] =ᵐ[P] 0)
    (hX : IsCondSubgaussian (fun ω ↦ ‖X ω‖) σ m P)
    {a : Ω → H} (ha : StronglyMeasurable[m] a)
    {v : Ω → ℝ} (hv : StronglyMeasurable[m] v)
    (hc₀ : ∀ᵐ ω ∂P, ‖a ω‖ ^ 2 * σ ^ 2 - v ω ≤ c₀)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : Z ≤ᵐ[P] fun ω ↦ ⟪a ω, X ω⟫_ℝ - v ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (‖a ω‖ ^ 2 * σ ^ 2 - v ω) := by
  have hXa_meas : AEStronglyMeasurable (fun ω ↦ ⟪a ω, X ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable ((ha.mono hm).aestronglyMeasurable.prodMk hXm)
  exact condExp_exp_kernel_mgf_step hm hXm hXmean hX ha hv
    (fun x y ↦ ⟪y, x⟫_ℝ) (fun y ↦ ‖y‖ ^ 2 * σ ^ 2)
    hXa_meas ((ha.norm.pow 2).mul_const (σ ^ 2)) hc₀
    (fun _ _ a₀ hXκ hmean hsg ↦ helper_taylor_vector_inner_zero_sharp hXκ hmean hsg a₀) hZm hZ

/-- Sharp (`b = 0`, constant `1`) conditional MGF step lemma for scalar real random variables. -/
theorem condExp_exp_scalar_zero_sharp_le [IsProbabilityMeasure P]
    (hm : m ≤ m0) {X : Ω → ℝ} {σ c₀ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hXmean : P[X | m] =ᵐ[P] 0)
    (hX : IsCondSubgaussian X σ m P)
    {a : Ω → ℝ} (ha : StronglyMeasurable[m] a)
    {v : Ω → ℝ} (hv : StronglyMeasurable[m] v)
    (hc₀ : ∀ᵐ ω ∂P, a ω ^ 2 * σ ^ 2 - v ω ≤ c₀)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : Z ≤ᵐ[P] fun ω ↦ a ω * X ω - v ω) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P ∧
      P[fun ω ↦ Real.exp (Z ω) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (a ω ^ 2 * σ ^ 2 - v ω) := by
  have hXnorm : IsCondSubgaussian (fun ω ↦ ‖X ω‖) σ m P := by
    simpa only [isCondSubgaussian_iff, Real.norm_eq_abs, sq_abs] using hX
  have hc₀' : ∀ᵐ ω ∂P, ‖a ω‖ ^ 2 * σ ^ 2 - v ω ≤ c₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hc₀
  have hZ' : Z ≤ᵐ[P] fun ω ↦ ⟪a ω, X ω⟫_ℝ - v ω := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (X _)] using hZ
  have hres := condExp_exp_inner_zero_sharp_le hm hXm hXmean hXnorm ha hv hc₀' hZm hZ'
  simpa only [Real.norm_eq_abs, sq_abs] using hres

end CondExpStep

/-! ### Product Integrability, Backward MGF Induction, and Ville Maximal Inequality -/

section MartingaleConcentration

/-- If `f` is nonnegative `m`-strongly measurable and `P`-integrable, and `g` is nonnegative
`P`-integrable with `P[g | m] ≤ᵐ[P] C`, then `f * g` is `P`-integrable. -/
theorem integrable_mul_of_nonneg_condExp_le {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {f g : Ω → ℝ}
    (hf_meas : StronglyMeasurable[m] f) (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (hf_int : Integrable f P)
    (hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) {C : ℝ}
    (hg_le : P[g | m] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  let fn : ℕ → Ω → ℝ := fun n ω ↦ max 0 (min (f ω) (n : ℝ))
  have hfn_meas : ∀ n : ℕ, StronglyMeasurable[m] (fn n) := fun n ↦
    (by fun_prop : Continuous (fun x : ℝ ↦ max 0 (min x (n : ℝ)))).comp_stronglyMeasurable
      hf_meas
  have hfn_bdd : ∀ n ω, 0 ≤ fn n ω ∧ fn n ω ≤ n := fun n ω ↦
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg n) (min_le_right _ _)⟩
  have hfn_int : ∀ n : ℕ, Integrable (fun ω ↦ fn n ω * g ω) P := fun n ↦ by
    refine (hg_int.const_mul (n : ℝ)).mono'
      (((hfn_meas n).mono hm).aestronglyMeasurable.mul hg_int.1) ?_
    filter_upwards [hg_nn] with ω hω
    simp only [norm_mul, Real.norm_of_nonneg (hfn_bdd n ω).1, Real.norm_of_nonneg hω]
    exact mul_le_mul_of_nonneg_right (hfn_bdd n ω).2 hω
  have hC_nn : 0 ≤ C := by
    have h0 : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P] P[g | m] := condExp_nonneg hg_nn
    obtain ⟨ω, hω₁, hω₂⟩ := (h0.and hg_le).exists
    exact hω₁.trans hω₂
  have hint_le : ∀ n : ℕ, ∫ ω, fn n ω * g ω ∂P ≤ C * ∫ ω, f ω ∂P := fun n ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hfn_meas n) (hfn_int n) hg_int
    have hcond_fn : Integrable (fun ω ↦ fn n ω * P[g | m] ω) P := by
      refine ((integrable_condExp (μ := P) (m := m) (f := g)).norm.const_mul (n : ℝ)).mono'
        (((hfn_meas n).mono hm).aestronglyMeasurable.mul
          (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) ?_
      refine ae_of_all _ fun ω ↦ ?_
      simp only [norm_mul, Real.norm_of_nonneg (hfn_bdd n ω).1]
      exact mul_le_mul_of_nonneg_right (hfn_bdd n ω).2 (norm_nonneg _)
    have hmono1 : ∫ ω, fn n ω * P[g | m] ω ∂P ≤ ∫ ω, C * f ω ∂P := by
      refine integral_mono_ae hcond_fn (hf_int.const_mul C) ?_
      filter_upwards [hg_le, hf_nn] with ω hω_g hω_f
      have hfn_le : fn n ω ≤ f ω := max_le hω_f (min_le_left _ _)
      calc
        fn n ω * P[g | m] ω ≤ fn n ω * C := mul_le_mul_of_nonneg_left hω_g (hfn_bdd n ω).1
        _ = C * fn n ω := mul_comm _ _
        _ ≤ C * f ω := mul_le_mul_of_nonneg_left hfn_le hC_nn
    calc
      ∫ ω, fn n ω * g ω ∂P = ∫ ω, P[fn n * g | m] ω ∂P :=
        (integral_condExp (μ := P) (m := m) hm).symm
      _ = ∫ ω, fn n ω * P[g | m] ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, C * f ω ∂P := hmono1
      _ = C * ∫ ω, f ω ∂P := integral_const_mul C f
  have haes : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    (hf_meas.mono hm).aestronglyMeasurable.mul hg_int.1
  have hlin_seq : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (fn n ω * g ω) ∂P ≤ ENNReal.ofReal (C * ∫ ω, f ω ∂P) := fun n ↦ by
    have hnn : ∀ᵐ ω ∂P, 0 ≤ fn n ω * g ω := by
      filter_upwards [hg_nn] with ω hω
      exact mul_nonneg (hfn_bdd n ω).1 hω
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n) hnn]
    exact ENNReal.ofReal_le_ofReal (hint_le n)
  have hmono_seq : ∀ n : ℕ,
      (fun ω ↦ ENNReal.ofReal (fn n ω * g ω)) ≤ᵐ[P]
        fun ω ↦ ENNReal.ofReal (fn (n + 1) ω * g ω) := fun n ↦ by
    filter_upwards [hg_nn] with ω hω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hω)
    exact max_le_max_left 0 (min_le_min_left _ (by exact_mod_cast Nat.le_succ n))
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ENNReal.ofReal (fn n ω * g ω)) atTop
      (𝓝 (ENNReal.ofReal (f ω * g ω))) := by
    filter_upwards [hf_nn] with ω hω
    have ht_fn : Tendsto (fun n : ℕ ↦ fn n ω) atTop (𝓝 (f ω)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (f ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hfn_le : f ω ≤ n := hN.trans (Nat.cast_le.mpr hn)
      simp only [fn, min_eq_left hfn_le, max_eq_right hω]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_fn.mul_const (g ω))
  have hmono_ae : ∀ᵐ ω ∂P, Monotone (fun n : ℕ ↦ ENNReal.ofReal (fn n ω * g ω)) :=
    (ae_all_iff.mpr hmono_seq).mono fun _ hω ↦ monotone_nat_of_le_succ hω
  have hmct := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hfn_int n).1.aemeasurable.ennreal_ofReal) hmono_ae htend
  have hfin_enorm : ∫⁻ ω, ‖f ω * g ω‖ₑ ∂P < ⊤ := by
    have hle_top : ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂P ≤ ENNReal.ofReal (C * ∫ ω, f ω ∂P) :=
      le_of_tendsto hmct (Eventually.of_forall hlin_seq)
    have hcongr : (fun ω ↦ ‖f ω * g ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (f ω * g ω) := by
      filter_upwards [hf_nn, hg_nn] with ω hωf hωg
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hωf hωg)]
    rw [lintegral_congr_ae hcongr]
    exact hle_top.trans_lt ENNReal.ofReal_lt_top
  exact ⟨haes, hfin_enorm⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- Backward-inductive conditional MGF bound over `Finset.Icc t T`. -/
theorem condExp_exp_sum_Icc_le [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z t))
    (hZ_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ Real.exp (Z t ω)) P)
    (hZ_cond : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (c t)) :
    ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω)) P ∧
        P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ t] ≤ᵐ[P]
          fun _ ↦ Real.exp (∑ i ∈ Finset.Icc t T, c i) := by
  have hind : ∀ k : ℕ, k ≤ T →
      let t := T + 1 - k
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω)) P ∧
        P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ t] ≤ᵐ[P]
          fun _ ↦ Real.exp (∑ i ∈ Finset.Icc t T, c i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self T),
        Finset.sum_empty, Real.exp_zero]
      refine ⟨integrable_const (1 : ℝ), ?_⟩
      exact (EventuallyEq.of_eq (condExp_const (μ := P) (ℱ.le (T + 1)) (1 : ℝ))).le
    | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      obtain ⟨ih_int, ih_cond⟩ := ih hk'
      let t := T + 1 - (k + 1)
      have ht_ge : 1 ≤ t := by omega
      have ht_le : t ≤ T := by omega
      have ht_mem : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht_ge, ht_le⟩
      have ht_succ : T + 1 - k = t + 1 := by omega
      rw [ht_succ] at ih_int ih_cond
      have hIcc_eq : Finset.Icc t T = insert t (Finset.Icc (t + 1) T) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : t ∉ Finset.Icc (t + 1) T := by simp
      let f₁ : Ω → ℝ := fun ω ↦ Real.exp (Z t ω)
      let f₂ : Ω → ℝ := fun ω ↦ Real.exp (∑ i ∈ Finset.Icc (t + 1) T, Z i ω)
      have hprod_eq : (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω)) = f₁ * f₂ := by
        ext ω
        simp only [Pi.mul_apply, f₁, f₂]
        rw [hIcc_eq, Finset.sum_insert hnotmem, Real.exp_add]
      have hsm_expZt : StronglyMeasurable[ℱ (t + 1)] f₁ :=
        Real.continuous_exp.comp_stronglyMeasurable (hZm t ht_mem)
      have hprod_int : Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω)) P := by
        rw [hprod_eq]
        exact integrable_mul_of_nonneg_condExp_le (ℱ.le (t + 1)) hsm_expZt
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hZ_int t ht_mem)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ih_int ih_cond
      refine ⟨hprod_int, ?_⟩
      have hcond_succ : P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ (t + 1)] ≤ᵐ[P]
          fun ω ↦ f₁ ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) := by
        have hpull := condExp_mul_of_stronglyMeasurable_left hsm_expZt
          (hprod_eq ▸ hprod_int) ih_int
        rw [hprod_eq]
        filter_upwards [hpull, ih_cond] with ω hω₁ hω₂
        rw [hω₁, Pi.mul_apply]
        exact mul_le_mul_of_nonneg_left hω₂ (Real.exp_pos _).le
      have htower : P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ t] =ᵐ[P]
          P[P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ (t + 1)] | ℱ t] :=
        (condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1))).symm
      have hmono_t : P[P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ (t + 1)] | ℱ t] ≤ᵐ[P]
          P[fun ω ↦ f₁ ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) | ℱ t] :=
        condExp_mono integrable_condExp ((hZ_int t ht_mem).mul_const _) hcond_succ
      have hsmul_t :
          P[fun ω ↦ f₁ ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) | ℱ t] =ᵐ[P]
            fun ω ↦ P[f₁ | ℱ t] ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) := by
        have heq : (fun ω ↦ f₁ ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i)) =
            Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) • f₁ := by
          ext ω; simp [smul_eq_mul, mul_comm]
        rw [heq]
        filter_upwards [condExp_smul (Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i)) f₁ (ℱ t)]
          with ω hω
        simpa [smul_eq_mul, mul_comm] using hω
      filter_upwards [htower, hmono_t, hsmul_t, hZ_cond t ht_mem] with ω hω1 hω2 hω3 hω4
      rw [hω1]
      calc
        P[P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ (t + 1)] | ℱ t] ω
            ≤ P[fun ω ↦ f₁ ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) | ℱ t] ω := hω2
        _ = P[f₁ | ℱ t] ω * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) := hω3
        _ ≤ Real.exp (c t) * Real.exp (∑ i ∈ Finset.Icc (t + 1) T, c i) :=
              mul_le_mul_of_nonneg_right hω4 (Real.exp_pos _).le
        _ = Real.exp (∑ i ∈ Finset.Icc t T, c i) := by
              rw [← Real.exp_add, hIcc_eq, Finset.sum_insert hnotmem]
  intro t ht
  rw [Finset.mem_Icc] at ht
  have hk_le : T + 1 - t ≤ T := by omega
  have ht_eq : T + 1 - (T + 1 - t) = t := by omega
  simpa only [ht_eq] using hind (T + 1 - t) hk_le

/-- Markov tail inequality from backward-inductive conditional MGF propagation
(`condExp_exp_sum_Icc_le`). -/
theorem measureReal_sum_Icc_le_prob [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z t))
    (hZ_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ Real.exp (Z t ω)) P)
    (hZ_cond : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (c t))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      P.real {ω | ∑ i ∈ Finset.Icc 1 T, Z i ω ≤ ∑ i ∈ Finset.Icc 1 T, c i + Real.log (1 / δ)} := by
  have h1 := condExp_exp_sum_Icc_le ℱ T Z c hZm hZ_int hZ_cond 1
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 T⟩)
  have hint_S1 : Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω)) P := h1.1
  have hmgf_S1 : ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω) ∂P ≤
      Real.exp (∑ i ∈ Finset.Icc 1 T, c i) := by
    calc
      ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω) ∂P
          = ∫ ω, P[fun y ↦ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i y) | ℱ 1] ω ∂P :=
            (integral_condExp (μ := P) (m := ℱ 1) (ℱ.le 1)).symm
      _ ≤ ∫ _ω, Real.exp (∑ i ∈ Finset.Icc 1 T, c i) ∂P :=
            integral_mono_ae integrable_condExp (integrable_const _) h1.2
      _ = Real.exp (∑ i ∈ Finset.Icc 1 T, c i) := by
            rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul]
  let K : ℝ := ∑ i ∈ Finset.Icc 1 T, c i + Real.log (1 / δ)
  let bad : Set Ω := {ω | Real.exp K ≤ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω)}
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    hint_S1 (Real.exp K)
  have hbad_le : P.real bad ≤ δ := by
    have h1' : Real.exp K * P.real bad ≤ Real.exp (∑ i ∈ Finset.Icc 1 T, c i) :=
      hmarkov.trans hmgf_S1
    have hK_eq : Real.exp K = Real.exp (∑ i ∈ Finset.Icc 1 T, c i) / δ := by
      dsimp [K]
      rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hδ), mul_one_div]
    rw [hK_eq, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1'
    have hpos : 0 < Real.exp (∑ i ∈ Finset.Icc 1 T, c i) := Real.exp_pos _
    exact le_of_mul_le_mul_left h1' hpos
  have hgood_sub : badᶜ ⊆ {ω | ∑ i ∈ Finset.Icc 1 T, Z i ω ≤ K} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, bad, Real.exp_lt_exp] at hω ⊢
    exact hω.le
  have hunion : (1 : ℝ) ≤ P.real bad + P.real badᶜ := by
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [← huniv, ← Set.union_compl_self bad]
    exact measureReal_union_le _ _
  have hgood_ge : 1 - δ ≤ P.real badᶜ := by linarith
  exact hgood_ge.trans (measureReal_mono hgood_sub)

/-- Shifted filtration `n ↦ ℱ (n + 1)` aligning `ℱ (t + 1)`-measurable increments with discrete
supermartingale time steps `n`. -/
def shiftedFiltration (ℱ : Filtration ℕ m0) : Filtration ℕ m0 where
  seq n := ℱ (n + 1)
  mono' _i _j hij := ℱ.mono (Nat.add_le_add_right hij 1)
  le' n := ℱ.le (n + 1)

/-- Running exponential prefix-sum process `M n ω = exp (∑_{s ∈ Icc 1 (min n T)} Y s ω)` frozen
after time `T`. -/
noncomputable def expPrefixSumProcess (Y : ℕ → Ω → ℝ) (T : ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ s ∈ Finset.Icc 1 (min n T), Y s ω)

/-- Any exponential prefix-sum process with conditional MGF at most `1` at every step `1 ≤ t ≤ T`
forms a `Supermartingale` for the shifted filtration `ℱ (n + 1)`. -/
theorem supermartingale_exp_prefix_sum [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    (Y : ℕ → Ω → ℝ)
    (hYm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Y t))
    (hY_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ Real.exp (Y t ω)) P)
    (hY_cond : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ Real.exp (Y t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ 1) :
    Supermartingale (expPrefixSumProcess Y T) (shiftedFiltration ℱ) P := by
  have hadp : StronglyAdapted (shiftedFiltration ℱ) (expPrefixSumProcess Y T) := by
    intro n
    refine Real.continuous_exp.comp_stronglyMeasurable ?_
    refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hs_mem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hs.1, hs.2.trans (min_le_right n T)⟩
    have hs_le : s + 1 ≤ n + 1 := Nat.add_le_add_right (hs.2.trans (min_le_left n T)) 1
    exact (hYm s hs_mem).mono (ℱ.mono hs_le)
  have hint_all : ∀ n : ℕ, Integrable (expPrefixSumProcess Y T n) P := by
    intro n
    induction n with
    | zero =>
      have hM0 : expPrefixSumProcess Y T 0 = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [expPrefixSumProcess]
      rw [hM0]
      exact integrable_const (1 : ℝ)
    | succ n ih =>
      by_cases hn : n + 1 ≤ T
      · have hmem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hn⟩
        have hIcc : Finset.Icc 1 (min (n + 1) T) =
            insert (n + 1) (Finset.Icc 1 (min n T)) := by
          ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 (min n T) := by simp
        have hprod : expPrefixSumProcess Y T (n + 1) =
            fun ω ↦ expPrefixSumProcess Y T n ω * Real.exp (Y (n + 1) ω) := by
          ext ω
          dsimp only [expPrefixSumProcess]
          rw [hIcc, Finset.sum_insert hnotmem, add_comm, Real.exp_add]
        rw [hprod]
        exact integrable_mul_of_nonneg_condExp_le (ℱ.le (n + 1)) (hadp n)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ih
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hY_int (n + 1) hmem)
          (hY_cond (n + 1) hmem)
      · have hmin : min (n + 1) T = min n T := by omega
        have heq : expPrefixSumProcess Y T (n + 1) = expPrefixSumProcess Y T n := by
          ext ω; simp only [expPrefixSumProcess, hmin]
        simpa only [heq] using ih
  refine supermartingale_nat hadp hint_all fun n ↦ ?_
  by_cases hn : n + 1 ≤ T
  · have hmem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hn⟩
    have hIcc : Finset.Icc 1 (min (n + 1) T) = insert (n + 1) (Finset.Icc 1 (min n T)) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 (min n T) := by simp
    let g : Ω → ℝ := fun ω ↦ Real.exp (Y (n + 1) ω)
    have hprod : expPrefixSumProcess Y T (n + 1) = expPrefixSumProcess Y T n * g := by
      ext ω
      dsimp only [expPrefixSumProcess, Pi.mul_apply, g]
      rw [hIcc, Finset.sum_insert hnotmem, add_comm, Real.exp_add]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hadp n)
      (hprod ▸ hint_all (n + 1)) (hY_int (n + 1) hmem)
    have hm_eq : shiftedFiltration ℱ n = ℱ (n + 1) := rfl
    rw [hm_eq] at hpull
    rw [hprod]
    change P[expPrefixSumProcess Y T n * g | ℱ (n + 1)] ≤ᵐ[P] expPrefixSumProcess Y T n
    filter_upwards [hpull, hY_cond (n + 1) hmem] with ω hω₁ hω₂
    rw [hω₁, Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_left hω₂ (Real.exp_pos _).le).trans_eq (mul_one _)
  · have hmin : min (n + 1) T = min n T := by omega
    have heq : expPrefixSumProcess Y T (n + 1) = expPrefixSumProcess Y T n := by
      ext ω; simp only [expPrefixSumProcess, hmin]
    rw [heq, condExp_of_stronglyMeasurable ((shiftedFiltration ℱ).le n) (hadp n) (hint_all n)]

/-- Ville maximal inequality for running prefix sums of increments with conditional MGF ≤ `1`:
with probability at least `1 - δ`, `∀ t ≤ T, ∑ s ∈ Icc 1 t, Y s ω ≤ Real.log (1 / δ)`. -/
theorem measureReal_forall_prefix_sum_le [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    (Y : ℕ → Ω → ℝ)
    (hYm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Y t))
    (hY_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ Real.exp (Y t ω)) P)
    (hY_cond : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ Real.exp (Y t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, ∑ s ∈ Finset.Icc 1 t, Y s ω ≤ Real.log (1 / δ)} := by
  have hsm := supermartingale_exp_prefix_sum ℱ T Y hYm hY_int hY_cond
  have hnn : ∀ n, 0 ≤ᵐ[P] expPrefixSumProcess Y T n :=
    fun _ ↦ ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hinit : ∫ ω, expPrefixSumProcess Y T 0 ω ∂P ≤ 1 := by
    have hM0 : expPrefixSumProcess Y T 0 = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [expPrefixSumProcess]
    rw [hM0, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
  have hville := hsm.measureReal_exists_one_div_le_le hnn hinit hδ
  let bad : Set Ω := {ω | ∃ n : ℕ, 1 / δ ≤ expPrefixSumProcess Y T n ω}
  have hgood_sub : badᶜ ⊆ {ω | ∀ t ≤ T, ∑ s ∈ Finset.Icc 1 t, Y s ω ≤ Real.log (1 / δ)} := by
    intro ω hω t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le, bad] at hω
    have hlt := hω t
    dsimp only [expPrefixSumProcess] at hlt
    rw [min_eq_left ht] at hlt
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hunion : (1 : ℝ) ≤ P.real bad + P.real badᶜ := by
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [← huniv, ← Set.union_compl_self bad]
    exact measureReal_union_le _ _
  have hgood_ge : 1 - δ ≤ P.real badᶜ := by linarith [hville]
  exact hgood_ge.trans (measureReal_mono hgood_sub)

/-- **Lemma `lem:sum-error-naive-bound`** (`adagrad-norm-nonconvex-analysis.tex:207-213`):
if each `‖ξ t‖` (`1 ≤ t ≤ T`) is conditionally `σ`-sub-Gaussian given `ℱ t` and
`ℱ (t + 1)`-measurable, then with probability at least `1 - δ`,
`∑ t ∈ Icc 1 T, ‖ξ t ω‖ ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)`. -/
theorem isCondSubgaussian_sum_error_naive [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {E : Type*} [NormedAddCommGroup E] {ξ : ℕ → Ω → E} {σ δ : ℝ} (T : ℕ)
    (hδ : 0 < δ)
    (hξm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ : ∀ t ∈ Finset.Icc 1 T, IsCondSubgaussian (fun ω ↦ ‖ξ t ω‖) σ (ℱ t) P) :
    1 - δ ≤
      P.real {ω | ∑ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)} := by
  by_cases hT : T = 0
  · subst hT
    by_cases hδ1 : δ ≤ 1
    · have huniv : {ω : Ω | ∑ t ∈ Finset.Icc 1 0, ‖ξ t ω‖ ^ 2 ≤
          σ ^ 2 * (0 : ℕ) + σ ^ 2 * Real.log (1 / δ)} = Set.univ := by
        ext ω
        simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
          Nat.cast_zero, mul_zero, zero_add, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact mul_nonneg (sq_nonneg σ) (Real.log_nonneg ((one_le_div hδ).mpr hδ1))
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    · push Not at hδ1
      exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT
    have hσ : 0 < σ := (hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)).pos
    let Z : ℕ → Ω → ℝ := fun t ω ↦ (1 / σ) ^ 2 * ‖ξ t ω‖ ^ 2
    have hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ht ↦
      ((hξm t ht).norm.pow 2).const_mul ((1 / σ) ^ 2)
    have hlam : |(1 / σ : ℝ)| ≤ 1 / σ := (abs_of_pos (one_div_pos.mpr hσ)).le
    have hZ_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ Real.exp (Z t ω)) P :=
      fun t ht ↦ (hξ t ht).integrable_exp hlam
    have hc_eq : (1 / σ) ^ 2 * σ ^ 2 = 1 := by field_simp [hσ.ne']
    have hZ_cond : ∀ t ∈ Finset.Icc 1 T,
        P[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (1 : ℝ) := by
      intro t ht
      simpa only [hc_eq] using (hξ t ht).condExp_exp_le hlam
    have hprob := measureReal_sum_Icc_le_prob ℱ T Z (fun _ ↦ 1) hZm hZ_int hZ_cond hδ
    have hsub : {ω | ∑ i ∈ Finset.Icc 1 T, Z i ω ≤
          ∑ _i ∈ Finset.Icc 1 T, (1 : ℝ) + Real.log (1 / δ)} ⊆
        {ω | ∑ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Z, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hω ⊢
      have hmul := mul_le_mul_of_nonneg_left hω (sq_nonneg σ)
      calc
        ∑ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ^ 2
            = σ ^ 2 * ((1 / σ) ^ 2 * ∑ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ^ 2) := by
              rw [← mul_assoc, mul_comm (σ ^ 2), hc_eq, one_mul]
        _ ≤ σ ^ 2 * ((T : ℝ) + Real.log (1 / δ)) := hmul
        _ = σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ) := by ring
    exact hprob.trans (measureReal_mono hsub)

/-- Scalar form of `lem:sum-error-naive-bound`: if `ξ t` (`1 ≤ t ≤ T`) is conditionally
`σ`-sub-Gaussian given `ℱ t` and `ℱ (t + 1)`-measurable, then with probability `≥ 1 - δ`,
`∑ t ∈ Icc 1 T, ξ t ω ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)`. -/
theorem isCondSubgaussian_sum_error_naive_scalar [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {ξ : ℕ → Ω → ℝ} {σ δ : ℝ} (T : ℕ) (hδ : 0 < δ)
    (hξm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ : ∀ t ∈ Finset.Icc 1 T, IsCondSubgaussian (ξ t) σ (ℱ t) P) :
    1 - δ ≤
      P.real {ω | ∑ t ∈ Finset.Icc 1 T, ξ t ω ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)} := by
  have hξ_norm : ∀ t ∈ Finset.Icc 1 T, IsCondSubgaussian (fun ω ↦ ‖ξ t ω‖) σ (ℱ t) P :=
    fun t ht ↦ by simpa only [isCondSubgaussian_iff, Real.norm_eq_abs, sq_abs] using hξ t ht
  simpa only [Real.norm_eq_abs, sq_abs] using
    isCondSubgaussian_sum_error_naive ℱ T hδ hξm hξ_norm

end MartingaleConcentration

/-! ### Rademacher Product Measure and Filtration Witness -/

section RademacherWitness

/-- Symmetric Bernoulli step measure giving probability `1 / 2` to `true` and `false`. -/
noncomputable def rademacherStepMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure rademacherStepMeasure := by
  dsimp [rademacherStepMeasure]
  infer_instance

/-- Product Rademacher measure on `Fin T → Bool`. -/
noncomputable def rademacherProdMeasure (T : ℕ) : Measure (Fin T → Bool) :=
  Measure.pi (fun _ : Fin T ↦ rademacherStepMeasure)

instance (T : ℕ) : IsProbabilityMeasure (rademacherProdMeasure T) := by
  dsimp [rademacherProdMeasure]
  infer_instance

/-- Natural 1-based Rademacher filtration on `Fin T → Bool`: at iteration `t`, coordinates
`i : Fin T` with `i.1 + 1 < t` (i.e., `1 ≤ s < t`) are measurable in `rademacherFiltration T t`. -/
def rademacherFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)) where
  seq t := ⨆ (i : Fin T) (_ : i.1 + 1 < t),
    MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω i) inferInstance
  mono' _i _j hij := by
    refine iSup₂_le fun k hk ↦ ?_
    exact le_iSup₂_of_le k (hk.trans_le hij) le_rfl
  le' t := by
    refine iSup₂_le fun k _ ↦ ?_
    exact (measurable_pi_apply k).comap_le

/-- Scaled symmetric `±σ` Rademacher noise at step `t ∈ Icc 1 T` (`0` outside `Icc 1 T`). -/
noncomputable def rademacherNoise (T : ℕ) (σ : ℝ) (t : ℕ) (ω : Fin T → Bool) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ T then σ * (if ω ⟨t - 1, by omega⟩ then (1 : ℝ) else -1) else 0

/-- Squared Rademacher noise equals `σ ^ 2` for every `t ∈ Finset.Icc 1 T`. -/
@[simp]
theorem rademacherNoise_sq {T : ℕ} {σ : ℝ} {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (ω : Fin T → Bool) :
    rademacherNoise T σ t ω ^ 2 = σ ^ 2 := by
  rw [Finset.mem_Icc] at ht
  dsimp only [rademacherNoise]
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  cases ω ⟨t - 1, by omega⟩ <;> simp

/-- At step `t ∈ Finset.Icc 1 T`, `rademacherNoise T σ t` is `rademacherFiltration T (t + 1)`
strongly measurable. -/
theorem stronglyMeasurable_rademacherNoise (T : ℕ) (σ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    StronglyMeasurable[rademacherFiltration T (t + 1)] (rademacherNoise T σ t) := by
  rw [Finset.mem_Icc] at ht
  let idx : Fin T := ⟨t - 1, by omega⟩
  have heq : rademacherNoise T σ t =
      (fun b : Bool ↦ σ * (if b then (1 : ℝ) else -1)) ∘ (fun ω : Fin T → Bool ↦ ω idx) := by
    ext ω
    simp [rademacherNoise, ht, idx]
  rw [heq]
  have hmeas_eval : @Measurable (Fin T → Bool) Bool (rademacherFiltration T (t + 1)) inferInstance
      (fun ω ↦ ω idx) := by
    have hle : MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω idx) inferInstance ≤
        rademacherFiltration T (t + 1) :=
      le_iSup₂_of_le idx (by dsimp [idx]; omega) le_rfl
    exact measurable_iff_comap_le.mpr hle
  exact (Measurable.of_discrete.comp hmeas_eval).stronglyMeasurable

/-- Marginal `σ`-sub-Gaussianity of `rademacherNoise T σ t` under `rademacherProdMeasure T`. -/
theorem isSubgaussian_rademacherNoise {T : ℕ} {σ : ℝ} (hσ : 0 < σ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    IsSubgaussian (rademacherNoise T σ t) σ (rademacherProdMeasure T) := by
  refine ⟨hσ, fun lam _ ↦ ?_⟩
  have hconst : (fun ω : Fin T → Bool ↦ Real.exp (lam ^ 2 * rademacherNoise T σ t ω ^ 2)) =
      fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2) := by
    ext ω; rw [rademacherNoise_sq ht]
  rw [hconst]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- Zero expectation of `rademacherNoise T σ t` under `rademacherProdMeasure T`. -/
theorem integral_rademacherNoise {T : ℕ} (σ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∫ ω, rademacherNoise T σ t ω ∂(rademacherProdMeasure T) = 0 := by
  rw [Finset.mem_Icc] at ht
  let idx : Fin T := ⟨t - 1, by omega⟩
  have hmp : MeasurePreserving (fun ω : Fin T → Bool ↦ ω idx) (rademacherProdMeasure T)
      rademacherStepMeasure :=
    measurePreserving_eval (fun _ : Fin T ↦ rademacherStepMeasure) idx
  let g : Bool → ℝ := fun b ↦ σ * (if b then (1 : ℝ) else -1)
  have heq : rademacherNoise T σ t = fun ω ↦ g (ω idx) := by
    ext ω; simp [rademacherNoise, ht, g, idx]
  have hmap := integral_map (μ := rademacherProdMeasure T)
    (measurable_pi_apply idx).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable g
        (Measure.map (fun ω : Fin T → Bool ↦ ω idx) (rademacherProdMeasure T)))
  rw [hmp.map_eq] at hmap
  rw [heq, ← hmap]
  rw [integral_fintype Integrable.of_finite]
  have htrue : (rademacherStepMeasure.real {true}) = 1 / 2 := by
    simp [rademacherStepMeasure]
  have hfalse : (rademacherStepMeasure.real {false}) = 1 / 2 := by
    have h1 := bernoulliMeasure_real_apply_of_notMem_of_mem
      (x := true) (y := false) (⟨2⁻¹, by constructor <;> norm_num⟩ : unitInterval)
      (measurableSet_singleton false) (by decide : true ∉ ({false} : Set Bool))
      (rfl : false ∈ ({false} : Set Bool))
    simpa [rademacherStepMeasure] using h1.trans (by norm_num)
  simp only [Fintype.sum_bool, smul_eq_mul, g, ↓reduceIte, Bool.false_eq_true]
  rw [htrue, hfalse]
  ring

/-- Independence of coordinate `idx = ⟨t - 1, _⟩` from `rademacherFiltration T t`. -/
private lemma indep_coord_rademacherFiltration (T : ℕ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Indep (MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω ⟨t - 1, by
        rw [Finset.mem_Icc] at ht; omega⟩) inferInstance)
      (rademacherFiltration T t) (rademacherProdMeasure T) := by
  rw [Finset.mem_Icc] at ht
  let idx : Fin T := ⟨t - 1, by omega⟩
  let m_coord : Fin T → MeasurableSpace (Fin T → Bool) :=
    fun i ↦ MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω i) inferInstance
  have hiIndep : iIndep m_coord (rademacherProdMeasure T) := by
    have hf : iIndepFun (fun (i : Fin T) (ω : Fin T → Bool) ↦ ω i) (rademacherProdMeasure T) :=
      iIndepFun_pi (μ := fun _ : Fin T ↦ rademacherStepMeasure) (X := fun _ b ↦ b)
        fun _ ↦ aemeasurable_id
    simpa [m_coord] using hf.iIndep
  have hm_le : ∀ i : Fin T, m_coord i ≤ (inferInstance : MeasurableSpace (Fin T → Bool)) :=
    fun i ↦ (measurable_pi_apply i).comap_le
  have hdisj : Disjoint ({idx} : Set (Fin T)) {i : Fin T | i.1 + 1 < t} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]
    dsimp [idx]
    omega
  have hind := indep_iSup_of_disjoint hm_le hiIndep hdisj
  have hleft : (⨆ i ∈ ({idx} : Set (Fin T)), m_coord i) = m_coord idx := by
    simp
  have hright : (⨆ i ∈ {i : Fin T | i.1 + 1 < t}, m_coord i) = rademacherFiltration T t := rfl
  rwa [hleft, hright] at hind

/-- `rademacherNoise T σ t` is conditionally `σ`-sub-Gaussian and has conditional expectation `0`
given `rademacherFiltration T t` for every `t ∈ Finset.Icc 1 T`. -/
theorem isCondSubgaussian_rademacherNoise {T : ℕ} {σ : ℝ} (hσ : 0 < σ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    IsCondSubgaussian (rademacherNoise T σ t) σ (rademacherFiltration T t)
        (rademacherProdMeasure T) ∧
      (rademacherProdMeasure T)[rademacherNoise T σ t | rademacherFiltration T t] =ᵐ[
        rademacherProdMeasure T] 0 := by
  rw [Finset.mem_Icc] at ht
  let idx : Fin T := ⟨t - 1, by omega⟩
  have hm1_le :
      MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω idx) inferInstance ≤
        (inferInstance : MeasurableSpace (Fin T → Bool)) :=
    (measurable_pi_apply (X := fun _ : Fin T ↦ Bool) idx).comap_le
  have hsm_m1 :
      StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω idx) inferInstance]
        (rademacherNoise T σ t) := by
    have heq : rademacherNoise T σ t =
        (fun b : Bool ↦ σ * (if b then (1 : ℝ) else -1)) ∘ (fun ω : Fin T → Bool ↦ ω idx) := by
      ext ω; simp [rademacherNoise, ht, idx]
    rw [heq]
    exact (Measurable.of_discrete.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hind := indep_coord_rademacherFiltration T (Finset.mem_Icc.mpr ht)
  have hsub := isSubgaussian_rademacherNoise hσ (Finset.mem_Icc.mpr ht)
  refine ⟨hsub.isCondSubgaussian_of_indep ((rademacherFiltration T).le t) hm1_le hsm_m1 hind, ?_⟩
  have hce := condExp_indep_eq hm1_le ((rademacherFiltration T).le t) hsm_m1 hind
  have hint0 := integral_rademacherNoise σ (Finset.mem_Icc.mpr ht)
  rw [hint0] at hce
  exact hce

end RademacherWitness

end Papers.arxiv_2302_14843
