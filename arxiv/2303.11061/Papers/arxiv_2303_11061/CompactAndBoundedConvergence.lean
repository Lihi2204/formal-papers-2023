module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Taariq Mowzer, "Convergence in
   distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised
   operator for functions of bounded variation", arXiv:2303.11061,
   https://arxiv.org/abs/2303.11061, DOI: https://doi.org/10.1016/j.jat.2024.106086. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.BoundedVariation

/-!
# Compact convergence criterion and bounded convergence in distribution

This module formalizes the sequential characterization of uniform convergence and continuity on
compact sets of `ℝ`, the bounded convergence theorem for convergence in distribution (via
Skorokhod's representation theorem
`MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto`), and bounded-variation helper
lemmas on `[0, 1]`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11061.tendstoUniformlyOn_and_continuousOn_iff_seq`: sequential
  equivalence for uniform convergence and continuity on a compact subset of `ℝ`.
* `Papers.arxiv_2303_11061.tendsto_integral_comp_of_tendstoInDistribution` and
  `Papers.arxiv_2303_11061.tendsto_integral_comp_of_tendstoInDistribution'`: convergence of
  expectations `∫ hn n (X n) dPₙ → ∫ h (X₀) dP'` for uniformly bounded measurable functions
  converging uniformly on compact intervals.
* `Papers.arxiv_2303_11061.exists_bound_of_boundedVariationOn_Icc`,
  `Papers.arxiv_2303_11061.measurable_indicator_Icc_of_boundedVariationOn`,
  `Papers.arxiv_2303_11061.intervalIntegrable_of_boundedVariationOn_Icc`,
  `Papers.arxiv_2303_11061.tendsto_leftLim_of_boundedVariationOn_Icc`, and
  `Papers.arxiv_2303_11061.tendsto_rightLim_of_boundedVariationOn_Icc`: boundedness,
  measurability, integrability, and one-sided limit lemmas for bounded-variation functions on
  `[0, 1]`.

## Source correspondence

* `Manuscript.tex`, `\label{lem:compact_crit}`:
  `tendstoUniformlyOn_and_continuousOn_iff_seq`.
* `Manuscript.tex`, `\label{thrm:bounded_convergence}`:
  `tendsto_integral_comp_of_tendstoInDistribution` and
  `tendsto_integral_comp_of_tendstoInDistribution'`.
* `Manuscript.tex`, Section 4 bounded-variation prerequisites:
  `exists_bound_of_boundedVariationOn_Icc`, `measurable_indicator_Icc_of_boundedVariationOn`,
  `intervalIntegrable_of_boundedVariationOn_Icc`,
  `tendsto_leftLim_of_boundedVariationOn_Icc`, and
  `tendsto_rightLim_of_boundedVariationOn_Icc`.
-/

public section

namespace Papers.arxiv_2303_11061

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology

/-! ### Sequential criterion for uniform convergence on compact sets -/

/-- Interleaving a sequence `(u k)` in `K` at strictly increasing indices `φ k` into a single
sequence in `K` converging to `a ∈ K` turns the sequential convergence hypothesis along all
sequences in `K` into convergence along `(φ k, u k)`. -/
private theorem tendsto_comp_of_strictMono_seq {K : Set ℝ} {f : ℝ → ℝ} {fn : ℕ → ℝ → ℝ}
    (hseq : ∀ (α : ℕ → ℝ) (a : ℝ), (∀ n, α n ∈ K) → Tendsto α Filter.atTop (𝓝 a) →
      Tendsto (fun n ↦ fn n (α n)) Filter.atTop (𝓝 (f a)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℝ} (hu_mem : ∀ k, u k ∈ K)
    {a : ℝ} (ha : a ∈ K) (hu : Tendsto u Filter.atTop (𝓝 a)) :
    Tendsto (fun k ↦ fn (φ k) (u k)) Filter.atTop (𝓝 (f a)) := by
  classical
  let α : ℕ → ℝ := fun n ↦ if h : ∃ k, φ k = n then u (Classical.choose h) else a
  have hα_mem : ∀ n, α n ∈ K := fun n ↦ by
    dsimp [α]
    split_ifs
    · exact hu_mem _
    · exact ha
  have hα_tendsto : Tendsto α Filter.atTop (𝓝 a) := by
    rw [tendsto_nhds]
    intro U hU haU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (hU.mem_nhds haU))
    refine eventually_atTop.mpr ⟨φ N, fun n hn ↦ ?_⟩
    dsimp [α]
    split_ifs with h
    · exact hN (Classical.choose h) (hφ.le_iff_le.mp ((Classical.choose_spec h).symm ▸ hn))
    · exact haU
  refine ((hseq α a hα_mem hα_tendsto).comp hφ.tendsto_atTop).congr fun k ↦ ?_
  dsimp [Function.comp_def, α]
  split_ifs with h
  · rw [hφ.injective (Classical.choose_spec h)]
  · exact absurd ⟨k, rfl⟩ h

/-- Given the sequential convergence condition on `K`, the pointwise limit `f` is continuous on
`K`. -/
private theorem continuousOn_of_seq {K : Set ℝ} {f : ℝ → ℝ} {fn : ℕ → ℝ → ℝ}
    (hseq : ∀ (α : ℕ → ℝ) (a : ℝ), (∀ n, α n ∈ K) → Tendsto α Filter.atTop (𝓝 a) →
      Tendsto (fun n ↦ fn n (α n)) Filter.atTop (𝓝 (f a))) :
    ContinuousOn f K := by
  classical
  intro a ha
  have hpt : ∀ x ∈ K, Tendsto (fun n ↦ fn n x) Filter.atTop (𝓝 (f x)) := fun x hx ↦
    hseq (fun _ ↦ x) x (fun _ ↦ hx) tendsto_const_nhds
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  rw [Filter.frequently_atTop] at hfreq
  -- Extract a subsequence staying in `K` and at distance at least `ε` from `f a`.
  have huv : ∀ᶠ n in Filter.atTop, u n ∈ K := hu.eventually self_mem_nhdsWithin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp huv
  have hstep : ∀ N : ℕ, ∃ n ≥ N, u n ∈ K ∧ ε ≤ dist (f (u n)) (f a) := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hfreq (max N N₀)
    exact ⟨n, (le_max_left N N₀).trans hn, hN₀ n ((le_max_right N N₀).trans hn), hdist⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    fun _ prev ↦ Classical.choose (hstep (prev + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (ψ n + 1))).1
  have hψ_mem : ∀ n, u (ψ n) ∈ K := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2.1
    | succ k => exact (Classical.choose_spec (hstep (ψ k + 1))).2.1
  have hψ_dist : ∀ n, ε ≤ dist (f (u (ψ n))) (f a) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2.2
    | succ k => exact (Classical.choose_spec (hstep (ψ k + 1))).2.2
  -- Choose strictly increasing indices `φ n` where `fn (φ n) (u (ψ n))` is close to `f (u (ψ n))`.
  have hpick : ∀ m n : ℕ, ∃ k ≥ m, dist (fn k (u (ψ n))) (f (u (ψ n))) < ε / 2 := fun m n ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hpt _ (hψ_mem n)) (ε / 2)
      (half_pos hε))
    exact ⟨max m M, le_max_left _ _, hM _ (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0))
    fun n prev ↦ Classical.choose (hpick (prev + 1) (n + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hpick (φ n + 1) (n + 1))).1
  have hφ_dist : ∀ n, dist (fn (φ n) (u (ψ n))) (f (u (ψ n))) < ε / 2 := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hpick 0 0)).2
    | succ k => exact (Classical.choose_spec (hpick (φ k + 1) (k + 1))).2
  have hu_tendsto : Tendsto (fun n ↦ u (ψ n)) Filter.atTop (𝓝 a) :=
    (hu.mono_right nhdsWithin_le_nhds).comp hψ_strict.tendsto_atTop
  have hlim := tendsto_comp_of_strictMono_seq hseq hφ_strict hψ_mem ha hu_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  have htri : dist (f (u (ψ N))) (f a) ≤
      dist (f (u (ψ N))) (fn (φ N) (u (ψ N))) + dist (fn (φ N) (u (ψ N))) (f a) :=
    dist_triangle _ _ _
  have h1 : dist (f (u (ψ N))) (fn (φ N) (u (ψ N))) < ε / 2 := by
    rw [dist_comm]
    exact hφ_dist N
  have h2 : dist (fn (φ N) (u (ψ N))) (f a) < ε / 2 := hN N le_rfl
  linarith [hψ_dist N]

/-- A sequence of real-valued functions converges uniformly on a compact subset `K` of `ℝ` to a
continuous limit `f` if and only if for every sequence `(α n)` in `K` converging to `a`, the
values `fn n (α n)` converge to `f a`. -/
theorem tendstoUniformlyOn_and_continuousOn_iff_seq {K : Set ℝ} (hK : IsCompact K)
    (f : ℝ → ℝ) (fn : ℕ → ℝ → ℝ) :
    (TendstoUniformlyOn fn f Filter.atTop K ∧ ContinuousOn f K) ↔
      ∀ (α : ℕ → ℝ) (a : ℝ), (∀ n, α n ∈ K) → Tendsto α Filter.atTop (𝓝 a) →
        Tendsto (fun n ↦ fn n (α n)) Filter.atTop (𝓝 (f a)) := by
  constructor
  · rintro ⟨hunif, hcont⟩ α a hα_mem hα
    have ha : a ∈ K := hK.isClosed.mem_of_tendsto hα (Eventually.of_forall hα_mem)
    have hf_lim : Tendsto (fun n ↦ f (α n)) Filter.atTop (𝓝 (f a)) :=
      (hcont a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα
        (Eventually.of_forall hα_mem))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif
      (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf_lim (ε / 2) (half_pos hε))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : dist (fn n (α n)) (f (α n)) < ε / 2 := by
      rw [dist_comm]
      exact hN₁ n ((le_max_left N₁ N₂).trans hn) (α n) (hα_mem n)
    have h2 : dist (f (α n)) (f a) < ε / 2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · intro hseq
    have hcont : ContinuousOn f K := continuousOn_of_seq hseq
    refine ⟨?_, hcont⟩
    rw [Metric.tendstoUniformlyOn_iff]
    by_contra hunif
    push Not at hunif
    obtain ⟨ε, hε, hfreq⟩ := hunif
    rw [Filter.frequently_atTop] at hfreq
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
      fun _ prev ↦ Classical.choose (hfreq (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ n + 1))).1
    have hφ_ex : ∀ n, ∃ x ∈ K, ε ≤ dist (f x) (fn (φ n) x) := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ k => exact (Classical.choose_spec (hfreq (φ k + 1))).2
    choose x hx_mem hx_dist using hφ_ex
    obtain ⟨a, ha_mem, ψ, hψ_strict, hψ_lim⟩ := hK.tendsto_subseq hx_mem
    have hfn_lim : Tendsto (fun k ↦ fn (φ (ψ k)) (x (ψ k))) Filter.atTop (𝓝 (f a)) :=
      tendsto_comp_of_strictMono_seq hseq (hφ_strict.comp hψ_strict) (fun k ↦ hx_mem (ψ k))
        ha_mem hψ_lim
    have hf_lim : Tendsto (fun k ↦ f (x (ψ k))) Filter.atTop (𝓝 (f a)) :=
      (hcont a ha_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hψ_lim (Eventually.of_forall fun k ↦ hx_mem (ψ k)))
    have hdist_lim : Tendsto (fun k ↦ dist (f (x (ψ k))) (fn (φ (ψ k)) (x (ψ k))))
        Filter.atTop (𝓝 (dist (f a) (f a))) := hf_lim.dist hfn_lim
    rw [dist_self] at hdist_lim
    have hle : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hx_dist (ψ k))
    linarith

/-! ### Bounded convergence theorem for convergence in distribution -/

/-- If `X n` converges in distribution to `X₀`, and `(hn)` is a uniformly bounded sequence of
measurable functions `ℝ → ℝ` converging uniformly on compact intervals to a measurable function
`h` whose discontinuity set is closed and `X₀`-null, then `∫ hn n (X n) dPₙ → ∫ h (X₀) dP'`. -/
theorem tendsto_integral_comp_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → MeasureTheory.Measure (Ω n)}
    [∀ n, MeasureTheory.IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P' : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {X₀ : Ω' → ℝ}
    (hX : MeasureTheory.TendstoInDistribution X Filter.atTop X₀ P P')
    {hn : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hhn_meas : ∀ n, Measurable (hn n))
    (hhn_bdd : ∃ M : ℝ, ∀ n x, |hn n x| ≤ M)
    (hhn_unif : ∀ a b : ℝ, a ≤ b → TendstoUniformlyOn hn h Filter.atTop (Set.Icc a b))
    (hh_meas : Measurable h)
    (hD_closed : IsClosed {x : ℝ | ¬ ContinuousAt h x})
    (hD_null : P' {ω | ContinuousAt h (X₀ ω)} = 1) :
    Tendsto (fun n ↦ ∫ ω, hn n (X n ω) ∂(P n)) Filter.atTop (𝓝 (∫ ω, h (X₀ ω) ∂P')) := by
  obtain ⟨Ω₀, _, P₀, _, Y, Y₀, hYm, hY₀m, hid_n, hid_0, hae_Y⟩ :=
    hX.exists_identDistrib_ae_tendsto
  have hint_eq_n : ∀ n, ∫ ω, hn n (X n ω) ∂(P n) = ∫ ω, hn n (Y n ω) ∂P₀ := fun n ↦
    ((hid_n n).comp (hhn_meas n)).integral_eq.symm
  have hint_eq_0 : ∫ ω, h (X₀ ω) ∂P' = ∫ ω, h (Y₀ ω) ∂P₀ :=
    (hid_0.comp hh_meas).integral_eq.symm
  simp_rw [hint_eq_n]
  rw [hint_eq_0]
  have hopen : IsOpen {x : ℝ | ContinuousAt h x} := by
    simpa only [compl_ofPred, not_not] using hD_closed.isOpen_compl
  have hae_cont : ∀ᵐ ω ∂P₀, ContinuousAt h (Y₀ ω) := by
    have hY₀_one : P₀ (Y₀ ⁻¹' {x : ℝ | ContinuousAt h x}) = 1 := by
      rw [hid_0.measure_mem_eq hopen.measurableSet]
      exact hD_null
    rw [ae_iff]
    have hcompl : {ω | ¬ ContinuousAt h (Y₀ ω)} = (Y₀ ⁻¹' {x : ℝ | ContinuousAt h x})ᶜ := rfl
    rw [hcompl]
    exact (prob_compl_eq_zero_iff (hopen.measurableSet.preimage hY₀m)).mpr hY₀_one
  have hae_lim : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ hn n (Y n ω)) Filter.atTop (𝓝 (h (Y₀ ω))) := by
    filter_upwards [hae_Y, hae_cont] with ω hω_lim hω_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (Y₀ ω) hω_cont
    let δ : ℝ := ε / 2
    have hδ_eq : δ = ε / 2 := rfl
    have hδ : 0 < δ := half_pos hε
    let K : Set ℝ := Icc (Y₀ ω - δ) (Y₀ ω + δ)
    have hK_sub : K ⊆ {x : ℝ | ContinuousAt h x} := fun z hz ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2, hδ_eq])
    have hK_cont : ContinuousOn h K := fun z hz ↦ (hK_sub hz).continuousWithinAt
    have hK_unif : TendstoUniformlyOn hn h Filter.atTop K :=
      hhn_unif (Y₀ ω - δ) (Y₀ ω + δ) (by linarith)
    have hseq := (tendstoUniformlyOn_and_continuousOn_iff_seq isCompact_Icc h hn).mp
      ⟨hK_unif, hK_cont⟩
    have hK_nhds : K ∈ 𝓝 (Y₀ ω) := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_lim hK_nhds)
    let α : ℕ → ℝ := fun n ↦ if n < N then Y₀ ω else Y n ω
    have hα_mem : ∀ n, α n ∈ K := fun n ↦ by
      dsimp [α]
      split_ifs with hnN
      · exact ⟨by linarith, by linarith⟩
      · exact hN n (not_lt.mp hnN)
    have hα_lim : Tendsto α Filter.atTop (𝓝 (Y₀ ω)) := by
      refine hω_lim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp [α]
      exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt)).symm
    have hcomp := hseq α (Y₀ ω) hα_mem hα_lim
    refine hcomp.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp [α]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt)]
  obtain ⟨M, hM⟩ := hhn_bdd
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((hhn_meas n).comp (hYm n)).aestronglyMeasurable)
    (integrable_const M)
    (fun n ↦ ae_of_all P₀ fun ω ↦ by simpa only [Real.norm_eq_abs] using hM n (Y n ω))
    hae_lim

/-- Variant of `tendsto_integral_comp_of_tendstoInDistribution` taking the null-discontinuity
hypothesis in the form `P'.real {ω | ¬ ContinuousAt h (X₀ ω)} = 0`. -/
theorem tendsto_integral_comp_of_tendstoInDistribution'
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → MeasureTheory.Measure (Ω n)}
    [∀ n, MeasureTheory.IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P' : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {X₀ : Ω' → ℝ}
    (hX : MeasureTheory.TendstoInDistribution X Filter.atTop X₀ P P')
    {hn : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hhn_meas : ∀ n, Measurable (hn n))
    (hhn_bdd : ∃ M : ℝ, ∀ n x, |hn n x| ≤ M)
    (hhn_unif : ∀ a b : ℝ, a ≤ b → TendstoUniformlyOn hn h Filter.atTop (Set.Icc a b))
    (hh_meas : Measurable h)
    (hD_closed : IsClosed {x : ℝ | ¬ ContinuousAt h x})
    (hD_null' : P'.real {ω | ¬ ContinuousAt h (X₀ ω)} = 0) :
    Tendsto (fun n ↦ ∫ ω, hn n (X n ω) ∂(P n)) Filter.atTop (𝓝 (∫ ω, h (X₀ ω) ∂P')) := by
  have hzero : P' {ω | ¬ ContinuousAt h (X₀ ω)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P' _)).mp hD_null'
  have hopen : IsOpen {x : ℝ | ContinuousAt h x} := by
    simpa only [compl_ofPred, not_not] using hD_closed.isOpen_compl
  have hmap_zero : (P'.map X₀) {x : ℝ | ContinuousAt h x}ᶜ = 0 := by
    have hc : {x : ℝ | ContinuousAt h x}ᶜ = {x : ℝ | ¬ ContinuousAt h x} := rfl
    rw [hc, Measure.map_apply_of_aemeasurable hX.aemeasurable_limit hD_closed.measurableSet]
    exact hzero
  have hmap_one : (P'.map X₀) {x : ℝ | ContinuousAt h x} = 1 :=
    (prob_compl_eq_zero_iff hopen.measurableSet).mp hmap_zero
  have hD_null : P' {ω | ContinuousAt h (X₀ ω)} = 1 := by
    rw [← hmap_one]
    exact (Measure.map_apply_of_aemeasurable hX.aemeasurable_limit hopen.measurableSet).symm
  exact tendsto_integral_comp_of_tendstoInDistribution hX hhn_meas hhn_bdd hhn_unif hh_meas
    hD_closed hD_null


/-! ### Bounded-variation helper lemmas on `[0, 1]` -/

/-- A real-valued function of bounded variation on `[0, 1]` is bounded on `[0, 1]`. -/
theorem exists_bound_of_boundedVariationOn_Icc {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := by
  refine ⟨|f 0| + (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal,
    add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, fun t ht ↦ ?_⟩
  have hdist := hf.dist_le ht ⟨le_rfl, zero_le_one⟩
  rw [Real.dist_eq] at hdist
  calc |f t| = |(f t - f 0) + f 0| := by ring_nf
    _ ≤ |f t - f 0| + |f 0| := abs_add_le _ _
    _ ≤ (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal + |f 0| := add_le_add_left hdist _
    _ = |f 0| + (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal := add_comm _ _

/-- The indicator on `[0, 1]` of a real-valued function of bounded variation on `[0, 1]` is
Borel measurable. -/
theorem measurable_indicator_Icc_of_boundedVariationOn {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Measurable (Set.indicator (Set.Icc (0 : ℝ) 1) f) := by
  obtain ⟨p, q, hp, hq, heq⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_mono : Monotone clamp := fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)
  have hclamp_mem : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hp_mono : Monotone (p ∘ clamp) :=
    fun _ _ h ↦ hp (hclamp_mem _) (hclamp_mem _) (hclamp_mono h)
  have hq_mono : Monotone (q ∘ clamp) :=
    fun _ _ h ↦ hq (hclamp_mem _) (hclamp_mem _) (hclamp_mono h)
  have hind : Set.indicator (Icc (0 : ℝ) 1) f =
      Set.indicator (Icc (0 : ℝ) 1) (p ∘ clamp - q ∘ clamp) := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hclamp_eq : clamp t = t := by
        dsimp [clamp]
        rw [min_eq_right ht.2, max_eq_right ht.1]
      simp [indicator_of_mem ht, heq, hclamp_eq]
    · simp [indicator_of_notMem ht]
  rw [hind]
  exact (hp_mono.measurable.sub hq_mono.measurable).indicator measurableSet_Icc

/-- A real-valued function of bounded variation on `[0, 1]` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_of_boundedVariationOn_Icc {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable f MeasureTheory.volume 0 1 :=
  hf.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])

/-- A function of bounded variation on `[0, 1]` converges to its left limit `Function.leftLim f x`
from the left at every interior point `x ∈ (0, 1)`. -/
theorem tendsto_leftLim_of_boundedVariationOn_Icc {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_left x
  have hnhds : 𝓝[Icc (0 : ℝ) 1 ∩ Iio x] x = 𝓝[<] x := by
    rw [inter_comm, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  rw [hnhds] at hl
  exact tendsto_leftLim_of_tendsto ⟨l, hl⟩

/-- A function of bounded variation on `[0, 1]` converges to its right limit `Function.rightLim f x`
from the right at every interior point `x ∈ (0, 1)`. -/
theorem tendsto_rightLim_of_boundedVariationOn_Icc {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto f (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_right x
  have hnhds : 𝓝[Icc (0 : ℝ) 1 ∩ Ioi x] x = 𝓝[>] x := by
    rw [inter_comm, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  rw [hnhds] at hl
  exact tendsto_rightLim_of_tendsto ⟨l, hl⟩

end Papers.arxiv_2303_11061
