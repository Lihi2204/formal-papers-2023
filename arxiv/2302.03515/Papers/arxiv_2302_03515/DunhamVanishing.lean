module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Papers.arxiv_2302_03515.WkbRecursion
public import Papers.arxiv_2302_03515.WkbRational
public import Papers.arxiv_2302_03515.ExactDerivative
public import Papers.arxiv_2302_03515.LowOrderQuantization
public import Papers.arxiv_2302_03515.BranchCutQuantization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Vanishing of Odd WKB Contour Integrals and Dunham Series Drop-Out

This module proves that every odd-order WKB term `S_{2n+1}'` (`n ≥ 1`) is a global exact
derivative on any punctured/cut open domain `{z | Q z ≠ 0}` via the rational potential
`wkbOddPotential (wkbRatG Q) n / 2`, deduces contour-integral vanishing around closed cycles
(without requiring null-homology in the cut domain), establishes the drop-out of all odd orders
`2n + 1 ≥ 3` from the Dunham quantization series (`eq:I5`, `main.tex:43, 69--71`), combines this
with the `n = 0` branch-cut integral and `n = 1` Maslov contribution, and instantiates the
Schrödinger equation, decay, semiclassical phase integral, and higher-order contour vanishing on
the harmonic oscillator `Q_K(z) = z^2 - (2K + 1)`.

## Main declarations

- `hasDerivAt_wkbOddPotential_wkbRatF`, `hasDerivAt_wkbOddPotential_wkbT`: exact-derivative
  identities for `wkbRatF Q n` and `wkbT T₀ (2 * n + 1)` (`n ≥ 1`).
- `cycle_integral_eq_zero_of_hasDerivAt`: vanishing of `Cycle.integral f C` whenever `f` has a
  holomorphic antiderivative on an open neighborhood `U` of `C.trace`.
- `wkbRatF_cycle_integral_eq_zero`, `wkbT_odd_cycle_integral_eq_zero`: contour-integral vanishing
  of all odd WKB terms `n ≥ 1` (`main.tex:69--70, 91`).
- `dunham_truncated_integral_eq`, `dunham_tendstoUniformlyOn_integral_eq`,
  `dunham_truncated_quantization_with_branchCut`,
  `dunham_integral_series_branchCut_quantization`:
  Dunham quantization series drop-out of odd terms `2j + 1 ≥ 3` combined with the `n = 0` and
  `n = 1` branch-cut integrals (`eq:I5`, `main.tex:43, 57, 61, 69--70`).
- `hermiteFunction_schrodinger`, `hermiteFunction_tendsto_zero_atTop`,
  `hermiteFunction_tendsto_zero_atBot`, `harmonic_oscillator_sqrt_integral`,
  `harmonic_oscillator_n1_and_odd_of_branch`, `harmonic_oscillator_n1_and_odd_witness`,
  `harmonic_oscillator_higher_cycle_integral_eq_zero`, `dunham_harmonic_oscillator_witness`:
  harmonic oscillator Schrödinger equation, boundary decay, turning-point integral, branch-cut
  `n = 0, 1` quantization, and vanishing of higher-order contour integrals (`n ≥ 2` and odd
  `2n + 1 ≥ 3`) (`main.tex:26, 43, 57, 61, 65, 69`).

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 1 (`L26--30`, `L43`, `L57--65`, `L69--71`) and
Section 2 (`L89--91`, `L124--128`).
Formalization notes: None in this module (explicit `1 ≤ n` guard matches `eq:A1` in `L89--91`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

open Filter TauCeti.Contour
open scoped Topology

section OddExactDerivative

/-- On any open domain `U ⊆ ℂ` where `Q` is holomorphic and nonvanishing, `wkbRatF Q n` (`n ≥ 1`)
is the exact complex derivative of `wkbOddPotential (wkbRatG Q) n`. -/
theorem hasDerivAt_wkbOddPotential_wkbRatF (Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (wkbOddPotential (wkbRatG Q) n) (wkbRatF Q n z) z := by
  refine hasDerivAt_wkbOddPotential (wkbRatF Q) (wkbRatG Q)
    (fun k y ↦ deriv (wkbRatG Q k) y) hn ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases k with _ | _ | j
    · omega
    · simp [wkbRatF_one]
    · exact wkbRatF_add_two Q j z
  · intro k _
    exact ((differentiableOn_wkbRatG_complex Q U hU hQ_diff hQ_ne k z hz).differentiableAt
      (hU.mem_nhds hz)).hasDerivAt

/-- On any open domain `V ⊆ ℂ` supporting a holomorphic square root branch `T₀^2 = Q`,
`wkbT T₀ (2 * n + 1)` (`n ≥ 1`) is the exact complex derivative of both
`wkbOddPotential (wkbG (wkbT T₀)) n / 2` and the branch-free `wkbOddPotential (wkbRatG Q) n / 2`. -/
theorem hasDerivAt_wkbOddPotential_wkbT (T₀ Q : ℂ → ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ V) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ V) :
    HasDerivAt (fun y ↦ wkbOddPotential (wkbG (wkbT T₀)) n y / 2)
      (wkbT T₀ (2 * n + 1) z) z ∧
    HasDerivAt (fun y ↦ wkbOddPotential (wkbRatG Q) n y / 2)
      (wkbT T₀ (2 * n + 1) z) z := by
  have hQ_diff : DifferentiableOn ℂ Q V :=
    (hT₀_diff.pow 2).congr fun y hy ↦ (hT₀ y hy).1.symm
  have hQ_ne : ∀ y ∈ V, Q y ≠ 0 := fun y hy hq ↦
    (hT₀ y hy).2 (sq_eq_zero_iff.mp ((hT₀ y hy).1.trans hq))
  have h_rat := hasDerivAt_wkbOddPotential_wkbRatF Q V hV hQ_diff hQ_ne hn hz
  have hF := wkbF_eq_wkbRatF_complex T₀ Q V n hV hT₀ hT₀_diff n le_rfl z hz
  have hval : wkbRatF Q n z / 2 = wkbT T₀ (2 * n + 1) z := by
    rw [← hF, wkbF_apply]
    ring
  have h2 : HasDerivAt (fun y ↦ wkbOddPotential (wkbRatG Q) n y / 2)
      (wkbT T₀ (2 * n + 1) z) z := by
    simpa only [hval] using h_rat.div_const 2
  have heq : (fun y ↦ wkbOddPotential (wkbG (wkbT T₀)) n y / 2) =ᶠ[𝓝 z]
      (fun y ↦ wkbOddPotential (wkbRatG Q) n y / 2) := by
    filter_upwards [hV.mem_nhds hz] with y hy
    congr 1
    simp only [wkbOddPotential_apply, compBlockProd_eq]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact wkbG_eq_wkbRatG_complex T₀ Q V n hV hT₀ hT₀_diff (c.blocksFun i) (c.blocksFun_le i) y hy
  exact ⟨h2.congr_of_eventuallyEq heq, h2⟩

/-- Contour integral vanishing for exact complex derivatives: if `F` has derivative `f` on an open
set `U` containing the trace of a contour cycle `C` (with no null-homology hypothesis on `U`),
then `Cycle.integral f C = 0`. -/
theorem cycle_integral_eq_zero_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (U : Set ℂ) (hU : IsOpen U) (F f : ℂ → E)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z)
    (C : Cycle) (hCU : C.IsIn U) :
    Cycle.integral f C = 0 := by
  have hF_diff : DifferentiableOn ℂ F U := fun z hz ↦
    (hF z hz).differentiableAt.differentiableWithinAt
  have hf_cont : ContinuousOn f U :=
    (hF_diff.deriv hU).continuousOn.congr fun z hz ↦ (hF z hz).deriv.symm
  rw [Cycle.integral_eq_sum_support]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hmaps : Set.MapsTo γ (Set.uIcc γ.a γ.b) U := fun t ht ↦
    (Cycle.isIn_iff.mp hCU) (Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
  obtain ⟨P, hP_count, hP_diff⟩ := γ.isPiecewiseC1On.exists_countable_differentiableAt
  have hFc : ContinuousOn (F ∘ γ) (Set.uIcc γ.a γ.b) :=
    hF_diff.continuousOn.comp γ.continuousOn hmaps
  have hFd : ∀ t ∈ Set.Ioo (min γ.a γ.b) (max γ.a γ.b) \ P,
      HasDerivAt (F ∘ γ) (deriv γ t • f (γ t)) t := by
    intro t ht
    have ht_uIcc : t ∈ Set.uIcc γ.a γ.b := Set.Ioo_subset_Icc_self ht.1
    exact (hF (γ t) (hmaps ht_uIcc)).scomp t (hP_diff t ht).hasDerivAt
  have hInt : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t))
      MeasureTheory.volume γ.a γ.b :=
    γ.isPiecewiseC1On.intervalIntegrable_deriv_smul_comp_of_mapsTo hf_cont hmaps
  have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable
    (F ∘ γ) (fun t ↦ deriv γ t • f (γ t)) hP_count hFc hFd hInt
  have hclosed : γ γ.a = γ γ.b := γ.source_eq_target
  have hzero : (∫ t in γ.a..γ.b, deriv γ t • f (γ t)) = 0 := by
    rw [hint]
    change F (γ γ.b) - F (γ γ.a) = 0
    rw [hclosed, sub_self]
  rw [hzero, smul_zero]

/-- Vanishing of `Cycle.integral (wkbRatF Q n) C` for every `n ≥ 1` on any cycle avoiding the
zeros of `Q` (`main.tex:69--70, 91`). -/
theorem wkbRatF_cycle_integral_eq_zero (Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (C : Cycle) (hCU : C.IsIn U) {n : ℕ} (hn : 1 ≤ n) :
    Cycle.integral (wkbRatF Q n) C = 0 :=
  cycle_integral_eq_zero_of_hasDerivAt U hU (wkbOddPotential (wkbRatG Q) n) (wkbRatF Q n)
    (fun _ hz ↦ hasDerivAt_wkbOddPotential_wkbRatF Q U hU hQ_diff hQ_ne hn hz) C hCU

/-- Vanishing of `Cycle.integral (wkbT T₀ (2 * n + 1)) C` for every `n ≥ 1` on any cycle inside
an open set `V` where `T₀` is holomorphic and `T₀^2 = Q ≠ 0` (`main.tex:69--70, 91`). -/
theorem wkbT_odd_cycle_integral_eq_zero (T₀ Q : ℂ → ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (C : Cycle) (hCV : C.IsIn V) {n : ℕ} (hn : 1 ≤ n) :
    Cycle.integral (wkbT T₀ (2 * n + 1)) C = 0 :=
  cycle_integral_eq_zero_of_hasDerivAt V hV
    (fun y ↦ wkbOddPotential (wkbG (wkbT T₀)) n y / 2) (wkbT T₀ (2 * n + 1))
    (fun _ hz ↦ (hasDerivAt_wkbOddPotential_wkbT T₀ Q V hV hT₀ hT₀_diff hn hz).1) C hCV

end OddExactDerivative

section DunhamSeries

private lemma continuousOn_finset_sum_local {α E ι : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfa : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma tendsto_finset_sum_local {α E ι : Type*} {l : Filter α}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

private lemma cycle_integral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ℕ) (f : ℕ → ℂ → E) (C : Cycle)
    (hf : ∀ k ∈ s, ContinuousOn (f k) C.trace) :
    Cycle.integral (fun z ↦ ∑ k ∈ s, f k z) C = ∑ k ∈ s, Cycle.integral (f k) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Cycle.integral_eq_sum_support, Finset.sum_eq_zero]
    intro γ _
    simp
  | @insert a s ha ih =>
    have hfa : ContinuousOn (f a) C.trace := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun z ↦ ∑ k ∈ s, f k z) C.trace :=
      continuousOn_finset_sum_local s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hadd : (fun z ↦ ∑ k ∈ insert a s, f k z) = fun z ↦ f a z + ∑ k ∈ s, f k z := by
      ext z
      exact Finset.sum_insert ha
    rw [hadd, Cycle.integral_add hfa hfs, Finset.sum_insert ha, ih]
    intro k hk
    exact hf k (Finset.mem_insert_of_mem hk)

/-- Truncated Dunham series drop-out (`eq:I5`, `main.tex:43, 69--70`): all odd WKB terms of
order `2j + 1 ≥ 3` drop out of the contour integral of the partial sum `∑_{k < 2N+2} T_k`. -/
theorem dunham_truncated_integral_eq (T₀ Q : ℂ → ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (C : Cycle) (hCV : C.IsIn V) (N : ℕ) :
    Cycle.integral (fun z ↦ ∑ k ∈ Finset.range (2 * N + 2), wkbT T₀ k z) C =
      Cycle.integral (wkbT T₀ 0) C +
        Cycle.integral (wkbT T₀ 1) C +
        ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT T₀ (2 * j)) C := by
  have hcont : ∀ k : ℕ, ContinuousOn (wkbT T₀ k) C.trace := fun k ↦
    (differentiableOn_wkbT_complex T₀ V hV hT₀_diff (fun y hy ↦ (hT₀ y hy).2) k).continuousOn.mono
      (Cycle.isIn_iff.mp hCV)
  rw [cycle_integral_finset_sum _ _ _ fun k _ ↦ hcont k]
  induction N with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ N ih =>
    have hrange : 2 * (N + 1) + 2 = (2 * N + 2 + 1) + 1 := by omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : Cycle.integral (wkbT T₀ (2 * N + 2 + 1)) C = 0 := by
      simpa only [show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by omega] using
        wkbT_odd_cycle_integral_eq_zero T₀ Q V hV hT₀ hT₀_diff C hCV (Nat.succ_pos N)
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hodd, add_zero, hIcc, Finset.sum_insert (by simp)]
    have heven : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [heven]
    ring

/-- Uniformly convergent Dunham quantization limit (`eq:I5`, `main.tex:43, 69--70`): if the WKB
series `∑_{k < N} T_k` converges uniformly on `C.trace` to `S_series` satisfying
`(1 / (2i)) ∮_C S_series = K π`, then the even-plus-`T_1` partial quantization sums converge to
`K π`. -/
theorem dunham_tendstoUniformlyOn_integral_eq (T₀ Q : ℂ → ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (C : Cycle) (hCV : C.IsIn V)
    (S_series : ℂ → ℂ) (K : ℕ)
    (hlim : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, wkbT T₀ k z)
      S_series Filter.atTop C.trace)
    (hdunham : (1 / (2 * Complex.I)) * Cycle.integral S_series C = (K : ℂ) * Real.pi) :
    Filter.Tendsto (fun N ↦ (1 / (2 * Complex.I)) *
      (Cycle.integral (wkbT T₀ 0) C +
        Cycle.integral (wkbT T₀ 1) C +
        ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT T₀ (2 * j)) C))
      Filter.atTop (𝓝 ((K : ℂ) * Real.pi)) := by
  let F : ℕ → ℂ → ℂ := fun M z ↦ ∑ k ∈ Finset.range M, wkbT T₀ k z
  have hF_cont : ∀ M : ℕ, ContinuousOn (F M) C.trace := fun M ↦
    continuousOn_finset_sum_local _ fun k _ ↦
      (differentiableOn_wkbT_complex T₀ V hV hT₀_diff
        (fun y hy ↦ (hT₀ y hy).2) k).continuousOn.mono (Cycle.isIn_iff.mp hCV)
  have hS_cont : ContinuousOn S_series C.trace :=
    hlim.continuousOn (Filter.Eventually.of_forall hF_cont).frequently
  have htend_int : Filter.Tendsto (fun M ↦ Cycle.integral (F M) C)
      Filter.atTop (𝓝 (Cycle.integral S_series C)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set L : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
      |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    have hδ : 0 < ε / (L + 1) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / (L + 1)) hδ] with M hM
    have hdiff : Cycle.integral (F M) C - Cycle.integral S_series C =
        Cycle.integral (fun z ↦ F M z - S_series z) C :=
      (Cycle.integral_sub (hF_cont M) hS_cont).symm
    have hbound : ∀ z ∈ C.trace, ‖F M z - S_series z‖ ≤ ε / (L + 1) := fun z hz ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact (hM z hz).le
    have hnorm : ‖Cycle.integral (fun z ↦ F M z - S_series z) C‖ ≤ L * (ε / (L + 1)) :=
      Cycle.norm_integral_le_of_norm_le_const hbound
    rw [dist_eq_norm, hdiff]
    calc
      ‖Cycle.integral (fun z ↦ F M z - S_series z) C‖ ≤ L * (ε / (L + 1)) := hnorm
      _ < ε := by
        have hlt : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith [show L * (ε / (L + 1)) = (L / (L + 1)) * ε by ring]
  have htend_scaled : Filter.Tendsto (fun M ↦ (1 / (2 * Complex.I)) * Cycle.integral (F M) C)
      Filter.atTop (𝓝 ((K : ℂ) * Real.pi)) := by
    rw [← hdunham]
    exact htend_int.const_mul (1 / (2 * Complex.I))
  have hsub : Filter.Tendsto (fun N : ℕ ↦ 2 * N + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htend_even := htend_scaled.comp hsub
  refine htend_even.congr fun N ↦ ?_
  dsimp only [Function.comp_apply, F]
  rw [dunham_truncated_integral_eq T₀ Q V hV hT₀ hT₀_diff C hCV N]

private lemma branchCut_aux_props (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    C.windingNumber (x₂ : ℂ) = 1 ∧
      (∀ y ∈ U \ wkbBranchCut x₁ x₂, (S₀ y) ^ 2 = Q y ∧ S₀ y ≠ 0) := by
  have hC_disj : Disjoint C.trace (wkbBranchCut x₁ x₂) :=
    Set.disjoint_left.mpr fun z hzC ↦ (Cycle.isIn_iff.mp hCU hzC).2
  have hw₂ : C.windingNumber (x₂ : ℂ) = 1 := by
    have hsub : wkbBranchCut x₁ x₂ ⊆ connectedComponentIn (C.trace)ᶜ (x₁ : ℂ) := by
      refine (isConnected_wkbBranchCut hx₁₂.le).isPreconnected.subset_connectedComponentIn ?_ ?_
      · rw [mem_wkbBranchCut_iff]
        exact ⟨Complex.ofReal_im x₁, le_rfl, hx₁₂.le⟩
      · exact hC_disj.symm.subset_compl_right
    have hx₂_mem : (x₂ : ℂ) ∈ wkbBranchCut x₁ x₂ :=
      mem_wkbBranchCut_iff.mpr ⟨Complex.ofReal_im x₂, hx₁₂.le, le_rfl⟩
    rw [Cycle.windingNumber_eq_of_mem_connectedComponentIn (hsub hx₂_mem), hw₁]
  have hS₀_ne : ∀ y ∈ U \ wkbBranchCut x₁ x₂, (S₀ y) ^ 2 = Q y ∧ S₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hS₀_sq y hy, fun h0 ↦ ?_⟩
    have hqy : Q y = 0 := by rw [← hS₀_sq y hy, h0, zero_pow two_ne_zero]
    rcases hQ_zeros y hy.1 hqy with rfl | rfl
    · exact hy.2 (mem_wkbBranchCut_iff.mpr ⟨Complex.ofReal_im x₁, le_rfl, hx₁₂.le⟩)
    · exact hy.2 (mem_wkbBranchCut_iff.mpr ⟨Complex.ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  exact ⟨hw₂, hS₀_ne⟩

/-- Combined truncated Dunham quantization formula (`eq:I5`, `main.tex:43, 57, 61, 69--70`):
incorporating the `n = 0` branch-cut integral and `n = 1` Maslov contribution (`-π / 2`), while
dropping all higher odd WKB terms `2j + 1 ≥ 3`. -/
theorem dunham_truncated_quantization_with_branchCut (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) (N : ℕ) :
    (1 / (2 * Complex.I)) *
        Cycle.integral (fun z ↦ ∑ k ∈ Finset.range (2 * N + 2), wkbT S₀ k z) C =
      ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) +
        (1 / (2 * Complex.I)) * ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT S₀ (2 * j)) C := by
  obtain ⟨hw₂, hS₀_ne⟩ := branchCut_aux_props Q S₀ U x₁ x₂ hx₁₂ hQ_zeros hS₀_sq C hCU hw₁
  have hx₁U : (x₁ : ℂ) ∈ U :=
    hcut (mem_wkbBranchCut_iff.mpr ⟨Complex.ofReal_im x₁, le_rfl, hx₁₂.le⟩)
  have hx₂U : (x₂ : ℂ) ∈ U :=
    hcut (mem_wkbBranchCut_iff.mpr ⟨Complex.ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  have hV_open : IsOpen (U \ wkbBranchCut x₁ x₂) := hU.sdiff (isClosed_wkbBranchCut x₁ x₂)
  have h0 := n0_branchCut_integral_wkbT Q S₀ U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂
    hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁
  have h1 := quantization_n1_wkbT_of_two_simple_zeros Q S₀ U (U \ wkbBranchCut x₁ x₂)
    (x₁ : ℂ) (x₂ : ℂ) (Complex.ofReal_injective.ne hx₁₂.ne) hU hV_open Set.sdiff_subset
    hx₁U hx₂U hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hS₀_ne hS₀_diff C hCU hnull hw₁ hw₂
  have hd := dunham_truncated_integral_eq S₀ Q (U \ wkbBranchCut x₁ x₂) hV_open hS₀_ne hS₀_diff
    C hCU N
  rw [hd, mul_add, mul_add, h0, h1]
  ring

/-- Infinite-series Dunham quantization limit (`eq:I5`, `main.tex:43, 57, 61, 69--70`): if the
contour integrals of the WKB partial sums `(1 / (2i)) ∮_C ∑_{k < N} T_k` converge to `K π`, then
combining the `n = 0` branch-cut phase integral, `n = 1` Maslov contribution (`-π / 2`), and odd
drop-out (`2j + 1 ≥ 3`) yields convergence of the even-term Dunham series to `K π`. -/
theorem dunham_integral_series_branchCut_quantization (Q S₀ : ℂ → ℂ) (U : Set ℂ)
    (x₁ x₂ : ℝ) (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1)
    (K : ℕ)
    (hdunham : Filter.Tendsto (fun N ↦ (1 / (2 * Complex.I)) *
        Cycle.integral (fun z ↦ ∑ k ∈ Finset.range N, wkbT S₀ k z) C)
      Filter.atTop (𝓝 ((K : ℂ) * Real.pi))) :
    Filter.Tendsto (fun N ↦
        ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) +
          (1 / (2 * Complex.I)) * ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT S₀ (2 * j)) C)
      Filter.atTop (𝓝 ((K : ℂ) * Real.pi)) := by
  have hsub : Filter.Tendsto (fun N : ℕ ↦ 2 * N + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine (hdunham.comp hsub).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  exact dunham_truncated_quantization_with_branchCut Q S₀ U x₁ x₂ hx₁₂ hU hcut hQ_an
    hQ_zeros hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁ N

end DunhamSeries

section HarmonicOscillator

/-- Harmonic oscillator Schrödinger ODE (`main.tex:26`) satisfied by the `K`-th Hermite function
`ψ_K` with potential `V(x) = x^2` and eigenvalue `E_K = 2K + 1`. -/
theorem hermiteFunction_schrodinger (K : ℕ) (x : ℝ) :
    -deriv (deriv (TauCeti.hermiteFunction K)) x +
      ((x : ℝ) ^ 2 - (2 * (K : ℝ) + 1)) * TauCeti.hermiteFunction K x = 0 := by
  have h := TauCeti.hermiteFunction_oscillator K x
  linear_combination h

/-- Boundary decay `ψ_K(x) → 0` as `x → +∞` (`main.tex:26`). -/
theorem hermiteFunction_tendsto_zero_atTop (K : ℕ) :
    Filter.Tendsto (TauCeti.hermiteFunction K) Filter.atTop (𝓝 0) := by
  have hpow : ∀ i : ℕ, Filter.Tendsto (fun x : ℝ ↦ x ^ i * Real.exp (-(x ^ 2 / 2)))
      Filter.atTop (𝓝 0) := by
    intro i
    have hhalf : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hmain : Filter.Tendsto
        (fun x : ℝ ↦ (2 : ℝ) ^ i * ((x ^ 2 / 2) ^ i * Real.exp (-(x ^ 2 / 2))))
        Filter.atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hhalf).const_mul
        ((2 : ℝ) ^ i)
      rw [mul_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx i) (Real.exp_pos _).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hxsq : x ≤ x ^ 2 := by nlinarith
      have hpow_le : x ^ i ≤ (x ^ 2) ^ i := pow_le_pow_left₀ (by linarith) hxsq i
      have heq : (2 : ℝ) ^ i * (x ^ 2 / 2) ^ i = (x ^ 2) ^ i := by
        rw [← mul_pow]
        ring
      rw [← mul_assoc, heq]
      exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
  have hpoly : Filter.Tendsto (fun x : ℝ ↦
      Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite K) * Real.exp (-(x ^ 2 / 2)))
      Filter.atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦
        Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite K) * Real.exp (-(x ^ 2 / 2))) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range ((Polynomial.hermite K).natDegree + 1),
          (((Polynomial.hermite K).coeff i : ℝ) * (Real.sqrt 2) ^ i) *
            (x ^ i * Real.exp (-(x ^ 2 / 2))) := by
      ext x
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eq_intCast, mul_pow]
      ring
    rw [heq]
    have hs := tendsto_finset_sum_local (Finset.range ((Polynomial.hermite K).natDegree + 1))
      (f := fun i (x : ℝ) ↦ (((Polynomial.hermite K).coeff i : ℝ) * (Real.sqrt 2) ^ i) *
        (x ^ i * Real.exp (-(x ^ 2 / 2))))
      (a := fun _ ↦ (0 : ℝ))
      fun i _ ↦ by
        have h := (hpow i).const_mul (((Polynomial.hermite K).coeff i : ℝ) * (Real.sqrt 2) ^ i)
        rw [mul_zero] at h
        exact h
    simpa only [Finset.sum_const_zero] using hs
  have hfun : TauCeti.hermiteFunction K = fun x : ℝ ↦
      Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite K) * Real.exp (-(x ^ 2 / 2)) /
        Real.sqrt ((K.factorial : ℝ) * Real.sqrt Real.pi) := by
    ext x
    exact TauCeti.hermiteFunction_def K x
  rw [hfun]
  simpa only [zero_div] using hpoly.div_const (Real.sqrt ((K.factorial : ℝ) * Real.sqrt Real.pi))

/-- Boundary decay `ψ_K(x) → 0` as `x → -∞` (`main.tex:26`). -/
theorem hermiteFunction_tendsto_zero_atBot (K : ℕ) :
    Filter.Tendsto (TauCeti.hermiteFunction K) Filter.atBot (𝓝 0) := by
  have hfun : TauCeti.hermiteFunction K = fun x : ℝ ↦
      (-1 : ℝ) ^ K * TauCeti.hermiteFunction K (-x) := by
    ext x
    rw [TauCeti.hermiteFunction_neg, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hfun]
  have h := ((hermiteFunction_tendsto_zero_atTop K).comp Filter.tendsto_neg_atBot_atTop).const_mul
    ((-1 : ℝ) ^ K)
  rw [mul_zero] at h
  exact h

/-- Exact leading semiclassical phase integral for the harmonic oscillator (`main.tex:57, 65`):
`∫_{-a}^a √(a^2 - x^2) dx = (K + 1 / 2) π` for `a = √(2K + 1)`. -/
theorem harmonic_oscillator_sqrt_integral (K : ℕ) :
    let a := Real.sqrt (2 * (K : ℝ) + 1)
    ∫ x in (-a)..a, Real.sqrt (a ^ 2 - x ^ 2) = ((K : ℝ) + 1 / 2) * Real.pi := by
  intro a
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have ha_sq : a ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt hpos.le
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ Real.sqrt (a ^ 2 - x ^ 2)) ha_pos.ne' (a := (-1 : ℝ)) (b := (1 : ℝ))
  have hscale : ∫ u in (-1 : ℝ)..1, Real.sqrt (a ^ 2 - (a * u) ^ 2) = a * (Real.pi / 2) := by
    have hcongr : (fun u : ℝ ↦ Real.sqrt (a ^ 2 - (a * u) ^ 2)) =
        fun u : ℝ ↦ a * Real.sqrt (1 - u ^ 2) := by
      ext u
      rw [show a ^ 2 - (a * u) ^ 2 = a ^ 2 * (1 - u ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
  have ha_inv :
      a * (a⁻¹ * ∫ x in (-a)..a, Real.sqrt (a ^ 2 - x ^ 2)) =
        a * ∫ u in (-1 : ℝ)..1, Real.sqrt (a ^ 2 - (a * u) ^ 2) :=
    congrArg (a * ·) hcomp.symm
  rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, hscale] at ha_inv
  rw [ha_inv, ← mul_assoc, ← sq, ha_sq]
  ring

/-- Harmonic oscillator `n = 1` quantization and all-odd-order contour vanishing (`n ≥ 1`) for
any holomorphic square-root branch `T₀^2 = Q_K` on `ℂ \ [-a, a]`. -/
theorem harmonic_oscillator_n1_and_odd_of_branch (K : ℕ) (T₀ : ℂ → ℂ)
    (hT₀_diff : DifferentiableOn ℂ T₀
      (Set.univ \ (Complex.ofReal '' Set.Icc (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1)))))
    (hT₀ : ∀ z ∈ Set.univ \ (Complex.ofReal '' Set.Icc (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1))),
      (T₀ z) ^ 2 = z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ) ∧ T₀ z ≠ 0) :
    let a : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
    let Q : ℂ → ℂ := fun z ↦ z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ)
    let C : Cycle := circleCycle 0 (a + 1)
    (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 1) C = -((Real.pi : ℂ) / 2) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbT T₀ (2 * n + 1)) C = 0) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbRatF Q n) C = 0) := by
  intro a Q C
  let V : Set ℂ := Set.univ \ (Complex.ofReal '' Set.Icc (-a) a)
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have hsq_real : a ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt hpos.le
  have ha_sq : (a : ℂ) ^ 2 = ((2 * (K : ℝ) + 1 : ℝ) : ℂ) := by exact_mod_cast hsq_real
  have hV_open : IsOpen V := by
    have hcomp : IsCompact (Complex.ofReal '' Set.Icc (-a) a) :=
      isCompact_Icc.image Complex.continuous_ofReal
    exact isOpen_univ.sdiff hcomp.isClosed
  have hCV : C.IsIn V := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos (by linarith)]
    intro z hz
    refine ⟨Set.mem_univ z, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hz
    have habs : |x| ≤ a := abs_le.mpr hx
    linarith
  have hQ_diff : DifferentiableOn ℂ Q Set.univ :=
    (differentiable_id.pow 2 |>.sub_const _).differentiableOn
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ := hQ_diff.analyticOnNhd isOpen_univ
  have hQ_ne : ∀ y ∈ V, Q y ≠ 0 := fun y hy hq ↦
    (hT₀ y hy).2 (sq_eq_zero_iff.mp ((hT₀ y hy).1.trans hq))
  have hzeros : ∀ z ∈ (Set.univ : Set ℂ), Q z = 0 → z = -(a : ℂ) ∨ z = (a : ℂ) := by
    intro z _ hz
    have hsq : z ^ 2 = (a : ℂ) ^ 2 := by
      rw [ha_sq]
      exact sub_eq_zero.mp hz
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).symm
  have hx_ne : -(a : ℂ) ≠ (a : ℂ) := by
    intro heq
    have har : -a = a := Complex.ofReal_injective (by simpa using heq)
    linarith
  have hx1 : Q (-(a : ℂ)) = 0 := by simp [Q, ha_sq]
  have hx2 : Q (a : ℂ) = 0 := by simp [Q, ha_sq]
  have hderiv : ∀ z : ℂ, deriv Q z = 2 * z := fun z ↦ by
    have hd := (((hasDerivAt_id z).pow 2).sub_const ((2 * (K : ℝ) + 1 : ℝ) : ℂ)).deriv
    change deriv Q z = 2 * z ^ (2 - 1) * 1 at hd
    rw [hd]
    ring
  have hd1 : deriv Q (-(a : ℂ)) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
  have hd2 : deriv Q (a : ℂ) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  have hw1 : C.windingNumber (-(a : ℂ)) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
      rw [dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      linarith)
  have hw2 : C.windingNumber (a : ℂ) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      linarith)
  refine ⟨?_, ?_, ?_⟩
  · exact quantization_n1_wkbT_of_two_simple_zeros Q T₀ Set.univ V (-(a : ℂ)) (a : ℂ)
      hx_ne isOpen_univ hV_open (Set.subset_univ V) trivial trivial hQ_an hzeros hx1 hx2
      hd1 hd2 hT₀ hT₀_diff C hCV (Cycle.isNullHomologous_univ C) hw1 hw2
  · intro n hn
    exact wkbT_odd_cycle_integral_eq_zero T₀ Q V hV_open hT₀ hT₀_diff C hCV hn
  · intro n hn
    exact wkbRatF_cycle_integral_eq_zero Q V hV_open
      (hQ_diff.mono (Set.subset_univ V)) hQ_ne C hCV hn

/-- Concrete harmonic-oscillator witness (`main.tex:26, 61, 69`): for every `K : ℕ`, constructing
the explicit branch `T₀(z) = -(z - a) * ((z + a) / (z - a))^(1/2)` on `ℂ \ [-a, a]` (`a = √(2K+1)`),
all `n = 1` and odd-order `2n + 1 ≥ 3` contour integrals around `circleCycle 0 (a + 1)` evaluate
unconditionally to `-π / 2` and `0`. -/
theorem harmonic_oscillator_n1_and_odd_witness (K : ℕ) :
    let a : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
    let Q : ℂ → ℂ := fun z ↦ z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ)
    let V : Set ℂ := Set.univ \ (Complex.ofReal '' Set.Icc (-a) a)
    let T₀ : ℂ → ℂ := fun z ↦
      -((z - (a : ℂ)) * ((z + (a : ℂ)) / (z - (a : ℂ))) ^ (1 / 2 : ℂ))
    let C : Cycle := circleCycle 0 (a + 1)
    IsOpen V ∧ C.IsIn V ∧ DifferentiableOn ℂ T₀ V ∧
      (∀ z ∈ V, (T₀ z) ^ 2 = Q z ∧ T₀ z ≠ 0) ∧
      (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 1) C = -((Real.pi : ℂ) / 2) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbT T₀ (2 * n + 1)) C = 0) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbRatF Q n) C = 0) := by
  intro a Q V T₀ C
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have hsq_real : a ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt hpos.le
  have ha_sq : (a : ℂ) ^ 2 = ((2 * (K : ℝ) + 1 : ℝ) : ℂ) := by exact_mod_cast hsq_real
  have hV_open : IsOpen V := by
    have hcomp : IsCompact (Complex.ofReal '' Set.Icc (-a) a) :=
      isCompact_Icc.image Complex.continuous_ofReal
    exact isOpen_univ.sdiff hcomp.isClosed
  have hza_ne : ∀ z ∈ V, z - (a : ℂ) ≠ 0 := fun z hz hsub ↦ by
    apply hz.2
    refine ⟨a, ⟨by linarith, le_rfl⟩, ?_⟩
    exact (sub_eq_zero.mp hsub).symm
  have hslit : ∀ z ∈ V, (z + (a : ℂ)) / (z - (a : ℂ)) ∈ Complex.slitPlane := by
    intro z hz
    by_contra hnot
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
    set w : ℂ := (z + (a : ℂ)) / (z - (a : ℂ))
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hnot.2])
    set t : ℝ := -w.re
    have ht_nonneg : 0 ≤ t := by linarith [hnot.1]
    have hw_neg : w = -((t : ℝ) : ℂ) := by
      rw [hw_eq]
      simp [t]
    have hne : z - (a : ℂ) ≠ 0 := hza_ne z hz
    have hmul : z + (a : ℂ) = -((t : ℝ) : ℂ) * (z - (a : ℂ)) :=
      (div_eq_iff hne).mp hw_neg
    have h1t_ne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hz_eq : z = (((t - 1) / (1 + t) * a : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h1t_ne
      have hr : (1 + t) * ((t - 1) / (1 + t) * a) = (t - 1) * a := by
        have h1t : (1 + t : ℝ) ≠ 0 := by linarith
        field_simp
      have hc : ((1 + t : ℝ) : ℂ) * (((t - 1) / (1 + t) * a : ℝ) : ℂ) =
          (((t - 1) * a : ℝ) : ℂ) := by
        exact_mod_cast hr
      rw [hc, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
      linear_combination hmul
    apply hz.2
    refine ⟨(t - 1) / (1 + t) * a, ⟨?_, ?_⟩, hz_eq.symm⟩
    · have hlo : -1 ≤ (t - 1) / (1 + t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      nlinarith
    · have hhi : (t - 1) / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  have hT₀_diff : DifferentiableOn ℂ T₀ V := by
    have hquot : DifferentiableOn ℂ (fun z : ℂ ↦ (z + (a : ℂ)) / (z - (a : ℂ))) V :=
      (differentiableOn_id.add_const _).div (differentiableOn_id.sub_const _) hza_ne
    have hcpow : DifferentiableOn ℂ
        (fun z : ℂ ↦ ((z + (a : ℂ)) / (z - (a : ℂ))) ^ (1 / 2 : ℂ)) V :=
      hquot.cpow_const hslit
    exact ((differentiableOn_id.sub_const _).mul hcpow).neg
  have hT₀ : ∀ z ∈ V, (T₀ z) ^ 2 = Q z ∧ T₀ z ≠ 0 := by
    intro z hz
    have hne : z - (a : ℂ) ≠ 0 := hza_ne z hz
    have hcp_sq : (((z + (a : ℂ)) / (z - (a : ℂ))) ^ (1 / 2 : ℂ)) ^ 2 =
        (z + (a : ℂ)) / (z - (a : ℂ)) := by
      simp [one_div]
    have hcp_ne : ((z + (a : ℂ)) / (z - (a : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl (Complex.slitPlane_ne_zero (hslit z hz))
    refine ⟨?_, neg_ne_zero.mpr (mul_ne_zero hne hcp_ne)⟩
    dsimp only [T₀, Q]
    rw [neg_sq, mul_pow, hcp_sq, ← ha_sq]
    field_simp
    ring
  have hCV : C.IsIn V := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos (by linarith)]
    intro z hz
    refine ⟨Set.mem_univ z, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hz
    have habs : |x| ≤ a := abs_le.mpr hx
    linarith
  obtain ⟨hn1, hodd, hrat⟩ := harmonic_oscillator_n1_and_odd_of_branch K T₀ hT₀_diff hT₀
  exact ⟨hV_open, hCV, hT₀_diff, hT₀, hn1, hodd, hrat⟩

private lemma harmonic_oscillator_wkbT_decay (K : ℕ) (T₀ : ℂ → ℂ)
    (hT₀_diff : DifferentiableOn ℂ T₀
      (Set.univ \ wkbBranchCut (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1))))
    (hT₀ : ∀ z ∈ Set.univ \ wkbBranchCut (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1)),
      (T₀ z) ^ 2 = z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ) ∧ T₀ z ≠ 0) :
    ∀ N : ℕ, 1 ≤ N → ∃ R C : ℝ,
      2 * Real.sqrt (2 * (K : ℝ) + 1) + 1 ≤ R ∧ 0 ≤ C ∧
        (∀ m ∈ Finset.Icc 1 N, ∀ z : ℂ, R ≤ ‖z‖ → ‖wkbT T₀ m z‖ ≤ C / ‖z‖) ∧
        (∀ m ∈ Finset.Icc 2 N, ∀ z : ℂ, R ≤ ‖z‖ → ‖wkbT T₀ m z‖ ≤ C / ‖z‖ ^ 2) := by
  let a : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
  let Q : ℂ → ℂ := fun z ↦ z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ)
  let V : Set ℂ := Set.univ \ wkbBranchCut (-a) a
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have hsq_real : a ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt hpos.le
  have ha_sq : (a : ℂ) ^ 2 = ((2 * (K : ℝ) + 1 : ℝ) : ℂ) := by exact_mod_cast hsq_real
  have hV_open : IsOpen V := isOpen_univ.sdiff (isClosed_wkbBranchCut (-a) a)
  have hmemV : ∀ z : ℂ, a + 1 ≤ ‖z‖ → z ∈ V := fun z hz ↦ by
    refine ⟨Set.mem_univ z, ?_⟩
    rw [mem_wkbBranchCut_iff]
    rintro ⟨him, h1, h2⟩
    have hz_re : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz_re, Complex.norm_real, Real.norm_eq_abs] at hz
    have habs : |z.re| ≤ a := abs_le.mpr ⟨h1, h2⟩
    linarith
  have hQ_lb : ∀ z : ℂ, 2 * a + 1 ≤ ‖z‖ → ‖z‖ ^ 2 / 4 ≤ ‖Q z‖ := fun z hz ↦ by
    have htri : ‖z ^ 2‖ - ‖(a : ℂ) ^ 2‖ ≤ ‖z ^ 2 - (a : ℂ) ^ 2‖ := norm_sub_norm_le _ _
    have hq_eq : Q z = z ^ 2 - (a : ℂ) ^ 2 := by
      dsimp only [Q]
      rw [ha_sq]
    have hn1 : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow z 2
    have hn2 : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    rw [← hq_eq, hn1, hn2] at htri
    nlinarith [ha_pos, hz]
  have hT₀_lb : ∀ z : ℂ, 2 * a + 1 ≤ ‖z‖ → ‖z‖ / 2 ≤ ‖T₀ z‖ := fun z hz ↦ by
    have hzV : z ∈ V := hmemV z (by linarith)
    have hsq : ‖T₀ z‖ ^ 2 = ‖Q z‖ := by
      rw [← norm_pow, (hT₀ z hzV).1]
    have hq := hQ_lb z hz
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (T₀ z), norm_nonneg z]
  have hN1 : ∀ z : ℂ, 2 * a + 1 ≤ ‖z‖ → ‖wkbT T₀ 1 z‖ ≤ 2 / ‖z‖ := fun z hz ↦ by
    have hzV : z ∈ V := hmemV z (by linarith)
    have hz_pos : 0 < ‖z‖ := by linarith
    have hT1 := wkbT_one_eq_neg_deriv_div T₀ Q V hV_open hT₀ hT₀_diff hzV
    have hdQ : deriv Q z = 2 * z := by
      have hd := (((hasDerivAt_id z).pow 2).sub_const ((2 * (K : ℝ) + 1 : ℝ) : ℂ)).deriv
      change deriv Q z = 2 * z ^ (2 - 1) * 1 at hd
      rw [hd]
      ring
    have hq : ‖z‖ ^ 2 / 4 ≤ ‖Q z‖ := hQ_lb z hz
    have hq_pos : 0 < ‖Q z‖ := by nlinarith
    rw [hT1, hdQ, norm_div, norm_neg, norm_mul, norm_mul]
    norm_num
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hq_pos) hz_pos]
    nlinarith
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hN) with hN0 | hN_pos
    · subst hN0
      refine ⟨2 * a + 1, 2, le_rfl, by norm_num, ?_, ?_⟩
      · intro m hm z hz
        rw [Finset.mem_Icc] at hm
        have hm1 : m = 1 := by omega
        subst hm1
        exact hN1 z hz
      · intro m hm
        rw [Finset.mem_Icc] at hm
        omega
    · obtain ⟨R, C, hRa, hC0, hI1, hI2⟩ := ih hN_pos
      let C' : ℝ := max C (4 * C + (N : ℝ) * C ^ 2)
      have hCC' : C ≤ C' := le_max_left _ _
      have hC'0 : 0 ≤ C' := le_trans hC0 hCC'
      have hstep : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖wkbT T₀ (N + 1) z‖ ≤ C' / ‖z‖ ^ 2 := by
        intro z hz
        have hz_ge1 : 1 ≤ ‖z‖ := by linarith
        have hz_pos : 0 < ‖z‖ := by linarith
        have hr_pos : 0 < ‖z‖ / 2 := by linarith
        have hsubV : Metric.closedBall z (‖z‖ / 2) ⊆ V := by
          intro w hw
          rw [Metric.mem_closedBall, dist_eq_norm] at hw
          have hw_lb : ‖z‖ / 2 ≤ ‖w‖ := by
            have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
              simpa only [add_sub_cancel] using norm_add_le w (z - w)
            rw [norm_sub_rev] at htri
            linarith
          exact hmemV w (by linarith)
        have hN_diff : DifferentiableOn ℂ (wkbT T₀ N) V :=
          differentiableOn_wkbT_complex T₀ V hV_open hT₀_diff (fun y hy ↦ (hT₀ y hy).2) N
        have hd_cl : DiffContOnCl ℂ (wkbT T₀ N) (Metric.ball z (‖z‖ / 2)) :=
          ⟨hN_diff.mono (Metric.ball_subset_closedBall.trans hsubV),
            hN_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsubV)⟩
        have h_sph : ∀ w ∈ Metric.sphere z (‖z‖ / 2), ‖wkbT T₀ N w‖ ≤ 2 * C / ‖z‖ := by
          intro w hw
          rw [Metric.mem_sphere, dist_eq_norm] at hw
          have hw_lb : ‖z‖ / 2 ≤ ‖w‖ := by
            have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
              simpa only [add_sub_cancel] using norm_add_le w (z - w)
            rw [norm_sub_rev] at htri
            linarith
          have hwR : R ≤ ‖w‖ := by linarith
          have hN_mem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩
          have hw_bd := hI1 N hN_mem w hwR
          calc
            ‖wkbT T₀ N w‖ ≤ C / ‖w‖ := hw_bd
            _ ≤ C / (‖z‖ / 2) := div_le_div_of_nonneg_left hC0 hr_pos hw_lb
            _ = 2 * C / ‖z‖ := by ring
        have hderiv_bd : ‖deriv (wkbT T₀ N) z‖ ≤ 4 * C / ‖z‖ ^ 2 := by
          have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hd_cl h_sph
          calc
            ‖deriv (wkbT T₀ N) z‖ ≤ (2 * C / ‖z‖) / (‖z‖ / 2) := hc
            _ = 4 * C / ‖z‖ ^ 2 := by
              field_simp
              ring
        have hsum_bd :
            ‖∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z‖ ≤
              (N : ℝ) * C ^ 2 / ‖z‖ ^ 2 := by
          have hterm : ∀ m ∈ Finset.Icc 1 N,
              ‖wkbT T₀ m z * wkbT T₀ (N + 1 - m) z‖ ≤ C ^ 2 / ‖z‖ ^ 2 := by
            intro m hm
            rw [Finset.mem_Icc] at hm
            have hm2 : N + 1 - m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have h1 := hI1 m (Finset.mem_Icc.mpr hm) z (by linarith)
            have h2 := hI1 (N + 1 - m) hm2 z (by linarith)
            rw [norm_mul]
            calc
              ‖wkbT T₀ m z‖ * ‖wkbT T₀ (N + 1 - m) z‖ ≤ (C / ‖z‖) * (C / ‖z‖) :=
                mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hC0 hz_pos.le)
              _ = C ^ 2 / ‖z‖ ^ 2 := by ring
          calc
            ‖∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z‖
                ≤ ∑ m ∈ Finset.Icc 1 N, ‖wkbT T₀ m z * wkbT T₀ (N + 1 - m) z‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 N, (C ^ 2 / ‖z‖ ^ 2) := Finset.sum_le_sum hterm
            _ = ((Finset.Icc 1 N).card : ℝ) * (C ^ 2 / ‖z‖ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ = (N : ℝ) * C ^ 2 / ‖z‖ ^ 2 := by
              have hcard : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
              rw [hcard]
              ring
        have hT₀_bd : ‖z‖ ≤ ‖2 * T₀ z‖ := by
          have hlb := hT₀_lb z (by linarith)
          rw [norm_mul]
          norm_num
          linarith
        have hnum_bd :
            ‖-(deriv (wkbT T₀ N) z +
                ∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z)‖ ≤
              C' / ‖z‖ ^ 2 := by
          rw [norm_neg]
          have hadd := norm_add_le (deriv (wkbT T₀ N) z)
            (∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z)
          have hC'_rhs : 4 * C + (N : ℝ) * C ^ 2 ≤ C' := le_max_right _ _
          calc
            ‖deriv (wkbT T₀ N) z +
                ∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z‖
                ≤ 4 * C / ‖z‖ ^ 2 + (N : ℝ) * C ^ 2 / ‖z‖ ^ 2 := by linarith
            _ = (4 * C + (N : ℝ) * C ^ 2) / ‖z‖ ^ 2 := by ring
            _ ≤ C' / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hC'_rhs (sq_nonneg _)
        rw [wkbT_succ, norm_div]
        calc
          ‖-(deriv (wkbT T₀ N) z +
              ∑ m ∈ Finset.Icc 1 N, wkbT T₀ m z * wkbT T₀ (N + 1 - m) z)‖ / ‖2 * T₀ z‖
              ≤ (C' / ‖z‖ ^ 2) / ‖z‖ :=
            div_le_div₀ (div_nonneg hC'0 (sq_nonneg _)) hnum_bd hz_pos hT₀_bd
          _ = C' / ‖z‖ ^ 3 := by ring
          _ ≤ C' / ‖z‖ ^ 2 := by
            refine div_le_div_of_nonneg_left hC'0 (sq_pos_of_pos hz_pos) ?_
            nlinarith
      refine ⟨2 * R, C', by linarith, hC'0, ?_, ?_⟩
      · intro m hm z hz
        rw [Finset.mem_Icc] at hm
        rcases Nat.lt_or_eq_of_le hm.2 with hlt | rfl
        · calc
            ‖wkbT T₀ m z‖ ≤ C / ‖z‖ := hI1 m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩) z (by linarith)
            _ ≤ C' / ‖z‖ := div_le_div_of_nonneg_right hCC' (norm_nonneg z)
        · have hz_ge1 : 1 ≤ ‖z‖ := by linarith
          calc
            ‖wkbT T₀ (N + 1) z‖ ≤ C' / ‖z‖ ^ 2 := hstep z hz
            _ ≤ C' / ‖z‖ := div_le_div_of_nonneg_left hC'0 (by linarith) (by nlinarith)
      · intro m hm z hz
        rw [Finset.mem_Icc] at hm
        rcases Nat.lt_or_eq_of_le hm.2 with hlt | rfl
        · calc
            ‖wkbT T₀ m z‖ ≤ C / ‖z‖ ^ 2 :=
              hI2 m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩) z (by linarith)
            _ ≤ C' / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hCC' (sq_nonneg _)
        · exact hstep z hz

/-- For the harmonic oscillator `Q_K(z) = z^2 - (2K + 1)`, every WKB term `T_n = wkbT T₀ n` of
order `n ≥ 2` has vanishing contour integral around `circleCycle 0 (√(2K + 1) + 1)`
(`main.tex:43`). -/
theorem harmonic_oscillator_higher_cycle_integral_eq_zero (K : ℕ) (T₀ : ℂ → ℂ)
    (hT₀_diff : DifferentiableOn ℂ T₀
      (Set.univ \ wkbBranchCut (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1))))
    (hT₀ : ∀ z ∈ Set.univ \ wkbBranchCut (-Real.sqrt (2 * (K : ℝ) + 1))
        (Real.sqrt (2 * (K : ℝ) + 1)),
      (T₀ z) ^ 2 = z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ) ∧ T₀ z ≠ 0) :
    let a : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
    let C : Cycle := circleCycle 0 (a + 1)
    ∀ n : ℕ, 2 ≤ n → Cycle.integral (wkbT T₀ n) C = 0 := by
  intro a C n hn
  let V : Set ℂ := Set.univ \ wkbBranchCut (-a) a
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have hV_open : IsOpen V := isOpen_univ.sdiff (isClosed_wkbBranchCut (-a) a)
  have hcut_norm : ∀ z ∈ wkbBranchCut (-a) a, ‖z‖ ≤ a := by
    intro z hz
    rw [mem_wkbBranchCut_iff] at hz
    have hz_re : z = (z.re : ℂ) := Complex.ext rfl hz.1
    rw [hz_re, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  have hcircle_in : ∀ r : ℝ, a < r → (circleCycle 0 r).IsIn V := by
    intro r hr
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos (by linarith)]
    intro z hz
    refine ⟨Set.mem_univ z, fun hcut ↦ ?_⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    linarith [hcut_norm z hcut]
  have hCV : C.IsIn V := hcircle_in (a + 1) (by linarith)
  obtain ⟨R, C₀, hRa, hC₀, _, hI2⟩ := harmonic_oscillator_wkbT_decay K T₀ hT₀_diff hT₀ n (by omega)
  have norm_lt : ∀ ε : ℝ, 0 < ε → ‖Cycle.integral (wkbT T₀ n) C‖ < ε := by
    intro ε hε
    let r : ℝ := max R (2 * Real.pi * C₀ / ε + 1)
    have hRr : R ≤ r := le_max_left _ _
    have hr_gt : a < r := by linarith
    have hr_pos : 0 < r := by linarith
    let D : Cycle := circleCycle 0 r
    have hDV : D.IsIn V := hcircle_in r hr_gt
    have hwind : ∀ z ∈ wkbBranchCut (-a) a, C.windingNumber z = D.windingNumber z := by
      intro z hz
      have hz_norm : dist z 0 ≤ a := by simpa only [dist_zero_right] using hcut_norm z hz
      have h1 : C.windingNumber z = 1 :=
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by linarith)
      have h2 : D.windingNumber z = 1 :=
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by linarith)
      rw [h1, h2]
    have hint_eq : Cycle.integral (wkbT T₀ n) C = Cycle.integral (wkbT T₀ n) D :=
      Cycle.integral_eq_of_windingNumber_eq isOpen_univ (isClosed_wkbBranchCut (-a) a)
        (differentiableOn_wkbT_complex T₀ V hV_open hT₀_diff (fun y hy ↦ (hT₀ y hy).2) n)
        hCV hDV (Cycle.isNullHomologous_univ C) (Cycle.isNullHomologous_univ D) hwind
    have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖wkbT T₀ n z‖ ≤ C₀ / r ^ 2 := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hn_mem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      simpa only [hz] using hI2 n hn_mem z (by linarith)
    have hint_bd : ‖Cycle.integral (wkbT T₀ n) D‖ ≤ 2 * Real.pi * r * (C₀ / r ^ 2) := by
      rw [Cycle.integral_circleCycle]
      exact circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hbd_sph
    have hr_rhs : 2 * Real.pi * C₀ / ε + 1 ≤ r := le_max_right _ _
    have hlt_eps : 2 * Real.pi * r * (C₀ / r ^ 2) < ε := by
      have heq : 2 * Real.pi * r * (C₀ / r ^ 2) = 2 * Real.pi * C₀ / r := by
        field_simp
      rw [heq, div_lt_iff₀ hr_pos]
      have hpi : 2 * Real.pi * C₀ ≤ ε * (2 * Real.pi * C₀ / ε + 1) - ε := by
        field_simp
        linarith
      nlinarith
    rw [hint_eq]
    exact lt_of_le_of_lt hint_bd hlt_eps
  by_contra hne
  have hpos_norm : 0 < ‖Cycle.integral (wkbT T₀ n) C‖ := norm_pos_iff.mpr hne
  exact lt_irrefl _ (norm_lt _ hpos_norm)

/-- Joint harmonic-oscillator witness (`main.tex:26, 43, 57, 61, 65, 69`): for every `K : ℕ`,
`Q_K(z) = z^2 - (2K + 1)` with branch-cut square root `T₀ = -wkbBranchSqrt (fun _ ↦ 1) (-a) a`
(`a = √(2K + 1)`) and contour `circleCycle 0 (a + 1)` jointly satisfies the Hermite Schrödinger
equation and `±∞` decay, analyticity and branch properties on `ℂ \ [-a, a]`, the `n = 0`
branch-cut integral `(K + 1/2) π`, the `n = 1` integral `-π / 2`, the leading quantization rule
`K π`, the truncated and infinite-series Dunham quantization formulas, vanishing of all higher
contour integrals `∮ wkbT T₀ n = 0` (`n ≥ 2`), and odd-order contour vanishing (`n ≥ 1`). -/
theorem dunham_harmonic_oscillator_witness (K : ℕ) :
    let a : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
    let Q : ℂ → ℂ := fun z ↦ z ^ 2 - ((2 * (K : ℝ) + 1 : ℝ) : ℂ)
    let V : Set ℂ := Set.univ \ wkbBranchCut (-a) a
    let T₀ : ℂ → ℂ := fun z ↦ -wkbBranchSqrt (fun _ ↦ 1) (-a) a z
    let C : Cycle := circleCycle 0 (a + 1)
    (∀ x : ℝ, -deriv (deriv (TauCeti.hermiteFunction K)) x +
      ((x : ℝ) ^ 2 - (2 * (K : ℝ) + 1)) * TauCeti.hermiteFunction K x = 0) ∧
      Filter.Tendsto (TauCeti.hermiteFunction K) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (TauCeti.hermiteFunction K) Filter.atBot (𝓝 0) ∧
      IsOpen V ∧ C.IsIn V ∧ DifferentiableOn ℂ T₀ V ∧
      (∀ z ∈ V, (T₀ z) ^ 2 = Q z ∧ T₀ z ≠ 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (T₀ (((a + t : ℝ) : ℂ))).re < 0) ∧
      (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 0) C =
        (((K : ℂ) + 1 / 2) * (Real.pi : ℂ)) ∧
      (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 1) C = -((Real.pi : ℂ) / 2) ∧
      (1 / (2 * Complex.I)) * (Cycle.integral (wkbT T₀ 0) C + Cycle.integral (wkbT T₀ 1) C) =
        (K : ℂ) * (Real.pi : ℂ) ∧
      (∫ x in (-a)..a, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi ∧
      (∀ N : ℕ, (1 / (2 * Complex.I)) *
          Cycle.integral (fun z ↦ ∑ k ∈ Finset.range (2 * N + 2), wkbT T₀ k z) C =
        (K : ℂ) * (Real.pi : ℂ) +
          (1 / (2 * Complex.I)) * ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT T₀ (2 * j)) C) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbT T₀ (2 * n + 1)) C = 0) ∧
      (∀ n : ℕ, 1 ≤ n → Cycle.integral (wkbRatF Q n) C = 0) ∧
      (∀ n : ℕ, 2 ≤ n → Cycle.integral (wkbT T₀ n) C = 0) ∧
      Filter.Tendsto (fun N ↦ (1 / (2 * Complex.I)) *
          Cycle.integral (fun z ↦ ∑ k ∈ Finset.range N, wkbT T₀ k z) C)
        Filter.atTop (𝓝 ((K : ℂ) * (Real.pi : ℂ))) ∧
      Filter.Tendsto (fun N ↦
          ((∫ x in (-a)..a, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) +
            (1 / (2 * Complex.I)) * ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT T₀ (2 * j)) C)
        Filter.atTop (𝓝 ((K : ℂ) * (Real.pi : ℂ))) := by
  intro a Q V T₀ C
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
  have hx₁₂ : -a < a := by linarith
  have hsq_real : a ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt hpos.le
  have ha_sq : (a : ℂ) ^ 2 = ((2 * (K : ℝ) + 1 : ℝ) : ℂ) := by exact_mod_cast hsq_real
  have hV_open : IsOpen V := isOpen_univ.sdiff (isClosed_wkbBranchCut (-a) a)
  have hCV : C.IsIn V := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos (by linarith)]
    intro z hz
    refine ⟨Set.mem_univ z, ?_⟩
    rw [mem_wkbBranchCut_iff]
    rintro ⟨him, h1, h2⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_re : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz_re, Complex.norm_real, Real.norm_eq_abs] at hz
    have habs : |z.re| ≤ a := abs_le.mpr ⟨h1, h2⟩
    linarith
  have hT₀_diff : DifferentiableOn ℂ T₀ V :=
    (differentiableOn_wkbBranchSqrt hx₁₂ (differentiableOn_const (1 : ℂ))
      fun _ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)).neg
  have hT₀ : ∀ z ∈ V, (T₀ z) ^ 2 = Q z ∧ T₀ z ≠ 0 := by
    intro z hz
    have hsq := wkbBranchSqrt_sq (R := fun _ ↦ 1) hz.2 hx₁₂
    have hne := wkbBranchSqrt_ne_zero (R := fun _ ↦ 1) hx₁₂ hz.2 one_ne_zero
    refine ⟨?_, neg_ne_zero.mpr hne⟩
    dsimp only [T₀, Q]
    rw [neg_sq, hsq, ← ha_sq, Complex.ofReal_neg]
    ring
  have hT₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (T₀ (((a + t : ℝ) : ℂ))).re < 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    have hpos_re := (re_wkbBranchSqrt_pos_of_gt (R := fun _ ↦ 1) (x := a + t) hx₁₂
      (by linarith) Complex.one_im (by norm_num)).1
    dsimp only [T₀]
    rw [Complex.neg_re]
    linarith
  have hQ_diff : DifferentiableOn ℂ Q Set.univ :=
    (differentiable_id.pow 2 |>.sub_const _).differentiableOn
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ := hQ_diff.analyticOnNhd isOpen_univ
  have hQ_zeros : ∀ z ∈ (Set.univ : Set ℂ), Q z = 0 →
      z = ((-a : ℝ) : ℂ) ∨ z = (a : ℂ) := by
    intro z _ hz
    have hsq : z ^ 2 = (a : ℂ) ^ 2 := by
      rw [ha_sq]
      exact sub_eq_zero.mp hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_z | hneg_z
    · exact Or.inr hpos_z
    · exact Or.inl (by rw [Complex.ofReal_neg]; exact hneg_z)
  have hx₁ : Q ((-a : ℝ) : ℂ) = 0 := by
    dsimp only [Q]
    rw [Complex.ofReal_neg, neg_sq, ha_sq, sub_self]
  have hx₂ : Q (a : ℂ) = 0 := by
    dsimp only [Q]
    rw [ha_sq, sub_self]
  have hderiv : ∀ z : ℂ, deriv Q z = 2 * z := fun z ↦ by
    have hd := (((hasDerivAt_id z).pow 2).sub_const ((2 * (K : ℝ) + 1 : ℝ) : ℂ)).deriv
    change deriv Q z = 2 * z ^ (2 - 1) * 1 at hd
    rw [hd]
    ring
  have hd₁ : deriv Q ((-a : ℝ) : ℂ) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ha_pos.ne'))
  have hd₂ : deriv Q (a : ℂ) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  have hQ_real : ∀ x : ℝ, (x : ℂ) ∈ (Set.univ : Set ℂ) → (Q (x : ℂ)).im = 0 := fun x _ ↦ by
    dsimp only [Q]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_im]
  have hQ_neg : ∀ x ∈ Set.Ioo (-a) a, (Q (x : ℂ)).re < 0 := fun x hx ↦ by
    dsimp only [Q]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re, ← hsq_real]
    nlinarith [hx.1, hx.2]
  have hw₁ : C.windingNumber ((-a : ℝ) : ℂ) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ha_pos]
      linarith)
  have hreal_int :
      (∫ x in (-a)..a, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi := by
    have hq_fun :
        (fun x : ℝ ↦ Real.sqrt (-(Q (x : ℂ)).re)) = fun x : ℝ ↦ Real.sqrt (a ^ 2 - x ^ 2) := by
      ext x
      dsimp only [Q]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re, ← hsq_real]
      ring_nf
    rw [hq_fun]
    exact harmonic_oscillator_sqrt_integral K
  have h0_raw := n0_branchCut_integral_wkbT Q T₀ Set.univ (-a) a hx₁₂ isOpen_univ
    (Set.subset_univ _) hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg hT₀_diff
    (fun z hz ↦ (hT₀ z hz).1) hT₀_neg C hCV (Cycle.isNullHomologous_univ C) hw₁
  have h0 :
      (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 0) C =
        (((K : ℂ) + 1 / 2) * (Real.pi : ℂ)) := by
    rw [h0_raw, hreal_int]
    push_cast
    rfl
  have hT₀_diff_set : DifferentiableOn ℂ T₀ (Set.univ \ (Complex.ofReal '' Set.Icc (-a) a)) := by
    rw [← wkbBranchCut_def]
    exact hT₀_diff
  have hT₀_set : ∀ z ∈ Set.univ \ (Complex.ofReal '' Set.Icc (-a) a),
      (T₀ z) ^ 2 = Q z ∧ T₀ z ≠ 0 := by
    rw [← wkbBranchCut_def]
    exact hT₀
  obtain ⟨hn1, hodd, hrat⟩ := harmonic_oscillator_n1_and_odd_of_branch K T₀ hT₀_diff_set hT₀_set
  have hquant :
      (1 / (2 * Complex.I)) * (Cycle.integral (wkbT T₀ 0) C + Cycle.integral (wkbT T₀ 1) C) =
        (K : ℂ) * (Real.pi : ℂ) := by
    rw [mul_add, h0, hn1]
    ring
  have hdunham : ∀ N : ℕ, (1 / (2 * Complex.I)) *
      Cycle.integral (fun z ↦ ∑ k ∈ Finset.range (2 * N + 2), wkbT T₀ k z) C =
        (K : ℂ) * (Real.pi : ℂ) +
          (1 / (2 * Complex.I)) * ∑ j ∈ Finset.Icc 1 N, Cycle.integral (wkbT T₀ (2 * j)) C := by
    intro N
    have htrunc := dunham_truncated_quantization_with_branchCut Q T₀ Set.univ (-a) a hx₁₂
      isOpen_univ (Set.subset_univ _) hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg
      hT₀_diff (fun z hz ↦ (hT₀ z hz).1) hT₀_neg C hCV (Cycle.isNullHomologous_univ C) hw₁ N
    rw [htrunc, hreal_int]
    push_cast
    ring
  have hhigher : ∀ n : ℕ, 2 ≤ n → Cycle.integral (wkbT T₀ n) C = 0 :=
    harmonic_oscillator_higher_cycle_integral_eq_zero K T₀ hT₀_diff hT₀
  have hdunham_lim : Filter.Tendsto (fun N ↦ (1 / (2 * Complex.I)) *
      Cycle.integral (fun z ↦ ∑ k ∈ Finset.range N, wkbT T₀ k z) C)
      Filter.atTop (𝓝 ((K : ℂ) * (Real.pi : ℂ))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ ?_
    have hcont : ∀ k : ℕ, ContinuousOn (wkbT T₀ k) C.trace := fun k ↦
      (differentiableOn_wkbT_complex T₀ V hV_open hT₀_diff
        (fun y hy ↦ (hT₀ y hy).2) k).continuousOn.mono (Cycle.isIn_iff.mp hCV)
    rw [cycle_integral_finset_sum _ _ _ fun k _ ↦ hcont k]
    have hsum_eq : ∑ k ∈ Finset.range N, Cycle.integral (wkbT T₀ k) C =
        Cycle.integral (wkbT T₀ 0) C + Cycle.integral (wkbT T₀ 1) C := by
      have hsplit : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_eq_zero fun k hk ↦ hhigher k (Finset.mem_Ico.mp hk).1, add_zero]
    rw [hsum_eq, hquant]
  have heven_lim := dunham_integral_series_branchCut_quantization Q T₀ Set.univ (-a) a hx₁₂
    isOpen_univ (Set.subset_univ _) hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg
    hT₀_diff (fun z hz ↦ (hT₀ z hz).1) hT₀_neg C hCV (Cycle.isNullHomologous_univ C) hw₁ K
    (by simpa only using hdunham_lim)
  exact ⟨hermiteFunction_schrodinger K, hermiteFunction_tendsto_zero_atTop K,
    hermiteFunction_tendsto_zero_atBot K, hV_open, hCV, hT₀_diff, hT₀, hT₀_neg,
    h0, hn1, hquant, hreal_int, hdunham, hodd, hrat, hhigher, hdunham_lim, heven_lim⟩

end HarmonicOscillator

end Papers.arxiv_2302_03515

end
end
