module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.BornEvolution
public import Papers.arxiv_2303_05908.SaffmanCore
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Trace-Class Turbulent Density Matrix and Heisenberg Lifetime Cutoff

Formalization of Section 5 of S. V. Talalov, *"The turbulence development at its initial stage: a
scenario based on the idea of vortices decay"*, `arXiv:2303.05908v3`
(`https://arxiv.org/abs/2303.05908`), verified under standard Lean axioms.

## Main declarations

* `evolutionRankOne`, `decayBox`, `decaySimplex`, `weightedStateIntegrand`,
  `integrableOn_weightedStateIntegrand_decayBox`, `integrableOn_weightedStateIntegrand_prod`:
  pure-state trace-class projection $|\Psi_{t_1\dots t_N}\rangle\langle\Psi_{t_1\dots t_N}|$,
  hypercube and ordered-simplex decay domains, and Bochner integrability on
  $[0, \Delta\mathsf{t}] \times [0, t]^N$.
* `fixedLifetimeDensityMatrix`, `fixedLifetimeDensityMatrix_eq_integral_decaySimplex`,
  `turbulentDensityMatrix`, `turbulentDensityMatrix_eq_setIntegral_prod`,
  `turbulentDensityMatrix_eq_integral_decaySimplex`: trace-class turbulent density operator
  $\hat{\rho}(t)$ (Eq. (26)), Fubini reduction, and equivalence between $[0, t]^N$ and
  the ordered simplex $0 < t_1 < \dots < t_N < t$.
* `isTraceClassPositive_turbulentDensityMatrix`, `adjoint_turbulentDensityMatrix`,
  `traceClassTraceCLM_turbulentDensityMatrix`, `traceClassTraceCLM_turbulentDensityMatrix_pos`,
  `normalizedTurbulentDensityMatrix`, `isDensityState_normalizedTurbulentDensityMatrix`,
  `turbulentDensityMatrix_toCLM_vanishes_off_support`: positivity, self-adjointness, strict trace
  positivity for $f \neq 0$, normalized density state, and sector support in
  $\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$.
* `heisenbergLifetimeCutoff`, `canonicalTurbulentDensityMatrix`, `zeroIndex_densityMatrix_eq_zero`,
  `canonicalTurbulentDensityMatrix_nondegenerate_witness`: Heisenberg cutoff $\Delta\mathsf{t}$
  (Eq. (33)), vanishing of the literal $k = 0$ formula from Eq. (30),
  and a non-degenerate intended-domain witness.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`),
Section 5 (Eqs. (26)–(33), lines 501–595).

## Formalization Notes

- **Fixed `N : ℕ` vs. `decayCountNat` in Eq. (26) (`Talalov_2023_revised2.tex`, line 501)**:
  Eq. (26) places $(\Delta\mathsf{t})^{-(N+1)}$ and the $N$-fold integral $\int_0^t \dots \int_0^t
  dt_1 \dots dt_N$ outside $\int_0^{\Delta\mathsf{t}} d\mathsf{t^v}$, treating $N$ as a fixed
  parameter rather than $\lfloor t/\mathsf{t^v} \rfloor - 1$ (Eq. (16)). Taking explicit `N : ℕ`
  matches Eq. (26) verbatim.
- **Bounded splitting parameter `S` (`Talalov_2023_revised2.tex`, Eq. (20) & Eq. (26))**:
  `turbulentDensityMatrix` is parameterized by any bounded $S : \boldsymbol{H}_1 \to_L
  \boldsymbol{H}_2$ (such as `canonicalShellSplitting` from `SplittingOperator.lean`) because the
  unregularized Dirac-delta kernel in Eq. (20) does not define an $L^2$ operator kernel
  (`not_exists_L2_kernel_omegaOneModeShellPairing`).
- **Lower product index in Eq. (30) (`arXiv:2303.05908v3`, Section 5, line 540)**:
  substituting the literal $k = 0$ product $\prod_{k=0}^N w_k(\mathsf{t^v}; t_{k-1}, t_k)$
  into Eq. (26) causes the density matrix integral to vanish identically
  (`zeroIndex_densityMatrix_eq_zero`), repaired by `scenarioDecayWeight` ($k = 1, \dots, N$).
- **Sector support (`arXiv:2303.05908v3`, Section 4, line 473)**: `turbulentDensityMatrix` has
  operator support inside $\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$
  (`turbulentDensityMatrix_toCLM_vanishes_off_support`,
  `turbulentDensityMatrix_toCLM_apply_sector_eq_zero`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_05908

/-! ### 0. Generic Trace-Class Bochner Integral Helpers -/

section GenericTraceClassIntegrals

private lemma traceClassTraceCLM_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : H) :
    TauCeti.traceClassTraceCLM ℂ H (OperatorIdeal.traceClassRankOne ψ ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  refine (OperatorIdeal.traceClassTraceCLM_traceClassRankOne ψ ψ).trans ?_
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma continuous_traceClassRankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    Continuous (fun u : H ↦ OperatorIdeal.traceClassRankOne u u) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let M : ℝ := 2 * ‖u‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min (1 : ℝ) (ε / M), lt_min zero_lt_one (div_pos hε hM), fun v hv ↦ ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hvε : dist v u < ε / M := lt_of_lt_of_le hv (min_le_right _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_norm_le v u
    rw [← dist_eq_norm] at this
    linarith
  have hdiff : OperatorIdeal.traceClassRankOne v v - OperatorIdeal.traceClassRankOne u u =
      OperatorIdeal.traceClassRankOne (v - u) v + OperatorIdeal.traceClassRankOne u (v - u) := by
    apply TauCeti.OperatorGauge.Carrier.ext
    ext w
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      OperatorIdeal.toContinuousLinearMap_traceClassRankOne, sub_apply, add_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hdiff]
  calc
    ‖OperatorIdeal.traceClassRankOne (v - u) v + OperatorIdeal.traceClassRankOne u (v - u)‖
      ≤ ‖OperatorIdeal.traceClassRankOne (v - u) v‖ + ‖OperatorIdeal.traceClassRankOne u (v - u)‖ :=
        norm_add_le _ _
    _ = ‖v - u‖ * ‖v‖ + ‖u‖ * ‖v - u‖ := by
        rw [OperatorIdeal.norm_traceClassRankOne, OperatorIdeal.norm_traceClassRankOne]
    _ = ‖v - u‖ * (‖v‖ + ‖u‖) := by ring
    _ ≤ dist v u * M := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hvε hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private lemma isTraceClassPositive_ofReal_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : OperatorIdeal.TraceClassEnd H}
    (hρ : OperatorIdeal.IsTraceClassPositive ρ) {c : ℝ} (hc : 0 ≤ c) :
    OperatorIdeal.IsTraceClassPositive ((c : ℂ) • ρ) := by
  rw [show (c : ℂ) • ρ = c • ρ from IsScalarTower.algebraMap_smul ℂ c ρ]
  exact hρ.smul_of_nonneg hc

private lemma integrableOn_ofReal_smul_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {s : Set X} (hs : IsCompact s) {w : X → ℝ}
    (hwm : Measurable w) (hwb : ∀ x ∈ s, ‖w x‖ ≤ 1) {ψ : X → H} (hψ : Continuous ψ) :
    IntegrableOn (fun x ↦ (w x : ℂ) • OperatorIdeal.traceClassRankOne (ψ x) (ψ x)) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have hmeas_w : AEStronglyMeasurable (fun x ↦ (w x : ℂ)) (μ.restrict s) :=
    (Complex.continuous_ofReal.measurable.comp hwm).aemeasurable.aestronglyMeasurable
  have hcont_op : Continuous (fun x ↦ OperatorIdeal.traceClassRankOne (ψ x) (ψ x)) :=
    continuous_traceClassRankOne_self.comp hψ
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hcont_op.continuousOn
  refine MeasureTheory.Integrable.of_bound
    (hmeas_w.smul hcont_op.aestronglyMeasurable) (max C 0) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [norm_smul, Complex.norm_real]
  calc
    ‖w x‖ * ‖OperatorIdeal.traceClassRankOne (ψ x) (ψ x)‖
      ≤ 1 * C := mul_le_mul (hwb x hx) (hC x hx) (norm_nonneg _) zero_le_one
    _ = C := one_mul C
    _ ≤ max C 0 := le_max_left C 0

private lemma isTraceClassPositive_setIntegral_generic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {g : X → OperatorIdeal.TraceClassEnd H}
    (hg : IntegrableOn g s μ) (hpos : ∀ x ∈ s, OperatorIdeal.IsTraceClassPositive (g x)) :
    OperatorIdeal.IsTraceClassPositive (∫ x in s, g x ∂μ) := by
  rw [OperatorIdeal.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  intro Φ
  let L₁ : OperatorIdeal.TraceClassEnd H →L[ℂ] H →L[ℂ] H :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  let L : OperatorIdeal.TraceClassEnd H →L[ℂ] ℂ :=
    (innerSL ℂ Φ).comp ((ContinuousLinearMap.apply ℂ H Φ).comp L₁)
  have hL_eval (T : OperatorIdeal.TraceClassEnd H) :
      L T = ⟪Φ, T.toContinuousLinearMap Φ⟫_ℂ := by
    dsimp only [L, L₁]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, innerSL_apply_apply]
  have hint_eq : ⟪Φ, (∫ x in s, g x ∂μ).toContinuousLinearMap Φ⟫_ℂ =
      ∫ x in s, ⟪Φ, (g x).toContinuousLinearMap Φ⟫_ℂ ∂μ := by
    simpa only [hL_eval] using (L.integral_comp_comm hg).symm
  have hreal_ae : ∀ᵐ x ∂μ.restrict s,
      ((⟪Φ, (g x).toContinuousLinearMap Φ⟫_ℂ).im = 0) ∧
      0 ≤ (⟪Φ, (g x).toContinuousLinearMap Φ⟫_ℂ).re := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hx_pos := (OperatorIdeal.isTraceClassPositive_iff.mp (hpos x hx)).inner_nonneg_right Φ
    have hre := Complex.nonneg_iff.mp hx_pos
    exact ⟨hre.2.symm, hre.1⟩
  have hL_int : Integrable (fun x ↦ ⟪Φ, (g x).toContinuousLinearMap Φ⟫_ℂ) (μ.restrict s) := by
    simpa only [hL_eval] using L.integrable_comp hg
  have him_zero : (⟪Φ, (∫ x in s, g x ∂μ).toContinuousLinearMap Φ⟫_ℂ).im = 0 := by
    rw [hint_eq, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hL_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hreal_ae] with x hx
    exact hx.1
  have hre_nonneg : 0 ≤ (⟪Φ, (∫ x in s, g x ∂μ).toContinuousLinearMap Φ⟫_ℂ).re := by
    rw [hint_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hL_int]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hreal_ae] with x hx
    exact hx.2
  have hswap : ⟪(∫ x in s, g x ∂μ).toContinuousLinearMap Φ, Φ⟫_ℂ =
      star ⟪Φ, (∫ x in s, g x ∂μ).toContinuousLinearMap Φ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have him_swap : (⟪(∫ x in s, g x ∂μ).toContinuousLinearMap Φ, Φ⟫_ℂ).im = 0 := by
    rw [hswap, Complex.star_def, Complex.conj_im, him_zero, neg_zero]
  have hre_swap : (⟪(∫ x in s, g x ∂μ).toContinuousLinearMap Φ, Φ⟫_ℂ).re =
      (⟪Φ, (∫ x in s, g x ∂μ).toContinuousLinearMap Φ⟫_ℂ).re := by
    rw [hswap, Complex.star_def, Complex.conj_re]
  refine ⟨?_, ?_⟩
  · simp only [RCLike.re_to_complex]
    exact Complex.ext rfl him_swap.symm
  · simpa only [RCLike.re_to_complex, hre_swap] using hre_nonneg

private lemma traceClassTraceCLM_ofReal_smul_setIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (c : ℝ) {g : X → OperatorIdeal.TraceClassEnd H} (hg : IntegrableOn g s μ) :
    TauCeti.traceClassTraceCLM ℂ H ((c : ℂ) • ∫ x in s, g x ∂μ) =
      (c : ℂ) * ∫ x in s, TauCeti.traceClassTraceCLM ℂ H (g x) ∂μ := by
  rw [map_smul, smul_eq_mul, (TauCeti.traceClassTraceCLM ℂ H).integral_comp_comm hg]

private lemma traceClassTraceCLM_ofReal_smul_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) (ψ : H) :
    TauCeti.traceClassTraceCLM ℂ H ((r : ℂ) • OperatorIdeal.traceClassRankOne ψ ψ) =
      ((r * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_smul, smul_eq_mul, traceClassTraceCLM_rankOne_self, ← Complex.ofReal_mul]

private lemma isDensityState_inv_trace_smul_generic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : OperatorIdeal.TraceClassEnd H}
    (hpos : OperatorIdeal.IsTraceClassPositive ρ)
    (htr : 0 < (TauCeti.traceClassTraceCLM ℂ H ρ).re) :
    OperatorIdeal.IsDensityState
      ((((TauCeti.traceClassTraceCLM ℂ H ρ).re)⁻¹ : ℂ) • ρ) := by
  have him : (TauCeti.traceClassTraceCLM ℂ H ρ).im = 0 :=
    (Complex.nonneg_iff.mp hpos.traceClassTraceCLM_nonneg).2.symm
  rw [OperatorIdeal.isDensityState_iff]
  refine ⟨?_, ?_⟩
  · have h1 : (((TauCeti.traceClassTraceCLM ℂ H ρ).re)⁻¹ : ℝ) ≥ 0 := inv_nonneg.mpr htr.le
    simpa only [Complex.ofReal_inv] using isTraceClassPositive_ofReal_smul hpos h1
  · have htr_eq : TauCeti.traceClassTraceCLM ℂ H ρ =
        ((TauCeti.traceClassTraceCLM ℂ H ρ).re : ℂ) :=
      Complex.ext rfl him
    rw [map_smul, smul_eq_mul, htr_eq, ← Complex.ofReal_inv]
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ htr.ne', Complex.ofReal_one]

private lemma toCLM_apply_ofReal_smul_setIntegral_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (c : ℝ) {g : X → OperatorIdeal.TraceClassEnd H} (hg : IntegrableOn g s μ) (v : H)
    (h0 : ∀ x, (g x).toContinuousLinearMap v = 0) :
    (((c : ℂ) • ∫ x in s, g x ∂μ).toContinuousLinearMap) v = 0 := by
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, smul_eq_zero]
  right
  let L₁ : OperatorIdeal.TraceClassEnd H →L[ℂ] H →L[ℂ] H :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  let L : OperatorIdeal.TraceClassEnd H →L[ℂ] H := (ContinuousLinearMap.apply ℂ H v).comp L₁
  have hL_eval (T : OperatorIdeal.TraceClassEnd H) : L T = T.toContinuousLinearMap v := by
    dsimp only [L, L₁]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  rw [← hL_eval, ← L.integral_comp_comm hg]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  change L (g x) = 0
  rw [hL_eval]
  exact h0 x

private lemma linearMap_toCLM_apply_ofReal_smul_setIntegral_eq_zero {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [NormedSpace ℂ K] [CompleteSpace K] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (c : ℝ) {g : X → OperatorIdeal.TraceClassEnd H} (hg : IntegrableOn g s μ)
    (v : H) (P : H →L[ℂ] K) (h0 : ∀ x, P ((g x).toContinuousLinearMap v) = 0) :
    P ((((c : ℂ) • ∫ x in s, g x ∂μ).toContinuousLinearMap) v) = 0 := by
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, map_smul, smul_eq_zero]
  right
  let L₁ : OperatorIdeal.TraceClassEnd H →L[ℂ] H →L[ℂ] H :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  let L : OperatorIdeal.TraceClassEnd H →L[ℂ] K :=
    P.comp ((ContinuousLinearMap.apply ℂ H v).comp L₁)
  have hL_eval (T : OperatorIdeal.TraceClassEnd H) : L T = P (T.toContinuousLinearMap v) := by
    dsimp only [L, L₁]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  rw [← hL_eval, ← L.integral_comp_comm hg]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  change L (g x) = 0
  rw [hL_eval]
  exact h0 x

private lemma toCLM_apply_ofReal_smul_rankOne_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) (ψ v : H) (h0 : ⟪ψ, v⟫_ℂ = 0) :
    (((r : ℂ) • OperatorIdeal.traceClassRankOne ψ ψ).toContinuousLinearMap) v = 0 := by
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    OperatorIdeal.toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, h0, zero_smul, smul_zero]

private lemma linearMap_toCLM_apply_ofReal_smul_rankOne_eq_zero {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [NormedSpace ℂ K] (P : H →L[ℂ] K) (r : ℝ) (ψ Φ : H) (hP : P ψ = 0) :
    P ((((r : ℂ) • OperatorIdeal.traceClassRankOne ψ ψ).toContinuousLinearMap) Φ) = 0 := by
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    OperatorIdeal.toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, map_smul, map_smul, hP, smul_zero, smul_zero]

private lemma ofReal_smul_eq_zero_of_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℝ} (hr : r = 0)
    (A : OperatorIdeal.TraceClassEnd H) : (r : ℂ) • A = 0 := by
  rw [hr, Complex.ofReal_zero, zero_smul]

private lemma setIntegral_indicator_subset_generic {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} (ht : MeasurableSet t) (hst : t ⊆ s) (g : X → H) :
    ∫ x in s, t.indicator g x ∂μ = ∫ x in t, g x ∂μ := by
  rw [setIntegral_indicator ht, Set.inter_eq_right.mpr hst]

end GenericTraceClassIntegrals

/-! ### 1. Pure-State Projections, Decay Domains, and Bochner Integrability -/

section IntegrabilityAndDomains

/-- Trace-class rank-one projection
$|\Psi_{t_1\dots t_N}(t; \mathsf{t^v})\rangle\langle\Psi_{t_1\dots t_N}(t; \mathsf{t^v})|$
inside `OperatorIdeal.TraceClassEnd VortexFockSpace`. -/
def evolutionRankOne (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (f : SingleVortexHilbert) :
    OperatorIdeal.TraceClassEnd VortexFockSpace :=
  OperatorIdeal.traceClassRankOne
    (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f)

/-- Unfolding lemma for `evolutionRankOne`. -/
theorem evolutionRankOne_def (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (f : SingleVortexHilbert) :
    evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f =
      OperatorIdeal.traceClassRankOne
        (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) := by rfl

/-- Underlying continuous linear map of `evolutionRankOne`. -/
theorem toContinuousLinearMap_evolutionRankOne (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    (evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f).toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ
        (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) :=
  OperatorIdeal.toContinuousLinearMap_traceClassRankOne _ _

/-- Trace of `evolutionRankOne`: equals $\|\Psi_{t_1\dots t_N}\|^2$. -/
theorem traceClassTraceCLM_evolutionRankOne (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    TauCeti.traceClassTraceCLM ℂ VortexFockSpace (evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f) =
      ((‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f‖ ^ 2 : ℝ) : ℂ) :=
  traceClassTraceCLM_rankOne_self (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f)

/-- Positivity of `evolutionRankOne` in `OperatorIdeal.IsTraceClassPositive`. -/
theorem isTraceClassPositive_evolutionRankOne (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    OperatorIdeal.IsTraceClassPositive (evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f) :=
  OperatorIdeal.isTraceClassPositive_traceClassRankOne_self _

/-- Joint continuity of `ts ↦ evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f` on `Fin N → ℝ`. -/
theorem continuous_evolutionRankOne (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert) :
    Continuous (fun ts : Fin N → ℝ ↦ evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f) :=
  continuous_traceClassRankOne_self.comp (continuous_evolvedState μ₀ β₂ t₀ ℏ ε S N f)

/-- Hypercube integration domain $[0, t]^N \subset \mathbb{R}^N$ in Eq. (26). -/
def decayBox (t : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 t

/-- Membership characterization for `decayBox`. -/
@[simp] theorem mem_decayBox_iff (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    ts ∈ decayBox t N ↔ ∀ k : Fin N, ts k ∈ Set.Icc 0 t := by
  simp [decayBox, Pi.le_def, forall_and]

/-- Compactness of `decayBox t N`. -/
theorem isCompact_decayBox (t : ℝ) (N : ℕ) : IsCompact (decayBox t N) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Borel measurability of `decayBox t N`. -/
theorem measurableSet_decayBox (t : ℝ) (N : ℕ) : MeasurableSet (decayBox t N) :=
  (isCompact_decayBox t N).measurableSet

/-- Finite Lebesgue volume of `decayBox t N`. -/
theorem volume_decayBox_lt_top (t : ℝ) (N : ℕ) :
    (volume : Measure (Fin N → ℝ)) (decayBox t N) < ∞ :=
  (isCompact_decayBox t N).measure_lt_top

/-- Ordered decay simplex $\{ (t_1, \dots, t_N) \in \mathbb{R}^N : 0 < t_1 < \dots < t_N < t \}$
(Eq. (16)). -/
def decaySimplex (t : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {ts : Fin N → ℝ | IsOrderedDecaySchedule t N ts}

/-- Membership characterization for `decaySimplex`. -/
@[simp] theorem mem_decaySimplex_iff (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    ts ∈ decaySimplex t N ↔ IsOrderedDecaySchedule t N ts := Iff.rfl

/-- Inclusion of `decaySimplex t N` inside `decayBox t N`. -/
theorem decaySimplex_subset_decayBox (t : ℝ) (N : ℕ) : decaySimplex t N ⊆ decayBox t N := by
  intro ts hts
  rw [mem_decayBox_iff]
  exact fun k ↦ ⟨(hts.pos k).le, (hts.lt k).le⟩

/-- Openness of `decaySimplex t N` in `Fin N → ℝ`. -/
theorem isOpen_decaySimplex (t : ℝ) (N : ℕ) : IsOpen (decaySimplex t N) := by
  have h_eq : decaySimplex t N =
      (⋂ k : Fin N, (fun ts : Fin N → ℝ ↦ ts k) ⁻¹' Set.Ioo 0 t) ∩
      (⋂ p : {p : Fin N × Fin N // p.1 < p.2},
        {ts : Fin N → ℝ | ts p.1.1 < ts p.1.2}) := by
    ext ts
    simp only [mem_decaySimplex_iff, isOrderedDecaySchedule_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hlt ↦ h2 hlt⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hlt ↦ h2 _ _ hlt⟩⟩
  rw [h_eq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (continuous_apply k))
    (isOpen_iInter_of_finite fun p ↦ ?_)
  exact isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- Borel measurability of `decaySimplex t N`. -/
theorem measurableSet_decaySimplex (t : ℝ) (N : ℕ) : MeasurableSet (decaySimplex t N) :=
  (isOpen_decaySimplex t N).measurableSet

/-- Nonemptiness of `decaySimplex t N` for every `t > 0` and `N : ℕ`. -/
theorem nonempty_decaySimplex {t : ℝ} (ht : 0 < t) (N : ℕ) : (decaySimplex t N).Nonempty := by
  refine ⟨fun k : Fin N ↦ ((k.1 : ℝ) + 1) * t / ((N : ℝ) + 1),
    (isOrderedDecaySchedule_iff t N _).mpr ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · positivity
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have hk : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    nlinarith
  · intro i j hij
    dsimp only
    gcongr
    exact Nat.cast_lt.mpr hij

/-- Trace-class operator integrand
$w(\mathsf{t^v}; t_1, \dots, t_N) \, |\Psi_{t_1\dots t_N}(t; \mathsf{t^v})\rangle
\langle\Psi_{t_1\dots t_N}(t; \mathsf{t^v})|$ appearing in Eq. (26). -/
def weightedStateIntegrand (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert)
    (tv : ℝ) (ts : Fin N → ℝ) : OperatorIdeal.TraceClassEnd VortexFockSpace :=
  (scenarioDecayWeight tv N ts : ℂ) • evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f

/-- Unfolding lemma for `weightedStateIntegrand`. -/
theorem weightedStateIntegrand_def (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert)
    (tv : ℝ) (ts : Fin N → ℝ) :
    weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts =
      (scenarioDecayWeight tv N ts : ℂ) • evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f := by rfl

private lemma scenarioDecayWeight_nonneg_of_nonneg {tv : ℝ} (htv : 0 ≤ tv) (N : ℕ)
    (ts : Fin N → ℝ) : 0 ≤ scenarioDecayWeight tv N ts := by
  rcases eq_or_lt_of_le htv with rfl | hpos
  · cases N with
    | zero => rw [scenarioDecayWeight_zero]; exact zero_le_one
    | succ n => rw [scenarioDecayWeight_zero_tv]
  · exact scenarioDecayWeight_nonneg hpos N ts

private lemma norm_scenarioDecayWeight_le_one_of_nonneg {tv : ℝ} (htv : 0 ≤ tv) (N : ℕ)
    (ts : Fin N → ℝ) : ‖scenarioDecayWeight tv N ts‖ ≤ 1 := by
  rcases eq_or_lt_of_le htv with rfl | hpos
  · cases N with
    | zero => rw [scenarioDecayWeight_zero, norm_one]
    | succ n => rw [scenarioDecayWeight_zero_tv, norm_zero]; exact zero_le_one
  · rw [Real.norm_of_nonneg (scenarioDecayWeight_nonneg hpos N ts)]
    exact scenarioDecayWeight_le_one hpos N ts

/-- Positivity of `weightedStateIntegrand` whenever `0 ≤ tv`. -/
theorem isTraceClassPositive_weightedStateIntegrand (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert)
    {tv : ℝ} (htv : 0 ≤ tv) (ts : Fin N → ℝ) :
    OperatorIdeal.IsTraceClassPositive (weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts) :=
  isTraceClassPositive_ofReal_smul (isTraceClassPositive_evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f)
    (scenarioDecayWeight_nonneg_of_nonneg htv N ts)

/-- Bochner integrability of `ts ↦ weightedStateIntegrand ... tv ts` on `decayBox t N` for any
`0 ≤ tv`. -/
theorem integrableOn_weightedStateIntegrand_decayBox (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {tv : ℝ} (htv : 0 ≤ tv) (t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    IntegrableOn (fun ts : Fin N → ℝ ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts)
      (decayBox t N) volume :=
  integrableOn_ofReal_smul_rankOne (isCompact_decayBox t N)
    ((measurable_scenarioDecayWeight N).comp (measurable_const.prodMk measurable_id))
    (fun ts _ ↦ norm_scenarioDecayWeight_le_one_of_nonneg htv N ts)
    (continuous_evolvedState μ₀ β₂ t₀ ℏ ε S N f)

/-- Joint Bochner integrability of `(tv, ts) ↦ weightedStateIntegrand ... tv ts` on
`Set.Icc 0 Δt ×ˢ decayBox t N`. -/
theorem integrableOn_weightedStateIntegrand_prod (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    IntegrableOn (fun p : ℝ × (Fin N → ℝ) ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2)
      (Set.Icc 0 Δt ×ˢ decayBox t N) volume :=
  integrableOn_ofReal_smul_rankOne (isCompact_Icc.prod (isCompact_decayBox t N))
    (measurable_scenarioDecayWeight N)
    (fun p hp ↦ norm_scenarioDecayWeight_le_one_of_nonneg hp.1.1 N p.2)
    ((continuous_evolvedState μ₀ β₂ t₀ ℏ ε S N f).comp continuous_snd)

/-- Integrability of the inner box integral with respect to `tv` over `Set.Icc 0 Δt`. -/
theorem integrable_integral_decayBox_weightedStateIntegrand (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    Integrable (fun tv : ℝ ↦ ∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts)
      (volume.restrict (Set.Icc 0 Δt)) := by
  have hint : Integrable
      (fun p : ℝ × (Fin N → ℝ) ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2)
      ((volume.restrict (Set.Icc 0 Δt)).prod (volume.restrict (decayBox t N))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f
  exact hint.integral_prod_left

end IntegrabilityAndDomains

/-! ### 2. Turbulent Density Matrix, Simplex Equivalence, Positivity, and Trace -/

section TurbulentDensityMatrix

/-- Fixed-lifetime inner Bochner integral over `[0, t]^N`:
$\int_0^t \dots \int_0^t w(\mathsf{t^v}; t_1, \dots, t_N)
|\Psi_{t_1\dots t_N}\rangle\langle\Psi_{t_1\dots t_N}|\,dt_1\dots dt_N$. -/
def fixedLifetimeDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t tv : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) : OperatorIdeal.TraceClassEnd VortexFockSpace :=
  ∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts

/-- Unfolding lemma for `fixedLifetimeDensityMatrix`. -/
theorem fixedLifetimeDensityMatrix_def (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t tv : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f =
      ∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts := by rfl

private lemma volume_decayBox_inter_eq_t_zero (t : ℝ) (N : ℕ) :
    (volume : Measure (Fin N → ℝ))
      (decayBox t N ∩ {ts : Fin N → ℝ | ∃ k : Fin N, ts k = t}) = 0 := by
  have hsub : decayBox t N ∩ {ts : Fin N → ℝ | ∃ k : Fin N, ts k = t} ⊆
      ⋃ k : Fin N, Set.univ.pi fun j : Fin N ↦ if j = k then {t} else Set.Icc 0 t := by
    rintro ts ⟨hts_box, k, hk⟩
    refine Set.mem_iUnion.mpr ⟨k, fun j _ ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · simp [hjk, (mem_decayBox_iff t N ts).mp hts_box j]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma indicator_decaySimplex_ae_eq_on_decayBox {tv : ℝ} (htv : 0 < tv) (t : ℝ) (N : ℕ) :
    (decaySimplex t N).indicator (fun ts : Fin N → ℝ ↦ scenarioDecayWeight tv N ts) =ᵐ[
      volume.restrict (decayBox t N)]
      fun ts : Fin N → ℝ ↦ scenarioDecayWeight tv N ts := by
  classical
  have hmeas_eq : MeasurableSet {ts : Fin N → ℝ | ∃ k : Fin N, ts k = t} := by
    rw [show {ts : Fin N → ℝ | ∃ k : Fin N, ts k = t} = ⋃ k : Fin N, {ts | ts k = t} by ext; simp]
    exact MeasurableSet.iUnion fun k ↦
      (isClosed_eq (continuous_apply k) continuous_const).measurableSet
  have hnull : (volume.restrict (decayBox t N))
      {ts : Fin N → ℝ | ∃ k : Fin N, ts k = t} = 0 := by
    rw [Measure.restrict_apply hmeas_eq]
    simpa [Set.inter_comm] using volume_decayBox_inter_eq_t_zero t N
  have hnot : ∀ᵐ ts : Fin N → ℝ ∂volume.restrict (decayBox t N),
      ¬ ∃ k : Fin N, ts k = t := ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_mem (measurableSet_decayBox t N), hnot] with ts hbox hneq
  by_cases hs : ts ∈ decaySimplex t N
  · exact Set.indicator_of_mem hs _
  · rw [Set.indicator_of_notMem hs]
    have hlt : ∀ k : Fin N, ts k < t := fun k ↦
      lt_of_le_of_ne ((mem_decayBox_iff t N ts).mp hbox k).2 fun hk ↦ hneq ⟨k, hk⟩
    have hle : scenarioDecayWeight tv N ts ≤ 0 := by
      by_contra hgt
      exact hs ((isOrderedDecaySchedule_iff_scenarioDecayWeight_pos htv N ts hlt).mpr
        (lt_of_not_ge hgt))
    exact (le_antisymm hle (scenarioDecayWeight_nonneg htv N ts)).symm

/-- Equivalence between integration over the box $[0, t]^N$ and the ordered simplex
$0 < t_1 < \dots < t_N < t$ for `fixedLifetimeDensityMatrix` whenever $\mathsf{t^v} > 0$:
the Heaviside factors restrict the support to Eq. (16). -/
theorem fixedLifetimeDensityMatrix_eq_integral_decaySimplex (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) {tv : ℝ} (htv : 0 < tv)
    (N : ℕ) (f : SingleVortexHilbert) :
    fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f =
      ∫ ts in decaySimplex t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts := by
  have hae : (decaySimplex t N).indicator
      (fun ts ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts) =ᵐ[
      volume.restrict (decayBox t N)]
      fun ts ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts := by
    classical
    filter_upwards [indicator_decaySimplex_ae_eq_on_decayBox htv t N] with ts hts
    by_cases hs : ts ∈ decaySimplex t N
    · exact Set.indicator_of_mem hs _
    · have hw : scenarioDecayWeight tv N ts = 0 :=
        hts.symm.trans (Set.indicator_of_notMem hs (fun ts ↦ scenarioDecayWeight tv N ts))
      exact (Set.indicator_of_notMem hs _).trans
        ((weightedStateIntegrand_def μ₀ β₂ t₀ ℏ ε S N f tv ts).trans
          (ofReal_smul_eq_zero_of_eq_zero hw _)).symm
  have h1 : (∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts) =
      ∫ ts in decayBox t N, (decaySimplex t N).indicator
        (fun ts ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts) ts :=
    MeasureTheory.integral_congr_ae hae.symm
  have h2 := setIntegral_indicator_subset_generic (measurableSet_decaySimplex t N)
    (decaySimplex_subset_decayBox t N) (μ := volume)
    (fun ts ↦ weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts)
  exact (fixedLifetimeDensityMatrix_def μ₀ β₂ t₀ ℏ ε S t tv N f).trans (h1.trans h2)

/-- Turbulent density matrix $\hat{\rho}(t) \in \mathrm{TraceClassEnd}(\mathfrak{H})$
(Eq. (26)):
$\frac{1}{(\Delta\mathsf{t})^{N+1}} \int_0^{\Delta\mathsf{t}} d\mathsf{t^v}
\int_0^t \dots \int_0^t dt_1\dots dt_N \, w(\mathsf{t^v}; t_1,\dots,t_N)
|\Psi_{t_1\dots t_N}\rangle\langle\Psi_{t_1\dots t_N}|$. -/
def turbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) : OperatorIdeal.TraceClassEnd VortexFockSpace :=
  (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
    ∫ tv in Set.Icc 0 Δt, ∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts

/-- Unfolding lemma for `turbulentDensityMatrix`. -/
theorem turbulentDensityMatrix_def (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
        ∫ tv in Set.Icc 0 Δt,
          ∫ ts in decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts := by rfl

/-- Expression of `turbulentDensityMatrix` as the lifetime integral of
`fixedLifetimeDensityMatrix`. -/
theorem turbulentDensityMatrix_eq_integral_fixedLifetimeDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
        ∫ tv in Set.Icc 0 Δt, fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f :=
  (turbulentDensityMatrix_def μ₀ β₂ t₀ ℏ ε S Δt t N f).trans
    (congrArg _ (congrArg _ (funext fun tv ↦
      (fixedLifetimeDensityMatrix_def μ₀ β₂ t₀ ℏ ε S t tv N f).symm)))

private lemma setIntegral_prod_volume {α β E : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {t : Set β} {g : α × β → E}
    (hg : IntegrableOn g (s ×ˢ t) volume) :
    ∫ a in s, ∫ b in t, g (a, b) = ∫ p in s ×ˢ t, g p := by
  have hg' : IntegrableOn g (s ×ˢ t) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod g hg').symm

/-- Fubini equivalence expressing `turbulentDensityMatrix` as a single Bochner integral over
`Set.Icc 0 Δt ×ˢ decayBox t N`. -/
theorem turbulentDensityMatrix_eq_setIntegral_prod (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
        ∫ p in Set.Icc 0 Δt ×ˢ decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2 := by
  have hprod := setIntegral_prod_volume
    (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
  exact (turbulentDensityMatrix_def μ₀ β₂ t₀ ℏ ε S Δt t N f).trans (congrArg _ hprod)

/-- Interval-integral form of `turbulentDensityMatrix` for `0 ≤ Δt`. -/
theorem turbulentDensityMatrix_eq_intervalIntegral (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {Δt : ℝ} (hΔ : 0 ≤ Δt) (t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
        ∫ tv in (0 : ℝ)..Δt, fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f := by
  have hint := (intervalIntegral.integral_of_le hΔ (μ := volume)
    (f := fun tv ↦ fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f)).trans
    (setIntegral_congr_set Ioc_ae_eq_Icc)
  exact (turbulentDensityMatrix_eq_integral_fixedLifetimeDensityMatrix
    μ₀ β₂ t₀ ℏ ε S Δt t N f).trans (congrArg _ hint.symm)

/-- Ordered-simplex equivalence for `turbulentDensityMatrix`: the outer and inner integrals over
`[0, Δt] × [0, t]^N` equal the integral over `[0, Δt] × decaySimplex t N`. -/
theorem turbulentDensityMatrix_eq_integral_decaySimplex (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
        ∫ tv in Set.Icc 0 Δt,
          ∫ ts in decaySimplex t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts := by
  have hdiff : Set.Ioc (0 : ℝ) Δt =ᵐ[volume] Set.Icc (0 : ℝ) Δt := Ioc_ae_eq_Icc
  have h1 := (setIntegral_congr_set hdiff (μ := volume)
    (f := fun tv ↦ fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f)).symm
  have h2 := setIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ)) (b := Δt)) (μ := volume)
    fun (tv : ℝ) (htv : tv ∈ Set.Ioc 0 Δt) ↦
      fixedLifetimeDensityMatrix_eq_integral_decaySimplex μ₀ β₂ t₀ ℏ ε S t htv.1 N f
  have h3 := setIntegral_congr_set hdiff (μ := volume)
    (f := fun tv ↦ ∫ ts in decaySimplex t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts)
  exact (turbulentDensityMatrix_eq_integral_fixedLifetimeDensityMatrix
    μ₀ β₂ t₀ ℏ ε S Δt t N f).trans (congrArg _ (h1.trans (h2.trans h3)))

/-- Operator positivity of `fixedLifetimeDensityMatrix` whenever `0 ≤ tv`. -/
theorem isTraceClassPositive_fixedLifetimeDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) {tv : ℝ} (htv : 0 ≤ tv) (N : ℕ)
    (f : SingleVortexHilbert) :
    OperatorIdeal.IsTraceClassPositive (fixedLifetimeDensityMatrix μ₀ β₂ t₀ ℏ ε S t tv N f) := by
  rw [fixedLifetimeDensityMatrix_def]
  exact isTraceClassPositive_setIntegral_generic (measurableSet_decayBox t N)
    (integrableOn_weightedStateIntegrand_decayBox μ₀ β₂ t₀ ℏ ε S htv t N f)
    fun ts _ ↦ isTraceClassPositive_weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f htv ts

/-- Operator positivity of `turbulentDensityMatrix` whenever `0 ≤ Δt`. -/
theorem isTraceClassPositive_turbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {Δt : ℝ} (hΔ : 0 ≤ Δt) (t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    OperatorIdeal.IsTraceClassPositive (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f) := by
  have hpos_int : OperatorIdeal.IsTraceClassPositive
      (∫ p in Set.Icc 0 Δt ×ˢ decayBox t N, weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2) :=
    isTraceClassPositive_setIntegral_generic (measurableSet_Icc.prod (measurableSet_decayBox t N))
      (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
      fun p hp ↦ isTraceClassPositive_weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f hp.1.1 p.2
  have hsm := isTraceClassPositive_ofReal_smul hpos_int (inv_nonneg.mpr (pow_nonneg hΔ (N + 1)))
  exact Eq.mp
    (congrArg OperatorIdeal.IsTraceClassPositive
      (turbulentDensityMatrix_eq_setIntegral_prod μ₀ β₂ t₀ ℏ ε S Δt t N f).symm)
    hsm

/-- Self-adjointness of `turbulentDensityMatrix` whenever `0 ≤ Δt`:
$\hat{\rho}(t)^* = \hat{\rho}(t)$. -/
theorem adjoint_turbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {Δt : ℝ} (hΔ : 0 ≤ Δt) (t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    OperatorIdeal.traceClassAdjointLIE (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f) =
      turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f :=
  (isTraceClassPositive_turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S hΔ t N f).adjoint_eq

/-- Trace of a pointwise weighted pure-state integrand `weightedStateIntegrand`. -/
theorem traceClassTraceCLM_weightedStateIntegrand (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert)
    (tv : ℝ) (ts : Fin N → ℝ) :
    TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f tv ts) =
      ((scenarioDecayWeight tv N ts * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f‖ ^ 2 : ℝ) : ℂ) := by
  exact (congrArg (TauCeti.traceClassTraceCLM ℂ VortexFockSpace)
    ((weightedStateIntegrand_def μ₀ β₂ t₀ ℏ ε S N f tv ts).trans
      (congrArg ((scenarioDecayWeight tv N ts : ℂ) • ·)
        (evolutionRankOne_def μ₀ β₂ t₀ ℏ ε S N ts f)))).trans
    (traceClassTraceCLM_ofReal_smul_rankOne_self
      (scenarioDecayWeight tv N ts) (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f))

/-- Exact trace integral formula for `turbulentDensityMatrix`:
$\mathrm{Tr}(\hat{\rho}(t)) = \frac{1}{(\Delta\mathsf{t})^{N+1}}
\int_0^{\Delta\mathsf{t}} d\mathsf{t^v}
\int_{[0,t]^N} w(\mathsf{t^v}; t_1,\dots,t_N) \|\Psi_{t_1\dots t_N}\|^2\,dt$. -/
theorem traceClassTraceCLM_turbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f) =
      (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) *
        ∫ p in Set.Icc 0 Δt ×ˢ decayBox t N,
          ((scenarioDecayWeight p.1 N p.2 *
            ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := congrArg (TauCeti.traceClassTraceCLM ℂ VortexFockSpace)
    (turbulentDensityMatrix_eq_setIntegral_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
  have h2 := traceClassTraceCLM_ofReal_smul_setIntegral ((Δt ^ (N + 1))⁻¹)
    (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
  have h3 := congrArg (fun z : ℂ ↦ (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) * z)
    (setIntegral_congr_fun
      (measurableSet_Icc.prod (measurableSet_decayBox t N))
      (μ := volume) (s := Set.Icc 0 Δt ×ˢ decayBox t N)
      fun (p : ℝ × (Fin N → ℝ)) _ ↦
        traceClassTraceCLM_weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2)
  exact h1.trans (h2.trans h3)

/-- Real trace integral formula for `turbulentDensityMatrix`. -/
theorem re_traceClassTraceCLM_turbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    (TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f)).re =
      (Δt ^ (N + 1))⁻¹ *
        ∫ p in Set.Icc 0 Δt ×ˢ decayBox t N,
          scenarioDecayWeight p.1 N p.2 * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2 := by
  have htr := congrArg Complex.re
    (traceClassTraceCLM_turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f)
  have hint_c : IntegrableOn
      (fun p : ℝ × (Fin N → ℝ) ↦
        ((scenarioDecayWeight p.1 N p.2 * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2 : ℝ) : ℂ))
      (Set.Icc 0 Δt ×ˢ decayBox t N) volume := by
    have hL := (TauCeti.traceClassTraceCLM ℂ VortexFockSpace).integrable_comp
      (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
    exact hL.congr (ae_of_all _ fun p ↦
      traceClassTraceCLM_weightedStateIntegrand μ₀ β₂ t₀ ℏ ε S N f p.1 p.2)
  have hre : (((((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) *
      ∫ p in Set.Icc 0 Δt ×ˢ decayBox t N,
        ((scenarioDecayWeight p.1 N p.2 * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2 : ℝ) : ℂ)).re) =
      (Δt ^ (N + 1))⁻¹ * ∫ p in Set.Icc 0 Δt ×ˢ decayBox t N,
        scenarioDecayWeight p.1 N p.2 * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  exact htr.trans hre

/-- Exact invariance of the $1$-vortex sector component of `evolvedState`: because the $0$-vortex
sector vanishes identically, `evolvedState ... N ts f 1 = symPow 1 f` for every `N` and `ts`. -/
theorem evolvedState_apply_one_eq (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S N ts f 1 = symPow 1 f := by
  induction N with
  | zero =>
    rw [evolvedState_zero, initialVortexState_def, sectorIncl_apply_same]
  | succ N ih =>
    have hrec := evolvedState_succ_apply_succ μ₀ β₂ t₀ ℏ ε S N 0 ts f
    dsimp only at hrec
    have h0 : evolvedState μ₀ β₂ t₀ ℏ ε S N
        (fun k : Fin N ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩) f 0 = 0 :=
      evolvedState_support μ₀ β₂ t₀ ℏ ε S N _ f (Or.inl rfl)
    have h1 := ih (fun k : Fin N ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)
    exact hrec.trans (by rw [h0, h1, map_zero, smul_zero, sub_zero])

/-- Universal norm lower bound $\|f\| \le \|\Psi_{t_1\dots t_N}(t; \mathsf{t^v})\|$ on
`VortexFockSpace`. -/
theorem norm_le_norm_evolvedState (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    ‖f‖ ≤ ‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f‖ := by
  calc
    ‖f‖ = ‖symPow 1 f‖ := by rw [SymmetricFock.norm_symPow, pow_one]
    _ = ‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f 1‖ := by rw [evolvedState_apply_one_eq]
    _ ≤ ‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f‖ := lp.norm_apply_le_norm (by norm_num) _ 1

/-- Strict trace positivity of `turbulentDensityMatrix` (hence $\hat{\rho}(t) \neq 0$) whenever
$\Delta\mathsf{t} > 0$, $t > 0$, and $f \neq 0$. -/
theorem traceClassTraceCLM_turbulentDensityMatrix_pos (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {Δt t : ℝ} (hΔ : 0 < Δt) (ht : 0 < t)
    (N : ℕ) {f : SingleVortexHilbert} (hf : f ≠ 0) :
    0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f)).re := by
  rw [re_traceClassTraceCLM_turbulentDensityMatrix]
  refine mul_pos (inv_pos.mpr (pow_pos hΔ (N + 1))) ?_
  let g : ℝ × (Fin N → ℝ) → ℝ := fun p ↦
    scenarioDecayWeight p.1 N p.2 * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc 0 Δt ×ˢ decayBox t N)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (measurableSet_decayBox t N))]
      with p hp
    exact mul_nonneg (scenarioDecayWeight_nonneg_of_nonneg hp.1.1 N p.2) (sq_nonneg _)
  have hg_int : IntegrableOn g (Set.Icc 0 Δt ×ˢ decayBox t N) volume := by
    have hcomp : IsCompact (Set.Icc 0 Δt ×ˢ decayBox t N) :=
      isCompact_Icc.prod (isCompact_decayBox t N)
    have : IsFiniteMeasure (volume.restrict (Set.Icc 0 Δt ×ˢ decayBox t N)) :=
      isFiniteMeasure_restrict.mpr hcomp.measure_lt_top.ne
    have h1 : AEStronglyMeasurable (fun p : ℝ × (Fin N → ℝ) ↦ scenarioDecayWeight p.1 N p.2)
        (volume.restrict (Set.Icc 0 Δt ×ˢ decayBox t N)) :=
      (measurable_scenarioDecayWeight N).aemeasurable.aestronglyMeasurable
    have h2 : Continuous (fun p : ℝ × (Fin N → ℝ) ↦
        ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2) :=
      ((continuous_evolvedState μ₀ β₂ t₀ ℏ ε S N f).comp continuous_snd).norm.pow 2
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn h2.continuousOn
    refine MeasureTheory.Integrable.of_bound (h1.mul h2.aestronglyMeasurable) (max C 0) ?_
    filter_upwards [ae_restrict_mem hcomp.measurableSet] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖)]
    calc
      |scenarioDecayWeight p.1 N p.2| * ‖evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f‖ ^ 2
        ≤ 1 * C := mul_le_mul (norm_scenarioDecayWeight_le_one_of_nonneg hp.1.1 N p.2)
            ((Real.norm_of_nonneg (sq_nonneg _)).symm.trans_le (hC p hp))
            (sq_nonneg _) zero_le_one
      _ = C := one_mul C
      _ ≤ max C 0 := le_max_left C 0
  rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
  let U : Set (ℝ × (Fin N → ℝ)) := Set.Ioo 0 Δt ×ˢ decaySimplex t N
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_decaySimplex t N)
  have hU_ne : U.Nonempty := (Set.nonempty_Ioo.mpr hΔ).prod (nonempty_decaySimplex ht N)
  have hU_sub : U ⊆ Function.support g ∩ (Set.Icc 0 Δt ×ˢ decayBox t N) := by
    rintro ⟨tv, ts⟩ ⟨htv, hts⟩
    refine ⟨?_, Set.Ioo_subset_Icc_self htv, decaySimplex_subset_decayBox t N hts⟩
    have hw : 0 < scenarioDecayWeight tv N ts :=
      (isOrderedDecaySchedule_iff_scenarioDecayWeight_pos htv.1 N ts fun k ↦ hts.lt k).mp hts
    have hf_pos : 0 < ‖evolvedState μ₀ β₂ t₀ ℏ ε S N ts f‖ ^ 2 :=
      pow_pos (lt_of_lt_of_le (norm_pos_iff.mpr hf)
        (norm_le_norm_evolvedState μ₀ β₂ t₀ ℏ ε S N ts f)) 2
    exact (mul_pos hw hf_pos).ne'
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)

/-- Trace-normalized density operator $\hat{\rho}(t) / \mathrm{Tr}\,\hat{\rho}(t)$ belonging to
`OperatorIdeal.IsDensityState`. -/
def normalizedTurbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) : OperatorIdeal.TraceClassEnd VortexFockSpace :=
  let ρ := turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f
  (((TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re)⁻¹ : ℂ) • ρ

/-- Under $\Delta\mathsf{t} > 0$, $t > 0$, and $f \neq 0$, `normalizedTurbulentDensityMatrix` is a
unit-trace positive density state (`OperatorIdeal.IsDensityState`). -/
theorem isDensityState_normalizedTurbulentDensityMatrix (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {Δt t : ℝ} (hΔ : 0 < Δt) (ht : 0 < t)
    (N : ℕ) {f : SingleVortexHilbert} (hf : f ≠ 0) :
    OperatorIdeal.IsDensityState (normalizedTurbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f) :=
  isDensityState_inv_trace_smul_generic
    (isTraceClassPositive_turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S hΔ.le t N f)
    (traceClassTraceCLM_turbulentDensityMatrix_pos μ₀ β₂ t₀ ℏ ε S hΔ ht N hf)

/-- Annihilation of orthogonal sectors by `turbulentDensityMatrix`: for any $k = 0$ or
$k > N + 1$ and $\varphi \in \boldsymbol{H}_k$,
$\hat{\rho}(t)(\mathrm{sectorIncl}\,k\,\varphi) = 0$. -/
theorem turbulentDensityMatrix_toCLM_vanishes_off_support (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) {k : ℕ} (hk : k = 0 ∨ N + 1 < k) (φ : VortexSector k) :
    (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f).toContinuousLinearMap
      (sectorIncl k φ) = 0 := by
  have heq := congrArg (fun ρ ↦ ρ.toContinuousLinearMap (sectorIncl k φ))
    (turbulentDensityMatrix_eq_setIntegral_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
  refine heq.trans (toCLM_apply_ofReal_smul_setIntegral_eq_zero ((Δt ^ (N + 1))⁻¹)
    (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f) (sectorIncl k φ)
    fun p ↦ ?_)
  refine toCLM_apply_ofReal_smul_rankOne_eq_zero (scenarioDecayWeight p.1 N p.2)
    (evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f) (sectorIncl k φ) ?_
  rw [SymmetricFock.inner_sectorIncl_right,
    evolvedState_support μ₀ β₂ t₀ ℏ ε S N p.2 f hk, inner_zero_left]

/-- Range localization of `turbulentDensityMatrix` inside
$\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$: for every $\Phi \in \mathfrak{H}$ and every
$k = 0$ or $k > N + 1$, $(\hat{\rho}(t)\Phi)_k = 0$. -/
theorem turbulentDensityMatrix_toCLM_apply_sector_eq_zero (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) (Φ : VortexFockSpace) {k : ℕ} (hk : k = 0 ∨ N + 1 < k) :
    (turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S Δt t N f).toContinuousLinearMap Φ k = 0 := by
  let P : VortexFockSpace →L[ℂ] VortexSector k := lp.evalCLM ℂ (fun n ↦ VortexSector n) 2 k
  have heq := congrArg (fun ρ ↦ P (ρ.toContinuousLinearMap Φ))
    (turbulentDensityMatrix_eq_setIntegral_prod μ₀ β₂ t₀ ℏ ε S Δt t N f)
  refine heq.trans (linearMap_toCLM_apply_ofReal_smul_setIntegral_eq_zero ((Δt ^ (N + 1))⁻¹)
    (integrableOn_weightedStateIntegrand_prod μ₀ β₂ t₀ ℏ ε S Δt t N f) Φ P fun p ↦ ?_)
  exact linearMap_toCLM_apply_ofReal_smul_rankOne_eq_zero P (scenarioDecayWeight p.1 N p.2)
    (evolvedState μ₀ β₂ t₀ ℏ ε S N p.2 f) Φ
    (evolvedState_support μ₀ β₂ t₀ ℏ ε S N p.2 f hk)

end TurbulentDensityMatrix

/-! ### 3. Heisenberg Cutoff $\Delta\mathsf{t}$, Zero-Index Refutation, and Witness -/

section CanonicalCutoffAndWitness

/-- Canonical Heisenberg lifetime cutoff $\Delta\mathsf{t}$ (Eq. (33)):
equals $\mathsf{t^v}_{\max} = \frac{32\pi t_0}{\beta_1 e}$ when
$\delta t = \hbar / \delta\mathcal{E}_f < \mathsf{t^v}_{\max}$, and $\delta t$ otherwise. -/
def heisenbergLifetimeCutoff (μ₀ β₂ β₁ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) : ℝ :=
  lifetimeUpperCutoff (maxVortexLifetime β₁ t₀) ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f)

/-- Unfolding lemma for `heisenbergLifetimeCutoff`. -/
theorem heisenbergLifetimeCutoff_def (μ₀ β₂ β₁ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f =
      lifetimeUpperCutoff (maxVortexLifetime β₁ t₀) ℏ
        (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f) := by rfl

/-- Evaluation of `heisenbergLifetimeCutoff` when $\delta t < \mathsf{t^v}_{\max}$. -/
theorem heisenbergLifetimeCutoff_of_lt {μ₀ β₂ β₁ t₀ ℏ : ℝ}
    {f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain}
    (h : heisenbergTimeUncertainty ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f) <
      maxVortexLifetime β₁ t₀) :
    heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f = maxVortexLifetime β₁ t₀ := by
  rw [heisenbergLifetimeCutoff_def]
  rw [heisenbergTimeUncertainty_def] at h
  exact lifetimeUpperCutoff_of_lt h

/-- Evaluation of `heisenbergLifetimeCutoff` when $\mathsf{t^v}_{\max} \le \delta t$. -/
theorem heisenbergLifetimeCutoff_of_le {μ₀ β₂ β₁ t₀ ℏ : ℝ}
    {f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain}
    (h : maxVortexLifetime β₁ t₀ ≤
      heisenbergTimeUncertainty ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f)) :
    heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f =
      heisenbergTimeUncertainty ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f) := by
  rw [heisenbergLifetimeCutoff_def, heisenbergTimeUncertainty_def]
  rw [heisenbergTimeUncertainty_def] at h
  exact lifetimeUpperCutoff_of_le h

/-- Maximum representation $\Delta\mathsf{t} = \max(\mathsf{t^v}_{\max}, \delta t)$. -/
theorem heisenbergLifetimeCutoff_eq_max (μ₀ β₂ β₁ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f =
      max (maxVortexLifetime β₁ t₀)
        (heisenbergTimeUncertainty ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f)) := by
  rw [heisenbergLifetimeCutoff_def, lifetimeUpperCutoff_eq_max, heisenbergTimeUncertainty_def]

/-- Strict positivity $\Delta\mathsf{t} > 0$ for $\beta_1 > 0$, $t_0 > 0$, $\mu_0 > 0$, $\hbar > 0$,
and any normalized domain vector $f \in \mathcal{D}(\hat{H}_1)$ (both branches of $\max$ are
strictly positive). -/
theorem heisenbergLifetimeCutoff_pos {μ₀ β₂ β₁ t₀ ℏ : ℝ} (hβ : 0 < β₁) (ht₀ : 0 < t₀)
    (hℏ : 0 < ℏ) (hμ : 0 < μ₀) (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf : ‖(f : SingleVortexHilbert)‖ = 1) :
    0 < heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f := by
  have h1 := maxVortexLifetime_pos hβ ht₀
  have _ := heisenbergTimeUncertainty_pos hℏ hμ f hf
  rw [heisenbergLifetimeCutoff_eq_max]
  exact lt_max_iff.mpr (Or.inl h1)

/-- Canonical turbulent density matrix (Eq. (26)) with lifetime
cutoff $\Delta\mathsf{t} = \mathrm{heisenbergLifetimeCutoff}$. -/
def canonicalTurbulentDensityMatrix (μ₀ β₂ β₁ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) (N : ℕ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    OperatorIdeal.TraceClassEnd VortexFockSpace :=
  turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S (heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f) t N
    (f : SingleVortexHilbert)

/-- Unfolding lemma for `canonicalTurbulentDensityMatrix`. -/
theorem canonicalTurbulentDensityMatrix_def (μ₀ β₂ β₁ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) (N : ℕ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    canonicalTurbulentDensityMatrix μ₀ β₂ β₁ t₀ ℏ ε S t N f =
      turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S (heisenbergLifetimeCutoff μ₀ β₂ β₁ t₀ ℏ f) t N
        (f : SingleVortexHilbert) := by rfl

/-- Positivity of `canonicalTurbulentDensityMatrix` under physical parameters. -/
theorem isTraceClassPositive_canonicalTurbulentDensityMatrix {μ₀ β₂ β₁ t₀ ℏ : ℝ}
    (hβ : 0 < β₁) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hμ : 0 < μ₀) (ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) (N : ℕ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) (hf : ‖(f : SingleVortexHilbert)‖ = 1) :
    OperatorIdeal.IsTraceClassPositive (canonicalTurbulentDensityMatrix μ₀ β₂ β₁ t₀ ℏ ε S t N f) :=
  isTraceClassPositive_turbulentDensityMatrix μ₀ β₂ t₀ ℏ ε S
    (heisenbergLifetimeCutoff_pos hβ ht₀ hℏ hμ f hf).le t N (f : SingleVortexHilbert)

/-- Self-adjointness of `canonicalTurbulentDensityMatrix`. -/
theorem adjoint_canonicalTurbulentDensityMatrix {μ₀ β₂ β₁ t₀ ℏ : ℝ}
    (hβ : 0 < β₁) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hμ : 0 < μ₀) (ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t : ℝ) (N : ℕ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) (hf : ‖(f : SingleVortexHilbert)‖ = 1) :
    OperatorIdeal.traceClassAdjointLIE (canonicalTurbulentDensityMatrix μ₀ β₂ β₁ t₀ ℏ ε S t N f) =
      canonicalTurbulentDensityMatrix μ₀ β₂ β₁ t₀ ℏ ε S t N f :=
  (isTraceClassPositive_canonicalTurbulentDensityMatrix hβ ht₀ hℏ hμ ε S t N f hf).adjoint_eq

/-- Strict trace positivity of `canonicalTurbulentDensityMatrix` for $t > 0$. -/
theorem traceClassTraceCLM_canonicalTurbulentDensityMatrix_pos {μ₀ β₂ β₁ t₀ ℏ : ℝ}
    (hβ : 0 < β₁) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hμ : 0 < μ₀) (ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {t : ℝ} (ht : 0 < t) (N : ℕ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) (hf : ‖(f : SingleVortexHilbert)‖ = 1) :
    0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (canonicalTurbulentDensityMatrix μ₀ β₂ β₁ t₀ ℏ ε S t N f)).re :=
  traceClassTraceCLM_turbulentDensityMatrix_pos μ₀ β₂ t₀ ℏ ε S
    (heisenbergLifetimeCutoff_pos hβ ht₀ hℏ hμ f hf) ht N fun h0 ↦ by
      rw [h0, norm_zero] at hf; norm_num at hf

/-- Zero-index disproof corollary for Eq. (26): inserting the literal $k = 0$ product
$\prod_{k=0}^N w_k(\mathsf{t^v}; t_{k-1}, t_k)$ from Eq. (30) into Eq. (26)
causes the trace-class density matrix integral to vanish identically for every $N, t,
\Delta\mathsf{t}, f$. -/
theorem zeroIndex_densityMatrix_eq_zero (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (Δt t : ℝ) (N : ℕ)
    (f : SingleVortexHilbert) :
    (((Δt ^ (N + 1))⁻¹ : ℝ) : ℂ) •
      ∫ tv in Set.Icc 0 Δt, ∫ ts in decayBox t N,
        ((∏ k : Fin (N + 1),
          stepDecayWeight tv k.1
            (if h1 : k.1 ≤ 1 then 0 else
              ts ⟨k.1 - 2, Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge h1)
                (Nat.add_comm N 2 ▸ Nat.lt_succ_of_lt k.isLt)⟩)
            (if h0 : k.1 = 0 then 0 else
              ts ⟨k.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.one_le_iff_ne_zero.2 h0)
                (Nat.add_comm N 1 ▸ k.isLt)⟩) : ℝ) : ℂ) •
          evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f = 0 := by
  have hzero (tv : ℝ) (ts : Fin N → ℝ) :
      ((∏ k : Fin (N + 1),
        stepDecayWeight tv k.1
          (if h1 : k.1 ≤ 1 then 0 else
            ts ⟨k.1 - 2, Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge h1)
              (Nat.add_comm N 2 ▸ Nat.lt_succ_of_lt k.isLt)⟩)
          (if h0 : k.1 = 0 then 0 else
            ts ⟨k.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.one_le_iff_ne_zero.2 h0)
              (Nat.add_comm N 1 ▸ k.isLt)⟩) : ℝ) : ℂ) •
        evolutionRankOne μ₀ β₂ t₀ ℏ ε S N ts f = 0 :=
    ofReal_smul_eq_zero_of_eq_zero (zeroIndex_product_eq_zero tv N ts) _
  simp only [hzero, integral_zero, smul_zero]

private lemma momentumBallWavepacket_zero_one_mem_momentumSqOp_domain :
    momentumBallWavepacket 0 1 ∈ momentumSqOp.domain := by
  rw [momentumSqOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  have hasm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((‖p‖ ^ 2 : ℝ) : ℂ) * (momentumBallWavepacket 0 1 : EuclideanSpace ℝ (Fin 3) → ℂ) p)
      volume :=
    ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.aestronglyMeasurable).mul
      (MeasureTheory.Lp.aestronglyMeasurable _)
  refine (MeasureTheory.Lp.memLp (momentumBallWavepacket 0 1)).norm.mono' hasm ?_
  have hp_ae : (momentumBallWavepacket 0 1 : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun _ ↦ (1 : ℂ)) := by
    rw [momentumBallWavepacket_def]
    exact MeasureTheory.indicatorConstLp_coeFn
  filter_upwards [hp_ae] with p hp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖p‖)]
  change ‖p‖ ^ 2 * ‖(momentumBallWavepacket 0 1 : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ ≤ _
  rw [hp]
  by_cases hmem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  · rw [Set.indicator_of_mem hmem, norm_one, mul_one]
    have hlt : ‖p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    nlinarith [norm_nonneg p]
  · simp [Set.indicator_of_notMem hmem]

private lemma canonicalTurbulentDensityMatrix_witness_props
    (f₀ : (singleVortexHamiltonian 1 1 1 1).domain)
    (hf₀_norm : ‖(f₀ : SingleVortexHilbert)‖ = 1)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) :
    let ρ := canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f₀
    OperatorIdeal.IsTraceClassPositive ρ ∧
    OperatorIdeal.traceClassAdjointLIE ρ = ρ ∧
    0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re ∧
    ρ ≠ 0 ∧
    OperatorIdeal.IsDensityState
      ((((TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re)⁻¹ : ℂ) • ρ) := by
  dsimp only
  have hpos := isTraceClassPositive_canonicalTurbulentDensityMatrix
    one_pos one_pos one_pos one_pos 1 S 1 1 f₀ hf₀_norm
  have hadj := adjoint_canonicalTurbulentDensityMatrix
    one_pos one_pos one_pos one_pos 1 S 1 1 f₀ hf₀_norm
  have htr := traceClassTraceCLM_canonicalTurbulentDensityMatrix_pos
    one_pos one_pos one_pos one_pos 1 S one_pos 1 f₀ hf₀_norm
  have hne : canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f₀ ≠ 0 := by
    intro h0
    have htr0 : (TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f₀)).re = 0 :=
      (congrArg (fun ρ ↦ (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re) h0).trans
        (by rw [map_zero, Complex.zero_re])
    exact absurd htr0 htr.ne'
  have hdens : OperatorIdeal.IsDensityState
      ((((TauCeti.traceClassTraceCLM ℂ VortexFockSpace
        (canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f₀)).re)⁻¹ : ℂ) •
        canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f₀) :=
    isDensityState_inv_trace_smul_generic hpos htr
  exact ⟨hpos, hadj, htr, hne, hdens⟩

/-- Non-degenerate intended-domain witness for `canonicalTurbulentDensityMatrix` using the
$L^2$ momentum-ball state $u_0 \in \mathcal{D}(\hat{H}_1)$ (`‖u₀‖ = 1`) and the nonzero energy-shell
splitting operator `canonicalShellSplitting`: yields a strictly positive-trace, self-adjoint,
nonzero trace-class operator whose normalization is a `OperatorIdeal.IsDensityState`. -/
theorem canonicalTurbulentDensityMatrix_nondegenerate_witness :
    ∃ (f : (singleVortexHamiltonian 1 1 1 1).domain)
      (S : SingleVortexHilbert →L[ℂ] VortexSector 2),
      ‖(f : SingleVortexHilbert)‖ = 1 ∧
      S ≠ 0 ∧
      let ρ := canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f
      OperatorIdeal.IsTraceClassPositive ρ ∧
      OperatorIdeal.traceClassAdjointLIE ρ = ρ ∧
      0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re ∧
      ρ ≠ 0 ∧
      OperatorIdeal.IsDensityState
        ((((TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re)⁻¹ : ℂ) • ρ) := by
  let u := singleVortexKet (momentumBallWavepacket 0 1) (oscKet 0)
  have hu_dom : u ∈ (singleVortexHamiltonian 1 1 1 1).domain :=
    singleVortexKet_oscKet_mem_domain 1 1 1 1 0
      momentumBallWavepacket_zero_one_mem_momentumSqOp_domain
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : SingleVortexHilbert ↦ ‖x‖) h0
    rw [norm_zero, norm_singleVortexKet, norm_oscKet, mul_one, momentumBallWavepacket_def,
      MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul] at h1
    have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hsq := Real.rpow_pos_of_pos hpos (1 / (2 : ℝ≥0∞).toReal)
    linarith
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let f₀ : (singleVortexHamiltonian 1 1 1 1).domain :=
    ((‖u‖⁻¹ : ℝ) : ℂ) • ⟨u, hu_dom⟩
  have hf₀_norm : ‖(f₀ : SingleVortexHilbert)‖ = 1 := by
    change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm_pos.le)]
    exact inv_mul_cancel₀ hu_norm_pos.ne'
  let S := canonicalShellSplitting 1 1 1 1
  have hS_ne : S ≠ 0 := canonicalShellSplitting_ne_zero one_pos one_pos one_pos one_pos
  exact ⟨f₀, S, hf₀_norm, hS_ne,
    canonicalTurbulentDensityMatrix_witness_props f₀ hf₀_norm S⟩

end CanonicalCutoffAndWitness

end Papers.arxiv_2303_05908

end
