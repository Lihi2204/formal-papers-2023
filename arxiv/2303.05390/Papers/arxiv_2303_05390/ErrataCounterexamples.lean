module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celia García-Pareja, Fabio Nobile,
   "Unbiased likelihood estimation of Wright-Fisher diffusion processes", arXiv:2303.05390,
   https://arxiv.org/abs/2303.05390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05390.ExamplesAndMultidim
public import Papers.arxiv_2303_05390.LikelihoodConsistency
public import Papers.arxiv_2303_05390.RejectionSampling

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Counterexamples to Source Statement Discrepancies

This module provides compiling counterexamples on canonical carriers for the four mathematical
statement discrepancies documented in `README.md#formalization-notes`:

1. **Poisson intensity in `\label{eq:Po_Prob}` and Algorithm `\label{alg:CWFdiff}`**:
   simulating $\Phi$ on $[0, t] \times [0, 1]$ at rate $\phi^+(\vartheta)$ instead of
   $\phi^+(\vartheta) - \phi^-(\vartheta)$ introduces an exponential bias whenever
   $\phi^-(\vartheta) \ne 0$ and $\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,
   \mathrm{d}s > 0$.
2. **Spurious complement `1 -` in the SAM thinning indicator (Section 3.1)**:
   replacing $\mathbb{I}[U_i < r] g \le \psi_i$ with $1 - \mathbb{I}[U_i < r] g \le \psi_i$
   flips the single-point acceptance probability over $(U_i, \psi_i) \sim \mathrm{Unif}([0, 1]^2)$
   from $1 - r g$ to $r g$.
3. **Omitted neutral density factor $p(M, x, y; t)$ in the Corollary 1 norm bound**:
   since $L(\Lambda, \vartheta) = \exp(A(y;\vartheta) - A(x;\vartheta) - t\phi^-(\vartheta))
   p(M, x, y; t) a(\Upsilon_+, \omega, x, y; \vartheta)$, $|L(\Lambda, \vartheta)|$ can exceed
   $\kappa = \sup_{\vartheta \in \Theta} \exp(A(y;\vartheta) - A(x;\vartheta) - t\phi^-(\vartheta))$
   whenever $p(M, x, y; t) > 1$.
4. **Implicit interaction symmetry $J_{kl} = J_{lk}$ for the coupled potential $\tilde{A}$**:
   when $J_{0,1} \ne J_{1,0}$ in $L = 2$ dimensions, the selection gradient $V(x; \vartheta)$ has
   nonzero circulation around $[0, 1]^2$ and therefore admits no potential $\tilde{A}$ with
   $\partial_{x^k}\tilde{A} = V^k$.

## Main declarations

* `Papers.arxiv_2303_05390.erratum1_poisson_rate_bias_counterexample`
* `Papers.arxiv_2303_05390.erratum2_sam_thinning_complement_counterexample`
* `Papers.arxiv_2303_05390.erratum3_likelihood_sup_bound_counterexample`
* `Papers.arxiv_2303_05390.erratum4_nonconservative_selection_counterexample`

## Source correspondence

From `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`):
* `\label{eq:Po_Prob}` & Algorithm `\label{alg:CWFdiff}` (lines 191, 206):
  `erratum1_poisson_rate_bias_counterexample`.
* SAM thinning indicator (line 236): `erratum2_sam_thinning_complement_counterexample`.
* Proof of Corollary 1 (line 343): `erratum3_likelihood_sup_bound_counterexample`.
* Section 5 item (ii) (lines 440–445): `erratum4_nonconservative_selection_counterexample`.

## Formalization Notes

All four items in this module formalize the counterexamples accompanying
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2303_05390

/-- **Erratum 1 counterexample (`\label{eq:Po_Prob}`, Algorithm `\label{alg:CWFdiff}`)**:
for a valid `WFAssumptions Unit` model with $\phi(x; ()) = 0$ and envelopes $\phi^-() = -1$,
$\phi^+() = 1$ on $t = 1$, the true bridge acceptance is $a = e^{-1}$, whereas simulating
$\Phi$ at the paper's stated Poisson rate $\phi^+() = 1$ instead of
$\phi^+() - \phi^-() = 2$ yields expectation $e^{-1/2} \ne e^{-1}$. -/
theorem erratum1_poisson_rate_bias_counterexample :
    ∃ (h : WFAssumptions Unit) (μPath : Measure (WFPathSpace 1)),
      IsProbabilityMeasure μPath ∧
      (∫ p : MarkedPoissonSpace × WFPathSpace 1,
        rejectionIndicator h zero_le_one () p.1 p.2
        ∂(markedPoissonMeasure (h.phiUpper ()) 1).prod μPath) ≠
      bridgeAcceptance h zero_le_one μPath () := by
  let h : WFAssumptions Unit := {
    θa := 1
    θA := 1
    θa_pos := zero_lt_one
    θA_pos := zero_lt_one
    η := fun _ _ ↦ 0
    ηDeriv := fun _ _ ↦ 0
    hasDerivAt_η := fun _ _ _ ↦ hasDerivAt_const _ _
    continuousOn_ηDeriv := fun _ ↦ continuousOn_const
    continuousOn_η_fst := fun _ ↦ continuousOn_const
    continuous_η_snd := fun _ _ ↦ continuous_const
    phiLower := fun _ ↦ -1
    phiUpper := fun _ ↦ 1
    continuous_phiLower := continuous_const
    continuous_phiUpper := continuous_const
    continuousOn_potential_fst := fun _ ↦ by
      simp only [girsanovPotential_apply, neutralDrift_apply]
      fun_prop
    continuous_potential_snd := fun _ _ ↦ continuous_const
    phiLower_le_potential := fun _ _ _ ↦ by
      simp only [girsanovPotential_apply]
      norm_num
    potential_le_phiUpper := fun _ _ _ ↦ by
      simp only [girsanovPotential_apply]
      norm_num
    antiderivUpper := fun _ ↦ 0
    antideriv_le_upper := fun _ _ _ ↦ by simp
    continuous_antideriv_snd := fun _ _ ↦ by
      simp only [girsanovAntideriv_apply, intervalIntegral.integral_zero]
      exact continuous_const
  }
  let hScaled : WFAssumptions Unit := {
    θa := 1
    θA := 1
    θa_pos := zero_lt_one
    θA_pos := zero_lt_one
    η := fun _ _ ↦ 0
    ηDeriv := fun _ _ ↦ 0
    hasDerivAt_η := fun _ _ _ ↦ hasDerivAt_const _ _
    continuousOn_ηDeriv := fun _ ↦ continuousOn_const
    continuousOn_η_fst := fun _ ↦ continuousOn_const
    continuous_η_snd := fun _ _ ↦ continuous_const
    phiLower := fun _ ↦ -(1 / 2 : ℝ)
    phiUpper := fun _ ↦ (1 / 2 : ℝ)
    continuous_phiLower := continuous_const
    continuous_phiUpper := continuous_const
    continuousOn_potential_fst := fun _ ↦ by
      simp only [girsanovPotential_apply, neutralDrift_apply]
      fun_prop
    continuous_potential_snd := fun _ _ ↦ continuous_const
    phiLower_le_potential := fun _ _ _ ↦ by
      simp only [girsanovPotential_apply]
      norm_num
    potential_le_phiUpper := fun _ _ _ ↦ by
      simp only [girsanovPotential_apply]
      norm_num
    antiderivUpper := fun _ ↦ 0
    antideriv_le_upper := fun _ _ _ ↦ by simp
    continuous_antideriv_snd := fun _ _ ↦ by
      simp only [girsanovAntideriv_apply, intervalIntegral.integral_zero]
      exact continuous_const
  }
  let μPath : Measure (WFPathSpace 1) := Measure.dirac 0
  refine ⟨h, μPath, inferInstance, ?_⟩
  have hrate : hScaled.phiUpper () - hScaled.phiLower () = h.phiUpper () := by
    simp only [hScaled, h]
    norm_num
  have hnorm : (fun p : MarkedPoissonSpace × WFPathSpace 1 ↦
      rejectionIndicator h zero_le_one () p.1 p.2) =
      (fun p : MarkedPoissonSpace × WFPathSpace 1 ↦
        rejectionIndicator hScaled zero_le_one () p.1 p.2) := by
    ext ⟨sample, ω⟩
    simp only [rejectionIndicator_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hg1 : h.normalizedExcess (clampUnit (ω
        (clampHorizon zero_le_one (sample.2.1 i)))) () = 1 / 2 := by
      simp only [WFAssumptions.normalizedExcess_def, WFAssumptions.potential_def,
        h, girsanovPotential_apply]
      norm_num
    have hg2 : hScaled.normalizedExcess (clampUnit (ω
        (clampHorizon zero_le_one (sample.2.1 i)))) () = 1 / 2 := by
      simp only [WFAssumptions.normalizedExcess_def, WFAssumptions.potential_def,
        hScaled, girsanovPotential_apply]
      norm_num
    rw [hg1, hg2]
  have h_unbiased_scaled :=
    integral_rejectionIndicator_eq_bridgeAcceptance hScaled zero_lt_one μPath ()
  rw [hrate] at h_unbiased_scaled
  rw [hnorm, h_unbiased_scaled]
  have hacc1 : bridgeAcceptance hScaled zero_le_one μPath () = Real.exp (-(1 / 2)) := by
    rw [bridgeAcceptance_def]
    simp only [μPath, integral_dirac, pathExcessIntegral_def, pathExcessIntegrand_def,
      WFAssumptions.potential_def, hScaled, girsanovPotential_apply]
    norm_num
  have hacc2 : bridgeAcceptance h zero_le_one μPath () = Real.exp (-1) := by
    rw [bridgeAcceptance_def]
    simp only [μPath, integral_dirac, pathExcessIntegral_def, pathExcessIntegrand_def,
      WFAssumptions.potential_def, h, girsanovPotential_apply]
    norm_num
  rw [hacc1, hacc2]
  intro heq
  have harg := Real.exp_injective heq
  norm_num at harg

/-- **Erratum 2 counterexample (SAM thinning indicator, line 236)**:
for $K = 1$, normalized excess $g = 1/4$, thinning probability $r = 1/2$, and uniform
$(u, \psi) \in [0, 1]^2$, the paper's formula $\mathbb{I}[1 - \mathbb{I}[u < r] g \le \psi]$
integrates to $r \cdot g = 1/8$, whereas the corrected formula
$\mathbb{I}[\mathbb{I}[u < r] g \le \psi]$ integrates to $1 - r \cdot g = 7/8 \ne 1/8$. -/
theorem erratum2_sam_thinning_complement_counterexample :
    (∫ p : ℝ × ℝ,
      (if (1 - (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)) ≤ p.2 then (1 : ℝ) else 0)
      ∂uniformUnitMeasure.prod uniformUnitMeasure) ≠
    (∫ p : ℝ × ℝ,
      (if (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) ≤ p.2 then (1 : ℝ) else 0)
      ∂uniformUnitMeasure.prod uniformUnitMeasure) := by
  have hmeas_wrong : Measurable (fun p : ℝ × ℝ ↦
      if (1 - (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)) ≤ p.2 then (1 : ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le ((measurable_const.sub
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_const measurable_const))) measurable_snd
  have hmeas_right : Measurable (fun p : ℝ × ℝ ↦
      if (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) ≤ p.2 then (1 : ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_const measurable_const) measurable_snd
  have hint_wrong : Integrable (fun p : ℝ × ℝ ↦
      if (1 - (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)) ≤ p.2 then (1 : ℝ) else 0)
      (uniformUnitMeasure.prod uniformUnitMeasure) := by
    refine Integrable.of_bound hmeas_wrong.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    split_ifs <;> norm_num
  have hint_right : Integrable (fun p : ℝ × ℝ ↦
      if (if p.1 < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) ≤ p.2 then (1 : ℝ) else 0)
      (uniformUnitMeasure.prod uniformUnitMeasure) := by
    refine Integrable.of_bound hmeas_right.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    split_ifs <;> norm_num
  rw [integral_prod _ hint_wrong, integral_prod _ hint_right]
  have h_inner_wrong : ∀ u : ℝ,
      (∫ ψ : ℝ,
        (if (1 - (if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)) ≤ ψ then (1 : ℝ) else 0)
        ∂uniformUnitMeasure) =
      if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0 := by
    intro u
    by_cases hu : u < 1 / 2
    · simp only [hu, ↓reduceIte]
      have h1 : (1 - (1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      rw [integral_uniformUnit_indicator_ge h1]
      norm_num
    · simp only [hu, ↓reduceIte, sub_zero]
      rw [integral_uniformUnit_indicator_ge (right_mem_Icc.mpr zero_le_one)]
      norm_num
  have h_inner_right : ∀ u : ℝ,
      (∫ ψ : ℝ, (if (if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) ≤ ψ then (1 : ℝ) else 0)
        ∂uniformUnitMeasure) =
      1 - (if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) := by
    intro u
    by_cases hu : u < 1 / 2
    · simp only [hu, ↓reduceIte]
      have h1 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      rw [integral_uniformUnit_indicator_ge h1]
    · simp only [hu, ↓reduceIte, sub_zero]
      rw [integral_uniformUnit_indicator_ge (left_mem_Icc.mpr zero_le_one)]
      norm_num
  simp_rw [h_inner_wrong, h_inner_right]
  have h1_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h_eval_wrong :
      (∫ u : ℝ, (if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) ∂uniformUnitMeasure) =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) := by
    have heq : (fun u : ℝ ↦ if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0) =
        fun u : ℝ ↦ (1 / 4 : ℝ) * (if u < (1 / 2 : ℝ) then (1 : ℝ) else 0) := by
      ext u; split_ifs <;> ring
    rw [heq, integral_const_mul, integral_uniformUnit_indicator_lt h1_mem]
  have h_eval_right :
      (∫ u : ℝ, (1 - (if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)) ∂uniformUnitMeasure) =
      1 - (1 / 4 : ℝ) * (1 / 2 : ℝ) := by
    have hint_c : Integrable (fun _ : ℝ ↦ (1 : ℝ)) uniformUnitMeasure := integrable_const 1
    have hint_i : Integrable (fun u : ℝ ↦ if u < (1 / 2 : ℝ) then (1 / 4 : ℝ) else 0)
        uniformUnitMeasure := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u ↦ ?_)
      · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
      · split_ifs <;> norm_num
    rw [integral_sub hint_c hint_i, integral_const, h_eval_wrong]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [h_eval_wrong, h_eval_right]
  norm_num

/-- **Erratum 3 counterexample (Corollary 1 norm bound, line 343)**:
when $p(M, x, y; t) = 2$ and $a = 1$, $|L(\Lambda, \vartheta)| = 2\kappa > \kappa$ for any
$\kappa = \exp(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)) > 0$. -/
theorem erratum3_likelihood_sup_bound_counterexample {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y : ℝ) (ϑ : Θ) :
    let κ := intervalLikelihoodFactor h t x y ϑ
    ¬ (|intervalLikelihoodSingle h t x y 2 1 ϑ| ≤ κ) := by
  intro κ hle
  have hpos : 0 < κ := intervalLikelihoodFactor_pos h t x y ϑ
  have heq : |intervalLikelihoodSingle h t x y 2 1 ϑ| = 2 * κ := by
    simp only [intervalLikelihoodSingle_apply, κ, mul_one]
    rw [abs_of_pos (mul_pos hpos two_pos)]
    ring
  rw [heq] at hle
  linarith

/-- **Erratum 4 counterexample (coupled potential $\tilde{A}$, Section 5 item (ii),
lines 440–445)**: for $L = 2$ with asymmetric interaction $J_{0,1} = 1 \ne 0 = J_{1,0}$, there is
no potential $\tilde{A} : (\mathrm{Fin}\ 2 \to \mathbb{R}) \to \mathbb{R}$ whose coordinate
partial derivatives equal $V^0(x)$ and $V^1(x)$ everywhere on $[0, 1]^2$, because the line
integral around the unit square $[0, 1]^2$ equals $-1 \ne 0$. -/
theorem erratum4_nonconservative_selection_counterexample :
    let p : CoupledWFParams 2 := {
      θa := fun _ ↦ 1 / 50
      θA := fun _ ↦ 1 / 50
      θa_pos := fun _ ↦ by norm_num
      θA_pos := fun _ ↦ by norm_num
      s1 := fun _ ↦ 0
      s2 := fun _ ↦ 0
      h11 := fun k l ↦ if k = 0 ∧ l = 1 then 1 else 0
      h12 := fun _ _ ↦ 0
      h21 := fun _ _ ↦ 0
      h22 := fun _ _ ↦ 0
    }
    ¬ ∃ A : (Fin 2 → ℝ) → ℝ,
      ∀ x : Fin 2 → ℝ,
        HasDerivAt (fun z ↦ A (Function.update x 0 z)) (p.selectionGrad x 0) (x 0) ∧
        HasDerivAt (fun z ↦ A (Function.update x 1 z)) (p.selectionGrad x 1) (x 1) := by
  intro p ⟨A, hA⟩
  let x00 : Fin 2 → ℝ := ![0, 0]
  let x10 : Fin 2 → ℝ := ![1, 0]
  let x01 : Fin 2 → ℝ := ![0, 1]
  let x11 : Fin 2 → ℝ := ![1, 1]
  have hv0 : ∀ z₁ z₂ : ℝ, p.selectionGrad ![z₁, z₂] 0 = z₂ := by
    intro z₁ z₂
    simp [p, CoupledWFParams.selectionGrad_apply]
  have hv1 : ∀ z₁ z₂ : ℝ, p.selectionGrad ![z₁, z₂] 1 = 0 := by
    intro z₁ z₂
    simp [p, CoupledWFParams.selectionGrad_apply]
  have h_bot : A x10 - A x00 = 0 := by
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ A ![z, 0]) 0 z := by
      intro z _
      have h1 := (hA ![z, 0]).1
      have hupd :
          (fun w ↦ A (Function.update (![z, 0] : Fin 2 → ℝ) 0 w)) = fun w ↦ A ![w, 0] := by
        ext w; congr 1; ext i; fin_cases i <;> simp
      rw [hupd, hv0] at h1
      exact h1
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    exact hint.symm
  have h_top : A x11 - A x01 = 1 := by
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ A ![z, 1]) 1 z := by
      intro z _
      have h1 := (hA ![z, 1]).1
      have hupd :
          (fun w ↦ A (Function.update (![z, 1] : Fin 2 → ℝ) 0 w)) = fun w ↦ A ![w, 1] := by
        ext w; congr 1; ext i; fin_cases i <;> simp
      rw [hupd, hv0] at h1
      exact h1
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint
    exact hint.symm
  have h_left : A x01 - A x00 = 0 := by
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ A ![0, z]) 0 z := by
      intro z _
      have h2 := (hA ![0, z]).2
      have hupd :
          (fun w ↦ A (Function.update (![0, z] : Fin 2 → ℝ) 1 w)) = fun w ↦ A ![0, w] := by
        ext w; congr 1; ext i; fin_cases i <;> simp
      rw [hupd, hv1] at h2
      exact h2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    exact hint.symm
  have h_right : A x11 - A x10 = 0 := by
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ A ![1, z]) 0 z := by
      intro z _
      have h2 := (hA ![1, z]).2
      have hupd :
          (fun w ↦ A (Function.update (![1, z] : Fin 2 → ℝ) 1 w)) = fun w ↦ A ![1, w] := by
        ext w; congr 1; ext i; fin_cases i <;> simp
      rw [hupd, hv1] at h2
      exact h2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    exact hint.symm
  linarith

end Papers.arxiv_2303_05390
