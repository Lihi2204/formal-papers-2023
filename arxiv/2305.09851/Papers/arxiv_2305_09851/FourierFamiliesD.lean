module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Papers.arxiv_2305_09851.OperatorConvergence
public import Papers.arxiv_2305_09851.TrigonometricKernels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Seventh Trigonometric Separable-Kernel Covariance Family (Theorem 8)

Formalization of the seventh trigonometric separable-kernel integral operator family from
Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.09851v1`, Section 4, Theorem 8) on
`Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞` uniformly), including repaired statements and
concrete `L²(ℝ)` counterexamples for the two statement discrepancies in the source text.

## Main declarations

- **Seventh family** (`\label{Proposition7ExampleTheoremIntOpRepGenKernLpConvSeqComOp}`,
  `main.tex:2180-2225`): `fam6OpA`, `fam6OpB`, `fam6OpA_def`, `fam6OpB_def`, `fam6_cov_rel`,
  `fam6_seq_cov_rels`, `fam6_commutator`, `coeFn_fam6_commutator`, `fam6_tendsto_zero`,
  `fam6_tendsto_B_zero`, `fam6_tendsto_seq_commutator`, `fam6ParamSet`, `mem_fam6ParamSet_iff`,
  `fam6_tendsto_commutator`, `fam6_tendsto_commutator_apply`,
  `fam6_printed_sign_and_An_counterexample`, `fam6_reversed_interval_counterexample`.

## Formalization notes

In `\label{Proposition7ExampleTheoremIntOpRepGenKernLpConvSeqComOp}` (`main.tex:2180-2225`,
`arXiv:2305.09851v1`): (1) line 2187 prints `α₁ ≤ α, β₁ ≥ β` (reversed from `α ≤ α₁, β ≥ β₁`
in `Λ` at line 2200), refuted by
`Papers.«arxiv-2305.09851».fam6_reversed_interval_counterexample`; (2) line 2209 prints
`+(θ_{A,4} σ₂ θ_{B,2})` instead of `-(θ_{A,4} σ₂ θ_{B,2})`, and lines 2191-2193 print `A_n`
with `+(1 / (δ σ₁))` and `-(θ_n)` instead of `-(1 / (δ σ₁))` and `+(θ_n)`, refuted by
`Papers.«arxiv-2305.09851».fam6_printed_sign_and_An_counterexample`.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Private helpers -/

private theorem lt_of_trigSigma1_ne_zero {α₁ β₁ ω : ℝ} (h : trigSigma1 α₁ β₁ ω ≠ 0) :
    α₁ < β₁ := by
  by_contra hle; rw [not_lt] at hle; apply h
  have hvol : (volume : Measure ℝ) (Set.Icc α₁ β₁) = 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
  rw [trigSigma1_def, Measure.restrict_eq_zero.2 hvol, integral_zero_measure]

private theorem tendsto_param_of_single_coeff_bound {X : Type*} [TopologicalSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set X} {u₀ : X}
    {T : X → Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    {αf βf α₁f β₁f sc : X → ℝ}
    (hlim : Tendsto (fun u ↦ sc u * trigNormScale p (αf u) (βf u) (α₁f u) (β₁f u))
      (𝓝[Λ] u₀) (𝓝 0))
    (hbound : ∀ u ∈ Λ, αf u ≤ βf u ∧ α₁f u ≤ β₁f u ∧
      ‖T u‖ ≤ |sc u| * trigNormScale p (αf u) (βf u) (α₁f u) (β₁f u)) :
    Tendsto T (𝓝[Λ] u₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun u ↦ |sc u * trigNormScale p (αf u) (βf u) (α₁f u) (β₁f u)|)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [abs_zero] using hlim.abs)
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  obtain ⟨_, _, hle⟩ := hbound u hu
  exact hle.trans_eq (by
    rw [abs_mul, abs_of_nonneg (trigNormScale_nonneg p (αf u) (βf u) (α₁f u) (β₁f u))])

private theorem tendsto_clm_apply_zero {X : Type*} [TopologicalSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set X} {u₀ : X}
    {T : X → Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    (hop : Tendsto T (𝓝[Λ] u₀) (𝓝 0)) (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u ↦ ‖T u x‖) (𝓝[Λ] u₀) (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ContinuousLinearMap.le_opNorm _ x)
    (by simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.1 hop).mul_const ‖x‖)

private theorem trigSigma1_zero_pi : trigSigma1 0 Real.pi 1 = Real.pi / 2 := by
  rw [trigSigma1_eq (by positivity : (0 : ℝ) ≤ Real.pi), ite_eq_right one_ne_zero]
  simp [Real.sin_pi]

private theorem trigSigma2_zero_pi : trigSigma2 0 Real.pi 1 = Real.pi / 2 := by
  rw [trigSigma2_eq_sub (by positivity : (0 : ℝ) ≤ Real.pi), trigSigma1_zero_pi]; ring

private theorem orth_zero_pi :
    ∫ s in Set.Icc (0 : ℝ) Real.pi, Real.sin (1 * s) * Real.cos (1 * s) = 0 :=
  integral_sin_mul_cos_eq_zero (by positivity : (0 : ℝ) ≤ Real.pi)
    (Or.inl ⟨1, by field_simp [Real.pi_ne_zero]; ring⟩)

private theorem halfPi_pos_lt_pi : 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi :=
  ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

private theorem trigKernelCLM_halfPi_apply (θ₁ θ₂ θ₃ θ₄ : ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    trigKernelCLM 2 0 (Real.pi / 2) 0 Real.pi 1 θ₁ θ₂ θ₃ θ₄ u =
      (θ₁ * integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.cos (1 * s)) u +
        θ₃ * integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.sin (1 * s)) u) •
          (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _ +
      (θ₂ * integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.cos (1 * s)) u +
        θ₄ * integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.sin (1 * s)) u) •
          (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _ := by
  rw [trigKernelCLM_def, separableKernelCLM_apply]
  have ha2 : (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 2).toLp _ =
      (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _ :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm)
  have ha3 : (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 3).toLp _ =
      (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _ :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm)
  have hQ : ∀ (g : ℝ → ℝ) (r : ℝ), integralPairing volume (Set.Icc 0 Real.pi)
      (fun s ↦ r * g s) u = r * integralPairing volume (Set.Icc 0 Real.pi) g u :=
    fun g r ↦ integralPairing_smul_left volume (Set.Icc 0 Real.pi) r g u
  simp only [Fin.sum_univ_four, Fin.isValue]; rw [ha2, ha3]
  generalize (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _ = vSin
  generalize (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _ = vCos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hQ]; module

private theorem integralPairing_halfPi_Icc_eq {β₀ : ℝ} {G : Set ℝ} (hG' : MeasurableSet G)
    (hG_sub : Set.Icc 0 β₀ ⊆ G) {f : ℝ → ℝ} {i : Fin 4} :
    integralPairing volume G f ((memLp_trigKernelLeft 2 0 β₀ 1 i).toLp _) =
      ∫ s in Set.Icc 0 β₀, f s * (![fun t ↦ Real.sin (1 * t), fun t ↦ Real.cos (1 * t),
        fun t ↦ Real.sin (1 * t), fun t ↦ Real.cos (1 * t)] i s) := by
  rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae (MemLp.coeFn_toLp _)), integralPairing_def]
  calc ∫ s in G, f s * ((![fun t ↦ (Set.Icc 0 β₀).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.sin (1 * t), fun t ↦ (Set.Icc 0 β₀).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.cos (1 * t), fun t ↦ (Set.Icc 0 β₀).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.sin (1 * t), fun t ↦ (Set.Icc 0 β₀).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.cos (1 * t)] i) s)
      = ∫ s in G, (Set.Icc 0 β₀).indicator (fun s ↦ f s * (![fun t ↦ Real.sin (1 * t),
          fun t ↦ Real.cos (1 * t), fun t ↦ Real.sin (1 * t),
          fun t ↦ Real.cos (1 * t)] i s)) s := by
        refine setIntegral_congr_fun hG' fun s _ ↦ ?_
        fin_cases i <;> by_cases hs : s ∈ Set.Icc (0 : ℝ) β₀ <;> simp [hs]
    _ = _ := by rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hG_sub]

private theorem integralPairing_halfPi_lin_comb_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bdd : ∀ s, |f s| ≤ 1)
    (h0 : a • (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _ +
        b • (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _ = 0) :
    a * (∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), f s * Real.sin (1 * s)) +
      b * (∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), f s * Real.cos (1 * s)) = 0 := by
  let vSin := (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _
  let vCos := (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _
  have hsum : (a • vSin + b • vCos : Lp ℝ 2 volume) =ᵐ[volume]
      fun s ↦ a * vSin s + b * vCos s := by
    filter_upwards [Lp.coeFn_add (a • vSin) (b • vCos), Lp.coeFn_smul a vSin,
      Lp.coeFn_smul b vCos] with s ha hs1 hs2
    rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have : Fact (volume (Set.Icc (0 : ℝ) (Real.pi / 2)) < ∞) :=
    ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hf_mem : MemLp f 2 (volume.restrict (Set.Icc 0 (Real.pi / 2))) := MemLp.of_bound
    hf.aestronglyMeasurable 1 (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf_bdd s)
  have hpair : integralPairing volume (Set.Icc 0 (Real.pi / 2)) f
      ((a • vSin + b • vCos : Lp ℝ 2 volume)) = 0 := by
    have hcoe : ((a • vSin + b • vCos : Lp ℝ 2 volume)) =ᵐ[volume] (0 : Lp ℝ 2 volume) := by
      change a • vSin + b • vCos = 0 at h0; rw [h0]
    rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae hcoe),
      integralPairing_congr_ae .rfl (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume))]
    exact integralPairing_zero_right volume (Set.Icc 0 (Real.pi / 2)) f
  have hint : ∀ (r : ℝ) (u : Lp ℝ 2 volume),
      IntegrableOn (fun s ↦ f s * (r * u s)) (Set.Icc 0 (Real.pi / 2)) := fun r u ↦ by
    rw [show (fun s ↦ f s * (r * u s)) = fun s ↦ r * (f s * u s) from
      funext fun _ ↦ mul_left_comm _ _ _]
    exact (integrableOn_mul_of_memLp hf_mem (Lp.memLp u)).const_mul r
  rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae hsum),
    integralPairing_add_right (hint a vSin) (hint b vCos), integralPairing_smul_right,
    integralPairing_smul_right, integralPairing_halfPi_Icc_eq measurableSet_Icc Set.Subset.rfl,
    integralPairing_halfPi_Icc_eq measurableSet_Icc Set.Subset.rfl] at hpair
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hpair

/-! ### Seventh trigonometric family (repaired) and counterexamples (`fam6`) -/

section Family6

/-- Bounded linear integral operator `A` of the seventh trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam6OpA (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω δ θA4 : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω 0
    (1 / (δ * trigSigma2 α₁ β₁ ω)) (-(1 / (δ * trigSigma1 α₁ β₁ ω))) θA4

/-- Bounded linear integral operator `B` of the seventh trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam6OpB (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB2 : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω 0 θB2 0 0

theorem fam6OpA_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω δ θA4 : ℝ) :
    fam6OpA p α β α₁ β₁ ω δ θA4 = trigKernelCLM p α β α₁ β₁ ω 0
      (1 / (δ * trigSigma2 α₁ β₁ ω)) (-(1 / (δ * trigSigma1 α₁ β₁ ω))) θA4 := rfl

theorem fam6OpB_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB2 : ℝ) :
    fam6OpB p α β α₁ β₁ ω θB2 = trigKernelCLM p α β α₁ β₁ ω 0 θB2 0 0 := rfl

/-- Repaired monomial covariance relation `A * B = δ • (B * A ^ 2)` for `fam6OpA` and
`fam6OpB` under `α ≤ α₁` and `β₁ ≤ β`. -/
theorem fam6_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) (θA4 θB2 : ℝ) :
    fam6OpA p α β α₁ β₁ ω δ θA4 * fam6OpB p α β α₁ β₁ ω θB2 =
      δ • (fam6OpB p α β α₁ β₁ ω θB2 * fam6OpA p α β α₁ β₁ ω δ θA4 ^ 2) := by
  rw [fam6OpA_def, fam6OpB_def, sq, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul]
  congr 1 <;> · field_simp [hδ, hσ₁, hσ₂]; ring

/-- Repaired sequence covariance relations `A_n * B = δ • (B * A_n ^ 2)`,
`A_n * B_n = δ • (B_n * A_n ^ 2)`, and `A * B_n = δ • (B_n * A ^ 2)` for `fam6`. -/
theorem fam6_seq_cov_rels {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) (θA4 θB2 : ℝ) (θ ς : ℕ → ℝ) (n : ℕ) :
    (fam6OpA p α β α₁ β₁ ω δ (θ n) * fam6OpB p α β α₁ β₁ ω θB2 =
      δ • (fam6OpB p α β α₁ β₁ ω θB2 * fam6OpA p α β α₁ β₁ ω δ (θ n) ^ 2)) ∧
    (fam6OpA p α β α₁ β₁ ω δ (θ n) * fam6OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam6OpB p α β α₁ β₁ ω (ς n) * fam6OpA p α β α₁ β₁ ω δ (θ n) ^ 2)) ∧
    (fam6OpA p α β α₁ β₁ ω δ θA4 * fam6OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam6OpB p α β α₁ β₁ ω (ς n) * fam6OpA p α β α₁ β₁ ω δ θA4 ^ 2)) :=
  ⟨fam6_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ (θ n) θB2, fam6_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ (θ n) (ς n),
   fam6_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ θA4 (ς n)⟩

/-- Repaired commutator formula for `fam6OpA` and `fam6OpB`, carrying `-(θA4 * σ₂ * θB2)`. -/
theorem fam6_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (δ θA4 θB2 : ℝ) :
    fam6OpA p α β α₁ β₁ ω δ θA4 * fam6OpB p α β α₁ β₁ ω θB2 -
        fam6OpB p α β α₁ β₁ ω θB2 * fam6OpA p α β α₁ β₁ ω δ θA4 =
      trigKernelCLM p α β α₁ β₁ ω 0 0 0 (-(θA4 * trigSigma2 α₁ β₁ ω * θB2)) := by
  rw [fam6OpA_def, fam6OpB_def, trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> ring

/-- Almost-everywhere integral representation of the repaired `fam6` commutator. -/
theorem coeFn_fam6_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (δ θA4 θB2 : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (fam6OpA p α β α₁ β₁ ω δ θA4 * fam6OpB p α β α₁ β₁ ω θB2 -
        fam6OpB p α β α₁ β₁ ω θB2 * fam6OpA p α β α₁ β₁ ω δ θA4) x =ᵐ[volume]
      fun t ↦ -(θA4 * trigSigma2 α₁ β₁ ω * θB2) *
        ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.cos (ω * t) * Real.sin (ω * s) * x s := by
  rw [fam6_commutator hα hβ h_orth]
  filter_upwards [coeFn_trigKernelCLM x] with t ht
  rw [ht, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun s ↦ by ring)

/-- Repaired convergence for `θ n → 0`: `A_n → Ã` in norm, `A_n * B - B * A_n → 0`, and
`Ã * B = B * Ã`. -/
theorem fam6_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hα₁β₁ : α₁ ≤ β₁)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (δ θB2 : ℝ) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    let A_n := fun n ↦ fam6OpA p α β α₁ β₁ ω δ (θ n)
    let B := fam6OpB p α β α₁ β₁ ω θB2
    let Atilde := fam6OpA p α β α₁ β₁ ω δ 0
    Tendsto A_n atTop (𝓝 Atilde) ∧
      Tendsto (fun n ↦ A_n n * B - B * A_n n) atTop (𝓝 0) ∧ Atilde * B = B * Atilde := by
  intro A_n B Atilde
  have hA : Tendsto A_n atTop (𝓝 Atilde) := tendsto_trigKernelCLM tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds hθ (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : Atilde * B = B * Atilde := by
    rw [← sub_eq_zero, fam6_commutator hα hβ h_orth]; simp [trigKernelCLM_zero]
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 hcomm, hcomm⟩

/-- If `ς n → 0`, then `B_n → 0` in operator norm and `A * B_n - B_n * A → 0`. -/
theorem fam6_tendsto_B_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (δ θA4 : ℝ) {ς : ℕ → ℝ} (hς : Tendsto ς atTop (𝓝 0)) :
    let A := fam6OpA p α β α₁ β₁ ω δ θA4
    let B_n := fun n ↦ fam6OpB p α β α₁ β₁ ω (ς n)
    Tendsto B_n atTop (𝓝 0) ∧ Tendsto (fun n ↦ A * B_n n - B_n n * A) atTop (𝓝 0) := by
  have hB : Tendsto (fun n ↦ fam6OpB p α β α₁ β₁ ω (ς n)) atTop (𝓝 0) := by
    simp only [fam6OpB_def]
    rw [← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    exact tendsto_trigKernelCLM tendsto_const_nhds hς tendsto_const_nhds tendsto_const_nhds hαβ
      hα₁β₁
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 (by simp)⟩

/-- If `θ n → 0` and `ς n → 0`, then `A_n * B_n - B_n * A_n → 0`. -/
theorem fam6_tendsto_seq_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (δ : ℝ) {θ ς : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0)) (hς : Tendsto ς atTop (𝓝 0)) :
    Tendsto (fun n ↦ fam6OpA p α β α₁ β₁ ω δ (θ n) * fam6OpB p α β α₁ β₁ ω (ς n) -
      fam6OpB p α β α₁ β₁ ω (ς n) * fam6OpA p α β α₁ β₁ ω δ (θ n)) atTop (𝓝 0) :=
  (tendsto_commutator_zero_iff_commute
    (tendsto_trigKernelCLM tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hθ hαβ hα₁β₁)
    (fam6_tendsto_B_zero hαβ hα₁β₁ 0 0 hς).1).2 (by simp)

/-- Parameter domain `Λ ⊆ ℝ¹⁰` for the seventh trigonometric family, ordered as
`(θ_{A,4}, θ_{B,2}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam6ParamSet : Set (Fin 10 → ℝ) :=
  {u | u 8 ≠ 0 ∧ u 4 ≤ u 2 ∧ u 3 ≤ u 5 ∧
    (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) ∧
    u 6 = trigSigma1 (u 2) (u 3) (u 9) ∧ u 6 ≠ 0 ∧ u 7 = u 3 - u 2 - u 6 ∧ u 7 ≠ 0}

@[simp]
theorem mem_fam6ParamSet_iff {u : Fin 10 → ℝ} :
    u ∈ fam6ParamSet ↔ u 8 ≠ 0 ∧ u 4 ≤ u 2 ∧ u 3 ≤ u 5 ∧
      (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) ∧
      u 6 = trigSigma1 (u 2) (u 3) (u 9) ∧ u 6 ≠ 0 ∧ u 7 = u 3 - u 2 - u 6 ∧ u 7 ≠ 0 := Iff.rfl

private theorem fam6_tendsto_commutator_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set (Fin 10 → ℝ)}
    {u₀ : Fin 10 → ℝ}
    {T : (Fin 10 → ℝ) → Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    (hΛ : ∀ u ∈ Λ, u 4 ≤ u 2 ∧ u 3 ≤ u 5 ∧
      (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) ∧
      u 6 = trigSigma1 (u 2) (u 3) (u 9) ∧ u 6 ≠ 0 ∧ u 7 = u 3 - u 2 - u 6)
    (hT : ∀ u : Fin 10 → ℝ, u 4 ≤ u 2 → u 3 ≤ u 5 →
      (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) →
      trigSigma1 (u 2) (u 3) (u 9) ≠ 0 →
      ∃ s : ℝ, |s| = |u 0 * trigSigma2 (u 2) (u 3) (u 9) * u 1| ∧
        T u = trigKernelCLM p (u 4) (u 5) (u 2) (u 3) (u 9) 0 0 0 s)
    (hlim : Tendsto (fun u : Fin 10 → ℝ ↦
        u 0 * u 7 * u 1 * trigNormScale p (u 4) (u 5) (u 2) (u 3)) (𝓝[Λ] u₀) (𝓝 0)) :
    Tendsto T (𝓝[Λ] u₀) (𝓝 0) := by
  refine tendsto_param_of_single_coeff_bound hlim fun u hu ↦ ?_
  rcases hΛ u hu with ⟨hα, hβ, h_orth, hσ₁eq, hσ₁ne, hσ₂eq⟩
  have hσ₁ : trigSigma1 (u 2) (u 3) (u 9) ≠ 0 := hσ₁eq ▸ hσ₁ne
  have h23 : u 2 ≤ u 3 := (lt_of_trigSigma1_ne_zero hσ₁).le
  have h45 : u 4 ≤ u 5 := hα.trans (h23.trans hβ)
  have hσ₂ : trigSigma2 (u 2) (u 3) (u 9) = u 7 := by rw [trigSigma2_eq_sub h23, ← hσ₁eq, ← hσ₂eq]
  obtain ⟨s, hs_abs, hs_eq⟩ := hT u hα hβ h_orth hσ₁
  refine ⟨h45, h23, ?_⟩; rw [hs_eq]
  have hnorm := norm_trigKernelCLM_le (p := p) (ω := u 9) (θ₁ := 0) (θ₂ := 0) (θ₃ := 0) (θ₄ := s)
    h45 h23
  simpa only [abs_zero, zero_add, hs_abs, hσ₂] using hnorm

/-- Parameter-space operator-norm convergence of `A(u) * B(u) - B(u) * A(u)` on `fam6ParamSet`. -/
theorem fam6_tendsto_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 10 → ℝ}
    (hlim : Tendsto (fun u : Fin 10 → ℝ ↦
        u 0 * u 7 * u 1 * trigNormScale p (u 4) (u 5) (u 2) (u 3)) (𝓝[fam6ParamSet] u₀) (𝓝 0)) :
    Tendsto (fun u : Fin 10 → ℝ ↦
        fam6OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0) *
          fam6OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) -
        fam6OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) *
          fam6OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0))
      (𝓝[fam6ParamSet] u₀) (𝓝 0) :=
  fam6_tendsto_commutator_aux
    (fun _ hu ↦ let ⟨_, h1, h2, h3, h4, h5, h6, _⟩ := mem_fam6ParamSet_iff.1 hu
      ⟨h1, h2, h3, h4, h5, h6⟩)
    (fun u hα hβ h_orth _ ↦ ⟨-(u 0 * trigSigma2 (u 2) (u 3) (u 9) * u 1), abs_neg _,
      fam6_commutator hα hβ h_orth (u 8) (u 0) (u 1)⟩) hlim

/-- Pointwise `L^p(ℝ)` convergence `‖(A(u) * B(u) - B(u) * A(u)) x‖ → 0` on `fam6ParamSet`. -/
theorem fam6_tendsto_commutator_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 10 → ℝ}
    (hlim : Tendsto (fun u : Fin 10 → ℝ ↦
        u 0 * u 7 * u 1 * trigNormScale p (u 4) (u 5) (u 2) (u 3)) (𝓝[fam6ParamSet] u₀) (𝓝 0))
    (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u : Fin 10 → ℝ ↦ ‖(fam6OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0) *
        fam6OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) -
        fam6OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) *
        fam6OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0)) x‖)
      (𝓝[fam6ParamSet] u₀) (𝓝 0) :=
  tendsto_clm_apply_zero (fam6_tendsto_commutator hlim) x

/-- Concrete counterexample on `Lp ℝ 2 volume` (`α = α₁ = 0`, `β = β₁ = π`, `ω = 1`, `δ = 1`,
`θA4 = 1`, `θB2 = 1`, `θ n = 1 / (n + 1)`), refuting the printed positive commutator sign, the
printed `A_n` covariance relation, and convergence of `A_n_printed` to `Ã`. -/
theorem fam6_printed_sign_and_An_counterexample :
    let α : ℝ := 0; let β : ℝ := Real.pi; let α₁ : ℝ := 0; let β₁ : ℝ := Real.pi
    let ω : ℝ := 1; let δ : ℝ := 1; let θA4 : ℝ := 1; let θB2 : ℝ := 1
    let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    let A := fam6OpA 2 α β α₁ β₁ ω δ θA4; let B := fam6OpB 2 α β α₁ β₁ ω θB2
    let Atilde := fam6OpA 2 α β α₁ β₁ ω δ 0
    let A_n_printed : ℕ → Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
      fun n ↦ trigKernelCLM 2 α β α₁ β₁ ω 0 (1 / (δ * σ₂)) (1 / (δ * σ₁)) (-(θ n))
    α₁ < β₁ ∧ α ≤ α₁ ∧ β₁ ≤ β ∧ α₁ ≤ α ∧ β ≤ β₁ ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
      (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∧ Tendsto θ atTop (𝓝 0) ∧
      A * B - B * A ≠ trigKernelCLM 2 α β α₁ β₁ ω 0 0 0 (θA4 * σ₂ * θB2) ∧
      (∀ n : ℕ, A_n_printed n * B ≠ δ • (B * A_n_printed n ^ 2)) ∧
      ¬ Tendsto A_n_printed atTop (𝓝 Atilde) := by
  intro α β α₁ β₁ ω δ θA4 θB2 θ σ₁ σ₂ A B Atilde A_n_printed
  have hσ₁ : σ₁ ≠ 0 := by rw [show σ₁ = Real.pi / 2 from trigSigma1_zero_pi]; positivity
  have hσ₂ : σ₂ ≠ 0 := by rw [show σ₂ = Real.pi / 2 from trigSigma2_zero_pi]; positivity
  have hθ : Tendsto θ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsign : A * B - B * A ≠ trigKernelCLM 2 α β α₁ β₁ ω 0 0 0 (θA4 * σ₂ * θB2) := by
    intro h
    rw [fam6_commutator le_rfl le_rfl orth_zero_pi, ← sub_eq_zero, ← trigKernelCLM_sub,
      trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    exact hσ₂ (by linarith [h.2.2.2])
  have hAn_cov : ∀ n : ℕ, A_n_printed n * B ≠ δ • (B * A_n_printed n ^ 2) := by
    intro n h; dsimp only [A_n_printed, B] at h
    rw [fam6OpB_def, sq, trigKernelCLM_mul le_rfl le_rfl orth_zero_pi,
      trigKernelCLM_mul le_rfl le_rfl orth_zero_pi, trigKernelCLM_mul le_rfl le_rfl orth_zero_pi,
      ← trigKernelCLM_smul, ← sub_eq_zero, ← trigKernelCLM_sub,
      trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    have h4' : 2 * θ n * σ₂ = 0 := by
      have : 0 - δ * (θB2 * ((-(θ n) * (1 / (δ * σ₁)) * σ₁ +
          1 / (δ * σ₂) * -(θ n) * σ₂) * σ₂)) = 2 * θ n * σ₂ := by
        dsimp only [δ, θB2]; field_simp [hσ₁, hσ₂]; ring
      linarith [h.2.2.2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by dsimp only [θ]; positivity)) hσ₂ h4'
  have hAn_lim : ¬ Tendsto A_n_printed atTop (𝓝 Atilde) := by
    intro hlim
    have hlim' : Tendsto A_n_printed atTop
        (𝓝 (trigKernelCLM 2 α β α₁ β₁ ω 0 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0)) :=
      tendsto_trigKernelCLM tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
        (by simpa only [neg_zero] using hθ.neg) Real.pi_pos.le Real.pi_pos.le
    have heq := tendsto_nhds_unique hlim' hlim; dsimp only [Atilde] at heq
    rw [fam6OpA_def, ← sub_eq_zero, ← trigKernelCLM_sub,
      trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at heq
    have h3' : 2 / σ₁ = 0 := by
      rw [show (1 / (δ * σ₁) - -(1 / (δ * σ₁))) = 2 / σ₁ by dsimp only [δ]; ring] at heq
      exact heq.2.2.1
    exact div_ne_zero two_ne_zero hσ₁ h3'
  exact ⟨Real.pi_pos, le_rfl, le_rfl, le_rfl, le_rfl, one_ne_zero, hσ₁, hσ₂,
    ⟨1, by field_simp [Real.pi_ne_zero]; ring⟩, hθ, hsign, hAn_cov, hAn_lim⟩

/-- Concrete counterexample on `Lp ℝ 2 volume` (`α₁ = 0`, `α = 0`, `β = π / 2`, `β₁ = π`,
`ω = 1`, `δ = 1`, `θA4 = 1`, `θB2 = 1`), satisfying `α₁ ≤ α` and `β ≤ β₁`, for which
`A * B ≠ δ • (B * A ^ 2)`. -/
theorem fam6_reversed_interval_counterexample :
    let α₁ : ℝ := 0; let β₁ : ℝ := Real.pi; let α : ℝ := 0; let β : ℝ := Real.pi / 2
    let ω : ℝ := 1; let δ : ℝ := 1; let θA4 : ℝ := 1; let θB2 : ℝ := 1
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    let A := fam6OpA 2 α β α₁ β₁ ω δ θA4; let B := fam6OpB 2 α β α₁ β₁ ω θB2
    α₁ < β₁ ∧ α₁ ≤ α ∧ β ≤ β₁ ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
      (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∧ A * B ≠ δ • (B * A ^ 2) := by
  intro α₁ β₁ α β ω δ θA4 θB2 σ₁ σ₂ A B
  have hσ₁ : σ₁ ≠ 0 := by rw [show σ₁ = Real.pi / 2 from trigSigma1_zero_pi]; positivity
  have hσ₂ : σ₂ ≠ 0 := by rw [show σ₂ = Real.pi / 2 from trigSigma2_zero_pi]; positivity
  have hne : A * B ≠ δ • (B * A ^ 2) := by
    intro h
    let x := (memLp_trigKernelLeft 2 0 Real.pi 1 1).toLp _
    let vSin := (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 0).toLp _
    let vCos := (memLp_trigKernelLeft 2 0 (Real.pi / 2) 1 1).toLp _
    have hIcc_hp : Set.Icc (0 : ℝ) (Real.pi / 2) ⊆ Set.Icc 0 Real.pi :=
      Set.Icc_subset_Icc_right halfPi_pos_lt_pi.2.le
    have hsin_sq_hp : trigSigma1 0 (Real.pi / 2) 1 = Real.pi / 4 := by
      rw [trigSigma1_eq halfPi_pos_lt_pi.1.le, ite_eq_right one_ne_zero,
        show (1 : ℝ) * (0 + Real.pi / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
    have hcos_sq_hp : trigSigma2 0 (Real.pi / 2) 1 = Real.pi / 4 := by
      rw [trigSigma2_eq_sub halfPi_pos_lt_pi.1.le, hsin_sq_hp]; ring
    have hsc_hp :
        ∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), Real.sin (1 * s) * Real.cos (1 * s) = 1 / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le halfPi_pos_lt_pi.1.le]
      simp only [one_mul, integral_sin_mul_cos₁, Real.sin_pi_div_two, Real.sin_zero]; norm_num
    have hqx_cos : integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.cos (1 * s)) x =
        Real.pi / 2 := by
      rw [integralPairing_halfPi_Icc_eq measurableSet_Icc Set.Subset.rfl]
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, ← sq, ← trigSigma2_def] using
        trigSigma2_zero_pi
    have hqx_sin : integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.sin (1 * s)) x = 0 := by
      rw [integralPairing_halfPi_Icc_eq measurableSet_Icc Set.Subset.rfl]; exact orth_zero_pi
    have hq_cos_vCos : integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.cos (1 * s)) vCos =
        Real.pi / 4 := by
      rw [integralPairing_halfPi_Icc_eq measurableSet_Icc hIcc_hp]
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, ← sq, ← trigSigma2_def] using
        hcos_sq_hp
    have hq_sin_vCos : integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.sin (1 * s)) vCos =
        1 / 2 := by rw [integralPairing_halfPi_Icc_eq measurableSet_Icc hIcc_hp]; exact hsc_hp
    have hBx : B x = (Real.pi / 2) • vCos := by
      dsimp only [B, fam6OpB]; rw [trigKernelCLM_halfPi_apply, hqx_cos, hqx_sin]; simp [θB2, vCos]
    have hAvCos : A vCos = (-1 / Real.pi) • vSin + (1 : ℝ) • vCos := by
      dsimp only [A, fam6OpA]
      rw [trigKernelCLM_halfPi_apply, hq_cos_vCos, hq_sin_vCos,
        show trigSigma1 α₁ β₁ ω = Real.pi / 2 from trigSigma1_zero_pi,
        show trigSigma2 α₁ β₁ ω = Real.pi / 2 from trigSigma2_zero_pi]
      dsimp only [δ, θA4]
      rw [show 0 * (Real.pi / 4) + -(1 / (1 * (Real.pi / 2))) * (1 / 2) = -1 / Real.pi by
            field_simp [Real.pi_ne_zero]; ring,
          show 1 / (1 * (Real.pi / 2)) * (Real.pi / 4) + 1 * (1 / 2) = 1 by
            field_simp [Real.pi_ne_zero]; ring]
    have hABx : (A * B) x = (-(1 / 2 : ℝ)) • vSin + (Real.pi / 2) • vCos := by
      rw [mul_apply_eq_comp, hBx, map_smul, hAvCos, smul_add, smul_smul, smul_smul,
        show (Real.pi / 2) * (-1 / Real.pi) = -(1 / 2) by field_simp [Real.pi_ne_zero], mul_one]
    let c := integralPairing volume (Set.Icc 0 Real.pi) (fun s ↦ Real.cos (1 * s)) ((A ^ 2) x)
    have hBA2x : (δ • (B * A ^ 2)) x = c • vCos := by
      rw [one_smul, mul_apply_eq_comp]; dsimp only [B, fam6OpB]
      rw [trigKernelCLM_halfPi_apply]; simp [θB2, c, vCos]
    have hx := DFunLike.congr_fun h x; rw [hABx, hBA2x] at hx
    let d : ℝ := Real.pi / 2 - c
    have hsub : (-(1 / 2 : ℝ)) • vSin + d • vCos = 0 := by
      simpa only [add_sub_assoc, ← sub_smul] using sub_eq_zero.2 hx
    have hsin_eq := integralPairing_halfPi_lin_comb_eq_zero (f := fun s ↦ Real.sin (1 * s))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      (fun _ ↦ Real.abs_sin_le_one _) hsub
    have hcos_eq := integralPairing_halfPi_lin_comb_eq_zero (f := fun s ↦ Real.cos (1 * s))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (fun _ ↦ Real.abs_cos_le_one _) hsub
    rw [show ∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), Real.sin (1 * s) * Real.sin (1 * s) =
        Real.pi / 4 from by simpa only [← sq, ← trigSigma1_def] using hsin_sq_hp,
      hsc_hp] at hsin_eq
    rw [show ∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), Real.cos (1 * s) * Real.sin (1 * s) =
        1 / 2 from by simpa only [mul_comm] using hsc_hp,
      show ∫ s in Set.Icc (0 : ℝ) (Real.pi / 2), Real.cos (1 * s) * Real.cos (1 * s) =
        Real.pi / 4 from by simpa only [← sq, ← trigSigma2_def] using hcos_sq_hp] at hcos_eq
    have hpi3 := Real.pi_gt_three; nlinarith
  exact ⟨Real.pi_pos, le_rfl, halfPi_pos_lt_pi.2.le, one_ne_zero, hσ₁, hσ₂,
    ⟨1, by field_simp [Real.pi_ne_zero]; ring⟩, hne⟩

end Family6

end Papers.arxiv_2305_09851
