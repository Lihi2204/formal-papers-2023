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
# Trigonometric Separable-Kernel Covariance Families (Theorems 6 and 7)

Formalization of the fifth and sixth trigonometric separable-kernel integral operator families from
Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.09851v1`, Section 4, Theorems 6 and 7) on
`Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞` uniformly).

## Main declarations

- **Fifth family** (unlabelled theorem, `main.tex:1694-1745`): `fam4OpA`, `fam4OpB`,
  `fam4OpA_def`, `fam4OpB_def`, `fam4_cov_rel`, `fam4_seq_cov_rels`, `fam4_commutator`,
  `coeFn_fam4_commutator`, `fam4_tendsto_zero`, `fam4_tendsto_inv`, `fam4_tendsto_B_zero`,
  `fam4_tendsto_seq_commutator`, `fam4ParamSet`, `mem_fam4ParamSet_iff`,
  `fam4_tendsto_commutator`, `fam4_tendsto_commutator_apply`, `fam4_nonvacuous_witness`.
- **Sixth family** (`\label{Proposition6Case2BSequencesNoncomutOpConvComutOp}`,
  `main.tex:1963-2003`): `fam5OpA`, `fam5OpB`, `fam5OpA_def`, `fam5OpB_def`, `fam5_cov_rel`,
  `fam5_seq_cov_rels`, `fam5_commutator`, `coeFn_fam5_commutator`, `fam5_tendsto_zero`,
  `fam5_tendsto_B_zero`, `fam5_tendsto_seq_commutator`, `fam5ParamSet`, `mem_fam5ParamSet_iff`,
  `fam5_tendsto_commutator`, `fam5_tendsto_commutator_apply`, `fam5_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Shared private helpers -/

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

/-! ### Section 1: Fifth trigonometric family (`fam4`) -/

section Family4

/-- Bounded linear integral operator `A` of the fifth trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam4OpA (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θA1 θA2 δ : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω θA1 θA2
    (δ * θA2 ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω) 0

/-- Bounded linear integral operator `B` of the fifth trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam4OpB (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB1 : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω θB1 0 0 0

theorem fam4OpA_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θA1 θA2 δ : ℝ) :
    fam4OpA p α β α₁ β₁ ω θA1 θA2 δ = trigKernelCLM p α β α₁ β₁ ω θA1 θA2
      (δ * θA2 ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω) 0 := rfl

theorem fam4OpB_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB1 : ℝ) :
    fam4OpB p α β α₁ β₁ ω θB1 = trigKernelCLM p α β α₁ β₁ ω θB1 0 0 0 := rfl

/-- Monomial covariance relation `A * B = δ • (B * A ^ 2)` for `fam4OpA` and `fam4OpB`. -/
theorem fam4_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (θA1 θA2 θB1 δ : ℝ) :
    fam4OpA p α β α₁ β₁ ω θA1 θA2 δ * fam4OpB p α β α₁ β₁ ω θB1 =
      δ • (fam4OpB p α β α₁ β₁ ω θB1 * fam4OpA p α β α₁ β₁ ω θA1 θA2 δ ^ 2) := by
  rw [sq, fam4OpA_def, fam4OpB_def, trigKernelCLM_mul (p := p) hα hβ h_orth,
    trigKernelCLM_mul (p := p) hα hβ h_orth, trigKernelCLM_mul (p := p) hα hβ h_orth,
    ← trigKernelCLM_smul]
  congr 1 <;> · field_simp [hσ₁]; ring

/-- Sequence covariance relations `A_n * B = δ • (B * A_n ^ 2)`, `A_n * B_n = δ • (B_n * A_n ^ 2)`,
and `A * B_n = δ • (B_n * A ^ 2)` for `fam4`. -/
theorem fam4_seq_cov_rels {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (θA1 θA2 θB1 δ : ℝ) (θ ς : ℕ → ℝ) (n : ℕ) :
    (fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ * fam4OpB p α β α₁ β₁ ω θB1 =
      δ • (fam4OpB p α β α₁ β₁ ω θB1 * fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ ^ 2)) ∧
    (fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ * fam4OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam4OpB p α β α₁ β₁ ω (ς n) * fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ ^ 2)) ∧
    (fam4OpA p α β α₁ β₁ ω θA1 θA2 δ * fam4OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam4OpB p α β α₁ β₁ ω (ς n) * fam4OpA p α β α₁ β₁ ω θA1 θA2 δ ^ 2)) :=
  ⟨fam4_cov_rel hα hβ h_orth hσ₁ θA1 (θ n) θB1 δ, fam4_cov_rel hα hβ h_orth hσ₁ θA1 (θ n) (ς n) δ,
   fam4_cov_rel hα hβ h_orth hσ₁ θA1 θA2 (ς n) δ⟩

/-- Exact commutator formula for `fam4OpA` and `fam4OpB`. -/
theorem fam4_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (θA1 θA2 θB1 δ : ℝ) :
    fam4OpA p α β α₁ β₁ ω θA1 θA2 δ * fam4OpB p α β α₁ β₁ ω θB1 -
        fam4OpB p α β α₁ β₁ ω θB1 * fam4OpA p α β α₁ β₁ ω θA1 θA2 δ =
      trigKernelCLM p α β α₁ β₁ ω
        (θA2 * trigSigma2 α₁ β₁ ω * θB1 * (δ * θA2 * trigSigma2 α₁ β₁ ω - 1)) 0 0 0 := by
  rw [fam4OpA_def, fam4OpB_def, trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> · field_simp [hσ₁]; ring

/-- Almost-everywhere integral representation of the `fam4` commutator. -/
theorem coeFn_fam4_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (θA1 θA2 θB1 δ : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (fam4OpA p α β α₁ β₁ ω θA1 θA2 δ * fam4OpB p α β α₁ β₁ ω θB1 -
        fam4OpB p α β α₁ β₁ ω θB1 * fam4OpA p α β α₁ β₁ ω θA1 θA2 δ) x =ᵐ[volume]
      fun t ↦ θA2 * trigSigma2 α₁ β₁ ω * θB1 * (δ * θA2 * trigSigma2 α₁ β₁ ω - 1) *
        ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.sin (ω * t) * Real.cos (ω * s) * x s := by
  rw [fam4_commutator hα hβ h_orth hσ₁]
  filter_upwards [coeFn_trigKernelCLM x] with t ht
  rw [ht, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun s ↦ by ring)

private theorem fam4_tendsto_A_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) {θA1 δ : ℝ} {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun n ↦ fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ) atTop
      (𝓝 (trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0)) := by
  have h3 : Tendsto (fun n ↦ δ * (θ n) ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω)
      atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_div] using (((hθ.pow 2).const_mul δ).mul_const (trigSigma2 α₁ β₁ ω ^ 2)).div_const _
  exact tendsto_trigKernelCLM tendsto_const_nhds hθ h3 tendsto_const_nhds hαβ hα₁β₁

private theorem fam4_tendsto_A_inv {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) {θA1 δ : ℝ}
    (hδ : δ ≠ 0) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 (1 / (δ * trigSigma2 α₁ β₁ ω)))) :
    Tendsto (fun n ↦ fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ) atTop
      (𝓝 (trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω))
        (1 / (δ * trigSigma1 α₁ β₁ ω)) 0)) := by
  have h3 : Tendsto (fun n ↦ δ * (θ n) ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω)
      atTop (𝓝 (1 / (δ * trigSigma1 α₁ β₁ ω))) := by
    have hlim := (((hθ.pow 2).const_mul δ).mul_const (trigSigma2 α₁ β₁ ω ^ 2)).div_const
      (trigSigma1 α₁ β₁ ω)
    rwa [show δ * (1 / (δ * trigSigma2 α₁ β₁ ω)) ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 /
        trigSigma1 α₁ β₁ ω = 1 / (δ * trigSigma1 α₁ β₁ ω) by field_simp [hδ, hσ₂]] at hlim
  exact tendsto_trigKernelCLM tendsto_const_nhds hθ h3 tendsto_const_nhds hαβ hα₁β₁

/-- If `θ n → 0`, then `A_n → Ā` in norm, `A_n * B - B * A_n → 0`, and `Ā * B = B * Ā`. -/
theorem fam4_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hα₁β₁ : α₁ ≤ β₁)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 θB1 δ : ℝ} {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    let A_n := fun n ↦ fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ; let B := fam4OpB p α β α₁ β₁ ω θB1
    let Abar := trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0
    Tendsto A_n atTop (𝓝 Abar) ∧
      Tendsto (fun n ↦ A_n n * B - B * A_n n) atTop (𝓝 0) ∧ Abar * B = B * Abar := by
  intro A_n B Abar
  have hA := fam4_tendsto_A_zero (p := p) (ω := ω) (θA1 := θA1) (δ := δ)
    (hα.trans (hα₁β₁.trans hβ)) hα₁β₁ hθ
  have hcomm : Abar * B = B * Abar := by
    dsimp only [Abar, B]; rw [← sub_eq_zero, fam4OpB_def, trigKernelCLM_commutator hα hβ h_orth]
    simp
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 hcomm, hcomm⟩

/-- If `θ n → 1 / (δ * σ₂)`, then `A_n → Ã` in norm, `A_n * B - B * A_n → 0`, and
`Ã * B = B * Ã`. -/
theorem fam4_tendsto_inv {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {θA1 θB1 δ : ℝ} (hδ : δ ≠ 0)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 (1 / (δ * trigSigma2 α₁ β₁ ω)))) :
    let A_n := fun n ↦ fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ; let B := fam4OpB p α β α₁ β₁ ω θB1
    let Atilde := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω))
      (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    Tendsto A_n atTop (𝓝 Atilde) ∧
      Tendsto (fun n ↦ A_n n * B - B * A_n n) atTop (𝓝 0) ∧ Atilde * B = B * Atilde := by
  intro A_n B Atilde
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hA := fam4_tendsto_A_inv (p := p) (ω := ω) (θA1 := θA1)
    (hα.trans (hα₁β₁.trans hβ)) hα₁β₁ hσ₂ hδ hθ
  have hcomm : Atilde * B = B * Atilde := by
    dsimp only [Atilde, B]
    rw [← sub_eq_zero, fam4OpB_def, trigKernelCLM_commutator hα hβ h_orth,
      ← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    congr 1 <;> · field_simp [hσ₁, hσ₂]; ring
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 hcomm, hcomm⟩

/-- If `ς n → 0`, then `B_n → 0` in operator norm and `A * B_n - B_n * A → 0`. -/
theorem fam4_tendsto_B_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (θA1 θA2 δ : ℝ) {ς : ℕ → ℝ} (hς : Tendsto ς atTop (𝓝 0)) :
    let A := fam4OpA p α β α₁ β₁ ω θA1 θA2 δ
    let B_n := fun n ↦ fam4OpB p α β α₁ β₁ ω (ς n)
    Tendsto B_n atTop (𝓝 0) ∧ Tendsto (fun n ↦ A * B_n n - B_n n * A) atTop (𝓝 0) := by
  have hB : Tendsto (fun n ↦ fam4OpB p α β α₁ β₁ ω (ς n)) atTop (𝓝 0) := by
    rw [← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    exact tendsto_trigKernelCLM hς tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hαβ
      hα₁β₁
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 (by simp)⟩

/-- If `θ n → 0` or `θ n → 1 / (δ * σ₂)`, and `ς n → 0`, then `A_n * B_n - B_n * A_n → 0`. -/
theorem fam4_tendsto_seq_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) {θ ς : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0) ∨ Tendsto θ atTop (𝓝 (1 / (δ * trigSigma2 α₁ β₁ ω))))
    (hς : Tendsto ς atTop (𝓝 0)) :
    Tendsto (fun n ↦ fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ * fam4OpB p α β α₁ β₁ ω (ς n) -
      fam4OpB p α β α₁ β₁ ω (ς n) * fam4OpA p α β α₁ β₁ ω θA1 (θ n) δ) atTop (𝓝 0) := by
  have hB := (fam4_tendsto_B_zero (p := p) (ω := ω) hαβ hα₁β₁ 0 0 0 hς).1
  rcases hθ with h0 | hinv
  · exact (tendsto_commutator_zero_iff_commute
      (fam4_tendsto_A_zero hαβ hα₁β₁ h0) hB).2 (by simp)
  · exact (tendsto_commutator_zero_iff_commute
      (fam4_tendsto_A_inv hαβ hα₁β₁ hσ₂ hδ hinv) hB).2 (by simp)

/-- Parameter domain `Λ ⊆ ℝ¹¹` for the fifth trigonometric family, ordered as
`(θ_{A,1}, θ_{A,2}, θ_{B,1}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam4ParamSet : Set (Fin 11 → ℝ) :=
  {u | u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
    (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
    u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0}

@[simp]
theorem mem_fam4ParamSet_iff {u : Fin 11 → ℝ} :
    u ∈ fam4ParamSet ↔ u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
      (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
      u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0 := Iff.rfl

/-- Parameter-space operator-norm convergence of `A(u) * B(u) - B(u) * A(u)` on `fam4ParamSet`. -/
theorem fam4_tendsto_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 11 → ℝ}
    (hlim : Tendsto (fun u : Fin 11 → ℝ ↦
        u 1 * u 8 * u 2 * (u 9 * u 1 * u 8 - 1) * trigNormScale p (u 5) (u 6) (u 3) (u 4))
      (𝓝[fam4ParamSet] u₀) (𝓝 0)) :
    Tendsto (fun u : Fin 11 → ℝ ↦
        fam4OpA p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (u 9) *
          fam4OpB p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) -
        fam4OpB p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) *
          fam4OpA p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (u 9))
      (𝓝[fam4ParamSet] u₀) (𝓝 0) := by
  refine tendsto_param_of_single_coeff_bound hlim fun u hu ↦ ?_
  rcases mem_fam4ParamSet_iff.1 hu with ⟨_, hα, hβ, h_orth, hσ₁eq, hσ₁ne, hσ₂eq, _⟩
  have hσ₁ : trigSigma1 (u 3) (u 4) (u 10) ≠ 0 := hσ₁eq ▸ hσ₁ne
  have h34 : u 3 ≤ u 4 := (lt_of_trigSigma1_ne_zero hσ₁).le
  have h56 : u 5 ≤ u 6 := hα.trans (h34.trans hβ)
  have hσ₂ : trigSigma2 (u 3) (u 4) (u 10) = u 8 := by rw [trigSigma2_eq_sub h34, ← hσ₁eq, ← hσ₂eq]
  refine ⟨h56, h34, ?_⟩
  rw [fam4_commutator hα hβ h_orth hσ₁, hσ₂]
  simpa only [abs_zero, add_zero] using norm_trigKernelCLM_le (p := p) (ω := u 10)
    (θ₁ := u 1 * u 8 * u 2 * (u 9 * u 1 * u 8 - 1)) (θ₂ := 0) (θ₃ := 0) (θ₄ := 0) h56 h34

/-- Pointwise `L^p(ℝ)` convergence `‖(A(u) * B(u) - B(u) * A(u)) x‖ → 0` on `fam4ParamSet`. -/
theorem fam4_tendsto_commutator_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 11 → ℝ}
    (hlim : Tendsto (fun u : Fin 11 → ℝ ↦
        u 1 * u 8 * u 2 * (u 9 * u 1 * u 8 - 1) * trigNormScale p (u 5) (u 6) (u 3) (u 4))
      (𝓝[fam4ParamSet] u₀) (𝓝 0)) (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u : Fin 11 → ℝ ↦ ‖(fam4OpA p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (u 9) *
        fam4OpB p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) -
        fam4OpB p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) *
        fam4OpA p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (u 9)) x‖)
      (𝓝[fam4ParamSet] u₀) (𝓝 0) :=
  tendsto_clm_apply_zero (fam4_tendsto_commutator hlim) x

/-- Concrete non-vacuity witness on `L²(ℝ)` (`[0, π]`, `ω = 1`, `δ = 1`, `θ_{A,1} = 1`,
`θ_{A,2} = 2`, `θ_{B,1} = 1`) satisfying `u ∈ fam4ParamSet`, `A ≠ 0`, `B ≠ 0`,
`A * B = (1 : ℝ) • (B * A ^ 2)`, and `A * B ≠ B * A`. -/
theorem fam4_nonvacuous_witness :
    let u : Fin 11 → ℝ := ![1, 2, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let A := fam4OpA 2 0 Real.pi 0 Real.pi 1 1 2 1
    let B := fam4OpB 2 0 Real.pi 0 Real.pi 1 1
    u ∈ fam4ParamSet ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = (1 : ℝ) • (B * A ^ 2) ∧ A * B ≠ B * A := by
  intro u A B
  have hσ₁ : trigSigma1 0 Real.pi 1 ≠ 0 := by rw [trigSigma1_zero_pi]; positivity
  have hσ₂ : trigSigma2 0 Real.pi 1 ≠ 0 := by rw [trigSigma2_zero_pi]; positivity
  have hu : u ∈ fam4ParamSet := by
    simp only [mem_fam4ParamSet_iff, u, Matrix.cons_val]
    exact ⟨one_ne_zero, le_rfl, le_rfl, orth_zero_pi, trigSigma1_zero_pi.symm, by positivity,
      by ring, by positivity⟩
  have hA : A ≠ 0 := by
    intro h; dsimp only [A] at h
    rw [fam4OpA_def, trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    exact one_ne_zero h.1
  have hB : B ≠ 0 := by
    intro h; dsimp only [B] at h
    rw [fam4OpB_def, trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    exact one_ne_zero h.1
  have hAB_ne : A * B ≠ B * A := by
    rw [← sub_ne_zero, fam4_commutator le_rfl le_rfl orth_zero_pi hσ₁, ne_eq,
      trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂]
    intro h
    have hcoeff : 2 * trigSigma2 0 Real.pi 1 * 1 * (1 * 2 * trigSigma2 0 Real.pi 1 - 1) ≠ 0 := by
      rw [trigSigma2_zero_pi]
      have hpi3 := Real.pi_gt_three
      nlinarith
    exact hcoeff h.1
  exact ⟨hu, hA, hB, fam4_cov_rel le_rfl le_rfl orth_zero_pi hσ₁ 1 2 1 1, hAB_ne⟩

end Family4

/-! ### Section 2: Sixth trigonometric family (`fam5`) -/

section Family5

/-- Bounded linear integral operator `A` of the sixth trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam5OpA (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω δ θA4 : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω 0
    (1 / (δ * trigSigma2 α₁ β₁ ω)) (1 / (δ * trigSigma1 α₁ β₁ ω)) θA4

/-- Bounded linear integral operator `B` of the sixth trigonometric family on `L^p(ℝ)`. -/
@[expose]
noncomputable def fam5OpB (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB2 : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  trigKernelCLM p α β α₁ β₁ ω 0 θB2
    (2 * trigSigma2 α₁ β₁ ω * θB2 / trigSigma1 α₁ β₁ ω) 0

theorem fam5OpA_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω δ θA4 : ℝ) :
    fam5OpA p α β α₁ β₁ ω δ θA4 = trigKernelCLM p α β α₁ β₁ ω 0
      (1 / (δ * trigSigma2 α₁ β₁ ω)) (1 / (δ * trigSigma1 α₁ β₁ ω)) θA4 := rfl

theorem fam5OpB_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θB2 : ℝ) :
    fam5OpB p α β α₁ β₁ ω θB2 = trigKernelCLM p α β α₁ β₁ ω 0 θB2
      (2 * trigSigma2 α₁ β₁ ω * θB2 / trigSigma1 α₁ β₁ ω) 0 := rfl

/-- Monomial covariance relation `A * B = δ • (B * A ^ 2)` for `fam5OpA` and `fam5OpB`. -/
theorem fam5_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) (θA4 θB2 : ℝ) :
    fam5OpA p α β α₁ β₁ ω δ θA4 * fam5OpB p α β α₁ β₁ ω θB2 =
      δ • (fam5OpB p α β α₁ β₁ ω θB2 * fam5OpA p α β α₁ β₁ ω δ θA4 ^ 2) := by
  rw [fam5OpA_def, fam5OpB_def, sq, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul]
  congr 1 <;> · field_simp [hδ, hσ₁, hσ₂]; ring

/-- Sequence covariance relations `A_n * B = δ • (B * A_n ^ 2)`, `A_n * B_n = δ • (B_n * A_n ^ 2)`,
and `A * B_n = δ • (B_n * A ^ 2)` for `fam5`. -/
theorem fam5_seq_cov_rels {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) (θA4 θB2 : ℝ) (θ ς : ℕ → ℝ) (n : ℕ) :
    (fam5OpA p α β α₁ β₁ ω δ (θ n) * fam5OpB p α β α₁ β₁ ω θB2 =
      δ • (fam5OpB p α β α₁ β₁ ω θB2 * fam5OpA p α β α₁ β₁ ω δ (θ n) ^ 2)) ∧
    (fam5OpA p α β α₁ β₁ ω δ (θ n) * fam5OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam5OpB p α β α₁ β₁ ω (ς n) * fam5OpA p α β α₁ β₁ ω δ (θ n) ^ 2)) ∧
    (fam5OpA p α β α₁ β₁ ω δ θA4 * fam5OpB p α β α₁ β₁ ω (ς n) =
      δ • (fam5OpB p α β α₁ β₁ ω (ς n) * fam5OpA p α β α₁ β₁ ω δ θA4 ^ 2)) :=
  ⟨fam5_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ (θ n) θB2, fam5_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ (θ n) (ς n),
   fam5_cov_rel hα hβ h_orth hσ₁ hσ₂ hδ θA4 (ς n)⟩

/-- Exact commutator formula for `fam5OpA` and `fam5OpB`. -/
theorem fam5_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (δ θA4 θB2 : ℝ) :
    fam5OpA p α β α₁ β₁ ω δ θA4 * fam5OpB p α β α₁ β₁ ω θB2 -
        fam5OpB p α β α₁ β₁ ω θB2 * fam5OpA p α β α₁ β₁ ω δ θA4 =
      trigKernelCLM p α β α₁ β₁ ω 0 0 0 (θA4 * trigSigma2 α₁ β₁ ω * θB2) := by
  rw [fam5OpA_def, fam5OpB_def, trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> · field_simp [hσ₁]; ring

/-- Almost-everywhere integral representation of the `fam5` commutator. -/
theorem coeFn_fam5_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (δ θA4 θB2 : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (fam5OpA p α β α₁ β₁ ω δ θA4 * fam5OpB p α β α₁ β₁ ω θB2 -
        fam5OpB p α β α₁ β₁ ω θB2 * fam5OpA p α β α₁ β₁ ω δ θA4) x =ᵐ[volume]
      fun t ↦ θA4 * trigSigma2 α₁ β₁ ω * θB2 *
        ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.cos (ω * t) * Real.sin (ω * s) * x s := by
  rw [fam5_commutator hα hβ h_orth hσ₁]
  filter_upwards [coeFn_trigKernelCLM x] with t ht
  rw [ht, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun s ↦ by ring)

/-- If `θ n → 0`, then `A_n → Ã` in norm, `A_n * B - B * A_n → 0`, and `Ã * B = B * Ã`. -/
theorem fam5_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (δ θB2 : ℝ) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    let A_n := fun n ↦ fam5OpA p α β α₁ β₁ ω δ (θ n)
    let B := fam5OpB p α β α₁ β₁ ω θB2
    let Atilde := fam5OpA p α β α₁ β₁ ω δ 0
    Tendsto A_n atTop (𝓝 Atilde) ∧
      Tendsto (fun n ↦ A_n n * B - B * A_n n) atTop (𝓝 0) ∧ Atilde * B = B * Atilde := by
  intro A_n B Atilde
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hA : Tendsto A_n atTop (𝓝 Atilde) := tendsto_trigKernelCLM tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds hθ (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : Atilde * B = B * Atilde := by
    rw [← sub_eq_zero, fam5_commutator hα hβ h_orth hσ₁]; simp [trigKernelCLM_zero]
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 hcomm, hcomm⟩

/-- If `ς n → 0`, then `B_n → 0` in operator norm and `A * B_n - B_n * A → 0`. -/
theorem fam5_tendsto_B_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (δ θA4 : ℝ) {ς : ℕ → ℝ} (hς : Tendsto ς atTop (𝓝 0)) :
    let A := fam5OpA p α β α₁ β₁ ω δ θA4
    let B_n := fun n ↦ fam5OpB p α β α₁ β₁ ω (ς n)
    Tendsto B_n atTop (𝓝 0) ∧ Tendsto (fun n ↦ A * B_n n - B_n n * A) atTop (𝓝 0) := by
  have hB : Tendsto (fun n ↦ fam5OpB p α β α₁ β₁ ω (ς n)) atTop (𝓝 0) := by
    simp only [fam5OpB_def]
    rw [← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    have h3 : Tendsto (fun n ↦ 2 * trigSigma2 α₁ β₁ ω * ς n / trigSigma1 α₁ β₁ ω)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div] using (hς.const_mul (2 * trigSigma2 α₁ β₁ ω)).div_const _
    exact tendsto_trigKernelCLM tendsto_const_nhds hς h3 tendsto_const_nhds hαβ hα₁β₁
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 (by simp)⟩

/-- If `θ n → 0` and `ς n → 0`, then `A_n * B_n - B_n * A_n → 0`. -/
theorem fam5_tendsto_seq_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (δ : ℝ) {θ ς : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0)) (hς : Tendsto ς atTop (𝓝 0)) :
    Tendsto (fun n ↦ fam5OpA p α β α₁ β₁ ω δ (θ n) * fam5OpB p α β α₁ β₁ ω (ς n) -
      fam5OpB p α β α₁ β₁ ω (ς n) * fam5OpA p α β α₁ β₁ ω δ (θ n)) atTop (𝓝 0) :=
  (tendsto_commutator_zero_iff_commute
    (tendsto_trigKernelCLM tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hθ hαβ hα₁β₁)
    (fam5_tendsto_B_zero hαβ hα₁β₁ 0 0 hς).1).2 (by simp)

/-- Parameter domain `Λ ⊆ ℝ¹⁰` for the sixth trigonometric family, ordered as
`(θ_{A,4}, θ_{B,2}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam5ParamSet : Set (Fin 10 → ℝ) :=
  {u | u 8 ≠ 0 ∧ u 4 ≤ u 2 ∧ u 3 ≤ u 5 ∧
    (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) ∧
    u 6 = trigSigma1 (u 2) (u 3) (u 9) ∧ u 6 ≠ 0 ∧ u 7 = u 3 - u 2 - u 6 ∧ u 7 ≠ 0}

@[simp]
theorem mem_fam5ParamSet_iff {u : Fin 10 → ℝ} :
    u ∈ fam5ParamSet ↔ u 8 ≠ 0 ∧ u 4 ≤ u 2 ∧ u 3 ≤ u 5 ∧
      (∫ s in Set.Icc (u 2) (u 3), Real.sin (u 9 * s) * Real.cos (u 9 * s) = 0) ∧
      u 6 = trigSigma1 (u 2) (u 3) (u 9) ∧ u 6 ≠ 0 ∧ u 7 = u 3 - u 2 - u 6 ∧ u 7 ≠ 0 := Iff.rfl

private theorem fam5_tendsto_commutator_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set (Fin 10 → ℝ)}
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

/-- Parameter-space operator-norm convergence of `A(u) * B(u) - B(u) * A(u)` on `fam5ParamSet`. -/
theorem fam5_tendsto_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 10 → ℝ}
    (hlim : Tendsto (fun u : Fin 10 → ℝ ↦
        u 0 * u 7 * u 1 * trigNormScale p (u 4) (u 5) (u 2) (u 3)) (𝓝[fam5ParamSet] u₀) (𝓝 0)) :
    Tendsto (fun u : Fin 10 → ℝ ↦
        fam5OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0) *
          fam5OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) -
        fam5OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) *
          fam5OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0))
      (𝓝[fam5ParamSet] u₀) (𝓝 0) :=
  fam5_tendsto_commutator_aux
    (fun _ hu ↦ let ⟨_, h1, h2, h3, h4, h5, h6, _⟩ := mem_fam5ParamSet_iff.1 hu
      ⟨h1, h2, h3, h4, h5, h6⟩)
    (fun u hα hβ h_orth hσ₁ ↦ ⟨u 0 * trigSigma2 (u 2) (u 3) (u 9) * u 1, rfl,
      fam5_commutator hα hβ h_orth hσ₁ (u 8) (u 0) (u 1)⟩) hlim

/-- Pointwise `L^p(ℝ)` convergence `‖(A(u) * B(u) - B(u) * A(u)) x‖ → 0` on `fam5ParamSet`. -/
theorem fam5_tendsto_commutator_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 10 → ℝ}
    (hlim : Tendsto (fun u : Fin 10 → ℝ ↦
        u 0 * u 7 * u 1 * trigNormScale p (u 4) (u 5) (u 2) (u 3)) (𝓝[fam5ParamSet] u₀) (𝓝 0))
    (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u : Fin 10 → ℝ ↦ ‖(fam5OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0) *
        fam5OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) -
        fam5OpB p (u 4) (u 5) (u 2) (u 3) (u 9) (u 1) *
        fam5OpA p (u 4) (u 5) (u 2) (u 3) (u 9) (u 8) (u 0)) x‖)
      (𝓝[fam5ParamSet] u₀) (𝓝 0) :=
  tendsto_clm_apply_zero (fam5_tendsto_commutator hlim) x

/-- Concrete non-vacuity witness on `L²(ℝ)` (`[0, π]`, `ω = 1`, `δ = 1`, `θ_{A,4} = 1`,
`θ_{B,2} = 1`) satisfying `u ∈ fam5ParamSet`, `A ≠ 0`, `B ≠ 0`,
`A * B = (1 : ℝ) • (B * A ^ 2)`, and `A * B ≠ B * A`. -/
theorem fam5_nonvacuous_witness :
    let u : Fin 10 → ℝ := ![1, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let A := fam5OpA 2 0 Real.pi 0 Real.pi 1 1 1
    let B := fam5OpB 2 0 Real.pi 0 Real.pi 1 1
    u ∈ fam5ParamSet ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = (1 : ℝ) • (B * A ^ 2) ∧ A * B ≠ B * A := by
  intro u A B
  have hσ₁ : trigSigma1 0 Real.pi 1 ≠ 0 := by rw [trigSigma1_zero_pi]; positivity
  have hσ₂ : trigSigma2 0 Real.pi 1 ≠ 0 := by rw [trigSigma2_zero_pi]; positivity
  have hu : u ∈ fam5ParamSet := by
    simp only [mem_fam5ParamSet_iff, u, Matrix.cons_val]
    exact ⟨one_ne_zero, le_rfl, le_rfl, orth_zero_pi, trigSigma1_zero_pi.symm, by positivity,
      by ring, by positivity⟩
  have hA : A ≠ 0 := by
    intro h; dsimp only [A] at h
    rw [fam5OpA_def, trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    exact one_ne_zero h.2.2.2
  have hB : B ≠ 0 := by
    intro h; dsimp only [B] at h
    rw [fam5OpB_def, trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂] at h
    exact one_ne_zero h.2.1
  have hAB_ne : A * B ≠ B * A := by
    rw [← sub_ne_zero, fam5_commutator le_rfl le_rfl orth_zero_pi hσ₁, ne_eq,
      trigKernelCLM_eq_zero_iff le_rfl le_rfl orth_zero_pi hσ₁ hσ₂]
    intro h
    exact mul_ne_zero (mul_ne_zero one_ne_zero hσ₂) one_ne_zero h.2.2.2
  exact ⟨hu, hA, hB, fam5_cov_rel le_rfl le_rfl orth_zero_pi hσ₁ hσ₂ one_ne_zero 1 1, hAB_ne⟩

end Family5

end Papers.arxiv_2305_09851
