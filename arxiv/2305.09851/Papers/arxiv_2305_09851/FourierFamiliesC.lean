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

/-!
# Third and Fourth Trigonometric Separable-Kernel Operator Families

Formalization of the third and fourth trigonometric separable-kernel operator families on
`Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`) from Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.09851v1`, Section 4, Theorems 4 and 5), including the repaired limit statement and
compiling `L²(ℝ)` counterexample for the third family and the sign-corrected `A_n` formula for
the fourth family.

## Main declarations

- Third family (`Papers.«arxiv-2305.09851»`): `fam2_cov_rel`, `fam2_seq_right_cov_rel`,
  `fam2_commutator`, `coeFn_fam2_commutator`, `fam2_tendsto_right`, `fam2ParamSet`,
  `mem_fam2ParamSet_iff`, `fam2_tendsto_commutator_param`, `fam2_printed_Btilde_counterexample`.
- Fourth family (`Papers.«arxiv-2305.09851»`): `fam3_cov_rel`, `fam3_seq_cov_rels`,
  `fam3_commutator`, `coeFn_fam3_commutator`, `fam3_tendsto_left`, `fam3_tendsto_right`,
  `fam3_tendsto_both`, `fam3ParamSet`, `mem_fam3ParamSet_iff`, `fam3_tendsto_commutator_param`,
  `fam3_nonvacuous_witness`.

## Source correspondence (`arXiv:2305.09851v1`)

- `Proposition2ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1318-1359`): `fam2_*`.
- `Proposition3ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1469-1520`): `fam3_*`.

## Formalization notes (`arXiv:2305.09851v1`)

- `Proposition2ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1347`): limit kernel omits
  `+ θ_{B,3} sin(ωt) sin(ωs)` (`fam2_printed_Btilde_counterexample`).
- `Proposition3ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1484`): missing `+` before
  `1 / (δ * σ₂)` in `A_n`, restored here.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: Private helpers -/

private theorem lt_of_trigSigma1_ne_zero {α₁ β₁ ω : ℝ}
    (h : trigSigma1 α₁ β₁ ω ≠ 0) : α₁ < β₁ := by
  by_contra hle; rw [not_lt] at hle; apply h; rw [trigSigma1_def]
  rw [Measure.restrict_eq_zero.2 (by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith),
    integral_zero_measure]

private theorem trig_param_data {α β α₁ β₁ ω σ₁ σ₂ : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hσ₁_eq : σ₁ = trigSigma1 α₁ β₁ ω) (hσ₁_ne : σ₁ ≠ 0)
    (hσ₂_eq : σ₂ = β₁ - α₁ - σ₁) : (α₁ ≤ β₁ ∧ α ≤ β) ∧ σ₂ = trigSigma2 α₁ β₁ ω := by
  have hlt : α₁ < β₁ := lt_of_trigSigma1_ne_zero (hσ₁_eq ▸ hσ₁_ne)
  exact ⟨⟨hlt.le, hα.trans (hlt.le.trans hβ)⟩, by rw [trigSigma2_eq_sub hlt.le, ← hσ₁_eq, hσ₂_eq]⟩

private theorem coeFn_trigKernelCLM_sinCos {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω c : ℝ}
    (x : Lp ℝ p (volume : Measure ℝ)) :
    trigKernelCLM p α β α₁ β₁ ω c 0 0 0 x =ᵐ[volume] fun t ↦
      c * ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        Real.sin (ω * t) * Real.cos (ω * s) * x s := by
  filter_upwards [coeFn_trigKernelCLM (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁)
    (ω := ω) (θ₁ := c) (θ₂ := 0) (θ₃ := 0) (θ₄ := 0) x] with t ht
  rw [ht, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private theorem tendsto_norm_apply_zero_of_tendsto {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [TopologicalSpace ι] {Λ : Set ι} {u₀ : ι}
    {T : ι → Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    (hT : Tendsto T (𝓝[Λ] u₀) (𝓝 0)) (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u ↦ ‖T u x‖) (𝓝[Λ] u₀) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ContinuousLinearMap.le_opNorm _ x) ?_
  simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.1 hT).mul_const ‖x‖

private theorem tendsto_trigKernelCLM_first_of_mem {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [TopologicalSpace ι] {Λ : Set ι} {u₀ : ι} {α β α₁ β₁ ω c : ι → ℝ}
    {T : ι → Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    (hT : ∀ u ∈ Λ, T u = trigKernelCLM p (α u) (β u) (α₁ u) (β₁ u) (ω u) (c u) 0 0 0)
    (hbounds : ∀ u ∈ Λ, α₁ u ≤ β₁ u ∧ α u ≤ β u)
    (hlim : Tendsto (fun u ↦ c u * trigNormScale p (α u) (β u) (α₁ u) (β₁ u))
      (𝓝[Λ] u₀) (𝓝 0)) :
    Tendsto T (𝓝[Λ] u₀) (𝓝 0) ∧
      ∀ x : Lp ℝ p (volume : Measure ℝ), Tendsto (fun u ↦ ‖T u x‖) (𝓝[Λ] u₀) (𝓝 0) := by
  have hop : Tendsto T (𝓝[Λ] u₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun u ↦ |c u * trigNormScale p (α u) (β u) (α₁ u) (β₁ u)|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [abs_zero] using hlim.abs)
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    rw [hT u hu]
    refine (norm_trigKernelCLM_le (hbounds u hu).2 (hbounds u hu).1).trans_eq ?_
    rw [abs_zero, add_zero, add_zero, add_zero, abs_mul,
      abs_of_nonneg (trigNormScale_nonneg p (α u) (β u) (α₁ u) (β₁ u))]
  exact ⟨hop, tendsto_norm_apply_zero_of_tendsto hop⟩

private theorem trig_Icc_zero_pi_orth :
    ∫ s in Set.Icc (0 : ℝ) Real.pi, Real.sin (1 * s) * Real.cos (1 * s) = 0 :=
  integral_sin_mul_cos_eq_zero Real.pi_nonneg (Or.inl ⟨1, by simp [Real.pi_ne_zero]⟩)

private theorem trigSigma_zero_pi_one :
    trigSigma1 0 Real.pi 1 = Real.pi / 2 ∧ trigSigma2 0 Real.pi 1 = Real.pi / 2 := by
  have h1 : trigSigma1 0 Real.pi 1 = Real.pi / 2 := by rw [trigSigma1_eq Real.pi_nonneg]; simp
  exact ⟨h1, by rw [trigSigma2_eq_sub Real.pi_nonneg, h1]; ring⟩

private theorem trigSigma_zero_pi_ne_zero :
    trigSigma1 0 Real.pi 1 ≠ 0 ∧ trigSigma2 0 Real.pi 1 ≠ 0 := by
  rw [trigSigma_zero_pi_one.1, trigSigma_zero_pi_one.2]
  exact ⟨div_ne_zero Real.pi_ne_zero two_ne_zero, div_ne_zero Real.pi_ne_zero two_ne_zero⟩

private theorem trigKernelCLM_zero_pi_ne_zero {a₁ a₂ a₃ a₄ : ℝ}
    (h : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0 ∨ a₄ ≠ 0) :
    trigKernelCLM 2 0 Real.pi 0 Real.pi 1 a₁ a₂ a₃ a₄ ≠ 0 := by
  rw [ne_eq, trigKernelCLM_eq_zero_iff le_rfl le_rfl trig_Icc_zero_pi_orth
    trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2]; tauto

private theorem trig_zero_pi_conds :
    (1 : ℝ) ≠ 0 ∧ (0 : ℝ) ≤ 0 ∧ Real.pi ≤ Real.pi ∧
      (∫ s in Set.Icc (0 : ℝ) Real.pi, Real.sin (1 * s) * Real.cos (1 * s) = 0) ∧
      Real.pi / 2 = trigSigma1 0 Real.pi 1 ∧ Real.pi / 2 ≠ 0 ∧
      Real.pi / 2 = Real.pi - 0 - Real.pi / 2 ∧ Real.pi / 2 ≠ 0 :=
  ⟨one_ne_zero, le_rfl, le_rfl, trig_Icc_zero_pi_orth, trigSigma_zero_pi_one.1.symm,
    div_ne_zero Real.pi_ne_zero two_ne_zero, by ring, div_ne_zero Real.pi_ne_zero two_ne_zero⟩

/-! ### Section 2: Third trigonometric family (repaired) and counterexample -/

section ThirdFamily

/-- Monomial covariance identity `A * B = δ • (B * A ^ 2)` for the third trigonometric family. -/
theorem fam2_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω)))
      (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    A * B = δ • (B * A ^ 2) := by
  intro A B
  rw [sq, trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul]
  congr 1 <;> [field_simp [hδ, hσ₁, hσ₂]; ring; field_simp [hδ, hσ₁, hσ₂]; ring] <;> ring

/-- Sequence covariance identity `A * B_n = δ • (B_n * A ^ 2)` for the third family. -/
theorem fam2_seq_right_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 : ℝ) (ς : ℕ → ℝ) (θB3 : ℝ) (n : ℕ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω)))
      (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let Bₙ := trigKernelCLM p α β α₁ β₁ ω (ς n) 0 θB3 0
    A * Bₙ = δ • (Bₙ * A ^ 2) :=
  fam2_cov_rel hα hβ h_orth hδ hσ₁ hσ₂ θA1 (ς n) θB3

/-- Exact commutator formula for the third trigonometric family. -/
theorem fam2_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω))) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    A * B - B * A = trigKernelCLM p α β α₁ β₁ ω (2 * θB1 / δ - θA1 * θB3 * σ₁) 0 0 0 := by
  intro σ₁ A B; dsimp only [σ₁, A, B]
  rw [trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> [field_simp [hδ, hσ₁, hσ₂]; simp; simp; simp]; ring

/-- Almost-everywhere integral representation of the commutator for the third family. -/
theorem coeFn_fam2_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω)))
          (1 / (δ * trigSigma1 α₁ β₁ ω)) 0 *
        trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0 -
      trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0 *
        trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω)))
          (1 / (δ * trigSigma1 α₁ β₁ ω)) 0) x =ᵐ[volume]
      fun t ↦ (2 * θB1 / δ - θA1 * θB3 * trigSigma1 α₁ β₁ ω) * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t) * Real.cos (ω * s) *
          x s := by
  rw [fam2_commutator hα hβ h_orth hδ hσ₁ hσ₂]; exact coeFn_trigKernelCLM_sinCos x

/-- Repaired sequence convergence for the third family: if `ς n → (δ / 2) * θ_{A,1} * θ_{B,3} *
σ₁`, then `B_n → B_tilde` (retaining `+ θ_{B,3} sin(ωt) sin(ωs)`), `A * B_n - B_n * A → 0`, and
`A * B_tilde = B_tilde * A`. -/
theorem fam2_tendsto_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB3 : ℝ) {ς : ℕ → ℝ}
    (hς : Tendsto ς atTop (𝓝 ((δ / 2) * θA1 * θB3 * trigSigma1 α₁ β₁ ω))) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (-(1 / (δ * trigSigma2 α₁ β₁ ω))) (1 / (δ * σ₁)) 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (ς n) 0 θB3 0
    let Btilde := trigKernelCLM p α β α₁ β₁ ω ((δ / 2) * θA1 * θB3 * σ₁) 0 θB3 0
    Tendsto Bₙ atTop (𝓝 Btilde) ∧ Tendsto (fun n ↦ A * Bₙ n - Bₙ n * A) atTop (𝓝 0) ∧
      A * Btilde = Btilde * A := by
  intro σ₁ A Bₙ Btilde
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hB : Tendsto Bₙ atTop (𝓝 Btilde) := tendsto_trigKernelCLM hς tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : A * Btilde = Btilde * A := by
    rw [← sub_eq_zero, fam2_commutator hα hβ h_orth hδ hσ₁ hσ₂,
      show 2 * ((δ / 2) * θA1 * θB3 * σ₁) / δ - θA1 * θB3 * σ₁ = 0 by field_simp [hδ]; ring,
      trigKernelCLM_zero]
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 hcomm, hcomm⟩

/-- Parameter domain `Λ ⊆ ℝ¹¹` for the third trigonometric family, indexed as
`(θ_{A,1}, θ_{B,1}, θ_{B,3}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam2ParamSet : Set (Fin 11 → ℝ) :=
  {u | u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
    (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
    u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0}

@[simp]
theorem mem_fam2ParamSet_iff {u : Fin 11 → ℝ} :
    u ∈ fam2ParamSet ↔ u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
      (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
      u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0 := Iff.rfl

/-- Operator-norm and pointwise `Lᵖ` convergence of `A(u) * B(u) - B(u) * A(u)` to `0` along
`𝓝[fam2ParamSet] u₀` for the third trigonometric family. -/
theorem fam2_tendsto_commutator_param {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 11 → ℝ}
    (hlim : Tendsto (fun u : Fin 11 → ℝ ↦
      (2 * u 1 / u 9 - u 0 * u 2 * u 7) * trigNormScale p (u 5) (u 6) (u 3) (u 4))
      (𝓝[fam2ParamSet] u₀) (𝓝 0)) :
    let D := fun u : Fin 11 → ℝ ↦
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (-(1 / (u 9 * u 8)))
          (1 / (u 9 * u 7)) 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 1) 0 (u 2) 0 -
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 1) 0 (u 2) 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (-(1 / (u 9 * u 8)))
          (1 / (u 9 * u 7)) 0
    Tendsto D (𝓝[fam2ParamSet] u₀) (𝓝 0) ∧
      ∀ x : Lp ℝ p (volume : Measure ℝ), Tendsto (fun u ↦ ‖D u x‖) (𝓝[fam2ParamSet] u₀) (𝓝 0) :=
  tendsto_trigKernelCLM_first_of_mem (α := fun u ↦ u 5) (β := fun u ↦ u 6)
    (α₁ := fun u ↦ u 3) (β₁ := fun u ↦ u 4) (ω := fun u ↦ u 10)
    (c := fun u ↦ 2 * u 1 / u 9 - u 0 * u 2 * u 7)
    (fun u hu ↦ by
      rw [mem_fam2ParamSet_iff] at hu
      have hσ₂ := (trig_param_data hu.2.1 hu.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1
        hu.2.2.2.2.2.2.1).2
      have hc := fam2_commutator (p := p) hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.1
        (hu.2.2.2.2.1 ▸ hu.2.2.2.2.2.1) (hσ₂ ▸ hu.2.2.2.2.2.2.2) (u 0) (u 1) (u 2)
      rw [← hu.2.2.2.2.1, ← hσ₂] at hc; exact hc)
    (fun u hu ↦ (mem_fam2ParamSet_iff.1 hu |> fun h ↦
      trig_param_data h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1).1) hlim

/-- Compiling genuine-carrier counterexample on `L²(ℝ)` for the printed limit operator
`BtildePrinted` in the third trigonometric family (`[0, π]`, `ω = 1`, `δ = 1`, `θ_{A,1} =
θ_{B,1} = θ_{B,3} = 1`, `ς n = π / 4`). -/
theorem fam2_printed_Btilde_counterexample :
    let u : Fin 11 → ℝ := ![1, 1, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let σ₁ := trigSigma1 0 Real.pi 1
    let σ₂ := trigSigma2 0 Real.pi 1
    let A := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 (-(1 / (1 * σ₂))) (1 / (1 * σ₁)) 0
    let B := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 0 1 0
    let ς : ℕ → ℝ := fun _ ↦ Real.pi / 4
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM 2 0 Real.pi 0 Real.pi 1 (ς n) 0 1 0
    let BtildePrinted := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 ((1 / 2 : ℝ) * 1 * 1 * σ₁) 0 0 0
    u ∈ fam2ParamSet ∧ (0 : ℝ) < Real.pi ∧
      (∃ k : ℤ, (1 : ℝ) / Real.pi * (Real.pi - 0) = k) ∧
      Tendsto ς atTop (𝓝 ((1 / 2 : ℝ) * 1 * 1 * σ₁)) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ A * B ≠ B * A ∧
      ¬ Tendsto Bₙ atTop (𝓝 BtildePrinted) ∧ A * BtildePrinted ≠ BtildePrinted * A := by
  intro u σ₁ σ₂ A B ς Bₙ BtildePrinted
  have hς : Tendsto ς atTop (𝓝 ((1 / 2 : ℝ) * 1 * 1 * σ₁)) := by
    rw [show (1 / 2 : ℝ) * 1 * 1 * σ₁ = Real.pi / 4 by
      dsimp [σ₁]; rw [trigSigma_zero_pi_one.1]; ring]
    exact tendsto_const_nhds
  have hAB_ne : A * B ≠ B * A := by
    rw [← sub_ne_zero, fam2_commutator le_rfl le_rfl trig_Icc_zero_pi_orth
      one_ne_zero trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 1 1 1]
    exact trigKernelCLM_zero_pi_ne_zero
      (Or.inl (by rw [trigSigma_zero_pi_one.1]; intro h; linarith [Real.pi_lt_four]))
  have hrep := fam2_tendsto_right (p := 2) le_rfl le_rfl trig_Icc_zero_pi_orth
    one_ne_zero trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 1 1 hς
  have hnot_lim : ¬ Tendsto Bₙ atTop (𝓝 BtildePrinted) := fun hlim ↦ by
    have h0 := sub_eq_zero.2 (tendsto_nhds_unique hrep.1 hlim)
    dsimp only [BtildePrinted, σ₁] at h0; rw [← trigKernelCLM_sub] at h0
    exact trigKernelCLM_zero_pi_ne_zero (Or.inr (Or.inr (Or.inl one_ne_zero)))
      (by simpa only [sub_self, sub_zero] using h0)
  have hnot_comm : A * BtildePrinted ≠ BtildePrinted * A := by
    rw [← sub_ne_zero, fam2_commutator le_rfl le_rfl trig_Icc_zero_pi_orth one_ne_zero
      trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 1 ((1 / 2 : ℝ) * 1 * 1 * σ₁) 0]
    exact trigKernelCLM_zero_pi_ne_zero
      (Or.inl (by dsimp [σ₁]; rw [trigSigma_zero_pi_one.1]; intro h; linarith [Real.pi_pos]))
  exact ⟨by simpa [mem_fam2ParamSet_iff, u] using trig_zero_pi_conds, Real.pi_pos,
    ⟨1, by simp [Real.pi_ne_zero]⟩, hς, trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero),
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero), hAB_ne, hnot_lim, hnot_comm⟩

end ThirdFamily

/-! ### Section 3: Fourth trigonometric family -/

section FourthFamily

/-- Monomial covariance identity `A * B = δ • (B * A ^ 2)` for the fourth family. -/
theorem fam3_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω)) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / trigSigma2 α₁ β₁ ω * θB3) θB3 0
    A * B = δ • (B * A ^ 2) := by
  intro σ₁ A B; dsimp only [σ₁, A, B]
  rw [sq, trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul]
  congr 1 <;> [field_simp [hδ, hσ₁, hσ₂]; field_simp [hδ, hσ₁, hσ₂];
    field_simp [hδ, hσ₁, hσ₂]; ring] <;> ring

/-- Sequence covariance identities `A_n * B = δ • (B * A_n ^ 2)`,
`A * B_n = δ • (B_n * A ^ 2)`, and `A_n * B_n = δ • (B_n * A_n ^ 2)` for the fourth family. -/
theorem fam3_seq_cov_rels {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) (θ ς : ℕ → ℝ) (n : ℕ) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let σ₂ := trigSigma2 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * θB3) θB3 0
    let Aₙ := trigKernelCLM p α β α₁ β₁ ω (θ n) (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let Bₙ := trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * ς n) (ς n) 0
    Aₙ * B = δ • (B * Aₙ ^ 2) ∧ A * Bₙ = δ • (Bₙ * A ^ 2) ∧ Aₙ * Bₙ = δ • (Bₙ * Aₙ ^ 2) :=
  ⟨fam3_cov_rel hα hβ h_orth hδ hσ₁ hσ₂ (θ n) θB1 θB3,
    fam3_cov_rel hα hβ h_orth hδ hσ₁ hσ₂ θA1 θB1 (ς n),
    fam3_cov_rel hα hβ h_orth hδ hσ₁ hσ₂ (θ n) θB1 (ς n)⟩

/-- Exact commutator formula for the fourth trigonometric family. -/
theorem fam3_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω)) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / trigSigma2 α₁ β₁ ω * θB3) θB3 0
    A * B - B * A = trigKernelCLM p α β α₁ β₁ ω (θA1 * σ₁ * θB3) 0 0 0 := by
  intro σ₁ A B; dsimp only [σ₁, A, B]
  rw [trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> [field_simp [hδ, hσ₁, hσ₂]; simp; simp; simp]; ring

/-- Almost-everywhere integral representation of the commutator for the fourth family. -/
theorem coeFn_fam3_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 θB3 : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω))
          (1 / (δ * trigSigma1 α₁ β₁ ω)) 0 *
        trigKernelCLM p α β α₁ β₁ ω θB1
          (2 * trigSigma1 α₁ β₁ ω / trigSigma2 α₁ β₁ ω * θB3) θB3 0 -
      trigKernelCLM p α β α₁ β₁ ω θB1
          (2 * trigSigma1 α₁ β₁ ω / trigSigma2 α₁ β₁ ω * θB3) θB3 0 *
        trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * trigSigma2 α₁ β₁ ω))
          (1 / (δ * trigSigma1 α₁ β₁ ω)) 0) x =ᵐ[volume]
      fun t ↦ (θA1 * trigSigma1 α₁ β₁ ω * θB3) * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t) * Real.cos (ω * s) *
          x s := by
  rw [fam3_commutator hα hβ h_orth hδ hσ₁ hσ₂]; exact coeFn_trigKernelCLM_sinCos x

/-- If `θ n → 0`, then `A_n → A_tilde`, `A_n * B - B * A_n → 0`, and `A_tilde * B = B * A_tilde`
for the fourth family. -/
theorem fam3_tendsto_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θB1 θB3 : ℝ) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let σ₂ := trigSigma2 α₁ β₁ ω
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (θ n) (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let Atilde := trigKernelCLM p α β α₁ β₁ ω 0 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * θB3) θB3 0
    Tendsto Aₙ atTop (𝓝 Atilde) ∧ Tendsto (fun n ↦ Aₙ n * B - B * Aₙ n) atTop (𝓝 0) ∧
      Atilde * B = B * Atilde := by
  intro σ₁ σ₂ Aₙ Atilde B
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hA : Tendsto Aₙ atTop (𝓝 Atilde) := tendsto_trigKernelCLM hθ tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : Atilde * B = B * Atilde := by
    rw [← sub_eq_zero, fam3_commutator hα hβ h_orth hδ hσ₁ hσ₂, zero_mul, zero_mul,
      trigKernelCLM_zero]
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 hcomm, hcomm⟩

/-- If `ς n → 0`, then `B_n → B_tilde`, `A * B_n - B_n * A → 0`, and `A * B_tilde = B_tilde * A`
for the fourth family. -/
theorem fam3_tendsto_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θA1 θB1 : ℝ) {ς : ℕ → ℝ} (hς : Tendsto ς atTop (𝓝 0)) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let σ₂ := trigSigma2 α₁ β₁ ω
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * ς n) (ς n) 0
    let Btilde := trigKernelCLM p α β α₁ β₁ ω θB1 0 0 0
    Tendsto Bₙ atTop (𝓝 Btilde) ∧ Tendsto (fun n ↦ A * Bₙ n - Bₙ n * A) atTop (𝓝 0) ∧
      A * Btilde = Btilde * A := by
  intro σ₁ σ₂ A Bₙ Btilde
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have h2 : Tendsto (fun n ↦ 2 * σ₁ / σ₂ * ς n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hς.const_mul (2 * σ₁ / σ₂)
  have hB : Tendsto Bₙ atTop (𝓝 Btilde) := tendsto_trigKernelCLM tendsto_const_nhds h2 hς
    tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : A * Btilde = Btilde * A := by
    rw [show Btilde = trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * 0) 0 0 by simp [Btilde],
      ← sub_eq_zero, fam3_commutator hα hβ h_orth hδ hσ₁ hσ₂, mul_zero, trigKernelCLM_zero]
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 hcomm, hcomm⟩

/-- If `θ n → 0` and `ς n → 0`, then `A_n * B_n - B_n * A_n → 0` in operator norm and
`A_tilde * B_tilde = B_tilde * A_tilde` for the fourth family. -/
theorem fam3_tendsto_both {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (θB1 : ℝ) {θ ς : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) (hς : Tendsto ς atTop (𝓝 0)) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let σ₂ := trigSigma2 α₁ β₁ ω
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (θ n) (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω θB1 (2 * σ₁ / σ₂ * ς n) (ς n) 0
    let Atilde := trigKernelCLM p α β α₁ β₁ ω 0 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    let Btilde := trigKernelCLM p α β α₁ β₁ ω θB1 0 0 0
    Tendsto (fun n ↦ Aₙ n * Bₙ n - Bₙ n * Aₙ n) atTop (𝓝 0) ∧
      Atilde * Btilde = Btilde * Atilde := by
  have hL := fam3_tendsto_left (p := p) hα hβ h_orth hδ hσ₁ hσ₂ θB1 0 hθ
  have hR := fam3_tendsto_right (p := p) hα hβ h_orth hδ hσ₁ hσ₂ 0 θB1 hς
  exact ⟨(tendsto_commutator_zero_iff_commute hL.1 hR.1).2 hR.2.2, hR.2.2⟩

/-- Parameter domain `Λ ⊆ ℝ¹²` for the fourth trigonometric family, indexed as
`(θ_{A,1}, θ_{B,1}, θ_{B,2}, θ_{B,3}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam3ParamSet : Set (Fin 12 → ℝ) :=
  {u | u 10 ≠ 0 ∧ u 6 ≤ u 4 ∧ u 5 ≤ u 7 ∧
    (∫ s in Set.Icc (u 4) (u 5), Real.sin (u 11 * s) * Real.cos (u 11 * s) = 0) ∧
    u 8 = trigSigma1 (u 4) (u 5) (u 11) ∧ u 8 ≠ 0 ∧ u 9 = u 5 - u 4 - u 8 ∧ u 9 ≠ 0}

@[simp]
theorem mem_fam3ParamSet_iff {u : Fin 12 → ℝ} :
    u ∈ fam3ParamSet ↔ u 10 ≠ 0 ∧ u 6 ≤ u 4 ∧ u 5 ≤ u 7 ∧
      (∫ s in Set.Icc (u 4) (u 5), Real.sin (u 11 * s) * Real.cos (u 11 * s) = 0) ∧
      u 8 = trigSigma1 (u 4) (u 5) (u 11) ∧ u 8 ≠ 0 ∧ u 9 = u 5 - u 4 - u 8 ∧ u 9 ≠ 0 := Iff.rfl

/-- Operator-norm and pointwise `Lᵖ` convergence of `A(u) * B(u) - B(u) * A(u)` to `0` along
`𝓝[fam3ParamSet] u₀` for the fourth trigonometric family. -/
theorem fam3_tendsto_commutator_param {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 12 → ℝ}
    (hlim : Tendsto
      (fun u : Fin 12 → ℝ ↦ u 0 * u 8 * u 3 * trigNormScale p (u 6) (u 7) (u 4) (u 5))
      (𝓝[fam3ParamSet] u₀) (𝓝 0)) :
    let D := fun u : Fin 12 → ℝ ↦
      trigKernelCLM p (u 6) (u 7) (u 4) (u 5) (u 11) (u 0) (1 / (u 10 * u 9))
          (1 / (u 10 * u 8)) 0 *
        trigKernelCLM p (u 6) (u 7) (u 4) (u 5) (u 11) (u 1) (2 * u 8 / u 9 * u 3) (u 3) 0 -
      trigKernelCLM p (u 6) (u 7) (u 4) (u 5) (u 11) (u 1) (2 * u 8 / u 9 * u 3) (u 3) 0 *
        trigKernelCLM p (u 6) (u 7) (u 4) (u 5) (u 11) (u 0) (1 / (u 10 * u 9))
          (1 / (u 10 * u 8)) 0
    Tendsto D (𝓝[fam3ParamSet] u₀) (𝓝 0) ∧
      ∀ x : Lp ℝ p (volume : Measure ℝ), Tendsto (fun u ↦ ‖D u x‖) (𝓝[fam3ParamSet] u₀) (𝓝 0) :=
  tendsto_trigKernelCLM_first_of_mem (α := fun u ↦ u 6) (β := fun u ↦ u 7)
    (α₁ := fun u ↦ u 4) (β₁ := fun u ↦ u 5) (ω := fun u ↦ u 11) (c := fun u ↦ u 0 * u 8 * u 3)
    (fun u hu ↦ by
      rw [mem_fam3ParamSet_iff] at hu
      have hσ₂ := (trig_param_data hu.2.1 hu.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1
        hu.2.2.2.2.2.2.1).2
      have hc := fam3_commutator (p := p) hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.1
        (hu.2.2.2.2.1 ▸ hu.2.2.2.2.2.1) (hσ₂ ▸ hu.2.2.2.2.2.2.2) (u 0) (u 1) (u 3)
      rw [← hu.2.2.2.2.1, ← hσ₂] at hc; exact hc)
    (fun u hu ↦ (mem_fam3ParamSet_iff.1 hu |> fun h ↦
      trig_param_data h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1).1) hlim

/-- Concrete non-vacuity witness on `L²(ℝ)` (`[0, π]`, `ω = 1`, `δ = 1`, `θ_{A,1} = θ_{B,1} =
θ_{B,3} = 1`). -/
theorem fam3_nonvacuous_witness :
    let u : Fin 12 → ℝ := ![1, 1, 2, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let σ₁ := trigSigma1 0 Real.pi 1
    let σ₂ := trigSigma2 0 Real.pi 1
    let A := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 (1 / (1 * σ₂)) (1 / (1 * σ₁)) 0
    let B := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 (2 * σ₁ / σ₂ * 1) 1 0
    u ∈ fam3ParamSet ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = (1 : ℝ) • (B * A ^ 2) ∧ A * B ≠ B * A := by
  intro u σ₁ σ₂ A B
  have hAB_ne : A * B ≠ B * A := by
    rw [← sub_ne_zero, fam3_commutator le_rfl le_rfl trig_Icc_zero_pi_orth one_ne_zero
      trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 1 1 1]
    exact trigKernelCLM_zero_pi_ne_zero
      (Or.inl (by simpa [one_mul, mul_one] using trigSigma_zero_pi_ne_zero.1))
  exact ⟨by simpa [mem_fam3ParamSet_iff, u] using trig_zero_pi_conds,
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero),
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero),
    fam3_cov_rel le_rfl le_rfl trig_Icc_zero_pi_orth one_ne_zero
      trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 1 1 1, hAB_ne⟩

end FourthFamily

end Papers.arxiv_2305_09851
