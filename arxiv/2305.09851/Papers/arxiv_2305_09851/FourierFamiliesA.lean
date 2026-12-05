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
# First and Second Trigonometric Separable-Kernel Operator Families

Formalization of the first two trigonometric separable-kernel operator families on
`Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`) from Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.09851v1`, Section 4, Theorems 2 and 3), including the repaired statements and
compiling `L²(ℝ)` counterexample for the second family.

## Main declarations

- First family (`Papers.«arxiv-2305.09851»`): `fam0_mul_eq_zero`, `fam0_cov_rel`,
  `fam0_seq_cov_rels`, `fam0_commutator`, `coeFn_fam0_commutator`, `fam0_tendsto_left`,
  `fam0_tendsto_right`, `fam0_tendsto_both`, `fam0ParamSet`, `mem_fam0ParamSet_iff`,
  `fam0_tendsto_commutator_param`, `fam0_nonvacuous_witness`.
- Second family (`Papers.«arxiv-2305.09851»`): `fam1_cov_rel`, `fam1_seq_right_cov_rel`,
  `fam1_commutator_eq_zero`, `fam1_seq_left_defect`, `fam1_seq_left_commutator`,
  `fam1_tendsto_left_limit`, `fam1_tendsto_left_eq`, `fam1_tendsto_right`, `fam1ParamSet`,
  `mem_fam1ParamSet_iff`, `fam1_commutator_eq_zero_of_mem`, `fam1_tendsto_commutator_param`,
  `fam1_printed_counterexample`.

## Source correspondence (`arXiv:2305.09851v1`)

- `\label{Proposition0ExampleTheoremIntOpRepGenKernLpConvSeqComOp}` (`main.tex:934-977`): `fam0_*`.
- `Proposition1ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1084-1139`): `fam1_*`.

## Formalization notes (`arXiv:2305.09851v1`)

- `Proposition1ExampleTheoremIntOpRepGenKernLpConvSeqComOp` (`main.tex:1084-1139`): `A * B = B * A`
  identically; `A_n * B - δ • (B * A_n ^ 2)` has defect
  `-(σ₂ * θ_{B,1} * (θ_n - θ_{A,2}) * (1 + δ * σ₂ * θ_n))` on `sin(ωt) cos(ωs)`; `A_tilde`
  commutes with `B` iff `θ_{B,1} * (δ * θ_{A,2} * σ₂ - 1) = 0` (`fam1_printed_counterexample`).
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

/-! ### Section 2: First trigonometric family -/

section FirstFamily

/-- Orthogonality identity `A * B = 0` for the first trigonometric operator family. -/
theorem fam0_mul_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 θB3 : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0 * trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0 = 0 := by
  rw [trigKernelCLM_mul hα hβ h_orth]; simp [trigKernelCLM_zero]

/-- Monomial covariance identity `A * B = 0 = δ • (B * A ^ 2)` for the first family. -/
theorem fam0_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 θB3 δ : ℝ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    A * B = 0 ∧ A * B = δ • (B * A ^ 2) := by
  intro A B
  have hAB : A * B = 0 := fam0_mul_eq_zero hα hβ h_orth θA1 θB1 θB3
  exact ⟨hAB, by rw [hAB, sq, fam0_mul_eq_zero hα hβ h_orth θA1 θA1 0, mul_zero, smul_zero]⟩

/-- Sequence covariance identities `A_n * B = δ • (B * A_n ^ 2) = 0`,
`A * B_n = δ • (B_n * A ^ 2) = 0`, and `A_n * B_n = δ • (B_n * A_n ^ 2) = 0` for the first
family. -/
theorem fam0_seq_cov_rels {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 θB3 δ : ℝ) (θ ς : ℕ → ℝ) (n : ℕ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    let Aₙ := trigKernelCLM p α β α₁ β₁ ω (θ n) 0 0 0
    let Bₙ := trigKernelCLM p α β α₁ β₁ ω θB1 0 (ς n) 0
    (Aₙ * B = 0 ∧ Aₙ * B = δ • (B * Aₙ ^ 2)) ∧
      (A * Bₙ = 0 ∧ A * Bₙ = δ • (Bₙ * A ^ 2)) ∧
      (Aₙ * Bₙ = 0 ∧ Aₙ * Bₙ = δ • (Bₙ * Aₙ ^ 2)) :=
  ⟨fam0_cov_rel hα hβ h_orth (θ n) θB1 θB3 δ, fam0_cov_rel hα hβ h_orth θA1 θB1 (ς n) δ,
    fam0_cov_rel hα hβ h_orth (θ n) θB1 (ς n) δ⟩

/-- Exact commutator formula `A * B - B * A = -(B * A)` for the first family. -/
theorem fam0_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 θB3 : ℝ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    A * B - B * A = -(B * A) ∧
      -(B * A) = trigKernelCLM p α β α₁ β₁ ω (-(trigSigma1 α₁ β₁ ω * θA1 * θB3)) 0 0 0 := by
  intro A B
  have h1 : A * B - B * A = -(B * A) := by rw [fam0_mul_eq_zero hα hβ h_orth, zero_sub]
  exact ⟨h1, by rw [← h1, trigKernelCLM_commutator hα hβ h_orth]; congr 1 <;> ring⟩

/-- Almost-everywhere integral representation of the commutator for the first family. -/
theorem coeFn_fam0_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 θB3 : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0 * trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0 -
      trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0 * trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0) x =ᵐ[volume]
      fun t ↦ -(trigSigma1 α₁ β₁ ω * θA1 * θB3) * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t) * Real.cos (ω * s) *
          x s := by
  have hc := fam0_commutator (p := p) hα hβ h_orth θA1 θB1 θB3
  rw [hc.1, hc.2]; exact coeFn_trigKernelCLM_sinCos x

/-- If `θ n → 0`, then `A_n → 0` and `A_n * B - B * A_n → 0` in operator norm for the first
family. -/
theorem fam0_tendsto_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (θB1 θB3 : ℝ) {θ : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0)) :
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (θ n) 0 0 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 θB3 0
    Tendsto Aₙ atTop (𝓝 0) ∧ Tendsto (fun n ↦ Aₙ n * B - B * Aₙ n) atTop (𝓝 0) := by
  intro Aₙ B
  have hA : Tendsto Aₙ atTop (𝓝 0) := by
    rw [← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    exact tendsto_trigKernelCLM hθ tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      hαβ hα₁β₁
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2 (by simp)⟩

/-- If `ς n → 0`, then `B_n → B_tilde`, `A * B_n - B_n * A → 0`, and `A * B_tilde = B_tilde * A`
for the first family. -/
theorem fam0_tendsto_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hα₁β₁ : α₁ ≤ β₁)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (θA1 θB1 : ℝ) {ς : ℕ → ℝ} (hς : Tendsto ς atTop (𝓝 0)) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 0 0 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω θB1 0 (ς n) 0
    let Btilde := trigKernelCLM p α β α₁ β₁ ω θB1 0 0 0
    Tendsto Bₙ atTop (𝓝 Btilde) ∧ Tendsto (fun n ↦ A * Bₙ n - Bₙ n * A) atTop (𝓝 0) ∧
      A * Btilde = Btilde * A := by
  intro A Bₙ Btilde
  have hB : Tendsto Bₙ atTop (𝓝 Btilde) := tendsto_trigKernelCLM tendsto_const_nhds
    tendsto_const_nhds hς tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hcomm : A * Btilde = Btilde * A := by simp [A, Btilde, fam0_mul_eq_zero hα hβ h_orth]
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 hcomm, hcomm⟩

/-- If `θ n → 0` and `ς n → 0`, then `A_n * B_n - B_n * A_n → 0` in operator norm for the first
family. -/
theorem fam0_tendsto_both {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (θB1 : ℝ) {θ ς : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0)) (hς : Tendsto ς atTop (𝓝 0)) :
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (θ n) 0 0 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω θB1 0 (ς n) 0
    Tendsto (fun n ↦ Aₙ n * Bₙ n - Bₙ n * Aₙ n) atTop (𝓝 0) :=
  (tendsto_commutator_zero_iff_commute
    (fam0_tendsto_left hαβ hα₁β₁ θB1 0 hθ).1
    (tendsto_trigKernelCLM tendsto_const_nhds tendsto_const_nhds hς tendsto_const_nhds
      hαβ hα₁β₁)).2 (by simp)

/-- Parameter domain `Λ ⊆ ℝ¹¹` for the first trigonometric family, indexed as
`(θ_{A,1}, θ_{B,1}, θ_{B,3}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam0ParamSet : Set (Fin 11 → ℝ) :=
  {u | u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
    (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
    u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0}

@[simp]
theorem mem_fam0ParamSet_iff {u : Fin 11 → ℝ} :
    u ∈ fam0ParamSet ↔ u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
      (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
      u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0 := Iff.rfl

/-- Operator-norm and pointwise `Lᵖ` commutator convergence along `𝓝[fam0ParamSet] u₀` when
`θ_{B,3} * θ_{A,1} * σ₁ * trigNormScale p α β α₁ β₁ → 0`. -/
theorem fam0_tendsto_commutator_param {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : Fin 11 → ℝ}
    (hlim : Tendsto
      (fun u : Fin 11 → ℝ ↦ u 2 * u 0 * u 7 * trigNormScale p (u 5) (u 6) (u 3) (u 4))
      (𝓝[fam0ParamSet] u₀) (𝓝 0)) :
    let D := fun u : Fin 11 → ℝ ↦
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) 0 0 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 1) 0 (u 2) 0 -
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 1) 0 (u 2) 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) 0 0 0
    Tendsto D (𝓝[fam0ParamSet] u₀) (𝓝 0) ∧
      ∀ x : Lp ℝ p (volume : Measure ℝ), Tendsto (fun u ↦ ‖D u x‖) (𝓝[fam0ParamSet] u₀) (𝓝 0) := by
  refine tendsto_trigKernelCLM_first_of_mem (α := fun u ↦ u 5) (β := fun u ↦ u 6)
    (α₁ := fun u ↦ u 3) (β₁ := fun u ↦ u 4) (ω := fun u ↦ u 10) (c := fun u ↦ -(u 7 * u 0 * u 2))
    (fun u hu ↦ by
      rw [mem_fam0ParamSet_iff] at hu
      have hc := fam0_commutator (p := p) hu.2.1 hu.2.2.1 hu.2.2.2.1 (u 0) (u 1) (u 2)
      rw [hc.1, hc.2, ← hu.2.2.2.2.1])
    (fun u hu ↦ (mem_fam0ParamSet_iff.1 hu |> fun h ↦
      trig_param_data h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1).1) ?_
  rw [show (fun u : Fin 11 → ℝ ↦ -(u 7 * u 0 * u 2) * trigNormScale p (u 5) (u 6) (u 3) (u 4)) =
      fun u ↦ -(u 2 * u 0 * u 7 * trigNormScale p (u 5) (u 6) (u 3) (u 4)) from funext fun _ ↦
    by ring]
  simpa only [neg_zero] using hlim.neg

/-- Concrete non-vacuity witness on `L²(ℝ)` (`[0, π]`, `ω = 1`, `δ = 1`, `θ_{A,1} = θ_{B,1} =
θ_{B,3} = 1`). -/
theorem fam0_nonvacuous_witness :
    let u : Fin 11 → ℝ := ![1, 1, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let A := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 0 0 0
    let B := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 0 1 0
    u ∈ fam0ParamSet ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ A * B = (1 : ℝ) • (B * A ^ 2) ∧
      A * B ≠ B * A := by
  intro u A B
  have hcov := fam0_cov_rel (p := 2) le_rfl le_rfl trig_Icc_zero_pi_orth 1 1 1 1
  have hc := fam0_commutator (p := 2) le_rfl le_rfl trig_Icc_zero_pi_orth 1 1 1
  have hcomm_ne : A * B ≠ B * A := by
    rw [← sub_ne_zero, hc.1, hc.2]
    exact trigKernelCLM_zero_pi_ne_zero
      (Or.inl (by rw [trigSigma_zero_pi_one.1]; simp [Real.pi_ne_zero]))
  exact ⟨by simpa [mem_fam0ParamSet_iff, u] using trig_zero_pi_conds,
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero),
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero), hcov.1, hcov.2, hcomm_ne⟩

end FirstFamily

/-! ### Section 3: Second trigonometric family (repaired) and counterexample -/

section SecondFamily

/-- Monomial covariance identity `A * B = δ • (B * A ^ 2)` for the second family. -/
theorem fam1_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0) (θA2 θB1 : ℝ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 θA2 (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0
      (-(θB1 * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    A * B = δ • (B * A ^ 2) := by
  intro A B
  rw [sq, trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul]
  congr 1 <;> [field_simp [hδ, hσ₁, hA1]; ring; field_simp [hδ, hσ₁, hA1]; ring] <;> ring

/-- Sequence covariance identity `A * B_n = δ • (B_n * A ^ 2)` for the second family. -/
theorem fam1_seq_right_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0)
    (θA2 : ℝ) (ς : ℕ → ℝ) (n : ℕ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 θA2 (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let Bₙ := trigKernelCLM p α β α₁ β₁ ω (ς n) 0
      (-(ς n * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    A * Bₙ = δ • (Bₙ * A ^ 2) :=
  fam1_cov_rel hα hβ h_orth hδ hσ₁ hA1 θA2 (ς n)

/-- Repaired commutativity for the second family: `A` and `B` commute identically (`A * B = B * A`).
-/
theorem fam1_commutator_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0) (θA2 θB1 : ℝ) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 θA2 (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0
      (-(θB1 * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    A * B = B * A := by
  intro A B
  rw [← sub_eq_zero, trigKernelCLM_commutator hα hβ h_orth,
    ← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
  congr 1 <;> [field_simp [hδ, hσ₁, hA1]; simp; simp; simp]; ring

/-- Exact covariance defect for `A_n * B - δ • (B * A_n ^ 2)` in the second family. -/
theorem fam1_seq_left_defect {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0)
    (θA2 θB1 : ℝ) (θ : ℕ → ℝ) (n : ℕ) :
    let σ₂ := trigSigma2 α₁ β₁ ω
    let Aₙ := trigKernelCLM p α β α₁ β₁ ω θA1 (θ n) (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0
      (-(θB1 * (δ * σ₂ * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    Aₙ * B - δ • (B * Aₙ ^ 2) =
      trigKernelCLM p α β α₁ β₁ ω
        (-(σ₂ * θB1 * (θ n - θA2) * (1 + δ * σ₂ * θ n))) 0 0 0 := by
  intro σ₂ Aₙ B; dsimp only [σ₂, Aₙ, B]
  rw [sq, trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth,
    trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_smul, ← trigKernelCLM_sub]
  congr 1 <;> [field_simp [hδ, hσ₁, hA1]; ring; field_simp [hδ, hσ₁, hA1]; ring] <;> ring

/-- Exact commutator formula for `A_n * B - B * A_n` in the second family. -/
theorem fam1_seq_left_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0)
    (θA2 θB1 : ℝ) (θ : ℕ → ℝ) (n : ℕ) :
    let σ₂ := trigSigma2 α₁ β₁ ω
    let Aₙ := trigKernelCLM p α β α₁ β₁ ω θA1 (θ n) (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0
      (-(θB1 * (δ * σ₂ * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    Aₙ * B - B * Aₙ = trigKernelCLM p α β α₁ β₁ ω (θB1 * σ₂ * (θA2 - θ n)) 0 0 0 := by
  intro σ₂ Aₙ B; dsimp only [σ₂, Aₙ, B]
  rw [trigKernelCLM_commutator hα hβ h_orth]
  congr 1 <;> [field_simp [hδ, hσ₁, hA1]; simp; simp; simp]; ring

/-- Repaired limit behavior when `θ n → 1 / (δ * σ₂)` in the second family: `A_n → A_tilde`,
exact limit commutator `A_tilde * B - B * A_tilde`, and iff commutativity/convergence
characterization. -/
theorem fam1_tendsto_left_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0)
    (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0) (θA2 θB1 : ℝ) {θ : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 (1 / (δ * trigSigma2 α₁ β₁ ω)))) :
    let σ₁ := trigSigma1 α₁ β₁ ω
    let σ₂ := trigSigma2 α₁ β₁ ω
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω θA1 (θ n) (1 / (δ * σ₁)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0 (-(θB1 * (δ * σ₂ * θA2 - 1) / (δ * θA1 * σ₁))) 0
    let Atilde := trigKernelCLM p α β α₁ β₁ ω θA1 (1 / (δ * σ₂)) (1 / (δ * σ₁)) 0
    Tendsto Aₙ atTop (𝓝 Atilde) ∧
      Atilde * B - B * Atilde =
        trigKernelCLM p α β α₁ β₁ ω (θB1 * (δ * θA2 * σ₂ - 1) / δ) 0 0 0 ∧
      (Atilde * B = B * Atilde ↔ θB1 * (δ * θA2 * σ₂ - 1) = 0) ∧
      (Tendsto (fun n ↦ Aₙ n * B - B * Aₙ n) atTop (𝓝 0) ↔
        θB1 * (δ * θA2 * σ₂ - 1) = 0) := by
  intro σ₁ σ₂ Aₙ B Atilde
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hA : Tendsto Aₙ atTop (𝓝 Atilde) := tendsto_trigKernelCLM tendsto_const_nhds hθ
    tendsto_const_nhds tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  have hlim : Atilde * B - B * Atilde =
      trigKernelCLM p α β α₁ β₁ ω (θB1 * (δ * θA2 * σ₂ - 1) / δ) 0 0 0 := by
    dsimp only [σ₁, σ₂, B, Atilde]; rw [trigKernelCLM_commutator hα hβ h_orth]
    congr 1 <;> [field_simp [hδ, hσ₁, hσ₂, hA1]; simp; simp; simp]; ring
  have hcomm : Atilde * B = B * Atilde ↔ θB1 * (δ * θA2 * σ₂ - 1) = 0 := by
    rw [← sub_eq_zero, hlim, trigKernelCLM_eq_zero_iff hα hβ h_orth hσ₁ hσ₂]
    simp only [and_true, div_eq_zero_iff, hδ, or_false]
  exact ⟨hA, hlim, hcomm, (tendsto_commutator_left_zero_iff_commute hA).trans hcomm⟩

/-- Repaired sequence convergence when `θ n → θ_{A,2}` in the second family: `A_n → A` and
`A_n * B - B * A_n → 0` in operator norm. -/
theorem fam1_tendsto_left_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    {θA1 δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hA1 : θA1 ≠ 0)
    (θA2 θB1 : ℝ) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 θA2)) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 θA2 (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let Aₙ : ℕ → _ := fun n ↦
      trigKernelCLM p α β α₁ β₁ ω θA1 (θ n) (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let B := trigKernelCLM p α β α₁ β₁ ω θB1 0
      (-(θB1 * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    Tendsto Aₙ atTop (𝓝 A) ∧ Tendsto (fun n ↦ Aₙ n * B - B * Aₙ n) atTop (𝓝 0) := by
  intro A Aₙ B
  have hα₁β₁ : α₁ ≤ β₁ := (lt_of_trigSigma1_ne_zero hσ₁).le
  have hA : Tendsto Aₙ atTop (𝓝 A) := tendsto_trigKernelCLM tendsto_const_nhds hθ
    tendsto_const_nhds tendsto_const_nhds (hα.trans (hα₁β₁.trans hβ)) hα₁β₁
  exact ⟨hA, (tendsto_commutator_left_zero_iff_commute hA).2
    (fam1_commutator_eq_zero hα hβ h_orth hδ hσ₁ hA1 θA2 θB1)⟩

/-- If `ς n → 0`, then `B_n → 0` and `A * B_n - B_n * A → 0` in operator norm for the second
family. -/
theorem fam1_tendsto_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) (θA1 θA2 δ : ℝ) {ς : ℕ → ℝ}
    (hς : Tendsto ς atTop (𝓝 0)) :
    let A := trigKernelCLM p α β α₁ β₁ ω θA1 θA2 (1 / (δ * trigSigma1 α₁ β₁ ω)) 0
    let Bₙ : ℕ → _ := fun n ↦ trigKernelCLM p α β α₁ β₁ ω (ς n) 0
      (-(ς n * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) / (δ * θA1 * trigSigma1 α₁ β₁ ω))) 0
    Tendsto Bₙ atTop (𝓝 0) ∧ Tendsto (fun n ↦ A * Bₙ n - Bₙ n * A) atTop (𝓝 0) := by
  intro A Bₙ
  have h3 : Tendsto (fun n ↦ -(ς n * (δ * trigSigma2 α₁ β₁ ω * θA2 - 1) /
      (δ * θA1 * trigSigma1 α₁ β₁ ω))) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div, neg_zero] using ((hς.mul_const _).div_const _).neg
  have hB : Tendsto Bₙ atTop (𝓝 0) := by
    dsimp only [Bₙ]
    rw [← trigKernelCLM_zero (p := p) (α := α) (β := β) (α₁ := α₁) (β₁ := β₁) (ω := ω)]
    exact tendsto_trigKernelCLM hς tendsto_const_nhds h3 tendsto_const_nhds hαβ hα₁β₁
  exact ⟨hB, (tendsto_commutator_right_zero_iff_commute hB).2 (by simp)⟩

/-- Parameter domain `Λ ⊆ ℝ¹¹` for the second trigonometric family, indexed as
`(θ_{A,1}, θ_{A,2}, θ_{B,1}, α₁, β₁, α, β, σ₁, σ₂, δ, ω)`. -/
@[expose]
def fam1ParamSet : Set (Fin 11 → ℝ) :=
  {u | u 0 ≠ 0 ∧ u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
    (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
    u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0}

@[simp]
theorem mem_fam1ParamSet_iff {u : Fin 11 → ℝ} :
    u ∈ fam1ParamSet ↔ u 0 ≠ 0 ∧ u 9 ≠ 0 ∧ u 5 ≤ u 3 ∧ u 4 ≤ u 6 ∧
      (∫ s in Set.Icc (u 3) (u 4), Real.sin (u 10 * s) * Real.cos (u 10 * s) = 0) ∧
      u 7 = trigSigma1 (u 3) (u 4) (u 10) ∧ u 7 ≠ 0 ∧ u 8 = u 4 - u 3 - u 7 ∧ u 8 ≠ 0 := Iff.rfl

/-- On `fam1ParamSet`, the commutator `A(u) * B(u) - B(u) * A(u)` vanishes identically. -/
theorem fam1_commutator_eq_zero_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Fin 11 → ℝ}
    (hu : u ∈ fam1ParamSet) :
    let A := trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (1 / (u 9 * u 7)) 0
    let B := trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) 0
      (-(u 2 * (u 9 * u 8 * u 1 - 1) / (u 9 * u 0 * u 7))) 0
    A * B - B * A = 0 := by
  rw [mem_fam1ParamSet_iff] at hu
  have hσ₂ := (trig_param_data hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.2.1 hu.2.2.2.2.2.2.1
    hu.2.2.2.2.2.2.2.1).2
  have hc := fam1_commutator_eq_zero (p := p) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.1
    (hu.2.2.2.2.2.1 ▸ hu.2.2.2.2.2.2.1) hu.1 (u 1) (u 2)
  rw [← hu.2.2.2.2.2.1, ← hσ₂] at hc; exact sub_eq_zero.2 hc

/-- Unconditional operator-norm and pointwise `Lᵖ` commutator convergence along
`𝓝[fam1ParamSet] u₀` for the second family. -/
theorem fam1_tendsto_commutator_param {p : ℝ≥0∞} [Fact (1 ≤ p)] (u₀ : Fin 11 → ℝ) :
    let D := fun u : Fin 11 → ℝ ↦
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (1 / (u 9 * u 7)) 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) 0
          (-(u 2 * (u 9 * u 8 * u 1 - 1) / (u 9 * u 0 * u 7))) 0 -
      trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 2) 0
          (-(u 2 * (u 9 * u 8 * u 1 - 1) / (u 9 * u 0 * u 7))) 0 *
        trigKernelCLM p (u 5) (u 6) (u 3) (u 4) (u 10) (u 0) (u 1) (1 / (u 9 * u 7)) 0
    Tendsto D (𝓝[fam1ParamSet] u₀) (𝓝 0) ∧
      ∀ x : Lp ℝ p (volume : Measure ℝ), Tendsto (fun u ↦ ‖D u x‖) (𝓝[fam1ParamSet] u₀) (𝓝 0) :=
  let hop := (tendsto_const_nhds (x := (0 : Lp ℝ p (volume : Measure ℝ) →L[ℝ]
    Lp ℝ p (volume : Measure ℝ)))).congr'
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ (fam1_commutator_eq_zero_of_mem hu).symm)
  ⟨hop, tendsto_norm_apply_zero_of_tendsto hop⟩

/-- Compiling genuine-carrier counterexample on `L²(ℝ)` for the printed claims in the second
trigonometric family (`α = α₁ = 0`, `β = β₁ = π`, `ω = 1`, `δ = 1`, `θ_{A,1} = 1`, `θ_{A,2} = 0`,
`θ_{B,1} = 1`, `θ_n = 2 / π - 1 / (n + 2)`). -/
theorem fam1_printed_counterexample :
    let u : Fin 11 → ℝ := ![1, 0, 1, 0, Real.pi, 0, Real.pi, Real.pi / 2, Real.pi / 2, 1, 1]
    let σ₁ := trigSigma1 0 Real.pi 1
    let σ₂ := trigSigma2 0 Real.pi 1
    let A := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 0 (1 / (1 * σ₁)) 0
    let B := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 0 (-(1 * (1 * σ₂ * 0 - 1) / (1 * 1 * σ₁))) 0
    let θ : ℕ → ℝ := fun n ↦ 2 / Real.pi - 1 / ((n : ℝ) + 2)
    let Aₙ : ℕ → _ := fun n ↦ trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 (θ n) (1 / (1 * σ₁)) 0
    let Atilde := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 1 (1 / (1 * σ₂)) (1 / (1 * σ₁)) 0
    let cPrinted := 1 * (1 * 0 * σ₂ - 1) / (1 ^ 2 * 1 * σ₁)
    let printedRHS := trigKernelCLM 2 0 Real.pi 0 Real.pi 1 cPrinted 0 (-cPrinted) 0
    u ∈ fam1ParamSet ∧ (0 : ℝ) < Real.pi ∧
      (∃ k : ℤ, (1 : ℝ) / Real.pi * (Real.pi - 0) = k) ∧
      Tendsto θ atTop (𝓝 (1 / (1 * σ₂))) ∧ A ≠ 0 ∧ B ≠ 0 ∧
      A * B - B * A ≠ printedRHS ∧ (∀ n : ℕ, Aₙ n * B ≠ (1 : ℝ) • (B * Aₙ n ^ 2)) ∧
      Atilde * B ≠ B * Atilde ∧ ¬ Tendsto (fun n ↦ Aₙ n * B - B * Aₙ n) atTop (𝓝 0) := by
  intro u σ₁ σ₂ A B θ Aₙ Atilde cPrinted printedRHS
  have hθ : Tendsto θ atTop (𝓝 (1 / (1 * σ₂))) := by
    rw [show 1 / (1 * σ₂) = 2 / Real.pi by dsimp [σ₂]; rw [trigSigma_zero_pi_one.2]; ring]
    dsimp only [θ]
    simpa only [sub_zero] using (tendsto_const_nhds (x := 2 / Real.pi)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ha : A * B - B * A ≠ printedRHS := by
    rw [sub_eq_zero.2 (fam1_commutator_eq_zero le_rfl le_rfl trig_Icc_zero_pi_orth one_ne_zero
      trigSigma_zero_pi_ne_zero.1 one_ne_zero 0 1), ne_comm]
    refine trigKernelCLM_zero_pi_ne_zero (Or.inl ?_)
    dsimp only [cPrinted, σ₁, σ₂]; rw [trigSigma_zero_pi_one.1]; simp [Real.pi_ne_zero]
  have hb : ∀ n : ℕ, Aₙ n * B ≠ (1 : ℝ) • (B * Aₙ n ^ 2) := fun n ↦ by
    rw [← sub_ne_zero, fam1_seq_left_defect le_rfl le_rfl trig_Icc_zero_pi_orth
      one_ne_zero trigSigma_zero_pi_ne_zero.1 one_ne_zero 0 1 θ n]
    refine trigKernelCLM_zero_pi_ne_zero (Or.inl ?_)
    have hθ_pos : 0 < θ n := by
      have h1 : (2 : ℝ) / Real.pi > 1 / 2 := by
        rw [gt_iff_lt, div_lt_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [θ]; linarith
    have hσ₂_pos : 0 < σ₂ := by dsimp only [σ₂]; rw [trigSigma_zero_pi_one.2]; positivity
    rw [sub_zero, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ₂_pos.ne' one_ne_zero) hθ_pos.ne')
      (by positivity : 1 + 1 * σ₂ * θ n ≠ 0)
  have hc := fam1_tendsto_left_limit (p := 2) le_rfl le_rfl trig_Icc_zero_pi_orth one_ne_zero
    trigSigma_zero_pi_ne_zero.1 trigSigma_zero_pi_ne_zero.2 one_ne_zero 0 1 hθ
  dsimp only at hc
  have hneq : (1 : ℝ) * (1 * 0 * trigSigma2 0 Real.pi 1 - 1) ≠ 0 := by norm_num
  exact ⟨by simpa [mem_fam1ParamSet_iff, u] using trig_zero_pi_conds, Real.pi_pos,
    ⟨1, by simp [Real.pi_ne_zero]⟩, hθ, trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero),
    trigKernelCLM_zero_pi_ne_zero (Or.inl one_ne_zero), ha, hb,
    fun h ↦ hneq (hc.2.2.1.1 h), fun h ↦ hneq (hc.2.2.2.1 h)⟩

end SecondFamily

end Papers.arxiv_2305_09851
