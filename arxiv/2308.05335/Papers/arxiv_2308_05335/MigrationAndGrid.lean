module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05335.EigenvalueMatching
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Polynomial

/-!
# Migrating Eigenvalues, Harmonic Curves, and Multi-Point Extrapolation

Formalization of the eigenvalue migration treatment, projective harmonic-mean curves, multi-point
chaining, finite-only Lagrange extrapolation, and simultaneous migration cancellation from Davide
Pradovera and Alessandro Borghi, *"Match-based solution of general parametric eigenvalue problems"*
(`arXiv:2308.05335`, `ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Unbalanced migration matching**: `Papers.arxiv_2308_05335.unbalancedPairLoss`,
  `Papers.arxiv_2308_05335.IsOptimalUnbalancedMatch`,
  `Papers.arxiv_2308_05335.exists_isOptimalUnbalancedMatch`.
- **Harmonic curves & contour cutoff**: `Papers.arxiv_2308_05335.outgoingHarmonicCurve`,
  `Papers.arxiv_2308_05335.incomingHarmonicCurve`,
  `Papers.arxiv_2308_05335.harmonicExitParam`,
  `Papers.arxiv_2308_05335.outgoingHarmonicCurve_mem_ball_iff`.
- **Multi-point grid & cancellation**: `Papers.arxiv_2308_05335.gridIntervalIndex`,
  `Papers.arxiv_2308_05335.piecewiseIntervalCurve`,
  `Papers.arxiv_2308_05335.piecewiseIntervalCurve_continuousOn`,
  `Papers.arxiv_2308_05335.finiteLagrangePoly`,
  `Papers.arxiv_2308_05335.finiteLagrangeCurve`,
  `Papers.arxiv_2308_05335.contourCutoffSet`,
  `Papers.arxiv_2308_05335.contourCutoffIndicator`,
  `Papers.arxiv_2308_05335.cancelMatrix`,
  `Papers.arxiv_2308_05335.cancelMatrix_cancellation_midpoint_error`.

## Source correspondence

Corresponds to `ex_article.tex`:
- `\label{sec:2:2}`, `\label{rem:cutoff}`: `unbalancedPairLoss`, `IsOptimalUnbalancedMatch`,
  `exists_isOptimalUnbalancedMatch`, `outgoingHarmonicCurve`, `incomingHarmonicCurve`,
  `outgoingHarmonicCurve_eq_inv`, `tendsto_norm_outgoingHarmonicCurve_sub`, `harmonicExitParam`,
  `outgoingHarmonicCurve_harmonicExitParam_mem_sphere`, `outgoingHarmonicCurve_mem_ball_iff`.
- `\label{sec:2:3}`, `\label{fig:migration_triple}`:
  `gridIntervalIndex`, `piecewiseIntervalCurve`, `piecewiseIntervalCurve_continuousOn`,
  `finiteLagrangePoly`, `finiteLagrangeCurve`, `contourCutoffSet`, `contourCutoffIndicator`,
  `cancelMatrix`, `cancelMatrix_zero_roots_in_ball`, `cancelMatrix_one_roots_in_ball`,
  `cancelMatrix_cancellation_midpoint_error`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

/-! ### Migrating eigenvalues, projective harmonic mean, and contour cutoff -/

/-- Asymmetric matching loss over `min N₁ N₂` matched pairs for rectangular cost matrices. -/
def unbalancedPairLoss {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : ℝ :=
  ∑ i : Fin (min N₁ N₂),
    C (σ (Fin.castLE (Nat.min_le_left N₁ N₂) i)) (τ (Fin.castLE (Nat.min_le_right N₁ N₂) i))

lemma unbalancedPairLoss_def {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : unbalancedPairLoss C σ τ =
    ∑ i : Fin (min N₁ N₂), C (σ (Fin.castLE (Nat.min_le_left N₁ N₂) i))
      (τ (Fin.castLE (Nat.min_le_right N₁ N₂) i)) := rfl

@[simp, grind =]
lemma unbalancedPairLoss_apply {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : unbalancedPairLoss C σ τ =
    ∑ i : Fin (min N₁ N₂), C (σ (Fin.castLE (Nat.min_le_left N₁ N₂) i))
      (τ (Fin.castLE (Nat.min_le_right N₁ N₂) i)) := rfl

/-- `(σ, τ)` is an optimal unbalanced match for `C` if it minimizes `unbalancedPairLoss C`. -/
def IsOptimalUnbalancedMatch {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : Prop :=
  ∀ (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
    unbalancedPairLoss C σ τ ≤ unbalancedPairLoss C σ' τ'

lemma isOptimalUnbalancedMatch_def {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : IsOptimalUnbalancedMatch C σ τ ↔
    ∀ (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
      unbalancedPairLoss C σ τ ≤ unbalancedPairLoss C σ' τ' := Iff.rfl

@[simp, grind =]
lemma isOptimalUnbalancedMatch_iff {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : IsOptimalUnbalancedMatch C σ τ ↔
    ∀ (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
      unbalancedPairLoss C σ τ ≤ unbalancedPairLoss C σ' τ' := Iff.rfl

/-- Unconditional attainment of an optimal unbalanced match for any `N₁ × N₂` cost matrix. -/
theorem exists_isOptimalUnbalancedMatch {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) :
    ∃ (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)), IsOptimalUnbalancedMatch C σ τ := by
  obtain ⟨⟨σ, τ⟩, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun p : Equiv.Perm (Fin N₁) × Equiv.Perm (Fin N₂) ↦ unbalancedPairLoss C p.1 p.2)
    Finset.univ_nonempty
  exact ⟨σ, τ, fun σ' τ' ↦ hmin (σ', τ') (Finset.mem_univ _)⟩

/-- Swap symmetry of `unbalancedPairLoss` under transposing the cost matrix. -/
theorem unbalancedPairLoss_swap {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    unbalancedPairLoss (fun j i ↦ C i j) τ σ = unbalancedPairLoss C σ τ := by
  simp only [unbalancedPairLoss_apply]
  exact Finset.sum_equiv (Fin.castOrderIso (Nat.min_comm N₂ N₁)).toEquiv
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- Swap symmetry for optimal unbalanced matches. -/
theorem isOptimalUnbalancedMatch_swap_iff {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    IsOptimalUnbalancedMatch (fun j i ↦ C i j) τ σ ↔ IsOptimalUnbalancedMatch C σ τ := by
  simp only [isOptimalUnbalancedMatch_iff, unbalancedPairLoss_swap]
  exact ⟨fun h σ' τ' ↦ h τ' σ', fun h τ' σ' ↦ h σ' τ'⟩

/-- Exact reduction of `unbalancedPairLoss` to `matrixPairLoss` when `N₁ = N₂`. -/
theorem unbalancedPairLoss_eq_matrixPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) : unbalancedPairLoss C σ τ = matrixPairLoss C σ τ := by
  simp only [unbalancedPairLoss_apply, matrixPairLoss_apply]
  refine Finset.sum_equiv (Fin.castOrderIso (Nat.min_self N)).toEquiv (fun _ ↦ by simp)
    (fun _ _ ↦ by dsimp; congr 2)

/-- Exact equivalence between `IsOptimalUnbalancedMatch` and `IsOptimalPairMatch` when `N₁ = N₂`. -/
theorem isOptimalUnbalancedMatch_iff_isOptimalPairMatch {N : ℕ} (C : Fin N → Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) : IsOptimalUnbalancedMatch C σ τ ↔ IsOptimalPairMatch C σ τ := by
  simp only [isOptimalUnbalancedMatch_iff, isOptimalPairMatch_iff,
    unbalancedPairLoss_eq_matrixPairLoss]

/-- Shifted projective harmonic-mean curve for an eigenvalue migrating out from `lam₁` at `p₁`
toward `∞` at `p₂` relative to contour center `z₀`. -/
def outgoingHarmonicCurve (p₁ p₂ : ℝ) (z₀ lam₁ : ℂ) (p : ℝ) : ℂ :=
  (((p₂ - p₁) / (p₂ - p) : ℝ) : ℂ) * (lam₁ - z₀) + z₀

lemma outgoingHarmonicCurve_def (p₁ p₂ : ℝ) (z₀ lam₁ : ℂ) (p : ℝ) :
    outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p =
      (((p₂ - p₁) / (p₂ - p) : ℝ) : ℂ) * (lam₁ - z₀) + z₀ := rfl

@[simp, grind =]
lemma outgoingHarmonicCurve_apply (p₁ p₂ : ℝ) (z₀ lam₁ : ℂ) (p : ℝ) :
    outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p =
      (((p₂ - p₁) / (p₂ - p) : ℝ) : ℂ) * (lam₁ - z₀) + z₀ := rfl

/-- Shifted projective harmonic-mean curve for an incoming eigenvalue arriving from `∞` at `p₁` to
`lam₂` at `p₂` relative to contour center `z₀`. -/
def incomingHarmonicCurve (p₁ p₂ : ℝ) (z₀ lam₂ : ℂ) (p : ℝ) : ℂ :=
  (((p₂ - p₁) / (p - p₁) : ℝ) : ℂ) * (lam₂ - z₀) + z₀

lemma incomingHarmonicCurve_def (p₁ p₂ : ℝ) (z₀ lam₂ : ℂ) (p : ℝ) :
    incomingHarmonicCurve p₁ p₂ z₀ lam₂ p =
      (((p₂ - p₁) / (p - p₁) : ℝ) : ℂ) * (lam₂ - z₀) + z₀ := rfl

@[simp, grind =]
lemma incomingHarmonicCurve_apply (p₁ p₂ : ℝ) (z₀ lam₂ : ℂ) (p : ℝ) :
    incomingHarmonicCurve p₁ p₂ z₀ lam₂ p =
      (((p₂ - p₁) / (p - p₁) : ℝ) : ℂ) * (lam₂ - z₀) + z₀ := rfl

/-- Incoming curves are outgoing curves with endpoints `p₁` and `p₂` swapped. -/
theorem incomingHarmonicCurve_eq_outgoingHarmonicCurve (p₁ p₂ : ℝ) (z₀ lam₂ : ℂ) (p : ℝ) :
    incomingHarmonicCurve p₁ p₂ z₀ lam₂ p = outgoingHarmonicCurve p₂ p₁ z₀ lam₂ p := by
  simp only [incomingHarmonicCurve_apply, outgoingHarmonicCurve_apply]
  rw [show p₁ - p₂ = -(p₂ - p₁) by ring, show p₁ - p = -(p - p₁) by ring, neg_div_neg_eq]

/-- Weighted harmonic-mean reciprocal identity for `outgoingHarmonicCurve`. -/
theorem outgoingHarmonicCurve_eq_inv {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≠ p₂) {p : ℝ} (hp₂ : p ≠ p₂)
    {z₀ lam₁ : ℂ} (hlam : lam₁ ≠ z₀) :
    ((((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * (lam₁ - z₀)⁻¹)⁻¹ + z₀ =
      outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p := by
  have h12 : (p₂ : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp₁₂.symm)
  have hp : (p₂ : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp₂.symm)
  have hl : lam₁ - z₀ ≠ 0 := sub_ne_zero.mpr hlam
  rw [outgoingHarmonicCurve_apply, mul_inv, inv_inv]; push_cast; field_simp

/-- Origin-centered specialization (`z₀ = 0`) of the harmonic-mean reciprocal identity. -/
theorem outgoingHarmonicCurve_zero_eq_inv {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≠ p₂) {p : ℝ} (hp₂ : p ≠ p₂)
    {lam₁ : ℂ} (hlam : lam₁ ≠ 0) :
    ((((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * lam₁⁻¹)⁻¹ = outgoingHarmonicCurve p₁ p₂ 0 lam₁ p := by
  simpa using outgoingHarmonicCurve_eq_inv hp₁₂ hp₂ (z₀ := 0) hlam

/-- Weighted harmonic-mean reciprocal identity for `incomingHarmonicCurve`. -/
theorem incomingHarmonicCurve_eq_inv {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≠ p₂) {p : ℝ} (hp₁ : p ≠ p₁)
    {z₀ lam₂ : ℂ} (hlam : lam₂ ≠ z₀) :
    ((((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * (lam₂ - z₀)⁻¹)⁻¹ + z₀ =
      incomingHarmonicCurve p₁ p₂ z₀ lam₂ p := by
  have h12 : (p₂ : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp₁₂.symm)
  have hp : (p : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp₁)
  have hl : lam₂ - z₀ ≠ 0 := sub_ne_zero.mpr hlam
  rw [incomingHarmonicCurve_apply, mul_inv, inv_inv]; push_cast; field_simp

theorem outgoingHarmonicCurve_at_left {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂) (z₀ lam₁ : ℂ) :
    outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p₁ = lam₁ := by
  simp [outgoingHarmonicCurve_apply, div_self (sub_ne_zero.mpr hp.symm)]

theorem incomingHarmonicCurve_at_right {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂) (z₀ lam₂ : ℂ) :
    incomingHarmonicCurve p₁ p₂ z₀ lam₂ p₂ = lam₂ := by
  simp [incomingHarmonicCurve_apply, div_self (sub_ne_zero.mpr hp.symm)]

/-- Radial ray property on `[p₁, p₂)`: `outgoingHarmonicCurve` moves along the outward ray from
`z₀` through `lam₁` with radial scaling `t ≥ 1`. -/
theorem outgoingHarmonicCurve_ray {p₁ p₂ : ℝ} (z₀ lam₁ : ℂ) {p : ℝ} (hp : p ∈ Set.Ico p₁ p₂) :
    ∃ t : ℝ, 1 ≤ t ∧ outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p - z₀ = (t : ℂ) * (lam₁ - z₀) :=
  ⟨(p₂ - p₁) / (p₂ - p), (one_le_div (sub_pos.mpr hp.2)).mpr (sub_le_sub_left hp.1 p₂), by simp⟩

/-- Exact distance formula to `z₀` along `outgoingHarmonicCurve` for `p < p₂`. -/
theorem norm_outgoingHarmonicCurve_sub {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂) (z₀ lam₁ : ℂ) {p : ℝ}
    (hp : p < p₂) :
    ‖outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p - z₀‖ = ((p₂ - p₁) / (p₂ - p)) * ‖lam₁ - z₀‖ := by
  have hnn : 0 ≤ (p₂ - p₁) / (p₂ - p) := div_nonneg (sub_nonneg.mpr hp₁₂.le) (sub_nonneg.mpr hp.le)
  rw [outgoingHarmonicCurve_apply, add_sub_cancel_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hnn]

/-- Norm divergence as `p → p₂⁻` for `outgoingHarmonicCurve` when `p₁ < p₂` and `lam₁ ≠ z₀`. -/
theorem tendsto_norm_outgoingHarmonicCurve_sub {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂)
    {z₀ lam₁ : ℂ} (hlam : lam₁ ≠ z₀) :
    Filter.Tendsto (fun p ↦ ‖outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p - z₀‖)
      (nhdsWithin p₂ (Set.Iio p₂)) Filter.atTop := by
  have hc : 0 < (p₂ - p₁) * ‖lam₁ - z₀‖ :=
    mul_pos (sub_pos.mpr hp₁₂) (norm_pos_iff.mpr (sub_ne_zero.mpr hlam))
  have hsub : Filter.Tendsto (fun p : ℝ ↦ p₂ - p) (nhdsWithin p₂ (Set.Iio p₂))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun _ hp ↦ sub_pos.mpr hp⟩
    have hcont : ContinuousAt (fun p : ℝ ↦ p₂ - p) p₂ :=
      (continuous_const.sub continuous_id).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hsub)).congr'
    (eventually_nhdsWithin_of_forall fun p hp ↦ ?_)
  dsimp only [Function.comp_def]; rw [norm_outgoingHarmonicCurve_sub hp₁₂ z₀ lam₁ hp]; ring

/-- Continuity of `outgoingHarmonicCurve` on `[p₁, p₂)`. -/
theorem outgoingHarmonicCurve_continuousOn (p₁ p₂ : ℝ) (z₀ lam₁ : ℂ) :
    ContinuousOn (outgoingHarmonicCurve p₁ p₂ z₀ lam₁) (Set.Ico p₁ p₂) := by
  unfold outgoingHarmonicCurve
  refine ContinuousOn.add (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
    (ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun _ hp ↦ sub_ne_zero.mpr hp.2.ne')) continuousOn_const) continuousOn_const

/-- Parameter where `outgoingHarmonicCurve p₁ p₂ z₀ lam₁` meets `Metric.sphere z₀ R`. -/
def harmonicExitParam (p₁ p₂ : ℝ) (z₀ : ℂ) (R : ℝ) (lam₁ : ℂ) : ℝ :=
  p₂ - (p₂ - p₁) * (‖lam₁ - z₀‖ / R)

lemma harmonicExitParam_def (p₁ p₂ : ℝ) (z₀ : ℂ) (R : ℝ) (lam₁ : ℂ) :
    harmonicExitParam p₁ p₂ z₀ R lam₁ = p₂ - (p₂ - p₁) * (‖lam₁ - z₀‖ / R) := rfl

@[simp, grind =]
lemma harmonicExitParam_apply (p₁ p₂ : ℝ) (z₀ : ℂ) (R : ℝ) (lam₁ : ℂ) :
    harmonicExitParam p₁ p₂ z₀ R lam₁ = p₂ - (p₂ - p₁) * (‖lam₁ - z₀‖ / R) := rfl

/-- For `lam₁ ∈ Metric.ball z₀ R \ {z₀}`, the exit parameter lies strictly inside `(p₁, p₂)`. -/
theorem harmonicExitParam_mem_Ioo {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {lam₁ : ℂ} (hball : lam₁ ∈ Metric.ball z₀ R) (hne : lam₁ ≠ z₀) :
    harmonicExitParam p₁ p₂ z₀ R lam₁ ∈ Set.Ioo p₁ p₂ := by
  have hnorm_pos : 0 < ‖lam₁ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_lt : ‖lam₁ - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hratio_pos : 0 < ‖lam₁ - z₀‖ / R := div_pos hnorm_pos hR
  have hratio_lt : ‖lam₁ - z₀‖ / R < 1 := (div_lt_one hR).mpr hnorm_lt
  have hdiff_pos : 0 < p₂ - p₁ := sub_pos.mpr hp₁₂
  simp only [harmonicExitParam_apply]
  exact ⟨by nlinarith, by linarith [mul_pos hdiff_pos hratio_pos]⟩

/-- At `harmonicExitParam`, the outgoing harmonic curve lies on `Metric.sphere z₀ R`. -/
theorem outgoingHarmonicCurve_harmonicExitParam_mem_sphere {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {lam₁ : ℂ} (hne : lam₁ ≠ z₀) :
    outgoingHarmonicCurve p₁ p₂ z₀ lam₁ (harmonicExitParam p₁ p₂ z₀ R lam₁) ∈
      Metric.sphere z₀ R := by
  have hnorm_pos : 0 < ‖lam₁ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdiff_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hp₁₂.ne'
  have hden : p₂ - harmonicExitParam p₁ p₂ z₀ R lam₁ = (p₂ - p₁) * (‖lam₁ - z₀‖ / R) := by
    simp [harmonicExitParam_apply]
  have hratio : (p₂ - p₁) / (p₂ - harmonicExitParam p₁ p₂ z₀ R lam₁) = R / ‖lam₁ - z₀‖ := by
    rw [hden]; field_simp [hdiff_ne, hnorm_pos.ne', hR.ne']
  rw [Metric.mem_sphere, dist_eq_norm, outgoingHarmonicCurve_apply, add_sub_cancel_right, hratio,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hnorm_pos.le)]
  field_simp [hnorm_pos.ne']

/-- Contour-cutoff equivalence on `[p₁, p₂)`: `outgoingHarmonicCurve` stays inside
`Metric.ball z₀ R` iff `p < harmonicExitParam p₁ p₂ z₀ R lam₁`. -/
theorem outgoingHarmonicCurve_mem_ball_iff {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂) {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (lam₁ : ℂ) {p : ℝ} (hp : p ∈ Set.Ico p₁ p₂) :
    outgoingHarmonicCurve p₁ p₂ z₀ lam₁ p ∈ Metric.ball z₀ R ↔
      p < harmonicExitParam p₁ p₂ z₀ R lam₁ := by
  have hpos : 0 < p₂ - p := sub_pos.mpr hp.2
  have hmul_div : (p₂ - p₁) * (‖lam₁ - z₀‖ / R) = ((p₂ - p₁) * ‖lam₁ - z₀‖) / R := by ring
  rw [Metric.mem_ball, dist_eq_norm, norm_outgoingHarmonicCurve_sub hp₁₂ z₀ lam₁ hp.2,
    harmonicExitParam_apply, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ((p₂ - p₁) * ‖lam₁ - z₀‖) / R < p₂ - p := (div_lt_iff₀ hR).mpr (by linarith)
    rw [← hmul_div] at h'; linarith
  · have h' : ((p₂ - p₁) * ‖lam₁ - z₀‖) / R < p₂ - p := by rw [← hmul_div]; linarith
    rw [div_lt_iff₀ hR] at h'; linarith

/-! ### Multi-point grid chaining, Lagrange extrapolation, and cancellation -/

/-- Active subinterval index on `grid : Fin (S + 2) → ℝ`, selecting the least `j` with
`p ≤ grid j.succ` (or `Fin.last S` above the top node). -/
def gridIntervalIndex {S : ℕ} (grid : Fin (S + 2) → ℝ) (p : ℝ) : Fin (S + 1) :=
  let s := Finset.univ.filter (fun j : Fin (S + 1) ↦ p ≤ grid j.succ)
  if hs : s.Nonempty then s.min' hs else Fin.last S

lemma gridIntervalIndex_def {S : ℕ} (grid : Fin (S + 2) → ℝ) (p : ℝ) :
    gridIntervalIndex grid p =
      let s := Finset.univ.filter (fun j : Fin (S + 1) ↦ p ≤ grid j.succ)
      if hs : s.Nonempty then s.min' hs else Fin.last S := rfl

@[simp, grind =]
lemma gridIntervalIndex_of_le_one {S : ℕ} {grid : Fin (S + 2) → ℝ} {p : ℝ} (hp : p ≤ grid 1) :
    gridIntervalIndex grid p = 0 := by
  let s := Finset.univ.filter (fun j : Fin (S + 1) ↦ p ≤ grid j.succ)
  have h0 : (0 : Fin (S + 1)) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩
  have hs : s.Nonempty := ⟨0, h0⟩
  rw [gridIntervalIndex_def]; dsimp only; split_ifs
  · exact Fin.le_zero_iff.mp (Finset.min'_le s 0 h0)
  · contradiction

lemma gridIntervalIndex_of_mem_Ioc {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (j : Fin (S + 1)) {p : ℝ} (hp : p ∈ Set.Ioc (grid j.castSucc) (grid j.succ)) :
    gridIntervalIndex grid p = j := by
  let s := Finset.univ.filter (fun k : Fin (S + 1) ↦ p ≤ grid k.succ)
  have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩
  have hs : s.Nonempty := ⟨j, hj⟩
  rw [gridIntervalIndex_def]; dsimp only; split_ifs
  · refine le_antisymm (Finset.min'_le s j hj) (Finset.le_min' s hs j fun k hk ↦ ?_)
    by_contra! hlt
    exact ((hgrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans_lt hp.1).not_ge
      (Finset.mem_filter.mp hk).2
  · contradiction

/-- Piecewise assembly of local interval segments `seg` over `grid`. -/
def piecewiseIntervalCurve {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (seg : Fin (S + 1) → ℝ → ℂ) (p : ℝ) : ℂ := seg (gridIntervalIndex grid p) p

lemma piecewiseIntervalCurve_def {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (seg : Fin (S + 1) → ℝ → ℂ) (p : ℝ) :
    piecewiseIntervalCurve grid seg p = seg (gridIntervalIndex grid p) p := rfl

@[simp, grind =]
lemma piecewiseIntervalCurve_apply {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (seg : Fin (S + 1) → ℝ → ℂ) (p : ℝ) :
    piecewiseIntervalCurve grid seg p = seg (gridIntervalIndex grid p) p := rfl

theorem piecewiseIntervalCurve_at_zero {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (seg : Fin (S + 1) → ℝ → ℂ) : piecewiseIntervalCurve grid seg (grid 0) = seg 0 (grid 0) := by
  rw [piecewiseIntervalCurve_apply, gridIntervalIndex_of_le_one (hgrid.monotone (Fin.zero_le 1))]

theorem piecewiseIntervalCurve_at_succ {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (seg : Fin (S + 1) → ℝ → ℂ) (j : Fin (S + 1)) :
    piecewiseIntervalCurve grid seg (grid j.succ) = seg j (grid j.succ) := by
  rw [piecewiseIntervalCurve_apply,
    gridIntervalIndex_of_mem_Ioc hgrid j ⟨hgrid Fin.castSucc_lt_succ, le_rfl⟩]

theorem piecewiseIntervalCurve_eq_on_Ioc {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (seg : Fin (S + 1) → ℝ → ℂ) (j : Fin (S + 1)) {p : ℝ}
    (hp : p ∈ Set.Ioc (grid j.castSucc) (grid j.succ)) :
    piecewiseIntervalCurve grid seg p = seg j p := by
  rw [piecewiseIntervalCurve_apply, gridIntervalIndex_of_mem_Ioc hgrid j hp]

/-- Under gluing at interior grid nodes, `piecewiseIntervalCurve` coincides with `seg j` on
`[grid j.castSucc, grid j.succ]`. -/
theorem piecewiseIntervalCurve_eq_on_Icc {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (seg : Fin (S + 1) → ℝ → ℂ)
    (hglue : ∀ k : Fin S, seg k.castSucc (grid k.castSucc.succ) = seg k.succ (grid k.succ.castSucc))
    (j : Fin (S + 1)) {p : ℝ} (hp : p ∈ Set.Icc (grid j.castSucc) (grid j.succ)) :
    piecewiseIntervalCurve grid seg p = seg j p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hlt
  · refine Fin.cases (fun _ ↦ piecewiseIntervalCurve_at_zero hgrid seg) (fun k _ ↦ ?_) j hp.2
    have hnode := piecewiseIntervalCurve_at_succ hgrid seg k.castSucc
    rw [hglue k] at hnode; exact hnode
  · exact piecewiseIntervalCurve_eq_on_Ioc hgrid seg j ⟨hlt, hp.2⟩

private lemma piecewiseIntervalCurve_continuousOn_prefix {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (seg : Fin (S + 1) → ℝ → ℂ)
    (hcont : ∀ j : Fin (S + 1), ContinuousOn (seg j) (Set.Icc (grid j.castSucc) (grid j.succ)))
    (hglue : ∀ k : Fin S, seg k.castSucc (grid k.castSucc.succ) = seg k.succ (grid k.succ.castSucc))
    (m : ℕ) (hm : m < S + 1) :
    ContinuousOn (piecewiseIntervalCurve grid seg)
      (Set.Icc (grid 0) (grid ⟨m + 1, Nat.succ_lt_succ hm⟩)) := by
  induction m with
  | zero => exact (hcont 0).congr fun _ hp ↦ piecewiseIntervalCurve_eq_on_Icc hgrid seg hglue 0 hp
  | succ k ih =>
    have hk : k < S + 1 := Nat.lt_of_succ_lt hm
    let j : Fin (S + 1) := ⟨k + 1, hm⟩
    have hle1 : grid 0 ≤ grid ⟨k + 1, Nat.succ_lt_succ hk⟩ := hgrid.monotone (Fin.zero_le _)
    have hle2 : grid ⟨k + 1, Nat.succ_lt_succ hk⟩ ≤ grid ⟨k + 2, Nat.succ_lt_succ hm⟩ :=
      hgrid.monotone (by simp [Fin.le_iff_val_le_val])
    rw [(Set.Icc_union_Icc_eq_Icc hle1 hle2).symm]
    exact (ih hk).union_of_isClosed ((hcont j).congr fun _ hp ↦
      piecewiseIntervalCurve_eq_on_Icc hgrid seg hglue j hp) isClosed_Icc isClosed_Icc

/-- Global continuity of `piecewiseIntervalCurve` on `[grid 0, grid (Fin.last (S + 1))]`. -/
theorem piecewiseIntervalCurve_continuousOn {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (seg : Fin (S + 1) → ℝ → ℂ)
    (hcont : ∀ j : Fin (S + 1), ContinuousOn (seg j) (Set.Icc (grid j.castSucc) (grid j.succ)))
    (hglue : ∀ k : Fin S,
      seg k.castSucc (grid k.castSucc.succ) = seg k.succ (grid k.succ.castSucc)) :
    ContinuousOn (piecewiseIntervalCurve grid seg)
      (Set.Icc (grid 0) (grid (Fin.last (S + 1)))) :=
  piecewiseIntervalCurve_continuousOn_prefix hgrid seg hcont hglue S (Nat.lt_succ_self S)

/-- Coherent chaining of `affineMatchedCurve` segments across a multi-point grid yields a globally
continuous piecewise-linear eigenvalue curve interpolating all chained samples. -/
theorem piecewiseIntervalCurve_affine_chain {S N : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (lam : Fin (S + 2) → Fin N → ℂ)
    (σ τ : Fin (S + 1) → Equiv.Perm (Fin N)) (i : Fin N)
    (hchain : ∀ k : Fin S,
      lam k.castSucc.succ (σ k.succ i) = lam k.castSucc.succ (τ k.castSucc i)) :
    let seg : Fin (S + 1) → ℝ → ℂ := fun j ↦ affineMatchedCurve
      (grid j.castSucc) (grid j.succ) (lam j.castSucc) (lam j.succ) (σ j) (τ j) i
    ContinuousOn (piecewiseIntervalCurve grid seg) (Set.Icc (grid 0) (grid (Fin.last (S + 1)))) ∧
      piecewiseIntervalCurve grid seg (grid 0) = lam 0 (σ 0 i) ∧
      ∀ j : Fin (S + 1), piecewiseIntervalCurve grid seg (grid j.succ) = lam j.succ (τ j i) := by
  intro seg
  have hne : ∀ j : Fin (S + 1), grid j.castSucc ≠ grid j.succ :=
    fun j ↦ (hgrid Fin.castSucc_lt_succ).ne
  have hglue : ∀ k : Fin S,
      seg k.castSucc (grid k.castSucc.succ) = seg k.succ (grid k.succ.castSucc) := fun k ↦ by
    change affineMatchedCurve (grid k.castSucc.castSucc) (grid k.castSucc.succ)
      (lam k.castSucc.castSucc) (lam k.castSucc.succ) (σ k.castSucc) (τ k.castSucc) i
      (grid k.castSucc.succ) =
      affineMatchedCurve (grid k.succ.castSucc) (grid k.succ.succ)
        (lam k.succ.castSucc) (lam k.succ.succ) (σ k.succ) (τ k.succ) i (grid k.succ.castSucc)
    rw [affineMatchedCurve_at_right (hne k.castSucc), affineMatchedCurve_at_left (hne k.succ)]
    exact (hchain k).symm
  refine ⟨piecewiseIntervalCurve_continuousOn hgrid seg
    (fun j ↦ (affineMatchedCurve_continuous _ _ _ _ _ _ _).continuousOn) hglue, ?_, ?_⟩
  · rw [piecewiseIntervalCurve_at_zero hgrid seg]
    exact affineMatchedCurve_at_left (hne 0) _ _ _ _ i
  · intro j; rw [piecewiseIntervalCurve_at_succ hgrid seg j]
    exact affineMatchedCurve_at_right (hne j) _ _ _ _ i

/-- Finite-only Lagrange interpolation polynomial over active collocation nodes `active`. -/
def finiteLagrangePoly {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) : Polynomial ℂ :=
  Lagrange.interpolate active (fun j ↦ (grid j : ℂ)) vals

lemma finiteLagrangePoly_def {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) : finiteLagrangePoly active grid vals =
      Lagrange.interpolate active (fun j ↦ (grid j : ℂ)) vals := rfl

@[simp, grind =]
lemma finiteLagrangePoly_apply {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) : finiteLagrangePoly active grid vals =
      Lagrange.interpolate active (fun j ↦ (grid j : ℂ)) vals := rfl

/-- Finite-only Lagrange interpolation/extrapolation curve evaluated at `p : ℝ`. -/
def finiteLagrangeCurve {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) (p : ℝ) : ℂ :=
  (finiteLagrangePoly active grid vals).eval (p : ℂ)

lemma finiteLagrangeCurve_def {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) (p : ℝ) : finiteLagrangeCurve active grid vals p =
      (finiteLagrangePoly active grid vals).eval (p : ℂ) := rfl

@[simp, grind =]
lemma finiteLagrangeCurve_apply {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) (p : ℝ) : finiteLagrangeCurve active grid vals p =
      (finiteLagrangePoly active grid vals).eval (p : ℂ) := rfl

private lemma injOn_complex_of_strictMono {S : ℕ} {grid : Fin S → ℝ} (hgrid : StrictMono grid)
    (active : Finset (Fin S)) : Set.InjOn (fun j ↦ (grid j : ℂ)) active :=
  fun _ _ _ _ h ↦ hgrid.injective (Complex.ofReal_injective h)

/-- Degree bound for `finiteLagrangePoly` on a strictly increasing grid. -/
theorem finiteLagrangePoly_degree_lt {S : ℕ} (active : Finset (Fin S)) {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (vals : Fin S → ℂ) :
    (finiteLagrangePoly active grid vals).degree < active.card :=
  Lagrange.degree_interpolate_lt vals (injOn_complex_of_strictMono hgrid active)

/-- Exact nodal interpolation on active finite collocation nodes. -/
theorem finiteLagrangeCurve_at_node {S : ℕ} {active : Finset (Fin S)} {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (vals : Fin S → ℂ) {j : Fin S} (hj : j ∈ active) :
    finiteLagrangeCurve active grid vals (grid j) = vals j :=
  Lagrange.eval_interpolate_at_node vals (injOn_complex_of_strictMono hgrid active) hj

/-- Exact reproduction/extrapolation of any polynomial curve of degree `< active.card`. -/
theorem finiteLagrangeCurve_eq_of_poly {S : ℕ} {active : Finset (Fin S)} {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (vals : Fin S → ℂ) (f : Polynomial ℂ)
    (hdeg : f.degree < active.card) (hval : ∀ j ∈ active, f.eval (grid j : ℂ) = vals j) (p : ℝ) :
    finiteLagrangeCurve active grid vals p = f.eval (p : ℂ) := by
  have heq :=
    Lagrange.eq_interpolate_of_eval_eq vals (injOn_complex_of_strictMono hgrid active) hdeg hval
  rw [finiteLagrangeCurve_apply, finiteLagrangePoly_apply, ← heq]

/-- Continuity of `finiteLagrangeCurve` on `ℝ`. -/
theorem finiteLagrangeCurve_continuous {S : ℕ} (active : Finset (Fin S)) (grid : Fin S → ℝ)
    (vals : Fin S → ℂ) : Continuous (finiteLagrangeCurve active grid vals) :=
  (finiteLagrangePoly active grid vals).continuous.comp Complex.continuous_ofReal

private lemma degree_C_mul_X_sub_C_le (a b : ℂ) :
    (Polynomial.C a * (Polynomial.X - Polynomial.C b)).degree ≤ 1 :=
  (Polynomial.degree_mul_le _ _).trans
    (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_sub_C b).le)

/-- On two distinct active nodes `{j₁, j₂}`, `finiteLagrangeCurve` equals the two-point affine
interpolant everywhere on `ℝ`. -/
theorem finiteLagrangeCurve_pair_eq_affine {S : ℕ} {grid : Fin S → ℝ} (hgrid : StrictMono grid)
    (vals : Fin S → ℂ) {j₁ j₂ : Fin S} (hj : j₁ ≠ j₂) (p : ℝ) :
    finiteLagrangeCurve {j₁, j₂} grid vals p =
      (((grid j₂ - p) / (grid j₂ - grid j₁) : ℝ) : ℂ) * vals j₁ +
        (((p - grid j₁) / (grid j₂ - grid j₁) : ℝ) : ℂ) * vals j₂ := by
  have h12 : (grid j₂ : ℂ) - (grid j₁ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hgrid.injective.ne hj.symm)
  let d : ℂ := (grid j₂ : ℂ) - (grid j₁ : ℂ)
  let f : Polynomial ℂ :=
    Polynomial.C (-vals j₁ / d) * (Polynomial.X - Polynomial.C (grid j₂ : ℂ)) +
      Polynomial.C (vals j₂ / d) * (Polynomial.X - Polynomial.C (grid j₁ : ℂ))
  have hdeg : f.degree < ({j₁, j₂} : Finset (Fin S)).card := by
    rw [Finset.card_pair hj]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (lt_of_le_of_lt (degree_C_mul_X_sub_C_le _ _) (by decide))
        (lt_of_le_of_lt (degree_C_mul_X_sub_C_le _ _) (by decide)))
  have hval : ∀ j ∈ ({j₁, j₂} : Finset (Fin S)), f.eval (grid j : ℂ) = vals j := by
    intro j hjmem
    rcases Finset.mem_insert.mp hjmem with rfl | hj2
    · simp [f, d]; field_simp; ring
    · rw [Finset.mem_singleton.mp hj2]; simp [f, d]; field_simp
  rw [finiteLagrangeCurve_eq_of_poly hgrid vals f hdeg hval p]
  simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, d]; push_cast; field_simp; ring

/-- Active parameter domain where `curve` lies inside `Metric.ball z₀ R` on `[pMin, pMax]`. -/
def contourCutoffSet (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) : Set ℝ :=
  Set.Icc pMin pMax ∩ {p | curve p ∈ Metric.ball z₀ R}

lemma contourCutoffSet_def (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) :
    contourCutoffSet curve pMin pMax z₀ R =
      Set.Icc pMin pMax ∩ {p | curve p ∈ Metric.ball z₀ R} := rfl

@[simp, grind =]
lemma mem_contourCutoffSet_iff (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) (p : ℝ) :
    p ∈ contourCutoffSet curve pMin pMax z₀ R ↔
      p ∈ Set.Icc pMin pMax ∧ curve p ∈ Metric.ball z₀ R := Iff.rfl

/-- Domain-cutoff indicator returning `curve p` inside `contourCutoffSet` and `0` outside. -/
def contourCutoffIndicator (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) : ℝ → ℂ :=
  (contourCutoffSet curve pMin pMax z₀ R).indicator curve

lemma contourCutoffIndicator_def (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) :
    contourCutoffIndicator curve pMin pMax z₀ R =
      (contourCutoffSet curve pMin pMax z₀ R).indicator curve := rfl

@[simp, grind =]
lemma contourCutoffIndicator_apply (curve : ℝ → ℂ) (pMin pMax : ℝ) (z₀ : ℂ) (R : ℝ) (p : ℝ) :
    contourCutoffIndicator curve pMin pMax z₀ R p =
      (contourCutoffSet curve pMin pMax z₀ R).indicator curve p := rfl

/-- Exact intersection of `contourCutoffSet` with `[p₁, p₂)` for `outgoingHarmonicCurve`. -/
theorem contourCutoffSet_outgoingHarmonicCurve {p₁ p₂ : ℝ} (hp₁₂ : p₁ < p₂) {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) {lam₁ : ℂ} (hball : lam₁ ∈ Metric.ball z₀ R) (hne : lam₁ ≠ z₀) :
    contourCutoffSet (outgoingHarmonicCurve p₁ p₂ z₀ lam₁) p₁ p₂ z₀ R ∩ Set.Ico p₁ p₂ =
      Set.Ico p₁ (harmonicExitParam p₁ p₂ z₀ R lam₁) := by
  have hexit := harmonicExitParam_mem_Ioo hp₁₂ hR hball hne
  ext p; simp only [Set.mem_inter_iff, mem_contourCutoffSet_iff, Set.mem_Icc, Set.mem_Ico]
  refine ⟨fun ⟨⟨_, hb⟩, h1, h2⟩ ↦
      ⟨h1, (outgoingHarmonicCurve_mem_ball_iff hp₁₂ hR lam₁ ⟨h1, h2⟩).mp hb⟩,
    fun ⟨h1, hex⟩ ↦ ?_⟩
  have h2 : p < p₂ := hex.trans hexit.2
  exact ⟨⟨⟨h1, h2.le⟩, (outgoingHarmonicCurve_mem_ball_iff hp₁₂ hR lam₁ ⟨h1, h2⟩).mpr hex⟩, h1, h2⟩

/-- Smooth outgoing branch in the simultaneous exit/entrance cancellation family. -/
def cancelBranchOut (p : ℝ) : ℂ :=
  ((4 / 5 + 2 / 5 * p : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I

lemma cancelBranchOut_def (p : ℝ) :
    cancelBranchOut p = ((4 / 5 + 2 / 5 * p : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I := rfl

@[simp, grind =]
lemma cancelBranchOut_apply (p : ℝ) :
    cancelBranchOut p = ((4 / 5 + 2 / 5 * p : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I := rfl

/-- Smooth incoming branch in the simultaneous exit/entrance cancellation family. -/
def cancelBranchIn (p : ℝ) : ℂ :=
  ((6 / 5 - 2 / 5 * p : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I

lemma cancelBranchIn_def (p : ℝ) :
    cancelBranchIn p = ((6 / 5 - 2 / 5 * p : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := rfl

@[simp, grind =]
lemma cancelBranchIn_apply (p : ℝ) :
    cancelBranchIn p = ((6 / 5 - 2 / 5 * p : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := rfl

/-- Explicit `2 × 2` diagonal analytic matrix family on `Metric.ball 0 1` over `[0, 1]` exhibiting
simultaneous exit/entrance migration cancellation. -/
def cancelMatrix (lam : ℂ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  if i = j then (if i = 0 then lam - cancelBranchOut p else lam - cancelBranchIn p) else 0

lemma cancelMatrix_def (lam : ℂ) (p : ℝ) : cancelMatrix lam p = Matrix.of fun i j ↦
    if i = j then (if i = 0 then lam - cancelBranchOut p else lam - cancelBranchIn p) else 0 := rfl

@[simp, grind =]
lemma cancelMatrix_apply (lam : ℂ) (p : ℝ) (i j : Fin 2) : cancelMatrix lam p i j =
    if i = j then (if i = 0 then lam - cancelBranchOut p else lam - cancelBranchIn p) else 0 := rfl

lemma cancelMatrix_det (lam : ℂ) (p : ℝ) :
    (cancelMatrix lam p).det = (lam - cancelBranchOut p) * (lam - cancelBranchIn p) := by
  have hdiag : cancelMatrix lam p = Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then lam - cancelBranchOut p else lam - cancelBranchIn p) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]; simp

/-- Analyticity of each matrix entry `lam ↦ cancelMatrix lam p i j` on `ℂ`. -/
theorem cancelMatrix_entry_analyticAt (i j : Fin 2) (lam : ℂ) (p : ℝ) :
    AnalyticAt ℂ (fun z ↦ cancelMatrix z p i j) lam := by
  fin_cases i <;> fin_cases j
  · exact (analyticAt_id.sub (analyticAt_const (v := cancelBranchOut p))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [cancelMatrix_apply])
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [cancelMatrix_apply])
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [cancelMatrix_apply])
  · exact (analyticAt_id.sub (analyticAt_const (v := cancelBranchIn p))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [cancelMatrix_apply])

/-- Analyticity of `lam ↦ (cancelMatrix lam p).det` on `ℂ`. -/
theorem cancelMatrix_det_analyticAt (lam : ℂ) (p : ℝ) :
    AnalyticAt ℂ (fun z ↦ (cancelMatrix z p).det) lam := by simp_rw [cancelMatrix_det]; fun_prop

private lemma mem_unitBall_complex_iff (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 ↔ x ^ 2 + y ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    ← Complex.normSq_eq_norm_sq, one_pow]
  simp [Complex.normSq_apply, pow_two]

private lemma cancelMatrix_det_eq_zero_iff (z : ℂ) (p : ℝ) :
    (cancelMatrix z p).det = 0 ↔ z = cancelBranchOut p ∨ z = cancelBranchIn p := by
  rw [cancelMatrix_det, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma cancelMatrix_zero_branch_eval :
    cancelBranchOut 0 = ((4 / 5 : ℝ) : ℂ) + ((-3 / 10 : ℝ) : ℂ) * Complex.I ∧
      cancelBranchIn 0 = ((6 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := by
  constructor <;> [rw [cancelBranchOut_apply]; rw [cancelBranchIn_apply]] <;> push_cast <;> ring

private lemma cancelMatrix_one_branch_eval :
    cancelBranchOut 1 = ((6 / 5 : ℝ) : ℂ) + ((-3 / 10 : ℝ) : ℂ) * Complex.I ∧
      cancelBranchIn 1 = ((4 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := by
  constructor <;> [rw [cancelBranchOut_apply]; rw [cancelBranchIn_apply]] <;> push_cast <;> ring

/-- At `p = 0`, the unique eigenvalue of `cancelMatrix · 0` in `Metric.ball 0 1` is
`4/5 - 3/10 * I`. -/
theorem cancelMatrix_zero_roots_in_ball :
    {z ∈ Metric.ball (0 : ℂ) 1 | (cancelMatrix z 0).det = 0} =
      {((4 / 5 : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, cancelMatrix_det_eq_zero_iff,
    cancelMatrix_zero_branch_eval.1, cancelMatrix_zero_branch_eval.2]
  have h1 : ((4 / 5 : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
    convert (mem_unitBall_complex_iff (4 / 5) (-3 / 10)).mpr (by norm_num) using 1
    push_cast; ring
  have h2 : ((6 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I ∉ Metric.ball (0 : ℂ) 1 := by
    rw [mem_unitBall_complex_iff]; norm_num
  refine ⟨fun ⟨hb, h⟩ ↦ h.elim (fun e ↦ by rw [e]; push_cast; ring) (fun e ↦ absurd (e ▸ hb) h2),
    fun e ↦ ⟨e ▸ h1, Or.inl (by rw [e]; push_cast; ring)⟩⟩

/-- At `p = 1`, the unique eigenvalue of `cancelMatrix · 1` in `Metric.ball 0 1` is
`4/5 + 3/10 * I`. -/
theorem cancelMatrix_one_roots_in_ball :
    {z ∈ Metric.ball (0 : ℂ) 1 | (cancelMatrix z 1).det = 0} =
      {((4 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, cancelMatrix_det_eq_zero_iff,
    cancelMatrix_one_branch_eval.1, cancelMatrix_one_branch_eval.2]
  have h1 : ((6 / 5 : ℝ) : ℂ) + ((-3 / 10 : ℝ) : ℂ) * Complex.I ∉ Metric.ball (0 : ℂ) 1 := by
    rw [mem_unitBall_complex_iff]; norm_num
  have h2 : ((4 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 :=
    (mem_unitBall_complex_iff (4 / 5) (3 / 10)).mpr (by norm_num)
  exact ⟨fun ⟨hb, h⟩ ↦ h.elim (fun e ↦ absurd (e ▸ hb) h1) id, fun e ↦ ⟨e ▸ h2, Or.inr e⟩⟩

/-- At `p = 1 / 2`, both eigenvalues `1 ∓ 3/10 * I` lie outside `Metric.ball 0 1`. -/
theorem cancelMatrix_half_roots_in_ball :
    {z ∈ Metric.ball (0 : ℂ) 1 | (cancelMatrix z (1 / 2)).det = 0} = ∅ := by
  ext z
  have ho : cancelBranchOut (1 / 2) = ((1 : ℝ) : ℂ) + ((-3 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [cancelBranchOut_apply]; push_cast; ring
  have hi : cancelBranchIn (1 / 2) = ((1 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [cancelBranchIn_apply]; push_cast; ring
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    cancelMatrix_det_eq_zero_iff, ho, hi]
  intro hb; rintro (rfl | rfl) <;> rw [mem_unitBall_complex_iff] at hb <;> norm_num at hb

private lemma analyticOrderNatAt_mul_sub_eq_one {a b : ℂ} (hab : a ≠ b) :
    analyticOrderNatAt (fun z : ℂ ↦ (z - a) * (z - b)) a = 1 := by
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ (z - a) * (z - b)) a := by fun_prop
  have hm : HasDerivAt (fun z : ℂ ↦ (z - a) * (z - b)) (1 * (a - b) + (a - a) * 1) a :=
    ((hasDerivAt_id a).sub_const a).mul ((hasDerivAt_id a).sub_const b)
  have hord : analyticOrderAt (fun z : ℂ ↦ (z - a) * (z - b)) a = 1 :=
    hana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
      (by rw [hm.deriv]; ring_nf; exact sub_ne_zero.mpr hab)
  simp [analyticOrderNatAt, hord]

private lemma isExactEigenvalueSample_singleton_fin1 {detF : ℂ → ℂ} {D : Set ℂ} {a : ℂ}
    (hroots : {z ∈ D | detF z = 0} = {a}) (hord : analyticOrderNatAt detF a = 1) :
    IsExactEigenvalueSample detF D (fun _ : Fin 1 ↦ a) := by
  have ha : a ∈ {z ∈ D | detF z = 0} := by rw [hroots]; rfl
  refine ⟨fun _ ↦ ha, fun z hzD hz0 ↦ ?_⟩
  have hz : z ∈ {w ∈ D | detF w = 0} := ⟨hzD, hz0⟩
  rw [hroots, Set.mem_singleton_iff] at hz; subst hz
  have hf : Finset.univ.filter (fun _ : Fin 1 ↦ z = z) = {0} := by ext i; fin_cases i; simp
  rw [hf, Finset.card_singleton, hord]

/-- Simultaneous exit/entrance cancellation theorem: `cancelMatrix` has exact `N₁ = 1` sample at
`p = 0` and `N₂ = 1` sample at `p = 1` inside `Metric.ball 0 1` (net migration `0`), so the unique
balanced match interpolates `4/5 - 3/10 * I` to `4/5 + 3/10 * I` and predicts `4/5` at `p = 1/2`,
even though neither true eigenvalue at `p = 1/2` lies in `Metric.ball 0 1` or within `3/10` of
`4/5`. -/
theorem cancelMatrix_cancellation_midpoint_error :
    let lam₁ : Fin 1 → ℂ := fun _ ↦ ((4 / 5 : ℝ) : ℂ) - ((3 / 10 : ℝ) : ℂ) * Complex.I
    let lam₂ : Fin 1 → ℂ := fun _ ↦ ((4 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I
    IsExactEigenvalueSample (fun z ↦ (cancelMatrix z 0).det) (Metric.ball 0 1) lam₁ ∧
      IsExactEigenvalueSample (fun z ↦ (cancelMatrix z 1).det) (Metric.ball 0 1) lam₂ ∧
      (∀ σ τ : Equiv.Perm (Fin 1), IsOptimalPairMatch (eigenvalueCost lam₁ lam₂) σ τ) ∧
      affineMatchedCurve 0 1 lam₁ lam₂ 1 1 0 (1 / 2) = ((4 / 5 : ℝ) : ℂ) ∧
      ((4 / 5 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ z : ℂ, (cancelMatrix z (1 / 2)).det = 0 →
        z ∉ Metric.ball (0 : ℂ) 1 ∧
          (3 / 10 : ℝ) < ‖affineMatchedCurve 0 1 lam₁ lam₂ 1 1 0 (1 / 2) - z‖) := by
  intro lam₁ lam₂
  have hne0 : cancelBranchOut 0 ≠ cancelBranchIn 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [cancelBranchOut_apply, cancelBranchIn_apply] at this
    norm_num at this
  have hne1 : cancelBranchIn 1 ≠ cancelBranchOut 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [cancelBranchOut_apply, cancelBranchIn_apply] at this
    norm_num at this
  have hord₁ : analyticOrderNatAt (fun w ↦ (cancelMatrix w 0).det) (lam₁ 0) = 1 := by
    simp_rw [cancelMatrix_det]
    rw [show lam₁ 0 = cancelBranchOut 0 by simp [lam₁, cancelBranchOut_apply]]
    exact analyticOrderNatAt_mul_sub_eq_one hne0
  have hord₂ : analyticOrderNatAt (fun w ↦ (cancelMatrix w 1).det) (lam₂ 0) = 1 := by
    have hs : (fun w ↦ (cancelMatrix w 1).det) =
        fun w ↦ (w - cancelBranchIn 1) * (w - cancelBranchOut 1) := by
      ext w; rw [cancelMatrix_det, mul_comm]
    rw [hs, show lam₂ 0 = cancelBranchIn 1 by simp [lam₂, cancelBranchIn_apply]; norm_num]
    exact analyticOrderNatAt_mul_sub_eq_one hne1
  have hmid : affineMatchedCurve 0 1 lam₁ lam₂ 1 1 0 (1 / 2) = ((4 / 5 : ℝ) : ℂ) := by
    simp only [affineMatchedCurve_apply, lam₁, lam₂]; push_cast; ring
  have hmid_ball : ((4 / 5 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using (mem_unitBall_complex_iff (4 / 5) 0).mpr (by norm_num)
  refine ⟨isExactEigenvalueSample_singleton_fin1 cancelMatrix_zero_roots_in_ball hord₁,
    isExactEigenvalueSample_singleton_fin1 cancelMatrix_one_roots_in_ball hord₂,
    fun σ τ σ' τ' ↦ by rw [Subsingleton.elim σ σ', Subsingleton.elim τ τ'],
    hmid, hmid_ball, fun z hzdet ↦ ⟨fun hzb ↦ ?_, ?_⟩⟩
  · have hm : z ∈ ({w ∈ Metric.ball (0 : ℂ) 1 | (cancelMatrix w (1 / 2)).det = 0} : Set ℂ) :=
      ⟨hzb, hzdet⟩
    rw [cancelMatrix_half_roots_in_ball] at hm; exact hm
  · rw [hmid]; rw [cancelMatrix_det_eq_zero_iff] at hzdet
    have hsq : (3 / 10 : ℝ) ^ 2 < Complex.normSq (((4 / 5 : ℝ) : ℂ) - z) := by
      rcases hzdet with rfl | rfl <;>
        simp [cancelBranchOut_apply, cancelBranchIn_apply, Complex.normSq_apply] <;> norm_num
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (((4 / 5 : ℝ) : ℂ) - z)]

end Papers.arxiv_2308_05335
