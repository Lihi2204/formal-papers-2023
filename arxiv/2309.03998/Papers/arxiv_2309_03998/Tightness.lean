module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Banert, Manu Upadhyaya, Pontus
   Giselsson, "The Chambolle--Pock method converges weakly with $\theta>1/2$ and
   $\tau\sigma\|L\|^2<4/(1+2\theta)$", arXiv:2309.03998, https://arxiv.org/abs/2309.03998, DOI:
   https://doi.org/10.1007/s11590-025-02250-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2309_03998.Lyapunov
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Chambolle–Pock Primal–Dual Method: Tightness Counterexample and Boundary Analysis

This module formalizes Section 5 (the one-dimensional counterexample showing tightness of the
step-size condition `τσ‖L‖² < 4 / (1 + 2θ)` for `θ > 1/2`) and Section 6 (boundary
square-summability and convergence of `x_{k+2} - x_k`, together with an `ℓ²(ℕ)` counterexample
demonstrating that unsquared `‖x_{k+2} - x_k‖` need not be summable) of Banert, Upadhyaya, and
Giselsson (`arXiv:2309.03998`).

## Main declarations

* `Papers.«arxiv-2309.03998».zeroIndicatorEReal`: extended-real indicator function `ι_{0}` on `ℝ`
  whose Fenchel conjugate is identically `0`.
* `Papers.«arxiv-2309.03998».counterexample_isChambollePockProblem`: verification that
  `min_x max_y x * y` satisfies `IsChambollePockProblem` with `‖L‖ = 1` and unique KKT point
  `(0, 0)`.
* `Papers.«arxiv-2309.03998».counterexample_iter_recurrence`: scalar and `2 × 2` matrix iteration
  recurrence in Section 5.
* `Papers.«arxiv-2309.03998».counterexampleEig₁`, `Papers.«arxiv-2309.03998».counterexampleEig₂`,
  and `Papers.«arxiv-2309.03998».counterexample_eigenvalues`: explicit eigenvalues and spectral
  bounds `λ₂ ≤ -1` and `λ₂ < λ₁ < 1` for `τσ ≥ 4 / (1 + 2θ)`.
* `Papers.«arxiv-2309.03998».counterexample_nonconvergence`: explicit diverging eigenvector
  trajectory proving that Theorem 2 is sharp.
* `Papers.«arxiv-2309.03998».counterexample_boundary_two_step`: two-step convergence
  `(x_{k+2}, y_{k+2}) - (x_k, y_k) → (0, 0)` on the boundary `τσ = 4 / (1 + 2θ)` for all
  `(x₀, y₀) ∈ ℝ × ℝ`.
* `Papers.«arxiv-2309.03998».boundary_two_step_sq_summable` and
  `Papers.«arxiv-2309.03998».boundary_two_step_tendsto_zero`: summability of `‖x_{k+2} - x_k‖²`
  and convergence `x_{k+2} - x_k → 0` on the boundary `τσ‖L‖² = 4 / (1 + 2θ)` in general Hilbert
  spaces.
* `Papers.«arxiv-2309.03998».lpZeroIndicator` and
  `Papers.«arxiv-2309.03998».boundary_two_step_norm_not_summable_counterexample`: supplementary
  Hilbert-space instance on `ℓ²(ℕ)` where `∑' k, ‖x_{k+2} - x_k‖² < ∞` holds while
  `∑_k ‖x_{k+2} - x_k‖` diverges, showing that the squared summability in Section 6 of `main.tex`
  cannot be strengthened to unsquared summability in general Hilbert spaces.

## Source correspondence

Read against `main.tex` (`arXiv:2309.03998v2`):

* Section 5 (`\label{sec:counterexample}`, lines 490–530):
  `Papers.«arxiv-2309.03998».zeroIndicatorEReal`,
  `Papers.«arxiv-2309.03998».counterexample_isChambollePockProblem`,
  `Papers.«arxiv-2309.03998».counterexample_iter_recurrence`,
  `Papers.«arxiv-2309.03998».counterexampleEig₁`,
  `Papers.«arxiv-2309.03998».counterexampleEig₂`,
  `Papers.«arxiv-2309.03998».counterexample_eigenvalues`,
  `Papers.«arxiv-2309.03998».counterexample_nonconvergence`,
  `Papers.«arxiv-2309.03998».counterexample_boundary_two_step`.
* Section 6 (`\label{sec:boundary}`, lines 532–557):
  `Papers.«arxiv-2309.03998».boundary_two_step_sq_summable`,
  `Papers.«arxiv-2309.03998».boundary_two_step_tendsto_zero`,
  `Papers.«arxiv-2309.03998».lpZeroIndicator`,
  `Papers.«arxiv-2309.03998».boundary_two_step_norm_not_summable_counterexample`.

## Supplementary note

Section 6 of `main.tex` (`arXiv:2309.03998v2`) establishes summability of
`(‖x_{k+2} - x_k‖²)_{k=0}^∞` (`boundary_two_step_sq_summable`), which implies
`‖x_{k+2} - x_k‖ → 0` (`boundary_two_step_tendsto_zero`). As a supplementary result,
`boundary_two_step_norm_not_summable_counterexample` shows that unsquared summability of
`(‖x_{k+2} - x_k‖)_{k=0}^∞` does not hold in general Hilbert spaces. See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2309_03998

open scoped ENNReal Matrix

noncomputable section

section PrivateZeroIndicatorHelpers

private def spaceZeroIndicator {E : Type*} [Zero E] (y : E) : EReal :=
  by
    classical
    exact if y = 0 then (0 : EReal) else ⊤

private theorem spaceZeroIndicator_apply {E : Type*} [Zero E] [DecidableEq E] (y : E) :
    spaceZeroIndicator y = if y = 0 then (0 : EReal) else ⊤ := by
  unfold spaceZeroIndicator
  congr 1

private theorem spaceZeroIndicator_isProper {E : Type*} [Zero E] :
    TauCeti.IsProper (spaceZeroIndicator (E := E)) := by
  classical
  have h1 : TauCeti.IsProper (fun y : E ↦ if y ∈ ({0} : Set E) then ((0 : ℝ) : EReal) else ⊤) :=
    TauCeti.isProper_ite ⟨0, rfl⟩ (fun _ ↦ (0 : ℝ))
  convert h1 using 1
  ext y
  simp [spaceZeroIndicator_apply]

private theorem spaceZeroIndicator_convex_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E] :
    Convex ℝ {p : E × ℝ | spaceZeroIndicator p.1 ≤ (p.2 : EReal)} := by
  classical
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, spaceZeroIndicator_apply] at hp hq ⊢
  split_ifs at hp hq with hp0 hq0
  · have h0 : (a • p + b • q).1 = 0 := by simp [hp0, hq0]
    simp only [h0, ↓reduceIte]
    exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp))
      (mul_nonneg hb (EReal.coe_nonneg.1 hq)))
  · exact absurd (top_le_iff.1 hq) (EReal.coe_ne_top _)
  · exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top _)
  · exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top _)

private theorem spaceZeroIndicator_lowerSemicontinuous {E : Type*} [TopologicalSpace E] [T1Space E]
    [Zero E] : LowerSemicontinuous (spaceZeroIndicator (E := E)) := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  by_cases ha : a = ⊤
  · subst ha
    have hset : spaceZeroIndicator (E := E) ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_top, Set.mem_univ]
    rw [hset]
    exact isClosed_univ
  · by_cases h0 : (0 : EReal) ≤ a
    · have hset : spaceZeroIndicator ⁻¹' Set.Iic a = ({0} : Set E) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff, spaceZeroIndicator_apply]
        split_ifs with hx
        · simp [hx, h0]
        · simp [hx, ha]
      rw [hset]
      exact isClosed_singleton
    · have hset : spaceZeroIndicator (E := E) ⁻¹' Set.Iic a = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
          spaceZeroIndicator_apply]
        split_ifs
        · exact h0
        · simp [ha]
      rw [hset]
      exact isClosed_empty

private theorem fenchelConjugate_spaceZeroIndicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) spaceZeroIndicator y = 0 := by
  classical
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun v ↦ ?_) ?_
  · simp only [spaceZeroIndicator_apply]
    split_ifs with hv
    · simp [hv]
    · simp
  · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ E) spaceZeroIndicator 0 y
    simpa [spaceZeroIndicator_apply] using h0

private theorem zero_convex_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E] :
    Convex ℝ {p : E × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private theorem mem_subdifferential_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x w : E) :
    w ∈ TauCeti.subdifferential (innerₗ E) (fun _ : E ↦ (0 : EReal)) x ↔ w = 0 := by
  rw [show (fun _ : E ↦ (0 : EReal)) = (fun _ : E ↦ ((0 : ℝ) : EReal)) from rfl,
    TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hw
    have h1 := hw (x + w)
    simp only [innerₗ_apply_apply, add_sub_cancel_left, zero_add,
      real_inner_self_eq_norm_sq] at h1
    have hnorm : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    exact norm_eq_zero.1 hnorm
  · rintro rfl x'
    simp

private theorem proximalMap_zero_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ : 0 < τ) (u : E) :
    TauCeti.proximalMap (fun _ : E ↦ (0 : EReal)) (Real.toNNReal τ) u = u := by
  change TauCeti.proximalMap (fun _ : E ↦ ((0 : ℝ) : EReal)) (Real.toNNReal τ) u = u
  rw [TauCeti.proximalMap_eq_self_iff_forall_le (TauCeti.isProper_coe (fun _ : E ↦ (0 : ℝ)))
    zero_convex_epigraph lowerSemicontinuous_const (Real.toNNReal_pos.2 hτ) u]
  intro _
  exact le_rfl

private theorem isKKTPoint_zero_spaceZeroIndicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] E) :
    IsKKTPoint (fun _ : E ↦ (0 : EReal)) spaceZeroIndicator L 0 0 := by
  rw [isKKTPoint_iff]
  refine ⟨?_, ?_⟩
  · rw [map_zero, neg_zero, mem_subdifferential_zero_iff]
  · have hconj : TauCeti.fenchelConjugate (innerₗ E) spaceZeroIndicator = fun _ : E ↦ (0 : EReal) :=
      funext fenchelConjugate_spaceZeroIndicator
    rw [hconj, map_zero, mem_subdifferential_zero_iff]

end PrivateZeroIndicatorHelpers

@[expose] public section

/-- Extended-real indicator function `ι_{0}` on `ℝ`, whose Fenchel conjugate is identically `0`
(Section 5, `main.tex:491–494`). -/
def zeroIndicatorEReal (y : ℝ) : EReal :=
  if y = 0 then (0 : EReal) else ⊤

/-- Extended-real indicator function `ι_{0}` on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
def lpZeroIndicator (y : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  by
    classical
    exact if y = 0 then (0 : EReal) else ⊤

end

public section

section OneDimCounterexample

/-- Defining formula for `zeroIndicatorEReal`. -/
theorem zeroIndicatorEReal_def (y : ℝ) :
    zeroIndicatorEReal y = if y = 0 then (0 : EReal) else ⊤ :=
  rfl

private theorem zeroIndicatorEReal_eq_spaceZeroIndicator :
    zeroIndicatorEReal = spaceZeroIndicator (E := ℝ) := by
  ext y
  simp [zeroIndicatorEReal, spaceZeroIndicator_apply]

/-- Section 5 (`\label{sec:counterexample}`, lines 491–494 of `main.tex`): the one-dimensional
saddle-point problem `min_{x ∈ ℝ} max_{y ∈ ℝ} x y` with `f = 0`, `g = ι_{0}` (`g^* = 0`), and
`L = id` satisfies `IsChambollePockProblem` with `‖L‖ = 1` and unique KKT point `(0, 0)`. -/
theorem counterexample_isChambollePockProblem :
    IsChambollePockProblem (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
      (ContinuousLinearMap.id ℝ ℝ) ∧
    ‖ContinuousLinearMap.id ℝ ℝ‖ = 1 ∧
    ∀ xStar yStar : ℝ,
      IsKKTPoint (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
        (ContinuousLinearMap.id ℝ ℝ) xStar yStar ↔ xStar = 0 ∧ yStar = 0 := by
  rw [zeroIndicatorEReal_eq_spaceZeroIndicator]
  refine ⟨?_, by simp, ?_⟩
  · rw [isChambollePockProblem_iff]
    refine ⟨TauCeti.isProper_coe (fun _ : ℝ ↦ (0 : ℝ)), zero_convex_epigraph,
      lowerSemicontinuous_const, spaceZeroIndicator_isProper, spaceZeroIndicator_convex_epigraph,
      spaceZeroIndicator_lowerSemicontinuous, ?_, 0, 0,
      isKKTPoint_zero_spaceZeroIndicator (ContinuousLinearMap.id ℝ ℝ)⟩
    intro h0
    have h1 : (ContinuousLinearMap.id ℝ ℝ) 1 = (0 : ℝ →L[ℝ] ℝ) 1 := by rw [h0]
    simp at h1
  · intro xStar yStar
    rw [isKKTPoint_iff]
    have hconj :
        TauCeti.fenchelConjugate (innerₗ ℝ) spaceZeroIndicator = fun _ : ℝ ↦ (0 : EReal) :=
      funext fenchelConjugate_spaceZeroIndicator
    rw [hconj, mem_subdifferential_zero_iff, mem_subdifferential_zero_iff]
    simp [ContinuousLinearMap.adjoint_id, and_comm]

/-- Section 5 (`main.tex:496–514`): scalar and `2 × 2` matrix recurrence of the Chambolle–Pock
iterates for `f = 0`, `g = ι_{0}`, `L = id`, and `τ, σ > 0`. -/
theorem counterexample_iter_recurrence {τ σ θ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (x₀ y₀ : ℝ) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
      (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
      (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ n).2
    x (k + 1) = x k - τ * y k ∧
    y (k + 1) = y k + σ * (x (k + 1) + θ * (x (k + 1) - x k)) ∧
    ![x (k + 1), y (k + 1)] =
      !![(1 : ℝ), -τ; σ, 1 - τ * σ * (1 + θ)] *ᵥ ![x k, y k] := by
  dsimp only
  rw [zeroIndicatorEReal_eq_spaceZeroIndicator]
  have hconj :
      TauCeti.fenchelConjugate (innerₗ ℝ) spaceZeroIndicator = fun _ : ℝ ↦ (0 : EReal) :=
    funext fenchelConjugate_spaceZeroIndicator
  have hx :
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 1)).1 =
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1 -
        τ * (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2 := by
    rw [chambollePockIter_succ, chambollePockStep_fst, proximalMap_zero_real hτ]
    simp [ContinuousLinearMap.adjoint_id, smul_eq_mul]
  have hy :
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 1)).2 =
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2 +
        σ * ((chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 1)).1 +
          θ * ((chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 1)).1 -
            (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
              (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1)) := by
    rw [chambollePockIter_succ, chambollePockStep_snd, hconj, proximalMap_zero_real hσ]
    simp [smul_eq_mul]
  have hy' :
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 1)).2 =
      σ * (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1 +
        (1 - τ * σ * (1 + θ)) *
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) spaceZeroIndicator
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2 := by
    rw [hy, hx]
    ring
  refine ⟨hx, hy, ?_⟩
  rw [hx, hy']
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Larger eigenvalue `λ₁` of the Section 5 iteration matrix (`main.tex:517`). -/
def counterexampleEig₁ (τ σ θ : ℝ) : ℝ :=
  (1 / 2) * (2 - τ * σ * (1 + θ) + Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)))

/-- Smaller eigenvalue `λ₂` of the Section 5 iteration matrix (`main.tex:521`). -/
def counterexampleEig₂ (τ σ θ : ℝ) : ℝ :=
  (1 / 2) * (2 - τ * σ * (1 + θ) - Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)))

private theorem counterexample_discriminant_pos {τ σ θ : ℝ} (hθ : 1 / 2 < θ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hstep : 4 / (1 + 2 * θ) ≤ τ * σ) :
    0 < τ * σ * (τ * σ * (1 + θ) ^ 2 - 4) := by
  have hden : 0 < 1 + 2 * θ := by linarith
  have hts : 0 < τ * σ := mul_pos hτ hσ
  have hmul : 4 ≤ τ * σ * (1 + 2 * θ) := (div_le_iff₀ hden).1 hstep
  have hquad : 0 < τ * σ * (1 + θ) ^ 2 - 4 := by
    have hdiff :
        (τ * σ * (1 + θ) ^ 2 - 4) * (1 + 2 * θ) =
          (τ * σ * (1 + 2 * θ) - 4) * (1 + θ) ^ 2 + 4 * θ ^ 2 := by ring
    have hpos : 0 < (τ * σ * (1 + 2 * θ) - 4) * (1 + θ) ^ 2 + 4 * θ ^ 2 := by nlinarith
    nlinarith
  exact mul_pos hts hquad

private theorem counterexample_charpoly {τ σ θ μ : ℝ}
    (hdisc : 0 ≤ τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))
    (hμ : μ = counterexampleEig₁ τ σ θ ∨ μ = counterexampleEig₂ τ σ θ) :
    μ ^ 2 - (2 - τ * σ * (1 + θ)) * μ + (1 - τ * σ * θ) = 0 := by
  set r : ℝ := Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))
  have hsq : r ^ 2 = τ * σ * (τ * σ * (1 + θ) ^ 2 - 4) := Real.sq_sqrt hdisc
  rcases hμ with rfl | rfl
  · change ((1 / 2) * (2 - τ * σ * (1 + θ) + r)) ^ 2 -
        (2 - τ * σ * (1 + θ)) * ((1 / 2) * (2 - τ * σ * (1 + θ) + r)) + (1 - τ * σ * θ) = 0
    ring_nf
    rw [hsq]
    ring
  · change ((1 / 2) * (2 - τ * σ * (1 + θ) - r)) ^ 2 -
        (2 - τ * σ * (1 + θ)) * ((1 / 2) * (2 - τ * σ * (1 + θ) - r)) + (1 - τ * σ * θ) = 0
    ring_nf
    rw [hsq]
    ring

private theorem counterexample_eigvec_mulVec {τ σ θ μ : ℝ}
    (hchar : μ ^ 2 - (2 - τ * σ * (1 + θ)) * μ + (1 - τ * σ * θ) = 0) :
    !![(1 : ℝ), -τ; σ, 1 - τ * σ * (1 + θ)] *ᵥ ![τ, 1 - μ] = μ • ![τ, 1 - μ] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination hchar

/-- Section 5 (`main.tex:516–527`): whenever `θ > 1/2`, `τ, σ > 0`, and `τσ ≥ 4 / (1 + 2θ)`, the
discriminant is strictly positive, `counterexampleEig₁` and `counterexampleEig₂` are real
eigenvalues of the iteration matrix with nonzero eigenvectors `![τ, 1 - λᵢ]`, and they satisfy
`λ₂ ≤ -1` (with equality iff `τσ = 4 / (1 + 2θ)`) and `λ₂ < λ₁ < 1`. -/
theorem counterexample_eigenvalues {τ σ θ : ℝ} (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : 4 / (1 + 2 * θ) ≤ τ * σ) :
    0 < τ * σ * (τ * σ * (1 + θ) ^ 2 - 4) ∧
    (counterexampleEig₁ τ σ θ) ^ 2 - (2 - τ * σ * (1 + θ)) * counterexampleEig₁ τ σ θ +
      (1 - τ * σ * θ) = 0 ∧
    (counterexampleEig₂ τ σ θ) ^ 2 - (2 - τ * σ * (1 + θ)) * counterexampleEig₂ τ σ θ +
      (1 - τ * σ * θ) = 0 ∧
    !![(1 : ℝ), -τ; σ, 1 - τ * σ * (1 + θ)] *ᵥ ![τ, 1 - counterexampleEig₁ τ σ θ] =
      counterexampleEig₁ τ σ θ • ![τ, 1 - counterexampleEig₁ τ σ θ] ∧
    !![(1 : ℝ), -τ; σ, 1 - τ * σ * (1 + θ)] *ᵥ ![τ, 1 - counterexampleEig₂ τ σ θ] =
      counterexampleEig₂ τ σ θ • ![τ, 1 - counterexampleEig₂ τ σ θ] ∧
    counterexampleEig₂ τ σ θ ≤ -1 ∧
    (counterexampleEig₂ τ σ θ = -1 ↔ τ * σ = 4 / (1 + 2 * θ)) ∧
    counterexampleEig₂ τ σ θ < counterexampleEig₁ τ σ θ ∧
    counterexampleEig₁ τ σ θ < 1 := by
  have hden : 0 < 1 + 2 * θ := by linarith
  have hts : 0 < τ * σ := mul_pos hτ hσ
  have hdisc := counterexample_discriminant_pos hθ hτ hσ hstep
  have hsqrt_pos : 0 < Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)) := Real.sqrt_pos.2 hdisc
  have hsqrt_sq : (Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))) ^ 2 =
      τ * σ * (τ * σ * (1 + θ) ^ 2 - 4) := Real.sq_sqrt hdisc.le
  have hchar₁ := counterexample_charpoly hdisc.le (Or.inl rfl)
  have hchar₂ := counterexample_charpoly hdisc.le (Or.inr rfl)
  have hmul : 4 ≤ τ * σ * (1 + 2 * θ) := (div_le_iff₀ hden).1 hstep
  have hident :
      (Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))) ^ 2 - (4 - τ * σ * (1 + θ)) ^ 2 =
        4 * (τ * σ * (1 + 2 * θ) - 4) := by
    rw [hsqrt_sq]
    ring
  have heig₂_le : counterexampleEig₂ τ σ θ ≤ -1 := by
    have hsq_le : (4 - τ * σ * (1 + θ)) ^ 2 ≤
        (Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))) ^ 2 := by linarith
    have hlin : 4 - τ * σ * (1 + θ) ≤ Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)) := by
      nlinarith [hsqrt_pos]
    dsimp [counterexampleEig₂]
    linarith
  have heig₂_eq : counterexampleEig₂ τ σ θ = -1 ↔ τ * σ = 4 / (1 + 2 * θ) := by
    constructor
    · intro heq
      have hlin : Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)) = 4 - τ * σ * (1 + θ) := by
        dsimp [counterexampleEig₂] at heq
        linarith
      have hsq_eq : (Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))) ^ 2 =
          (4 - τ * σ * (1 + θ)) ^ 2 := by rw [hlin]
      have hzero : τ * σ * (1 + 2 * θ) = 4 := by linarith
      exact (eq_div_iff hden.ne').2 hzero
    · intro hEq
      have hzero : τ * σ * (1 + 2 * θ) = 4 := (eq_div_iff hden.ne').1 hEq
      have hnonneg : 0 ≤ 4 - τ * σ * (1 + θ) := by
        rw [hEq]
        have : 0 < 4 * θ / (1 + 2 * θ) := div_pos (by linarith) hden
        have hid : 4 - (4 / (1 + 2 * θ)) * (1 + θ) = 4 * θ / (1 + 2 * θ) := by
          field_simp [hden.ne']
          ring
        linarith
      have hsq_eq : (Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4))) ^ 2 =
          (4 - τ * σ * (1 + θ)) ^ 2 := by linarith
      have hlin : Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)) = 4 - τ * σ * (1 + θ) := by
        nlinarith [hsqrt_pos, hnonneg]
      dsimp [counterexampleEig₂]
      linarith
  have heig_lt : counterexampleEig₂ τ σ θ < counterexampleEig₁ τ σ θ := by
    dsimp [counterexampleEig₁, counterexampleEig₂]
    linarith
  have heig₁_lt : counterexampleEig₁ τ σ θ < 1 := by
    have hprod_pos : 0 < τ * σ * (1 + θ) := by positivity
    have hsqrt_lt : Real.sqrt (τ * σ * (τ * σ * (1 + θ) ^ 2 - 4)) < τ * σ * (1 + θ) := by
      rw [Real.sqrt_lt' hprod_pos]
      nlinarith
    dsimp [counterexampleEig₁]
    linarith
  exact ⟨hdisc, hchar₁, hchar₂, counterexample_eigvec_mulVec hchar₁,
    counterexample_eigvec_mulVec hchar₂, heig₂_le, heig₂_eq, heig_lt, heig₁_lt⟩

/-- Section 5 (`main.tex:527`): starting from `(x₀, y₀) = (τ, 1 - λ₂)`, the iterates follow the
exact eigenvector trajectory `(λ₂ ^ k * τ, λ₂ ^ k * (1 - λ₂))` with `λ₂ ≤ -1`, hence fail to
converge in `ℝ × ℝ`. This proves that Theorem 2 is sharp. -/
theorem counterexample_nonconvergence {τ σ θ : ℝ} (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : 4 / (1 + 2 * θ) ≤ τ * σ) :
    let lam₂ := counterexampleEig₂ τ σ θ
    (∀ k : ℕ,
      chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ τ (1 - lam₂) k =
        (lam₂ ^ k * τ, lam₂ ^ k * (1 - lam₂))) ∧
    ¬ ∃ p : ℝ × ℝ,
      Filter.Tendsto
        (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ τ (1 - lam₂))
        Filter.atTop (nhds p) := by
  dsimp only
  set lam₂ := counterexampleEig₂ τ σ θ
  obtain ⟨_, _, hchar₂, _, _, hlam₂_le, _, _, _⟩ := counterexample_eigenvalues hθ hτ hσ hstep
  have htraj : ∀ k : ℕ,
      chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ τ (1 - lam₂) k =
        (lam₂ ^ k * τ, lam₂ ^ k * (1 - lam₂)) := by
    intro k
    induction k with
    | zero => simp [chambollePockIter_zero]
    | succ k ih =>
      obtain ⟨hx, hy, _⟩ := counterexample_iter_recurrence hτ hσ τ (1 - lam₂) k
      dsimp only at hx hy
      rw [ih] at hx hy
      dsimp only at hx hy
      ext
      · rw [hx]
        ring
      · rw [hy, hx]
        linear_combination (lam₂ ^ k) * hchar₂
  refine ⟨htraj, ?_⟩
  rintro ⟨p, hp⟩
  have hfst : Filter.Tendsto (fun k : ℕ ↦ lam₂ ^ k * τ) Filter.atTop (nhds p.1) := by
    have h1 := (continuous_fst.tendsto p).comp hp
    simpa [Function.comp_def, htraj] using h1
  have hfst_succ : Filter.Tendsto (fun k : ℕ ↦ lam₂ ^ (k + 1) * τ) Filter.atTop (nhds p.1) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hfst
  have hfst_mul :
      Filter.Tendsto (fun k : ℕ ↦ lam₂ * (lam₂ ^ k * τ)) Filter.atTop (nhds (lam₂ * p.1)) :=
    hfst.const_mul lam₂
  have hmul_eq : (fun k : ℕ ↦ lam₂ ^ (k + 1) * τ) = (fun k : ℕ ↦ lam₂ * (lam₂ ^ k * τ)) := by
    ext k
    ring
  rw [hmul_eq] at hfst_succ
  have hp1_eq : lam₂ * p.1 = p.1 := tendsto_nhds_unique hfst_mul hfst_succ
  have hp1_zero : p.1 = 0 := by
    have hne : lam₂ - 1 ≠ 0 := by linarith
    have hprod : (lam₂ - 1) * p.1 = 0 := by linarith
    exact (mul_eq_zero.1 hprod).resolve_left hne
  rw [hp1_zero] at hfst
  have habs : Filter.Tendsto (fun k : ℕ ↦ |lam₂ ^ k * τ|) Filter.atTop (nhds |(0 : ℝ)|) :=
    (continuous_abs.tendsto 0).comp hfst
  rw [abs_zero, Metric.tendsto_atTop] at habs
  obtain ⟨N, hN⟩ := habs (τ / 2) (half_pos hτ)
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_abs, abs_mul, abs_pow, abs_of_pos hτ] at hN0
  have habs_ge : 1 ≤ |lam₂| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hpow_ge : 1 ≤ |lam₂| ^ N := one_le_pow₀ habs_ge
  linarith [mul_le_mul_of_nonneg_right hpow_ge hτ.le]

/-- Section 5 (`main.tex:529–530`): on the boundary `τσ = 4 / (1 + 2θ)` with `θ > 1/2` and
`τ, σ > 0`, we have `λ₂ = -1`, `|λ₁| < 1`, and for every initial point `(x₀, y₀) ∈ ℝ × ℝ`, the
two-step difference `(x_{k+2}, y_{k+2}) - (x_k, y_k)` converges to `(0, 0)` as `k → ∞`. -/
theorem counterexample_boundary_two_step {τ σ θ : ℝ} (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ = 4 / (1 + 2 * θ)) (x₀ y₀ : ℝ) :
    let x := fun n ↦ (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
      (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
      (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ n).2
    counterexampleEig₂ τ σ θ = -1 ∧
    |counterexampleEig₁ τ σ θ| < 1 ∧
    Filter.Tendsto (fun k : ℕ ↦ (x (k + 2) - x k, y (k + 2) - y k)) Filter.atTop (nhds (0, 0)) := by
  dsimp only
  set lam₁ := counterexampleEig₁ τ σ θ
  set lam₂ := counterexampleEig₂ τ σ θ
  obtain ⟨_, hchar₁, hchar₂, _, _, _, heig₂_eq, heig_lt, heig₁_lt⟩ :=
    counterexample_eigenvalues hθ hτ hσ (by linarith [hstep])
  have hlam₂ : lam₂ = -1 := heig₂_eq.2 hstep
  have hlam₁_abs : |lam₁| < 1 := abs_lt.2 ⟨by linarith, heig₁_lt⟩
  have hlam_sub : lam₁ - lam₂ ≠ 0 := by linarith
  have hlam_add : -lam₂ + lam₁ ≠ 0 := by linarith
  have hdet_ne : τ * (lam₁ - lam₂) ≠ 0 := mul_ne_zero hτ.ne' hlam_sub
  set c₁ : ℝ := ((1 - lam₂) * x₀ - τ * y₀) / (τ * (lam₁ - lam₂))
  set c₂ : ℝ := (τ * y₀ - (1 - lam₁) * x₀) / (τ * (lam₁ - lam₂))
  have hdecomp : ∀ k : ℕ,
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1 =
        c₁ * lam₁ ^ k * τ + c₂ * lam₂ ^ k * τ ∧
      (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2 =
        c₁ * lam₁ ^ k * (1 - lam₁) + c₂ * lam₂ ^ k * (1 - lam₂) := by
    intro k
    induction k with
    | zero =>
      simp only [chambollePockIter_zero, pow_zero, mul_one, c₁, c₂]
      constructor <;>
        field_simp [hdet_ne, hlam_sub, hlam_add] <;>
        ring
    | succ k ih =>
      obtain ⟨hx, hy, _⟩ := counterexample_iter_recurrence hτ hσ x₀ y₀ k
      dsimp only at hx hy
      rw [ih.1, ih.2] at hx hy
      refine ⟨?_, ?_⟩
      · rw [hx]
        ring
      · rw [hy, hx]
        linear_combination (c₁ * lam₁ ^ k) * hchar₁ + (c₂ * lam₂ ^ k) * hchar₂
  have hpow : Filter.Tendsto (fun k : ℕ ↦ lam₁ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlam₁_abs
  have hx_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 2)).1 -
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1)
        Filter.atTop (nhds 0) := by
    have hform :
        (fun k : ℕ ↦
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 2)).1 -
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).1) =
        fun k : ℕ ↦ (c₁ * (lam₁ ^ 2 - 1) * τ) * lam₁ ^ k := by
      ext k
      rw [(hdecomp (k + 2)).1, (hdecomp k).1, hlam₂]
      ring
    rw [hform]
    simpa using hpow.const_mul (c₁ * (lam₁ ^ 2 - 1) * τ)
  have hy_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 2)).2 -
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2)
        Filter.atTop (nhds 0) := by
    have hform :
        (fun k : ℕ ↦
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ (k + 2)).2 -
          (chambollePockIter (fun _ : ℝ ↦ (0 : EReal)) zeroIndicatorEReal
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ x₀ y₀ k).2) =
        fun k : ℕ ↦ (c₁ * (lam₁ ^ 2 - 1) * (1 - lam₁)) * lam₁ ^ k := by
      ext k
      rw [(hdecomp (k + 2)).2, (hdecomp k).2, hlam₂]
      ring
    rw [hform]
    simpa using hpow.const_mul (c₁ * (lam₁ ^ 2 - 1) * (1 - lam₁))
  exact ⟨hlam₂, hlam₁_abs, hx_tendsto.prodMk_nhds hy_tendsto⟩

end OneDimCounterexample

section BoundaryConvergence

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Section 6 (`\label{sec:boundary}`, lines 535–556 of `main.tex`): on the boundary
`τσ‖L‖² = 4 / (1 + 2θ)` with `θ > 1/2` and `τ, σ > 0`, the squared two-step primal differences
`(‖x_{k+2} - x_k‖²)_{k=0}^∞` are summable with explicit Lyapunov energy bound. -/
theorem boundary_two_step_sq_summable {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 = 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    Summable (fun k : ℕ ↦ ‖x (k + 2) - x k‖ ^ 2) ∧
    ∑' k : ℕ, ‖x (k + 2) - x k‖ ^ 2 ≤
      (4 * τ * (1 + 2 * θ) / (2 * θ - 1)) * lyapunovEnergy f L τ σ θ xStar yStar x y 0 := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  set c : ℝ := (2 * θ - 1) / (4 * τ * (1 + 2 * θ))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact div_pos (by linarith) (by positivity)
  have hstep_le : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ) := hstep.le
  have hstep_bound : ∀ k : ℕ,
      c * ‖x (k + 2) - x k‖ ^ 2 ≤
        lyapunovEnergy f L τ σ θ xStar yStar x y k -
          lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) := by
    intro k
    have hlyap := lyapunov_inequality_boundary hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt
      hθ hτ hσ hstep x₀ y₀ k
    have hFk := primalGapSeq_nonneg (g := g) (σ := σ) (θ := θ) hf hf_conv hf_lsc hkkt hτ x₀ y₀ k
    have hGk := dualGapSeq_nonneg (f := f) (L := L) (τ := τ) (θ := θ)
      hg hg_conv hg_lsc hkkt hσ x₀ y₀ k
    have hquad :
        0 ≤ (1 / (2 * σ)) *
          ‖y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ ^ 2 := by positivity
    dsimp only [x, y, c] at hlyap ⊢
    linarith
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2 ≤
        (4 * τ * (1 + 2 * θ) / (2 * θ - 1)) * lyapunovEnergy f L τ σ θ xStar yStar x y 0 := by
    intro N
    have hsum_le :
        c * ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2 ≤
          lyapunovEnergy f L τ σ θ xStar yStar x y 0 -
            lyapunovEnergy f L τ σ θ xStar yStar x y N := by
      calc
        c * ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2 =
            ∑ k ∈ Finset.range N, c * ‖x (k + 2) - x k‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range N,
              (lyapunovEnergy f L τ σ θ xStar yStar x y k -
                lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hstep_bound k
        _ = lyapunovEnergy f L τ σ θ xStar yStar x y 0 -
              lyapunovEnergy f L τ σ θ xStar yStar x y N :=
            Finset.sum_range_sub' _ N
    have hVN := lyapunovEnergy_nonneg hf hf_conv hf_lsc hkkt hθ.le hτ hσ hstep_le x₀ y₀ N
    dsimp only [x, y] at hVN
    have hmul_le :
        c * ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2 ≤
          lyapunovEnergy f L τ σ θ xStar yStar x y 0 := by linarith
    have hinv : c⁻¹ = 4 * τ * (1 + 2 * θ) / (2 * θ - 1) := by
      dsimp [c]
      rw [inv_div]
    calc
      ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2 =
          c⁻¹ * (c * ∑ k ∈ Finset.range N, ‖x (k + 2) - x k‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * lyapunovEnergy f L τ σ θ xStar yStar x y 0 :=
        mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.2 hc_pos.le)
      _ = (4 * τ * (1 + 2 * θ) / (2 * θ - 1)) * lyapunovEnergy f L τ σ θ xStar yStar x y 0 := by
        rw [hinv]
  have hnonneg : ∀ k : ℕ, 0 ≤ ‖x (k + 2) - x k‖ ^ 2 := fun _ ↦ sq_nonneg _
  exact ⟨summable_of_sum_range_le hnonneg hpartial,
    Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

/-- Corollary of `boundary_two_step_sq_summable` (Section 6, `main.tex:535`): on the boundary
`τσ‖L‖² = 4 / (1 + 2θ)` with `θ > 1/2` and `τ, σ > 0`, `‖x_{k+2} - x_k‖ → 0` and
`x_{k+2} - x_k → 0` as `k → ∞`. -/
theorem boundary_two_step_tendsto_zero {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 = 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    Filter.Tendsto (fun k : ℕ ↦ ‖x (k + 2) - x k‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k : ℕ ↦ x (k + 2) - x k) Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨hsum, _⟩ := boundary_two_step_sq_summable hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt
    hθ hτ hσ hstep x₀ y₀
  dsimp only at hsum
  have hsq_tendsto := hsum.tendsto_atTop_zero
  have hnorm_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦
          ‖(chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1 -
            (chambollePockIter f g L τ σ θ x₀ y₀ k).1‖)
        Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨hnorm_tendsto, tendsto_zero_iff_norm_tendsto_zero.2 hnorm_tendsto⟩

end BoundaryConvergence

section InfiniteDimBoundaryCounterexample

/-- Defining formula for `lpZeroIndicator`. -/
theorem lpZeroIndicator_def (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpZeroIndicator y = by classical exact if y = 0 then (0 : EReal) else ⊤ :=
  rfl

private theorem lpZeroIndicator_eq_spaceZeroIndicator :
    lpZeroIndicator = spaceZeroIndicator (E := lp (fun _ : ℕ ↦ ℝ) 2) := by
  ext y
  simp only [lpZeroIndicator, spaceZeroIndicator]
  congr 1

private def boundaryDiagWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.sqrt (1 - ((2 : ℝ) ^ (n + 4))⁻¹)

private theorem boundaryDiagWeight_succ_sq (n : ℕ) :
    (boundaryDiagWeight (n + 1)) ^ 2 = 1 - ((2 : ℝ) ^ (n + 4))⁻¹ := by
  dsimp [boundaryDiagWeight]
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
    have h1 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (n + 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hinv : ((2 : ℝ) ^ (n + 4))⁻¹ ≤ 1 / 16 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  exact Real.sq_sqrt (by linarith)

private theorem boundaryDiagWeight_pos (n : ℕ) : 0 < boundaryDiagWeight n := by
  cases n with
  | zero => simp [boundaryDiagWeight]
  | succ n =>
    dsimp [boundaryDiagWeight]
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
      have h1 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (n + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hinv : ((2 : ℝ) ^ (n + 4))⁻¹ ≤ 1 / 16 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    exact Real.sqrt_pos.2 (by linarith)

private theorem boundaryDiagWeight_le_one (n : ℕ) : boundaryDiagWeight n ≤ 1 := by
  cases n with
  | zero => simp [boundaryDiagWeight]
  | succ n =>
    have hsq := boundaryDiagWeight_succ_sq n
    have hpos := boundaryDiagWeight_pos (n + 1)
    have hinv : 0 < ((2 : ℝ) ^ (n + 4))⁻¹ := by positivity
    nlinarith

private def boundaryDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun n ↦ boundaryDiagWeight n * u n,
          (lp.memℓp u).norm.mono fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boundaryDiagWeight_pos n)]
            exact mul_le_of_le_one_left (abs_nonneg _) (boundaryDiagWeight_le_one n)⟩
      map_add' := fun u v ↦ lp.ext <| funext fun n ↦ by
        change boundaryDiagWeight n * (u n + v n) =
          boundaryDiagWeight n * u n + boundaryDiagWeight n * v n
        ring
      map_smul' := fun c u ↦ lp.ext <| funext fun n ↦ by
        change boundaryDiagWeight n * (c * u n) = c * (boundaryDiagWeight n * u n)
        ring }
    1
    fun u ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (x := (⟨fun n ↦ boundaryDiagWeight n * u n,
          (lp.memℓp u).norm.mono fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boundaryDiagWeight_pos n)]
            exact mul_le_of_le_one_left (abs_nonneg _) (boundaryDiagWeight_le_one n)⟩ :
          lp (fun _ : ℕ ↦ ℝ) 2))
        (y := u)
        fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boundaryDiagWeight_pos n)]
        exact mul_le_of_le_one_left (abs_nonneg _) (boundaryDiagWeight_le_one n)

private theorem boundaryDiagOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (boundaryDiagOp u) n = boundaryDiagWeight n * u n :=
  rfl

private theorem boundaryDiagOp_norm : ‖boundaryDiagOp‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hsingle : boundaryDiagOp e₀ = e₀ := by
    refine lp.ext (funext fun n ↦ ?_)
    cases n <;> simp [e₀, boundaryDiagOp_apply, boundaryDiagWeight]
  have hnorm_single : ‖e₀‖ = 1 := by
    rw [lp.norm_single (by norm_num)]
    simp
  have hle := boundaryDiagOp.le_opNorm e₀
  rw [hsingle, hnorm_single, mul_one] at hle
  exact hle

private theorem boundaryDiagOp_adjoint : boundaryDiagOp.adjoint = boundaryDiagOp := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  simp [boundaryDiagOp_apply]
  ring

private def boundaryInitPrimal : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ ((n + 1 : ℝ))⁻¹, by
    refine memℓp_gen ?_
    have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hp]
    have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)
      have h3 := (summable_nat_add_iff 1).2 h2
      simpa only [Nat.cast_add, Nat.cast_one] using h3
    refine hsum.congr fun n ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1), inv_pow]⟩

private theorem boundaryInitPrimal_apply (n : ℕ) : boundaryInitPrimal n = ((n + 1 : ℝ))⁻¹ :=
  rfl

private theorem boundary_coord_recurrence (k n : ℕ) :
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun _ ↦ (0 : EReal)
    let τ := 2 / Real.sqrt 3
    let σ := 2 / Real.sqrt 3
    let θ := (1 : ℝ)
    let x := fun m ↦ (chambollePockIter f lpZeroIndicator boundaryDiagOp τ σ θ
      boundaryInitPrimal 0 m).1
    let y := fun m ↦ (chambollePockIter f lpZeroIndicator boundaryDiagOp τ σ θ
      boundaryInitPrimal 0 m).2
    x (k + 1) n = x k n - τ * boundaryDiagWeight n * y k n ∧
    y (k + 1) n =
      y k n + σ * boundaryDiagWeight n * (x (k + 1) n + θ * (x (k + 1) n - x k n)) := by
  dsimp only
  rw [lpZeroIndicator_eq_spaceZeroIndicator]
  have hτ : 0 < 2 / Real.sqrt 3 := by positivity
  have hconj :
      TauCeti.fenchelConjugate (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) spaceZeroIndicator =
        fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (0 : EReal) :=
    funext fenchelConjugate_spaceZeroIndicator
  have hx :
      (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 (k + 1)).1 n =
      (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 k).1 n -
        2 / Real.sqrt 3 * boundaryDiagWeight n *
          (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
            (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 k).2 n := by
    rw [chambollePockIter_succ, chambollePockStep_fst, proximalMap_zero_real hτ,
      boundaryDiagOp_adjoint, lp.coeFn_sub, lp.coeFn_smul]
    simp [boundaryDiagOp_apply, mul_assoc]
  have hy :
      (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 (k + 1)).2 n =
      (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 k).2 n +
        2 / Real.sqrt 3 * boundaryDiagWeight n *
          ((chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
            (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 (k + 1)).1 n +
            1 * ((chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
              (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 (k + 1)).1 n -
              (chambollePockIter (fun _ ↦ (0 : EReal)) spaceZeroIndicator boundaryDiagOp
                (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 k).1 n)) := by
    rw [chambollePockIter_succ, chambollePockStep_snd, hconj, proximalMap_zero_real hτ]
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, boundaryDiagOp_apply, mul_assoc]
  exact ⟨hx, hy⟩

private theorem three_mul_pow_two_le_pow_two_pow {j : ℕ} (hj : 4 ≤ j) :
    3 * (2 : ℝ) ^ (j + 4) ≤ (2 : ℝ) ^ (2 ^ j) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow_ge : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      calc
        2 ^ j + 1 ≤ 2 ^ j + 2 ^ j := Nat.add_le_add_left this _
        _ = 2 ^ (j + 1) := by ring
    calc
      3 * (2 : ℝ) ^ (j + 1 + 4) = 2 * (3 * (2 : ℝ) ^ (j + 4)) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (2 ^ j) := by linarith
      _ = (2 : ℝ) ^ (2 ^ j + 1) := by ring
      _ ≤ (2 : ℝ) ^ (2 ^ (j + 1)) :=
        pow_le_pow_right₀ (by norm_num) hpow_ge

private theorem boundary_coord_block_lower_bound {j k : ℕ} (hj : 4 ≤ j)
    (hk_lo : 2 ^ j ≤ k) (hk_hi : k < 2 ^ (j + 1)) :
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun _ ↦ (0 : EReal)
    let τ := 2 / Real.sqrt 3
    let σ := 2 / Real.sqrt 3
    let θ := (1 : ℝ)
    let x := fun m ↦ (chambollePockIter f lpZeroIndicator boundaryDiagOp τ σ θ
      boundaryInitPrimal 0 m).1
    (1 / 2) * ((j + 2 : ℝ))⁻¹ * ((2 : ℝ) ^ (j + 4))⁻¹ ≤ ‖x (k + 2) - x k‖ := by
  dsimp only
  set τ : ℝ := 2 / Real.sqrt 3
  set δ : ℝ := ((2 : ℝ) ^ (j + 4))⁻¹
  set a : ℝ := boundaryDiagWeight (j + 1)
  have hτ_pos : 0 < τ := by positivity
  have ha_pos : 0 < a := boundaryDiagWeight_pos (j + 1)
  have ha_sq : a ^ 2 = 1 - δ := boundaryDiagWeight_succ_sq j
  have hτ_sq : τ ^ 2 = 4 / 3 := by
    dsimp [τ]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hprod : (τ * a) * (τ * a) = (4 / 3) * (1 - δ) := by
    calc
      (τ * a) * (τ * a) = τ ^ 2 * a ^ 2 := by ring
      _ = (4 / 3) * (1 - δ) := by rw [hτ_sq, ha_sq]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 256 := by
    dsimp [δ]
    have h1 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hrad_pos : 0 < (1 - δ) * (1 - 4 * δ) := by nlinarith
  set s : ℝ := Real.sqrt ((1 - δ) * (1 - 4 * δ))
  have hs_pos : 0 < s := Real.sqrt_pos.2 hrad_pos
  have hs_sq : s ^ 2 = (1 - δ) * (1 - 4 * δ) := Real.sq_sqrt hrad_pos.le
  set μ₁ : ℝ := ((-1 + 4 * δ) + 2 * s) / 3
  set μ₂ : ℝ := ((-1 + 4 * δ) - 2 * s) / 3
  have hs_le : s ≤ 1 - δ := by
    have : s ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith
    nlinarith
  have hs_ge : 1 - 4 * δ ≤ s := by
    have : (1 - 4 * δ) ^ 2 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hμ₂_lo : -1 + 2 * δ ≤ μ₂ := by
    dsimp [μ₂]
    linarith
  have hμ₂_up : μ₂ ≤ -1 + 4 * δ := by
    dsimp [μ₂]
    linarith
  have hμ₂_hi : μ₂ ≤ 0 := by linarith only [hμ₂_up, hδ_le]
  have hμ₁_lo : 0 ≤ μ₁ := by
    have hprod_neg : μ₁ * μ₂ = (-1 + 4 * δ) / 3 := by
      dsimp [μ₁, μ₂]
      ring_nf
      rw [hs_sq]
      ring
    have hμ₂_neg : μ₂ < 0 := by linarith only [hμ₂_up, hδ_le]
    nlinarith
  have hμ₁_hi : μ₁ ≤ 1 / 2 := by
    dsimp [μ₁]
    linarith
  have hμ_diff : μ₁ - μ₂ = (4 / 3) * s := by
    dsimp [μ₁, μ₂]
    ring
  have hμ_diff_pos : 0 < μ₁ - μ₂ := by linarith
  have hμ_one_prod : (1 - μ₁) * (1 - μ₂) = (4 / 3) * (1 - δ) := by
    dsimp [μ₁, μ₂]
    ring_nf
    rw [hs_sq]
    ring
  have hchar : ∀ r : ℝ, r = μ₁ ∨ r = μ₂ →
      r ^ 2 - (2 - 2 * ((τ * a) * (τ * a))) * r + (1 - (τ * a) * (τ * a)) = 0 := by
    intro r hr
    rw [hprod]
    rcases hr with rfl | rfl <;>
      dsimp [μ₁, μ₂] <;>
      ring_nf <;>
      rw [hs_sq] <;>
      ring
  set x₀_coord : ℝ := ((j + 2 : ℝ))⁻¹
  set c₁ : ℝ := (1 - μ₂) * x₀_coord / (τ * a * (μ₁ - μ₂))
  set c₂ : ℝ := -(1 - μ₁) * x₀_coord / (τ * a * (μ₁ - μ₂))
  have hdet_ne : τ * a * (μ₁ - μ₂) ≠ 0 := by positivity
  have hdecomp : ∀ m : ℕ,
      (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        τ τ 1 boundaryInitPrimal 0 m).1 (j + 1) =
        c₁ * μ₁ ^ m * (τ * a) + c₂ * μ₂ ^ m * (τ * a) ∧
      (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        τ τ 1 boundaryInitPrimal 0 m).2 (j + 1) =
        c₁ * μ₁ ^ m * (1 - μ₁) + c₂ * μ₂ ^ m * (1 - μ₂) := by
    intro m
    induction m with
    | zero =>
      simp only [chambollePockIter_zero, lp.coeFn_zero, Pi.zero_apply, boundaryInitPrimal_apply,
        Nat.cast_add, Nat.cast_one, pow_zero, mul_one, c₁, c₂, x₀_coord]
      refine ⟨?_, ?_⟩
      · field_simp [hdet_ne]
        ring
      · field_simp [hdet_ne]
        ring
    | succ m ih =>
      obtain ⟨hx, hy⟩ := boundary_coord_recurrence m (j + 1)
      change (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 (m + 1)).1 (j + 1) =
        (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 m).1 (j + 1) -
          τ * a * (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
            τ τ 1 boundaryInitPrimal 0 m).2 (j + 1) at hx
      change (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 (m + 1)).2 (j + 1) =
        (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 m).2 (j + 1) +
          τ * a * ((chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
            τ τ 1 boundaryInitPrimal 0 (m + 1)).1 (j + 1) +
            1 * ((chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
              τ τ 1 boundaryInitPrimal 0 (m + 1)).1 (j + 1) -
              (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
                τ τ 1 boundaryInitPrimal 0 m).1 (j + 1))) at hy
      rw [ih.1, ih.2] at hx hy
      refine ⟨?_, ?_⟩
      · rw [hx]
        ring
      · rw [hy, hx]
        have hc₁ := hchar μ₁ (Or.inl rfl)
        have hc₂ := hchar μ₂ (Or.inr rfl)
        linear_combination (c₁ * μ₁ ^ m) * hc₁ + (c₂ * μ₂ ^ m) * hc₂
  have hdiff_coord :
      (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        τ τ 1 boundaryInitPrimal 0 (k + 2)).1 (j + 1) -
      (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        τ τ 1 boundaryInitPrimal 0 k).1 (j + 1) =
      x₀_coord * ((1 - μ₁) * (1 - μ₂) / (μ₁ - μ₂)) *
        ((1 + μ₂) * μ₂ ^ k - (1 + μ₁) * μ₁ ^ k) := by
    rw [(hdecomp (k + 2)).1, (hdecomp k).1]
    dsimp [c₁, c₂]
    have hτa_ne : τ * a ≠ 0 := mul_ne_zero hτ_pos.ne' ha_pos.ne'
    field_simp [hdet_ne, hτa_ne]
    ring
  have habs_μ₂ : 1 - 4 * δ ≤ |μ₂| := by
    rw [abs_of_nonpos hμ₂_hi]
    calc
      1 - 4 * δ = -(-1 + 4 * δ) := by ring
      _ ≤ -μ₂ := neg_le_neg hμ₂_up
  have hpow_μ₂ : 1 / 2 ≤ |μ₂| ^ k := by
    have hbern : 1 + (k : ℝ) * (-4 * δ) ≤ (1 + (-4 * δ)) ^ k :=
      one_add_mul_le_pow (by linarith only [hδ_le]) k
    have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hk_hi.le
    have hkδ : (k : ℝ) * δ ≤ 1 / 8 := by
      dsimp [δ]
      calc
        (k : ℝ) * ((2 : ℝ) ^ (j + 4))⁻¹ ≤ (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 4))⁻¹ :=
          mul_le_mul_of_nonneg_right hk_real (by positivity)
        _ = 1 / 8 := by
          have hpow_eq : (2 : ℝ) ^ (j + 4) = 8 * (2 : ℝ) ^ (j + 1) := by ring
          rw [hpow_eq]
          field_simp
    have hpow_le : (1 - 4 * δ) ^ k ≤ |μ₂| ^ k :=
      pow_le_pow_left₀ (by linarith only [hδ_le]) habs_μ₂ k
    calc
      (1 / 2 : ℝ) = 1 - 4 * (1 / 8) := by norm_num
      _ ≤ 1 - 4 * ((k : ℝ) * δ) := sub_le_sub_left (mul_le_mul_of_nonneg_left hkδ (by norm_num)) 1
      _ = 1 + (k : ℝ) * (-4 * δ) := by ring
      _ ≤ (1 + (-4 * δ)) ^ k := hbern
      _ = (1 - 4 * δ) ^ k := by ring
      _ ≤ |μ₂| ^ k := hpow_le
  have hterm₂ : δ ≤ (1 + μ₂) * |μ₂| ^ k := by
    have h1 : 0 ≤ 1 + μ₂ := by linarith only [hμ₂_lo, hδ_pos]
    calc
      δ = (2 * δ) * (1 / 2) := by ring
      _ ≤ (1 + μ₂) * |μ₂| ^ k :=
        mul_le_mul (by linarith only [hμ₂_lo]) hpow_μ₂ (by norm_num) h1
  have hterm₁ : (1 + μ₁) * μ₁ ^ k ≤ (1 / 2) * δ := by
    have hpow_le : μ₁ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hμ₁_lo hμ₁_hi k
    have hpow_k : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (2 ^ j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_lo
    have h3 := three_mul_pow_two_le_pow_two_pow hj
    have hhalf_pow : (1 / 2 : ℝ) ^ (2 ^ j) ≤ (1 / 3) * δ := by
      dsimp [δ]
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
      have hinv3 : ((1 / 3 : ℝ) * ((2 : ℝ) ^ (j + 4))⁻¹)⁻¹ = 3 * (2 : ℝ) ^ (j + 4) := by
        field_simp
      linarith
    have h1 : 0 ≤ 1 + μ₁ := by linarith only [hμ₁_lo]
    calc
      (1 + μ₁) * μ₁ ^ k ≤ (3 / 2) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul (by linarith only [hμ₁_hi]) hpow_le (pow_nonneg hμ₁_lo k) (by norm_num)
      _ ≤ (3 / 2) * (1 / 2 : ℝ) ^ (2 ^ j) := by linarith only [hpow_k]
      _ ≤ (3 / 2) * ((1 / 3) * δ) := by linarith only [hhalf_pow]
      _ = (1 / 2) * δ := by ring
  have hbracket : (1 / 2) * δ ≤ |(1 + μ₂) * μ₂ ^ k - (1 + μ₁) * μ₁ ^ k| := by
    have hrev := abs_sub_abs_le_abs_sub ((1 + μ₂) * μ₂ ^ k) ((1 + μ₁) * μ₁ ^ k)
    have ha1 : |(1 + μ₂) * μ₂ ^ k| = (1 + μ₂) * |μ₂| ^ k := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hμ₂_lo, hδ_pos]), abs_pow]
    have ha2 : |(1 + μ₁) * μ₁ ^ k| = (1 + μ₁) * μ₁ ^ k :=
      abs_of_nonneg (mul_nonneg (by linarith only [hμ₁_lo]) (pow_nonneg hμ₁_lo k))
    linarith only [hrev, ha1, ha2, hterm₂, hterm₁]
  have hratio : 1 ≤ (1 - μ₁) * (1 - μ₂) / (μ₁ - μ₂) := by
    rw [le_div_iff₀ hμ_diff_pos, one_mul, hμ_one_prod, hμ_diff]
    linarith only [hs_le]
  have hx₀_pos : 0 < x₀_coord := by
    dsimp [x₀_coord]
    positivity
  have hcoord_abs :
      (1 / 2) * x₀_coord * δ ≤
        |((chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 (k + 2)).1 -
         (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
          τ τ 1 boundaryInitPrimal 0 k).1) (j + 1)| := by
    rw [lp.coeFn_sub, Pi.sub_apply, hdiff_coord, abs_mul, abs_mul,
      abs_of_pos hx₀_pos,
      abs_of_pos (by linarith only [hratio] : 0 < (1 - μ₁) * (1 - μ₂) / (μ₁ - μ₂))]
    calc
      (1 / 2) * x₀_coord * δ = x₀_coord * 1 * ((1 / 2) * δ) := by ring
      _ ≤ x₀_coord * ((1 - μ₁) * (1 - μ₂) / (μ₁ - μ₂)) *
            |(1 + μ₂) * μ₂ ^ k - (1 + μ₁) * μ₁ ^ k| := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hratio hx₀_pos.le) hbracket
          (by positivity) (mul_nonneg hx₀_pos.le (by linarith only [hratio]))
  have hnorm_ge := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
      τ τ 1 boundaryInitPrimal 0 (k + 2)).1 -
     (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
      τ τ 1 boundaryInitPrimal 0 k).1) (j + 1)
  rw [Real.norm_eq_abs] at hnorm_ge
  linarith only [hcoord_abs, hnorm_ge]

/-- Section 6 (`\label{sec:boundary}`, `main.tex:556`): explicit Hilbert-space instance on
`H = G = ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` satisfying all standing problem assumptions and the
boundary condition `τσ‖L‖² = 4 / (1 + 2θ)` (`θ = 1`, `τ = σ = 2 / √3`, `‖L‖ = 1`), for which
`∑' k, ‖x_{k+2} - x_k‖² < ∞` holds (`boundary_two_step_sq_summable`) while the unsquared series
`∑_k ‖x_{k+2} - x_k‖` is NOT summable. -/
theorem boundary_two_step_norm_not_summable_counterexample :
    ∃ (L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      let f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun _ ↦ (0 : EReal)
      let τ : ℝ := 2 / Real.sqrt 3
      let σ : ℝ := 2 / Real.sqrt 3
      let θ : ℝ := 1
      let x := fun k ↦ (chambollePockIter f lpZeroIndicator L τ σ θ x₀ 0 k).1
      IsChambollePockProblem f lpZeroIndicator L ∧
      ‖L‖ = 1 ∧
      1 / 2 < θ ∧
      0 < τ ∧
      0 < σ ∧
      τ * σ * ‖L‖ ^ 2 = 4 / (1 + 2 * θ) ∧
      ¬ Summable (fun k : ℕ ↦ ‖x (k + 2) - x k‖) := by
  refine ⟨boundaryDiagOp, boundaryInitPrimal, ?_⟩
  dsimp only
  have hτ_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hnorm : ‖boundaryDiagOp‖ = 1 := boundaryDiagOp_norm
  have hstep : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) * ‖boundaryDiagOp‖ ^ 2 =
      4 / (1 + 2 * (1 : ℝ)) := by
    rw [hnorm]
    have hsq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith [show (2 / Real.sqrt 3) * (2 / Real.sqrt 3) * 1 ^ 2 = (2 / Real.sqrt 3) ^ 2 by ring]
  have hprob : IsChambollePockProblem (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (0 : EReal))
      lpZeroIndicator boundaryDiagOp := by
    rw [lpZeroIndicator_eq_spaceZeroIndicator, isChambollePockProblem_iff]
    refine ⟨TauCeti.isProper_coe _, zero_convex_epigraph, lowerSemicontinuous_const,
      spaceZeroIndicator_isProper, spaceZeroIndicator_convex_epigraph,
      spaceZeroIndicator_lowerSemicontinuous, ?_, 0, 0,
      isKKTPoint_zero_spaceZeroIndicator boundaryDiagOp⟩
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hprob, hnorm, by norm_num, hτ_pos, hτ_pos, hstep, ?_⟩
  intro hsum
  set seq : ℕ → ℝ := fun k ↦
    ‖(chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 (k + 2)).1 -
      (chambollePockIter (fun _ ↦ (0 : EReal)) lpZeroIndicator boundaryDiagOp
        (2 / Real.sqrt 3) (2 / Real.sqrt 3) 1 boundaryInitPrimal 0 k).1‖
  have hblock : ∀ j : ℕ, 4 ≤ j →
      (1 / 32 : ℝ) * ((j + 2 : ℝ))⁻¹ ≤ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), seq k := by
    intro j hj
    have hcard : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
      rw [Nat.card_Ico]
      have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      omega
    have hle :
        ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          (1 / 2) * ((j + 2 : ℝ))⁻¹ * ((2 : ℝ) ^ (j + 4))⁻¹ ≤
        ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), seq k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      exact boundary_coord_block_lower_bound hj hk.1 hk.2
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hle
    have hpow_eq : (2 : ℝ) ^ (j + 4) = 16 * (2 : ℝ) ^ j := by ring
    have hid :
        (2 : ℝ) ^ j * ((1 / 2) * ((j + 2 : ℝ))⁻¹ * ((2 : ℝ) ^ (j + 4))⁻¹) =
          (1 / 32 : ℝ) * ((j + 2 : ℝ))⁻¹ := by
      rw [hpow_eq]
      field_simp
      norm_num
    linarith
  have hpartial_harm : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((m + 6 : ℝ))⁻¹ ≤ 32 * ∑' k : ℕ, seq k := by
    intro N
    have hsum_blocks :
        ∑ m ∈ Finset.range N, (1 / 32 : ℝ) * ((m + 6 : ℝ))⁻¹ ≤
          ∑ k ∈ Finset.range (2 ^ (N + 4)), seq k := by
      have hreidx :
          ∑ m ∈ Finset.range N, (1 / 32 : ℝ) * ((m + 6 : ℝ))⁻¹ =
            ∑ j ∈ Finset.Ico 4 (N + 4), (1 / 32 : ℝ) * ((j + 2 : ℝ))⁻¹ := by
        refine Finset.sum_nbij' (fun m ↦ m + 4) (fun j ↦ j - 4) ?_ ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Ico]
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_range]
          omega
        · intro m _
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          omega
        · intro m _
          congr 1
          push_cast
          ring
      rw [hreidx]
      have hsub_disj :
          (Finset.Ico 4 (N + 4)).biUnion (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))) ⊆
            Finset.range (2 ^ (N + 4)) := by
        intro k hk
        rw [Finset.mem_biUnion] at hk
        obtain ⟨j, hj, hk_in⟩ := hk
        rw [Finset.mem_Ico] at hj hk_in
        rw [Finset.mem_range]
        have hpow_le : 2 ^ (j + 1) ≤ 2 ^ (N + 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hdisj :
          ((Finset.Ico 4 (N + 4) : Set ℕ)).PairwiseDisjoint
            (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro k hk₁ hk₂
        rw [Finset.mem_Ico] at hk₁ hk₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      calc
        ∑ j ∈ Finset.Ico 4 (N + 4), (1 / 32 : ℝ) * ((j + 2 : ℝ))⁻¹ ≤
            ∑ j ∈ Finset.Ico 4 (N + 4), ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), seq k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          exact hblock j hj.1
        _ = ∑ k ∈ (Finset.Ico 4 (N + 4)).biUnion (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))),
              seq k :=
          (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ k ∈ Finset.range (2 ^ (N + 4)), seq k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_disj fun _ _ _ ↦ norm_nonneg _
    have htsum_ge : ∑ k ∈ Finset.range (2 ^ (N + 4)), seq k ≤ ∑' k : ℕ, seq k :=
      hsum.sum_le_tsum (Finset.range (2 ^ (N + 4))) fun _ _ ↦ norm_nonneg _
    rw [← Finset.mul_sum] at hsum_blocks
    linarith
  have hharm_sum : Summable (fun m : ℕ ↦ ((m + 6 : ℝ))⁻¹) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hpartial_harm
  have hharm_all : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) :=
    (summable_nat_add_iff 6).1 (by simpa [Nat.cast_add] using hharm_sum)
  exact Real.not_summable_natCast_inv hharm_all

end InfiniteDimBoundaryCounterexample

end

end

end Papers.arxiv_2309_03998
