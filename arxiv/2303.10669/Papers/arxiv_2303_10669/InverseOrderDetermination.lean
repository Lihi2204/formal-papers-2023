module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.ForwardEvolution
public import Papers.arxiv_2303_10669.PropagatorAlphaMonotone

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Problem of Determining the Fractional Derivative Order in the Rayleigh–Stokes Equation

This module formalizes the main theorems, remarks, generalized spectral-observable extensions, and
concrete operator examples of Ravshan Ashurov and Oqila Mukhiddinova, *"Inverse problem of
determining the order of the fractional derivative in the Rayleigh-Stokes equation"*
(`arXiv:2303.10669v1`, Sections 2, 6, and 7):

1. **Definition `\label{def}` (`IsInverseSolution`) and generalized observable predicate
   (`IsInverseObservableSolution`)**: a pair `(u, α)` solves the inverse problem on `[0, T]` with
   observation time `t₀` and data `d₀` if `α ∈ (0, 1)`, `u` solves the guarded abstract forward
   Rayleigh–Stokes problem `IsForwardSolution A γ α T φ u`, and `‖u t₀‖² = d₀` (or
   `‖Φ(A) u(t₀)‖² = d₀` in Section 7.3 `\label{ex}`).
2. **Theorem `\label{norm}` (`antitoneOn_solutionNormSq`, `strictAntiOn_solutionNormSq`)**: for
   `γ > 0`, `0 < α₀ ≤ α₁ < 1`, and `t₀ ≥ T₀(γ, α₀, α₁, λ₁)`, the squared-norm functional
   `α ↦ U(t₀, α) = ‖u(t₀)‖²` is continuous on `(0, 1)`, non-increasing on `[α₀, α₁]` for every
   `φ ∈ H`, and strictly decreasing on `[α₀, α₁]` whenever `φ ≠ 0`. We also formalize the
   boundary-layer and zero-datum witnesses (`solutionNormSq_zero` and
   `exists_solutionNormSq_lt_half_harmonicDiagOp`) showing why `φ ≠ 0` and restriction to compact
   subintervals `[α₀, α₁] ⊂ (0, 1)` are necessary.
3. **Theorem `\label{main}` (`inverseSolution_Icc_iff`, `inverseSolution_pair_unique_of_Icc`,
   `existsUnique_order_inverseSolution_Icc`, `inverseSolution_Ioo_iff`) and Two-Time Remark
   (`eq_alpha_of_two_observation_times`)**: for `φ ≠ 0` and `T ≥ t₀ ≥ T₀`, a solution `(u, α)` with
   `α ∈ [α₀, α₁]` exists if and only if `inf_{β ∈ [α₀, α₁]} U(t₀, β) ≤ d₀ ≤ sup_{β ∈ [α₀, α₁]}
   U(t₀, β)`, and in that case the order `α` and the trajectory `u|_{[0, T]}` are unique.
4. **Section 7.3 and Sections 7.1–7.2 concrete examples**: monotonicity, existence,
   and uniqueness for the generalized spectral observable `‖Φ(A) u(t₀)‖² = d₀` (including the
   specializations `Φ ≡ 1` and `Φ(λ) = λ`) and for the concrete models `harmonicDiagOp` on
   `ℓ²(ℕ, ℝ)`, `TauCeti.harmonicOscillator1D` on `L²(ℝ, ℂ)`, and `matrixRayleighOp M` on `ℝ^N`.

## Source correspondence

* Section 2, Definition `\label{def}` (lines 225--237): `IsInverseSolution`.
* Section 2, Theorem `\label{norm}` (lines 241--243) & Section 6 (lines 644--650):
  `continuousOn_solutionNormSq_alpha`, `antitoneOn_solutionNormSq`,
  `strictAntiOn_solutionNormSq`.
* Section 2, Theorem `\label{main}` (lines 248--254) & Section 6 (lines 651--695):
  `inverseSolution_Icc_iff`, `inverseSolution_pair_unique_of_Icc`,
  `existsUnique_order_inverseSolution_Icc`, `inverseSolution_Ioo_iff`.
* Section 2, Remark (lines 256--262): `eq_alpha_of_two_observation_times`.
* Section 7.1--7.2 (lines 699--704): `existsUnique_order_inverseSolution_harmonicDiagOp`,
  `existsUnique_order_inverseSolution_harmonicOscillator1D`,
  `existsUnique_order_inverseSolution_matrixRayleighOp`.
* Section 7.3, equation `\label{ex}` (lines 706--725): `IsInverseObservableSolution`,
  `antitoneOn_observableNormSq`, `strictAntiOn_observableNormSq`,
  `inverseObservableSolution_Icc_iff`, `inverseObservableSolution_pair_unique_of_Icc`,
  `inverseObservableSolution_const_one_iff`, `inverseObservableSolution_id_iff`.

## Formalization Notes

* **Section 2, Theorems `\label{norm}` and `\label{main}` (lines 241--254)**:
  1. When `φ = 0`, `U(t₀, α) = 0` is constant in `α` (`solutionNormSq_zero`), so strict decrease
     of `U(t₀, ·)` and uniqueness of `α` at `d₀ = 0` require `φ ≠ 0`.
  2. The threshold `T₀ = T₀(γ, α₀, α₁, λ₁)` depends on a compact subinterval `[α₀, α₁] ⊂ (0, 1)`
     rather than holding uniformly across the entire open interval `(0, 1)`: for any fixed
     `t₀ ≥ 100`, `U(t₀, α)` approaches `0` as `α → 0⁺` and `e^{-t₀ / 2}` as `α → 1⁻`, while
     staying bounded away from zero at `α = 1 / 2` (`exists_solutionNormSq_lt_half_harmonicDiagOp`).
  3. On an open interval `(α₀, α₁)`, strict decrease implies that `U(t₀, ·)` does not attain its
     boundary infimum or supremum on `(α₀, α₁)`, so existence on `(α₀, α₁)` holds with strict
     inequalities `inf < d₀ < sup` (`inverseSolution_Ioo_iff`), whereas non-strict inequalities
     `inf ≤ d₀ ≤ sup` characterize existence on `[α₀, α₁]` (`inverseSolution_Icc_iff`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

universe u

namespace Papers.arxiv_2303_10669

/-! ### 1. Inverse Problem Solution Predicates (`\label{def}` and `\label{ex}`) -/

section InverseDefinitions

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H]

/-- **Definition `\label{def}`**: a pair `(u, α) : (ℝ → H) × ℝ` is a solution of the inverse
order-determination problem for the fractional Rayleigh–Stokes equation on `[0, T]` with
observation time `t₀` and squared-norm datum `d₀` if `α ∈ (0, 1)`, `u` solves the guarded forward
problem `IsForwardSolution A γ α T φ u`, and `‖u t₀‖² = d₀`. -/
def IsInverseSolution (A : H →ₗ.[𝕜] H) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ)
    (p : (ℝ → H) × ℝ) : Prop :=
  p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧ ‖p.1 t₀‖ ^ 2 = d₀

theorem isInverseSolution_def (A : H →ₗ.[𝕜] H) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ)
    (p : (ℝ → H) × ℝ) :
    IsInverseSolution A γ T φ t₀ d₀ p =
      (p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧ ‖p.1 t₀‖ ^ 2 = d₀) := rfl

@[simp, grind =]
theorem isInverseSolution_iff (A : H →ₗ.[𝕜] H) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ)
    (p : (ℝ → H) × ℝ) :
    IsInverseSolution A γ T φ t₀ d₀ p ↔
      p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧ ‖p.1 t₀‖ ^ 2 = d₀ := Iff.rfl

theorem IsInverseSolution.alpha_mem_Ioo {A : H →ₗ.[𝕜] H} {γ T : ℝ} {φ : H} {t₀ d₀ : ℝ}
    {p : (ℝ → H) × ℝ} (hp : IsInverseSolution A γ T φ t₀ d₀ p) :
    p.2 ∈ Set.Ioo 0 1 := hp.1

theorem IsInverseSolution.isForwardSolution {A : H →ₗ.[𝕜] H} {γ T : ℝ} {φ : H} {t₀ d₀ : ℝ}
    {p : (ℝ → H) × ℝ} (hp : IsInverseSolution A γ T φ t₀ d₀ p) :
    IsForwardSolution A γ p.2 T φ p.1 := hp.2.1

theorem IsInverseSolution.norm_sq_eq {A : H →ₗ.[𝕜] H} {γ T : ℝ} {φ : H} {t₀ d₀ : ℝ}
    {p : (ℝ → H) × ℝ} (hp : IsInverseSolution A γ T φ t₀ d₀ p) :
    ‖p.1 t₀‖ ^ 2 = d₀ := hp.2.2

/-- **Generalized inverse problem predicate (`\label{ex}`, Section 7.3)**: a pair `(u, α)` solves
the inverse problem with spectral observation operator `Φ(A)` if `α ∈ (0, 1)`,
`IsForwardSolution A γ α T φ u`, and `‖applyCurve (spectralMap A hA Φ) u t₀‖² = d₀`. -/
def IsInverseObservableSolution (A : H →ₗ.[𝕜] H) [CompleteSpace H] (hA : IsPositiveCompactInv A)
    (Φ : ℝ → ℝ) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ) (p : (ℝ → H) × ℝ) : Prop :=
  p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧
    ‖applyCurve (spectralMap A hA Φ) p.1 t₀‖ ^ 2 = d₀

theorem isInverseObservableSolution_def (A : H →ₗ.[𝕜] H) [CompleteSpace H]
    (hA : IsPositiveCompactInv A) (Φ : ℝ → ℝ) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ) (p : (ℝ → H) × ℝ) :
    IsInverseObservableSolution A hA Φ γ T φ t₀ d₀ p =
      (p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧
        ‖applyCurve (spectralMap A hA Φ) p.1 t₀‖ ^ 2 = d₀) := rfl

@[simp, grind =]
theorem isInverseObservableSolution_iff (A : H →ₗ.[𝕜] H) [CompleteSpace H]
    (hA : IsPositiveCompactInv A) (Φ : ℝ → ℝ) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ) (p : (ℝ → H) × ℝ) :
    IsInverseObservableSolution A hA Φ γ T φ t₀ d₀ p ↔
      p.2 ∈ Set.Ioo 0 1 ∧ IsForwardSolution A γ p.2 T φ p.1 ∧
        ‖applyCurve (spectralMap A hA Φ) p.1 t₀‖ ^ 2 = d₀ := Iff.rfl

/-- For the constant symbol `Φ ≡ 1`, `IsInverseObservableSolution` coincides with
`IsInverseSolution`. -/
theorem isInverseObservableSolution_const_one_iff (A : H →ₗ.[𝕜] H) [CompleteSpace H]
    (hA : IsPositiveCompactInv A) (γ T : ℝ) (φ : H) (t₀ d₀ : ℝ) (p : (ℝ → H) × ℝ) :
    IsInverseObservableSolution A hA (fun _ ↦ 1) γ T φ t₀ d₀ p ↔
      IsInverseSolution A γ T φ t₀ d₀ p := by
  simp only [isInverseObservableSolution_iff, isInverseSolution_iff,
    applyCurve_of_mem (mem_spectralMap_const_one_domain hA _), spectralMap_const_one_apply hA]

end InverseDefinitions

/-! ### 2. Continuity and Monotonicity of `U(t₀, α)` (`Theorem \label{norm}`) -/

section NormMonotonicity

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma summable_repr_norm_sq {ι : Type*} (b : HilbertBasis ι 𝕜 H) (φ : H) :
    Summable (fun i : ι ↦ ‖b.repr φ i‖ ^ 2) := by
  have h := (lp.memℓp (b.repr φ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [Real.rpow_two] using h

/-- For `0 < γ`, `0 ≤ t₀`, and any `φ : H`, the squared-norm function
`α ↦ solutionNormSq A hA γ α φ t₀` is continuous on `(0, 1)`. -/
theorem continuousOn_solutionNormSq_alpha {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ : ℝ} (hγ : 0 < γ) (φ : H) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousOn (fun α ↦ solutionNormSq A hA γ α φ t₀) (Set.Ioo 0 1) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · have hconst : Set.EqOn (fun α ↦ solutionNormSq A hA γ α φ 0) (fun _ ↦ ‖φ‖ ^ 2)
        (Set.Ioo 0 1) := fun α hα ↦ by
      dsimp only
      rw [solutionNormSq_def, forwardSolution_zero hA hγ hα φ]
    exact continuousOn_const.congr hconst
  · obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
    have heq : Set.EqOn (fun α ↦ solutionNormSq A hA γ α φ t₀)
        (fun α ↦ ∑' i : κ, propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) (Set.Ioo 0 1) :=
      fun α hα ↦ solutionNormSq_eq_tsum hA hb hγ hα φ ht₀
    refine (continuousOn_tsum (u := fun i : κ ↦ ‖b.repr φ i‖ ^ 2) (fun i ↦ ?_)
      (summable_repr_norm_sq b φ) fun i α hα ↦ ?_).congr heq
    · exact ((continuousOn_propagator_alpha hγ (hb.pos i) ht₀_pos).pow 2).mul continuousOn_const
    · have hpos := (propagator_pos hγ hα (hb.pos i) ht₀).le
      have hle1 := (propagator_lt_one hγ hα (hb.pos i) ht₀_pos).le
      have hsq1 : propagator γ α (lam i) t₀ ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1

/-- **Theorem `\label{norm}` (non-strict monotonicity for arbitrary `φ ∈ H`)**: for `0 < γ`,
`0 < α₀`, `α₁ < 1`, and `t₀ ≥ T₀(γ, α₀, α₁, firstEigenvalue A)`, the map
`α ↦ solutionNormSq A hA γ α φ t₀` is non-increasing on `[α₀, α₁]`. -/
theorem antitoneOn_solutionNormSq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ t₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (φ : H) :
    AntitoneOn (fun α ↦ solutionNormSq A hA γ α φ t₀) (Set.Icc α₀ α₁) := by
  by_cases hnt : Nontrivial H
  · have hlam₁_pos : 0 < firstEigenvalue A := hA.firstEigenvalue_pos
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
      ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
    obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
    intro α hα β hβ hαβ
    dsimp only
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
    have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
    rw [solutionNormSq_eq_tsum hA hb hγ hβ_Ioo φ ht₀_pos.le,
      solutionNormSq_eq_tsum hA hb hγ hα_Ioo φ ht₀_pos.le]
    have hsumm_α : Summable (fun i : κ ↦ propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
      (summable_repr_norm_sq b φ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
        have hpos := (propagator_pos hγ hα_Ioo (hb.pos i) ht₀_pos.le).le
        have hle1 := (propagator_lt_one hγ hα_Ioo (hb.pos i) ht₀_pos).le
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hsumm_β : Summable (fun i : κ ↦ propagator γ β (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
      (summable_repr_norm_sq b φ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
        have hpos := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
        have hle1 := (propagator_lt_one hγ hβ_Ioo (hb.pos i) ht₀_pos).le
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    refine hsumm_β.tsum_le_tsum (fun i ↦ ?_) hsumm_α
    have hanti :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i) ht₀
    have hle : propagator γ β (lam i) t₀ ≤ propagator γ α (lam i) t₀ := hanti.antitoneOn hα hβ hαβ
    have hpos_β := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
    have hsq : propagator γ β (lam i) t₀ ^ 2 ≤ propagator γ α (lam i) t₀ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro α _ β _ _
    dsimp only
    have h0 : ∀ x : H, x = 0 := fun x ↦ Subsingleton.elim x 0
    rw [solutionNormSq_def, solutionNormSq_def,
      h0 (forwardSolution A hA γ β φ t₀), h0 (forwardSolution A hA γ α φ t₀)]

/-- **Theorem `\label{norm}` (strict monotonicity for nonzero `φ`)**: for `0 < γ`, `0 < α₀`,
`α₁ < 1`, `t₀ ≥ T₀(γ, α₀, α₁, firstEigenvalue A)`, and `φ ≠ 0`, the map
`α ↦ solutionNormSq A hA γ α φ t₀` is strictly decreasing on `[α₀, α₁]`. -/
theorem strictAntiOn_solutionNormSq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ t₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) {φ : H} (hφ : φ ≠ 0) :
    StrictAntiOn (fun α ↦ solutionNormSq A hA γ α φ t₀) (Set.Icc α₀ α₁) := by
  have : Nontrivial H := ⟨⟨φ, 0, hφ⟩⟩
  have hlam₁_pos : 0 < firstEigenvalue A := hA.firstEigenvalue_pos
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  have hex_i₀ : ∃ i₀ : κ, b.repr φ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (b.repr.injective (lp.ext (funext fun i ↦ by simpa using hall i)))
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  intro α hα β hβ hαβ
  dsimp only
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
  rw [solutionNormSq_eq_tsum hA hb hγ hβ_Ioo φ ht₀_pos.le,
    solutionNormSq_eq_tsum hA hb hγ hα_Ioo φ ht₀_pos.le]
  have hsumm_α : Summable (fun i : κ ↦ propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    (summable_repr_norm_sq b φ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      have hpos := (propagator_pos hγ hα_Ioo (hb.pos i) ht₀_pos.le).le
      have hle1 := (propagator_lt_one hγ hα_Ioo (hb.pos i) ht₀_pos).le
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hsumm_β : Summable (fun i : κ ↦ propagator γ β (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    (summable_repr_norm_sq b φ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      have hpos := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
      have hle1 := (propagator_lt_one hγ hβ_Ioo (hb.pos i) ht₀_pos).le
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  refine hsumm_β.tsum_lt_tsum (i := i₀) (fun i ↦ ?_) ?_ hsumm_α
  · have hanti :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i) ht₀
    have hle : propagator γ β (lam i) t₀ ≤ propagator γ α (lam i) t₀ :=
      hanti.antitoneOn hα hβ hαβ.le
    have hpos_β := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
    have hsq : propagator γ β (lam i) t₀ ^ 2 ≤ propagator γ α (lam i) t₀ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hanti₀ :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i₀) ht₀
    have hlt₀ : propagator γ β (lam i₀) t₀ < propagator γ α (lam i₀) t₀ := hanti₀ hα hβ hαβ
    have hpos_β₀ := propagator_pos hγ hβ_Ioo (hb.pos i₀) ht₀_pos.le
    have hsq_lt : propagator γ β (lam i₀) t₀ ^ 2 < propagator γ α (lam i₀) t₀ ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hsq_lt (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

/-- At zero initial datum `φ = 0`, `solutionNormSq` vanishes identically in `α` (so strict decrease
in Theorem `\label{norm}` requires `φ ≠ 0`). -/
@[simp, grind =]
theorem solutionNormSq_zero {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    (γ α t₀ : ℝ) :
    solutionNormSq A hA γ α 0 t₀ = 0 := by
  let S : H →ₗ.[𝕜] H := spectralMap A hA (fun lam ↦ if 0 ≤ t₀ then propagator γ α lam t₀ else 1)
  have hmem : (0 : H) ∈ S.domain := Submodule.zero_mem _
  have hzero : forwardSolution A hA γ α 0 t₀ = 0 := by
    rw [forwardSolution_def, applyCurve_of_mem hmem]
    exact S.toFun.map_zero
  rw [solutionNormSq_def, hzero, norm_zero, sq, mul_zero]

/-- **Erratum counterexample for global `(0, 1)` uniformity in Theorem `\label{norm}`**: on
`harmonicDiagOp` with `γ = 1` and first basis mode `φ = lp.single 2 0 1 ≠ 0`, for every fixed
`t₀ ≥ 100` there exist `α₁ ∈ (0, 1 / 2)` and `α₂ ∈ (1 / 2, 1)` such that
`U(t₀, α₁) < U(t₀, 1 / 2)` and `U(t₀, α₂) < U(t₀, 1 / 2)`. Thus `T₀` cannot be chosen
independently of `[α₀, α₁] ⊂ (0, 1)`. -/
theorem exists_solutionNormSq_lt_half_harmonicDiagOp {t₀ : ℝ} (ht₀ : 100 ≤ t₀) :
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    φ ≠ 0 ∧
      (∃ α₁ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp 1 α₁ φ t₀ <
          solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp 1 (1 / 2) φ t₀) ∧
      (∃ α₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp 1 α₂ φ t₀ <
          solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp 1 (1 / 2) φ t₀) := by
  intro φ
  have ht₀_pos : 0 < t₀ := by linarith
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h0' : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
      congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h0
    simp [lp.single_apply] at h0'
  have hU_mode : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp 1 α φ t₀ =
        propagator 1 α 1 t₀ ^ 2 := by
    intro α hα
    rw [solutionNormSq_harmonicDiagOp one_pos hα φ ht₀_pos.le]
    have hsingle : (fun n : ℕ ↦ propagator 1 α ((n : ℝ) + 1) t₀ ^ 2 * (φ n) ^ 2) =
        Pi.single 0 (propagator 1 α 1 t₀ ^ 2) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [φ, lp.single_apply]
      · simp [φ, lp.single_apply, hn]
    rw [hsingle, tsum_pi_single]
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_gt : (1 / 100) * t₀ ^ (-(3 / 2 : ℝ)) < propagator 1 (1 / 2) 1 t₀ :=
    propagator_one_half_one_gt ht₀
  set ε : ℝ := (1 / 100) * t₀ ^ (-(3 / 2 : ℝ))
  have hε_pos : 0 < ε := by positivity
  refine ⟨hφ_ne, ?_, ?_⟩
  · let α₁ : ℝ := min (1 / 4) (ε / 8)
    have hα₁_pos : 0 < α₁ := lt_min (by norm_num) (by positivity)
    have hα₁_le_quarter : α₁ ≤ 1 / 4 := min_le_left _ _
    have hα₁_lt_half : α₁ < 1 / 2 := hα₁_le_quarter.trans_lt (by norm_num)
    have hα₁_Ioo : α₁ ∈ Set.Ioo 0 1 := ⟨hα₁_pos, hα₁_lt_half.trans (by norm_num)⟩
    refine ⟨α₁, ⟨hα₁_pos, hα₁_lt_half⟩, ?_⟩
    rw [hU_mode α₁ hα₁_Ioo, hU_mode (1 / 2) hhalf_Ioo]
    have h1 := propagator_one_one_le_near_zero ⟨hα₁_pos, hα₁_le_quarter.trans (by norm_num)⟩ ht₀_pos
    have hexp_le : Real.exp (-t₀) ≤ ε / 2 := by
      have hexp_inv : Real.exp (-t₀) = (Real.exp t₀)⁻¹ := Real.exp_neg t₀
      have hpow4 : t₀ ^ 4 / 24 ≤ Real.exp t₀ := by
        have hsum := Real.sum_le_exp_of_nonneg ht₀_pos.le 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
        norm_num at hsum
        have hpref : 0 ≤ 1 + t₀ + t₀ ^ 2 / 2 + t₀ ^ 3 / 6 := by positivity
        linarith
      have ht_pow : t₀ ^ (3 / 2 : ℝ) ≤ t₀ ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      have ht2 : (100 : ℝ) ^ 2 ≤ t₀ ^ 2 := by nlinarith
      have h_four : 200 * t₀ ^ 2 ≤ t₀ ^ 4 / 24 := by nlinarith
      have hbound_exp : 200 * t₀ ^ (3 / 2 : ℝ) ≤ Real.exp t₀ := by linarith
      have hneg : t₀ ^ (-(3 / 2 : ℝ)) = (t₀ ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg ht₀_pos.le _
      calc Real.exp (-t₀) = (Real.exp t₀)⁻¹ := hexp_inv
        _ ≤ (200 * t₀ ^ (3 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hbound_exp
        _ = ((1 / 100) * (t₀ ^ (3 / 2 : ℝ))⁻¹) / 2 := by ring
        _ = ε / 2 := by dsimp [ε]; rw [hneg]
    have h4α₁ : 4 * α₁ ≤ ε / 2 := by linarith [min_le_right (1 / 4 : ℝ) (ε / 8)]
    have hle_ε : propagator 1 α₁ 1 t₀ ≤ ε := by linarith
    have hpos_α₁ := (propagator_pos one_pos hα₁_Ioo one_pos ht₀_pos.le).le
    nlinarith
  · let δ : ℝ := min (1 / 6) (ε / (32 * Real.pi))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_sixth : δ ≤ 1 / 6 := min_le_left _ _
    let α₂ : ℝ := 1 - δ
    have hα₂_ge : 2 / 3 ≤ α₂ := by dsimp [α₂]; linarith
    have hα₂_lt_one : α₂ < 1 := by dsimp [α₂]; linarith
    have hα₂_gt_half : 1 / 2 < α₂ := by linarith
    have hα₂_Ioo : α₂ ∈ Set.Ioo 0 1 :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hα₂_gt_half, hα₂_lt_one⟩
    refine ⟨α₂, ⟨hα₂_gt_half, hα₂_lt_one⟩, ?_⟩
    rw [hU_mode α₂ hα₂_Ioo, hU_mode (1 / 2) hhalf_Ioo]
    have h1 := propagator_one_one_le_near_one ⟨hα₂_ge, hα₂_lt_one⟩ ht₀_pos
    have h16pi : 16 * Real.pi * (1 - α₂) ≤ ε / 2 := by
      have hsub : 1 - α₂ = δ := by dsimp [α₂]; ring
      rw [hsub]
      have hδ_le : δ ≤ ε / (32 * Real.pi) := min_le_right _ _
      calc 16 * Real.pi * δ ≤ 16 * Real.pi * (ε / (32 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = ε / 2 := by field_simp [Real.pi_ne_zero]; ring
    have hexp_q : Real.exp (-t₀ / 4) ≤ ε / 2 := by
      have hexp_inv : Real.exp (-t₀ / 4) = (Real.exp (t₀ / 4))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have htq_nonneg : 0 ≤ t₀ / 4 := by linarith
      have hoct : (t₀ / 4) ^ 8 / 40320 ≤ Real.exp (t₀ / 4) := by
        have hsum := Real.sum_le_exp_of_nonneg htq_nonneg 9
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
        norm_num at hsum
        have hpref : 0 ≤ 1 + t₀ / 4 + (t₀ / 4) ^ 2 / 2 + (t₀ / 4) ^ 3 / 6 +
            (t₀ / 4) ^ 4 / 24 + (t₀ / 4) ^ 5 / 120 + (t₀ / 4) ^ 6 / 720 +
            (t₀ / 4) ^ 7 / 5040 := by positivity
        linarith
      have ht_pow : t₀ ^ (3 / 2 : ℝ) ≤ t₀ ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      have ht_four : (100 : ℝ) ^ 4 ≤ t₀ ^ 4 := by
        have : (100 : ℝ) ^ 2 ≤ t₀ ^ 2 := by nlinarith
        nlinarith
      have ht_six : (100 : ℝ) ^ 6 ≤ t₀ ^ 6 := by nlinarith
      have h_eight : 200 * t₀ ^ 2 ≤ (t₀ / 4) ^ 8 / 40320 := by nlinarith
      have hbound_exp : 200 * t₀ ^ (3 / 2 : ℝ) ≤ Real.exp (t₀ / 4) := by nlinarith
      have hneg : t₀ ^ (-(3 / 2 : ℝ)) = (t₀ ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg ht₀_pos.le _
      calc Real.exp (-t₀ / 4) = (Real.exp (t₀ / 4))⁻¹ := hexp_inv
        _ ≤ (200 * t₀ ^ (3 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hbound_exp
        _ = ((1 / 100) * (t₀ ^ (3 / 2 : ℝ))⁻¹) / 2 := by ring
        _ = ε / 2 := by dsimp [ε]; rw [hneg]
    have hle_ε : propagator 1 α₂ 1 t₀ ≤ ε := by linarith
    have hpos_α₂ := (propagator_pos one_pos hα₂_Ioo one_pos ht₀_pos.le).le
    nlinarith

end NormMonotonicity

/-! ### 3. Main Inverse Order-Determination Theorem (`Theorem \label{main}`) & Remark -/

section MainTheorem

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

private lemma sInf_image_Icc_of_antitoneOn {f : ℝ → ℝ} {α₀ α₁ : ℝ} (hα₀₁ : α₀ ≤ α₁)
    (hf : AntitoneOn f (Set.Icc α₀ α₁)) :
    sInf (f '' Set.Icc α₀ α₁) = f α₁ := by
  have hne : (f '' Set.Icc α₀ α₁).Nonempty := ⟨f α₁, α₁, Set.right_mem_Icc.mpr hα₀₁, rfl⟩
  have hbdd : BddBelow (f '' Set.Icc α₀ α₁) := by
    refine ⟨f α₁, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact hf hα (Set.right_mem_Icc.mpr hα₀₁) hα.2
  exact le_antisymm (csInf_le hbdd ⟨α₁, Set.right_mem_Icc.mpr hα₀₁, rfl⟩)
    (le_csInf hne fun _ ⟨α, hα, hy⟩ ↦ hy ▸ hf hα (Set.right_mem_Icc.mpr hα₀₁) hα.2)

private lemma sSup_image_Icc_of_antitoneOn {f : ℝ → ℝ} {α₀ α₁ : ℝ} (hα₀₁ : α₀ ≤ α₁)
    (hf : AntitoneOn f (Set.Icc α₀ α₁)) :
    sSup (f '' Set.Icc α₀ α₁) = f α₀ := by
  have hne : (f '' Set.Icc α₀ α₁).Nonempty := ⟨f α₀, α₀, Set.left_mem_Icc.mpr hα₀₁, rfl⟩
  have hbdd : BddAbove (f '' Set.Icc α₀ α₁) := by
    refine ⟨f α₀, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact hf (Set.left_mem_Icc.mpr hα₀₁) hα hα.1
  exact le_antisymm (csSup_le hne fun _ ⟨α, hα, hy⟩ ↦ hy ▸ hf (Set.left_mem_Icc.mpr hα₀₁) hα hα.1)
    (le_csSup hbdd ⟨α₀, Set.left_mem_Icc.mpr hα₀₁, rfl⟩)

/-- **Theorem `\label{main}` (existence criterion on `[α₀, α₁]`)**: for `0 < γ`,
`0 < α₀ ≤ α₁ < 1`, `t₀ ≥ T₀(γ, α₀, α₁, firstEigenvalue A)`, `T ≥ t₀`, and `φ : H`, the inverse
problem admits a solution `(u, α)` with `α ∈ [α₀, α₁]` if and only if
`inf_{β ∈ [α₀, α₁]} U(t₀, β) ≤ d₀ ≤ sup_{β ∈ [α₀, α₁]} U(t₀, β)`. -/
theorem inverseSolution_Icc_iff {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T) (φ : H) :
    (∃ p : (ℝ → H) × ℝ, p.2 ∈ Set.Icc α₀ α₁ ∧ IsInverseSolution A γ T φ t₀ d₀ p) ↔
      sInf ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
        d₀ ≤ sSup ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  have hanti := antitoneOn_solutionNormSq hA hγ hα₀ hα₁ ht₀ φ
  have hcont : ContinuousOn (fun α ↦ solutionNormSq A hA γ α φ t₀) (Set.Icc α₀ α₁) :=
    (continuousOn_solutionNormSq_alpha hA hγ φ ht₀_pos.le).mono (Set.Icc_subset_Ioo hα₀ hα₁)
  rw [sInf_image_Icc_of_antitoneOn hα₀₁ hanti, sSup_image_Icc_of_antitoneOn hα₀₁ hanti]
  constructor
  · rintro ⟨⟨u, α⟩, hα_Icc, hp⟩
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα_Icc.1, hα_Icc.2.trans_lt hα₁⟩
    have hd₀_eq : solutionNormSq A hA γ α φ t₀ = d₀ := by
      rw [← solutionNormSq_eq_norm_sq_of_isForwardSolution hA hγ hα_Ioo hp.isForwardSolution
        ⟨ht₀_pos.le, ht₀T⟩, hp.norm_sq_eq]
    rw [← hd₀_eq]
    exact ⟨hanti hα_Icc (Set.right_mem_Icc.mpr hα₀₁) hα_Icc.2,
      hanti (Set.left_mem_Icc.mpr hα₀₁) hα_Icc hα_Icc.1⟩
  · intro hd₀
    obtain ⟨α, hα_Icc, hU_eq⟩ := intermediate_value_Icc' hα₀₁ hcont hd₀
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα_Icc.1, hα_Icc.2.trans_lt hα₁⟩
    refine ⟨(forwardSolution A hA γ α φ, α), hα_Icc, hα_Ioo,
      isForwardSolution_forwardSolution hA hγ hα_Ioo φ T, ?_⟩
    simpa [solutionNormSq_def] using hU_eq

/-- **Theorem `\label{main}` (uniqueness on `[α₀, α₁]` for `φ ≠ 0`)**: if `φ ≠ 0` and
`p₁, p₂` are two solutions of the inverse problem with orders in `[α₀, α₁]`, then `p₁.2 = p₂.2`
and `p₁.1 t = p₂.1 t` for all `t ∈ [0, T]`. -/
theorem inverseSolution_pair_unique_of_Icc {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T)
    {φ : H} (hφ : φ ≠ 0) {p₁ p₂ : (ℝ → H) × ℝ}
    (hp₁_Icc : p₁.2 ∈ Set.Icc α₀ α₁) (hp₂_Icc : p₂.2 ∈ Set.Icc α₀ α₁)
    (hp₁ : IsInverseSolution A γ T φ t₀ d₀ p₁) (hp₂ : IsInverseSolution A γ T φ t₀ d₀ p₂) :
    p₁.2 = p₂.2 ∧ ∀ t ∈ Set.Icc 0 T, p₁.1 t = p₂.1 t := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  have hstrict := strictAntiOn_solutionNormSq hA hγ hα₀ hα₁ ht₀ hφ
  have hU1 : solutionNormSq A hA γ p₁.2 φ t₀ = d₀ := by
    rw [← solutionNormSq_eq_norm_sq_of_isForwardSolution hA hγ hp₁.alpha_mem_Ioo
      hp₁.isForwardSolution ⟨ht₀_pos.le, ht₀T⟩, hp₁.norm_sq_eq]
  have hU2 : solutionNormSq A hA γ p₂.2 φ t₀ = d₀ := by
    rw [← solutionNormSq_eq_norm_sq_of_isForwardSolution hA hγ hp₂.alpha_mem_Ioo
      hp₂.isForwardSolution ⟨ht₀_pos.le, ht₀T⟩, hp₂.norm_sq_eq]
  have hα_eq : p₁.2 = p₂.2 := hstrict.injOn hp₁_Icc hp₂_Icc (hU1.trans hU2.symm)
  refine ⟨hα_eq, fun t ht ↦ ?_⟩
  rw [eq_forwardSolution_of_isForwardSolution hA hγ hp₁.alpha_mem_Ioo hp₁.isForwardSolution t ht,
    eq_forwardSolution_of_isForwardSolution hA hγ hp₂.alpha_mem_Ioo hp₂.isForwardSolution t ht,
    hα_eq]

/-- **Theorem `\label{main}` (unique order determination)**: for `φ ≠ 0` and `T ≥ t₀ ≥ T₀`, there
exists a unique order `α ∈ [α₀, α₁]` such that `(forwardSolution A hA γ α φ, α)` solves the
inverse problem if and only if `inf U ≤ d₀ ≤ sup U`. -/
theorem existsUnique_order_inverseSolution_Icc {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T)
    {φ : H} (hφ : φ ≠ 0) :
    (∃! α : ℝ, α ∈ Set.Icc α₀ α₁ ∧
        IsInverseSolution A γ T φ t₀ d₀ (forwardSolution A hA γ α φ, α)) ↔
      sInf ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
        d₀ ≤ sSup ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) := by
  constructor
  · rintro ⟨α, ⟨hα_Icc, hp⟩, -⟩
    exact (inverseSolution_Icc_iff hA hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T φ).mp ⟨_, hα_Icc, hp⟩
  · intro hd₀
    obtain ⟨p, hp_Icc, hp⟩ := (inverseSolution_Icc_iff hA hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T φ).mpr hd₀
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
      ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
    have hcanon : IsInverseSolution A γ T φ t₀ d₀ (forwardSolution A hA γ p.2 φ, p.2) := by
      refine ⟨hp.alpha_mem_Ioo, isForwardSolution_forwardSolution hA hγ hp.alpha_mem_Ioo φ T, ?_⟩
      dsimp only
      rw [← eq_forwardSolution_of_isForwardSolution hA hγ hp.alpha_mem_Ioo hp.isForwardSolution
        t₀ ⟨ht₀_pos.le, ht₀T⟩, hp.norm_sq_eq]
    refine ⟨p.2, ⟨hp_Icc, hcanon⟩, fun α' ⟨hα'_Icc, hp'⟩ ↦ ?_⟩
    exact (inverseSolution_pair_unique_of_Icc
      (p₁ := (forwardSolution A hA γ α' φ, α')) (p₂ := (forwardSolution A hA γ p.2 φ, p.2))
      hA hγ hα₀ hα₁ ht₀ ht₀T hφ hα'_Icc hp_Icc hp' hcanon).1

/-- **Open-interval endpoint refinement for Theorem `\label{main}`**: on an open subinterval
`(α₀, α₁)` (`0 < α₀ < α₁ < 1`) with `φ ≠ 0`, existence of a solution `(u, α)` with `α ∈ (α₀, α₁)`
holds if and only if `inf_{β ∈ [α₀, α₁]} U(t₀, β) < d₀ < sup_{β ∈ [α₀, α₁]} U(t₀, β)`. -/
theorem inverseSolution_Ioo_iff {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ < α₁)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T)
    {φ : H} (hφ : φ ≠ 0) :
    (∃ p : (ℝ → H) × ℝ, p.2 ∈ Set.Ioo α₀ α₁ ∧ IsInverseSolution A γ T φ t₀ d₀ p) ↔
      sInf ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) < d₀ ∧
        d₀ < sSup ((fun α ↦ solutionNormSq A hA γ α φ t₀) '' Set.Icc α₀ α₁) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  have hstrict := strictAntiOn_solutionNormSq hA hγ hα₀ hα₁ ht₀ hφ
  have hanti := hstrict.antitoneOn
  have hcont : ContinuousOn (fun α ↦ solutionNormSq A hA γ α φ t₀) (Set.Icc α₀ α₁) :=
    (continuousOn_solutionNormSq_alpha hA hγ φ ht₀_pos.le).mono (Set.Icc_subset_Ioo hα₀ hα₁)
  rw [sInf_image_Icc_of_antitoneOn hα₀₁.le hanti, sSup_image_Icc_of_antitoneOn hα₀₁.le hanti]
  constructor
  · rintro ⟨⟨u, α⟩, hα_Ioo, hp⟩
    have hα_Ioo01 : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans hα_Ioo.1, hα_Ioo.2.trans hα₁⟩
    have hd₀_eq : solutionNormSq A hA γ α φ t₀ = d₀ := by
      rw [← solutionNormSq_eq_norm_sq_of_isForwardSolution hA hγ hα_Ioo01 hp.isForwardSolution
        ⟨ht₀_pos.le, ht₀T⟩, hp.norm_sq_eq]
    rw [← hd₀_eq]
    exact ⟨hstrict (Set.Ioo_subset_Icc_self hα_Ioo) (Set.right_mem_Icc.mpr hα₀₁.le) hα_Ioo.2,
      hstrict (Set.left_mem_Icc.mpr hα₀₁.le) (Set.Ioo_subset_Icc_self hα_Ioo) hα_Ioo.1⟩
  · intro hd₀
    obtain ⟨α, hα_Icc, hU_eq⟩ := intermediate_value_Icc' hα₀₁.le hcont
      ⟨hd₀.1.le, hd₀.2.le⟩
    have hne_left : α ≠ α₀ := fun h ↦ by subst h; linarith [hU_eq, hd₀.2]
    have hne_right : α ≠ α₁ := fun h ↦ by subst h; linarith [hU_eq, hd₀.1]
    have hα_open : α ∈ Set.Ioo α₀ α₁ :=
      ⟨lt_of_le_of_ne hα_Icc.1 hne_left.symm, lt_of_le_of_ne hα_Icc.2 hne_right⟩
    have hα_Ioo01 : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans hα_open.1, hα_open.2.trans hα₁⟩
    refine ⟨(forwardSolution A hA γ α φ, α), hα_open, hα_Ioo01,
      isForwardSolution_forwardSolution hA hγ hα_Ioo01 φ T, ?_⟩
    simpa [solutionNormSq_def] using hU_eq

/-- **Section 2 Remark (lines 256--262, consistency across two observation times)**: if `(u₁, α)`
solves the inverse problem with observation `(t₀, d₀)` and `(u₂, α₁)` solves the inverse problem
with observation `(t₁, d₁)` at `t₀ ≥ T₀` and also satisfies `‖u₂(t₀)‖² = d₀` (with `φ ≠ 0`),
then `α₁ = α` and `u₂(t) = u₁(t)` for all `t ∈ [0, T]`. -/
theorem eq_alpha_of_two_observation_times {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ t₁ d₀ d₁ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T)
    {φ : H} (hφ : φ ≠ 0) {p₁ p₂ : (ℝ → H) × ℝ}
    (hp₁_Icc : p₁.2 ∈ Set.Icc α₀ α₁) (hp₂_Icc : p₂.2 ∈ Set.Icc α₀ α₁)
    (hp₁ : IsInverseSolution A γ T φ t₀ d₀ p₁)
    (hp₂ : IsInverseSolution A γ T φ t₁ d₁ p₂)
    (hobs₀ : ‖p₂.1 t₀‖ ^ 2 = d₀) :
    p₂.2 = p₁.2 ∧ ∀ t ∈ Set.Icc 0 T, p₂.1 t = p₁.1 t := by
  have hp₂' : IsInverseSolution A γ T φ t₀ d₀ p₂ :=
    ⟨hp₂.alpha_mem_Ioo, hp₂.isForwardSolution, hobs₀⟩
  exact inverseSolution_pair_unique_of_Icc hA hγ hα₀ hα₁ ht₀ ht₀T hφ hp₂_Icc hp₁_Icc hp₂' hp₁

end MainTheorem

/-! ### 4. Generalized Spectral Observable (`Section 7.3`) & Concrete Models -/

section GeneralizedAndConcrete

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma gamma_le_add_endpoints {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.Gamma x ≤ Real.Gamma a + Real.Gamma b := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  rw [Real.Gamma_eq_integral ha, Real.Gamma_eq_integral hx, Real.Gamma_eq_integral hb,
    ← integral_add (Real.GammaIntegral_convergent ha) (Real.GammaIntegral_convergent hb)]
  refine setIntegral_mono_on (Real.GammaIntegral_convergent hx)
    ((Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb))
    measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  have hrpow_le : t ^ (x - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
    rcases le_total t 1 with ht1 | ht1
    · exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht_pos.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht_pos.le _))
  calc Real.exp (-t) * t ^ (x - 1)
      ≤ Real.exp (-t) * (t ^ (a - 1) + t ^ (b - 1)) :=
        mul_le_mul_of_nonneg_left hrpow_le hexp_nn
    _ = Real.exp (-t) * t ^ (a - 1) + Real.exp (-t) * t ^ (b - 1) := by ring

private lemma sin_mul_pi_ge_endpoints {α₀ α₁ α : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (hα : α ∈ Set.Icc α₀ α₁) :
    min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi)) ≤ Real.sin (α * Real.pi) := by
  have hα_ge : α₀ ≤ α := hα.1
  have hα_le : α ≤ α₁ := hα.2
  rcases le_total α (1 / 2) with hhalf | hhalf
  · refine (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_)
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  · refine (min_le_right _ _).trans ?_
    have h1 : Real.sin (α₁ * Real.pi) = Real.sin ((1 - α₁) * Real.pi) := by
      rw [sub_mul, one_mul, Real.sin_pi_sub]
    have h2 : Real.sin (α * Real.pi) = Real.sin ((1 - α) * Real.pi) := by
      rw [sub_mul, one_mul, Real.sin_pi_sub]
    rw [h1, h2]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]

private lemma propagatorDecayConst_le_on_Icc {γ α₀ α₁ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁) :
    ∃ C > 0, ∀ α ∈ Set.Icc α₀ α₁, propagatorDecayConst γ α ≤ C := by
  have hα₁_pos : 0 < α₁ := hα₀.trans_le hα₀₁
  let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  have hsMin : 0 < sMin := lt_min
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  let GMax : ℝ := Real.Gamma (1 - α₁) + Real.Gamma (1 - α₀)
  have hGMax : 0 < GMax := add_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα₁))
    (Real.Gamma_pos_of_pos (sub_pos.mpr (hα₀₁.trans_lt hα₁)))
  refine ⟨GMax / (Real.pi * γ * sMin) + 2 / (Real.pi * sMin) + 2, by positivity, fun α hα ↦ ?_⟩
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hsin_le : sMin ≤ Real.sin (α * Real.pi) := sin_mul_pi_ge_endpoints hα₀ hα₁ hα
  have hG_le : Real.Gamma (1 - α) ≤ GMax :=
    gamma_le_add_endpoints (sub_pos.mpr hα₁) (by linarith [hα.2]) (by linarith [hα.1])
  rw [propagatorDecayConst_def]
  have h1 : Real.Gamma (1 - α) / (Real.pi * γ * Real.sin (α * Real.pi)) ≤
      GMax / (Real.pi * γ * sMin) :=
    (div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (sub_pos.mpr hα_Ioo.2)).le
      (by positivity) (by gcongr)).trans
      (div_le_div_of_nonneg_right hG_le (by positivity))
  have h2 : 2 / (Real.pi * Real.sin (α * Real.pi)) ≤ 2 / (Real.pi * sMin) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity) (by gcongr)
  linarith

private lemma summable_observable_bound_Icc {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α₀ α₁ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ u : ι → ℝ, Summable u ∧
      ∀ α ∈ Set.Icc α₀ α₁, ∀ i : ι,
        Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2 ≤ u i := by
  have hres_mem : (-A.resolvent 0) φ ∈ (spectralMap A hA Φ).domain :=
    hdom (hA.neg_resolvent_zero_mem_domain φ)
  rw [mem_spectralMap_domain_iff hA hb] at hres_mem
  have hsumm_res : Summable (fun i : ι ↦ Φ (lam i) ^ 2 * ((lam i)⁻¹) ^ 2 * ‖b.repr φ i‖ ^ 2) := by
    refine hres_mem.congr fun i ↦ ?_
    have hrepr_res : b.repr ((-A.resolvent 0) φ) i = ((lam i : 𝕜))⁻¹ * b.repr φ i := by
      have h1 := hA.repr_apply_eq hb ⟨(-A.resolvent 0) φ, hA.neg_resolvent_zero_mem_domain φ⟩ i
      rw [hA.apply_neg_resolvent_zero φ] at h1
      have hne : (lam i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hb.pos i).ne'
      calc b.repr ((-A.resolvent 0) φ) i
          = ((lam i : 𝕜))⁻¹ * ((lam i : 𝕜) * b.repr ((-A.resolvent 0) φ) i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = ((lam i : 𝕜))⁻¹ * b.repr φ i := by rw [← h1]
    rw [hrepr_res, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (hb.pos i), mul_pow, mul_pow]
    ring
  obtain ⟨C, hC_pos, hC_spec⟩ := propagatorDecayConst_le_on_Icc hγ hα₀ hα₁ hα₀₁
  let M : ℝ := C * t₀⁻¹
  have hM_pos : 0 < M := mul_pos hC_pos (inv_pos.mpr ht₀)
  refine ⟨fun i ↦ M ^ 2 * (Φ (lam i) ^ 2 * ((lam i)⁻¹) ^ 2 * ‖b.repr φ i‖ ^ 2),
    hsumm_res.const_smul (M ^ 2), fun α hα i ↦ ?_⟩
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hdec := mul_propagator_lt_min hγ hα_Ioo (hb.pos i) ht₀
  have hmin_le : min t₀⁻¹ (t₀ ^ (α - 1)) ≤ t₀⁻¹ := min_le_left _ _
  have hmul_le : lam i * propagator γ α (lam i) t₀ ≤ M := by
    calc lam i * propagator γ α (lam i) t₀
        ≤ propagatorDecayConst γ α * min t₀⁻¹ (t₀ ^ (α - 1)) := hdec.le
      _ ≤ C * t₀⁻¹ := mul_le_mul (hC_spec α hα) hmin_le (by positivity) hC_pos.le
  have hprop_le : propagator γ α (lam i) t₀ ≤ M * (lam i)⁻¹ :=
    (le_mul_inv_iff₀ (hb.pos i)).mpr (by linarith [mul_comm (lam i) (propagator γ α (lam i) t₀)])
  have hprop_sq : propagator γ α (lam i) t₀ ^ 2 ≤ M ^ 2 * ((lam i)⁻¹) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (propagator_pos hγ hα_Ioo (hb.pos i) ht₀.le).le hprop_le 2
  calc Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2
      = propagator γ α (lam i) t₀ ^ 2 * (Φ (lam i) ^ 2 * ‖b.repr φ i‖ ^ 2) := by ring
    _ ≤ (M ^ 2 * ((lam i)⁻¹) ^ 2) * (Φ (lam i) ^ 2 * ‖b.repr φ i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hprop_sq (by positivity)
    _ = M ^ 2 * (Φ (lam i) ^ 2 * ((lam i)⁻¹) ^ 2 * ‖b.repr φ i‖ ^ 2) := by ring

/-- Continuity of `α ↦ observableNormSq A hA Φ γ α φ t₀` on `(0, 1)` for `t₀ > 0` whenever
`A.domain ≤ (spectralMap A hA Φ).domain`. -/
theorem continuousOn_observableNormSq_alpha {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ : ℝ} (hγ : 0 < γ) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun α ↦ observableNormSq A hA Φ γ α φ t₀) (Set.Ioo 0 1) := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  have heq : Set.EqOn (fun α ↦ observableNormSq A hA Φ γ α φ t₀)
      (fun α ↦ ∑' i : κ, Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2)
      (Set.Ioo 0 1) :=
    fun α hα ↦ observableNormSq_eq_tsum hA hb hdom hγ hα φ ht₀
  refine ContinuousOn.congr (fun α hα ↦ ?_) heq
  let α₀ : ℝ := α / 2
  let α₁ : ℝ := (α + 1) / 2
  have hα₀ : 0 < α₀ := half_pos hα.1
  have hα₁ : α₁ < 1 := by dsimp [α₁]; linarith [hα.2]
  have hα₀₁ : α₀ ≤ α₁ := by dsimp [α₀, α₁]; linarith [hα.1, hα.2]
  obtain ⟨u, hsumm, hbound⟩ :=
    summable_observable_bound_Icc hA hb hdom hγ hα₀ hα₁ hα₀₁ φ ht₀
  have hcont_Icc : ContinuousOn
      (fun β ↦ ∑' i : κ, Φ (lam i) ^ 2 * propagator γ β (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2)
      (Set.Icc α₀ α₁) := by
    refine continuousOn_tsum (u := u) (fun i ↦ ?_) hsumm fun i β hβ ↦ ?_
    · exact (continuousOn_const.mul
        (((continuousOn_propagator_alpha hγ (hb.pos i) ht₀).mono
          (Set.Icc_subset_Ioo hα₀ hα₁)).pow 2)).mul continuousOn_const
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound β hβ i
  have hnhds : Set.Icc α₀ α₁ ∈ 𝓝 α :=
    Icc_mem_nhds (by dsimp [α₀]; linarith [hα.1]) (by dsimp [α₁]; linarith [hα.2])
  exact (hcont_Icc.continuousAt hnhds).continuousWithinAt

/-- **Section 7.3 (`\label{ex}`, non-strict monotonicity)**: for
`A.domain ≤ (spectralMap A hA Φ).domain`, `0 < γ`, `0 < α₀`, `α₁ < 1`, and
`t₀ ≥ T₀(γ, α₀, α₁, firstEigenvalue A)`, `α ↦ observableNormSq A hA Φ γ α φ t₀` is non-increasing
on `[α₀, α₁]`. -/
theorem antitoneOn_observableNormSq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α₀ α₁ t₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (φ : H) :
    AntitoneOn (fun α ↦ observableNormSq A hA Φ γ α φ t₀) (Set.Icc α₀ α₁) := by
  by_cases hnt : Nontrivial H
  · have hlam₁_pos : 0 < firstEigenvalue A := hA.firstEigenvalue_pos
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
      ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
    obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
    intro α hα β hβ hαβ
    dsimp only
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
    have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
    rw [observableNormSq_eq_tsum hA hb hdom hγ hβ_Ioo φ ht₀_pos,
      observableNormSq_eq_tsum hA hb hdom hγ hα_Ioo φ ht₀_pos]
    obtain ⟨u, hsumm_u, hbound_u⟩ :=
      summable_observable_bound_Icc hA hb hdom hγ hα₀ hα₁ (hα.1.trans (hαβ.trans hβ.2)) φ ht₀_pos
    have hsumm_α : Summable
        (fun i : κ ↦ Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
      hsumm_u.of_nonneg_of_le (fun _ ↦ by positivity) (hbound_u α hα)
    have hsumm_β : Summable
        (fun i : κ ↦ Φ (lam i) ^ 2 * propagator γ β (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
      hsumm_u.of_nonneg_of_le (fun _ ↦ by positivity) (hbound_u β hβ)
    refine hsumm_β.tsum_le_tsum (fun i ↦ ?_) hsumm_α
    have hanti :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i) ht₀
    have hle : propagator γ β (lam i) t₀ ≤ propagator γ α (lam i) t₀ := hanti.antitoneOn hα hβ hαβ
    have hpos_β := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
    have hsq : propagator γ β (lam i) t₀ ^ 2 ≤ propagator γ α (lam i) t₀ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro α _ β _ _
    dsimp only
    have h0 : ∀ x : H, x = 0 := fun x ↦ Subsingleton.elim x 0
    rw [observableNormSq_def, observableNormSq_def,
      h0 (applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ β φ) t₀),
      h0 (applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ α φ) t₀)]

/-- **Section 7.3 (`\label{ex}`, strict monotonicity)**: when `Φ(μ) ≠ 0` for all `μ > 0` and
`φ ≠ 0`, `α ↦ observableNormSq A hA Φ γ α φ t₀` is strictly decreasing on `[α₀, α₁]`. -/
theorem strictAntiOn_observableNormSq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    (hΦ_ne : ∀ μ > 0, Φ μ ≠ 0)
    {γ α₀ α₁ t₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) {φ : H} (hφ : φ ≠ 0) :
    StrictAntiOn (fun α ↦ observableNormSq A hA Φ γ α φ t₀) (Set.Icc α₀ α₁) := by
  have : Nontrivial H := ⟨⟨φ, 0, hφ⟩⟩
  have hlam₁_pos : 0 < firstEigenvalue A := hA.firstEigenvalue_pos
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  have hex_i₀ : ∃ i₀ : κ, b.repr φ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (b.repr.injective (lp.ext (funext fun i ↦ by simpa using hall i)))
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  intro α hα β hβ hαβ
  dsimp only
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
  rw [observableNormSq_eq_tsum hA hb hdom hγ hβ_Ioo φ ht₀_pos,
    observableNormSq_eq_tsum hA hb hdom hγ hα_Ioo φ ht₀_pos]
  obtain ⟨u, hsumm_u, hbound_u⟩ :=
    summable_observable_bound_Icc hA hb hdom hγ hα₀ hα₁ (hα.1.trans (hαβ.le.trans hβ.2)) φ ht₀_pos
  have hsumm_α : Summable
      (fun i : κ ↦ Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    hsumm_u.of_nonneg_of_le (fun _ ↦ by positivity) (hbound_u α hα)
  have hsumm_β : Summable
      (fun i : κ ↦ Φ (lam i) ^ 2 * propagator γ β (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    hsumm_u.of_nonneg_of_le (fun _ ↦ by positivity) (hbound_u β hβ)
  refine hsumm_β.tsum_lt_tsum (i := i₀) (fun i ↦ ?_) ?_ hsumm_α
  · have hanti :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i) ht₀
    have hle : propagator γ β (lam i) t₀ ≤ propagator γ α (lam i) t₀ :=
      hanti.antitoneOn hα hβ hαβ.le
    have hpos_β := (propagator_pos hγ hβ_Ioo (hb.pos i) ht₀_pos.le).le
    have hsq : propagator γ β (lam i) t₀ ^ 2 ≤ propagator γ α (lam i) t₀ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (sq_nonneg _)
  · have hanti₀ :=
      strictAntiOn_propagator_alpha hγ hα₀ hα₁ hlam₁_pos (hA.firstEigenvalue_le hb i₀) ht₀
    have hlt₀ : propagator γ β (lam i₀) t₀ < propagator γ α (lam i₀) t₀ := hanti₀ hα hβ hαβ
    have hpos_β₀ := propagator_pos hγ hβ_Ioo (hb.pos i₀) ht₀_pos.le
    have hsq_lt : propagator γ β (lam i₀) t₀ ^ 2 < propagator γ α (lam i₀) t₀ ^ 2 := by nlinarith
    have hΦ_sq : 0 < Φ (lam i₀) ^ 2 := sq_pos_of_ne_zero (hΦ_ne (lam i₀) (hb.pos i₀))
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt hΦ_sq)
      (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

/-- **Section 7.3 (`\label{ex}`, existence criterion for generalized spectral observation)**:
for `A.domain ≤ (spectralMap A hA Φ).domain`, `0 < γ`, `0 < α₀ ≤ α₁ < 1`,
`t₀ ≥ T₀(γ, α₀, α₁, firstEigenvalue A)`, `T ≥ t₀`, and `φ : H`, a generalized inverse solution
`(u, α)` with `α ∈ [α₀, α₁]` exists if and only if
`inf_{β ∈ [α₀, α₁]} ‖Φ(A) u_β(t₀)‖² ≤ d₀ ≤ sup_{β ∈ [α₀, α₁]} ‖Φ(A) u_β(t₀)‖²`. -/
theorem inverseObservableSolution_Icc_iff [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T) (φ : H) :
    (∃ p : (ℝ → H) × ℝ, p.2 ∈ Set.Icc α₀ α₁ ∧
        IsInverseObservableSolution A hA Φ γ T φ t₀ d₀ p) ↔
      sInf ((fun α ↦ observableNormSq A hA Φ γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
        d₀ ≤ sSup ((fun α ↦ observableNormSq A hA Φ γ α φ t₀) '' Set.Icc α₀ α₁) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  have hanti := antitoneOn_observableNormSq hA hdom hγ hα₀ hα₁ ht₀ φ
  have hcont : ContinuousOn (fun α ↦ observableNormSq A hA Φ γ α φ t₀) (Set.Icc α₀ α₁) :=
    (continuousOn_observableNormSq_alpha hA hdom hγ φ ht₀_pos).mono (Set.Icc_subset_Ioo hα₀ hα₁)
  rw [sInf_image_Icc_of_antitoneOn hα₀₁ hanti, sSup_image_Icc_of_antitoneOn hα₀₁ hanti]
  constructor
  · rintro ⟨⟨u, α⟩, hα_Icc, hp⟩
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα_Icc.1, hα_Icc.2.trans_lt hα₁⟩
    have heq := eq_forwardSolution_of_isForwardSolution hA hγ hα_Ioo hp.2.1 t₀
      ⟨ht₀_pos.le, ht₀T⟩
    dsimp only at heq
    have happ :
        applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ α φ) t₀ =
          applyCurve (spectralMap A hA Φ) u t₀ := by
      rw [applyCurve_def, applyCurve_def, heq]
    have hd₀_eq : observableNormSq A hA Φ γ α φ t₀ = d₀ := by
      rw [observableNormSq_def, happ, hp.2.2]
    rw [← hd₀_eq]
    exact ⟨hanti hα_Icc (Set.right_mem_Icc.mpr hα₀₁) hα_Icc.2,
      hanti (Set.left_mem_Icc.mpr hα₀₁) hα_Icc hα_Icc.1⟩
  · intro hd₀
    obtain ⟨α, hα_Icc, hU_eq⟩ := intermediate_value_Icc' hα₀₁ hcont hd₀
    have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα_Icc.1, hα_Icc.2.trans_lt hα₁⟩
    refine ⟨(forwardSolution A hA γ α φ, α), hα_Icc, hα_Ioo,
      isForwardSolution_forwardSolution hA hγ hα_Ioo φ T, ?_⟩
    simpa [observableNormSq_def] using hU_eq

/-- **Section 7.3 (`\label{ex}`, uniqueness for generalized spectral observation)**: when `φ ≠ 0`
and `Φ(μ) ≠ 0` for all `μ > 0`, any two solutions `p₁, p₂` of `IsInverseObservableSolution` with
orders in `[α₀, α₁]` satisfy `p₁.2 = p₂.2` and `p₁.1 t = p₂.1 t` for all `t ∈ [0, T]`. -/
theorem inverseObservableSolution_pair_unique_of_Icc [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    (hΦ_ne : ∀ μ > 0, Φ μ ≠ 0) {γ α₀ α₁ T t₀ d₀ : ℝ}
    (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T)
    {φ : H} (hφ : φ ≠ 0) {p₁ p₂ : (ℝ → H) × ℝ}
    (hp₁_Icc : p₁.2 ∈ Set.Icc α₀ α₁) (hp₂_Icc : p₂.2 ∈ Set.Icc α₀ α₁)
    (hp₁ : IsInverseObservableSolution A hA Φ γ T φ t₀ d₀ p₁)
    (hp₂ : IsInverseObservableSolution A hA Φ γ T φ t₀ d₀ p₂) :
    p₁.2 = p₂.2 ∧ ∀ t ∈ Set.Icc 0 T, p₁.1 t = p₂.1 t := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le
    ((one_le_thresholdTime γ α₀ α₁ (firstEigenvalue A)).trans ht₀)
  have hstrict := strictAntiOn_observableNormSq hA hdom hΦ_ne hγ hα₀ hα₁ ht₀ hφ
  have happ1 :
      applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ p₁.2 φ) t₀ =
        applyCurve (spectralMap A hA Φ) p₁.1 t₀ := by
    rw [applyCurve_def, applyCurve_def,
      eq_forwardSolution_of_isForwardSolution hA hγ hp₁.1 hp₁.2.1 t₀ ⟨ht₀_pos.le, ht₀T⟩]
  have happ2 :
      applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ p₂.2 φ) t₀ =
        applyCurve (spectralMap A hA Φ) p₂.1 t₀ := by
    rw [applyCurve_def, applyCurve_def,
      eq_forwardSolution_of_isForwardSolution hA hγ hp₂.1 hp₂.2.1 t₀ ⟨ht₀_pos.le, ht₀T⟩]
  have hU1 : observableNormSq A hA Φ γ p₁.2 φ t₀ = d₀ := by
    rw [observableNormSq_def, happ1, hp₁.2.2]
  have hU2 : observableNormSq A hA Φ γ p₂.2 φ t₀ = d₀ := by
    rw [observableNormSq_def, happ2, hp₂.2.2]
  have hα_eq : p₁.2 = p₂.2 := hstrict.injOn hp₁_Icc hp₂_Icc (hU1.trans hU2.symm)
  refine ⟨hα_eq, fun t ht ↦ ?_⟩
  calc p₁.1 t = forwardSolution A hA γ p₁.2 φ t :=
        eq_forwardSolution_of_isForwardSolution hA hγ hp₁.1 hp₁.2.1 t ht
    _ = forwardSolution A hA γ p₂.2 φ t := by rw [hα_eq]
    _ = p₂.1 t :=
        (eq_forwardSolution_of_isForwardSolution hA hγ hp₂.1 hp₂.2.1 t ht).symm

/-- **Section 7.3 specialization (`Φ(λ) = λ`, `‖A u(t₀)‖² = d₀`)**: existence criterion for the
operator-norm observation `‖A u(t₀)‖² = d₀`. -/
theorem inverseObservableSolution_id_iff [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁ (firstEigenvalue A) ≤ t₀) (ht₀T : t₀ ≤ T) (φ : H) :
    (∃ p : (ℝ → H) × ℝ, p.2 ∈ Set.Icc α₀ α₁ ∧
        IsInverseObservableSolution A hA id γ T φ t₀ d₀ p) ↔
      sInf ((fun α ↦ observableNormSq A hA id γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
        d₀ ≤ sSup ((fun α ↦ observableNormSq A hA id γ α φ t₀) '' Set.Icc α₀ α₁) :=
  inverseObservableSolution_Icc_iff hA (by simp [spectralMap_id hA]) hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T φ

/-- **Section 7.1 concrete inverse problem (`harmonicDiagOp` on `ℓ²(ℕ, ℝ)`)**: unique fractional
order determination for the Sturm–Liouville diagonal model with eigenvalues `n + 1`. -/
theorem existsUnique_order_inverseSolution_harmonicDiagOp
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁
      (firstEigenvalue (𝕜 := ℝ) (H := lp (fun _ : ℕ ↦ ℝ) 2) harmonicDiagOp) ≤ t₀)
    (ht₀T : t₀ ≤ T) {φ : lp (fun _ : ℕ ↦ ℝ) 2} (hφ : φ ≠ 0) :
    (∃! α : ℝ, α ∈ Set.Icc α₀ α₁ ∧
        IsInverseSolution harmonicDiagOp γ T φ t₀ d₀
          (forwardSolution harmonicDiagOp isPositiveCompactInv_harmonicDiagOp γ α φ, α)) ↔
      sInf ((fun α ↦ solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp
        γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
      d₀ ≤ sSup ((fun α ↦ solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp
        γ α φ t₀) '' Set.Icc α₀ α₁) :=
  existsUnique_order_inverseSolution_Icc isPositiveCompactInv_harmonicDiagOp
    hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T hφ

/-- **Section 7.1 concrete inverse problem (`TauCeti.harmonicOscillator1D` on `L²(ℝ, ℂ)`)**:
unique fractional order determination for the 1D quantum harmonic oscillator `-d²/dx² + x²`. -/
theorem existsUnique_order_inverseSolution_harmonicOscillator1D
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁
      (firstEigenvalue (𝕜 := ℂ) (H := Lp ℂ 2 (volume : Measure ℝ))
        TauCeti.harmonicOscillator1D) ≤ t₀)
    (ht₀T : t₀ ≤ T) {φ : Lp ℂ 2 (volume : Measure ℝ)} (hφ : φ ≠ 0) :
    (∃! α : ℝ, α ∈ Set.Icc α₀ α₁ ∧
        IsInverseSolution TauCeti.harmonicOscillator1D γ T φ t₀ d₀
          (forwardSolution TauCeti.harmonicOscillator1D
            isPositiveCompactInv_harmonicOscillator1D γ α φ, α)) ↔
      sInf ((fun α ↦ solutionNormSq TauCeti.harmonicOscillator1D
        isPositiveCompactInv_harmonicOscillator1D γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
      d₀ ≤ sSup ((fun α ↦ solutionNormSq TauCeti.harmonicOscillator1D
        isPositiveCompactInv_harmonicOscillator1D γ α φ t₀) '' Set.Icc α₀ α₁) :=
  existsUnique_order_inverseSolution_Icc isPositiveCompactInv_harmonicOscillator1D
    hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T hφ

/-- **Section 7.2 concrete inverse problem (`matrixRayleighOp M` on `EuclideanSpace ℝ (Fin N)`)**:
unique fractional order determination for any symmetric positive-definite `N × N` matrix `M`. -/
theorem existsUnique_order_inverseSolution_matrixRayleighOp {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {γ α₀ α₁ T t₀ d₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁)
    (ht₀ : thresholdTime γ α₀ α₁
      (firstEigenvalue (𝕜 := ℝ) (H := EuclideanSpace ℝ (Fin N)) (matrixRayleighOp M)) ≤ t₀)
    (ht₀T : t₀ ≤ T) {φ : EuclideanSpace ℝ (Fin N)} (hφ : φ ≠ 0) :
    (∃! α : ℝ, α ∈ Set.Icc α₀ α₁ ∧
        IsInverseSolution (matrixRayleighOp M) γ T φ t₀ d₀
          (forwardSolution (matrixRayleighOp M)
            (isPositiveCompactInv_matrixRayleighOp hM) γ α φ, α)) ↔
      sInf ((fun α ↦ solutionNormSq (matrixRayleighOp M)
        (isPositiveCompactInv_matrixRayleighOp hM) γ α φ t₀) '' Set.Icc α₀ α₁) ≤ d₀ ∧
      d₀ ≤ sSup ((fun α ↦ solutionNormSq (matrixRayleighOp M)
        (isPositiveCompactInv_matrixRayleighOp hM) γ α φ t₀) '' Set.Icc α₀ α₁) :=
  existsUnique_order_inverseSolution_Icc (isPositiveCompactInv_matrixRayleighOp hM)
    hγ hα₀ hα₁ hα₀₁ ht₀ ht₀T hφ

end GeneralizedAndConcrete

end Papers.arxiv_2303_10669
