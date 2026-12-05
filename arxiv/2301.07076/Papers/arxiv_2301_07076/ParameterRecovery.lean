module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.ExplicitSolutionsNonPos
public import Papers.arxiv_2301_07076.ExplicitSolutionsPos

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Cost Parameter Recovery and Oscillatory vs Non-Oscillatory Dichotomy

Formalization of Section 9 of Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of
density for nonlocal mean field game equations with a quadratic cost function* (`arXiv:2301.07076`,
`main.tex`, lines 398–400), covering unique closed-form recovery of
constant cost and diffusion-jump parameters `(a, b)` and `(a, K²)` together with the oscillatory vs
non-oscillatory periodicity dichotomy.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Expectation-based parameter recovery**: `recoverCostA`, `recoverCostA_def`,
  `recoverCostA_apply`, `recoverCostB`, `recoverCostB_def`, `recoverCostB_apply`,
  `recoverCostParams_of_isMeanBVPSolOn`, `eq_costParams_of_isMeanBVPSolOn`.
- **Variance-based parameter recovery**: `recoverVarA`, `recoverVarA_def`, `recoverVarA_apply`,
  `recoverVarKSq`, `recoverVarKSq_def`, `recoverVarKSq_apply`,
  `recoverVarParams_of_isVarBVPClearedSolOn`.
- **Oscillatory vs non-oscillatory dichotomy**: `periodic_explicitMeanPos`,
  `periodic_explicitVarPos`, `not_periodic_explicitMeanNeg`.

## Source correspondence

- `main.tex`, Section 9 (lines 398–400):
  `recoverCostParams_of_isMeanBVPSolOn`, `eq_costParams_of_isMeanBVPSolOn`,
  `recoverVarParams_of_isVarBVPClearedSolOn`, `periodic_explicitMeanPos`,
  `periodic_explicitVarPos`, `not_periodic_explicitMeanNeg`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Section 9: Parameter recovery and oscillatory vs non-oscillatory dichotomy -/

section Section9

private lemma iteratedDeriv_two_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' f'' : ℝ → E} {I : Set ℝ} {t : ℝ} (ht : t ∈ interior I)
    (hf : ∀ s ∈ I, HasDerivWithinAt f (f' s) I s) (hf' : HasDerivWithinAt f' (f'' t) I t) :
    deriv f t = f' t ∧ iteratedDeriv 2 f t = f'' t := by
  have hI_nhds : I ∈ nhds t := mem_interior_iff_mem_nhds.mp ht
  have hd1_at : HasDerivAt f (f' t) t := (hf t (interior_subset ht)).hasDerivAt hI_nhds
  have hd2_at : HasDerivAt f' (f'' t) t := hf'.hasDerivAt hI_nhds
  have hfeq : deriv f =ᶠ[nhds t] f' := by
    refine Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun s hs ↦ ?_
    exact ((hf s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv
  have hd2_deriv : HasDerivAt (deriv f) (f'' t) t := hd2_at.congr_of_eventuallyEq hfeq
  exact ⟨hd1_at.deriv, by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2_deriv.deriv⟩

/-- Closed-form recovery of the quadratic cost coefficient `a` from observations of `E` and its
second derivative `iteratedDeriv 2 E` at two times `t₁, t₂` with `E t₁ ≠ E t₂`:
`a = ⟪E''(t₂) - E''(t₁), E(t₁) - E(t₂)⟫ / (2 * ‖E(t₁) - E(t₂)‖²)`. -/
def recoverCostA {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) : ℝ :=
  ⟪iteratedDeriv 2 E t₂ - iteratedDeriv 2 E t₁, E t₁ - E t₂⟫_ℝ / (2 * ‖E t₁ - E t₂‖ ^ 2)

theorem recoverCostA_def {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    recoverCostA E = fun t₁ t₂ ↦
      ⟪iteratedDeriv 2 E t₂ - iteratedDeriv 2 E t₁, E t₁ - E t₂⟫_ℝ / (2 * ‖E t₁ - E t₂‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem recoverCostA_apply {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    recoverCostA E t₁ t₂ =
      ⟪iteratedDeriv 2 E t₂ - iteratedDeriv 2 E t₁, E t₁ - E t₂⟫_ℝ / (2 * ‖E t₁ - E t₂‖ ^ 2) :=
  rfl

/-- Closed-form recovery of the constant drift vector `b` from observations at `t₁, t₂`:
`b = -(E''(t₁) + 2 a E(t₁))`. -/
def recoverCostB {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -(iteratedDeriv 2 E t₁ + (2 * recoverCostA E t₁ t₂) • E t₁)

theorem recoverCostB_def {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    recoverCostB E = fun t₁ t₂ ↦
      -(iteratedDeriv 2 E t₁ + (2 * recoverCostA E t₁ t₂) • E t₁) :=
  rfl

@[simp, grind =]
theorem recoverCostB_apply {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    recoverCostB E t₁ t₂ = -(iteratedDeriv 2 E t₁ + (2 * recoverCostA E t₁ t₂) • E t₁) :=
  rfl

/-- Exact recovery of constant parameters `(a, b)` from two interior observations
`t₁, t₂ ∈ interior I` of a solution `E` to `IsMeanBVPSolOn` with `E t₁ ≠ E t₂`. -/
theorem recoverCostParams_of_isMeanBVPSolOn {n : ℕ} {a : ℝ}
    {b E₀ ET : EuclideanSpace ℝ (Fin n)} {T t₁ t₂ : ℝ} {I : Set ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)}
    (hE : IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) E₀ ET T I E)
    (ht₁ : t₁ ∈ interior I) (ht₂ : t₂ ∈ interior I) (hne : E t₁ ≠ E t₂) :
    recoverCostA E t₁ t₂ = a ∧ recoverCostB E t₁ t₂ = b := by
  obtain ⟨⟨E', hE'⟩, _, _⟩ := isMeanBVPSolOn_iff.mp hE
  have hd1 := (iteratedDeriv_two_eq_of_hasDerivWithinAt
    (f'' := fun s ↦ -(2 * a) • E s - b) ht₁
    (fun s hs ↦ (hE' s hs).1) (hE' t₁ (interior_subset ht₁)).2).2
  have hd2 := (iteratedDeriv_two_eq_of_hasDerivWithinAt
    (f'' := fun s ↦ -(2 * a) • E s - b) ht₂
    (fun s hs ↦ (hE' s hs).1) (hE' t₂ (interior_subset ht₂)).2).2
  have hdiff : iteratedDeriv 2 E t₂ - iteratedDeriv 2 E t₁ = (2 * a) • (E t₁ - E t₂) := by
    rw [hd1, hd2]
    module
  have hnorm : ‖E t₁ - E t₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have ha_eq : recoverCostA E t₁ t₂ = a := by
    rw [recoverCostA_apply, hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnorm]
  refine ⟨ha_eq, ?_⟩
  rw [recoverCostB_apply, ha_eq, hd1]
  module

/-- Uniqueness of constant parameters `(a, b)` from any solution `E` to `IsMeanBVPSolOn` taking two
distinct values in `interior I`. -/
theorem eq_costParams_of_isMeanBVPSolOn {n : ℕ} {a₁ a₂ : ℝ}
    {b₁ b₂ E₀₁ E₀₂ ET₁ ET₂ : EuclideanSpace ℝ (Fin n)} {T₁ T₂ : ℝ} {I : Set ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)}
    (hE₁ : IsMeanBVPSolOn (fun _ ↦ a₁) (fun _ ↦ b₁) E₀₁ ET₁ T₁ I E)
    (hE₂ : IsMeanBVPSolOn (fun _ ↦ a₂) (fun _ ↦ b₂) E₀₂ ET₂ T₂ I E)
    (hex : ∃ t₁ ∈ interior I, ∃ t₂ ∈ interior I, E t₁ ≠ E t₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hex
  have h1 := recoverCostParams_of_isMeanBVPSolOn hE₁ ht₁ ht₂ hne
  have h2 := recoverCostParams_of_isMeanBVPSolOn hE₂ ht₁ ht₂ hne
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Closed-form recovery of the quadratic cost coefficient `a` from two variance observations
satisfying `V(t₁)² ≠ V(t₂)²`. -/
def recoverVarA (V : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (((deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁) -
    ((deriv V t₂) ^ 2 - 2 * V t₂ * iteratedDeriv 2 V t₂)) / (8 * (V t₁ ^ 2 - V t₂ ^ 2))

theorem recoverVarA_def (V : ℝ → ℝ) :
    recoverVarA V = fun t₁ t₂ ↦
      (((deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁) -
        ((deriv V t₂) ^ 2 - 2 * V t₂ * iteratedDeriv 2 V t₂)) / (8 * (V t₁ ^ 2 - V t₂ ^ 2)) :=
  rfl

@[simp, grind =]
theorem recoverVarA_apply (V : ℝ → ℝ) (t₁ t₂ : ℝ) :
    recoverVarA V t₁ t₂ =
      (((deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁) -
        ((deriv V t₂) ^ 2 - 2 * V t₂ * iteratedDeriv 2 V t₂)) / (8 * (V t₁ ^ 2 - V t₂ ^ 2)) :=
  rfl

/-- Closed-form recovery of `K²` from two variance observations satisfying `V(t₁)² ≠ V(t₂)²`. -/
def recoverVarKSq (V : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁ - 8 * recoverVarA V t₁ t₂ * V t₁ ^ 2

theorem recoverVarKSq_def (V : ℝ → ℝ) :
    recoverVarKSq V = fun t₁ t₂ ↦
      (deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁ - 8 * recoverVarA V t₁ t₂ * V t₁ ^ 2 :=
  rfl

@[simp, grind =]
theorem recoverVarKSq_apply (V : ℝ → ℝ) (t₁ t₂ : ℝ) :
    recoverVarKSq V t₁ t₂ =
      (deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁ - 8 * recoverVarA V t₁ t₂ * V t₁ ^ 2 :=
  rfl

/-- Exact recovery of `(a, K²)` from two interior variance observations `V(t₁)² ≠ V(t₂)²` of a
solution to `IsVarBVPClearedSolOn`. -/
theorem recoverVarParams_of_isVarBVPClearedSolOn {a K V₀ VT T t₁ t₂ : ℝ} {I : Set ℝ}
    {V : ℝ → ℝ} (hV : IsVarBVPClearedSolOn (fun _ ↦ a) K V₀ VT T I V)
    (ht₁ : t₁ ∈ interior I) (ht₂ : t₂ ∈ interior I) (hne : V t₁ ^ 2 ≠ V t₂ ^ 2) :
    recoverVarA V t₁ t₂ = a ∧ recoverVarKSq V t₁ t₂ = K ^ 2 := by
  obtain ⟨⟨V', V'', h⟩, _, _⟩ := isVarBVPClearedSolOn_iff.mp hV
  have hd1 := iteratedDeriv_two_eq_of_hasDerivWithinAt ht₁
    (fun s hs ↦ (h s hs).1) (h t₁ (interior_subset ht₁)).2.1
  have hd2 := iteratedDeriv_two_eq_of_hasDerivWithinAt ht₂
    (fun s hs ↦ (h s hs).1) (h t₂ (interior_subset ht₂)).2.1
  have he1 : (deriv V t₁) ^ 2 - 2 * V t₁ * iteratedDeriv 2 V t₁ = 8 * a * V t₁ ^ 2 + K ^ 2 := by
    rw [hd1.1, hd1.2]
    linarith [(h t₁ (interior_subset ht₁)).2.2]
  have he2 : (deriv V t₂) ^ 2 - 2 * V t₂ * iteratedDeriv 2 V t₂ = 8 * a * V t₂ ^ 2 + K ^ 2 := by
    rw [hd2.1, hd2.2]
    linarith [(h t₂ (interior_subset ht₂)).2.2]
  have hsub : V t₁ ^ 2 - V t₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  have ha_eq : recoverVarA V t₁ t₂ = a := by
    rw [recoverVarA_apply, he1, he2]
    field_simp [hsub]
    ring
  refine ⟨ha_eq, ?_⟩
  rw [recoverVarKSq_apply, ha_eq, he1]
  ring

/-- For `a > 0`, `explicitMeanPos a b C₁ C₂` is periodic with period `2 * π / √(2 * a)`. -/
theorem periodic_explicitMeanPos {n : ℕ} {a : ℝ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (ha : 0 < a) :
    Function.Periodic (explicitMeanPos a b C₁ C₂) (2 * Real.pi / Real.sqrt (2 * a)) := by
  intro t
  rw [explicitMeanPos_apply, explicitMeanPos_apply]
  have hsq : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have harg : Real.sqrt (2 * a) * (t + 2 * Real.pi / Real.sqrt (2 * a)) =
      Real.sqrt (2 * a) * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hsq]
  rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- For `a > 0`, `explicitVarPos sgn a K C₁ C₂` is periodic with period `π / √(2 * a)`. -/
theorem periodic_explicitVarPos {sgn a K C₁ C₂ : ℝ} (ha : 0 < a) :
    Function.Periodic (explicitVarPos sgn a K C₁ C₂) (Real.pi / Real.sqrt (2 * a)) := by
  intro t
  rw [explicitVarPos_apply, explicitVarPos_apply]
  have hsq : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have harg : 2 * Real.sqrt (2 * a) * (t + Real.pi / Real.sqrt (2 * a)) =
      2 * Real.sqrt (2 * a) * t + 2 * Real.pi := by
    rw [mul_add]
    congr 1
    field_simp [hsq]
  rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- For `a < 0`, no nontrivial `explicitMeanNeg a b C₁ C₂` (`C₁ ≠ 0 ∨ C₂ ≠ 0`) has a nonzero real
period `p`. -/
theorem not_periodic_explicitMeanNeg {n : ℕ} {a : ℝ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (ha : a < 0) (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) {p : ℝ} (hp : p ≠ 0) :
    ¬ Function.Periodic (explicitMeanNeg a b C₁ C₂) p := by
  intro hper
  let r := Real.sqrt (-2 * a)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  let q := Real.exp (r * p)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_ne : q ≠ 1 := by
    intro h1
    have h0 : r * p = 0 := by
      dsimp only [q] at h1
      rw [← Real.log_exp (r * p), h1, Real.log_one]
    rcases mul_eq_zero.mp h0 with h | h
    · exact hr.ne' h
    · exact hp h
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.sinh (r * t) • C₁ + Real.cosh (r * t) • C₂
  have hu_eq : ∀ t : ℝ, u t = explicitMeanNeg a b C₁ C₂ t + (2 * a)⁻¹ • b := fun t ↦ by
    dsimp only [u, r]
    rw [explicitMeanNeg_apply]
    module
  have hu0p : u p = u 0 := by rw [hu_eq, hu_eq, ← zero_add p, hper 0]
  have hu02p : u (2 * p) = u 0 := by
    rw [hu_eq, hu_eq, show 2 * p = (0 + p) + p by ring, hper (0 + p), hper 0]
  let D₁ := C₂ + C₁
  let D₂ := C₂ - C₁
  have hD_form : ∀ t : ℝ,
      (2 : ℝ) • u t = Real.exp (r * t) • D₁ + Real.exp (-r * t) • D₂ := fun t ↦ by
    dsimp only [u, D₁, D₂]
    have h1 : Real.exp (r * t) = Real.cosh (r * t) + Real.sinh (r * t) :=
      (Real.cosh_add_sinh _).symm
    have h2 : Real.exp (-r * t) = Real.cosh (r * t) - Real.sinh (r * t) := by
      rw [show -r * t = -(r * t) by ring]
      exact (Real.cosh_sub_sinh _).symm
    rw [h1, h2]
    simp only [add_smul, sub_smul, smul_add, smul_sub]
    module
  have e0 : D₁ + D₂ = (2 : ℝ) • u 0 := by
    have h := hD_form 0
    simpa [mul_zero, Real.exp_zero] using h.symm
  have ep : q • D₁ + q⁻¹ • D₂ = (2 : ℝ) • u 0 := by
    have h := hD_form p
    rw [hu0p] at h
    have hqinv : Real.exp (-r * p) = q⁻¹ := by
      dsimp only [q]; rw [← Real.exp_neg]; ring_nf
    rw [hqinv] at h
    exact h.symm
  have e2p : q ^ 2 • D₁ + (q ^ 2)⁻¹ • D₂ = (2 : ℝ) • u 0 := by
    have h := hD_form (2 * p)
    rw [hu02p] at h
    have hq2 : Real.exp (r * (2 * p)) = q ^ 2 := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; ring_nf
    have hq2inv : Real.exp (-r * (2 * p)) = (q ^ 2)⁻¹ := by
      dsimp only [q]
      rw [show -r * (2 * p) = -((2 : ℕ) * (r * p)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul]
    rw [hq2, hq2inv] at h
    exact h.symm
  have hD₁_eq1 : (q - q⁻¹) • D₁ = (1 - q⁻¹) • ((2 : ℝ) • u 0) := by
    have h := congrArg₂ (· - ·) ep (congrArg (q⁻¹ • ·) e0)
    calc (q - q⁻¹) • D₁ = (q • D₁ + q⁻¹ • D₂) - q⁻¹ • (D₁ + D₂) := by
          rw [smul_add q⁻¹]; module
      _ = (2 : ℝ) • u 0 - q⁻¹ • ((2 : ℝ) • u 0) := h
      _ = (1 - q⁻¹) • ((2 : ℝ) • u 0) := by module
  have hD₁_eq2 : (q ^ 2 - 1) • D₁ = (1 - q⁻¹) • ((2 : ℝ) • u 0) := by
    have h := congrArg₂ (· - ·) e2p (congrArg (q⁻¹ • ·) ep)
    calc (q ^ 2 - 1) • D₁
        = (q ^ 2 • D₁ + (q ^ 2)⁻¹ • D₂) - q⁻¹ • (q • D₁ + q⁻¹ • D₂) := by
          rw [smul_add q⁻¹, smul_smul, smul_smul, inv_mul_cancel₀ hq_pos.ne',
            show q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ by ring, one_smul]
          module
      _ = (2 : ℝ) • u 0 - q⁻¹ • ((2 : ℝ) • u 0) := h
      _ = (1 - q⁻¹) • ((2 : ℝ) • u 0) := by module
  have hD₁_zero_smul : (q⁻¹ * (q - 1) ^ 2 * (q + 1)) • D₁ = 0 := by
    have hdiff : (q ^ 2 - 1) • D₁ - (q - q⁻¹) • D₁ = 0 := by
      rw [hD₁_eq1, hD₁_eq2, sub_self]
    have hcoeff : q ^ 2 - 1 - (q - q⁻¹) = q⁻¹ * (q - 1) ^ 2 * (q + 1) := by
      field_simp [hq_pos.ne']; ring
    rwa [← sub_smul, hcoeff] at hdiff
  have hD₁_coeff_ne : q⁻¹ * (q - 1) ^ 2 * (q + 1) ≠ 0 := by
    have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne
    have hqp1 : 0 < q + 1 := by linarith
    positivity
  have hD₁ : D₁ = 0 := (smul_eq_zero.mp hD₁_zero_smul).resolve_left hD₁_coeff_ne
  rw [hD₁, zero_add] at e0
  rw [hD₁, smul_zero, zero_add] at ep
  have hD₂_zero_smul : (1 - q⁻¹) • D₂ = 0 := by
    have h := congrArg₂ (· - ·) e0 ep
    rw [sub_self, show D₂ - q⁻¹ • D₂ = (1 - q⁻¹) • D₂ by module] at h
    exact h
  have h1mq_ne : 1 - q⁻¹ ≠ 0 := by
    intro h0
    have hinv : q⁻¹ = 1 := by linarith
    exact hq_ne (inv_eq_one.mp hinv)
  have hD₂ : D₂ = 0 := (smul_eq_zero.mp hD₂_zero_smul).resolve_left h1mq_ne
  have hC₁ : C₁ = 0 := by
    have h := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· - ·) hD₁ hD₂)
    dsimp only [D₁, D₂] at h
    simp only [sub_zero, smul_zero] at h
    convert h using 1
    module
  have hC₂ : C₂ = 0 := by
    have h := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) hD₁ hD₂)
    dsimp only [D₁, D₂] at h
    simp only [add_zero, smul_zero] at h
    convert h using 1
    module
  rcases hC with h1 | h2
  · exact h1 hC₁
  · exact h2 hC₂

end Section9

end Papers.arxiv_2301_07076

end
