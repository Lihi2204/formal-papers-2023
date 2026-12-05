module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Chor, Milad Sefidgaran, and
   Abdellatif Zaidi, "More Communication Does Not Result in Smaller Generalization Error in
   Federated Learning", arXiv:2304.12216 (v1), https://arxiv.org/abs/2304.12216. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Leave-One-Out Generalization Error Expansion and Bregman Divergence Form

This module formalizes the Leave-One-Out (LOO) generalization error expansion lemma (Shalev-Shwartz,
Shamir, Srebro, and Sridharan, 2010) and its Bregman divergence specialization for smooth
potentials on real Hilbert spaces, together with measure-preserving coordinate swap/update
transformations and three-level product measure flattening for multi-round federated learning
datasets.

## Main declarations

- `Papers.arxiv_2304_12216.sampleEmpiricalRisk`,
  `Papers.arxiv_2304_12216.sampleEmpiricalRisk_def`,
  `Papers.arxiv_2304_12216.sampleEmpiricalRisk_apply`: empirical risk of a hypothesis on a finite
  `m`-sample.
- `Papers.arxiv_2304_12216.samplePopulationRisk`,
  `Papers.arxiv_2304_12216.samplePopulationRisk_def`,
  `Papers.arxiv_2304_12216.samplePopulationRisk_apply`: population risk with respect to a data
  distribution `μ`.
- `Papers.arxiv_2304_12216.sampleGenError`, `Papers.arxiv_2304_12216.sampleGenError_def`,
  `Papers.arxiv_2304_12216.sampleGenError_apply`: generalization error `samplePopulationRisk -
  sampleEmpiricalRisk`.
- `Papers.arxiv_2304_12216.measurePreserving_swap_pi_prod`,
  `Papers.arxiv_2304_12216.measurePreserving_update_pi_prod`: measure-preserving single-coordinate
  swap and replacement maps on
  `(Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)`.
- `Papers.arxiv_2304_12216.expected_sampleGenError_eq_leaveOneOut`: Leave-One-Out expansion
  expressing expected generalization error as the average expected replacement loss difference.
- `Papers.arxiv_2304_12216.expected_sampleGenError_eq_leaveOneOut_bregman`: Bregman divergence
  Leave-One-Out identity expressing expected Bregman generalization error in terms of
  `⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ`.
- `Papers.arxiv_2304_12216.piFinThree`, `Papers.arxiv_2304_12216.piFinThree_apply`,
  `Papers.arxiv_2304_12216.piFinThree_symm_apply`,
  `Papers.arxiv_2304_12216.measurePreserving_piFinThree`,
  `Papers.arxiv_2304_12216.expected_threeLevel_bregman_gen_eq`: flattening of three-level product
  measures `Fin K → Fin R → Fin τ → Z` to `Fin (K * (R * τ)) → Z` and the resulting three-level
  Bregman Leave-One-Out expansion.

## Source correspondence

- `main.tex` (`arXiv:2304.12216v1`):
  - Section II-A: `expected_sampleGenError_eq_leaveOneOut`.
  - Appendix A.1 (`\label{apdx:missing_proofs}`, `\label{1.1}`–`\label{1.3}`):
    `expected_sampleGenError_eq_leaveOneOut_bregman`.
  - Section I / Section IV:
    `piFinThree`, `measurePreserving_piFinThree`, `expected_threeLevel_bregman_gen_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2304_12216

/-! ### Empirical risk, population risk, and generalization error -/

section RiskDefinitions

/-- Empirical risk `(m : ℝ)⁻¹ * ∑ i : Fin m, loss (d i) w` of hypothesis `w : W` on an `m`-sample
`d : Fin m → Z` under loss function `loss : Z → W → ℝ`. -/
noncomputable def sampleEmpiricalRisk {m : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (d : Fin m → Z) (w : W) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, loss (d i) w

/-- Definitional unfolding of `sampleEmpiricalRisk`. -/
theorem sampleEmpiricalRisk_def {m : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (d : Fin m → Z) (w : W) :
    sampleEmpiricalRisk loss d w = (m : ℝ)⁻¹ * ∑ i : Fin m, loss (d i) w :=
  rfl

/-- Pointwise evaluation of `sampleEmpiricalRisk`. -/
@[simp, grind =]
theorem sampleEmpiricalRisk_apply {m : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (d : Fin m → Z) (w : W) :
    sampleEmpiricalRisk loss d w = (m : ℝ)⁻¹ * ∑ i : Fin m, loss (d i) w :=
  rfl

/-- Population risk `∫ z, loss z w ∂μ` of hypothesis `w : W` with respect to data distribution
`μ : Measure Z` and loss function `loss : Z → W → ℝ`. -/
noncomputable def samplePopulationRisk {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (w : W) : ℝ :=
  ∫ z, loss z w ∂μ

/-- Definitional unfolding of `samplePopulationRisk`. -/
theorem samplePopulationRisk_def {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (w : W) :
    samplePopulationRisk μ loss w = ∫ z, loss z w ∂μ :=
  rfl

/-- Pointwise evaluation of `samplePopulationRisk`. -/
@[simp, grind =]
theorem samplePopulationRisk_apply {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (w : W) :
    samplePopulationRisk μ loss w = ∫ z, loss z w ∂μ :=
  rfl

/-- Generalization error `samplePopulationRisk μ loss w - sampleEmpiricalRisk loss d w` of
hypothesis `w : W` evaluated on `m`-sample `d : Fin m → Z` under distribution `μ : Measure Z` and
loss `loss : Z → W → ℝ`. -/
noncomputable def sampleGenError {m : ℕ} {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (d : Fin m → Z) (w : W) : ℝ :=
  samplePopulationRisk μ loss w - sampleEmpiricalRisk loss d w

/-- Definitional unfolding of `sampleGenError`. -/
theorem sampleGenError_def {m : ℕ} {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (d : Fin m → Z) (w : W) :
    sampleGenError μ loss d w =
      samplePopulationRisk μ loss w - sampleEmpiricalRisk loss d w :=
  rfl

/-- Pointwise evaluation of `sampleGenError`. -/
@[simp, grind =]
theorem sampleGenError_apply {m : ℕ} {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : Z → W → ℝ) (d : Fin m → Z) (w : W) :
    sampleGenError μ loss d w =
      samplePopulationRisk μ loss w - sampleEmpiricalRisk loss d w :=
  rfl

end RiskDefinitions

/-! ### Measure-preserving coordinate swap and update on product measures -/

section MeasurePreservingPi

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {φ : Ω₁ → Ω₂}
    (hφ : MeasurePreserving φ μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ x, g (φ x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ hg)]

/-- Swapping coordinate `i : Fin m` between `p.1 : Fin m → Z` and `p.2 : Fin m → Z` preserves
`(Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)`. -/
theorem measurePreserving_swap_pi_prod {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] (i : Fin m) :
    MeasurePreserving
      (fun p : (Fin m → Z) × (Fin m → Z) ↦
        (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  classical
  let e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin m)
  have he : MeasurePreserving e
      (Measure.pi fun _ : Fin m ↦ μ.prod μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) :=
    measurePreserving_arrowProdEquivProdArrow Z Z (Fin m)
      (fun _ ↦ μ) (fun _ ↦ μ)
  let f : Fin m → Z × Z → Z × Z := fun j ↦ if j = i then Prod.swap else id
  have hf : ∀ j : Fin m, MeasurePreserving (f j) (μ.prod μ) (μ.prod μ) := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simp only [f, ↓reduceIte]
      exact Measure.measurePreserving_swap
    · simp only [f, hji, ↓reduceIte]
      exact MeasurePreserving.id (μ.prod μ)
  have hg : MeasurePreserving (fun (x : Fin m → Z × Z) j ↦ f j (x j))
      (Measure.pi fun _ : Fin m ↦ μ.prod μ)
      (Measure.pi fun _ : Fin m ↦ μ.prod μ) :=
    measurePreserving_pi (fun _ : Fin m ↦ μ.prod μ) (fun _ : Fin m ↦ μ.prod μ) hf
  have hmeas : Measurable
      (fun p : (Fin m → Z) × (Fin m → Z) ↦
        (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))) :=
    ((measurable_update' (a := i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).prodMk
      ((measurable_update' (a := i)).comp
        (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have he_apply : ∀ g : Fin m → Z × Z, e g = (fun j ↦ (g j).1, fun j ↦ (g j).2) := fun _ ↦ rfl
  have he_symm : ∀ p : (Fin m → Z) × (Fin m → Z), e.symm p = fun j ↦ (p.1 j, p.2 j) :=
    fun _ ↦ rfl
  refine (he.comp (hg.comp he.symm)).congr hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, he_symm, he_apply]
  ext j <;> rcases eq_or_ne j i with rfl | hji
  · simp [f]
  · simp [f, hji]
  · simp [f]
  · simp [f, hji]

/-- Replacing coordinate `i : Fin m` of `p.1 : Fin m → Z` with `p.2 i` is `MeasurePreserving`
from `(Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)` to
`Measure.pi fun _ : Fin m ↦ μ`. -/
theorem measurePreserving_update_pi_prod {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (i : Fin m) :
    MeasurePreserving
      (fun p : (Fin m → Z) × (Fin m → Z) ↦ Function.update p.1 i (p.2 i))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))
      (Measure.pi fun _ : Fin m ↦ μ) :=
  measurePreserving_fst.comp (measurePreserving_swap_pi_prod μ i)

end MeasurePreservingPi

/-! ### Leave-One-Out Expansion Lemma and Bregman Divergence Specialization -/

section LeaveOneOut

private lemma integrable_leaveOneOut_terms {m : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (loss : Z → W → ℝ) (alg : (Fin m → Z) → W)
    (h_pop : Integrable (fun p : (Fin m → Z) × Z ↦ loss p.2 (alg p.1))
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    (h_emp : ∀ i : Fin m,
      Integrable (fun d : Fin m → Z ↦ loss (d i) (alg d)) (Measure.pi fun _ : Fin m ↦ μ))
    (i : Fin m) :
    Integrable (fun p : (Fin m → Z) × (Fin m → Z) ↦ loss (p.2 i) (alg p.1))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) ∧
    Integrable
      (fun p : (Fin m → Z) × (Fin m → Z) ↦ loss (p.2 i) (alg (Function.update p.1 i (p.2 i))))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  let ν := Measure.pi fun _ : Fin m ↦ μ
  have hφ : MeasurePreserving (fun p : (Fin m → Z) × (Fin m → Z) ↦ (p.1, p.2 i))
      (ν.prod ν) (ν.prod μ) :=
    (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin m ↦ μ) i)
  refine ⟨hφ.integrable_comp_of_integrable h_pop, ?_⟩
  have hupd := (measurePreserving_update_pi_prod μ i).integrable_comp_of_integrable (h_emp i)
  simpa only [Function.comp_def, Function.update_self] using hupd

private lemma bregmanDivergence_sub_bregmanDivergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} (hF : Differentiable ℝ F) (w w' z : E) :
    bregmanDivergence F w z - bregmanDivergence F w' z =
      (F w - F w') + ⟪gradient F z, w' - w⟫_ℝ := by
  have hgrad : HasFDerivAt F (innerSL ℝ (gradient F z)) z :=
    (hF z).hasGradientAt.hasFDerivAt
  rw [hgrad.bregmanDivergence_eq w, hgrad.bregmanDivergence_eq w']
  simp only [innerSL_apply_apply, inner_sub_right]
  ring

private lemma integrable_bregman_inner_prod {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} (hF : Differentiable ℝ F) (alg : (Fin m → E) → E)
    (h_pop : Integrable
      (fun p : (Fin m → E) × E ↦ bregmanDivergence F (alg p.1) p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    (h_emp : ∀ i : Fin m,
      Integrable (fun d : Fin m → E ↦ bregmanDivergence F (alg d) (d i))
        (Measure.pi fun _ : Fin m ↦ μ))
    (hF_int : Integrable (fun d : Fin m → E ↦ F (alg d))
      (Measure.pi fun _ : Fin m ↦ μ))
    (i : Fin m) :
    Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦
        ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  obtain ⟨h1, h2⟩ := integrable_leaveOneOut_terms μ
    (fun z w ↦ bregmanDivergence F w z) alg h_pop h_emp i
  let ν := Measure.pi fun _ : Fin m ↦ μ
  have hF1 := (measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp_of_integrable hF_int
  have hF2 := (measurePreserving_update_pi_prod μ i).integrable_comp_of_integrable hF_int
  have h_eq :
      (fun p : (Fin m → E) × (Fin m → E) ↦
        ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ) =
      fun p : (Fin m → E) × (Fin m → E) ↦
        (bregmanDivergence F (alg p.1) (p.2 i) -
          bregmanDivergence F (alg (Function.update p.1 i (p.2 i))) (p.2 i)) -
        (F (alg p.1) - F (alg (Function.update p.1 i (p.2 i)))) := by
    ext p
    have hb := bregmanDivergence_sub_bregmanDivergence hF (alg p.1)
      (alg (Function.update p.1 i (p.2 i))) (p.2 i)
    linarith
  rw [h_eq]
  exact (h1.sub h2).sub (hF1.sub hF2)

/-- **Leave-One-Out Expansion Lemma**: for `0 < m` and a probability measure `μ`, the expected
generalization error of `alg` over `Measure.pi fun _ : Fin m ↦ μ` equals `(m : ℝ)⁻¹` times the
sum over `i : Fin m` of the expected loss difference `loss (p.2 i) (alg p.1) -
loss (p.2 i) (alg (Function.update p.1 i (p.2 i)))` over the product measure. -/
theorem expected_sampleGenError_eq_leaveOneOut {m : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (hm : 0 < m) (μ : Measure Z) [IsProbabilityMeasure μ]
    (loss : Z → W → ℝ) (alg : (Fin m → Z) → W)
    (h_pop : Integrable (fun p : (Fin m → Z) × Z ↦ loss p.2 (alg p.1))
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    (h_emp : ∀ i : Fin m,
      Integrable (fun d : Fin m → Z ↦ loss (d i) (alg d)) (Measure.pi fun _ : Fin m ↦ μ)) :
    ∫ d : Fin m → Z, sampleGenError μ loss d (alg d) ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ p : (Fin m → Z) × (Fin m → Z),
          (loss (p.2 i) (alg p.1) - loss (p.2 i) (alg (Function.update p.1 i (p.2 i))))
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  set ν := Measure.pi fun _ : Fin m ↦ μ
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h_pop_int : Integrable (fun d : Fin m → Z ↦ samplePopulationRisk μ loss (alg d)) ν := by
    simpa only [samplePopulationRisk_apply] using h_pop.integral_prod_left
  have h_emp_int : Integrable (fun d : Fin m → Z ↦ sampleEmpiricalRisk loss d (alg d)) ν := by
    simp only [sampleEmpiricalRisk_apply]
    exact (integrable_finsetSum univ fun i _ ↦ h_emp i).const_mul (m : ℝ)⁻¹
  have h_pop_eq : ∫ d : Fin m → Z, samplePopulationRisk μ loss (alg d) ∂ν =
      ∫ p : (Fin m → Z) × Z, loss p.2 (alg p.1) ∂(ν.prod μ) := by
    simpa only [samplePopulationRisk_apply] using
      (integral_prod (fun p : (Fin m → Z) × Z ↦ loss p.2 (alg p.1)) h_pop).symm
  have h_emp_eq : ∫ d : Fin m → Z, sampleEmpiricalRisk loss d (alg d) ∂ν =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ d : Fin m → Z, loss (d i) (alg d) ∂ν := by
    simp only [sampleEmpiricalRisk_apply]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ h_emp i]
  have h_term1 : ∀ i : Fin m,
      ∫ p : (Fin m → Z) × (Fin m → Z), loss (p.2 i) (alg p.1) ∂(ν.prod ν) =
        ∫ p : (Fin m → Z) × Z, loss p.2 (alg p.1) ∂(ν.prod μ) := fun i ↦ by
    have hφ : MeasurePreserving (fun p : (Fin m → Z) × (Fin m → Z) ↦ (p.1, p.2 i))
        (ν.prod ν) (ν.prod μ) :=
      (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin m ↦ μ) i)
    exact integral_comp_measurePreserving hφ h_pop.aestronglyMeasurable
  have h_term2 : ∀ i : Fin m,
      ∫ p : (Fin m → Z) × (Fin m → Z),
          loss (p.2 i) (alg (Function.update p.1 i (p.2 i))) ∂(ν.prod ν) =
        ∫ d : Fin m → Z, loss (d i) (alg d) ∂ν := fun i ↦ by
    have hcomp := integral_comp_measurePreserving (measurePreserving_update_pi_prod μ i)
      (h_emp i).aestronglyMeasurable
    simpa only [Function.update_self] using hcomp
  have h_diff : ∀ i : Fin m,
      ∫ p : (Fin m → Z) × (Fin m → Z),
          (loss (p.2 i) (alg p.1) - loss (p.2 i) (alg (Function.update p.1 i (p.2 i))))
        ∂(ν.prod ν) =
        (∫ p : (Fin m → Z) × Z, loss p.2 (alg p.1) ∂(ν.prod μ)) -
          ∫ d : Fin m → Z, loss (d i) (alg d) ∂ν := fun i ↦ by
    obtain ⟨h1, h2⟩ := integrable_leaveOneOut_terms μ loss alg h_pop h_emp i
    rw [integral_sub h1 h2, h_term1 i, h_term2 i]
  simp_rw [sampleGenError_apply]
  rw [integral_sub h_pop_int h_emp_int, h_pop_eq, h_emp_eq]
  simp_rw [h_diff, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

/-- **Bregman Leave-One-Out Lemma**: for `0 < m`, a continuously differentiable potential
`F : E → ℝ` on a real Hilbert space `E`, and an algorithm `alg : (Fin m → E) → E`, the expected
generalization error with Bregman divergence loss `fun z w ↦ bregmanDivergence F w z` equals
`(m : ℝ)⁻¹` times the sum over `i : Fin m` of the expected inner product
`⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ`. -/
theorem expected_sampleGenError_eq_leaveOneOut_bregman {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hm : 0 < m) (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (alg : (Fin m → E) → E)
    (h_pop : Integrable
      (fun p : (Fin m → E) × E ↦ bregmanDivergence F (alg p.1) p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    (h_emp : ∀ i : Fin m,
      Integrable (fun d : Fin m → E ↦ bregmanDivergence F (alg d) (d i))
        (Measure.pi fun _ : Fin m ↦ μ))
    (hF_int : Integrable (fun d : Fin m → E ↦ F (alg d))
      (Measure.pi fun _ : Fin m ↦ μ)) :
    ∫ d : Fin m → E,
        sampleGenError μ (fun z w ↦ bregmanDivergence F w z) d (alg d)
      ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ p : (Fin m → E) × (Fin m → E),
          ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  set ν := Measure.pi fun _ : Fin m ↦ μ
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  rw [expected_sampleGenError_eq_leaveOneOut hm μ (fun z w ↦ bregmanDivergence F w z) alg
    h_pop h_emp]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hF1 : Integrable (fun p : (Fin m → E) × (Fin m → E) ↦ F (alg p.1)) (ν.prod ν) :=
    (measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp_of_integrable hF_int
  have hF2 : Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦ F (alg (Function.update p.1 i (p.2 i))))
      (ν.prod ν) :=
    (measurePreserving_update_pi_prod μ i).integrable_comp_of_integrable hF_int
  have hg2 : Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦
        F (alg p.1) - F (alg (Function.update p.1 i (p.2 i))))
      (ν.prod ν) :=
    hF1.sub hF2
  have hg2_int :
      ∫ p : (Fin m → E) × (Fin m → E),
          (F (alg p.1) - F (alg (Function.update p.1 i (p.2 i)))) ∂(ν.prod ν) = 0 := by
    rw [integral_sub hF1 hF2,
      integral_comp_measurePreserving measurePreserving_fst hF_int.aestronglyMeasurable,
      integral_comp_measurePreserving (measurePreserving_update_pi_prod μ i)
        hF_int.aestronglyMeasurable,
      sub_self]
  have hint_g := integrable_bregman_inner_prod μ hdiff alg h_pop h_emp hF_int i
  have h_pt :
      (fun p : (Fin m → E) × (Fin m → E) ↦
        bregmanDivergence F (alg p.1) (p.2 i) -
          bregmanDivergence F (alg (Function.update p.1 i (p.2 i))) (p.2 i)) =
      fun p : (Fin m → E) × (Fin m → E) ↦
        (F (alg p.1) - F (alg (Function.update p.1 i (p.2 i)))) +
          ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ := by
    ext p
    exact bregmanDivergence_sub_bregmanDivergence hdiff (alg p.1)
      (alg (Function.update p.1 i (p.2 i))) (p.2 i)
  rw [h_pt, integral_add hg2 hint_g, hg2_int, zero_add]

end LeaveOneOut

/-! ### Three-Level Product Measure Flattening -/

section ThreeLevelFlattening

/-- Measurable equivalence flattening three-level sample arrays `Fin K → Fin R → Fin τ → Z`
into one-dimensional sample arrays `Fin (K * (R * τ)) → Z`. -/
def piFinThree (K R τ : ℕ) (Z : Type*) [MeasurableSpace Z] :
    (Fin K → Fin R → Fin τ → Z) ≃ᵐ (Fin (K * (R * τ)) → Z) :=
  (MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.curry (Fin R) (Fin τ) Z).symm).trans
    ((MeasurableEquiv.curry (Fin K) (Fin R × Fin τ) Z).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Z)
        ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv)))

/-- Evaluation of `(piFinThree K R τ Z).symm` at indices `(k, r, t)`. -/
@[simp]
theorem piFinThree_symm_apply (K R τ : ℕ) {Z : Type*} [MeasurableSpace Z]
    (d : Fin (K * (R * τ)) → Z) (k : Fin K) (r : Fin R) (t : Fin τ) :
    (piFinThree K R τ Z).symm d k r t = d (finProdFinEquiv (k, finProdFinEquiv (r, t))) :=
  rfl

private theorem piFinThree_apply_idx (K R τ : ℕ) {Z : Type*} [MeasurableSpace Z]
    (s : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ) :
    piFinThree K R τ Z s (finProdFinEquiv (k, finProdFinEquiv (r, t))) = s k r t := by
  have h := congr_fun ((piFinThree K R τ Z).symm_apply_apply s) k
  have h' := congr_fun (congr_fun h r) t
  simpa only [piFinThree_symm_apply] using h'

/-- Evaluation of `piFinThree K R τ Z` at index `i : Fin (K * (R * τ))`. -/
theorem piFinThree_apply (K R τ : ℕ) {Z : Type*} [MeasurableSpace Z]
    (s : Fin K → Fin R → Fin τ → Z) (i : Fin (K * (R * τ))) :
    piFinThree K R τ Z s i = s i.divNat i.modNat.divNat i.modNat.modNat := by
  let eIdx := (Equiv.prodCongrRight fun _ : Fin K ↦ finProdFinEquiv (m := R) (n := τ)).trans
    finProdFinEquiv
  have hidx :
      finProdFinEquiv (i.divNat, finProdFinEquiv (i.modNat.divNat, i.modNat.modNat)) = i :=
    eIdx.apply_symm_apply i
  conv_lhs => rw [← hidx]
  exact piFinThree_apply_idx K R τ s i.divNat i.modNat.divNat i.modNat.modNat

private theorem piFinThree_symm_update_idx (K R τ : ℕ) {Z : Type*} [MeasurableSpace Z]
    (s : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ) (z : Z) :
    (piFinThree K R τ Z).symm
        (Function.update (piFinThree K R τ Z s)
          (finProdFinEquiv (k, finProdFinEquiv (r, t))) z) =
      Function.update s k (Function.update (s k) r (Function.update (s k r) t z)) := by
  ext k' r' t'
  rw [piFinThree_symm_apply]
  rcases eq_or_ne k' k with rfl | hk
  · rcases eq_or_ne r' r with rfl | hr
    · rcases eq_or_ne t' t with rfl | ht
      · simp
      · have hne : finProdFinEquiv (k', finProdFinEquiv (r', t')) ≠
            finProdFinEquiv (k', finProdFinEquiv (r', t)) := by
          intro h
          have h1 := Prod.ext_iff.mp (finProdFinEquiv.injective h)
          exact ht (Prod.ext_iff.mp (finProdFinEquiv.injective h1.2)).2
        simp [Function.update_of_ne hne, Function.update_of_ne ht, piFinThree_apply_idx]
    · have hne : finProdFinEquiv (k', finProdFinEquiv (r', t')) ≠
          finProdFinEquiv (k', finProdFinEquiv (r, t)) := by
        intro h
        have h1 := Prod.ext_iff.mp (finProdFinEquiv.injective h)
        exact hr (Prod.ext_iff.mp (finProdFinEquiv.injective h1.2)).1
      simp [Function.update_of_ne hne, Function.update_of_ne hr, piFinThree_apply_idx]
  · have hne : finProdFinEquiv (k', finProdFinEquiv (r', t')) ≠
        finProdFinEquiv (k, finProdFinEquiv (r, t)) := by
      intro h
      exact hk (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
    simp [Function.update_of_ne hne, Function.update_of_ne hk, piFinThree_apply_idx]

private theorem measurePreserving_curry_symm (ι κ Z : Type*) [Fintype ι] [Fintype κ]
    [MeasurableSpace Z] (μ : Measure Z) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ Z).symm
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ)
      (Measure.pi fun _ : ι × κ ↦ μ) where
  measurable := (MeasurableEquiv.curry ι κ Z).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [(MeasurableEquiv.curry ι κ Z).symm.map_apply]
    have hpre : (MeasurableEquiv.curry ι κ Z).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : ι ↦ Set.univ.pi (fun j : κ ↦ s (i, j))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i j ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i j⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι × κ ↦ μ (s p))).symm

/-- Flattening the three-level product measure
`Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ`
via `piFinThree K R τ Z` preserves the product measure `Measure.pi fun _ : Fin (K * (R * τ)) ↦ μ`.
-/
theorem measurePreserving_piFinThree (K R τ : ℕ) {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] :
    MeasurePreserving (piFinThree K R τ Z)
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (Measure.pi fun _ : Fin (K * (R * τ)) ↦ μ) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin K ↦
        (MeasurableEquiv.curry (Fin R) (Fin τ) Z).symm)
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R × Fin τ ↦ μ) :=
    measurePreserving_pi
      (fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (fun _ : Fin K ↦ Measure.pi fun _ : Fin R × Fin τ ↦ μ)
      fun _ ↦ measurePreserving_curry_symm (Fin R) (Fin τ) Z μ
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin K) (Fin R × Fin τ) Z).symm
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R × Fin τ ↦ μ)
      (Measure.pi fun _ : Fin K × (Fin R × Fin τ) ↦ μ) :=
    measurePreserving_curry_symm (Fin K) (Fin R × Fin τ) Z μ
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (K * (R * τ)) ↦ Z)
        ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv))
      (Measure.pi fun _ : Fin K × (Fin R × Fin τ) ↦ μ)
      (Measure.pi fun _ : Fin (K * (R * τ)) ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (K * (R * τ)) ↦ μ)
      ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv)
  exact ⟨(piFinThree K R τ Z).measurable, (h3.comp (h2.comp h1)).map_eq⟩

private theorem sum_finThree {M : Type*} [AddCommMonoid M] (K R τ : ℕ)
    (f : Fin (K * (R * τ)) → M) :
    ∑ idx : Fin (K * (R * τ)), f idx =
      ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, f (finProdFinEquiv (k, finProdFinEquiv (r, t))) := by
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin K × Fin (R * τ) ↦ f (finProdFinEquiv p)) f (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin R × Fin τ ↦ f (finProdFinEquiv (k, finProdFinEquiv q)))
    (fun q : Fin (R * τ) ↦ f (finProdFinEquiv (k, q))) (fun _ ↦ rfl)]
  exact Fintype.sum_prod_type _

/-- **Three-level Bregman Leave-One-Out expansion**: for `0 < K`, `0 < R`, `0 < τ` and an i.i.d.
three-level sample `s : Fin K → Fin R → Fin τ → E`, the expected Bregman generalization error of
`alg s` equals `((K * (R * τ) : ℕ) : ℝ)⁻¹` times the triple sum over `(k, r, t)` of the expected
inner product `⟪gradient F (p.2 k r t), alg s^{(k,r,t)} - alg p.1⟫_ℝ`, where `s^{(k,r,t)}`
replaces entry `(k, r, t)` of `p.1` by `p.2 k r t`. -/
theorem expected_threeLevel_bregman_gen_eq {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (alg : (Fin K → Fin R → Fin τ → E) → E)
    (h_pop : Integrable
      (fun p : (Fin K → Fin R → Fin τ → E) × E ↦ bregmanDivergence F (alg p.1) p.2)
      ((Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin R) (t : Fin τ),
      Integrable
        (fun s : Fin K → Fin R → Fin τ → E ↦ bregmanDivergence F (alg s) (s k r t))
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable (fun s : Fin K → Fin R → Fin τ → E ↦ F (alg s))
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) :
    ∫ s : Fin K → Fin R → Fin τ → E,
        (samplePopulationRisk μ (fun z w ↦ bregmanDivergence F w z) (alg s) -
          ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
            ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, bregmanDivergence F (alg s) (s k r t))
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) =
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ,
          ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
            ⟪gradient F (p.2 k r t),
              alg (Function.update p.1 k
                (Function.update (p.1 k) r (Function.update (p.1 k r) t (p.2 k r t)))) -
                alg p.1⟫_ℝ
          ∂((Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
            (Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) := by
  let μ3 := Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ
  let ν := Measure.pi fun _ : Fin (K * (R * τ)) ↦ μ
  let e := piFinThree K R τ E
  have he : MeasurePreserving e μ3 ν := measurePreserving_piFinThree K R τ μ
  let algFlat : (Fin (K * (R * τ)) → E) → E := fun d ↦ alg (e.symm d)
  have hm : 0 < K * (R * τ) := Nat.mul_pos hK (Nat.mul_pos hR hτ)
  have h_pop_flat : Integrable
      (fun p : (Fin (K * (R * τ)) → E) × E ↦ bregmanDivergence F (algFlat p.1) p.2)
      (ν.prod μ) :=
    (he.symm.prod (MeasurePreserving.id μ)).integrable_comp_of_integrable h_pop
  have h_emp_flat : ∀ idx : Fin (K * (R * τ)),
      Integrable (fun d : Fin (K * (R * τ)) → E ↦ bregmanDivergence F (algFlat d) (d idx)) ν := by
    intro idx
    let eIdx := (Equiv.prodCongrRight fun _ : Fin K ↦ finProdFinEquiv (m := R) (n := τ)).trans
      finProdFinEquiv
    have hidx :
        finProdFinEquiv (idx.divNat, finProdFinEquiv (idx.modNat.divNat, idx.modNat.modNat)) =
          idx :=
      eIdx.apply_symm_apply idx
    rw [← hidx]
    have hcomp := he.symm.integrable_comp_of_integrable
      (h_emp idx.divNat idx.modNat.divNat idx.modNat.modNat)
    simpa only [Function.comp_def, piFinThree_symm_apply, e, algFlat] using hcomp
  have hF_flat : Integrable (fun d : Fin (K * (R * τ)) → E ↦ F (algFlat d)) ν :=
    he.symm.integrable_comp_of_integrable hF_int
  have hloo := expected_sampleGenError_eq_leaveOneOut_bregman hm μ F hF algFlat
    h_pop_flat h_emp_flat hF_flat
  have hlhs :
      ∫ s : Fin K → Fin R → Fin τ → E,
          (samplePopulationRisk μ (fun z w ↦ bregmanDivergence F w z) (alg s) -
            ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
              ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, bregmanDivergence F (alg s) (s k r t))
        ∂μ3 =
      ∫ d : Fin (K * (R * τ)) → E,
          sampleGenError μ (fun z w ↦ bregmanDivergence F w z) d (algFlat d) ∂ν := by
    have hint : Integrable
        (fun d : Fin (K * (R * τ)) → E ↦
          sampleGenError μ (fun z w ↦ bregmanDivergence F w z) d (algFlat d)) ν := by
      simp only [sampleGenError_apply, samplePopulationRisk_apply, sampleEmpiricalRisk_apply]
      exact h_pop_flat.integral_prod_left.sub
        ((integrable_finsetSum univ fun idx _ ↦ h_emp_flat idx).const_mul _)
    rw [← integral_comp_measurePreserving he hint.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [algFlat, e.symm_apply_apply, sampleGenError_apply, sampleEmpiricalRisk_apply]
    rw [sum_finThree K R τ fun idx ↦ bregmanDivergence F (alg s) (e s idx)]
    dsimp only [e]
    simp_rw [piFinThree_apply_idx]
  have hrhs :
      ∑ idx : Fin (K * (R * τ)),
        ∫ p : (Fin (K * (R * τ)) → E) × (Fin (K * (R * τ)) → E),
          ⟪gradient F (p.2 idx), algFlat (Function.update p.1 idx (p.2 idx)) - algFlat p.1⟫_ℝ
        ∂(ν.prod ν) =
      ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ,
        ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k r t),
            alg (Function.update p.1 k
              (Function.update (p.1 k) r (Function.update (p.1 k r) t (p.2 k r t)))) -
              alg p.1⟫_ℝ
        ∂(μ3.prod μ3) := by
    rw [sum_finThree K R τ]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun t _ ↦ ?_
    let idx := finProdFinEquiv (k, finProdFinEquiv (r, t))
    have hint_p := integrable_bregman_inner_prod μ (hF.differentiable one_ne_zero) algFlat
      h_pop_flat h_emp_flat hF_flat idx
    rw [← integral_comp_measurePreserving (he.prod he) hint_p.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [algFlat, e, idx]
    rw [Prod.map_fst, Prod.map_snd, piFinThree_apply_idx, piFinThree_symm_update_idx,
      (piFinThree K R τ E).symm_apply_apply]
  rw [hlhs, hloo, hrhs]

end ThreeLevelFlattening

end Papers.arxiv_2304_12216
