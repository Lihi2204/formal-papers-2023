module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Sketching.Recovery
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.StrongLaw

/-!
# Continuous Sketch Functions, Empirical Estimation, Continuity, and Contraction

Formalization of Section 2.3 (continuous sketch functions, `L^2` product-measure integral
identities, probability-density expectation bridges, finite-sample empirical estimators,
unbiasedness, strong-law almost-sure consistency, and pseudoinverse perturbation continuity) and
Section 3 Figure 4 (iterative bottom-up tree contraction for observable inner products) from Xun
Tang and Lexing Ying, *Solving high-dimensional Fokker-Planck equation with functional hierarchical
tensor* (`arXiv:2312.07455v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07455.sketchFun`,
  `Papers.arxiv_2312_07455.integral_functionalTensorEval_mul_sketchFun`,
  `Papers.arxiv_2312_07455.integral_withDensity_sketchFun`:
  continuous sketch functions and `L^2` orthonormal-basis / empirical-density expectation bridges.
* `Papers.arxiv_2312_07455.empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.empiricalInternalRHS`,
  `Papers.arxiv_2312_07455.empiricalRootRHS`, `Papers.arxiv_2312_07455.empiricalLeafRHS`,
  `Papers.arxiv_2312_07455.integral_empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.ae_tendsto_empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.eventuallyEq_pinv_normalInv`,
  `Papers.arxiv_2312_07455.continuousAt_pinv_of_injective`,
  `Papers.arxiv_2312_07455.tendsto_evalFHT_solveSketchedHTN`:
  finite-sample unbiasedness, strong-law convergence, and pseudoinverse perturbation continuity.
* `Papers.arxiv_2312_07455.subtreeOverlapMat`, `Papers.arxiv_2312_07455.htnInner`,
  `Papers.arxiv_2312_07455.htnInner_eq_sum_contractTensor`,
  `Papers.arxiv_2312_07455.integral_evalFHT_mul_eq_htnInner`,
  `Papers.arxiv_2312_07455.integral_obs_withDensity_evalFHT_eq_htnInner`:
  bottom-up tree overlap contraction for observable inner products (Figure 4).

## Source correspondence

* Section 2.3, `\label{eqn: sketch function}` and `\label{eqn: Z_ag approximation}`
  (`main.tex` lines 294–314): `sketchFun`, `integral_functionalTensorEval_mul_sketchFun`,
  `integral_withDensity_sketchFun`, `empiricalCrossSketch`, `empiricalInternalRHS`,
  `empiricalRootRHS`, `empiricalLeafRHS`, `integral_empiricalCrossSketch`,
  `ae_tendsto_empiricalCrossSketch`, `eventuallyEq_pinv_normalInv`,
  `continuousAt_pinv_of_injective`, `tendsto_evalFHT_solveSketchedHTN`.
* Section 3, `\label{fig:Observable_obtain}` (`main.tex` lines 375–387):
  `subtreeOverlapMat`, `htnInner`, `htnInner_eq_sum_contractTensor`,
  `integral_evalFHT_mul_eq_htnInner`, `integral_obs_withDensity_evalFHT_eq_htnInner`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology ENNReal ProbabilityTheory Function
open MeasureTheory Filter ProbabilityTheory

namespace Papers.arxiv_2312_07455

section ContinuousSketching

/-- Continuous sketch function `s_T(y_T) = ∑_{i_T} S(i_T, μ) ∏_{j ∈ T} ψ_{i_j}(y_j)` induced
by a discrete sketch matrix `S : Matrix (T → Fin n) (Fin rSketch) ℝ` and univariate basis `ψ`. -/
def sketchFun {d n rSketch : ℕ} (T : Finset (Fin d)) (ψ : Fin n → ℝ → ℝ)
    (S : Matrix (T → Fin n) (Fin rSketch) ℝ) (μ : Fin rSketch) (y : Fin d → ℝ) : ℝ :=
  ∑ u : T → Fin n, S u μ * ∏ j : T, ψ (u j) (y j.1)

/-- Definitional formula for `sketchFun`. -/
theorem sketchFun_def {d n rSketch : ℕ} (T : Finset (Fin d)) (ψ : Fin n → ℝ → ℝ)
    (S : Matrix (T → Fin n) (Fin rSketch) ℝ) (μ : Fin rSketch) (y : Fin d → ℝ) :
    sketchFun T ψ S μ y = ∑ u : T → Fin n, S u μ * ∏ j : T, ψ (u j) (y j.1) := rfl

private lemma prod_fin_eq_prod_block_mul_compl {d : ℕ} (T : Finset (Fin d)) (f : Fin d → ℝ) :
    (∏ j : Fin d, f j) = (∏ j : T, f j.1) * (∏ j : (Tᶜ : Finset (Fin d)), f j.1) := by
  have h1 : (∏ j : T, f j.1) = ∏ j ∈ T, f j := Finset.prod_coe_sort T f
  have h2 : (∏ j : (Tᶜ : Finset (Fin d)), f j.1) = ∏ j ∈ Tᶜ, f j := Finset.prod_coe_sort Tᶜ f
  rw [h1, h2, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]

private lemma integral_prod_fin_univ {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, SigmaFinite (ν j)] (g : Fin d → ℝ → ℝ) :
    (∫ y : Fin d → ℝ, (∏ j : Fin d, g j (y j)) ∂Measure.pi ν) =
      ∏ j : Fin d, ∫ x : ℝ, g j x ∂(ν j) :=
  MeasureTheory.integral_fintype_prod_eq_prod (fun j x ↦ g j x)

private lemma integrable_prod_fin_univ {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, SigmaFinite (ν j)] {g : Fin d → ℝ → ℝ} (hg : ∀ j, Integrable (g j) (ν j)) :
    Integrable (fun y : Fin d → ℝ ↦ ∏ j : Fin d, g j (y j)) (Measure.pi ν) :=
  Integrable.fintype_prod hg

private lemma prod_orthonormal_integral_eq_ite {d n : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, SigmaFinite (ν j)] (ψ : Fin n → ℝ → ℝ)
    (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (hOrth : ∀ j i₁ i₂, ∫ x : ℝ, ψ i₁ x * ψ i₂ x ∂(ν j) = if i₁ = i₂ then 1 else 0)
    (I₁ I₂ : Fin d → Fin n) :
    (∫ y : Fin d → ℝ,
      ((∏ j : Fin d, ψ (I₁ j) (y j)) * (∏ j : Fin d, ψ (I₂ j) (y j))) ∂Measure.pi ν) =
      if I₁ = I₂ then 1 else 0 := by
  have hint (j : Fin d) : Integrable (fun x ↦ ψ (I₁ j) x * ψ (I₂ j) x) (ν j) :=
    (hMem j (I₁ j)).integrable_mul (hMem j (I₂ j))
  have hprod :
      (fun y : Fin d → ℝ ↦ (∏ j : Fin d, ψ (I₁ j) (y j)) * (∏ j : Fin d, ψ (I₂ j) (y j))) =
      fun y : Fin d → ℝ ↦ ∏ j : Fin d, (ψ (I₁ j) (y j) * ψ (I₂ j) (y j)) := by
    ext y; rw [← Finset.prod_mul_distrib]
  rw [hprod, integral_prod_fin_univ ν (fun j x ↦ ψ (I₁ j) x * ψ (I₂ j) x)]
  simp_rw [hOrth]
  by_cases hI : I₁ = I₂
  · subst hI
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI]
    have hex : ∃ j : Fin d, I₁ j ≠ I₂ j := by
      by_contra h
      push Not at h
      exact hI (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)

private lemma prod_glueSubvec_apply {d n : ℕ} (T : Finset (Fin d)) (ψ : Fin n → ℝ → ℝ)
    (u : T → Fin n) (v : (Tᶜ : Finset (Fin d)) → Fin n) (y : Fin d → ℝ) :
    (∏ j : Fin d, ψ (glueSubvec T u v j) (y j)) =
      (∏ j : T, ψ (u j) (y j.1)) * (∏ j : (Tᶜ : Finset (Fin d)), ψ (v j) (y j.1)) := by
  rw [prod_fin_eq_prod_block_mul_compl T]
  congr 1
  · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    rw [glueSubvec_of_mem T u v hj]
  · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    rw [glueSubvec_of_not_mem T u v (Finset.mem_compl.mp hj)]

/-- `L^2(∏ ν_j)` inner product of a functional tensor `functionalTensorEval ψ C` with the product
of two continuous sketch functions `sketchFun T ψ S₁ μ` and `sketchFun Tᶜ ψ S₂ ξ` equals the
matrix entry `crossSketchMat T C S₁ S₂ μ ξ` whenever `{ψ_i}` is orthonormal in `L^2(ν_j)`. -/
theorem integral_functionalTensorEval_mul_sketchFun {d n rSketch₁ rSketch₂ : ℕ}
    (ν : Fin d → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ)
    (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (hOrth : ∀ j i₁ i₂, ∫ x : ℝ, ψ i₁ x * ψ i₂ x ∂(ν j) = if i₁ = i₂ then 1 else 0)
    (T : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ)
    (S₁ : Matrix (T → Fin n) (Fin rSketch₁) ℝ)
    (S₂ : Matrix ((Tᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (μ : Fin rSketch₁) (ξ : Fin rSketch₂) :
    (∫ y : Fin d → ℝ,
      functionalTensorEval ψ C y * sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y ∂Measure.pi ν) =
      crossSketchMat T C S₁ S₂ μ ξ := by
  have hfun :
      (fun y : Fin d → ℝ ↦
        functionalTensorEval ψ C y * sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y) =
      fun y : Fin d → ℝ ↦
        ∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
          (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
            ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))) := by
    ext y
    simp only [functionalTensorEval_def, tensorBasisProd_apply, sketchFun_def]
    calc
      (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
          (∑ u : T → Fin n, S₁ u μ * ∏ j : T, ψ (u j) (y j.1)) *
          (∑ v : (Tᶜ : Finset (Fin d)) → Fin n,
            S₂ v ξ * ∏ j : (Tᶜ : Finset (Fin d)), ψ (v j) (y j.1))
        = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
            ∑ u : T → Fin n, ∑ v : (Tᶜ : Finset (Fin d)) → Fin n,
              (S₁ u μ * S₂ v ξ) *
                ((∏ j : T, ψ (u j) (y j.1)) *
                  (∏ j : (Tᶜ : Finset (Fin d)), ψ (v j) (y j.1))) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
            ∑ I' : Fin d → Fin n,
              (S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) * (∏ j : Fin d, ψ (I' j) (y j)) := by
          congr 1
          rw [← (splitSubvecEquiv d (Fin n) T).symm.sum_comp]
          simp only [splitSubvecEquiv_symm_apply, subvec_glueSubvec, subvec_compl_glueSubvec,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [prod_glueSubvec_apply]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ ↦ by ring
  rw [hfun]
  have hint_term (I I' : Fin d → Fin n) :
      Integrable (fun y : Fin d → ℝ ↦
        (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
          ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j)))) (Measure.pi ν) := by
    have hprod :
        (fun y : Fin d → ℝ ↦ (∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))) =
        fun y : Fin d → ℝ ↦ ∏ j : Fin d, (ψ (I j) (y j) * ψ (I' j) (y j)) := by
      ext y; rw [← Finset.prod_mul_distrib]
    have heq :
        (fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
          ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j)))) =
        fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
          ∏ j : Fin d, (ψ (I j) (y j) * ψ (I' j) (y j)) := by
      ext y; rw [congrFun hprod y]
    rw [heq]
    exact (integrable_prod_fin_univ ν
      (fun j ↦ (hMem j (I j)).integrable_mul (hMem j (I' j)))).const_mul _
  rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun I' _ ↦ hint_term I I']
  calc
    (∑ I : Fin d → Fin n, ∫ y : Fin d → ℝ,
        (∑ I' : Fin d → Fin n, (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
          ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j)))) ∂Measure.pi ν)
      = ∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
          (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
            ∫ y : Fin d → ℝ,
              ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))) ∂Measure.pi ν := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [integral_finsetSum _ fun I' _ ↦ hint_term I I']
        refine Finset.sum_congr rfl fun I' _ ↦ ?_
        exact integral_const_mul _ _
    _ = ∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
          (if I = I' then C I * S₁ (subvec T I) μ * S₂ (subvec Tᶜ I) ξ else 0) := by
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun I' _ ↦ ?_
        rw [prod_orthonormal_integral_eq_ite ν ψ hMem hOrth I I']
        split_ifs with hI
        · subst hI; simp
        · simp
    _ = ∑ I : Fin d → Fin n, C I * S₁ (subvec T I) μ * S₂ (subvec Tᶜ I) ξ := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp
    _ = crossSketchMat T C S₁ S₂ μ ξ := (crossSketchMat_eq_sum T C S₁ S₂ μ ξ).symm

/-- Probability-density expectation bridge: when `p = functionalTensorEval ψ C` is nonnegative and
defines a probability measure `μ_p = (Measure.pi ν).withDensity (ENNReal.ofReal ∘ p)` for an
`L^2(ν_j)`-orthonormal basis `{ψ_i}`, then `𝔼_{Y ~ p}[s_T(Y) s_{Tᶜ}(Y)]` equals
`crossSketchMat T C S₁ S₂ μ ξ`. -/
theorem integral_withDensity_sketchFun {d n rSketch₁ rSketch₂ : ℕ}
    (ν : Fin d → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ)
    (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (hOrth : ∀ j i₁ i₂, ∫ x : ℝ, ψ i₁ x * ψ i₂ x ∂(ν j) = if i₁ = i₂ then 1 else 0)
    (T : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ functionalTensorEval ψ C y)
    (S₁ : Matrix (T → Fin n) (Fin rSketch₁) ℝ)
    (S₂ : Matrix ((Tᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (μ : Fin rSketch₁) (ξ : Fin rSketch₂) :
    (∫ y : Fin d → ℝ, sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y
      ∂((Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))) =
      crossSketchMat T C S₁ S₂ μ ξ := by
  have hmeas_psi (j : Fin d) (i : Fin n) : AEStronglyMeasurable (ψ i) (ν j) :=
    (hMem j i).aestronglyMeasurable
  have hmeas_prod (I : Fin d → Fin n) :
      AEStronglyMeasurable (fun y : Fin d → ℝ ↦ ∏ j : Fin d, ψ (I j) (y j)) (Measure.pi ν) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      (hmeas_psi j (I j)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (μ := ν) j)
  have hmeas_p : AEStronglyMeasurable (functionalTensorEval ψ C) (Measure.pi ν) := by
    change AEStronglyMeasurable
      (fun y : Fin d → ℝ ↦ ∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) (Measure.pi ν)
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun I _ ↦ (hmeas_prod I).const_mul _
  have hmeas_enn : AEMeasurable (fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))
      (Measure.pi ν) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas_p.aemeasurable
  have hf_ae : (fun y : Fin d → ℝ ↦
      (ENNReal.ofReal (functionalTensorEval ψ C y)).toReal •
        (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y)) =ᵐ[Measure.pi ν]
      fun y : Fin d → ℝ ↦
        functionalTensorEval ψ C y * (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y) :=
    ae_of_all _ fun y ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg y)]
  have hint_wd :
      (∫ y : Fin d → ℝ, sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y
        ∂((Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))) =
      ∫ y : Fin d → ℝ,
        (ENNReal.ofReal (functionalTensorEval ψ C y)).toReal •
          (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y) ∂Measure.pi ν :=
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_enn
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun y ↦ sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y)
  rw [hint_wd, integral_congr_ae hf_ae]
  have heq : (∫ y : Fin d → ℝ,
      functionalTensorEval ψ C y * (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y) ∂Measure.pi ν) =
      ∫ y : Fin d → ℝ,
        functionalTensorEval ψ C y * sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y ∂Measure.pi ν :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  exact heq.trans (integral_functionalTensorEval_mul_sketchFun ν ψ hMem hOrth T C S₁ S₂ μ ξ)

/-- Finite-sample empirical cross-sketch matrix `Ẑ_{T; Tᶜ}` from `N` samples `Y : ℕ → Fin d → ℝ`.
-/
noncomputable def empiricalCrossSketch {d n rSketch₁ rSketch₂ : ℕ} (T : Finset (Fin d))
    (ψ : Fin n → ℝ → ℝ) (S₁ : Matrix (T → Fin n) (Fin rSketch₁) ℝ)
    (S₂ : Matrix ((Tᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (Y : ℕ → Fin d → ℝ) (N : ℕ) : Matrix (Fin rSketch₁) (Fin rSketch₂) ℝ :=
  Matrix.of fun μ ξ ↦
    (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, sketchFun T ψ S₁ μ (Y i) * sketchFun Tᶜ ψ S₂ ξ (Y i)

/-- Finite-sample empirical internal right-hand side `B̂_q(μ, ν, ζ)` from `N` samples. -/
noncomputable def empiricalInternalRHS {L n rSketchA rSketchB rSketchF : ℕ}
    (ψ : Fin n → ℝ → ℝ) (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (Sa : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k) → Fin n)
      (Fin rSketchA) ℝ)
    (Sb : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k) → Fin n)
      (Fin rSketchB) ℝ)
    (Sf : Matrix
      (((dyadicBlock L (l.1 + 1) (by omega) k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (Y : ℕ → Fin (2 ^ L) → ℝ) (N : ℕ)
    (μ : Fin rSketchA) (ν : Fin rSketchB) (ζ : Fin rSketchF) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
    sketchFun (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k)) ψ Sa μ (Y i) *
    sketchFun (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k)) ψ Sb ν (Y i) *
    sketchFun (dyadicBlock L (l.1 + 1) (by omega) k)ᶜ ψ Sf ζ (Y i)

/-- Finite-sample empirical root right-hand side `B̂_root(μ, ν)` from `N` samples. -/
noncomputable def empiricalRootRHS {L n rSketch₀ rSketch₁ : ℕ} (hL : 0 < L)
    (ψ : Fin n → ℝ → ℝ)
    (S₀ : Matrix (dyadicBlock L 1 hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 hL 1 → Fin n) (Fin rSketch₁) ℝ)
    (Y : ℕ → Fin (2 ^ L) → ℝ) (N : ℕ) : Matrix (Fin rSketch₀) (Fin rSketch₁) ℝ :=
  Matrix.of fun μ ν ↦
    (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      sketchFun (dyadicBlock L 1 hL 0) ψ S₀ μ (Y i) *
      sketchFun (dyadicBlock L 1 hL 1) ψ S₁ ν (Y i)

/-- Finite-sample empirical leaf right-hand side `B̂_leaf(j, ζ)` from `N` samples. -/
noncomputable def empiricalLeafRHS {L n rSketchF : ℕ} (hL : 0 < L)
    (ψ : Fin n → ℝ → ℝ) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (Y : ℕ → Fin (2 ^ L) → ℝ) (N : ℕ) : Matrix (Fin n) (Fin rSketchF) ℝ :=
  let S_k := dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
    (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k)
  Matrix.of fun j ζ ↦
    (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ψ j (Y i k) * sketchFun S_kᶜ ψ Sf ζ (Y i)

/-- Finite-sample unbiasedness of `empiricalCrossSketch` under identically distributed draws from
the target functional tensor density `p = functionalTensorEval ψ C`. -/
theorem integral_empiricalCrossSketch {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {d n rSketch₁ rSketch₂ : ℕ}
    (ν : Fin d → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ)
    (hψ_meas : ∀ i, Measurable (ψ i))
    (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (hOrth : ∀ j i₁ i₂, ∫ x : ℝ, ψ i₁ x * ψ i₂ x ∂(ν j) = if i₁ = i₂ then 1 else 0)
    (T : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ functionalTensorEval ψ C y)
    (S₁ : Matrix (T → Fin n) (Fin rSketch₁) ℝ)
    (S₂ : Matrix ((Tᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, Measure.map (Y i) P =
      (Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))
    {N : ℕ} (hN : 0 < N) (μ : Fin rSketch₁) (ξ : Fin rSketch₂) :
    (∫ ω, empiricalCrossSketch T ψ S₁ S₂ (fun i ↦ Y i ω) N μ ξ ∂P) =
      crossSketchMat T C S₁ S₂ μ ξ := by
  let μ_p := (Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y)
  let g : (Fin d → ℝ) → ℝ := fun y ↦ sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y
  have hg_meas : Measurable g := by
    have hs1 : Measurable fun y : Fin d → ℝ ↦ sketchFun T ψ S₁ μ y := by
      simp only [sketchFun_def]
      refine Finset.measurable_sum Finset.univ fun u _ ↦ Measurable.const_mul ?_ _
      exact Finset.measurable_prod Finset.univ fun j _ ↦
        (hψ_meas (u j)).comp (measurable_pi_apply j.1)
    have hs2 : Measurable fun y : Fin d → ℝ ↦ sketchFun Tᶜ ψ S₂ ξ y := by
      simp only [sketchFun_def]
      refine Finset.measurable_sum Finset.univ fun v _ ↦ Measurable.const_mul ?_ _
      exact Finset.measurable_prod Finset.univ fun j _ ↦
        (hψ_meas (v j)).comp (measurable_pi_apply j.1)
    exact hs1.mul hs2
  have hp_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))
      (Measure.pi ν) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    change AEMeasurable
      (fun y : Fin d → ℝ ↦ ∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) (Measure.pi ν)
    refine Measurable.aemeasurable ?_
    refine Finset.measurable_sum Finset.univ fun I _ ↦ Measurable.const_mul ?_ _
    exact Finset.measurable_prod Finset.univ fun j _ ↦ (hψ_meas (I j)).comp (measurable_pi_apply j)
  have hg_int_μp : Integrable g μ_p := by
    rw [integrable_withDensity_iff_integrable_smul₀' hp_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_int : Integrable (fun y : Fin d → ℝ ↦
        functionalTensorEval ψ C y * (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y))
        (Measure.pi ν) := by
      have hsum_int :
          Integrable (fun y : Fin d → ℝ ↦
            ∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
              (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
                ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))))
            (Measure.pi ν) := by
        refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun I' _ ↦ ?_
        have hsub :
            (fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
              ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j)))) =
            fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
              ∏ j : Fin d, (ψ (I j) (y j) * ψ (I' j) (y j)) := by
          ext y; rw [← Finset.prod_mul_distrib]
        rw [hsub]
        exact (integrable_prod_fin_univ ν
          (fun j ↦ (hMem j (I j)).integrable_mul (hMem j (I' j)))).const_mul _
      refine hsum_int.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      simp only [functionalTensorEval_def, tensorBasisProd_apply, sketchFun_def]
      calc
        (∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
            (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
              ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))))
          = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
              ∑ I' : Fin d → Fin n,
                (S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) * (∏ j : Fin d, ψ (I' j) (y j)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun I' _ ↦ by ring
        _ = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
              ((∑ u : T → Fin n, S₁ u μ * ∏ j : T, ψ (u j) (y j.1)) *
                (∑ v : (Tᶜ : Finset (Fin d)) → Fin n,
                  S₂ v ξ * ∏ j : (Tᶜ : Finset (Fin d)), ψ (v j) (y j.1))) := by
            congr 1
            rw [← (splitSubvecEquiv d (Fin n) T).symm.sum_comp]
            simp only [splitSubvecEquiv_symm_apply, subvec_glueSubvec, subvec_compl_glueSubvec,
              Fintype.sum_prod_type]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [prod_glueSubvec_apply]; ring
    exact hprod_int.congr (ae_of_all _ fun y ↦ by
      simp [g, smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg y)])
  have hterm_int (i : ℕ) : Integrable (fun ω ↦ g (Y i ω)) P := by
    have hsm : Integrable g (Measure.map (Y i) P) := by rwa [hY_law i]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable (hY_meas i).aemeasurable).mp hsm
  have hterm_eq (i : ℕ) : (∫ ω, g (Y i ω) ∂P) = crossSketchMat T C S₁ S₂ μ ξ := by
    calc (∫ ω, g (Y i ω) ∂P) = ∫ y, g y ∂(Measure.map (Y i) P) :=
          (integral_map (hY_meas i).aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂μ_p := by rw [hY_law i]
      _ = crossSketchMat T C S₁ S₂ μ ξ :=
          integral_withDensity_sketchFun ν ψ hMem hOrth T C hp_nonneg S₁ S₂ μ ξ
  simp only [empiricalCrossSketch, Matrix.of_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Strong law of large numbers consistency of the empirical cross-sketch matrix: for i.i.d. draws
`Y : ℕ → Ω → Fin d → ℝ` from `p = functionalTensorEval ψ C`, `empiricalCrossSketch` converges
almost surely to `crossSketchMat T C S₁ S₂`. -/
theorem ae_tendsto_empiricalCrossSketch {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {d n rSketch₁ rSketch₂ : ℕ}
    (ν : Fin d → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ)
    (hψ_meas : ∀ i, Measurable (ψ i))
    (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (hOrth : ∀ j i₁ i₂, ∫ x : ℝ, ψ i₁ x * ψ i₂ x ∂(ν j) = if i₁ = i₂ then 1 else 0)
    (T : Finset (Fin d)) (C : (Fin d → Fin n) → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ functionalTensorEval ψ C y)
    (S₁ : Matrix (T → Fin n) (Fin rSketch₁) ℝ)
    (S₂ : Matrix ((Tᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y))
    (hY_law : ∀ i, Measure.map (Y i) P =
      (Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ empiricalCrossSketch T ψ S₁ S₂ (fun i ↦ Y i ω) N)
      atTop (𝓝 (crossSketchMat T C S₁ S₂)) := by
  let μ_p := (Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y)
  have hEntry : ∀ (μ : Fin rSketch₁) (ξ : Fin rSketch₂),
      ∀ᵐ ω ∂P, Tendsto
        (fun N ↦ empiricalCrossSketch T ψ S₁ S₂ (fun i ↦ Y i ω) N μ ξ)
        atTop (𝓝 (crossSketchMat T C S₁ S₂ μ ξ)) := by
    intro μ ξ
    let g : (Fin d → ℝ) → ℝ := fun y ↦ sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y
    have hg_meas : Measurable g := by
      have hs1 : Measurable fun y : Fin d → ℝ ↦ sketchFun T ψ S₁ μ y := by
        simp only [sketchFun_def]
        refine Finset.measurable_sum Finset.univ fun u _ ↦ Measurable.const_mul ?_ _
        exact Finset.measurable_prod Finset.univ fun j _ ↦
          (hψ_meas (u j)).comp (measurable_pi_apply j.1)
      have hs2 : Measurable fun y : Fin d → ℝ ↦ sketchFun Tᶜ ψ S₂ ξ y := by
        simp only [sketchFun_def]
        refine Finset.measurable_sum Finset.univ fun v _ ↦ Measurable.const_mul ?_ _
        exact Finset.measurable_prod Finset.univ fun j _ ↦
          (hψ_meas (v j)).comp (measurable_pi_apply j.1)
      exact hs1.mul hs2
    let X : ℕ → Ω → ℝ := fun i ω ↦ g (Y i ω)
    have hp_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (functionalTensorEval ψ C y))
        (Measure.pi ν) := by
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      change AEMeasurable
        (fun y : Fin d → ℝ ↦ ∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) (Measure.pi ν)
      refine Measurable.aemeasurable ?_
      refine Finset.measurable_sum Finset.univ fun I _ ↦ Measurable.const_mul ?_ _
      exact Finset.measurable_prod Finset.univ fun j _ ↦
        (hψ_meas (I j)).comp (measurable_pi_apply j)
    have hX_int : Integrable (X 0) P := by
      have hg_int_μp : Integrable g μ_p := by
        rw [integrable_withDensity_iff_integrable_smul₀' hp_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hprod_int : Integrable (fun y : Fin d → ℝ ↦
            functionalTensorEval ψ C y * (sketchFun T ψ S₁ μ y * sketchFun Tᶜ ψ S₂ ξ y))
            (Measure.pi ν) := by
          have hsum_int :
              Integrable (fun y : Fin d → ℝ ↦
                ∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
                  (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
                    ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))))
                (Measure.pi ν) := by
            refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun I' _ ↦ ?_
            have hsub :
                (fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
                  ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j)))) =
                fun y : Fin d → ℝ ↦ (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
                  ∏ j : Fin d, (ψ (I j) (y j) * ψ (I' j) (y j)) := by
              ext y; rw [← Finset.prod_mul_distrib]
            rw [hsub]
            exact (integrable_prod_fin_univ ν
              (fun j ↦ (hMem j (I j)).integrable_mul (hMem j (I' j)))).const_mul _
          refine hsum_int.congr (ae_of_all _ fun y ↦ ?_)
          dsimp only
          simp only [functionalTensorEval_def, tensorBasisProd_apply, sketchFun_def]
          calc
            (∑ I : Fin d → Fin n, ∑ I' : Fin d → Fin n,
                (C I * S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) *
                  ((∏ j : Fin d, ψ (I j) (y j)) * (∏ j : Fin d, ψ (I' j) (y j))))
              = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
                  ∑ I' : Fin d → Fin n,
                    (S₁ (subvec T I') μ * S₂ (subvec Tᶜ I') ξ) * (∏ j : Fin d, ψ (I' j) (y j)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun I _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun I' _ ↦ by ring
            _ = (∑ I : Fin d → Fin n, C I * ∏ j : Fin d, ψ (I j) (y j)) *
                  ((∑ u : T → Fin n, S₁ u μ * ∏ j : T, ψ (u j) (y j.1)) *
                    (∑ v : (Tᶜ : Finset (Fin d)) → Fin n,
                      S₂ v ξ * ∏ j : (Tᶜ : Finset (Fin d)), ψ (v j) (y j.1))) := by
                congr 1
                rw [← (splitSubvecEquiv d (Fin n) T).symm.sum_comp]
                simp only [splitSubvecEquiv_symm_apply, subvec_glueSubvec, subvec_compl_glueSubvec,
                  Fintype.sum_prod_type]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [prod_glueSubvec_apply]; ring
        exact hprod_int.congr (ae_of_all _ fun y ↦ by
          simp [g, smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg y)])
      have hsm : Integrable g (Measure.map (Y 0) P) := by rwa [hY_law 0]
      exact (integrable_map_measure hg_meas.aestronglyMeasurable (hY_meas 0).aemeasurable).mp hsm
    have hX_indep : Pairwise ((· ⟂ᵢ[P] ·) on X) :=
      fun i j hij ↦ (hY_indep hij).comp hg_meas hg_meas
    have hX_ident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
      { aemeasurable_fst := (hg_meas.comp (hY_meas i)).aemeasurable
        aemeasurable_snd := (hg_meas.comp (hY_meas 0)).aemeasurable
        map_eq := by
          change Measure.map (g ∘ Y i) P = Measure.map (g ∘ Y 0) P
          rw [← Measure.map_map hg_meas (hY_meas i), ← Measure.map_map hg_meas (hY_meas 0),
            hY_law i, hY_law 0] }
    have hSLLN := strong_law_ae X hX_int hX_indep hX_ident
    have hmean : P[X 0] = crossSketchMat T C S₁ S₂ μ ξ := by
      calc (∫ ω, g (Y 0 ω) ∂P) = ∫ y, g y ∂(Measure.map (Y 0) P) :=
            (integral_map (hY_meas 0).aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = ∫ y, g y ∂μ_p := by rw [hY_law 0]
        _ = crossSketchMat T C S₁ S₂ μ ξ :=
            integral_withDensity_sketchFun ν ψ hMem hOrth T C hp_nonneg S₁ S₂ μ ξ
    rw [hmean] at hSLLN
    filter_upwards [hSLLN] with ω hω
    simpa only [empiricalCrossSketch, Matrix.of_apply, smul_eq_mul] using hω
  have hEntry' : ∀ᵐ ω ∂P, ∀ (p : Fin rSketch₁ × Fin rSketch₂),
      Tendsto (fun N ↦ empiricalCrossSketch T ψ S₁ S₂ (fun i ↦ Y i ω) N p.1 p.2)
        atTop (𝓝 (crossSketchMat T C S₁ S₂ p.1 p.2)) :=
    ae_all_iff.mpr fun p ↦ hEntry p.1 p.2
  filter_upwards [hEntry'] with ω hω
  exact tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun ξ ↦ hω (μ, ξ)

end ContinuousSketching

section PseudoinverseContinuity

private lemma det_transpose_mul_pos_of_injective {m q : Type*} [Fintype m] [Fintype q]
    [DecidableEq q] {A : Matrix m q ℝ} (hA : Function.Injective A.mulVec) :
    0 < (Aᵀ * A).det := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hinj_gram : Function.Injective (Aᵀ * A).mulVec := by
    have hunit : IsUnit (Aᵀ * A) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit
  exact (hpsd.posDef_iff_mulVec_injective.mpr hinj_gram).det_pos

/-- **Local Normal-Equation Formula for Pseudoinverse**: in an open neighborhood of any full-column
rank matrix `A : Matrix m q ℝ`, `Bᵀ * B` stays invertible and `B.pinv = (Bᵀ * B)⁻¹ * Bᵀ`. -/
theorem eventuallyEq_pinv_normalInv {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]
    {A : Matrix m q ℝ} (hA : Function.Injective A.mulVec) :
    ∀ᶠ B in 𝓝 A, B.pinv = (Bᵀ * B)⁻¹ * Bᵀ := by
  have hcont : Continuous fun B : Matrix m q ℝ ↦ (Bᵀ * B).det :=
    ((continuous_id.matrix_transpose).matrix_mul continuous_id).matrix_det
  have hdet_pos : 0 < (Aᵀ * A).det := det_transpose_mul_pos_of_injective hA
  have hopen : ∀ᶠ B in 𝓝 A, 0 < (Bᵀ * B).det :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hdet_pos)
  filter_upwards [hopen] with B hB
  have hunit_det : IsUnit (Bᵀ * B).det := hB.ne'.isUnit
  have hmul : ((Bᵀ * B)⁻¹ * Bᵀ) * B = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit_det]
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy
    have hmul' := congrArg (((Bᵀ * B)⁻¹ * Bᵀ).mulVec) hxy
    simpa [Matrix.mulVec_mulVec, hmul] using hmul'
  rw [Matrix.pinv_eq_of_mulVec_injective hB_inj]
  rfl

/-- **Continuity of the Moore–Penrose Pseudoinverse at Full-Column-Rank Matrices**:
`Matrix.pinv` is continuous at every `A : Matrix m q ℝ` with injective `A.mulVec`. -/
theorem continuousAt_pinv_of_injective {m q : Type*} [Fintype m] [Fintype q]
    {A : Matrix m q ℝ} (hA : Function.Injective A.mulVec) :
    ContinuousAt (Matrix.pinv : Matrix m q ℝ → Matrix q m ℝ) A := by
  classical
  have hev : (fun B : Matrix m q ℝ ↦ B.pinv) =ᶠ[𝓝 A] fun B : Matrix m q ℝ ↦ (Bᵀ * B)⁻¹ * Bᵀ :=
    eventuallyEq_pinv_normalInv hA
  have hcont_normal : ContinuousAt (fun B : Matrix m q ℝ ↦ (Bᵀ * B)⁻¹ * Bᵀ) A := by
    have hprod : Continuous fun B : Matrix m q ℝ ↦ Bᵀ * B :=
      (continuous_id.matrix_transpose).matrix_mul continuous_id
    have hdet : 0 < (Aᵀ * A).det := det_transpose_mul_pos_of_injective hA
    have hring : ContinuousAt Ring.inverse (Aᵀ * A).det := by
      have hc : ContinuousAt Inv.inv (Aᵀ * A).det := continuousAt_inv₀ hdet.ne'
      exact hc.congr (Eventually.of_forall fun x ↦ (Ring.inverse_eq_inv x).symm)
    have hinv : ContinuousAt (fun B : Matrix m q ℝ ↦ (Bᵀ * B)⁻¹) A :=
      (continuousAt_matrix_inv (Aᵀ * A) hring).comp (f := fun B : Matrix m q ℝ ↦ Bᵀ * B)
        (hprod.continuousAt (x := A))
    have hmul_cont : Continuous (fun p : Matrix q q ℝ × Matrix q m ℝ ↦ p.1 * p.2) :=
      continuous_fst.matrix_mul continuous_snd
    exact hmul_cont.continuousAt.comp
      (f := fun B : Matrix m q ℝ ↦ ((Bᵀ * B)⁻¹, Bᵀ))
      (hinv.prodMk (continuous_id.matrix_transpose.continuousAt (x := A)))
  exact hcont_normal.congr hev.symm

/-- **Continuity of `solveSketchedHTN` Under Perturbations**: if `(Ubond, Vbond)` are
full-column-rank (`Ubond l k` has injective `mulVec`, `(Vbond l k)ᵀ` has injective `mulVec`),
then as perturbed factors `(Uhat i, Vhat i)` and perturbed right-hand sides
`(BleafHat i, BintHat i, BrootHat i)` converge to `(Ubond, Vbond, Bleaf, Bint, Broot)`, every
reconstructed core and evaluated density `evalFHT ψ` converges to the exact recovery. -/
theorem tendsto_evalFHT_solveSketchedHTN {L n : ℕ} (hL : 0 < L)
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    {ι : Type*} {F : Filter ι}
    (ψ : Fin n → ℝ → ℝ)
    (Uhat : ι → (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vhat : ι → (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (BleafHat : ι → (k : Fin (2 ^ L)) →
      Matrix (Fin n)
        (Fin (rSketchEnv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel hL]) k))) ℝ)
    (BintHat : ι → (l : Fin (L - 1)) → (k : Fin (2 ^ (l.1 + 1))) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (leftChild k)) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (rightChild k)) →
      Fin (rSketchEnv ⟨l.1, by omega⟩ k) → ℝ)
    (BrootHat : ι → Matrix (Fin (rSketchSub ⟨0, hL⟩ 0)) (Fin (rSketchSub ⟨0, hL⟩ 1)) ℝ)
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (Bleaf : (k : Fin (2 ^ L)) →
      Matrix (Fin n)
        (Fin (rSketchEnv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel hL]) k))) ℝ)
    (Bint : (l : Fin (L - 1)) → (k : Fin (2 ^ (l.1 + 1))) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (leftChild k)) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (rightChild k)) →
      Fin (rSketchEnv ⟨l.1, by omega⟩ k) → ℝ)
    (Broot : Matrix (Fin (rSketchSub ⟨0, hL⟩ 0)) (Fin (rSketchSub ⟨0, hL⟩ 1)) ℝ)
    (hUinj : ∀ l k, Function.Injective (Ubond l k).mulVec)
    (hVinj : ∀ l k, Function.Injective (Vbond l k)ᵀ.mulVec)
    (hU_tend : ∀ l k, Tendsto (fun t ↦ Uhat t l k) F (𝓝 (Ubond l k)))
    (hV_tend : ∀ l k, Tendsto (fun t ↦ Vhat t l k) F (𝓝 (Vbond l k)))
    (hLeaf_tend : ∀ k, Tendsto (fun t ↦ BleafHat t k) F (𝓝 (Bleaf k)))
    (hInt_tend : ∀ l k μ ν ζ, Tendsto (fun t ↦ BintHat t l k μ ν ζ) F (𝓝 (Bint l k μ ν ζ)))
    (hRoot_tend : Tendsto BrootHat F (𝓝 Broot)) (y : Fin (2 ^ L) → ℝ) :
    Tendsto (fun t ↦ (solveSketchedHTN hL (Uhat t) (Vhat t) (BleafHat t)
        (BintHat t) (BrootHat t)).evalFHT ψ y)
      F (𝓝 ((solveSketchedHTN hL Ubond Vbond Bleaf Bint Broot).evalFHT ψ y)) := by
  have hUpinv_tend (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      Tendsto (fun t ↦ (Uhat t l k).pinv) F (𝓝 (Ubond l k).pinv) :=
    (continuousAt_pinv_of_injective (hUinj l k)).tendsto.comp (hU_tend l k)
  have hVtpinv_tend (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      Tendsto (fun t ↦ (Vhat t l k)ᵀ.pinv) F (𝓝 (Vbond l k)ᵀ.pinv) :=
    (continuousAt_pinv_of_injective (hVinj l k)).tendsto.comp
      ((continuous_id.matrix_transpose).continuousAt.tendsto.comp (hV_tend l k))
  have hVpinv_tend (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      Tendsto (fun t ↦ (Vhat t l k).pinv) F (𝓝 (Vbond l k).pinv) := by
    have htr := hVtpinv_tend l k
    have hc := (continuous_id.matrix_transpose).continuousAt.tendsto.comp htr
    have hrew : ∀ (A : Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ),
        (Aᵀ.pinv)ᵀ = A.pinv := fun A ↦ by
      have hp : Aᵀ.pinv = A.pinvᵀ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A
      rw [hp, Matrix.transpose_transpose]
    simpa only [Function.comp_def, id_eq, hrew] using hc
  let Hhat : ι → HierarchicalTensorNetwork L n r := fun t ↦
    solveSketchedHTN hL (Uhat t) (Vhat t) (BleafHat t) (BintHat t) (BrootHat t)
  let H : HierarchicalTensorNetwork L n r :=
    solveSketchedHTN hL Ubond Vbond Bleaf Bint Broot
  have hSubtree :
      ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
        ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n) (θ : Fin (r l k)),
          Tendsto (fun t ↦ (Hhat t).subtreeVec l k I θ) F (𝓝 (H.subtreeVec l k I θ)) := by
    intro m
    induction m with
    | zero =>
      intro l hm k I θ
      have hl_eq : l = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
        Fin.ext (by have := l.2; dsimp; omega)
      subst hl_eq
      let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
      have hl1 : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel hL
      let k' : Fin (2 ^ L) := finCongr (congrArg (2 ^ ·) hl1) k
      have hk_eq : k = finCongr (congrArg (2 ^ ·) hl1).symm k' := by ext; simp [k']
      let eR : Fin (r l_leaf k) ≃ Fin (leafRank hL r k') :=
        finCongr (rank_congr r rfl (by simp [k']))
      let k'' : Fin (2 ^ (l_leaf.1 + 1)) := finCongr (by rw [Nat.sub_add_cancel hL]) k'
      have hhat_eq (t : ι) : (Hhat t).subtreeVec l_leaf k I θ =
          (BleafHat t k' * (Vhat t l_leaf k'').pinv) (I k') (eR θ) := by
        have h1 : (Hhat t).subtreeVec l_leaf k I θ =
            (Hhat t).subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k') I (eR θ) := by
          cases hk_eq; rfl
        rw [h1, (Hhat t).subtreeVec_leaf k' I (eR θ)]
        rfl
      have hlim_eq : H.subtreeVec l_leaf k I θ =
          (Bleaf k' * (Vbond l_leaf k'').pinv) (I k') (eR θ) := by
        have h1 : H.subtreeVec l_leaf k I θ =
            H.subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k') I (eR θ) := by
          cases hk_eq; rfl
        rw [h1, H.subtreeVec_leaf k' I (eR θ)]
        rfl
      rw [show (fun t ↦ (Hhat t).subtreeVec l_leaf k I θ) =
          fun t ↦ (BleafHat t k' * (Vhat t l_leaf k'').pinv) (I k') (eR θ) from
          funext hhat_eq, hlim_eq]
      have hmul :
          Tendsto (fun t ↦ BleafHat t k' * (Vhat t l_leaf k'').pinv) F
            (𝓝 (Bleaf k' * (Vbond l_leaf k'').pinv)) :=
        (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
          ((hLeaf_tend k').prodMk_nhds (hVpinv_tend l_leaf k''))
      exact (continuous_apply_apply (I k') (eR θ)).continuousAt.tendsto.comp hmul
    | succ m ih =>
      intro l hm k I θ
      have hlt : l.1 + 1 < L := by have := l.2; omega
      let l' : Fin L := ⟨l.1 + 1, hlt⟩
      let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
      have hhat_eq (t : ι) : (Hhat t).subtreeVec l k I θ =
          ∑ α : Fin (r l' (leftChild k)),
          ∑ β : Fin (r l' (rightChild k)),
            (Hhat t).subtreeVec l' (leftChild k) I α *
            (Hhat t).subtreeVec l' (rightChild k) I β *
            (Hhat t).internalCore l_int k α β θ :=
        (Hhat t).subtreeVec_step hlt k I θ
      have hlim_eq : H.subtreeVec l k I θ =
          ∑ α : Fin (r l' (leftChild k)),
          ∑ β : Fin (r l' (rightChild k)),
            H.subtreeVec l' (leftChild k) I α *
            H.subtreeVec l' (rightChild k) I β *
            H.internalCore l_int k α β θ :=
        H.subtreeVec_step hlt k I θ
      simp_rw [hhat_eq, hlim_eq]
      refine tendsto_finsetSum _ fun α _ ↦ tendsto_finsetSum _ fun β _ ↦ ?_
      have hL_tend := ih l' (by dsimp [l']; omega) (leftChild k) I α
      have hR_tend := ih l' (by dsimp [l']; omega) (rightChild k) I β
      have hC_tend : Tendsto (fun t ↦ (Hhat t).internalCore l_int k α β θ) F
          (𝓝 (H.internalCore l_int k α β θ)) := by
        have hce_hat (t : ι) : (Hhat t).internalCore l_int k α β θ =
            ∑ μ, ∑ ν, ∑ ζ,
              (Uhat t l' (leftChild k)).pinv α μ *
              (Uhat t l' (rightChild k)).pinv β ν *
              ((Vhat t l k)ᵀ).pinv θ ζ * BintHat t l_int k μ ν ζ :=
          rfl
        have hce_lim : H.internalCore l_int k α β θ =
            ∑ μ, ∑ ν, ∑ ζ,
              (Ubond l' (leftChild k)).pinv α μ *
              (Ubond l' (rightChild k)).pinv β ν *
              ((Vbond l k)ᵀ).pinv θ ζ * Bint l_int k μ ν ζ :=
          rfl
        rw [show (fun t ↦ (Hhat t).internalCore l_int k α β θ) =
            fun t ↦ ∑ μ, ∑ ν, ∑ ζ,
              (Uhat t l' (leftChild k)).pinv α μ *
              (Uhat t l' (rightChild k)).pinv β ν *
              ((Vhat t l k)ᵀ).pinv θ ζ * BintHat t l_int k μ ν ζ from funext hce_hat, hce_lim]
        refine tendsto_finsetSum _ fun μ _ ↦ tendsto_finsetSum _ fun ν _ ↦
          tendsto_finsetSum _ fun ζ _ ↦ ?_
        have h1 : Tendsto (fun t ↦ (Uhat t l' (leftChild k)).pinv α μ) F
            (𝓝 ((Ubond l' (leftChild k)).pinv α μ)) :=
          (continuous_apply_apply α μ).continuousAt.tendsto.comp (hUpinv_tend l' (leftChild k))
        have h2 : Tendsto (fun t ↦ (Uhat t l' (rightChild k)).pinv β ν) F
            (𝓝 ((Ubond l' (rightChild k)).pinv β ν)) :=
          (continuous_apply_apply β ν).continuousAt.tendsto.comp (hUpinv_tend l' (rightChild k))
        have h3 : Tendsto (fun t ↦ ((Vhat t l k)ᵀ).pinv θ ζ) F
            (𝓝 (((Vbond l k)ᵀ).pinv θ ζ)) :=
          (continuous_apply_apply θ ζ).continuousAt.tendsto.comp (hVtpinv_tend l k)
        exact ((h1.mul h2).mul h3).mul (hInt_tend l_int k μ ν ζ)
      exact (hL_tend.mul hR_tend).mul hC_tend
  have hCoeff (I : Fin (2 ^ L) → Fin n) :
      Tendsto (fun t ↦ (Hhat t).contractTensor I) F (𝓝 (H.contractTensor I)) := by
    have hhat_eq (t : ι) : (Hhat t).contractTensor I =
        ∑ α : Fin (r ⟨0, hL⟩ 0), ∑ β : Fin (r ⟨0, hL⟩ 1),
          (Hhat t).subtreeVec ⟨0, hL⟩ 0 I α * (Hhat t).subtreeVec ⟨0, hL⟩ 1 I β *
            ((Uhat t ⟨0, hL⟩ 0).pinv * BrootHat t * ((Uhat t ⟨0, hL⟩ 1).pinv)ᵀ) α β :=
      (Hhat t).contractTensor_def I
    have hlim_eq : H.contractTensor I =
        ∑ α : Fin (r ⟨0, hL⟩ 0), ∑ β : Fin (r ⟨0, hL⟩ 1),
          H.subtreeVec ⟨0, hL⟩ 0 I α * H.subtreeVec ⟨0, hL⟩ 1 I β *
            ((Ubond ⟨0, hL⟩ 0).pinv * Broot * ((Ubond ⟨0, hL⟩ 1).pinv)ᵀ) α β :=
      H.contractTensor_def I
    simp_rw [hhat_eq, hlim_eq]
    refine tendsto_finsetSum _ fun α _ ↦ tendsto_finsetSum _ fun β _ ↦ ?_
    have h0 := hSubtree (L - 1) ⟨0, hL⟩ rfl 0 I α
    have h1 := hSubtree (L - 1) ⟨0, hL⟩ rfl 1 I β
    have hRoot_mat :
        Tendsto (fun t ↦ (Uhat t ⟨0, hL⟩ 0).pinv * BrootHat t * ((Uhat t ⟨0, hL⟩ 1).pinv)ᵀ) F
          (𝓝 ((Ubond ⟨0, hL⟩ 0).pinv * Broot * ((Ubond ⟨0, hL⟩ 1).pinv)ᵀ)) := by
      have h1m : Tendsto (fun t ↦ (Uhat t ⟨0, hL⟩ 0).pinv * BrootHat t) F
          (𝓝 ((Ubond ⟨0, hL⟩ 0).pinv * Broot)) :=
        (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
          ((hUpinv_tend ⟨0, hL⟩ 0).prodMk_nhds hRoot_tend)
      have h2m : Tendsto (fun t ↦ ((Uhat t ⟨0, hL⟩ 1).pinv)ᵀ) F
          (𝓝 ((Ubond ⟨0, hL⟩ 1).pinv)ᵀ) :=
        (continuous_id.matrix_transpose).continuousAt.tendsto.comp (hUpinv_tend ⟨0, hL⟩ 1)
      exact (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
        (h1m.prodMk_nhds h2m)
    have hRoot_entry := (continuous_apply_apply α β).continuousAt.tendsto.comp hRoot_mat
    exact (h0.mul h1).mul hRoot_entry
  have heval_eq (t : ι) : (Hhat t).evalFHT ψ y =
      ∑ I : Fin (2 ^ L) → Fin n, (Hhat t).contractTensor I * ∏ j : Fin (2 ^ L), ψ (I j) (y j) :=
    (Hhat t).evalFHT_def ψ y
  have heval_lim : H.evalFHT ψ y =
      ∑ I : Fin (2 ^ L) → Fin n, H.contractTensor I * ∏ j : Fin (2 ^ L), ψ (I j) (y j) :=
    H.evalFHT_def ψ y
  change Tendsto (fun t ↦ (Hhat t).evalFHT ψ y) F (𝓝 (H.evalFHT ψ y))
  simp_rw [heval_eq, heval_lim]
  exact tendsto_finsetSum _ fun I _ ↦ (hCoeff I).mul tendsto_const_nhds

end PseudoinverseContinuity

section ObservableContraction

/-- Bottom-up subtree overlap matrices `O_{l, k} ∈ ℝ^{r_{l,k} × r_{l,k}}` for two hierarchical
tensor networks `htn₁, htn₂` with shared bond profile `r` and per-leaf overlap matrices
`leafM k : Matrix (Fin n) (Fin n) ℝ` (Figure 4 of Tang–Ying 2023).
* At leaves (`l = L - 1`): `O_{l, k} = (leafCore₁ k)ᵀ * leafM k * (leafCore₂ k)`.
* At internal nodes (`l < L - 1`):
  `O_{l, k}(θ₁, θ₂) = ∑_{α₁, α₂, β₁, β₂}
    O_{l+1, 2k}(α₁, α₂) · O_{l+1, 2k+1}(β₁, β₂) · G₁(α₁, β₁, θ₁) · G₂(α₂, β₂, θ₂)`. -/
noncomputable def subtreeOverlapMatAux {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) (leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ) :
    (m : ℕ) → (l : Fin L) → L - 1 - l.1 = m → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (r l k)) ℝ
  | 0, l, hm, k =>
    have hl1 : l.1 + 1 = L := by have := l.2; have := htn₁.hL; omega
    let k' : Fin (2 ^ L) := finCongr (congrArg (2 ^ ·) hl1) k
    let eR : Fin (r l k) ≃ Fin (leafRank htn₁.hL r k') :=
      finCongr (rank_congr r (Fin.ext (by have := l.2; have := htn₁.hL; dsimp; omega))
        (by simp [k']))
    Matrix.of fun θ₁ θ₂ ↦
      ((Matrix.of (htn₁.leafCore k'))ᵀ * leafM k' * Matrix.of (htn₂.leafCore k')) (eR θ₁) (eR θ₂)
  | m + 1, l, hm, k =>
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
    let oL := subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega) (leftChild k)
    let oR := subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega) (rightChild k)
    Matrix.of fun θ₁ θ₂ ↦
      ∑ α₁ : Fin (r l' (leftChild k)),
      ∑ α₂ : Fin (r l' (leftChild k)),
      ∑ β₁ : Fin (r l' (rightChild k)),
      ∑ β₂ : Fin (r l' (rightChild k)),
        oL α₁ α₂ * oR β₁ β₂ *
          htn₁.internalCore l_int k α₁ β₁ θ₁ * htn₂.internalCore l_int k α₂ β₂ θ₂

/-- Subtree overlap matrix `O_{l, k}` at bond `(l, k)` for two HTNs `(htn₁, htn₂)` with leaf
overlap matrices `leafM`. -/
noncomputable def subtreeOverlapMat {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) (leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ)
    (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) : Matrix (Fin (r l k)) (Fin (r l k)) ℝ :=
  subtreeOverlapMatAux htn₁ htn₂ leafM (L - 1 - l.1) l rfl k

/-- Observable contraction `htnInner htn₁ htn₂ leafM` computed at the root via Figure 4:
`∑_{α₁, α₂, β₁, β₂} O_{0, 0}(α₁, α₂) O_{0, 1}(β₁, β₂) G₁^root(α₁, β₁) G₂^root(α₂, β₂)`. -/
noncomputable def htnInner {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) (leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ) :
    ℝ :=
  let o₀ := subtreeOverlapMat htn₁ htn₂ leafM ⟨0, htn₁.hL⟩ 0
  let o₁ := subtreeOverlapMat htn₁ htn₂ leafM ⟨0, htn₁.hL⟩ 1
  ∑ α₁ : Fin (r ⟨0, htn₁.hL⟩ 0),
  ∑ α₂ : Fin (r ⟨0, htn₁.hL⟩ 0),
  ∑ β₁ : Fin (r ⟨0, htn₁.hL⟩ 1),
  ∑ β₂ : Fin (r ⟨0, htn₁.hL⟩ 1),
    o₀ α₁ α₂ * o₁ β₁ β₂ * htn₁.rootCore α₁ β₁ * htn₂.rootCore α₂ β₂

/-- Subtree overlap matrix invariance: `subtreeOverlapMat htn₁ htn₂ leafM l k` equals the
multidimensional block contraction
`∑_{u₁, u₂ : B_{l,k} → Fin n} (∏_{j ∈ B_{l,k}} leafM j (u₁ j) (u₂ j)) * u_{htn₁}(u₁) * u_{htn₂}(u₂)`
whenever `0 < n`. -/
theorem subtreeOverlapMat_eq_sum_subtreeVec {L n : ℕ} (hn : 0 < n)
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) (leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m : ℕ) (l : Fin L) (hm : L - 1 - l.1 = m) (k : Fin (2 ^ (l.1 + 1)))
      (θ₁ θ₂ : Fin (r l k)),
      subtreeOverlapMatAux htn₁ htn₂ leafM m l hm k θ₁ θ₂ =
        ∑ u₁ : dyadicBlock L (l.1 + 1) l.2 k → Fin n,
        ∑ u₂ : dyadicBlock L (l.1 + 1) l.2 k → Fin n,
          (∏ j : dyadicBlock L (l.1 + 1) l.2 k, leafM j.1 (u₁ j) (u₂ j)) *
            htn₁.subtreeVec l k (glueSubvec _ u₁ (fun _ ↦ ⟨0, hn⟩)) θ₁ *
            htn₂.subtreeVec l k (glueSubvec _ u₂ (fun _ ↦ ⟨0, hn⟩)) θ₂ := by
  intro m
  induction m with
  | zero =>
    intro l hm k θ₁ θ₂
    have hl_eq : l = ⟨L - 1, Nat.sub_lt htn₁.hL Nat.one_pos⟩ :=
      Fin.ext (by have := l.2; have := htn₁.hL; dsimp; omega)
    subst hl_eq
    let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt htn₁.hL Nat.one_pos⟩
    have hl1 : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel htn₁.hL
    let k' : Fin (2 ^ L) := finCongr (congrArg (2 ^ ·) hl1) k
    have hk_eq : k = finCongr (congrArg (2 ^ ·) hl1).symm k' := by ext; simp [k']
    let eR : Fin (r l_leaf k) ≃ Fin (leafRank htn₁.hL r k') :=
      finCongr (rank_congr r (Fin.ext rfl) (by simp [k']))
    let B := dyadicBlock L (l_leaf.1 + 1) l_leaf.2 k
    have hB_sing : B = {k'} := by
      ext j
      simp only [B, mem_dyadicBlock_iff_div, Finset.mem_singleton]
      have hdiv : L - (l_leaf.1 + 1) = 0 := by simp [l_leaf]; omega
      rw [hdiv, pow_zero, Nat.div_one]
      constructor
      · intro hj; ext; simpa [k'] using hj
      · intro hj; subst hj; simp [k']
    have hk'_mem : k' ∈ B := by rw [hB_sing]; simp
    let eU : (B → Fin n) ≃ Fin n :=
      { toFun := fun u ↦ u ⟨k', hk'_mem⟩
        invFun := fun a _ ↦ a
        left_inv := fun u ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj_eq : j = k' := Finset.mem_singleton.mp (hB_sing ▸ hj)
          subst hj_eq; rfl
        right_inv := fun _ ↦ rfl }
    have hprod_eq (u₁ u₂ : B → Fin n) :
        (∏ j : B, leafM j.1 (u₁ j) (u₂ j)) = leafM k' (eU u₁) (eU u₂) := by
      have hprod_fin :
          (∏ j : B, leafM j.1 (u₁ j) (u₂ j)) =
            ∏ j ∈ B, leafM j (if hj : j ∈ B then u₁ ⟨j, hj⟩ else ⟨0, hn⟩)
              (if hj : j ∈ B then u₂ ⟨j, hj⟩ else ⟨0, hn⟩) := by
        rw [← Finset.prod_coe_sort B (fun j ↦
          leafM j (if hj : j ∈ B then u₁ ⟨j, hj⟩ else ⟨0, hn⟩)
            (if hj : j ∈ B then u₂ ⟨j, hj⟩ else ⟨0, hn⟩))]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        simp [hj]
      rw [hprod_fin]
      simp [hB_sing, eU]
    have hsub₁ (u₁ : B → Fin n) :
        htn₁.subtreeVec l_leaf k (glueSubvec B u₁ (fun _ ↦ ⟨0, hn⟩)) θ₁ =
          htn₁.leafCore k' (eU u₁) (eR θ₁) := by
      have hcast : htn₁.subtreeVec l_leaf k (glueSubvec B u₁ (fun _ ↦ ⟨0, hn⟩)) θ₁ =
          htn₁.subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k')
            (glueSubvec B u₁ (fun _ ↦ ⟨0, hn⟩)) (eR θ₁) := by
        cases hk_eq; rfl
      rw [hcast, htn₁.subtreeVec_leaf k' _ (eR θ₁), glueSubvec_of_mem B u₁ _ hk'_mem]
      rfl
    have hsub₂ (u₂ : B → Fin n) :
        htn₂.subtreeVec l_leaf k (glueSubvec B u₂ (fun _ ↦ ⟨0, hn⟩)) θ₂ =
          htn₂.leafCore k' (eU u₂) (eR θ₂) := by
      have hcast : htn₂.subtreeVec l_leaf k (glueSubvec B u₂ (fun _ ↦ ⟨0, hn⟩)) θ₂ =
          htn₂.subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k')
            (glueSubvec B u₂ (fun _ ↦ ⟨0, hn⟩)) (eR θ₂) := by
        cases hk_eq; rfl
      rw [hcast, htn₂.subtreeVec_leaf k' _ (eR θ₂), glueSubvec_of_mem B u₂ _ hk'_mem]
      rfl
    have hsum_rw :
        (∑ u₁ : B → Fin n, ∑ u₂ : B → Fin n,
          (∏ j : B, leafM j.1 (u₁ j) (u₂ j)) *
            htn₁.subtreeVec l_leaf k (glueSubvec B u₁ (fun _ ↦ ⟨0, hn⟩)) θ₁ *
            htn₂.subtreeVec l_leaf k (glueSubvec B u₂ (fun _ ↦ ⟨0, hn⟩)) θ₂) =
        ∑ u₁ : B → Fin n, ∑ u₂ : B → Fin n,
          leafM k' (eU u₁) (eU u₂) *
            htn₁.leafCore k' (eU u₁) (eR θ₁) *
            htn₂.leafCore k' (eU u₂) (eR θ₂) := by
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [hprod_eq, hsub₁, hsub₂]
    rw [hsum_rw, ← Equiv.sum_comp eU.symm]
    simp_rw [← Equiv.sum_comp eU.symm]
    have hbase : subtreeOverlapMatAux htn₁ htn₂ leafM 0 l_leaf hm k θ₁ θ₂ =
        ((Matrix.of (htn₁.leafCore k'))ᵀ * leafM k' * Matrix.of (htn₂.leafCore k'))
          (eR θ₁) (eR θ₂) := rfl
    rw [hbase]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    dsimp [eU]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  | succ m ih =>
    intro l hm k θ₁ θ₂
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
    let S := dyadicBlock L (l.1 + 1) l.2 k
    let SL := dyadicBlock L (l'.1 + 1) l'.2 (leftChild k)
    let SR := dyadicBlock L (l'.1 + 1) l'.2 (rightChild k)
    have hdisj : Disjoint SL SR := disjoint_dyadicBlock hlt (leftChild_ne_rightChild k)
    have hunion : SL ∪ SR = S := (dyadicBlock_eq_union_children hlt k).symm
    let eSplit : (S → Fin n) ≃ (SL → Fin n) × (SR → Fin n) :=
      { toFun := fun u ↦
          (fun ⟨j, hj⟩ ↦ u ⟨j, hunion ▸ Finset.mem_union_left SR hj⟩,
           fun ⟨j, hj⟩ ↦ u ⟨j, hunion ▸ Finset.mem_union_right SL hj⟩)
        invFun := fun ⟨uL, uR⟩ ⟨j, hj⟩ ↦
          if hLmem : j ∈ SL then uL ⟨j, hLmem⟩
          else uR ⟨j, (Finset.mem_union.mp (hunion.symm ▸ hj)).resolve_left hLmem⟩
        left_inv := fun u ↦ funext fun ⟨j, hj⟩ ↦ by
          by_cases hLmem : j ∈ SL <;> simp [hLmem]
        right_inv := fun ⟨uL, uR⟩ ↦ Prod.ext
          (funext fun ⟨j, hj⟩ ↦ by simp [hj])
          (funext fun ⟨j, hj⟩ ↦ by
            have hnot : j ∉ SL := Finset.disjoint_right.mp hdisj hj
            simp [hnot]) }
    have hprod_split (u₁ u₂ : S → Fin n) :
        (∏ j : S, leafM j.1 (u₁ j) (u₂ j)) =
          (∏ j : SL, leafM j.1 ((eSplit u₁).1 j) ((eSplit u₂).1 j)) *
          (∏ j : SR, leafM j.1 ((eSplit u₁).2 j) ((eSplit u₂).2 j)) := by
      let g : Fin (2 ^ L) → ℝ := fun j ↦
        if hj : j ∈ S then leafM j (u₁ ⟨j, hj⟩) (u₂ ⟨j, hj⟩) else 1
      have hS : (∏ j : S, leafM j.1 (u₁ j) (u₂ j)) = ∏ j ∈ S, g j := by
        rw [← Finset.prod_coe_sort S]
        exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [g, hj]
      have hSL : (∏ j : SL, leafM j.1 ((eSplit u₁).1 j) ((eSplit u₂).1 j)) = ∏ j ∈ SL, g j := by
        rw [← Finset.prod_coe_sort SL]
        exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by
          have hjS : j ∈ S := hunion ▸ Finset.mem_union_left SR hj
          simp [g, hjS, eSplit]
      have hSR : (∏ j : SR, leafM j.1 ((eSplit u₁).2 j) ((eSplit u₂).2 j)) = ∏ j ∈ SR, g j := by
        rw [← Finset.prod_coe_sort SR]
        exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by
          have hjS : j ∈ S := hunion ▸ Finset.mem_union_right SL hj
          simp [g, hjS, eSplit]
      rw [hS, hSL, hSR, ← hunion, Finset.prod_union hdisj]
    have hsub_split (htn : HierarchicalTensorNetwork L n r) (u : S → Fin n) (θ : Fin (r l k)) :
        htn.subtreeVec l k (glueSubvec S u (fun _ ↦ ⟨0, hn⟩)) θ =
          ∑ α : Fin (r l' (leftChild k)), ∑ β : Fin (r l' (rightChild k)),
            htn.subtreeVec l' (leftChild k) (glueSubvec SL (eSplit u).1 (fun _ ↦ ⟨0, hn⟩)) α *
            htn.subtreeVec l' (rightChild k) (glueSubvec SR (eSplit u).2 (fun _ ↦ ⟨0, hn⟩)) β *
            htn.internalCore l_int k α β θ := by
      rw [htn.subtreeVec_step hlt k _ θ]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1; congr 1
      · have hagree : ∀ j ∈ SL,
            glueSubvec S u (fun _ ↦ ⟨0, hn⟩) j =
              glueSubvec SL (eSplit u).1 (fun _ ↦ ⟨0, hn⟩) j := by
          intro j hj
          have hjS : j ∈ S := hunion ▸ Finset.mem_union_left SR hj
          rw [glueSubvec_of_mem S u _ hjS, glueSubvec_of_mem SL _ _ hj]
          rfl
        exact congrFun (htn.subtreeVec_eq_of_eq_on_block m l' (by dsimp [l']; omega) (leftChild k)
          _ _ hagree) α
      · have hagree : ∀ j ∈ SR,
            glueSubvec S u (fun _ ↦ ⟨0, hn⟩) j =
              glueSubvec SR (eSplit u).2 (fun _ ↦ ⟨0, hn⟩) j := by
          intro j hj
          have hjS : j ∈ S := hunion ▸ Finset.mem_union_right SL hj
          rw [glueSubvec_of_mem S u _ hjS, glueSubvec_of_mem SR _ _ hj]
          rfl
        exact congrFun (htn.subtreeVec_eq_of_eq_on_block m l' (by dsimp [l']; omega) (rightChild k)
          _ _ hagree) β
    change ∑ α₁ : Fin (r l' (leftChild k)), ∑ α₂ : Fin (r l' (leftChild k)),
        ∑ β₁ : Fin (r l' (rightChild k)), ∑ β₂ : Fin (r l' (rightChild k)),
        subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega) (leftChild k) α₁ α₂ *
        subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega) (rightChild k) β₁ β₂ *
        htn₁.internalCore l_int k α₁ β₁ θ₁ * htn₂.internalCore l_int k α₂ β₂ θ₂ = _
    simp_rw [ih l' (by dsimp [l']; omega) (leftChild k),
      ih l' (by dsimp [l']; omega) (rightChild k)]
    have hRhs :
        (∑ u₁ : S → Fin n, ∑ u₂ : S → Fin n,
          (∏ j : S, leafM j.1 (u₁ j) (u₂ j)) *
            htn₁.subtreeVec l k (glueSubvec S u₁ (fun _ ↦ ⟨0, hn⟩)) θ₁ *
            htn₂.subtreeVec l k (glueSubvec S u₂ (fun _ ↦ ⟨0, hn⟩)) θ₂) =
        ∑ α₁, ∑ α₂, ∑ β₁, ∑ β₂,
          (∑ uL₁ : SL → Fin n, ∑ uL₂ : SL → Fin n,
            (∏ j : SL, leafM j.1 (uL₁ j) (uL₂ j)) *
              htn₁.subtreeVec l' (leftChild k) (glueSubvec SL uL₁ (fun _ ↦ ⟨0, hn⟩)) α₁ *
              htn₂.subtreeVec l' (leftChild k) (glueSubvec SL uL₂ (fun _ ↦ ⟨0, hn⟩)) α₂) *
          (∑ uR₁ : SR → Fin n, ∑ uR₂ : SR → Fin n,
            (∏ j : SR, leafM j.1 (uR₁ j) (uR₂ j)) *
              htn₁.subtreeVec l' (rightChild k) (glueSubvec SR uR₁ (fun _ ↦ ⟨0, hn⟩)) β₁ *
              htn₂.subtreeVec l' (rightChild k) (glueSubvec SR uR₂ (fun _ ↦ ⟨0, hn⟩)) β₂) *
          htn₁.internalCore l_int k α₁ β₁ θ₁ * htn₂.internalCore l_int k α₂ β₂ θ₂ := by
      simp_rw [hprod_split, hsub_split htn₁, hsub_split htn₂]
      rw [← eSplit.symm.sum_comp]
      simp_rw [← eSplit.symm.sum_comp]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      let F := fun (u : (SL → Fin n) × (SR → Fin n) × (SL → Fin n) × (SR → Fin n))
          (idx : Fin (r l' (leftChild k)) × Fin (r l' (leftChild k)) ×
            Fin (r l' (rightChild k)) × Fin (r l' (rightChild k))) ↦
        ((∏ j : SL, leafM j.1 (u.1 j) (u.2.2.1 j)) *
          htn₁.subtreeVec l' (leftChild k) (glueSubvec SL u.1 (fun _ ↦ ⟨0, hn⟩)) idx.1 *
          htn₂.subtreeVec l' (leftChild k) (glueSubvec SL u.2.2.1 (fun _ ↦ ⟨0, hn⟩)) idx.2.1) *
        ((∏ j : SR, leafM j.1 (u.2.1 j) (u.2.2.2 j)) *
          htn₁.subtreeVec l' (rightChild k) (glueSubvec SR u.2.1 (fun _ ↦ ⟨0, hn⟩)) idx.2.2.1 *
          htn₂.subtreeVec l' (rightChild k) (glueSubvec SR u.2.2.2 (fun _ ↦ ⟨0, hn⟩)) idx.2.2.2) *
        htn₁.internalCore l_int k idx.1 idx.2.2.1 θ₁ *
        htn₂.internalCore l_int k idx.2.1 idx.2.2.2 θ₂
      have hLhs_eq :
          (∑ uL₁ : SL → Fin n, ∑ uR₁ : SR → Fin n, ∑ uL₂ : SL → Fin n, ∑ uR₂ : SR → Fin n,
            ((∏ j : SL, leafM j.1 (uL₁ j) (uL₂ j)) *
              (∏ j : SR, leafM j.1 (uR₁ j) (uR₂ j))) *
              (∑ α₁, ∑ β₁,
                htn₁.subtreeVec l' (leftChild k) (glueSubvec SL uL₁ (fun _ ↦ ⟨0, hn⟩)) α₁ *
                htn₁.subtreeVec l' (rightChild k) (glueSubvec SR uR₁ (fun _ ↦ ⟨0, hn⟩)) β₁ *
                htn₁.internalCore l_int k α₁ β₁ θ₁) *
              (∑ α₂, ∑ β₂,
                htn₂.subtreeVec l' (leftChild k) (glueSubvec SL uL₂ (fun _ ↦ ⟨0, hn⟩)) α₂ *
                htn₂.subtreeVec l' (rightChild k) (glueSubvec SR uR₂ (fun _ ↦ ⟨0, hn⟩)) β₂ *
                htn₂.internalCore l_int k α₂ β₂ θ₂)) =
          ∑ u : (SL → Fin n) × (SR → Fin n) × (SL → Fin n) × (SR → Fin n),
            ∑ idx : Fin (r l' (leftChild k)) × Fin (r l' (leftChild k)) ×
              Fin (r l' (rightChild k)) × Fin (r l' (rightChild k)), F u idx := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun uL₁ _ ↦ Finset.sum_congr rfl fun uR₁ _ ↦
          Finset.sum_congr rfl fun uL₂ _ ↦ Finset.sum_congr rfl fun uR₂ _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
          Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ by
            dsimp [F]; ring
      have hRhs_eq :
          (∑ α₁, ∑ α₂, ∑ β₁, ∑ β₂,
            (∑ uL₁ : SL → Fin n, ∑ uL₂ : SL → Fin n,
              (∏ j : SL, leafM j.1 (uL₁ j) (uL₂ j)) *
                htn₁.subtreeVec l' (leftChild k) (glueSubvec SL uL₁ (fun _ ↦ ⟨0, hn⟩)) α₁ *
                htn₂.subtreeVec l' (leftChild k) (glueSubvec SL uL₂ (fun _ ↦ ⟨0, hn⟩)) α₂) *
            (∑ uR₁ : SR → Fin n, ∑ uR₂ : SR → Fin n,
              (∏ j : SR, leafM j.1 (uR₁ j) (uR₂ j)) *
                htn₁.subtreeVec l' (rightChild k) (glueSubvec SR uR₁ (fun _ ↦ ⟨0, hn⟩)) β₁ *
                htn₂.subtreeVec l' (rightChild k) (glueSubvec SR uR₂ (fun _ ↦ ⟨0, hn⟩)) β₂) *
            htn₁.internalCore l_int k α₁ β₁ θ₁ * htn₂.internalCore l_int k α₂ β₂ θ₂) =
          ∑ idx : Fin (r l' (leftChild k)) × Fin (r l' (leftChild k)) ×
              Fin (r l' (rightChild k)) × Fin (r l' (rightChild k)),
            ∑ u : (SL → Fin n) × (SR → Fin n) × (SL → Fin n) × (SR → Fin n), F u idx := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
          Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun uL₁ _ ↦ Finset.sum_congr rfl fun uR₁ _ ↦
          Finset.sum_congr rfl fun uL₂ _ ↦ Finset.sum_congr rfl fun uR₂ _ ↦ by
            dsimp [F]
      rw [hLhs_eq, hRhs_eq, Finset.sum_comm]
    exact hRhs.symm

/-- **Figure 4 (Observable Contraction Identity)**: the iterative bottom-up tree contraction
`htnInner htn₁ htn₂ leafM` equals the full `n^(2^L) × n^(2^L)` bilinear contraction
`∑_{I₁, I₂} (∏_{j} leafM j (I₁ j) (I₂ j)) · htn₁.contractTensor I₁ · htn₂.contractTensor I₂`. -/
theorem htnInner_eq_sum_contractTensor {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r)
    (leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ) :
    htnInner htn₁ htn₂ leafM =
      ∑ I₁ : Fin (2 ^ L) → Fin n, ∑ I₂ : Fin (2 ^ L) → Fin n,
        (∏ j : Fin (2 ^ L), leafM j (I₁ j) (I₂ j)) *
          htn₁.contractTensor I₁ * htn₂.contractTensor I₂ := by
  by_cases hn : n = 0
  · subst hn
    have hfin0 : IsEmpty (Fin (2 ^ L) → Fin 0) :=
      ⟨fun I ↦ Fin.elim0 (I ⟨0, by positivity⟩)⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    dsimp [htnInner, subtreeOverlapMat]
    have hz : ∀ (m : ℕ) (l : Fin L) (hm : L - 1 - l.1 = m) (k : Fin (2 ^ (l.1 + 1)))
        (θ₁ θ₂ : Fin (r l k)),
        subtreeOverlapMatAux htn₁ htn₂ leafM m l hm k θ₁ θ₂ = 0 := by
      intro m
      induction m with
      | zero =>
        intro l hm k θ₁ θ₂
        have hl1 : l.1 + 1 = L := by have := l.2; have := htn₁.hL; omega
        let k' : Fin (2 ^ L) := finCongr (congrArg (2 ^ ·) hl1) k
        let eR : Fin (r l k) ≃ Fin (leafRank htn₁.hL r k') :=
          finCongr (rank_congr r (Fin.ext (by have := l.2; have := htn₁.hL; dsimp; omega))
            (by simp [k']))
        have hbase : subtreeOverlapMatAux htn₁ htn₂ leafM 0 l hm k θ₁ θ₂ =
            ((Matrix.of (htn₁.leafCore k'))ᵀ * leafM k' * Matrix.of (htn₂.leafCore k'))
              (eR θ₁) (eR θ₂) := rfl
        rw [hbase]
        simp [Matrix.mul_apply]
      | succ m ih =>
        intro l hm k θ₁ θ₂
        have hlt : l.1 + 1 < L := by have := l.2; omega
        let l' : Fin L := ⟨l.1 + 1, hlt⟩
        let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
        have hstep : subtreeOverlapMatAux htn₁ htn₂ leafM (m + 1) l hm k θ₁ θ₂ =
            ∑ α₁ : Fin (r l' (leftChild k)),
            ∑ α₂ : Fin (r l' (leftChild k)),
            ∑ β₁ : Fin (r l' (rightChild k)),
            ∑ β₂ : Fin (r l' (rightChild k)),
              subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega)
                (leftChild k) α₁ α₂ *
              subtreeOverlapMatAux htn₁ htn₂ leafM m l' (by dsimp [l']; omega)
                (rightChild k) β₁ β₂ *
              htn₁.internalCore l_int k α₁ β₁ θ₁ * htn₂.internalCore l_int k α₂ β₂ θ₂ := rfl
        rw [hstep]
        refine Finset.sum_eq_zero fun α₁ _ ↦ ?_
        refine Finset.sum_eq_zero fun α₂ _ ↦ ?_
        refine Finset.sum_eq_zero fun β₁ _ ↦ ?_
        refine Finset.sum_eq_zero fun β₂ _ ↦ ?_
        rw [ih l' (by dsimp [l']; omega) (leftChild k) α₁ α₂]
        ring
    refine Finset.sum_eq_zero fun α₁ _ ↦ ?_
    refine Finset.sum_eq_zero fun α₂ _ ↦ ?_
    refine Finset.sum_eq_zero fun β₁ _ ↦ ?_
    refine Finset.sum_eq_zero fun β₂ _ ↦ ?_
    rw [hz (L - 1) ⟨0, htn₁.hL⟩ rfl 0 α₁ α₂]
    ring
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let S₀ := dyadicBlock L 1 htn₁.hL 0
  let S₁ := dyadicBlock L 1 htn₁.hL 1
  have hdisj : Disjoint S₀ S₁ := disjoint_dyadicBlock htn₁.hL (by decide)
  have hunion : S₀ ∪ S₁ = Finset.univ := dyadicBlock_one_union_univ htn₁.hL
  let eSplit : (Fin (2 ^ L) → Fin n) ≃ (S₀ → Fin n) × (S₁ → Fin n) :=
    { toFun := fun I ↦ (subvec S₀ I, subvec S₁ I)
      invFun := fun ⟨u₀, u₁⟩ j ↦
        if hj₀ : j ∈ S₀ then u₀ ⟨j, hj₀⟩
        else u₁ ⟨j, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ j)).resolve_left hj₀⟩
      left_inv := fun I ↦ funext fun j ↦ by
        by_cases hj₀ : j ∈ S₀ <;> simp [hj₀]
      right_inv := fun ⟨u₀, u₁⟩ ↦ Prod.ext
        (funext fun ⟨j, hj⟩ ↦ by simp [hj])
        (funext fun ⟨j, hj⟩ ↦ by
          have hnot : j ∉ S₀ := Finset.disjoint_right.mp hdisj hj
          simp [hnot]) }
  have hprod_root (I₁ I₂ : Fin (2 ^ L) → Fin n) :
      (∏ j : Fin (2 ^ L), leafM j (I₁ j) (I₂ j)) =
        (∏ j : S₀, leafM j.1 ((eSplit I₁).1 j) ((eSplit I₂).1 j)) *
        (∏ j : S₁, leafM j.1 ((eSplit I₁).2 j) ((eSplit I₂).2 j)) := by
    rw [← hunion, Finset.prod_union hdisj, ← Finset.prod_coe_sort S₀, ← Finset.prod_coe_sort S₁]
    rfl
  have hsub_root (htn : HierarchicalTensorNetwork L n r) (k : Fin 2)
      (I₁ I₂ : Fin (2 ^ L) → Fin n)
      (hagree : ∀ j ∈ dyadicBlock L 1 htn.hL k, I₁ j = I₂ j) :
      htn.subtreeVec ⟨0, htn.hL⟩ k I₁ = htn.subtreeVec ⟨0, htn.hL⟩ k I₂ :=
    htn.subtreeVec_eq_of_eq_on_block (L - 1) ⟨0, htn.hL⟩ rfl k I₁ I₂ hagree
  have hrw0 : ∀ α₁ α₂,
      subtreeOverlapMat htn₁ htn₂ leafM ⟨0, htn₁.hL⟩ 0 α₁ α₂ =
        ∑ u₁ : dyadicBlock L 1 htn₁.hL 0 → Fin n,
        ∑ u₂ : dyadicBlock L 1 htn₁.hL 0 → Fin n,
          (∏ j : dyadicBlock L 1 htn₁.hL 0, leafM j.1 (u₁ j) (u₂ j)) *
            htn₁.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec _ u₁ (fun _ ↦ ⟨0, hn_pos⟩)) α₁ *
            htn₂.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec _ u₂ (fun _ ↦ ⟨0, hn_pos⟩)) α₂ :=
    subtreeOverlapMat_eq_sum_subtreeVec hn_pos htn₁ htn₂ leafM (L - 1 - 0) ⟨0, htn₁.hL⟩ rfl 0
  have hrw1 : ∀ β₁ β₂,
      subtreeOverlapMat htn₁ htn₂ leafM ⟨0, htn₁.hL⟩ 1 β₁ β₂ =
        ∑ u₁ : dyadicBlock L 1 htn₁.hL 1 → Fin n,
        ∑ u₂ : dyadicBlock L 1 htn₁.hL 1 → Fin n,
          (∏ j : dyadicBlock L 1 htn₁.hL 1, leafM j.1 (u₁ j) (u₂ j)) *
            htn₁.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec _ u₁ (fun _ ↦ ⟨0, hn_pos⟩)) β₁ *
            htn₂.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec _ u₂ (fun _ ↦ ⟨0, hn_pos⟩)) β₂ :=
    subtreeOverlapMat_eq_sum_subtreeVec hn_pos htn₁ htn₂ leafM (L - 1 - 0) ⟨0, htn₁.hL⟩ rfl 1
  dsimp [htnInner]
  simp_rw [hrw0, hrw1, htn₁.contractTensor_def, htn₂.contractTensor_def, hprod_root]
  rw [← eSplit.symm.sum_comp]
  simp_rw [← eSplit.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have heq_sub₀ (htn : HierarchicalTensorNetwork L n r) (u₀ : S₀ → Fin n) (u₁ : S₁ → Fin n) :
      htn.subtreeVec ⟨0, htn.hL⟩ 0 (eSplit.symm (u₀, u₁)) =
        htn.subtreeVec ⟨0, htn.hL⟩ 0 (glueSubvec S₀ u₀ (fun _ ↦ ⟨0, hn_pos⟩)) := by
    refine hsub_root htn 0 _ _ fun j hj ↦ ?_
    change (if hj₀ : j ∈ S₀ then u₀ ⟨j, hj₀⟩ else _) = _
    rw [dite_eq_left hj, glueSubvec_of_mem S₀ u₀ _ hj]
  have heq_sub₁ (htn : HierarchicalTensorNetwork L n r) (u₀ : S₀ → Fin n) (u₁ : S₁ → Fin n) :
      htn.subtreeVec ⟨0, htn.hL⟩ 1 (eSplit.symm (u₀, u₁)) =
        htn.subtreeVec ⟨0, htn.hL⟩ 1 (glueSubvec S₁ u₁ (fun _ ↦ ⟨0, hn_pos⟩)) := by
    refine hsub_root htn 1 _ _ fun j hj ↦ ?_
    have hnot : j ∉ S₀ := Finset.disjoint_right.mp hdisj hj
    change (if hj₀ : j ∈ S₀ then u₀ ⟨j, hj₀⟩ else _) = _
    rw [dite_eq_right hnot, glueSubvec_of_mem S₁ u₁ _ hj]
  simp_rw [heq_sub₀, heq_sub₁]
  let F := fun (idx : Fin (r ⟨0, htn₁.hL⟩ 0) × Fin (r ⟨0, htn₁.hL⟩ 0) ×
        Fin (r ⟨0, htn₁.hL⟩ 1) × Fin (r ⟨0, htn₁.hL⟩ 1))
      (u : (S₀ → Fin n) × (S₁ → Fin n) × (S₀ → Fin n) × (S₁ → Fin n)) ↦
    ((∏ j : S₀, leafM j.1 (u.1 j) (u.2.2.1 j)) *
      (∏ j : S₁, leafM j.1 (u.2.1 j) (u.2.2.2 j))) *
    (htn₁.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec S₀ u.1 (fun _ ↦ ⟨0, hn_pos⟩)) idx.1 *
      htn₁.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec S₁ u.2.1 (fun _ ↦ ⟨0, hn_pos⟩)) idx.2.2.1 *
      htn₁.rootCore idx.1 idx.2.2.1) *
    (htn₂.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec S₀ u.2.2.1 (fun _ ↦ ⟨0, hn_pos⟩)) idx.2.1 *
      htn₂.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec S₁ u.2.2.2 (fun _ ↦ ⟨0, hn_pos⟩)) idx.2.2.2 *
      htn₂.rootCore idx.2.1 idx.2.2.2)
  have hLhs_eq :
      (∑ α₁, ∑ α₂, ∑ β₁, ∑ β₂,
        (∑ u₀₁ : S₀ → Fin n, ∑ u₀₂ : S₀ → Fin n,
          (∏ j : S₀, leafM j.1 (u₀₁ j) (u₀₂ j)) *
            htn₁.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec S₀ u₀₁ (fun _ ↦ ⟨0, hn_pos⟩)) α₁ *
            htn₂.subtreeVec ⟨0, htn₂.hL⟩ 0 (glueSubvec S₀ u₀₂ (fun _ ↦ ⟨0, hn_pos⟩)) α₂) *
        (∑ u₁₁ : S₁ → Fin n, ∑ u₁₂ : S₁ → Fin n,
          (∏ j : S₁, leafM j.1 (u₁₁ j) (u₁₂ j)) *
            htn₁.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec S₁ u₁₁ (fun _ ↦ ⟨0, hn_pos⟩)) β₁ *
            htn₂.subtreeVec ⟨0, htn₂.hL⟩ 1 (glueSubvec S₁ u₁₂ (fun _ ↦ ⟨0, hn_pos⟩)) β₂) *
        htn₁.rootCore α₁ β₁ * htn₂.rootCore α₂ β₂) =
      ∑ idx, ∑ u, F idx u := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
      Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₀₁ _ ↦ Finset.sum_congr rfl fun u₁₁ _ ↦
      Finset.sum_congr rfl fun u₀₂ _ ↦ Finset.sum_congr rfl fun u₁₂ _ ↦ by
        dsimp [F]; ring
  have hRhs_eq :
      (∑ u₀₁ : S₀ → Fin n, ∑ u₁₁ : S₁ → Fin n, ∑ u₀₂ : S₀ → Fin n, ∑ u₁₂ : S₁ → Fin n,
        ((∏ j : S₀, leafM j.1 (u₀₁ j) (u₀₂ j)) *
          (∏ j : S₁, leafM j.1 (u₁₁ j) (u₁₂ j))) *
        (∑ α₁, ∑ β₁,
          htn₁.subtreeVec ⟨0, htn₁.hL⟩ 0 (glueSubvec S₀ u₀₁ (fun _ ↦ ⟨0, hn_pos⟩)) α₁ *
          htn₁.subtreeVec ⟨0, htn₁.hL⟩ 1 (glueSubvec S₁ u₁₁ (fun _ ↦ ⟨0, hn_pos⟩)) β₁ *
          htn₁.rootCore α₁ β₁) *
        (∑ α₂, ∑ β₂,
          htn₂.subtreeVec ⟨0, htn₂.hL⟩ 0 (glueSubvec S₀ u₀₂ (fun _ ↦ ⟨0, hn_pos⟩)) α₂ *
          htn₂.subtreeVec ⟨0, htn₂.hL⟩ 1 (glueSubvec S₁ u₁₂ (fun _ ↦ ⟨0, hn_pos⟩)) β₂ *
          htn₂.rootCore α₂ β₂)) =
      ∑ u, ∑ idx, F idx u := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₀₁ _ ↦ Finset.sum_congr rfl fun u₁₁ _ ↦
      Finset.sum_congr rfl fun u₀₂ _ ↦ Finset.sum_congr rfl fun u₁₂ _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
      Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ by
        dsimp [F]; ring
  rw [hLhs_eq, hRhs_eq, Finset.sum_comm]

/-- **Functional Observable Contraction Theorem (Figure 4)**: for any two functional hierarchical
tensors `p = htn₁.evalFHT ψ` and `f = htn₂.evalFHT ψ` evaluated on a product measure `Measure.pi ν`,
the observable integral `∫ y, (htn₁.evalFHT ψ y) * (htn₂.evalFHT ψ y) ∂(Measure.pi ν)` equals
`htnInner htn₁ htn₂ (fun k ↦ Matrix.of fun i j ↦ ∫ x, ψ i x * ψ j x ∂(ν k))`. -/
theorem integral_evalFHT_mul_eq_htnInner {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (ν : Fin (2 ^ L) → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ) (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) :
    (∫ y : Fin (2 ^ L) → ℝ, htn₁.evalFHT ψ y * htn₂.evalFHT ψ y ∂Measure.pi ν) =
      htnInner htn₁ htn₂ (fun k ↦ Matrix.of fun i j ↦ ∫ x : ℝ, ψ i x * ψ j x ∂(ν k)) := by
  let leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ Matrix.of fun i j ↦ ∫ x : ℝ, ψ i x * ψ j x ∂(ν k)
  rw [htnInner_eq_sum_contractTensor htn₁ htn₂ leafM]
  have hfun :
      (fun y : Fin (2 ^ L) → ℝ ↦ htn₁.evalFHT ψ y * htn₂.evalFHT ψ y) =
      fun y : Fin (2 ^ L) → ℝ ↦
        ∑ I₁ : Fin (2 ^ L) → Fin n, ∑ I₂ : Fin (2 ^ L) → Fin n,
          (htn₁.contractTensor I₁ * htn₂.contractTensor I₂) *
            ∏ j : Fin (2 ^ L), (ψ (I₁ j) (y j) * ψ (I₂ j) (y j)) := by
    ext y
    rw [htn₁.evalFHT_def, htn₂.evalFHT_def]
    simp only [functionalTensorEval_def, tensorBasisProd_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hfun]
  have hint_term (I₁ I₂ : Fin (2 ^ L) → Fin n) :
      Integrable (fun y : Fin (2 ^ L) → ℝ ↦
        (htn₁.contractTensor I₁ * htn₂.contractTensor I₂) *
          ∏ j : Fin (2 ^ L), (ψ (I₁ j) (y j) * ψ (I₂ j) (y j))) (Measure.pi ν) :=
    (integrable_prod_fin_univ ν
      (fun j ↦ (hMem j (I₁ j)).integrable_mul (hMem j (I₂ j)))).const_mul _
  rw [integral_finsetSum _ fun I₁ _ ↦ integrable_finsetSum _ fun I₂ _ ↦ hint_term I₁ I₂]
  refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
  rw [integral_finsetSum _ fun I₂ _ ↦ hint_term I₁ I₂]
  refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
  rw [integral_const_mul, integral_prod_fin_univ ν (fun j x ↦ ψ (I₁ j) x * ψ (I₂ j) x)]
  simp only [leafM, Matrix.of_apply]
  ring

/-- **Separable Observable Expectation Theorem (Figure 4)**: for a separable observable
`F(y) = ∏_{k} f_k(y_k)` and density `p = htn₁.evalFHT ψ ≥ 0`, the expectation
`∫ y, (∏_k f_k(y_k)) * htn₂.evalFHT ψ y ∂((Measure.pi ν).withDensity p)` equals `htnInner`
with single-coordinate overlap matrices `leafM k i j = ∫ f_k x * ψ_i x * ψ_j x ∂(ν k)`. -/
theorem integral_obs_withDensity_evalFHT_eq_htnInner {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (ν : Fin (2 ^ L) → Measure ℝ) [∀ j, SigmaFinite (ν j)]
    (ψ : Fin n → ℝ → ℝ) (hMem : ∀ j i, MemLp (ψ i) 2 (ν j))
    (f : Fin (2 ^ L) → ℝ → ℝ)
    (hf_int : ∀ k i₁ i₂, Integrable (fun x ↦ f k x * ψ i₁ x * ψ i₂ x) (ν k))
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r)
    (hp_nonneg : ∀ y, 0 ≤ htn₁.evalFHT ψ y) :
    (∫ y : Fin (2 ^ L) → ℝ,
      (∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y
      ∂((Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (htn₁.evalFHT ψ y))) =
      htnInner htn₁ htn₂ (fun k ↦ Matrix.of fun i j ↦ ∫ x : ℝ, f k x * ψ i x * ψ j x ∂(ν k)) := by
  let leafM : Fin (2 ^ L) → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ Matrix.of fun i j ↦ ∫ x : ℝ, f k x * ψ i x * ψ j x ∂(ν k)
  rw [htnInner_eq_sum_contractTensor htn₁ htn₂ leafM]
  have hmeas_psi (j : Fin (2 ^ L)) (i : Fin n) : AEStronglyMeasurable (ψ i) (ν j) :=
    (hMem j i).aestronglyMeasurable
  have hmeas_prod (I : Fin (2 ^ L) → Fin n) :
      AEStronglyMeasurable (fun y : Fin (2 ^ L) → ℝ ↦ ∏ j : Fin (2 ^ L), ψ (I j) (y j))
        (Measure.pi ν) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      (hmeas_psi j (I j)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (μ := ν) j)
  have hmeas_p : AEStronglyMeasurable (htn₁.evalFHT ψ) (Measure.pi ν) := by
    change AEStronglyMeasurable
      (fun y : Fin (2 ^ L) → ℝ ↦
        ∑ I : Fin (2 ^ L) → Fin n, htn₁.contractTensor I * ∏ j : Fin (2 ^ L), ψ (I j) (y j))
      (Measure.pi ν)
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun I _ ↦ (hmeas_prod I).const_mul _
  have hmeas_enn : AEMeasurable (fun y ↦ ENNReal.ofReal (htn₁.evalFHT ψ y)) (Measure.pi ν) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas_p.aemeasurable
  have hfun_eq :
      (fun y : Fin (2 ^ L) → ℝ ↦
        htn₁.evalFHT ψ y * ((∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y)) =
      fun y : Fin (2 ^ L) → ℝ ↦
        ∑ I₁ : Fin (2 ^ L) → Fin n, ∑ I₂ : Fin (2 ^ L) → Fin n,
          (htn₁.contractTensor I₁ * htn₂.contractTensor I₂) *
            ∏ k : Fin (2 ^ L), (f k (y k) * ψ (I₁ k) (y k) * ψ (I₂ k) (y k)) := by
    ext y
    rw [htn₁.evalFHT_def, htn₂.evalFHT_def]
    simp only [functionalTensorEval_def, tensorBasisProd_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
    have hp3 :
        (∏ k : Fin (2 ^ L), f k (y k)) * (∏ j : Fin (2 ^ L), ψ (I₁ j) (y j)) *
          (∏ j : Fin (2 ^ L), ψ (I₂ j) (y j)) =
        ∏ k : Fin (2 ^ L), (f k (y k) * ψ (I₁ k) (y k) * ψ (I₂ k) (y k)) := by
      simp_rw [← Finset.prod_mul_distrib]
    rw [← hp3]; ring
  have hf_ae : (fun y : Fin (2 ^ L) → ℝ ↦
      (ENNReal.ofReal (htn₁.evalFHT ψ y)).toReal •
        ((∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y)) =ᵐ[Measure.pi ν]
      fun y : Fin (2 ^ L) → ℝ ↦
        htn₁.evalFHT ψ y * ((∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y) :=
    ae_of_all _ fun y ↦ by simp [smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg y)]
  have hint_wd :
      (∫ y : Fin (2 ^ L) → ℝ, (∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y
        ∂((Measure.pi ν).withDensity fun y ↦ ENNReal.ofReal (htn₁.evalFHT ψ y))) =
      ∫ y : Fin (2 ^ L) → ℝ,
        (ENNReal.ofReal (htn₁.evalFHT ψ y)).toReal •
          ((∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y) ∂Measure.pi ν :=
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_enn
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun y ↦ (∏ k : Fin (2 ^ L), f k (y k)) * htn₂.evalFHT ψ y)
  rw [hint_wd, integral_congr_ae hf_ae, hfun_eq]
  rw [integral_finsetSum _ fun I₁ _ ↦ integrable_finsetSum _ fun I₂ _ ↦
    (integrable_prod_fin_univ ν (fun k ↦ hf_int k (I₁ k) (I₂ k))).const_mul _]
  refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
  rw [integral_finsetSum _ fun I₂ _ ↦
    (integrable_prod_fin_univ ν (fun k ↦ hf_int k (I₁ k) (I₂ k))).const_mul _]
  refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
  rw [integral_const_mul, integral_prod_fin_univ ν (fun k x ↦ f k x * ψ (I₁ k) x * ψ (I₂ k) x)]
  simp only [leafM, Matrix.of_apply]
  ring

end ObservableContraction

end Papers.arxiv_2312_07455
