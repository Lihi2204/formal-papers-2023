module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.GaussianWick
public import Papers.arxiv_2305_16050.GaussianQuarticVar
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.PerturbativeW

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# First-Order Perturbative Expansion of Connected Green's Functions

First-order coupling (`ε`) derivatives at `ε = 0` of the connected Green's functions `G₁`, `G₂`,
`G₃`, `G₄`, and `∂₂ W_k` for the `C^k`-regularized interacting $\Phi^4$ free energy
`phi4CoupledFreeEnergy k N V₄`, together with slice and multilinear coordinate differentiation
lemmas reused at second order.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.deriv_coupling_paramG1_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_paramG1_zero_v1_zero`.
* `Papers.arxiv_2305_16050.deriv_coupling_paramG2_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_paramG2_zero_v1_zero`,
  `Papers.arxiv_2305_16050.partial2_deriv_coupling_phi4CoupledFreeEnergy_zero`.
* `Papers.arxiv_2305_16050.deriv_coupling_paramG3_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_paramG4_zero` (`Fig. 10`).

## Source correspondence

Formalizes the first-order `V₁`-differentiation of `W` in Appendix C
(`sec:appendix_concreteExample`, `Fig. 10`, `fig:derivative-first-order-w`) of
`Paper.tex` (arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

section PerturbativeGreensFunctions

variable {p : ℕ}

theorem coupledPosDomain_slice_mem {k : ℕ} {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    ((0 : ℝ), z) ∈ coupledPosDomain k N V₄ :=
  zero_prod_subset_coupledPosDomain k hN V₄ ⟨rfl, hz⟩

theorem dE_slice_of_paramSpace {F : ParamSpace p → ℝ} {V₂ : SymMat p}
    (hF : ∀ w₁ : FieldSpace p, DifferentiableAt ℝ F (w₁, V₂)) (a : Fin p) (w₁ : FieldSpace p) :
    partial1 F a (w₁, V₂) = dE (fun u₁ ↦ F (u₁, V₂)) a w₁ := by
  have hι : HasFDerivAt (fun u₁ : FieldSpace p ↦ (u₁, V₂))
      (ContinuousLinearMap.inl ℝ (FieldSpace p) (SymMat p)) w₁ :=
    (hasFDerivAt_id w₁).prodMk (hasFDerivAt_const V₂ w₁)
  rw [partial1_def, dE_def]
  change fderiv ℝ F (w₁, V₂) (eVec a, 0) = fderiv ℝ (F ∘ fun u₁ ↦ (u₁, V₂)) w₁ (eVec a)
  rw [((hF w₁).hasFDerivAt.comp w₁ hι).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

theorem paramG2_slice_of_paramSpace {F : ParamSpace p → ℝ} {V₂ : SymMat p}
    (hF : ContDiffOn ℝ 2 F (posDefNegDomain p))
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) (w₁ : FieldSpace p) :
    paramG2 F (w₁, V₂) a b = dE (dE (fun u₁ ↦ F (u₁, V₂)) a) b w₁ := by
  have hA : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef := (mem_posDefNegDomain_iff (0, V₂)).mp hV₂
  have hmem (u₁ : FieldSpace p) : (u₁, V₂) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (u₁, V₂)).mpr hA
  have hp1_diff (u₁ : FieldSpace p) : DifferentiableAt ℝ (partial1 F a) (u₁, V₂) :=
    ((contDiffOn_partial1 (isOpen_posDefNegDomain p) (m := 1) hF a).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (hmem u₁))).differentiableAt one_ne_zero
  have heq : (fun u₁ ↦ partial1 F a (u₁, V₂)) = dE (fun u₁ ↦ F (u₁, V₂)) a := funext fun u₁ ↦
    dE_slice_of_paramSpace (fun y ↦ ((hF.contDiffAt ((isOpen_posDefNegDomain p).mem_nhds
      (hmem y))).differentiableAt (by norm_num))) a u₁
  rw [paramG2_def, dE_slice_of_paramSpace hp1_diff b w₁, heq]

theorem paramG3_slice_of_paramSpace {F : ParamSpace p → ℝ} {V₂ : SymMat p}
    (hF : ContDiffOn ℝ 3 F (posDefNegDomain p))
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c : Fin p) (w₁ : FieldSpace p) :
    paramG3 F (w₁, V₂) a b c = dE (dE (dE (fun u₁ ↦ F (u₁, V₂)) a) b) c w₁ := by
  have hA : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef := (mem_posDefNegDomain_iff (0, V₂)).mp hV₂
  have hmem (u₁ : FieldSpace p) : (u₁, V₂) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (u₁, V₂)).mpr hA
  have hp2_diff (u₁ : FieldSpace p) : DifferentiableAt ℝ (fun w ↦ paramG2 F w a b) (u₁, V₂) :=
    ((contDiffOn_paramG2 (isOpen_posDefNegDomain p) (m := 1) hF a b).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (hmem u₁))).differentiableAt one_ne_zero
  have heq : (fun u₁ ↦ paramG2 F (u₁, V₂) a b) = dE (dE (fun u₁ ↦ F (u₁, V₂)) a) b :=
    funext (paramG2_slice_of_paramSpace (hF.of_le (by norm_num)) hV₂ a b)
  rw [paramG3_def, dE_slice_of_paramSpace hp2_diff c w₁, heq]

theorem paramG4_slice_of_paramSpace {F : ParamSpace p → ℝ} {V₂ : SymMat p}
    (hF : ContDiffOn ℝ 4 F (posDefNegDomain p))
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) (w₁ : FieldSpace p) :
    paramG4 F (w₁, V₂) a b c d =
      dE (dE (dE (dE (fun u₁ ↦ F (u₁, V₂)) a) b) c) d w₁ := by
  have hA : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef := (mem_posDefNegDomain_iff (0, V₂)).mp hV₂
  have hmem (u₁ : FieldSpace p) : (u₁, V₂) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (u₁, V₂)).mpr hA
  have hp3_diff (u₁ : FieldSpace p) :
      DifferentiableAt ℝ (fun w ↦ paramG3 F w a b c) (u₁, V₂) :=
    ((contDiffOn_paramG3 (isOpen_posDefNegDomain p) (m := 1) hF a b c).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (hmem u₁))).differentiableAt one_ne_zero
  have heq : (fun u₁ ↦ paramG3 F (u₁, V₂) a b c) =
      dE (dE (dE (fun u₁ ↦ F (u₁, V₂)) a) b) c :=
    funext (paramG3_slice_of_paramSpace (hF.of_le (by norm_num)) hV₂ a b c)
  rw [paramG4_def, dE_slice_of_paramSpace hp3_diff d w₁, heq]

theorem differentiable_mu (G₀ : Matrix (Fin p) (Fin p) ℝ) (c : Fin p) :
    Differentiable ℝ (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) := by
  let L : FieldSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj c).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) G₀)
  have hL : (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) = L := by
    ext u; simp [L, Matrix.toEuclideanCLM_apply]
  rw [hL]; exact L.differentiable

theorem contDiff_mu {r : ℕ∞ω} (G₀ : Matrix (Fin p) (Fin p) ℝ) (c : Fin p) :
    ContDiff ℝ r (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) := by
  let L : FieldSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj c).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) G₀)
  have hL : (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) = L := by
    ext u; simp [L, Matrix.toEuclideanCLM_apply]
  rw [hL]; exact L.contDiff

theorem dE_mu (G₀ : Matrix (Fin p) (Fin p) ℝ) (c a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ (G₀.toEuclideanLin u) c) a w₁ = G₀ c a := by
  let L : FieldSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj c).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) G₀)
  have hL : (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) = L := by
    ext u; simp [L, Matrix.toEuclideanCLM_apply]
  rw [hL, dE_def, L.fderiv]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) G₀ (eVec a)) c = G₀ c a
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp_rw [eVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj]) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  simp

theorem dE_mu_symm {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (c a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u) c) a w₁ =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c := by
  rw [dE_mu]
  have hsymm := invG_symm hV₂ c a
  simpa [invG_def] using hsymm

theorem dE_const_field (c : ℝ) (a : Fin p) (w₁ : FieldSpace p) :
    dE (fun _ ↦ c) a w₁ = 0 := by
  simp only [dE_def, fderiv_const_apply, zero_apply]

theorem dE_add_const {f : FieldSpace p → ℝ} (c : ℝ) {w₁ : FieldSpace p}
    (hf : DifferentiableAt ℝ f w₁) (a : Fin p) :
    dE (fun u ↦ f u + c) a w₁ = dE f a w₁ := by
  rw [dE_add (f := f) (g := fun _ ↦ c) hf (differentiableAt_const c), dE_const_field, add_zero]

theorem dE_sum_field {ι : Type*} (s : Finset ι) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ ∑ i ∈ s, f i u) a w₁ = ∑ i ∈ s, dE (f i) a w₁ := by
  simp only [dE_def, fderiv_fun_sum (fun i hi ↦ (hf i hi) w₁), sum_apply]

theorem dE_sum4 (f : Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ b c d e, Differentiable ℝ (f b c d e)) (a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, f b c d e u) a w₁ =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, dE (f b c d e) a w₁ := by
  rw [dE_sum_field _ _ (fun b _ ↦ Differentiable.fun_sum fun c _ ↦
    Differentiable.fun_sum fun d _ ↦ Differentiable.fun_sum fun e _ ↦ hf b c d e)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dE_sum_field _ _ (fun c _ ↦ Differentiable.fun_sum fun d _ ↦
    Differentiable.fun_sum fun e _ ↦ hf b c d e)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [dE_sum_field _ _ (fun d _ ↦ Differentiable.fun_sum fun e _ ↦ hf b c d e)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact dE_sum_field _ _ (fun e _ ↦ hf b c d e) a w₁

theorem dE_mu_symm' {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (c a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ (G₀.toEuclideanLin u) c) a w₁ = G₀ a c := by
  rw [dE_mu]; exact hG₀.apply a c

theorem dE_mu2 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (c₁ c₂ a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂) a w₁ =
      G₀ a c₁ * (G₀.toEuclideanLin w₁) c₂ + (G₀.toEuclideanLin w₁) c₁ * G₀ a c₂ := by
  rw [dE_mul ((differentiable_mu G₀ c₁) w₁) ((differentiable_mu G₀ c₂) w₁),
    dE_mu_symm' hG₀ c₁ a w₁, dE_mu_symm' hG₀ c₂ a w₁]

theorem dE_mu3 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (c₁ c₂ c₃ a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂ *
        (G₀.toEuclideanLin u) c₃) a w₁ =
      G₀ a c₁ * (G₀.toEuclideanLin w₁) c₂ * (G₀.toEuclideanLin w₁) c₃ +
        (G₀.toEuclideanLin w₁) c₁ * G₀ a c₂ * (G₀.toEuclideanLin w₁) c₃ +
        (G₀.toEuclideanLin w₁) c₁ * (G₀.toEuclideanLin w₁) c₂ * G₀ a c₃ := by
  have hd12 : DifferentiableAt ℝ (fun u ↦
      (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂) w₁ :=
    ((differentiable_mu G₀ c₁) w₁).mul ((differentiable_mu G₀ c₂) w₁)
  rw [dE_mul hd12 ((differentiable_mu G₀ c₃) w₁), dE_mu2 hG₀ c₁ c₂ a w₁, dE_mu_symm' hG₀ c₃ a w₁]
  ring

theorem dE_mu4 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (c₁ c₂ c₃ c₄ a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂ *
        (G₀.toEuclideanLin u) c₃ * (G₀.toEuclideanLin u) c₄) a w₁ =
      G₀ a c₁ * (G₀.toEuclideanLin w₁) c₂ * (G₀.toEuclideanLin w₁) c₃ *
          (G₀.toEuclideanLin w₁) c₄ +
        (G₀.toEuclideanLin w₁) c₁ * G₀ a c₂ * (G₀.toEuclideanLin w₁) c₃ *
          (G₀.toEuclideanLin w₁) c₄ +
        (G₀.toEuclideanLin w₁) c₁ * (G₀.toEuclideanLin w₁) c₂ * G₀ a c₃ *
          (G₀.toEuclideanLin w₁) c₄ +
        (G₀.toEuclideanLin w₁) c₁ * (G₀.toEuclideanLin w₁) c₂ * (G₀.toEuclideanLin w₁) c₃ *
          G₀ a c₄ := by
  have hd123 : DifferentiableAt ℝ (fun u ↦
      (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂ * (G₀.toEuclideanLin u) c₃) w₁ :=
    (((differentiable_mu G₀ c₁) w₁).mul ((differentiable_mu G₀ c₂) w₁)).mul
      ((differentiable_mu G₀ c₃) w₁)
  rw [dE_mul hd123 ((differentiable_mu G₀ c₄) w₁), dE_mu3 hG₀ c₁ c₂ c₃ a w₁,
    dE_mu_symm' hG₀ c₄ a w₁]
  ring

theorem invG_isSymm {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) :
    (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.IsSymm :=
  funext₂ fun a b ↦ by simpa [invG_def] using invG_symm hV₂ b a

theorem dE_sum4_const_mul {f : Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ}
    (c : Fin p → Fin p → Fin p → Fin p → ℝ)
    (hf : ∀ b₁ b₂ b₃ b₄, Differentiable ℝ (f b₁ b₂ b₃ b₄)) (a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ ∑ b₁ : Fin p, ∑ b₂ : Fin p, ∑ b₃ : Fin p, ∑ b₄ : Fin p,
        c b₁ b₂ b₃ b₄ * f b₁ b₂ b₃ b₄ u) a w₁ =
      ∑ b₁ : Fin p, ∑ b₂ : Fin p, ∑ b₃ : Fin p, ∑ b₄ : Fin p,
        c b₁ b₂ b₃ b₄ * dE (f b₁ b₂ b₃ b₄) a w₁ := by
  have hs := dE_sum4 (fun b₁ b₂ b₃ b₄ u ↦ c b₁ b₂ b₃ b₄ * f b₁ b₂ b₃ b₄ u)
    (fun b₁ b₂ b₃ b₄ ↦ Differentiable.const_mul (hf b₁ b₂ b₃ b₄) _) a w₁
  rw [hs]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
    Finset.sum_congr rfl fun b₃ _ ↦ Finset.sum_congr rfl fun b₄ _ ↦ ?_
  exact dE_const_mul _ _ a w₁

theorem differentiable_mu2 (G₀ : Matrix (Fin p) (Fin p) ℝ) (c₁ c₂ : Fin p) :
    Differentiable ℝ (fun u : FieldSpace p ↦
      (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂) :=
  (differentiable_mu G₀ c₁).fun_mul (differentiable_mu G₀ c₂)

theorem differentiable_mu3 (G₀ : Matrix (Fin p) (Fin p) ℝ) (c₁ c₂ c₃ : Fin p) :
    Differentiable ℝ (fun u : FieldSpace p ↦
      (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂ * (G₀.toEuclideanLin u) c₃) :=
  (differentiable_mu2 G₀ c₁ c₂).fun_mul (differentiable_mu G₀ c₃)

theorem differentiable_mu4 (G₀ : Matrix (Fin p) (Fin p) ℝ) (c₁ c₂ c₃ c₄ : Fin p) :
    Differentiable ℝ (fun u : FieldSpace p ↦
      (G₀.toEuclideanLin u) c₁ * (G₀.toEuclideanLin u) c₂ *
        (G₀.toEuclideanLin u) c₃ * (G₀.toEuclideanLin u) c₄) :=
  (differentiable_mu3 G₀ c₁ c₂ c₃).fun_mul (differentiable_mu G₀ c₄)

private lemma dE_firstOrder_terms {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (hG₀ : G₀.IsSymm)
    (a : Fin p) (w₁ : FieldSpace p) :
    let μ := G₀.toEuclideanLin w₁
    let F1 : FieldSpace p → ℝ := fun u₁ ↦ (1 / 24 : ℝ) *
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        V₄ b c d e * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c *
          (G₀.toEuclideanLin u₁) d * (G₀.toEuclideanLin u₁) e)
    let F2 : FieldSpace p → ℝ := fun u₁ ↦ (1 / 4 : ℝ) *
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        (V₄ b c d e * G₀ d e) * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c)
    let c3 : ℝ := (1 / 8 : ℝ) *
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, V₄ b c d e * G₀ b c * G₀ d e
    dE (fun u₁ ↦ F1 u₁ + F2 u₁ + c3) a w₁ =
      (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * μ d * μ e +
        (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * G₀ d e := by
  dsimp only
  have hd_s1 : Differentiable ℝ (fun u₁ ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
      V₄ b c d e * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c *
        (G₀.toEuclideanLin u₁) d * (G₀.toEuclideanLin u₁) e)) :=
    Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦ Differentiable.fun_sum fun e _ ↦
      (differentiable_mu4 G₀ b c d e).const_mul _
  have hd_s2 : Differentiable ℝ (fun u₁ ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
      (V₄ b c d e * G₀ d e) * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c)) :=
    Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦ Differentiable.fun_sum fun e _ ↦
      (differentiable_mu2 G₀ b c).const_mul _
  have hQ := hd_s1.const_mul (1 / 24 : ℝ)
  have hT2 := hd_s2.const_mul (1 / 4 : ℝ)
  rw [dE_add_const _ ((hQ w₁).fun_add (hT2 w₁)) a, dE_add (hQ w₁) (hT2 w₁)]
  have hdQ :
      dE (fun u₁ ↦ (1 / 24 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          V₄ b c d e * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c *
            (G₀.toEuclideanLin u₁) d * (G₀.toEuclideanLin u₁) e)) a w₁ =
        (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * (G₀.toEuclideanLin w₁) c *
            (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e := by
    rw [dE_const_mul]
    have hstep :
        dE (fun u₁ ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            V₄ b c d e * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c *
              (G₀.toEuclideanLin u₁) d * (G₀.toEuclideanLin u₁) e)) a w₁ =
          sum4V V₄ (fun b c d e ↦
            G₀ a b * (G₀.toEuclideanLin w₁) c * (G₀.toEuclideanLin w₁) d *
                (G₀.toEuclideanLin w₁) e +
              (G₀.toEuclideanLin w₁) b * G₀ a c * (G₀.toEuclideanLin w₁) d *
                (G₀.toEuclideanLin w₁) e +
              (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c * G₀ a d *
                (G₀.toEuclideanLin w₁) e +
              (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
                (G₀.toEuclideanLin w₁) d * G₀ a e) := by
      rw [dE_sum4_const_mul V₄ (fun b c d e ↦ differentiable_mu4 G₀ b c d e) a w₁, sum4V_def]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [dE_mu4 hG₀ b c d e a w₁]
    rw [hstep, sum4V_add, sum4V_add, sum4V_add]
    have t1 : sum4V V₄ (fun b c d e ↦
        (G₀.toEuclideanLin w₁) b * G₀ a c * (G₀.toEuclideanLin w₁) d *
          (G₀.toEuclideanLin w₁) e) =
        sum4V V₄ (fun b c d e ↦ G₀ a b * (G₀.toEuclideanLin w₁) c *
          (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) :=
      calc sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * G₀ a c *
            (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e)
          = sum4V V₄ (fun b c d e ↦ G₀ a c * (G₀.toEuclideanLin w₁) b *
              (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) :=
            sum4V_congr fun _ _ _ _ ↦ by ring
        _ = _ := sum4V_swap01 hV₄ _
    have t2 : sum4V V₄ (fun b c d e ↦
        (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c * G₀ a d *
          (G₀.toEuclideanLin w₁) e) =
        sum4V V₄ (fun b c d e ↦ G₀ a b * (G₀.toEuclideanLin w₁) c *
          (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) :=
      calc sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
            G₀ a d * (G₀.toEuclideanLin w₁) e)
          = sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * G₀ a d *
              (G₀.toEuclideanLin w₁) c * (G₀.toEuclideanLin w₁) e) :=
            sum4V_congr fun _ _ _ _ ↦ by ring
        _ = sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * G₀ a c *
              (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) := sum4V_swap12 hV₄ _
        _ = _ := t1
    have t3 : sum4V V₄ (fun b c d e ↦
        (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
          (G₀.toEuclideanLin w₁) d * G₀ a e) =
        sum4V V₄ (fun b c d e ↦ G₀ a b * (G₀.toEuclideanLin w₁) c *
          (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) :=
      calc sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
            (G₀.toEuclideanLin w₁) d * G₀ a e)
          = sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
              G₀ a e * (G₀.toEuclideanLin w₁) d) := sum4V_congr fun _ _ _ _ ↦ by ring
        _ = sum4V V₄ (fun b c d e ↦ (G₀.toEuclideanLin w₁) b * (G₀.toEuclideanLin w₁) c *
              G₀ a d * (G₀.toEuclideanLin w₁) e) := sum4V_swap23 hV₄ _
        _ = _ := t2
    rw [t1, t2, t3, sum4V_def]
    calc (1 / 24 : ℝ) * ((_ + _ + _ + _) : ℝ)
        = (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            V₄ b c d e * (G₀ a b * (G₀.toEuclideanLin w₁) c *
              (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e) := by ring
      _ = _ := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdT2 :
      dE (fun u₁ ↦ (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          (V₄ b c d e * G₀ d e) * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c)) a w₁ =
        (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * (G₀.toEuclideanLin w₁) c * G₀ d e := by
    rw [dE_const_mul]
    have hstep :
        dE (fun u₁ ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            (V₄ b c d e * G₀ d e) * ((G₀.toEuclideanLin u₁) b * (G₀.toEuclideanLin u₁) c)) a w₁ =
          sum4V V₄ (fun b c d e ↦
            G₀ d e * (G₀ a b * (G₀.toEuclideanLin w₁) c +
              (G₀.toEuclideanLin w₁) b * G₀ a c)) := by
      rw [dE_sum4_const_mul (fun b c d e ↦ V₄ b c d e * G₀ d e)
        (fun b c _ _ ↦ differentiable_mu2 G₀ b c) a w₁, sum4V_def]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [dE_mu2 hG₀ b c a w₁]; ring
    rw [hstep]
    have hsplit :
        sum4V V₄ (fun b c d e ↦
            G₀ d e * (G₀ a b * (G₀.toEuclideanLin w₁) c + (G₀.toEuclideanLin w₁) b * G₀ a c)) =
          sum4V V₄ (fun b c d e ↦ G₀ d e * G₀ a b * (G₀.toEuclideanLin w₁) c) +
            sum4V V₄ (fun b c d e ↦ G₀ d e * (G₀.toEuclideanLin w₁) b * G₀ a c) := by
      rw [← sum4V_add]; exact sum4V_congr fun _ _ _ _ ↦ by ring
    have t1 : sum4V V₄ (fun b c d e ↦ G₀ d e * (G₀.toEuclideanLin w₁) b * G₀ a c) =
        sum4V V₄ (fun b c d e ↦ G₀ d e * G₀ a b * (G₀.toEuclideanLin w₁) c) :=
      calc sum4V V₄ (fun b c d e ↦ G₀ d e * (G₀.toEuclideanLin w₁) b * G₀ a c)
          = sum4V V₄ (fun b c d e ↦ G₀ d e * G₀ a c * (G₀.toEuclideanLin w₁) b) :=
            sum4V_congr fun _ _ _ _ ↦ by ring
        _ = _ := sum4V_swap01 hV₄ _
    rw [hsplit, t1, sum4V_def]
    calc (1 / 4 : ℝ) * ((_ + _) : ℝ)
        = (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            V₄ b c d e * (G₀ d e * G₀ a b * (G₀.toEuclideanLin w₁) c) := by ring
      _ = _ := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdQ, hdT2]

private lemma dE_firstOrder_slice {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a : Fin p) (w₁ : FieldSpace p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin w₁
    dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) a w₁ =
      (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * μ d * μ e +
        (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * G₀ d e := by
  have heq : (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) =
      fun u₁ ↦
        (1 / 24 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            V₄ b c d e * (((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) b *
              ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) c *
              ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) d *
              ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) e) +
          (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            (V₄ b c d e * (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ d e) *
              (((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) b *
                ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) c) +
          (1 / 8 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
            V₄ b c d e * (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ b c *
              (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ d e := by
    ext u₁
    have hz : (u₁, V₂) ∈ posDefNegDomain p :=
      (mem_posDefNegDomain_iff (u₁, V₂)).mpr ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂)
    rw [phi4Expect_quartic_gaussian hV₄ hz]
    simp only [phi4Quartic_def]
    congr 1; congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact dE_firstOrder_terms hV₄ _ (invG_isSymm hV₂) a w₁

/-- Smoothness of the Gaussian quartic expectation on `posDefNegDomain p`. -/
theorem contDiffOn_phi4Expect_quartic (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ContDiffOn ℝ ∞ (fun w : ParamSpace p ↦ phi4Expect 0 w (phi4Quartic V₄))
      (posDefNegDomain p) :=
  contDiffOn_phi4Expect isRepulsive4Tensor_zero (hasPolyGrowth_phi4Quartic V₄).1
    (hasPolyGrowth_phi4Quartic V₄).2

/-- Smoothness of the Gaussian quartic variance on `posDefNegDomain p`. -/
theorem contDiffOn_phi4Expect_quartic_var (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ContDiffOn ℝ ∞
      (fun w : ParamSpace p ↦
        phi4Expect 0 w (fun x ↦ phi4Quartic V₄ x ^ 2) - (phi4Expect 0 w (phi4Quartic V₄)) ^ 2)
      (posDefNegDomain p) := by
  have h2 := hasPolyGrowth_mul (hasPolyGrowth_phi4Quartic V₄) (hasPolyGrowth_phi4Quartic V₄)
  have hcd2 : ContDiffOn ℝ ∞
      (fun w : ParamSpace p ↦ phi4Expect 0 w (fun x ↦ phi4Quartic V₄ x ^ 2))
      (posDefNegDomain p) := by
    simpa [sq] using contDiffOn_phi4Expect isRepulsive4Tensor_zero h2.1 h2.2
  exact hcd2.sub ((contDiffOn_phi4Expect_quartic V₄).pow 2)

theorem deriv_coupling_eventuallyEq_phi4Expect {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) :
    (fun w ↦ deriv (fun t ↦ phi4CoupledFreeEnergy k N V₄ (t, w)) 0) =ᶠ[𝓝 z]
      fun w ↦ phi4Expect 0 w (phi4Quartic V₄) := by
  filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz] with w hw
  exact deriv_coupling_phi4CoupledFreeEnergy_zero hk hN V₄ hw

/-- First-order `ε`-derivative of `paramG1` at `ε = 0` for general source `z = (V₁, V₂)`. -/
theorem deriv_coupling_paramG1_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a : Fin p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    deriv (fun ε : ℝ ↦ paramG1 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) z a) 0 =
      (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * μ d * μ e +
        (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          G₀ a b * V₄ b c d e * μ c * G₀ d e := by
  have hk1 : 1 ≤ k := by omega
  have hcomm := deriv_slice_paramG1_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hz) a
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  have hdiff (w₁ : FieldSpace p) :
      DifferentiableAt ℝ (fun w ↦ phi4Expect 0 w (phi4Quartic V₄)) (w₁, z.2) := by
    have hm : (w₁, z.2) ∈ posDefNegDomain p :=
      (mem_posDefNegDomain_iff (w₁, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
    exact ((contDiffOn_phi4Expect_quartic V₄).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hm)).differentiableAt (by simp)
  rw [hcomm, paramG1_def,
    partial1_congr_of_eventuallyEq (deriv_coupling_eventuallyEq_phi4Expect hk1 hN V₄ hz) a,
    dE_slice_of_paramSpace hdiff a z.1]
  exact dE_firstOrder_slice hV₄ hz0 a z.1

/-- At `V₁ = 0`, the first-order `ε`-derivative of `paramG1` vanishes. -/
theorem deriv_coupling_paramG1_zero_v1_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a : Fin p) :
    deriv (fun ε : ℝ ↦ paramG1 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a) 0 =
      0 := by
  rw [deriv_coupling_paramG1_zero hk hN hV₄ hV₂ a]
  simp

private lemma dE2_firstOrder_terms {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (hG₀ : G₀.IsSymm)
    (a b : Fin p) (w₁ : FieldSpace p) :
    dE (fun u₁ ↦
        (1 / 6 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            (G₀ a c * V₄ c d e f) * ((G₀.toEuclideanLin u₁) d *
              (G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f) +
          (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            (G₀ a c * V₄ c d e f * G₀ e f) * (G₀.toEuclideanLin u₁) d) b w₁ =
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f *
            (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f +
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * G₀ e f := by
  have hd_mu (i : Fin p) : Differentiable ℝ (fun u ↦ (G₀.toEuclideanLin u) i) :=
    differentiable_mu G₀ i
  have hdH1 : Differentiable ℝ (fun u₁ ↦
      (1 / 6 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        (G₀ a c * V₄ c d e f) * ((G₀.toEuclideanLin u₁) d *
          (G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f)) :=
    Differentiable.const_mul (Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦ Differentiable.fun_sum fun e _ ↦
      Differentiable.fun_sum fun f _ ↦ (differentiable_mu3 G₀ d e f).const_mul _) _
  have hdH2 : Differentiable ℝ (fun u₁ ↦
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        (G₀ a c * V₄ c d e f * G₀ e f) * (G₀.toEuclideanLin u₁) d) :=
    Differentiable.const_mul (Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦ Differentiable.fun_sum fun e _ ↦
      Differentiable.fun_sum fun f _ ↦ (hd_mu d).const_mul _) _
  rw [dE_add (hdH1 w₁) (hdH2 w₁)]
  have h1 :
      dE (fun u₁ ↦ (1 / 6 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          (G₀ a c * V₄ c d e f) * ((G₀.toEuclideanLin u₁) d *
            (G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f)) b w₁ =
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f *
            (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f := by
    rw [dE_const_mul]
    have hs :
        dE (fun u₁ ↦ ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            (G₀ a c * V₄ c d e f) * ((G₀.toEuclideanLin u₁) d *
              (G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f)) b w₁ =
          sum4V V₄ (fun c d e f ↦
            G₀ a c * (G₀ b d * (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f +
              (G₀.toEuclideanLin w₁) d * G₀ b e * (G₀.toEuclideanLin w₁) f +
              (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e * G₀ b f)) := by
      rw [dE_sum4_const_mul (fun c d e f ↦ G₀ a c * V₄ c d e f)
        (fun _ d e f ↦ differentiable_mu3 G₀ d e f) b w₁, sum4V_def]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      rw [dE_mu3 hG₀ d e f b w₁]; ring
    rw [hs]
    have hsp :
        sum4V V₄ (fun c d e f ↦
            G₀ a c * (G₀ b d * (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f +
              (G₀.toEuclideanLin w₁) d * G₀ b e * (G₀.toEuclideanLin w₁) f +
              (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e * G₀ b f)) =
          sum4V V₄ (fun c d e f ↦ G₀ a c * G₀ b d * (G₀.toEuclideanLin w₁) e *
              (G₀.toEuclideanLin w₁) f) +
            sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d * G₀ b e *
              (G₀.toEuclideanLin w₁) f) +
            sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d *
              (G₀.toEuclideanLin w₁) e * G₀ b f) := by
      rw [← sum4V_add, ← sum4V_add]; exact sum4V_congr fun _ _ _ _ ↦ by ring
    have t1 : sum4V V₄ (fun c d e f ↦
        G₀ a c * (G₀.toEuclideanLin w₁) d * G₀ b e * (G₀.toEuclideanLin w₁) f) =
        sum4V V₄ (fun c d e f ↦
          G₀ a c * G₀ b d * (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f) :=
      calc sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d * G₀ b e *
            (G₀.toEuclideanLin w₁) f)
          = sum4V V₄ (fun c d e f ↦ G₀ a c * G₀ b e * (G₀.toEuclideanLin w₁) d *
              (G₀.toEuclideanLin w₁) f) := sum4V_congr fun _ _ _ _ ↦ by ring
        _ = _ := sum4V_swap12 hV₄ _
    have t2 : sum4V V₄ (fun c d e f ↦
        G₀ a c * (G₀.toEuclideanLin w₁) d * (G₀.toEuclideanLin w₁) e * G₀ b f) =
        sum4V V₄ (fun c d e f ↦
          G₀ a c * G₀ b d * (G₀.toEuclideanLin w₁) e * (G₀.toEuclideanLin w₁) f) :=
      calc sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d *
            (G₀.toEuclideanLin w₁) e * G₀ b f)
          = sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d * G₀ b f *
              (G₀.toEuclideanLin w₁) e) := sum4V_congr fun _ _ _ _ ↦ by ring
        _ = sum4V V₄ (fun c d e f ↦ G₀ a c * (G₀.toEuclideanLin w₁) d * G₀ b e *
              (G₀.toEuclideanLin w₁) f) := sum4V_swap23 hV₄ _
        _ = _ := t1
    rw [hsp, t1, t2, sum4V_def]
    calc (1 / 6 : ℝ) * ((_ + _ + _) : ℝ)
        = (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            V₄ c d e f * (G₀ a c * G₀ b d * (G₀.toEuclideanLin w₁) e *
              (G₀.toEuclideanLin w₁) f) := by ring
      _ = _ := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      dE (fun u₁ ↦ (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          (G₀ a c * V₄ c d e f * G₀ e f) * (G₀.toEuclideanLin u₁) d) b w₁ =
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * G₀ e f := by
    rw [dE_const_mul]; congr 1
    rw [dE_sum4_const_mul (fun c d e f ↦ G₀ a c * V₄ c d e f * G₀ e f)
      (fun _ d _ _ ↦ hd_mu d) b w₁]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [dE_mu_symm' hG₀ d b w₁]; ring
  rw [h1, h2]

private lemma dE2_firstOrder_slice {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) (w₁ : FieldSpace p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin w₁
    dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) a) b w₁ =
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * μ e * μ f +
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * G₀ e f := by
  have heq : dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) a =
      fun u₁ ↦
        (1 / 6 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c * V₄ c d e f) *
              (((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) d *
                ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) e *
                ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) f) +
          (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
            ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c * V₄ c d e f *
              (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ e f) *
              ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) d := by
    ext u₁; rw [dE_firstOrder_slice hV₄ hV₂ a u₁]; congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact dE2_firstOrder_terms hV₄ _ (invG_isSymm hV₂) a b w₁

theorem paramG2_congr_of_eventuallyEq {f g : ParamSpace p → ℝ} {z : ParamSpace p}
    (h : f =ᶠ[𝓝 z] g) (a b : Fin p) :
    paramG2 f z a b = paramG2 g z a b := by
  simp only [paramG2_def]
  exact partial1_congr_of_eventuallyEq (h.eventuallyEq_nhds.mono fun _ hw ↦
    partial1_congr_of_eventuallyEq hw a) b

theorem paramG3_congr_of_eventuallyEq {f g : ParamSpace p → ℝ} {z : ParamSpace p}
    (h : f =ᶠ[𝓝 z] g) (a b c : Fin p) :
    paramG3 f z a b c = paramG3 g z a b c := by
  simp only [paramG3_def]
  exact partial1_congr_of_eventuallyEq (h.eventuallyEq_nhds.mono fun _ hw ↦
    paramG2_congr_of_eventuallyEq hw a b) c

theorem paramG4_congr_of_eventuallyEq {f g : ParamSpace p → ℝ} {z : ParamSpace p}
    (h : f =ᶠ[𝓝 z] g) (a b c d : Fin p) :
    paramG4 f z a b c d = paramG4 g z a b c d := by
  simp only [paramG4_def]
  exact partial1_congr_of_eventuallyEq (h.eventuallyEq_nhds.mono fun _ hw ↦
    paramG3_congr_of_eventuallyEq hw a b c) d

/-- First-order `ε`-derivative of `paramG2` at `ε = 0` for general source `z = (V₁, V₂)`. -/
theorem deriv_coupling_paramG2_zero {k : ℕ} (hk : 3 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    deriv (fun ε : ℝ ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) z a b) 0 =
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * μ e * μ f +
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          G₀ a c * G₀ b d * V₄ c d e f * G₀ e f := by
  have hk1 : 1 ≤ k := by omega
  have hcomm := deriv_slice_paramG2_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hz) a b
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  rw [hcomm,
    paramG2_congr_of_eventuallyEq (deriv_coupling_eventuallyEq_phi4Expect hk1 hN V₄ hz) a b,
    paramG2_slice_of_paramSpace ((contDiffOn_phi4Expect_quartic V₄).of_le (by simp)) hz0 a b z.1]
  exact dE2_firstOrder_slice hV₄ hz0 a b z.1

/-- At `V₁ = 0`, the first-order `ε`-derivative of `paramG2` equals the 1-loop tadpole
correction `(1/2) ∑ G₀ G₀ V₄ G₀`. -/
theorem deriv_coupling_paramG2_zero_v1_zero {k : ℕ} (hk : 3 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun ε : ℝ ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b) 0 =
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        G₀ a c * G₀ b d * V₄ c d e f * G₀ e f := by
  rw [deriv_coupling_paramG2_zero hk hN hV₄ hV₂ a b]; simp

/-- First-order `ε`-derivative of `partial2 W_k` at `ε = 0` for general source `z = (V₁, V₂)`. -/
theorem partial2_deriv_coupling_phi4CoupledFreeEnergy_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    deriv (fun ε : ℝ ↦ partial2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a b z) 0 =
      partial2 (fun w ↦ phi4Expect 0 w (phi4Quartic V₄)) a b z := by
  have hk1 : 1 ≤ k := by omega
  have hcomm := deriv_slice_partial2_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hz) a b
  exact hcomm.trans (partial2_congr_of_eventuallyEq
    (deriv_coupling_eventuallyEq_phi4Expect hk1 hN V₄ hz) a b)

private lemma dE3_firstOrder_terms {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (hG₀ : G₀.IsSymm)
    (a b c : Fin p) (w₁ : FieldSpace p) :
    dE (fun u₁ ↦
        (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            (G₀ a e * G₀ b f * V₄ e f g h) *
              ((G₀.toEuclideanLin u₁) g * (G₀.toEuclideanLin u₁) h) +
          (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            G₀ a e * G₀ b f * V₄ e f g h * G₀ g h) c w₁ =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        G₀ a e * G₀ b f * G₀ c g * V₄ e f g h * (G₀.toEuclideanLin w₁) h := by
  have hdH1 : Differentiable ℝ (fun u₁ ↦
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        (G₀ a e * G₀ b f * V₄ e f g h) *
          ((G₀.toEuclideanLin u₁) g * (G₀.toEuclideanLin u₁) h)) :=
    Differentiable.const_mul (Differentiable.fun_sum fun e _ ↦
      Differentiable.fun_sum fun f _ ↦ Differentiable.fun_sum fun g _ ↦
      Differentiable.fun_sum fun h _ ↦ (differentiable_mu2 G₀ g h).const_mul _) _
  rw [dE_add_const _ (hdH1 w₁) c, dE_const_mul]
  have hs :
      dE (fun u₁ ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          (G₀ a e * G₀ b f * V₄ e f g h) *
            ((G₀.toEuclideanLin u₁) g * (G₀.toEuclideanLin u₁) h)) c w₁ =
        sum4V V₄ (fun e f g h ↦
          (G₀ a e * G₀ b f) * (G₀ c g * (G₀.toEuclideanLin w₁) h +
            (G₀.toEuclideanLin w₁) g * G₀ c h)) := by
    rw [dE_sum4_const_mul (fun e f g h ↦ G₀ a e * G₀ b f * V₄ e f g h)
      (fun _ _ g h ↦ differentiable_mu2 G₀ g h) c w₁, sum4V_def]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [dE_mu2 hG₀ g h c w₁]; ring
  rw [hs]
  have hsp :
      sum4V V₄ (fun e f g h ↦
          (G₀ a e * G₀ b f) * (G₀ c g * (G₀.toEuclideanLin w₁) h +
            (G₀.toEuclideanLin w₁) g * G₀ c h)) =
        sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * G₀ c g * (G₀.toEuclideanLin w₁) h) +
          sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * (G₀.toEuclideanLin w₁) g * G₀ c h) := by
    rw [← sum4V_add]; exact sum4V_congr fun _ _ _ _ ↦ by ring
  have t1 : sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * (G₀.toEuclideanLin w₁) g * G₀ c h) =
      sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * G₀ c g * (G₀.toEuclideanLin w₁) h) :=
    calc sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * (G₀.toEuclideanLin w₁) g * G₀ c h)
        = sum4V V₄ (fun e f g h ↦ G₀ a e * G₀ b f * G₀ c h * (G₀.toEuclideanLin w₁) g) :=
          sum4V_congr fun _ _ _ _ ↦ by ring
      _ = _ := sum4V_swap23 hV₄ _
  rw [hsp, t1, sum4V_def]
  calc (1 / 2 : ℝ) * ((_ + _) : ℝ)
      = ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ e f g h * (G₀ a e * G₀ b f * G₀ c g * (G₀.toEuclideanLin w₁) h) := by ring
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dE3_firstOrder_slice {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c : Fin p) (w₁ : FieldSpace p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin w₁
    dE (dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) a) b) c w₁ =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        G₀ a e * G₀ b f * G₀ c g * V₄ e f g h * μ h := by
  have heq : dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) a) b =
      fun u₁ ↦
        (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a e *
              (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ b f * V₄ e f g h) *
              (((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) g *
                ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) h) +
          (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a e *
              (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ b f * V₄ e f g h *
              (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ g h := by
    ext u₁; rw [dE2_firstOrder_slice hV₄ hV₂ a b u₁]; congr 1; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact dE3_firstOrder_terms hV₄ _ (invG_isSymm hV₂) a b c w₁

/-- First-order `ε`-derivative of `paramG3` at `ε = 0` for general source `z = (V₁, V₂)`. -/
theorem deriv_coupling_paramG3_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b c : Fin p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    deriv (fun ε : ℝ ↦ paramG3 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) z a b c) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        G₀ a e * G₀ b f * G₀ c g * V₄ e f g h * μ h := by
  have hk1 : 1 ≤ k := by omega
  have hcomm := deriv_slice_paramG3_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hz) a b c
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  rw [hcomm,
    paramG3_congr_of_eventuallyEq (deriv_coupling_eventuallyEq_phi4Expect hk1 hN V₄ hz) a b c,
    paramG3_slice_of_paramSpace ((contDiffOn_phi4Expect_quartic V₄).of_le (by simp)) hz0 a b c z.1]
  exact dE3_firstOrder_slice hV₄ hz0 a b c z.1

private lemma dE4_firstOrder_terms {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (hG₀ : G₀.IsSymm) (a b c d : Fin p) (z₁ : FieldSpace p) :
    dE (fun u₁ ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        (G₀ a e * G₀ b f * G₀ c g * V₄ e f g h) * (G₀.toEuclideanLin u₁) h) d z₁ =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ b f * G₀ c g * G₀ d h := by
  have hd_mu (i : Fin p) : Differentiable ℝ (fun u ↦ (G₀.toEuclideanLin u) i) :=
    differentiable_mu G₀ i
  rw [dE_sum4_const_mul (fun e f g h ↦ G₀ a e * G₀ b f * G₀ c g * V₄ e f g h)
    (fun _ _ _ h ↦ hd_mu h) d z₁]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [dE_mu_symm' hG₀ h d z₁]; ring

/-- First-order `ε`-derivative of `paramG4` at `ε = 0` (`Fig. 10`, `fig:derivative-first-order-w`):
tree-level bare quartic vertex dressed by four bare propagators `G₀`. -/
theorem deriv_coupling_paramG4_zero {k : ℕ} (hk : 5 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun ε : ℝ ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) z a b c d) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ b f * G₀ c g * G₀ d h := by
  have hk1 : 1 ≤ k := by omega
  have hcomm := deriv_slice_paramG4_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hz) a b c d
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  have hG₀ : (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.IsSymm := invG_isSymm hz0
  rw [hcomm,
    paramG4_congr_of_eventuallyEq (deriv_coupling_eventuallyEq_phi4Expect hk1 hN V₄ hz) a b c d,
    paramG4_slice_of_paramSpace ((contDiffOn_phi4Expect_quartic V₄).of_le (by simp))
      hz0 a b c d z.1]
  have heq3 : dE (dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, z.2) (phi4Quartic V₄)) a) b) c =
      fun u₁ ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ((-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ a e *
          (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ b f *
          (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ c g * V₄ e f g h) *
          ((-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin u₁) h :=
    funext fun u₁ ↦ by rw [dE3_firstOrder_slice hV₄ hz0 a b c u₁]
  rw [heq3]
  exact dE4_firstOrder_terms _ hG₀ a b c d z.1

end PerturbativeGreensFunctions

end Papers.arxiv_2305_16050
