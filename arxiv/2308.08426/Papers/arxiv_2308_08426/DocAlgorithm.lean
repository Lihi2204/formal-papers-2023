module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v2,
   https://arxiv.org/abs/2308.08426v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.LagrangeBlocks

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# PDP Equivalence, DOC Riccati Algorithm, Diff-MPC, and Control Constraints

Formalization of Pontryagin Differentiable Programming (PDP), the backward-forward DOC Riccati
algorithm, Diff-MPC Gauss-Newton equivalence, and control constraints from Section 3 and
Appendices C, E, F, G of Oshin,
Almubarak, and Theodorou (`arXiv:2308.08426v2`), verified under standard Lean axioms:

1. **Pontryagin Differentiable Programming (Corollary 4)**: operator-level PDP characterization
   `IsDifferentiablePontryaginSolution`, equivalence with `L_{zz} ∘ J = -L_{zθ}`
   (`isDifferentiablePontryaginSolution_iff_hessian_eq`), and uniqueness from the implicit
   function branch (`differentiablePontryagin_of_implicit_derivative`).
2. **DOC Backward-Forward Riccati Algorithm (Algorithm 1 & Appendix E)**: general stagewise
   five-block KKT operator `stagewiseKktCLM`, backward Riccati recursion (`docValueHessian`,
   `docValueGrad`, `docFeedbackGain`, `docFeedforwardGain`), forward rollout (`docForwardTraj`),
   gradient accumulator `docAccumulateGrad`, adjoint symmetry (`docRiccati_adjoint_of_symm`),
   invertibility and Riccati equivalence (`stagewiseKktCLM_riccati_solve`), and full DOC
   hypergradient agreement (`docAlgorithm_solves_adjoint_and_hypergradient`,
   `docAlgorithm_primalLoss_hypergradient`).
3. **Diff-MPC Gauss-Newton Equivalence (Corollary 6 & Appendix F)**: stagewise pure running-cost
   Hessians `ocCostBlock*`, dynamics contractions `ocDynContract*`, Gauss-Newton operator
   `diffMpcKktOperator`, exact decomposition `ocLagBlock_eq_costBlock_add_dynContract`, Riccati
   equivalence `diffMpc_riccati_equivalence`, and exact coincidence with `ocLagrangianHessianZZ`
   when stagewise second dynamics derivatives vanish or dynamics are affine.
4. **Control Constraints (Appendix G)**: box-constraint operator `boxConstraintMatrix`,
   counterexample and sign repair for the printed linear inequality `G u - μ ≤ 0`
   (`counterexample_box_control_linear_inequality_sign`, `mem_boxControl_iff_repaired_inequality`),
   active-set control sensitivity kernel containment (`activeBoxControl_annihilates_iff`,
   `activeControl_fderiv_mem_ker`), and null-space pullback stationarity
   (`constrainedControl_stationarity_iff`).

## Main declarations

- `Papers.arxiv_2308_08426.IsDifferentiablePontryaginSolution`,
  `Papers.arxiv_2308_08426.isDifferentiablePontryaginSolution_iff_hessian_eq`,
  `Papers.arxiv_2308_08426.differentiablePontryagin_of_implicit_derivative`.
- `Papers.arxiv_2308_08426.docAccumulateGrad`,
  `Papers.arxiv_2308_08426.docAccumulateGrad_eq_sum`,
  `Papers.arxiv_2308_08426.stagewiseKktCLM`,
  `Papers.arxiv_2308_08426.stagewiseKktCLM_ocLagBlock_eq_hessianZZ`,
  `Papers.arxiv_2308_08426.docValueHessian`, `Papers.arxiv_2308_08426.docValueGrad`,
  `Papers.arxiv_2308_08426.docFeedbackGain`, `Papers.arxiv_2308_08426.docFeedforwardGain`,
  `Papers.arxiv_2308_08426.docForwardTraj`,
  `Papers.arxiv_2308_08426.docRiccati_adjoint_of_symm`,
  `Papers.arxiv_2308_08426.docRiccati_ocLagBlock_adjoint`,
  `Papers.arxiv_2308_08426.ocAugCostate_gradient_liftedLoss`,
  `Papers.arxiv_2308_08426.stagewiseKktCLM_riccati_solve`,
  `Papers.arxiv_2308_08426.docAlgorithm_solves_adjoint_and_hypergradient`,
  `Papers.arxiv_2308_08426.docAlgorithm_primalLoss_hypergradient`.
- `Papers.arxiv_2308_08426.ocCostBlockXX`, `Papers.arxiv_2308_08426.ocDynContractXX`,
  `Papers.arxiv_2308_08426.diffMpcKktOperator`,
  `Papers.arxiv_2308_08426.ocLagBlock_eq_costBlock_add_dynContract`,
  `Papers.arxiv_2308_08426.diffMpc_riccati_equivalence`,
  `Papers.arxiv_2308_08426.diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_fderiv_zero`,
  `Papers.arxiv_2308_08426.diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_affine`.
- `Papers.arxiv_2308_08426.boxConstraintMatrix`, `Papers.arxiv_2308_08426.paperBoxVector`,
  `Papers.arxiv_2308_08426.repairedBoxVector`,
  `Papers.arxiv_2308_08426.counterexample_box_control_linear_inequality_sign`,
  `Papers.arxiv_2308_08426.mem_boxControl_iff_repaired_inequality`,
  `Papers.arxiv_2308_08426.activeBoxControl_annihilates_iff`,
  `Papers.arxiv_2308_08426.activeControl_fderiv_mem_ker`,
  `Papers.arxiv_2308_08426.constrainedControl_stationarity_iff`.

## Source correspondence

- ,  (`sections/3_doc.tex`, `supplementary/3_pdp.tex`):
  `IsDifferentiablePontryaginSolution`, `isDifferentiablePontryaginSolution_iff_hessian_eq`,
  `differentiablePontryagin_of_implicit_derivative`.
- , , ,
  , ,
  (`sections/3_doc.tex`, `supplementary/5_doc_algorithm.tex`):
  `docAccumulateGrad`, `stagewiseKktCLM`, `docValueHessian`, `docValueGrad`,
  `docForwardTraj`, `stagewiseKktCLM_riccati_solve`,
  `docAlgorithm_solves_adjoint_and_hypergradient`,
  `docAlgorithm_primalLoss_hypergradient`.
- ,  (`sections/3_doc.tex`,
  `supplementary/6_diff_mpc.tex`): `diffMpcKktOperator`,
  `ocLagBlock_eq_costBlock_add_dynContract`, `diffMpc_riccati_equivalence`,
  `diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_fderiv_zero`,
  `diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_affine`.
-  (`supplementary/7_control_constraints.tex`):
  `boxConstraintMatrix`, `paperBoxVector`, `repairedBoxVector`,
  `counterexample_box_control_linear_inequality_sign`, `mem_boxControl_iff_repaired_inequality`,
  `activeBoxControl_annihilates_iff`, `activeControl_fderiv_mem_ker`,
  `constrainedControl_stationarity_iff`.

## Formalization Notes

In `arXiv:2308.08426v2`, `supplementary/7_control_constraints.tex`: box limits
$\underline{u} \le u_k \le \overline{u}$ are printed as $G u_k - \mu \le 0$ with $G = [-I; I]$ and
$\mu = [\underline{u}; -\overline{u}]$, which is empty whenever $\underline{u} < \overline{u}$
(`counterexample_box_control_linear_inequality_sign`); repairing $\mu$ to
$[-\underline{u}; \overline{u}]$ (`repairedBoxVector`) restores equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal Ring Topology

private lemma sub_eq_neg_iff_eq_add {E : Type*} [AddCommGroup E] (a b c : E) :
    a - b = -c ↔ b = a + c :=
  ⟨fun h ↦ by simpa [sub_neg_eq_add] using (sub_sub_cancel a b).symm.trans (congrArg (a - ·) h),
   fun h ↦ by rw [h, sub_add_cancel_left]⟩

private lemma eq_neg_iff_add_eq_zero {E : Type*} [AddCommGroup E] (a c : E) : a = -c ↔ a + c = 0 :=
  ⟨fun h ↦ by rw [h, neg_add_cancel], eq_neg_of_add_eq_zero_left⟩

/-! ### 1. Pontryagin Differentiable Programming (Corollary 4) -/

section PDP
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}

/-- Operator-level differentiable Pontryagin linear system conditions for `J` at `(z, θ)`. -/
def IsDifferentiablePontryaginSolution (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (J : Θ →L[ℝ] OcAugmented X U N) : Prop :=
  (ocAugStateCLM 0) ∘L J = ocInitFDerivTheta ξ θ ∧
  (∀ k : Fin N, (ocAugStateCLM k.succ) ∘L J = ocDynFDerivX f z θ k ∘L
    ((ocAugStateCLM k.castSucc) ∘L J) + ocDynFDerivU f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
    ocDynFDerivTheta f z θ k) ∧
  (∀ k : Fin N, (ocAugCostateCLM k.castSucc) ∘L J = ocLagBlockXX ℓ f z θ k ∘L
    ((ocAugStateCLM k.castSucc) ∘L J) + ocLagBlockXU ℓ f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
    (ocDynFDerivX f z θ k).adjoint ∘L ((ocAugCostateCLM k.succ) ∘L J) +
    ocLagBlockXTheta ℓ f z θ k) ∧
  (∀ k : Fin N, ocLagBlockUX ℓ f z θ k ∘L ((ocAugStateCLM k.castSucc) ∘L J) +
    ocLagBlockUU ℓ f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
    (ocDynFDerivU f z θ k).adjoint ∘L ((ocAugCostateCLM k.succ) ∘L J) +
    ocLagBlockUTheta ℓ f z θ k = 0) ∧
  (ocAugCostateCLM (Fin.last N)) ∘L J =
    ocTermBlockXX φ z θ ∘L ((ocAugStateCLM (Fin.last N)) ∘L J) + ocTermBlockXTheta φ z θ

theorem isDifferentiablePontryaginSolution_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (J : Θ →L[ℝ] OcAugmented X U N) : IsDifferentiablePontryaginSolution ℓ φ f ξ z θ J =
      ((ocAugStateCLM 0) ∘L J = ocInitFDerivTheta ξ θ ∧
      (∀ k : Fin N, (ocAugStateCLM k.succ) ∘L J = ocDynFDerivX f z θ k ∘L
        ((ocAugStateCLM k.castSucc) ∘L J) + ocDynFDerivU f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
        ocDynFDerivTheta f z θ k) ∧
      (∀ k : Fin N, (ocAugCostateCLM k.castSucc) ∘L J = ocLagBlockXX ℓ f z θ k ∘L
        ((ocAugStateCLM k.castSucc) ∘L J) + ocLagBlockXU ℓ f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
        (ocDynFDerivX f z θ k).adjoint ∘L ((ocAugCostateCLM k.succ) ∘L J) +
        ocLagBlockXTheta ℓ f z θ k) ∧
      (∀ k : Fin N, ocLagBlockUX ℓ f z θ k ∘L ((ocAugStateCLM k.castSucc) ∘L J) +
        ocLagBlockUU ℓ f z θ k ∘L ((ocAugControlCLM k) ∘L J) +
        (ocDynFDerivU f z θ k).adjoint ∘L ((ocAugCostateCLM k.succ) ∘L J) +
        ocLagBlockUTheta ℓ f z θ k = 0) ∧
      (ocAugCostateCLM (Fin.last N)) ∘L J = ocTermBlockXX φ z θ ∘L
        ((ocAugStateCLM (Fin.last N)) ∘L J) + ocTermBlockXTheta φ z θ) := rfl

section PDPTheorems
variable {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}

/-- Equivalence between operator-level differentiable Pontryagin conditions and the KKT Hessian
system `L_{zz} ∘ J = -L_{zθ}`. -/
theorem isDifferentiablePontryaginSolution_iff_hessian_eq
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ : Θ) (J : Θ →L[ℝ] OcAugmented X U N) :
    IsDifferentiablePontryaginSolution ℓ φ f ξ z θ J ↔
      ocLagrangianHessianZZ ℓ φ f ξ z θ ∘L J = -ocLagrangianHessianZTheta ℓ φ f ξ z θ := by
  refine ⟨fun ⟨hx₀, hxdyn, hlam, hu, hlamN⟩ ↦ ?_, fun hH ↦ ?_⟩
  · ext dθ
    refine ocAugmented_ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun k ↦ ?_) (PiLp.ext fun i ↦ ?_)
    · refine Fin.lastCases (motive := fun i ↦
        ocAugState ((ocLagrangianHessianZZ ℓ φ f ξ z θ ∘L J) dθ) i =
        ocAugState ((-ocLagrangianHessianZTheta ℓ φ f ξ z θ) dθ) i) ?_ (fun k ↦ ?_) i
      · simpa [ocAugState_ocLagrangianHessianZZ_last (ξ := ξ) hℓ hφ hf z,
          ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ z θ, sub_eq_neg_iff_eq_add] using
          DFunLike.congr_fun hlamN dθ
      · simpa [ocAugState_ocLagrangianHessianZZ_castSucc (ξ := ξ) hℓ hφ hf z,
          ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ z θ,
          sub_eq_neg_iff_eq_add, add_assoc] using DFunLike.congr_fun (hlam k) dθ
    · simpa [ocAugControl_ocLagrangianHessianZZ (ξ := ξ) hℓ hφ hf z,
        ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ z θ, eq_neg_iff_add_eq_zero, add_assoc]
        using DFunLike.congr_fun (hu k) dθ
    · refine Fin.cases (motive := fun i ↦
        ocAugCostate ((ocLagrangianHessianZZ ℓ φ f ξ z θ ∘L J) dθ) i =
        ocAugCostate ((-ocLagrangianHessianZTheta ℓ φ f ξ z θ) dθ) i) ?_ (fun k ↦ ?_) i
      · simpa [ocAugCostate_ocLagrangianHessianZZ_zero (ξ := ξ) hℓ hφ hf z,
          ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ z θ] using
          DFunLike.congr_fun hx₀ dθ
      · simpa [ocAugCostate_ocLagrangianHessianZZ_succ (ξ := ξ) hℓ hφ hf z,
          ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ z θ,
          sub_eq_neg_iff_eq_add, add_assoc] using DFunLike.congr_fun (hxdyn k) dθ
  · have hpt dθ := DFunLike.congr_fun hH dθ
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩ <;> ext dθ
    · simpa [ocAugCostate_ocLagrangianHessianZZ_zero (ξ := ξ) hℓ hφ hf z,
        ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ z θ] using
        congrArg (ocAugCostate · 0) (hpt dθ)
    · simpa [ocAugCostate_ocLagrangianHessianZZ_succ (ξ := ξ) hℓ hφ hf z,
        ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ z θ, sub_eq_neg_iff_eq_add,
        add_assoc] using congrArg (ocAugCostate · k.succ) (hpt dθ)
    · simpa [ocAugState_ocLagrangianHessianZZ_castSucc (ξ := ξ) hℓ hφ hf z,
        ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ z θ, sub_eq_neg_iff_eq_add,
        add_assoc] using congrArg (ocAugState · k.castSucc) (hpt dθ)
    · simpa [ocAugControl_ocLagrangianHessianZZ (ξ := ξ) hℓ hφ hf z,
        ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ z θ, eq_neg_iff_add_eq_zero, add_assoc]
        using congrArg (ocAugControl · k) (hpt dθ)
    · simpa [ocAugState_ocLagrangianHessianZZ_last (ξ := ξ) hℓ hφ hf z,
        ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ z θ, sub_eq_neg_iff_eq_add] using
        congrArg (ocAugState · (Fin.last N)) (hpt dθ)

/-- Under invertible KKT Hessian, `-(L_{zz}(z, θ))⁻¹ ∘ L_{zθ}(z, θ)` uniquely satisfies PDP. -/
theorem differentiablePontryagin_of_implicit_derivative
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) :
    (∀ (z : OcAugmented X U N) (θ : Θ), (ocLagrangianHessianZZ ℓ φ f ξ z θ).IsInvertible →
      ∀ J : Θ →L[ℝ] OcAugmented X U N, IsDifferentiablePontryaginSolution ℓ φ f ξ z θ J ↔
        J = -(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse ∘L
          ocLagrangianHessianZTheta ℓ φ f ξ z θ) ∧
    (∀ {θ₀ : Θ} {τ₀ : OcTraj X U N}, IsParameterizedOcSolution ℓ φ f ξ θ₀ τ₀ →
      (ocLagrangianHessianZZ ℓ φ f ξ
        (mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)) θ₀).IsInvertible →
      ∃ zStar : Θ → OcAugmented X U N,
        zStar θ₀ = mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀) ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
        ∀ᶠ θ in 𝓝 θ₀, IsDifferentiablePontryaginSolution ℓ φ f ξ (zStar θ) θ (fderiv ℝ zStar θ) ∧
          ∀ J : Θ →L[ℝ] OcAugmented X U N,
            IsDifferentiablePontryaginSolution ℓ φ f ξ (zStar θ) θ J ↔ J = fderiv ℝ zStar θ) := by
  have huniq z θ (hinv : (ocLagrangianHessianZZ ℓ φ f ξ z θ).IsInvertible) J :
      IsDifferentiablePontryaginSolution ℓ φ f ξ z θ J ↔
        J = -(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse ∘L
          ocLagrangianHessianZTheta ℓ φ f ξ z θ := by
    rw [isDifferentiablePontryaginSolution_iff_hessian_eq hℓ hφ hf hξ]
    set H := ocLagrangianHessianZZ ℓ φ f ξ z θ; set G := ocLagrangianHessianZTheta ℓ φ f ξ z θ
    refine ⟨fun hJ ↦ ?_, fun hJ ↦ by rw [hJ]; ext dθ; simp [H, hinv.self_apply_inverse]⟩
    calc J = H.inverse ∘L (H ∘L J) := by
          rw [← ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self, ContinuousLinearMap.id_comp]
      _ = -H.inverse ∘L G := by rw [hJ]; ext dθ; simp
  refine ⟨huniq, fun {θ₀ τ₀} hsol hinv ↦ ?_⟩
  obtain ⟨zStar, hz₀, hcd, hev⟩ := implicit_derivative_parameterized_oc hsol hℓ hφ hf hξ hinv
  exact ⟨zStar, hz₀, hcd, hev.mono fun θ ⟨_, hinvθ, hfd⟩ ↦
    by rw [hfd.fderiv]; exact ⟨(huniq (zStar θ) θ hinvθ _).mpr rfl, huniq (zStar θ) θ hinvθ⟩⟩
end PDPTheorems
end PDP

/-! ### 2. DOC Backward-Forward Riccati Algorithm (Algorithm 1 & Appendix E) -/

section Accumulator
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}

private lemma fin_foldl_add_eq_sum {M : Type*} [AddCommMonoid M] : ∀ (n : ℕ) (init : M)
    (term : Fin n → M), Fin.foldl n (fun acc k ↦ acc + term k) init = init + ∑ k : Fin n, term k
  | 0, init, _ => by simp
  | n + 1, init, term => by
    rw [Fin.foldl_succ_last, fin_foldl_add_eq_sum n init (fun i ↦ term i.castSucc),
      Fin.sum_univ_castSucc, add_assoc]

/-- Forward-pass loop hypergradient accumulator summing parameter contributions along `δz`. -/
noncomputable def docAccumulateGrad (ξθ : Θ →L[ℝ] X) (fθ : Fin N → Θ →L[ℝ] X)
    (Lθx : Fin N → X →L[ℝ] Θ) (Lθu : Fin N → U →L[ℝ] Θ) (φθx : X →L[ℝ] Θ)
    (δz : OcAugmented X U N) : Θ :=
  Fin.foldl N (fun acc k ↦ acc + (Lθx k (ocAugState δz k.castSucc) +
      Lθu k (ocAugControl δz k) + (fθ k).adjoint (ocAugCostate δz k.succ)))
    (ξθ.adjoint (ocAugCostate δz 0)) + φθx (ocAugState δz (Fin.last N))

/-- Equivalence between the forward-pass fold accumulator `docAccumulateGrad` and the explicit
finite sum of initial, stagewise, and terminal parameter contributions. -/
theorem docAccumulateGrad_eq_sum (ξθ : Θ →L[ℝ] X) (fθ : Fin N → Θ →L[ℝ] X)
    (Lθx : Fin N → X →L[ℝ] Θ) (Lθu : Fin N → U →L[ℝ] Θ) (φθx : X →L[ℝ] Θ)
    (δz : OcAugmented X U N) :
    docAccumulateGrad ξθ fθ Lθx Lθu φθx δz = ξθ.adjoint (ocAugCostate δz 0) +
      (∑ k : Fin N, (Lθx k (ocAugState δz k.castSucc) + Lθu k (ocAugControl δz k) +
        (fθ k).adjoint (ocAugCostate δz k.succ))) + φθx (ocAugState δz (Fin.last N)) := by
  rw [docAccumulateGrad, fin_foldl_add_eq_sum]
end Accumulator

section RiccatiAlgorithm
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- General stagewise five-block KKT operator on `OcAugmented X U N`. -/
noncomputable def stagewiseKktCLM (Lxx : Fin N → X →L[ℝ] X) (Lxu : Fin N → U →L[ℝ] X)
    (Lux : Fin N → X →L[ℝ] U) (Luu : Fin N → U →L[ℝ] U) (fx : Fin N → X →L[ℝ] X)
    (fu : Fin N → U →L[ℝ] X) (φxx : X →L[ℝ] X) : OcAugmented X U N →L[ℝ] OcAugmented X U N :=
  let eSt := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (N + 1) ↦ X).symm.toContinuousLinearMap
  let eCt := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ U).symm.toContinuousLinearMap
  let eTr := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let eAg := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let st := Fin.lastCases
    (φxx ∘L ocAugStateCLM (U := U) (Fin.last N) - ocAugCostateCLM (U := U) (Fin.last N))
    fun k ↦ Lxx k ∘L ocAugStateCLM (U := U) k.castSucc + Lxu k ∘L ocAugControlCLM (X := X) k +
      (fx k).adjoint ∘L ocAugCostateCLM (U := U) k.succ - ocAugCostateCLM (U := U) k.castSucc
  let ct := fun k : Fin N ↦ Lux k ∘L ocAugStateCLM (U := U) k.castSucc +
    Luu k ∘L ocAugControlCLM (X := X) k + (fu k).adjoint ∘L ocAugCostateCLM (U := U) k.succ
  let cs := Fin.cases (-ocAugStateCLM (U := U) 0) fun k ↦ fx k ∘L ocAugStateCLM (U := U)
    k.castSucc + fu k ∘L ocAugControlCLM (X := X) k - ocAugStateCLM (U := U) k.succ
  eAg ∘L (eTr ∘L (eSt ∘L .pi st).prod (eCt ∘L .pi ct)).prod (eSt ∘L .pi cs)

section StagewiseKktSimp
variable (Lxx : Fin N → X →L[ℝ] X) (Lxu : Fin N → U →L[ℝ] X) (Lux : Fin N → X →L[ℝ] U)
  (Luu : Fin N → U →L[ℝ] U) (fx : Fin N → X →L[ℝ] X) (fu : Fin N → U →L[ℝ] X) (φxx : X →L[ℝ] X)
  (dz : OcAugmented X U N)
@[simp, grind =] lemma ocAugState_stagewiseKktCLM_last :
    ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx dz) (Fin.last N) = φxx (ocAugState dz
      (Fin.last N)) - ocAugCostate dz (Fin.last N) := by
  simp [stagewiseKktCLM, ocAugState_def, ocAugTraj_def, ocTrajState_def]
@[simp, grind =] lemma ocAugState_stagewiseKktCLM_castSucc (k : Fin N) :
    ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx dz) k.castSucc = Lxx k (ocAugState dz
      k.castSucc) + Lxu k (ocAugControl dz k) + (fx k).adjoint (ocAugCostate dz k.succ) -
      ocAugCostate dz k.castSucc := by
  simp [stagewiseKktCLM, ocAugState_def, ocAugTraj_def, ocTrajState_def]
@[simp, grind =] lemma ocAugControl_stagewiseKktCLM (k : Fin N) :
    ocAugControl (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx dz) k = Lux k (ocAugState dz
      k.castSucc) + Luu k (ocAugControl dz k) + (fu k).adjoint (ocAugCostate dz k.succ) := by
  simp [stagewiseKktCLM, ocAugControl_def, ocAugTraj_def, ocTrajControl_def]
@[simp, grind =] lemma ocAugCostate_stagewiseKktCLM_zero : ocAugCostate (stagewiseKktCLM Lxx Lxu
    Lux Luu fx fu φxx dz) 0 = -ocAugState dz 0 := by simp [stagewiseKktCLM, ocAugCostate_def]
@[simp, grind =] lemma ocAugCostate_stagewiseKktCLM_succ (k : Fin N) :
    ocAugCostate (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx dz) k.succ =
      fx k (ocAugState dz k.castSucc) + fu k (ocAugControl dz k) - ocAugState dz k.succ := by
  simp [stagewiseKktCLM, ocAugCostate_def]
end StagewiseKktSimp

/-- Under $C^2$ regularity, `stagewiseKktCLM` on exact Lagrangian blocks equals `L_{zz}`. -/
theorem stagewiseKktCLM_ocLagBlock_eq_hessianZZ {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X}
    {ξ : Θ → X} (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    stagewiseKktCLM (ocLagBlockXX ℓ f z θ) (ocLagBlockXU ℓ f z θ) (ocLagBlockUX ℓ f z θ)
      (ocLagBlockUU ℓ f z θ) (ocDynFDerivX f z θ) (ocDynFDerivU f z θ) (ocTermBlockXX φ z θ) =
      ocLagrangianHessianZZ ℓ φ f ξ z θ := by
  ext dz; refine ocAugmented_ext (PiLp.ext ?_) (PiLp.ext fun k ↦ ?_) (PiLp.ext ?_)
  · exact Fin.lastCases (by simp [ocAugState_ocLagrangianHessianZZ_last hℓ hφ hf])
      (fun k ↦ by simp [ocAugState_ocLagrangianHessianZZ_castSucc hℓ hφ hf])
  · simp [ocAugControl_ocLagrangianHessianZZ hℓ hφ hf]
  · exact Fin.cases (by simp [ocAugCostate_ocLagrangianHessianZZ_zero hℓ hφ hf])
      (fun k ↦ by simp [ocAugCostate_ocLagrangianHessianZZ_succ hℓ hφ hf])

section RiccatiDefs
variable (Lxx : Fin N → X →L[ℝ] X) (Lxu : Fin N → U →L[ℝ] X) (Lux : Fin N → X →L[ℝ] U)
  (Luu : Fin N → U →L[ℝ] U) (fx : Fin N → X →L[ℝ] X) (fu : Fin N → U →L[ℝ] X) (φxx : X →L[ℝ] X)

/-- Backward-pass Riccati value Hessian `V_{xx}^{(k)}` initialized at `φ_{xx}`. -/
noncomputable def docValueHessian : Fin (N + 1) → X →L[ℝ] X := fun i ↦
  Fin.induction φxx (fun j prev ↦ let k := j.rev
    (Lxx k + (fx k).adjoint ∘L prev ∘L fx k) + (Lxu k + (fx k).adjoint ∘L prev ∘L fu k) ∘L
      (-((Luu k + (fu k).adjoint ∘L prev ∘L fu k).inverse ∘L
        (Lux k + (fu k).adjoint ∘L prev ∘L fx k)))) i.rev
/-- Stage-`k` Riccati state Hessian `Q_{xx}^{(k)}`. -/
noncomputable def docQxx (k : Fin N) : X →L[ℝ] X :=
  Lxx k + (fx k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fx k
/-- Stage-`k` Riccati cross Hessian `Q_{ux}^{(k)}`. -/
noncomputable def docQux (k : Fin N) : X →L[ℝ] U :=
  Lux k + (fu k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fx k
/-- Stage-`k` Riccati cross Hessian `Q_{xu}^{(k)}`. -/
noncomputable def docQxu (k : Fin N) : U →L[ℝ] X :=
  Lxu k + (fx k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fu k
/-- Stage-`k` Riccati control Hessian `Q_{uu}^{(k)}`. -/
noncomputable def docQuu (k : Fin N) : U →L[ℝ] U :=
  Luu k + (fu k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fu k
/-- Stage-`k` Riccati feedback gain `K^{(k)} = -(Q_{uu}^{(k)})⁻¹ Q_{ux}^{(k)}`. -/
noncomputable def docFeedbackGain (k : Fin N) : X →L[ℝ] U :=
  -((docQuu Lxx Lxu Lux Luu fx fu φxx k).inverse ∘L docQux Lxx Lxu Lux Luu fx fu φxx k)
theorem docQxx_def (k : Fin N) : docQxx Lxx Lxu Lux Luu fx fu φxx k =
    Lxx k + (fx k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fx k := rfl
theorem docQux_def (k : Fin N) : docQux Lxx Lxu Lux Luu fx fu φxx k =
    Lux k + (fu k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fx k := rfl
theorem docQxu_def (k : Fin N) : docQxu Lxx Lxu Lux Luu fx fu φxx k =
    Lxu k + (fx k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fu k := rfl
theorem docQuu_def (k : Fin N) : docQuu Lxx Lxu Lux Luu fx fu φxx k =
    Luu k + (fu k).adjoint ∘L docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ ∘L fu k := rfl
theorem docFeedbackGain_def (k : Fin N) : docFeedbackGain Lxx Lxu Lux Luu fx fu φxx k =
    -((docQuu Lxx Lxu Lux Luu fx fu φxx k).inverse ∘L docQux Lxx Lxu Lux Luu fx fu φxx k) := rfl
@[simp, grind =] lemma docValueHessian_last : docValueHessian Lxx Lxu Lux Luu fx fu φxx
    (Fin.last N) = φxx := by dsimp only [docValueHessian]; rw [Fin.rev_last]; rfl
@[simp, grind =] lemma docValueHessian_castSucc (k : Fin N) :
    docValueHessian Lxx Lxu Lux Luu fx fu φxx k.castSucc = docQxx Lxx Lxu Lux Luu fx fu φxx k +
      docQxu Lxx Lxu Lux Luu fx fu φxx k ∘L docFeedbackGain Lxx Lxu Lux Luu fx fu φxx k := by
  dsimp only [docValueHessian, docQxx, docQux, docQxu, docQuu, docFeedbackGain]
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]

/-- Backward-pass Riccati value gradient `\widetilde{V}_x^{(k)}` initialized at `gx (Fin.last N)`.
-/
noncomputable def docValueGrad (gx : Fin (N + 1) → X) (gu : Fin N → U) : Fin (N + 1) → X :=
  fun i ↦ Fin.induction (gx (Fin.last N)) (fun j prev ↦ let k := j.rev
    (gx k.castSucc + (fx k).adjoint prev) + docQxu Lxx Lxu Lux Luu fx fu φxx k
      (-(docQuu Lxx Lxu Lux Luu fx fu φxx k).inverse (gu k + (fu k).adjoint prev))) i.rev
/-- Stage-`k` Riccati state gradient `\widetilde{Q}_x^{(k)}`. -/
noncomputable def docQx (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : X :=
  gx k.castSucc + (fx k).adjoint (docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu k.succ)
/-- Stage-`k` Riccati control gradient `\widetilde{Q}_u^{(k)}`. -/
noncomputable def docQu (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : U :=
  gu k + (fu k).adjoint (docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu k.succ)
/-- Stage-`k` Riccati feedforward gain `\widetilde{k}^{(k)} = -(Q_{uu}^{(k)})⁻¹ \widetilde{Q}_u`. -/
noncomputable def docFeedforwardGain (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : U :=
  -(docQuu Lxx Lxu Lux Luu fx fu φxx k).inverse (docQu Lxx Lxu Lux Luu fx fu φxx gx gu k)
theorem docQx_def (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : docQx Lxx Lxu Lux Luu fx
    fu φxx gx gu k = gx k.castSucc + (fx k).adjoint (docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu
      k.succ) := rfl
theorem docQu_def (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : docQu Lxx Lxu Lux Luu fx
    fu φxx gx gu k = gu k + (fu k).adjoint (docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu k.succ) :=
  rfl
theorem docFeedforwardGain_def (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) :
    docFeedforwardGain Lxx Lxu Lux Luu fx fu φxx gx gu k = -(docQuu Lxx Lxu Lux Luu fx fu φxx k
      ).inverse (docQu Lxx Lxu Lux Luu fx fu φxx gx gu k) := rfl
@[simp, grind =] lemma docValueGrad_last (gx : Fin (N + 1) → X) (gu : Fin N → U) : docValueGrad Lxx
    Lxu Lux Luu fx fu φxx gx gu (Fin.last N) = gx (Fin.last N) := by
  dsimp only [docValueGrad]; rw [Fin.rev_last]; rfl
@[simp, grind =] lemma docValueGrad_castSucc (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) :
    docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu k.castSucc = docQx Lxx Lxu Lux Luu fx fu φxx gx
      gu k + docQxu Lxx Lxu Lux Luu fx fu φxx k (docFeedforwardGain Lxx Lxu Lux Luu fx fu φxx gx
        gu k) := by
  dsimp only [docValueGrad, docQx, docQu, docFeedforwardGain]
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]

/-- Forward-pass linearized state rollout `δx` initialized at `δx_0 = 0`. -/
noncomputable def docForwardState (gx : Fin (N + 1) → X) (gu : Fin N → U) : Fin (N + 1) → X :=
  Fin.induction 0 fun k dxk ↦ fx k dxk + fu k
    (docFeedforwardGain Lxx Lxu Lux Luu fx fu φxx gx gu k +
      docFeedbackGain Lxx Lxu Lux Luu fx fu φxx k dxk)
/-- Forward-pass control rollout `δu_k = \widetilde{k}^{(k)} + K^{(k)} δx_k`. -/
noncomputable def docForwardControl (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) : U :=
  docFeedforwardGain Lxx Lxu Lux Luu fx fu φxx gx gu k + docFeedbackGain Lxx Lxu Lux Luu fx fu
    φxx k (docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu k.castSucc)
/-- Forward-pass costate rollout `δλ_k = \widetilde{V}_x^{(k)} + V_{xx}^{(k)} δx_k`. -/
noncomputable def docForwardCostate (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin (N + 1)) : X :=
  docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu k +
    docValueHessian Lxx Lxu Lux Luu fx fu φxx k (docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu k)
/-- Augmented sensitivity vector `δz = (δx, δu, δλ)` produced by the DOC forward pass. -/
noncomputable def docForwardTraj (gx : Fin (N + 1) → X) (gu : Fin N → U) : OcAugmented X U N :=
  mkOcAugmented (mkOcTraj (WithLp.toLp 2 (docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu))
      (WithLp.toLp 2 (docForwardControl Lxx Lxu Lux Luu fx fu φxx gx gu)))
    (WithLp.toLp 2 (docForwardCostate Lxx Lxu Lux Luu fx fu φxx gx gu))
@[simp, grind =] lemma docForwardState_zero (gx : Fin (N + 1) → X) (gu : Fin N → U) :
    docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu 0 = 0 := rfl
@[simp, grind =] lemma docForwardState_succ (gx : Fin (N + 1) → X) (gu : Fin N → U) (k : Fin N) :
    docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu k.succ = fx k (docForwardState Lxx Lxu Lux
      Luu fx fu φxx gx gu k.castSucc) + fu k (docForwardControl Lxx Lxu Lux Luu fx fu φxx gx gu k)
  := by dsimp only [docForwardState, docForwardControl]; rw [Fin.induction_succ]
@[simp, grind =] lemma docForwardCostate_zero (gx : Fin (N + 1) → X) (gu : Fin N → U) :
    docForwardCostate Lxx Lxu Lux Luu fx fu φxx gx gu 0 =
      docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu 0 := by simp [docForwardCostate]
@[simp, grind =] lemma ocAugState_docForwardTraj (gx : Fin (N + 1) → X) (gu : Fin N → U)
    (k : Fin (N + 1)) : ocAugState (docForwardTraj Lxx Lxu Lux Luu fx fu φxx gx gu) k =
      docForwardState Lxx Lxu Lux Luu fx fu φxx gx gu k := rfl
@[simp, grind =] lemma ocAugControl_docForwardTraj (gx : Fin (N + 1) → X) (gu : Fin N → U)
    (k : Fin N) : ocAugControl (docForwardTraj Lxx Lxu Lux Luu fx fu φxx gx gu) k =
      docForwardControl Lxx Lxu Lux Luu fx fu φxx gx gu k := rfl
@[simp, grind =] lemma ocAugCostate_docForwardTraj (gx : Fin (N + 1) → X) (gu : Fin N → U)
    (k : Fin (N + 1)) : ocAugCostate (docForwardTraj Lxx Lxu Lux Luu fx fu φxx gx gu) k =
      docForwardCostate Lxx Lxu Lux Luu fx fu φxx gx gu k := rfl
end RiccatiDefs

private lemma clm_inv_adj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.adjoint = A) : (A.inverse).adjoint = A.inverse := by
  by_cases hinv : A.IsInvertible
  · exact (ContinuousLinearMap.inverse_eq (by rw [← hA, ← ContinuousLinearMap.adjoint_comp, hA,
      hinv.inverse_comp_self, ContinuousLinearMap.adjoint_id]) (by rw [← hA,
      ← ContinuousLinearMap.adjoint_comp, hA, hinv.self_comp_inverse,
      ContinuousLinearMap.adjoint_id])).symm
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hinv, map_zero]

/-- Stagewise adjoint symmetries `(V_{xx}^{(k)})† = V_{xx}^{(k)}`, `(Q_{uu}^{(k)})† = Q_{uu}^{(k)}`,
and `(Q_{ux}^{(k)})† = Q_{xu}^{(k)}`. -/
theorem docRiccati_adjoint_of_symm {Lxx : Fin N → X →L[ℝ] X} {Lxu : Fin N → U →L[ℝ] X}
    {Lux : Fin N → X →L[ℝ] U} {Luu : Fin N → U →L[ℝ] U} (fx : Fin N → X →L[ℝ] X)
    (fu : Fin N → U →L[ℝ] X) {φxx : X →L[ℝ] X} (hφ : φxx.adjoint = φxx)
    (hxx : ∀ k : Fin N, (Lxx k).adjoint = Lxx k) (huu : ∀ k : Fin N, (Luu k).adjoint = Luu k)
    (hux : ∀ k : Fin N, (Lux k).adjoint = Lxu k) :
    (∀ i : Fin (N + 1), (docValueHessian Lxx Lxu Lux Luu fx fu φxx i).adjoint =
      docValueHessian Lxx Lxu Lux Luu fx fu φxx i) ∧
    (∀ k : Fin N, (docQuu Lxx Lxu Lux Luu fx fu φxx k).adjoint =
      docQuu Lxx Lxu Lux Luu fx fu φxx k) ∧
    (∀ k : Fin N, (docQux Lxx Lxu Lux Luu fx fu φxx k).adjoint =
      docQxu Lxx Lxu Lux Luu fx fu φxx k) := by
  have hq k (hvn : (docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ).adjoint =
      docValueHessian Lxx Lxu Lux Luu fx fu φxx k.succ) :
      (docQxx Lxx Lxu Lux Luu fx fu φxx k).adjoint = docQxx Lxx Lxu Lux Luu fx fu φxx k ∧
      (docQuu Lxx Lxu Lux Luu fx fu φxx k).adjoint = docQuu Lxx Lxu Lux Luu fx fu φxx k ∧
      (docQux Lxx Lxu Lux Luu fx fu φxx k).adjoint = docQxu Lxx Lxu Lux Luu fx fu φxx k := by
    simp [docQxx_def, docQuu_def, docQux_def, docQxu_def, map_add,
      ContinuousLinearMap.adjoint_comp, hvn, hxx k, huu k, hux k, ContinuousLinearMap.comp_assoc]
  have hvRev (r : Fin (N + 1)) : (docValueHessian Lxx Lxu Lux Luu fx fu φxx r.rev).adjoint =
      docValueHessian Lxx Lxu Lux Luu fx fu φxx r.rev := by
    induction r using Fin.induction with
    | zero => rw [Fin.rev_zero, docValueHessian_last]; exact hφ
    | succ j ih =>
      rw [Fin.rev_succ]; obtain ⟨hqxx, hquu, hqux⟩ := hq j.rev ((Fin.rev_castSucc j).symm ▸ ih)
      have hqxu : (docQxu Lxx Lxu Lux Luu fx fu φxx j.rev).adjoint =
          docQux Lxx Lxu Lux Luu fx fu φxx j.rev := by
        rw [← hqux, ContinuousLinearMap.adjoint_adjoint]
      rw [docValueHessian_castSucc, docFeedbackGain_def, map_add, ContinuousLinearMap.comp_neg,
        map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hqxx, hqux,
        hqxu, clm_inv_adj hquu, ContinuousLinearMap.comp_assoc]
  have hv (i : Fin (N + 1)) := by simpa only [Fin.rev_rev] using hvRev i.rev
  exact ⟨hv, fun k ↦ (hq k (hv k.succ)).2.1, fun k ↦ (hq k (hv k.succ)).2.2⟩

/-- Specialization of Riccati symmetry to the exact Lagrangian blocks along `(z, θ)`. -/
theorem docRiccati_ocLagBlock_adjoint {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    let Lxx := ocLagBlockXX ℓ f z θ; let Lxu := ocLagBlockXU ℓ f z θ
    let Lux := ocLagBlockUX ℓ f z θ; let Luu := ocLagBlockUU ℓ f z θ
    let fx := ocDynFDerivX f z θ; let fu := ocDynFDerivU f z θ; let φxx := ocTermBlockXX φ z θ
    (∀ i : Fin (N + 1), (docValueHessian Lxx Lxu Lux Luu fx fu φxx i).adjoint =
      docValueHessian Lxx Lxu Lux Luu fx fu φxx i) ∧
    (∀ k : Fin N, (docQuu Lxx Lxu Lux Luu fx fu φxx k).adjoint =
      docQuu Lxx Lxu Lux Luu fx fu φxx k) ∧
    (∀ k : Fin N, (docQux Lxx Lxu Lux Luu fx fu φxx k).adjoint =
      docQxu Lxx Lxu Lux Luu fx fu φxx k) :=
  let ⟨hφs, hxx, huu, hux⟩ := ocLagBlock_adjoint hℓ hφ hf z θ
  docRiccati_adjoint_of_symm _ _ hφs hxx huu hux

/-- Any lifted primal trajectory loss `w ↦ L_τ (ocAugTraj w)` has costate gradient `0`. -/
theorem ocAugCostate_gradient_liftedLoss {L_τ : OcTraj X U N → ℝ} {z : OcAugmented X U N}
    (hL : DifferentiableAt ℝ L_τ (ocAugTraj z)) :
    HasGradientAt (fun w : OcAugmented X U N ↦ L_τ (ocAugTraj w))
      (mkOcAugmented (∇ L_τ (ocAugTraj z)) 0) z ∧
      ocAugCostate (∇ (fun w : OcAugmented X U N ↦ L_τ (ocAugTraj w)) z) = 0 := by
  have hhg : HasGradientAt (fun w : OcAugmented X U N ↦ L_τ (ocAugTraj w))
      (mkOcAugmented (∇ L_τ (ocAugTraj z)) 0) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_iff_hasFDerivAt.mp hL.hasGradientAt).comp z
      ((ocAugTrajCLM (X := X) (U := U) (N := N)).hasFDerivAt (x := z))).congr_fderiv ?_
    ext dw; simp [WithLp.prod_inner_apply, mkOcAugmented_def, ocAugTraj_def]
  exact ⟨hhg, by rw [hhg.gradient]; rfl⟩

private noncomputable def mkAugCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (sx : Fin (N + 1) → Z →L[ℝ] X) (su : Fin N → Z →L[ℝ] U) (sl : Fin (N + 1) → Z →L[ℝ] X) :
    Z →L[ℝ] OcAugmented X U N :=
  let eSt := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (N + 1) ↦ X).symm.toContinuousLinearMap
  let eCt := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ U).symm.toContinuousLinearMap
  let eTr := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let eAg := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  eAg ∘L (eTr ∘L (eSt ∘L .pi sx).prod (eCt ∘L .pi su)).prod (eSt ∘L .pi sl)

omit [CompleteSpace X] [CompleteSpace U] in
private lemma ocAug_mkAugCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (sx : Fin (N + 1) → Z →L[ℝ] X) (su : Fin N → Z →L[ℝ] U) (sl : Fin (N + 1) → Z →L[ℝ] X)
    (r : Z) : (∀ i, ocAugState (mkAugCLM sx su sl r) i = sx i r) ∧
      (∀ k, ocAugControl (mkAugCLM sx su sl r) k = su k r) ∧
      (∀ i, ocAugCostate (mkAugCLM sx su sl r) i = sl i r) :=
  ⟨fun i ↦ by simp [mkAugCLM, ocAugState_def, ocAugTraj_def, ocTrajState_def],
   fun k ↦ by simp [mkAugCLM, ocAugControl_def, ocAugTraj_def, ocTrajControl_def],
   fun i ↦ by simp [mkAugCLM, ocAugCostate_def]⟩

private lemma stagewiseKktCLM_eq_zero_imp_zero {Lxx : Fin N → X →L[ℝ] X}
    {Lxu : Fin N → U →L[ℝ] X} {Lux : Fin N → X →L[ℝ] U} {Luu : Fin N → U →L[ℝ] U}
    {fx : Fin N → X →L[ℝ] X} {fu : Fin N → U →L[ℝ] X} {φxx : X →L[ℝ] X}
    (hquu : ∀ k : Fin N, (docQuu Lxx Lxu Lux Luu fx fu φxx k).IsInvertible)
    {w : OcAugmented X U N} (hw : stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w = 0) : w = 0 := by
  let Vxx := docValueHessian Lxx Lxu Lux Luu fx fu φxx; let Quu := docQuu Lxx Lxu Lux Luu fx fu φxx
  have hu k (hl : ocAugCostate w k.succ = Vxx k.succ (ocAugState w k.succ)) :
      ocAugState w k.succ = fx k (ocAugState w k.castSucc) + fu k (ocAugControl w k) ∧
        ocAugControl w k = docFeedbackGain Lxx Lxu Lux Luu fx fu φxx k (ocAugState w k.castSucc)
      := by
    have hd : ocAugCostate (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w) k.succ = 0 := hw ▸ rfl
    have hc : ocAugControl (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w) k = 0 := hw ▸ rfl
    rw [ocAugCostate_stagewiseKktCLM_succ, sub_eq_zero] at hd
    rw [ocAugControl_stagewiseKktCLM, hl, ← hd] at hc
    have hq : Quu k (ocAugControl w k) =
        -docQux Lxx Lxu Lux Luu fx fu φxx k (ocAugState w k.castSucc) :=
      eq_neg_of_add_eq_zero_left <| by simpa only [Quu, docQuu_def, docQux_def, map_add, add_apply,
        ContinuousLinearMap.comp_apply, add_assoc, add_left_comm, add_comm] using hc
    have hi := congrArg (Quu k).inverse hq; rw [(hquu k).inverse_apply_self, map_neg] at hi
    exact ⟨hd.symm, by simp [docFeedbackGain_def, Quu, hi]⟩
  have hrev (r : Fin (N + 1)) : ocAugCostate w r.rev = Vxx r.rev (ocAugState w r.rev) := by
    induction r using Fin.induction with
    | zero =>
      have hN : ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w) (Fin.last N) = 0 :=
        hw ▸ rfl
      rw [ocAugState_stagewiseKktCLM_last, sub_eq_zero] at hN; rw [Fin.rev_zero, ← hN]; simp [Vxx]
    | succ j ih =>
      have ih' : ocAugCostate w j.rev.succ = Vxx j.rev.succ (ocAugState w j.rev.succ) :=
        (Fin.rev_castSucc j).symm ▸ ih
      obtain ⟨hd, hu_eq⟩ := hu j.rev ih'
      have hst : ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w) j.rev.castSucc = 0 :=
        hw ▸ rfl
      rw [ocAugState_stagewiseKktCLM_castSucc, ih', hd, hu_eq, sub_eq_zero] at hst
      rw [Fin.rev_succ, ← hst]; simp only [Vxx, docValueHessian_castSucc, docQxx_def, docQxu_def,
        map_add, add_apply, ContinuousLinearMap.comp_apply]; abel
  have hlam (i : Fin (N + 1)) := by simpa only [Fin.rev_rev] using hrev i.rev
  have hx (i : Fin (N + 1)) : ocAugState w i = 0 := by
    induction i using Fin.induction with
    | zero => simpa using (hw ▸ rfl : ocAugCostate (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w)
        0 = 0)
    | succ k ih => obtain ⟨hd, hu_eq⟩ := hu k (hlam k.succ); rw [hd, hu_eq, ih]; simp
  exact ocAugmented_ext (PiLp.ext hx)
    (PiLp.ext fun k ↦ by rw [(hu k (hlam k.succ)).2, hx k.castSucc, map_zero]; rfl)
    (PiLp.ext fun i ↦ by rw [hlam i, hx i, map_zero]; rfl)

/-- Invertibility and inductive backward-forward Riccati solution theorem for `stagewiseKktCLM`. -/
theorem stagewiseKktCLM_riccati_solve {Lxx : Fin N → X →L[ℝ] X} {Lxu : Fin N → U →L[ℝ] X}
    {Lux : Fin N → X →L[ℝ] U} {Luu : Fin N → U →L[ℝ] U} {fx : Fin N → X →L[ℝ] X}
    {fu : Fin N → U →L[ℝ] X} {φxx : X →L[ℝ] X}
    (hquu : ∀ k : Fin N, (docQuu Lxx Lxu Lux Luu fx fu φxx k).IsInvertible) :
    (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx).IsInvertible ∧
    ∀ g : OcAugmented X U N, ocAugCostate g = 0 →
      let δz := docForwardTraj Lxx Lxu Lux Luu fx fu φxx (ocAugState g) (ocAugControl g)
      (∀ k : Fin (N + 1), ocAugCostate δz k =
        docValueGrad Lxx Lxu Lux Luu fx fu φxx (ocAugState g) (ocAugControl g) k +
          docValueHessian Lxx Lxu Lux Luu fx fu φxx k (ocAugState δz k)) ∧
      stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx δz = -g ∧
      ∀ w : OcAugmented X U N,
        stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx w = -g ↔ w = δz := by
  let K := stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx
  let Vxx := docValueHessian Lxx Lxu Lux Luu fx fu φxx; let Qux := docQux Lxx Lxu Lux Luu fx fu φxx
  let Qxu := docQxu Lxx Lxu Lux Luu fx fu φxx; let Quu := docQuu Lxx Lxu Lux Luu fx fu φxx
  let Kfb := docFeedbackGain Lxx Lxu Lux Luu fx fu φxx
  let rVx : Fin (N + 1) → OcAugmented X U N →L[ℝ] X := fun i ↦
    Fin.induction (ocAugStateCLM (U := U) (Fin.last N)) (fun j prev ↦ let k := j.rev
      let vS := prev + Vxx k.succ ∘L ocAugCostateCLM (U := U) k.succ
      (ocAugStateCLM (U := U) k.castSucc + (fx k).adjoint ∘L vS) +
        Qxu k ∘L (-(Quu k).inverse ∘L (ocAugControlCLM (X := X) k + (fu k).adjoint ∘L vS))) i.rev
  have hrVx_last : rVx (Fin.last N) = ocAugStateCLM (U := U) (Fin.last N) := by
    dsimp only [rVx]; rw [Fin.rev_last]; rfl
  have hrVx_cs (k : Fin N) : rVx k.castSucc =
      let vS := rVx k.succ + Vxx k.succ ∘L ocAugCostateCLM (U := U) k.succ
      (ocAugStateCLM (U := U) k.castSucc + (fx k).adjoint ∘L vS) +
        Qxu k ∘L (-(Quu k).inverse ∘L (ocAugControlCLM (X := X) k + (fu k).adjoint ∘L vS)) := by
    dsimp only [rVx]; rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]
  let rKff k : OcAugmented X U N →L[ℝ] U := -(Quu k).inverse ∘L (ocAugControlCLM (X := X) k +
    (fu k).adjoint ∘L (rVx k.succ + Vxx k.succ ∘L ocAugCostateCLM (U := U) k.succ))
  let rDx : Fin (N + 1) → OcAugmented X U N →L[ℝ] X :=
    Fin.induction (ocAugCostateCLM (U := U) 0) fun k prev ↦
      fx k ∘L prev + fu k ∘L (rKff k + Kfb k ∘L prev) + ocAugCostateCLM (U := U) k.succ
  have hrDx_s k : rDx k.succ = fx k ∘L rDx k.castSucc + fu k ∘L (rKff k + Kfb k ∘L rDx k.castSucc) +
      ocAugCostateCLM (U := U) k.succ := Fin.induction_succ ..
  let rInv := mkAugCLM rDx (fun k ↦ rKff k + Kfb k ∘L rDx k.castSucc)
    (fun k ↦ rVx k + Vxx k ∘L rDx k)
  have hKrInv (r : OcAugmented X U N) : K (rInv r) = -r := by
    set z := rInv r; obtain ⟨hdx, hdu0, hdlam0⟩ := ocAug_mkAugCLM rDx
      (fun k ↦ rKff k + Kfb k ∘L rDx k.castSucc) (fun k ↦ rVx k + Vxx k ∘L rDx k) r
    have hdu k : ocAugControl z k = rKff k r + Kfb k (ocAugState z k.castSucc) := by
      rw [hdx, hdu0]; rfl
    have hdlam i : ocAugCostate z i = rVx i r + Vxx i (ocAugState z i) := by rw [hdx, hdlam0]; rfl
    have hdx_s k : ocAugState z k.succ =
        fx k (ocAugState z k.castSucc) + fu k (ocAugControl z k) + ocAugCostate r k.succ := by
      rw [hdx, hrDx_s]; simp only [add_apply, ContinuousLinearMap.comp_apply, ocAugCostateCLM_apply]
      rw [← hdx, ← hdu]
    refine ocAugmented_ext (PiLp.ext ?_) (PiLp.ext fun k ↦ ?_) (PiLp.ext ?_)
    · exact Fin.lastCases (by
        change ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx z) (Fin.last N) = _
        rw [ocAugState_stagewiseKktCLM_last, hdlam, hrVx_last]
        simp [Vxx, ocAugState_neg, PiLp.neg_apply]) (fun k ↦ by
        change ocAugState (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx z) k.castSucc = _
        rw [ocAugState_stagewiseKktCLM_castSucc, hdlam, hdx_s, hdlam, hrVx_cs, hdu]
        simp only [Vxx, docValueHessian_castSucc, Qxu, Kfb, rKff, docQxx_def, docQxu_def,
          add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_add, ocAugStateCLM_apply,
          ocAugControlCLM_apply, ocAugCostateCLM_apply, ocAugState_neg, PiLp.neg_apply]; abel)
    · change ocAugControl (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx z) k = _
      rw [ocAugControl_stagewiseKktCLM, hdlam, hdx_s]
      set vS := rVx k.succ r + Vxx k.succ (ocAugCostate r k.succ)
      have hcalc : Lux k (ocAugState z k.castSucc) + Luu k (ocAugControl z k) +
          (fu k).adjoint (rVx k.succ r + Vxx k.succ
            (fx k (ocAugState z k.castSucc) + fu k (ocAugControl z k) + ocAugCostate r k.succ)) =
          (fu k).adjoint vS + Qux k (ocAugState z k.castSucc) + Quu k (ocAugControl z k) := by
        simp only [Qux, Quu, Vxx, vS, docQux_def, docQuu_def, map_add, add_apply,
          ContinuousLinearMap.comp_apply]; abel
      have hkff : Quu k (rKff k r) = -(ocAugControl r k + (fu k).adjoint vS) := by
        simp [rKff, Quu, vS, (hquu k).self_apply_inverse]
      have hkfb : Quu k (Kfb k (ocAugState z k.castSucc)) = -Qux k (ocAugState z k.castSucc) := by
        simp [Kfb, Quu, Qux, docFeedbackGain_def, (hquu k).self_apply_inverse]
      rw [hcalc, hdu]; simp only [map_add, hkff, hkfb, ocAugControl_neg, PiLp.neg_apply]; abel
    · exact Fin.cases (by
        change ocAugCostate (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx z) 0 = _
        rw [ocAugCostate_stagewiseKktCLM_zero, hdx]; rfl) (fun k ↦ by
        change ocAugCostate (stagewiseKktCLM Lxx Lxu Lux Luu fx fu φxx z) k.succ = _
        rw [ocAugCostate_stagewiseKktCLM_succ, hdx_s, ocAugCostate_neg, PiLp.neg_apply]; abel)
  let S := -rInv
  have hKS r : K (S r) = r := by change K (-(rInv r)) = r; rw [map_neg, hKrInv r, neg_neg]
  have hSK w : S (K w) = w :=
    sub_eq_zero.mp <| stagewiseKktCLM_eq_zero_imp_zero hquu (by rw [map_sub, hKS, sub_self])
  refine ⟨⟨ContinuousLinearEquiv.equivOfInverse K S hSK hKS, rfl⟩, fun g hglam ↦ ?_⟩; intro δz
  have hglam_pt (i : Fin (N + 1)) : ocAugCostate g i = 0 := by rw [hglam]; rfl
  have hvx_rev (r : Fin (N + 1)) : docValueGrad Lxx Lxu Lux Luu fx fu φxx (ocAugState g)
      (ocAugControl g) r.rev = rVx r.rev g := by
    induction r using Fin.induction with
    | zero => rw [Fin.rev_zero, docValueGrad_last, hrVx_last]; rfl
    | succ j ih =>
      rw [Fin.rev_succ, docValueGrad_castSucc, hrVx_cs]
      simp [docQx_def, docFeedforwardGain_def, docQu_def, Vxx, Qxu, Quu,
        (Fin.rev_castSucc j).symm ▸ ih, hglam_pt]
  have hvx (i : Fin (N + 1)) := by simpa only [Fin.rev_rev] using hvx_rev i.rev
  have hkff k : docFeedforwardGain Lxx Lxu Lux Luu fx fu φxx (ocAugState g) (ocAugControl g) k =
      rKff k g := by simp [docFeedforwardGain_def, docQu_def, rKff, Vxx, Quu, hvx k.succ,
        hglam_pt k.succ]
  have hdx (i : Fin (N + 1)) :
      docForwardState Lxx Lxu Lux Luu fx fu φxx (ocAugState g) (ocAugControl g) i = rDx i g := by
    induction i using Fin.induction with
    | zero => rw [docForwardState_zero]; simp [rDx, hglam_pt 0]
    | succ k ih =>
      rw [docForwardState_succ, docForwardControl, ih, hkff k, hrDx_s]; simp [Kfb, hglam_pt k.succ]
  obtain ⟨hinvx, hinvu, hinvl⟩ := ocAug_mkAugCLM rDx
    (fun k ↦ rKff k + Kfb k ∘L rDx k.castSucc) (fun k ↦ rVx k + Vxx k ∘L rDx k) g
  have heq : δz = rInv g := ocAugmented_ext
    (PiLp.ext fun i ↦ by rw [ocAugState_docForwardTraj, hdx i, hinvx])
    (PiLp.ext fun k ↦ by
      rw [ocAugControl_docForwardTraj, docForwardControl, hkff k, hdx k.castSucc]
      exact (hinvu k).symm)
    (PiLp.ext fun i ↦ by
      rw [ocAugCostate_docForwardTraj, docForwardCostate, hvx i, hdx i]
      exact (hinvl i).symm)
  have hKδz : K δz = -g := heq ▸ hKrInv g
  refine ⟨fun _ ↦ rfl, hKδz, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hKδz⟩⟩
  exact sub_eq_zero.mp (stagewiseKktCLM_eq_zero_imp_zero hquu (by rw [map_sub, hw, hKδz, sub_self]))

/-- Backward-forward Riccati algorithm equivalence: stagewise `docQuu` invertibility guarantees
KKT Hessian invertibility, produces the unique solution `δz` to `L_{zz} δz = -∇ L z` via the
backward-forward pass, and accumulates the exact parameter hypergradient `L_{θz} δz`. -/
theorem docAlgorithm_solves_adjoint_and_hypergradient {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ : Θ)
    (hquu : ∀ k : Fin N, (docQuu (ocLagBlockXX ℓ f z θ) (ocLagBlockXU ℓ f z θ)
      (ocLagBlockUX ℓ f z θ) (ocLagBlockUU ℓ f z θ) (ocDynFDerivX f z θ)
      (ocDynFDerivU f z θ) (ocTermBlockXX φ z θ) k).IsInvertible)
    {L : OcAugmented X U N → ℝ} (hLcostate : ocAugCostate (∇ L z) = 0) :
    let Lxx := ocLagBlockXX ℓ f z θ; let Lxu := ocLagBlockXU ℓ f z θ
    let Lux := ocLagBlockUX ℓ f z θ; let Luu := ocLagBlockUU ℓ f z θ
    let fx := ocDynFDerivX f z θ; let fu := ocDynFDerivU f z θ; let φxx := ocTermBlockXX φ z θ
    let δz := docForwardTraj Lxx Lxu Lux Luu fx fu φxx (ocAugState (∇ L z)) (ocAugControl (∇ L z))
    let gθ := docAccumulateGrad (ocInitFDerivTheta ξ θ) (ocDynFDerivTheta f z θ)
      (ocLagBlockThetaX ℓ f z θ) (ocLagBlockThetaU ℓ f z θ) (ocTermBlockThetaX φ z θ) δz
    (ocLagrangianHessianZZ ℓ φ f ξ z θ).IsInvertible ∧
      (∀ k : Fin (N + 1), ocAugCostate δz k =
        docValueGrad Lxx Lxu Lux Luu fx fu φxx (ocAugState (∇ L z)) (ocAugControl (∇ L z)) k +
          docValueHessian Lxx Lxu Lux Luu fx fu φxx k (ocAugState δz k)) ∧
      ocLagrangianHessianZZ ℓ φ f ξ z θ δz = -∇ L z ∧ δz = docAdjointVector ℓ φ f ξ L z θ ∧
      gθ = ocLagrangianHessianThetaZ ℓ φ f ξ z θ δz ∧
      ∀ {zStar : Θ → OcAugmented X U N}, zStar θ = z → DifferentiableAt ℝ L z →
        HasFDerivAt zStar (-(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse ∘L
          ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ →
        HasGradientAt (fun θ' ↦ L (zStar θ')) gθ θ ∧ ∇ (fun θ' ↦ L (zStar θ')) θ = gθ := by
  intro Lxx Lxu Lux Luu fx fu φxx δz gθ
  have hK_eq := stagewiseKktCLM_ocLagBlock_eq_hessianZZ (ξ := ξ) hℓ hφ hf z θ
  obtain ⟨hinvK, hsolve⟩ := stagewiseKktCLM_riccati_solve hquu
  have hinvH : (ocLagrangianHessianZZ ℓ φ f ξ z θ).IsInvertible := hK_eq ▸ hinvK
  obtain ⟨hlam, hKδz, huniq⟩ := hsolve (∇ L z) hLcostate
  have hδz_adj : δz = docAdjointVector ℓ φ f ξ L z θ := by
    have hsol : ocLagrangianHessianZZ ℓ φ f ξ z θ (docAdjointVector ℓ φ f ξ L z θ) = -∇ L z := by
      simp [docAdjointVector_def, map_neg, hinvH.self_apply_inverse]
    exact ((huniq (docAdjointVector ℓ φ f ξ L z θ)).mp (hK_eq.symm ▸ hsol)).symm
  have hgθ : gθ = ocLagrangianHessianThetaZ ℓ φ f ξ z θ δz := by
    dsimp only [gθ]
    rw [docAccumulateGrad_eq_sum, ocLagrangianHessianThetaZ_eq_sum hℓ hφ hf hξ z δz θ]
  refine ⟨hinvH, hlam, hK_eq ▸ hKδz, hδz_adj, hgθ, fun {zStar} hz hLd hfd ↦ ?_⟩
  subst hz; obtain ⟨_, _, hgrad⟩ := hasGradientAt_doc_of_implicit_derivative hℓ hφ hf hξ hinvH hfd
    hLd
  rw [← hδz_adj, ← hgθ] at hgrad; exact ⟨hgrad, hgrad.gradient⟩

/-- End-to-end DOC Riccati hypergradient theorem for an upper-level primal trajectory loss
`L_τ : OcTraj X U N → ℝ` (Problem 4 / `prob:learning_prob`), connecting
`differentiable_optimal_control` (Theorem 5), `ocAugCostate_gradient_liftedLoss`, and
`docAlgorithm_solves_adjoint_and_hypergradient` (Algorithm 1). -/
theorem docAlgorithm_primalLoss_hypergradient {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) {θ₀ : Θ} {τ₀ : OcTraj X U N}
    (hsol : IsParameterizedOcSolution ℓ φ f ξ θ₀ τ₀)
    (hquu : let z₀ := mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)
      ∀ k : Fin N, (docQuu (ocLagBlockXX ℓ f z₀ θ₀) (ocLagBlockXU ℓ f z₀ θ₀)
        (ocLagBlockUX ℓ f z₀ θ₀) (ocLagBlockUU ℓ f z₀ θ₀) (ocDynFDerivX f z₀ θ₀)
        (ocDynFDerivU f z₀ θ₀) (ocTermBlockXX φ z₀ θ₀) k).IsInvertible)
    {L_τ : OcTraj X U N → ℝ} (hLτ : DifferentiableAt ℝ L_τ τ₀) :
    let z₀ := mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)
    let Lxx := ocLagBlockXX ℓ f z₀ θ₀; let Lxu := ocLagBlockXU ℓ f z₀ θ₀
    let Lux := ocLagBlockUX ℓ f z₀ θ₀; let Luu := ocLagBlockUU ℓ f z₀ θ₀
    let fx := ocDynFDerivX f z₀ θ₀; let fu := ocDynFDerivU f z₀ θ₀
    let φxx := ocTermBlockXX φ z₀ θ₀
    let δz := docForwardTraj Lxx Lxu Lux Luu fx fu φxx
      (ocTrajState (∇ L_τ τ₀)) (ocTrajControl (∇ L_τ τ₀))
    let gθ := docAccumulateGrad (ocInitFDerivTheta ξ θ₀) (ocDynFDerivTheta f z₀ θ₀)
      (ocLagBlockThetaX ℓ f z₀ θ₀) (ocLagBlockThetaU ℓ f z₀ θ₀) (ocTermBlockThetaX φ z₀ θ₀) δz
    ∃ zStar : Θ → OcAugmented X U N,
      zStar θ₀ = z₀ ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 ∧
        (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible) ∧
      HasGradientAt (fun θ' ↦ L_τ (ocAugTraj (zStar θ'))) gθ θ₀ ∧
      ∇ (fun θ' ↦ L_τ (ocAugTraj (zStar θ'))) θ₀ = gθ := by
  intro z₀ Lxx Lxu Lux Luu fx fu φxx δz gθ
  have hinv : (ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀).IsInvertible :=
    stagewiseKktCLM_ocLagBlock_eq_hessianZZ (ξ := ξ) hℓ hφ hf z₀ θ₀ ▸
      (stagewiseKktCLM_riccati_solve hquu).1
  obtain ⟨zStar, hz₀, hcd, hev⟩ := differentiable_optimal_control hsol hℓ hφ hf hξ hinv
  let L : OcAugmented X U N → ℝ := fun w ↦ L_τ (ocAugTraj w)
  obtain ⟨hhg, hLcostate⟩ := ocAugCostate_gradient_liftedLoss (z := z₀) hLτ
  obtain ⟨_, _, hKδz, _, hgθ_eq, _⟩ :=
    docAlgorithm_solves_adjoint_and_hypergradient hℓ hφ hf hξ z₀ θ₀ hquu hLcostate
  have hδz_eq : docForwardTraj Lxx Lxu Lux Luu fx fu φxx
      (ocAugState (∇ L z₀)) (ocAugControl (∇ L z₀)) = δz := by
    dsimp only [δz]; rw [hhg.gradient]; rfl
  have hKδz' : ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀ δz = -∇ L z₀ := hδz_eq ▸ hKδz
  have hgθ_eq' : gθ = ocLagrangianHessianThetaZ ℓ φ f ξ z₀ θ₀ δz := by
    dsimp only [gθ]; rw [← hδz_eq]; exact hgθ_eq
  obtain ⟨_, _, hdoc_at⟩ := hev.self_of_nhds
  obtain ⟨_, hgrad_of_kkt⟩ := hdoc_at L (hz₀ ▸ hhg.differentiableAt)
  obtain ⟨hgrad, hgrad_eq⟩ := hgrad_of_kkt δz (hz₀ ▸ hKδz')
  rw [hz₀, ← hgθ_eq'] at hgrad hgrad_eq
  exact ⟨zStar, hz₀, hcd, hev.mono fun θ h ↦ ⟨h.1, h.2.1⟩, hgrad, hgrad_eq⟩
end RiccatiAlgorithm

/-! ### 3. Diff-MPC Gauss-Newton Equivalence (Corollary 6 & Appendix F) -/

section DiffMPC
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- Stage-`k` pure running-cost state Hessian `ℓ_{xx}^{(k)}` along `(z, θ)`. -/
noncomputable def ocCostBlockXX (ℓ : Fin N → X → U → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ ∇ (fun x' ↦ ℓ k x' (ocAugControl z k) θ) x) (ocAugState z k.castSucc)
/-- Stage-`k` pure running-cost cross Hessian `ℓ_{xu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocCostBlockXU (ℓ : Fin N → X → U → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : U →L[ℝ] X :=
  fderiv ℝ (fun u ↦ ∇ (fun x' ↦ ℓ k x' u θ) (ocAugState z k.castSucc)) (ocAugControl z k)
/-- Stage-`k` pure running-cost cross Hessian `ℓ_{ux}^{(k)}` along `(z, θ)`. -/
noncomputable def ocCostBlockUX (ℓ : Fin N → X → U → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : X →L[ℝ] U :=
  fderiv ℝ (fun x ↦ ∇ (fun u' ↦ ℓ k x u' θ) (ocAugControl z k)) (ocAugState z k.castSucc)
/-- Stage-`k` pure running-cost control Hessian `ℓ_{uu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocCostBlockUU (ℓ : Fin N → X → U → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : U →L[ℝ] U :=
  fderiv ℝ (fun u ↦ ∇ (fun u' ↦ ℓ k (ocAugState z k.castSucc) u' θ) u) (ocAugControl z k)
/-- Stage-`k` second-order dynamics contraction `λ_{k+1} ⊗ f_{xx}^{(k)}` along `(z, θ)`. -/
noncomputable def ocDynContractXX (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ (fderiv ℝ (fun x' ↦ f k x' (ocAugControl z k) θ) x).adjoint
    (ocAugCostate z k.succ)) (ocAugState z k.castSucc)
/-- Stage-`k` second-order dynamics contraction `λ_{k+1} ⊗ f_{xu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocDynContractXU (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : U →L[ℝ] X :=
  fderiv ℝ (fun u ↦ (fderiv ℝ (fun x' ↦ f k x' u θ) (ocAugState z k.castSucc)).adjoint
    (ocAugCostate z k.succ)) (ocAugControl z k)
/-- Stage-`k` second-order dynamics contraction `λ_{k+1} ⊗ f_{ux}^{(k)}` along `(z, θ)`. -/
noncomputable def ocDynContractUX (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : X →L[ℝ] U :=
  fderiv ℝ (fun x ↦ (fderiv ℝ (fun u' ↦ f k x u' θ) (ocAugControl z k)).adjoint
    (ocAugCostate z k.succ)) (ocAugState z k.castSucc)
/-- Stage-`k` second-order dynamics contraction `λ_{k+1} ⊗ f_{uu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocDynContractUU (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : U →L[ℝ] U :=
  fderiv ℝ (fun u ↦ (fderiv ℝ (fun u' ↦ f k (ocAugState z k.castSucc) u' θ) u).adjoint
    (ocAugCostate z k.succ)) (ocAugControl z k)

/-- Gauss-Newton / Diff-MPC KKT operator `K` obtained from pure cost Hessians `ocCostBlock*`. -/
noncomputable def diffMpcKktOperator (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    OcAugmented X U N →L[ℝ] OcAugmented X U N :=
  stagewiseKktCLM (ocCostBlockXX ℓ z θ) (ocCostBlockXU ℓ z θ) (ocCostBlockUX ℓ z θ)
    (ocCostBlockUU ℓ z θ) (ocDynFDerivX f z θ) (ocDynFDerivU f z θ) (ocTermBlockXX φ z θ)
theorem diffMpcKktOperator_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    diffMpcKktOperator ℓ φ f z θ = stagewiseKktCLM (ocCostBlockXX ℓ z θ) (ocCostBlockXU ℓ z θ)
      (ocCostBlockUX ℓ z θ) (ocCostBlockUU ℓ z θ) (ocDynFDerivX f z θ) (ocDynFDerivU f z θ)
      (ocTermBlockXX φ z θ) := rfl

private lemma differentiable_partialGrad_of_contDiff_two {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {H : A × B → ℝ} (hH : ContDiff ℝ 2 H) :
    Differentiable ℝ (fun p : A × B ↦ ∇ (fun a ↦ H (a, p.2)) p.1) := by
  let L : (A × B →L[ℝ] ℝ) →L[ℝ] A :=
    (InnerProductSpace.toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ A (A × B) ℝ |>.flip (.inl ℝ A B))
  have heq : (fun p : A × B ↦ ∇ (fun a ↦ H (a, p.2)) p.1) = fun p ↦ L (fderiv ℝ H p) := by
    funext ⟨a, b⟩
    have hfd : HasFDerivAt (fun a' : A ↦ H (a', b)) (fderiv ℝ H (a, b) ∘L .inl ℝ A B) a :=
      (hH.differentiable (by decide) (a, b)).hasFDerivAt.comp a
        ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))
    rw [gradient, hfd.fderiv]; rfl
  rw [heq]; exact L.differentiable.comp ((hH.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero)

private lemma partialGrad_inner_eq_adjoint {A B E : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : A × B → E} (hg : Differentiable ℝ g) (lam : E) (a : A) (b : B) :
    ∇ (fun a' ↦ ⟪lam, g (a', b)⟫_ℝ) a = (fderiv ℝ (fun a' ↦ g (a', b)) a).adjoint lam := by
  have hga : HasFDerivAt (fun a' : A ↦ g (a', b)) (fderiv ℝ g (a, b) ∘L .inl ℝ A B) a :=
    (hg (a, b)).hasFDerivAt.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const b a))
  refine HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr
    ((HasFDerivAt.inner ℝ (hasFDerivAt_const lam a) hga).congr_fderiv ?_)
  ext da; simp [ContinuousLinearMap.adjoint_inner_left, hga.fderiv]

private lemma differentiable_adjoint_fderiv {A B E : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : A × B → E} (hg : ContDiff ℝ 2 g) (lam : E) :
    Differentiable ℝ (fun p : A × B ↦ (fderiv ℝ (fun a' ↦ g (a', p.2)) p.1).adjoint lam) := by
  have heq : (fun p : A × B ↦ (fderiv ℝ (fun a' ↦ g (a', p.2)) p.1).adjoint lam) =
      fun p ↦ ∇ (fun a' ↦ ⟪lam, g (a', p.2)⟫_ℝ) p.1 :=
    funext fun ⟨a, b⟩ ↦ (partialGrad_inner_eq_adjoint (hg.differentiable (by decide)) lam a b).symm
  rw [heq]; exact differentiable_partialGrad_of_contDiff_two (contDiff_const.inner ℝ hg)

/-- Decomposition of `ocLagBlockXX`, `ocLagBlockXU`, `ocLagBlockUX`, `ocLagBlockUU` into pure
running-cost Hessians plus second-order dynamics contractions. -/
theorem ocLagBlock_eq_costBlock_add_dynContract [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {f : Fin N → X → U → Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockXX ℓ f z θ k = ocCostBlockXX ℓ z θ k + ocDynContractXX f z θ k ∧
      ocLagBlockXU ℓ f z θ k = ocCostBlockXU ℓ z θ k + ocDynContractXU f z θ k ∧
      ocLagBlockUX ℓ f z θ k = ocCostBlockUX ℓ z θ k + ocDynContractUX f z θ k ∧
      ocLagBlockUU ℓ f z θ k = ocCostBlockUU ℓ z θ k + ocDynContractUU f z θ k := by
  set x₀ := ocAugState z k.castSucc; set u₀ := ocAugControl z k; set lam₁ := ocAugCostate z k.succ
  have hℓ_xu := (hℓ k).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2
    (fun p : X × U ↦ (p, θ)))
  have hf_xu := (hf k).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2
    (fun p : X × U ↦ (p, θ)))
  have hd_cX := differentiable_partialGrad_of_contDiff_two hℓ_xu
  have hd_dX := differentiable_adjoint_fderiv hf_xu lam₁
  have hd_cU := differentiable_partialGrad_of_contDiff_two (hℓ_xu.comp
    (contDiff_snd.prodMk contDiff_fst))
  have hd_dU := differentiable_adjoint_fderiv (hf_xu.comp (contDiff_snd.prodMk contDiff_fst)) lam₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ocLagBlockXX_def]; simp only [ocStageGradX_def]
    exact fderiv_add ((hd_cX _).comp x₀ (differentiableAt_id.prodMk (differentiableAt_const u₀)))
      ((hd_dX _).comp x₀ (differentiableAt_id.prodMk (differentiableAt_const u₀)))
  · rw [ocLagBlockXU_def]; simp only [ocStageGradX_def]
    exact fderiv_add ((hd_cX _).comp u₀ ((differentiableAt_const x₀).prodMk differentiableAt_id))
      ((hd_dX _).comp u₀ ((differentiableAt_const x₀).prodMk differentiableAt_id))
  · rw [ocLagBlockUX_def]; simp only [ocStageGradU_def]
    exact fderiv_add ((hd_cU _).comp x₀ ((differentiableAt_const u₀).prodMk differentiableAt_id))
      ((hd_dU _).comp x₀ ((differentiableAt_const u₀).prodMk differentiableAt_id))
  · rw [ocLagBlockUU_def]; simp only [ocStageGradU_def]
    exact fderiv_add ((hd_cU _).comp u₀ (differentiableAt_id.prodMk (differentiableAt_const x₀)))
      ((hd_dU _).comp u₀ (differentiableAt_id.prodMk (differentiableAt_const x₀)))

/-- Gauss-Newton equivalence: solving `diffMpcKktOperator ℓ φ f z θ δz = -∇ L z` is equivalent
to running the backward-forward Riccati pass with pure cost Hessians `ocCostBlock*`. -/
theorem diffMpc_riccati_equivalence (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (hquu : ∀ k : Fin N, (docQuu (ocCostBlockXX ℓ z θ) (ocCostBlockXU ℓ z θ)
      (ocCostBlockUX ℓ z θ) (ocCostBlockUU ℓ z θ) (ocDynFDerivX f z θ)
      (ocDynFDerivU f z θ) (ocTermBlockXX φ z θ) k).IsInvertible)
    {L : OcAugmented X U N → ℝ} (hLcostate : ocAugCostate (∇ L z) = 0) :
    (diffMpcKktOperator ℓ φ f z θ).IsInvertible ∧ ∀ δz : OcAugmented X U N,
      diffMpcKktOperator ℓ φ f z θ δz = -∇ L z ↔ δz = docForwardTraj (ocCostBlockXX ℓ z θ)
        (ocCostBlockXU ℓ z θ) (ocCostBlockUX ℓ z θ) (ocCostBlockUU ℓ z θ) (ocDynFDerivX f z θ)
        (ocDynFDerivU f z θ) (ocTermBlockXX φ z θ) (ocAugState (∇ L z)) (ocAugControl (∇ L z)) := by
  obtain ⟨hinv, hsolve⟩ := stagewiseKktCLM_riccati_solve hquu
  exact ⟨hinv, (hsolve (∇ L z) hLcostate).2.2⟩

private lemma dynContract_slice_zero {A B E : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : A × B → E} (hg : ContDiff ℝ 2 g) (lam : E) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {cA : D → A} {cB : D → B} {d₀ : D}
    (hcA : DifferentiableAt ℝ cA d₀) (hcB : DifferentiableAt ℝ cB d₀)
    (hD2 : fderiv ℝ (fderiv ℝ g) (cA d₀, cB d₀) = 0) :
    fderiv ℝ (fun d ↦ (fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam) d₀ = 0 := by
  have hfd := ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    (cA d₀, cB d₀)).hasFDerivAt.comp d₀ (hcA.prodMk hcB).hasFDerivAt
  rw [hD2, ContinuousLinearMap.zero_comp] at hfd
  have hd := ((differentiable_adjoint_fderiv hg lam) _).comp d₀ (hcA.prodMk hcB)
  have hinl a b : fderiv ℝ (fun a' ↦ g (a', b)) a = fderiv ℝ g (a, b) ∘L .inl ℝ A B :=
    ((hg.differentiable (by decide) (a, b)).hasFDerivAt.comp a
      ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const b a))).fderiv
  ext dd; refine ext_inner_right ℝ fun v ↦ ?_
  have heq : (fun d ↦ ⟪(fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam, v⟫_ℝ) =
      fun d ↦ ⟪lam, fderiv ℝ g (cA d, cB d) (v, 0)⟫_ℝ :=
    funext fun d ↦ by rw [ContinuousLinearMap.adjoint_inner_left, hinl]; rfl
  have h1 : HasFDerivAt (fun d ↦ ⟪lam, fderiv ℝ g (cA d, cB d) (v, 0)⟫_ℝ)
      ((innerSL ℝ v) ∘L
        fderiv ℝ (fun d ↦ (fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam) d₀) d₀ := by
    have hi : HasFDerivAt (fun d ↦ ⟪(fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam, v⟫_ℝ)
        ((innerSL ℝ v) ∘L
          fderiv ℝ (fun d ↦ (fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam) d₀) d₀ := by
      refine (HasFDerivAt.inner ℝ (hd.hasFDerivAt : HasFDerivAt (fun d ↦
        (fderiv ℝ (fun a' ↦ g (a', cB d)) (cA d)).adjoint lam) _ d₀)
        (hasFDerivAt_const v d₀)).congr_fderiv ?_
      ext dx; simp [real_inner_comm]; rfl
    exact heq ▸ hi
  have h2 :
      HasFDerivAt (fun d ↦ ⟪lam, fderiv ℝ g (cA d, cB d) (v, (0 : B))⟫_ℝ) (0 : D →L[ℝ] ℝ) d₀ :=
    let hpt := hfd.clm_apply (hasFDerivAt_const ((v, (0 : B)) : A × B) d₀)
    (HasFDerivAt.inner ℝ (hasFDerivAt_const lam d₀) (by simpa using hpt)).congr_fderiv
      (by ext dx; simp)
  simpa [real_inner_comm] using DFunLike.congr_fun (h1.unique h2) dd

/-- When `(x, u) ↦ f k x u θ` has zero second derivative at `(x_k, u_k)`, all contraction blocks
vanish and `diffMpcKktOperator = ocLagrangianHessianZZ`. -/
theorem diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_fderiv_zero
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ)
    (hf2 : ∀ k : Fin N, fderiv ℝ (fderiv ℝ (fun p : X × U ↦ f k p.1 p.2 θ))
      (ocAugState z k.castSucc, ocAugControl z k) = 0) :
    diffMpcKktOperator ℓ φ f z θ = ocLagrangianHessianZZ ℓ φ f ξ z θ := by
  have hzero k : ocDynContractXX f z θ k = 0 ∧ ocDynContractXU f z θ k = 0 ∧
      ocDynContractUX f z θ k = 0 ∧ ocDynContractUU f z θ k = 0 := by
    set x₀ := ocAugState z k.castSucc; set u₀ := ocAugControl z k; set lam₁ := ocAugCostate z k.succ
    let fk : X × U → X := fun p ↦ f k p.1 p.2 θ
    have hfk2 : ContDiff ℝ 2 fk := (hf k).comp (contDiff_id.prodMk contDiff_const)
    let fk' : U × X → X := fun p ↦ fk (p.2, p.1)
    have hfk2' : ContDiff ℝ 2 fk' := hfk2.comp (contDiff_snd.prodMk contDiff_fst)
    have hDfk' : fderiv ℝ (fderiv ℝ fk') (u₀, x₀) = 0 := by
      let swap : U × X →L[ℝ] X × U := .prod (.snd ℝ U X) (.fst ℝ U X)
      let post := ContinuousLinearMap.compL ℝ (U × X) (X × U) X |>.flip swap
      have hfd_eq : fderiv ℝ fk' = fun p : U × X ↦ post (fderiv ℝ fk (swap p)) := funext fun p ↦
        ((hfk2.differentiable (by decide) (swap p)).hasFDerivAt.comp p swap.hasFDerivAt).fderiv
      have h0 : HasFDerivAt (fderiv ℝ fk) (0 : (X × U) →L[ℝ] (X × U →L[ℝ] X)) (x₀, u₀) := by
        rw [← hf2 k]; exact ((hfk2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
          (x₀, u₀)).hasFDerivAt
      rw [hfd_eq]; exact (post.hasFDerivAt.comp (u₀, x₀)
        (h0.comp (u₀, x₀) swap.hasFDerivAt)).fderiv.trans (by simp)
    exact ⟨dynContract_slice_zero hfk2 lam₁ differentiableAt_id (differentiableAt_const u₀) (hf2 k),
      dynContract_slice_zero hfk2 lam₁ (differentiableAt_const x₀) differentiableAt_id (hf2 k),
      dynContract_slice_zero hfk2' lam₁ (differentiableAt_const u₀) differentiableAt_id hDfk',
      dynContract_slice_zero hfk2' lam₁ differentiableAt_id (differentiableAt_const x₀) hDfk'⟩
  rw [diffMpcKktOperator_def, ← stagewiseKktCLM_ocLagBlock_eq_hessianZZ (ξ := ξ) hℓ hφ hf z θ]
  congr 1 <;> ext k <;> simp [ocLagBlock_eq_costBlock_add_dynContract hℓ hf z θ k, hzero k]

/-- For stagewise continuous affine dynamics `f k x u θ = A k θ x + B k θ u + c k θ`, the Gauss-
Newton Diff-MPC KKT operator equals `ocLagrangianHessianZZ`. -/
theorem diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_affine
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {ξ : Θ → X}
    {A : Fin N → Θ → X →L[ℝ] X} {B : Fin N → Θ → U →L[ℝ] X} {c : Fin N → Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2
      (fun p : (X × U) × Θ ↦ A k p.2 p.1.1 + B k p.2 p.1.2 + c k p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    diffMpcKktOperator ℓ φ (fun k x u θ' ↦ A k θ' x + B k θ' u + c k θ') z θ =
      ocLagrangianHessianZZ ℓ φ (fun k x u θ' ↦ A k θ' x + B k θ' u + c k θ') ξ z θ := by
  refine diffMpcKktOperator_eq_ocLagrangianHessianZZ_of_fderiv_zero hℓ hφ hf z θ fun k ↦ ?_
  let L : X × U →L[ℝ] X := A k θ ∘L .fst ℝ X U + B k θ ∘L .snd ℝ X U
  have hfd : fderiv ℝ (fun p : X × U ↦ A k θ p.1 + B k θ p.2 + c k θ) = fun _ ↦ L :=
    funext fun p ↦ ((L.hasFDerivAt (x := p)).add_const (c k θ)).fderiv
  rw [hfd, fderiv_const_apply]
end DiffMPC

/-! ### 4. Incorporating Control Constraints (Appendix G) -/

section ControlConstraints

/-- Stacked box-constraint linear map `G u = (-u, u)` on `Fin m → ℝ`. -/
def boxConstraintMatrix (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) where
  toFun u := (-u, u); map_add' u v := Prod.ext (neg_add u v) rfl
  map_smul' c u := Prod.ext (smul_neg c u).symm rfl
/-- Box-limit vector `μ = (uLow, -uHigh)` whose sign causes `G u - μ ≤ 0` to invert bounds. -/
def paperBoxVector {m : ℕ} (uLow uHigh : Fin m → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) := (uLow, -uHigh)
/-- Sign-repaired box-limit vector `μ = (-uLow, uHigh)` so `G u - μ ≤ 0 ↔ uLow ≤ u ≤ uHigh`. -/
def repairedBoxVector {m : ℕ} (uLow uHigh : Fin m → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (-uLow, uHigh)

/-- Counterexample for the signed box inequality `G u - paperBoxVector uLow uHigh ≤ 0`:
for `uLow = -1`, `uHigh = 1`, `u = 0` satisfies `uLow ≤ u ≤ uHigh`, yet `{v | G v - μ ≤ 0} = ∅`. -/
theorem counterexample_box_control_linear_inequality_sign :
    let uLow : Fin 1 → ℝ := fun _ ↦ -1; let uHigh : Fin 1 → ℝ := fun _ ↦ 1; let u : Fin 1 → ℝ := 0
    uLow ≤ u ∧ u ≤ uHigh ∧ ¬ (boxConstraintMatrix 1 u - paperBoxVector uLow uHigh ≤ 0) ∧
      {v : Fin 1 → ℝ | boxConstraintMatrix 1 v - paperBoxVector uLow uHigh ≤ 0} = ∅ := by
  intro uLow uHigh u
  have hempty : {v : Fin 1 → ℝ | boxConstraintMatrix 1 v - paperBoxVector uLow uHigh ≤ 0} = ∅ := by
    ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hv
    have h1 : (-v 0) - uLow 0 ≤ 0 := hv.1 0; have h2 : v 0 - (-uHigh 0) ≤ 0 := hv.2 0
    simp only [uLow, uHigh] at h1 h2; linarith
  exact ⟨fun _ ↦ by norm_num [uLow, u], fun _ ↦ by norm_num [uHigh, u],
    fun hu ↦ hempty.subset hu, hempty⟩

/-- Repaired linear-inequality equivalence for box control limits `uLow ≤ u ≤ uHigh`. -/
theorem mem_boxControl_iff_repaired_inequality {m : ℕ} (uLow uHigh u : Fin m → ℝ) :
    (uLow ≤ u ∧ u ≤ uHigh ↔ boxConstraintMatrix m u - repairedBoxVector uLow uHigh ≤ 0) ∧
      (uLow ≤ u ∧ u ≤ uHigh ↔ boxConstraintMatrix m u + paperBoxVector uLow uHigh ≤ 0) := by
  have h1 : uLow ≤ u ∧ u ≤ uHigh ↔ boxConstraintMatrix m u - repairedBoxVector uLow uHigh ≤ 0 := by
    simp only [boxConstraintMatrix, repairedBoxVector, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_sub_mk, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Pi.le_def, Pi.sub_apply,
      Pi.zero_apply, sub_neg_eq_add, Pi.add_apply, Pi.neg_apply]
    exact ⟨fun ⟨hl, hh⟩ ↦ ⟨fun i ↦ by linarith [hl i], fun i ↦ by linarith [hh i]⟩,
      fun ⟨hl, hh⟩ ↦ ⟨fun i ↦ by linarith [hl i], fun i ↦ by linarith [hh i]⟩⟩
  have h2 : boxConstraintMatrix m u + paperBoxVector uLow uHigh =
      boxConstraintMatrix m u - repairedBoxVector uLow uHigh := by
    ext i <;> simp [boxConstraintMatrix, paperBoxVector, repairedBoxVector, sub_eq_add_neg]
  exact ⟨h1, by rw [h2]; exact h1⟩

/-- Active-set row annihilation for box constraints: annihilating `G δu` on rows where
`G u - repairedBoxVector uLow uHigh = 0` is equivalent to `δu i = 0` when `u i ∈ {uLow i, uHigh i}`.
-/
theorem activeBoxControl_annihilates_iff {m : ℕ} (uLow uHigh u δu : Fin m → ℝ) :
    (((∀ i : Fin m, (boxConstraintMatrix m u - repairedBoxVector uLow uHigh).1 i = 0 →
          (boxConstraintMatrix m δu).1 i = 0) ∧
        (∀ i : Fin m, (boxConstraintMatrix m u - repairedBoxVector uLow uHigh).2 i = 0 →
          (boxConstraintMatrix m δu).2 i = 0)) ↔
      ∀ i : Fin m, (u i = uLow i ∨ u i = uHigh i) → δu i = 0) ∧
    (((∀ i : Fin m, u i = uLow i → -δu i = 0) ∧ (∀ i : Fin m, u i = uHigh i → δu i = 0)) ↔
      ∀ i : Fin m, (u i = uLow i ∨ u i = uHigh i) → δu i = 0) := by
  have h1 (i : Fin m) : -u i - -uLow i = 0 ↔ u i = uLow i :=
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have hcore : ((∀ i : Fin m, u i = uLow i → -δu i = 0) ∧ (∀ i : Fin m, u i = uHigh i → δu i = 0))
      ↔ ∀ i : Fin m, (u i = uLow i ∨ u i = uHigh i) → δu i = 0 := by
    simp only [neg_eq_zero]
    exact ⟨fun ⟨hl, hh⟩ i h ↦ h.elim (hl i) (hh i),
      fun hall ↦ ⟨fun i hl ↦ hall i (Or.inl hl), fun i hh ↦ hall i (Or.inr hh)⟩⟩
  refine ⟨?_, hcore⟩
  simp only [boxConstraintMatrix, repairedBoxVector, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_sub_mk, Pi.sub_apply, Pi.neg_apply, h1, sub_eq_zero]; exact hcore

/-- Active differentiable control constraints restrict control sensitivities to the Jacobian null
space: if `gAct (uCurve θ') = 0` near `θ`, then `DgAct(u_k) (Du_k dθ) = 0`. -/
theorem activeControl_fderiv_mem_ker {U E Θ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {gAct : U → E} {uCurve : Θ → U} {θ : Θ}
    (hg : DifferentiableAt ℝ gAct (uCurve θ)) (hu : DifferentiableAt ℝ uCurve θ)
    (hact : (fun θ' ↦ gAct (uCurve θ')) =ᶠ[𝓝 θ] 0) :
    gAct (uCurve θ) = 0 ∧ (∀ dθ : Θ, fderiv ℝ gAct (uCurve θ) (fderiv ℝ uCurve θ dθ) = 0) ∧
      LinearMap.range (fderiv ℝ uCurve θ : Θ →ₗ[ℝ] U) ≤
        LinearMap.ker (fderiv ℝ gAct (uCurve θ) : U →ₗ[ℝ] E) := by
  have hpt dθ := DFunLike.congr_fun ((hg.hasFDerivAt.comp θ hu.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : E) θ).congr_of_eventuallyEq hact)) dθ
  exact ⟨hact.self_of_nhds, hpt, by rintro _ ⟨dθ, rfl⟩; exact hpt dθ⟩

section GeneralControlConstraints
variable {X U W E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- Null-space pullback of `Lxu` under `Z : Fin N → W →L[ℝ] U`. -/
noncomputable def constrainedLagBlockXU (Lxu : Fin N → U →L[ℝ] X) (Z : Fin N → W →L[ℝ] U)
    (k : Fin N) : W →L[ℝ] X := Lxu k ∘L Z k
/-- Null-space pullback of `Lux` under `Z : Fin N → W →L[ℝ] U`. -/
noncomputable def constrainedLagBlockUX (Lux : Fin N → X →L[ℝ] U) (Z : Fin N → W →L[ℝ] U)
    (k : Fin N) : X →L[ℝ] W := (Z k).adjoint ∘L Lux k
/-- Null-space pullback of `Luu` under `Z : Fin N → W →L[ℝ] U`. -/
noncomputable def constrainedLagBlockUU (Luu : Fin N → U →L[ℝ] U) (Z : Fin N → W →L[ℝ] U)
    (k : Fin N) : W →L[ℝ] W := (Z k).adjoint ∘L Luu k ∘L Z k
/-- Null-space pullback of `fu` under `Z : Fin N → W →L[ℝ] U`. -/
noncomputable def constrainedDynFDerivU (fu : Fin N → U →L[ℝ] X) (Z : Fin N → W →L[ℝ] U)
    (k : Fin N) : W →L[ℝ] X := fu k ∘L Z k
/-- Null-space pullback of stagewise control gradient `gu` under `Z : Fin N → W →L[ℝ] U`. -/
noncomputable def constrainedControlGrad (gu : Fin N → U) (Z : Fin N → W →L[ℝ] U) (k : Fin N) :
    W := (Z k).adjoint (gu k)

/-- Tangent-space control stationarity on `ker DgAct` reduces via `Z_k` to unconstrained
stationarity on `W` with the pulled-back stagewise blocks. -/
theorem constrainedControl_stationarity_iff (Lux : Fin N → X →L[ℝ] U) (Luu : Fin N → U →L[ℝ] U)
    (fu : Fin N → U →L[ℝ] X) (gu : Fin N → U) (Z : Fin N → W →L[ℝ] U)
    (gAct : Fin N → U → E) (u : Fin N → U) (k : Fin N)
    (hker : LinearMap.range (Z k : W →ₗ[ℝ] U) =
      LinearMap.ker (fderiv ℝ (gAct k) (u k) : U →ₗ[ℝ] E))
    (dx dlamNext : X) (dv : W) :
    (∀ du : U, fderiv ℝ (gAct k) (u k) du = 0 ↔ ∃ w : W, Z k w = du) ∧
      ((∀ du : U, fderiv ℝ (gAct k) (u k) du = 0 →
          ⟪gu k + Lux k dx + Luu k (Z k dv) + (fu k).adjoint dlamNext, du⟫_ℝ = 0) ↔
        constrainedControlGrad gu Z k + constrainedLagBlockUX Lux Z k dx +
          constrainedLagBlockUU Luu Z k dv +
          (constrainedDynFDerivU fu Z k).adjoint dlamNext = 0) := by
  have hmem du : fderiv ℝ (gAct k) (u k) du = 0 ↔ ∃ w : W, Z k w = du := by
    simpa [LinearMap.mem_range, LinearMap.mem_ker] using (SetLike.ext_iff.mp hker du).symm
  refine ⟨hmem, ?_⟩
  set res := gu k + Lux k dx + Luu k (Z k dv) + (fu k).adjoint dlamNext
  have hlhs : (∀ du : U, fderiv ℝ (gAct k) (u k) du = 0 → ⟪res, du⟫_ℝ = 0) ↔
      (Z k).adjoint res = 0 := by
    refine ⟨fun h ↦ ext_inner_right ℝ fun w ↦ ?_, fun h du hdu ↦ ?_⟩
    · rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact h (Z k w) ((hmem (Z k w)).mpr ⟨w, rfl⟩)
    · obtain ⟨w, rfl⟩ := (hmem du).mp hdu
      rw [← ContinuousLinearMap.adjoint_inner_left, h, inner_zero_left]
  rw [hlhs]; simp [res, constrainedControlGrad, constrainedLagBlockUX, constrainedLagBlockUU,
    constrainedDynFDerivU, map_add, ContinuousLinearMap.adjoint_comp]
end GeneralControlConstraints
end ControlConstraints

end Papers.arxiv_2308_08426
