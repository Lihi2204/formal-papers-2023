module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2306_04208.Applications

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sparse Capped-`ℓ₁` Logistic Regression

This module formalizes Section 4.2 (`\label{(4.4)}`–`\label{(4.9)}`, lines 1280–1366) of Chenzheng
Guo and Jing Zhao (`arXiv:2306.04208v1`), covering:

1. **Problem formulation and splitting (`(4.4)`–`(4.7)`)**: empirical logistic loss `logisticLoss`,
   gradient Lipschitz constant `logisticLipConst`, nonconvex capped-`ℓ₁` regularizer
   `cappedL1Penalty`, auxiliary splitting equivalence `isMinOn_sparseLogistic_iff_split`, and
   quadratic-penalty coupling `sparseLogisticQ`.
2. **Standing assumptions and exact coercivity characterization**: `C¹` smoothness and Lipschitz
   gradient bound `norm_gradient_logisticLoss_sub_le`, Assumption 3.1
   (`isBregmanSplitting_sparseLogistic`), the exact directional characterization of coercivity
   (`isCoercive_sparseLogisticObjective_iff`), and Assumption 3.2
   (`isRegularCoupledSplitting_sparseLogistic`).
3. **Subproblem reductions and closed-form capped-`ℓ₁` proximal operator (`(4.8)`–`(4.9)`)**:
   `x`-subproblem simplification (`isMinOn_sparseLogistic_xSubproblemObj_iff`), separable
   `d`-dimensional reduction (`cappedL1MultiObj`, `cappedL1MultiObj_eq_sum`), closed-form 1D
   minimizer (`cappedL1ScalarObj`, `cappedL1Tilde`, `cappedL1Hat`, `cappedL1ProxScalar`,
   `isMinOn_cappedL1ProxScalar`), and componentwise `d`-dimensional `y`-subproblem minimizer
   (`isMinOn_sparseLogistic_ySubproblemObj`).

## Main declarations

- Problem splitting (`\label{(4.4)}`–`\label{(4.7)}`): `logisticLoss`, `logisticLipConst`,
  `cappedL1Penalty`, `isMinOn_sparseLogistic_iff_split`, `sparseLogisticQ`.
- Smoothness, Assumptions 3.1 & 3.2, and coercivity: `hasGradientAt_logisticLoss`,
  `differentiable_logisticLoss`, `norm_gradient_logisticLoss_sub_le`,
  `isBregmanSplitting_sparseLogistic`, `isCoercive_sparseLogisticObjective_iff`,
  `isRegularCoupledSplitting_sparseLogistic`.
- Subproblem closed forms (`\label{(4.8)}`–`\label{(4.9)}`):
  `isMinOn_sparseLogistic_xSubproblemObj_iff`, `cappedL1ScalarObj`, `cappedL1MultiObj`,
  `cappedL1MultiObj_eq_sum`, `cappedL1Tilde`, `cappedL1Hat`, `cappedL1ProxScalar`,
  `isMinOn_cappedL1ProxScalar`, `isMinOn_sparseLogistic_ySubproblemObj`.

## Source correspondence

- `ABPLM.tex`:
  - Section 4.2 problem formulation (`\label{(4.4)}`–`\label{(4.7)}`, lines 1280–1308):
    `logisticLoss`–`isRegularCoupledSplitting_sparseLogistic`.
  - Section 4.2 subproblems (`\label{(4.8)}`–`\label{(4.9)}`, lines 1310–1366):
    `isMinOn_sparseLogistic_xSubproblemObj_iff`–`isMinOn_sparseLogistic_ySubproblemObj`.

## Formalization Notes

- Line 1308 asserts that all standing assumptions hold unconditionally for `(4.7)`, whereas
  coercivity of `L` (Assumption 3.2(i)) holds if and only if no nonzero vector `v ∈ ℝᵈ` satisfies
  `b i * ⟨a i, v⟩ ≥ 0` for all `i` (`isCoercive_sparseLogisticObjective_iff`); see `Errata.lean`
  and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

section SparseLogistic

/-- Empirical logistic loss `f(x) = (1 / n) ∑ᵢ ln(1 + exp(-bᵢ ⟨aᵢ, x⟩))` (`(4.4)`, `(4.7)`). -/
noncomputable def logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))
theorem logisticLoss_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logisticLoss a b x = (1 / (n : ℝ)) * ∑ i, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) := by
  rfl

/-- Gradient Lipschitz constant `(1 / (4 n)) ∑ᵢ bᵢ² ‖aᵢ‖²` of `logisticLoss a b`. -/
noncomputable def logisticLipConst {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) : ℝ := (1 / (4 * (n : ℝ))) * ∑ i, b i ^ 2 * ‖a i‖ ^ 2
theorem logisticLipConst_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    logisticLipConst a b = (1 / (4 * (n : ℝ))) * ∑ i, b i ^ 2 * ‖a i‖ ^ 2 := by rfl

/-- Nonconvex capped-`ℓ₁` regularizer `λ ∑ⱼ min(|yⱼ|, θ)` (`\label{(4.4)}`, line 1284). -/
noncomputable def cappedL1Penalty {d : ℕ} (lam θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * ∑ j, min |y j| θ
theorem cappedL1Penalty_def {d : ℕ} (lam θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    cappedL1Penalty lam θ y = lam * ∑ j, min |y j| θ := by rfl

/-- Equivalence between the unsplit capped-`ℓ₁` logistic regression problem `(4.4)` and the
equality-constrained auxiliary splitting `(4.5)`. -/
theorem isMinOn_sparseLogistic_iff_split {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (lam θ : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun x ↦ logisticLoss a b x + cappedL1Penalty lam θ x) Set.univ xStar ↔
      IsMinOn (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          logisticLoss a b z.fst + cappedL1Penalty lam θ z.snd)
        {z | z.fst = z.snd} (jointPair xStar xStar) := by
  refine ⟨fun hmin z hz ↦ ?_, fun hmin x _ ↦ ?_⟩
  · change logisticLoss a b (jointPair xStar xStar).fst +
        cappedL1Penalty lam θ (jointPair xStar xStar).snd ≤
      logisticLoss a b z.fst + cappedL1Penalty lam θ z.snd
    rw [jointPair_fst, jointPair_snd, ← hz]; exact hmin (Set.mem_univ z.fst)
  · have hle := hmin (show (jointPair x x).fst = (jointPair x x).snd by
      rw [jointPair_fst, jointPair_snd])
    change logisticLoss a b (jointPair xStar xStar).fst +
        cappedL1Penalty lam θ (jointPair xStar xStar).snd ≤
      logisticLoss a b (jointPair x x).fst + cappedL1Penalty lam θ (jointPair x x).snd at hle
    rwa [jointPair_fst, jointPair_snd, jointPair_fst, jointPair_snd] at hle

/-- Penalized capped-`ℓ₁` coupling `Q(x, y) = λ ∑ⱼ min(|yⱼ|, θ) + (μ / 2) ‖x - y‖²` (`(4.7)`). -/
noncomputable def sparseLogisticQ {d : ℕ} (lam θ μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : EReal :=
  ((cappedL1Penalty lam θ z.snd + (μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
theorem sparseLogisticQ_def {d : ℕ} (lam θ μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    sparseLogisticQ lam θ μ z =
      ((cappedL1Penalty lam θ z.snd + (μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := by rfl

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x : X ↦ ∑ i : ι, f i x) := by
  classical
  have hind : ∀ s : Finset ι, Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : X ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hf a).add ih
  exact hind Finset.univ

private lemma continuous_cappedL1Penalty {d : ℕ} (lam θ : ℝ) :
    Continuous (cappedL1Penalty (d := d) lam θ) := by
  have heq : cappedL1Penalty (d := d) lam θ =
      fun y : EuclideanSpace ℝ (Fin d) ↦ lam * ∑ j : Fin d, min |y j| θ := by
    ext y; rw [cappedL1Penalty_def]
  rw [heq]; exact continuous_const.mul <|
    continuous_sum_univ fun j ↦ ((PiLp.continuous_apply 2 _ j).abs).min continuous_const

/-- Standard logistic sigmoid function `σ(t) = exp(t) / (1 + exp(t))`. -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)
theorem logisticSigmoid_def (t : ℝ) :
    logisticSigmoid t = Real.exp t / (1 + Real.exp t) := by rfl

private lemma abs_logisticSigmoid_sub_le (t₁ t₂ : ℝ) :
    |logisticSigmoid t₁ - logisticSigmoid t₂| ≤ (1 / 4 : ℝ) * |t₁ - t₂| := by
  have hd : ∀ t : ℝ, HasDerivAt logisticSigmoid (Real.exp t / (1 + Real.exp t) ^ 2) t := fun t ↦ by
    have hpos : 0 < 1 + Real.exp t := by positivity
    have heq : logisticSigmoid = fun s ↦ 1 - (1 + Real.exp s)⁻¹ := by
      ext s; rw [logisticSigmoid_def]; have hp : 1 + Real.exp s ≠ 0 := by positivity
      field_simp [hp]; ring
    rw [heq]
    exact ((((Real.hasDerivAt_exp t).const_add 1).inv hpos.ne').const_sub 1).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, |Real.exp t / (1 + Real.exp t) ^ 2| ≤ 1 / 4 := fun t ↦ by
    have hpos : 0 < (1 + Real.exp t) ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos t).le hpos.le),
      div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [sq_nonneg (1 - Real.exp t)]
  have haux : ∀ a b : ℝ, a < b → |logisticSigmoid b - logisticSigmoid a| ≤ (1 / 4 : ℝ) * (b - a) :=
    fun a b hab ↦ by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logisticSigmoid _ hab
        (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
      have hdiff : 0 < b - a := sub_pos.2 hab
      rw [eq_div_iff hdiff.ne'] at hc
      rw [← hc, abs_mul, abs_of_pos hdiff]
      exact mul_le_mul_of_nonneg_right (hbound c) hdiff.le
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · rw [abs_sub_comm (logisticSigmoid t₁) _, abs_sub_comm t₁ t₂,
      abs_of_pos (sub_pos.2 hlt)]
    exact haux t₁ t₂ hlt
  · simp
  · rw [abs_of_pos (sub_pos.2 hgt)]; exact haux t₂ t₁ hgt

/-- `HasGradientAt` for `logisticLoss a b`. -/
theorem hasGradientAt_logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logisticLoss a b)
      ((1 / (n : ℝ)) • ∑ i, (-b i * logisticSigmoid (-b i * ⟪a i, x⟫_ℝ)) • a i) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp (-b i * ⟪a i, z⟫_ℝ)))
        ((-b i * logisticSigmoid (-b i * ⟪a i, x⟫_ℝ)) • innerSL ℝ (a i)) x := fun i _ ↦ by
    have h1d : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
        (logisticSigmoid (-b i * ⟪a i, x⟫_ℝ)) (-b i * ⟪a i, x⟫_ℝ) :=
      ((Real.hasDerivAt_exp _).const_add 1).log (by positivity)
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -b i * ⟪a i, z⟫_ℝ)
        ((-b i) • innerSL ℝ (a i)) x := (innerSL ℝ (a i)).hasFDerivAt.const_mul (-b i)
    refine (h1d.comp_hasFDerivAt x hlin).congr_fderiv ?_
    ext v; simp [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hfn : logisticLoss a b = fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 / (n : ℝ)) * ∑ i, Real.log (1 + Real.exp (-b i * ⟪a i, z⟫_ℝ)) := by
    ext z; rw [logisticLoss_def]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.fun_sum hterm).const_mul (1 / (n : ℝ))).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]

theorem differentiable_logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) : Differentiable ℝ (logisticLoss a b) :=
  fun x ↦ (hasGradientAt_logisticLoss a b x).differentiableAt

/-- Lipschitz bound on `∇(logisticLoss a b)` with constant `logisticLipConst a b`. -/
theorem norm_gradient_logisticLoss_sub_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (logisticLoss a b) x₁ - gradient (logisticLoss a b) x₂‖ ≤
      logisticLipConst a b * ‖x₁ - x₂‖ := by
  rw [(hasGradientAt_logisticLoss a b x₁).gradient, (hasGradientAt_logisticLoss a b x₂).gradient,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (n : ℝ)) * ‖∑ i : Fin n,
        ((-b i * logisticSigmoid (-b i * ⟪a i, x₁⟫_ℝ)) • a i -
          (-b i * logisticSigmoid (-b i * ⟪a i, x₂⟫_ℝ)) • a i)‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          ‖(-b i * (logisticSigmoid (-b i * ⟪a i, x₁⟫_ℝ) -
              logisticSigmoid (-b i * ⟪a i, x₂⟫_ℝ))) • a i‖ := by
        gcongr; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← sub_smul]; exact le_of_eq (congrArg (fun r : ℝ ↦ ‖r • a i‖) (by ring))
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ((1 / 4 : ℝ) * (b i ^ 2 * ‖a i‖ ^ 2) * ‖x₁ - x₂‖) := by
        gcongr with i; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
        have hsig := abs_logisticSigmoid_sub_le (-b i * ⟪a i, x₁⟫_ℝ) (-b i * ⟪a i, x₂⟫_ℝ)
        have hdiff : |-b i * ⟪a i, x₁⟫_ℝ - -b i * ⟪a i, x₂⟫_ℝ| ≤ |b i| * (‖a i‖ * ‖x₁ - x₂‖) := by
          rw [show -b i * ⟪a i, x₁⟫_ℝ - -b i * ⟪a i, x₂⟫_ℝ = -b i * ⟪a i, x₁ - x₂⟫_ℝ by
            rw [inner_sub_right]; ring, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (a i) (x₁ - x₂)) (abs_nonneg _)
        have hprod : |b i| * |logisticSigmoid (-b i * ⟪a i, x₁⟫_ℝ) -
            logisticSigmoid (-b i * ⟪a i, x₂⟫_ℝ)| ≤
            (1 / 4 : ℝ) * b i ^ 2 * ‖a i‖ * ‖x₁ - x₂‖ := by
          calc
            |b i| * |logisticSigmoid (-b i * ⟪a i, x₁⟫_ℝ) -
                logisticSigmoid (-b i * ⟪a i, x₂⟫_ℝ)|
              ≤ |b i| * ((1 / 4 : ℝ) * (|b i| * (‖a i‖ * ‖x₁ - x₂‖))) :=
                mul_le_mul_of_nonneg_left
                  (hsig.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))) (abs_nonneg (b i))
            _ = (1 / 4 : ℝ) * (|b i| * |b i|) * ‖a i‖ * ‖x₁ - x₂‖ := by ring
            _ = (1 / 4 : ℝ) * b i ^ 2 * ‖a i‖ * ‖x₁ - x₂‖ := by rw [← sq, sq_abs]
        exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg (a i))).trans_eq (by ring)
    _ = logisticLipConst a b * ‖x₁ - x₂‖ := by
        rw [logisticLipConst_def, ← Finset.sum_mul]; simp only [← Finset.mul_sum]; ring

/-- Standing **Assumption 3.1** (`IsBregmanSplitting`) for sparse capped-`ℓ₁` logistic regression
`(4.7)` (`0 ≤ lam`, `0 ≤ θ`, `0 ≤ μ`). -/
theorem isBregmanSplitting_sparseLogistic {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {lam θ μ θ₁ θ₂ η₁ η₂ : ℝ} {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hlt₁ : logisticLipConst a b < θ₁) (hlt₂ : 0 < θ₂) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hdiff₁ : Differentiable ℝ ϕ₁) (hdiff₂ : Differentiable ℝ ϕ₂)
    (hsc₁ : StrongConvexOn Set.univ θ₁ ϕ₁) (hsc₂ : StrongConvexOn Set.univ θ₂ ϕ₂)
    (hlip₁ : ∀ x₁ x₂, ‖gradient ϕ₁ x₁ - gradient ϕ₁ x₂‖ ≤ η₁ * ‖x₁ - x₂‖)
    (hlip₂ : ∀ y₁ y₂, ‖gradient ϕ₂ y₁ - gradient ϕ₂ y₂‖ ≤ η₂ * ‖y₁ - y₂‖) :
    IsBregmanSplitting (logisticLoss a b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0)
      ϕ₁ ϕ₂ (logisticLipConst a b) 0 θ₁ θ₂ η₁ η₂ := by
  have hLf_nn : 0 ≤ logisticLipConst a b := by
    rw [logisticLipConst_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcd_pen := (contDiff_and_hasGradientAt_half_mul_norm_sub_sq (n := d) μ).1
  have hcont_Q : Continuous (sparseLogisticQ (d := d) lam θ μ) := continuous_coe_real_ereal.comp <|
    ((continuous_cappedL1Penalty lam θ).comp continuous_joint_snd).add hcd_pen.continuous
  refine
    { exists_lower_bound := ⟨0, fun z ↦ ?_⟩
      contDiff_f := contDiff_one_of_differentiable_lip_grad (differentiable_logisticLoss a b)
        hLf_nn (norm_gradient_logisticLoss_sub_le a b)
      contDiff_g := contDiff_const, nonneg_Lf := hLf_nn, nonneg_Lg := le_rfl
      lip_grad_f := norm_gradient_logisticLoss_sub_le a b
      lip_grad_g := fun y₁ y₂ ↦ by
        have hg : ∀ y : EuclideanSpace ℝ (Fin d),
            gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) y = 0 := fun y ↦
          (show HasGradientAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) 0 y by
            rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 y).gradient
        simp [hg]
      proper_Q := isProper_iff_nonempty_effDom.2
        ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, by simp [sparseLogisticQ_def]⟩⟩
      lsc_Q := hcont_Q.lowerSemicontinuous
      diff_ϕ₁ := hdiff₁, diff_ϕ₂ := hdiff₂, strongConvex_ϕ₁ := hsc₁, strongConvex_ϕ₂ := hsc₂
      lt_θ₁ := hlt₁, lt_θ₂ := hlt₂, nonneg_η₁ := hη₁, nonneg_η₂ := hη₂
      lip_grad_ϕ₁ := hlip₁, lip_grad_ϕ₂ := hlip₂ }
  rw [objectiveL_def, sparseLogisticQ_def, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hf_nn : 0 ≤ logisticLoss a b z.fst := by
    rw [logisticLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      Real.log_nonneg (by linarith [Real.exp_pos (-b i * ⟪a i, z.fst⟫_ℝ)]))
  have hcap_nn : 0 ≤ cappedL1Penalty lam θ z.snd := by
    rw [cappedL1Penalty_def]
    exact mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ le_min (abs_nonneg _) hθ)
  have hpen_nn : 0 ≤ (μ / 2) * ‖z.fst - z.snd‖ ^ 2 := by positivity
  linarith

/-- **Exact coercivity characterization** for the sparse capped-`ℓ₁` logistic objective `(4.6)`
(`0 < n`, `0 ≤ lam`, `0 ≤ θ`, `0 < μ`): `objectiveL` is coercive iff for every nonzero direction
`v ∈ ℝᵈ` there exists a sample `i` with `b i * ⟨a i, v⟩ < 0`. -/
theorem isCoercive_sparseLogisticObjective_iff {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {lam θ μ : ℝ}
    (hn : 0 < n) (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hμ : 0 < μ) :
    VariationalAnalysis.IsCoercive
        (objectiveL (logisticLoss a b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0)) ↔
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ i : Fin n, b i * ⟪a i, v⟫_ℝ < 0 := by
  have hL_eq : ∀ {d' : ℕ} (a' : Fin n → EuclideanSpace ℝ (Fin d'))
      (z : WithLp 2 (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin d'))),
      objectiveL (logisticLoss a' b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0) z =
        ((logisticLoss a' b z.fst + cappedL1Penalty lam θ z.snd +
          (μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := fun a' z ↦ by
    rw [objectiveL_def, sparseLogisticQ_def, EReal.coe_zero, add_zero, ← EReal.coe_add, add_assoc]
  constructor
  · intro hcoer v hv; by_contra! hge
    let C : ℝ := Real.log 2 + lam * (d : ℝ) * θ
    obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer (C + 1)
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv; let t : ℝ := max R 0 / ‖v‖ + 1
    have ht_pos : 0 < t := by positivity
    let z := jointPair (t • v) (t • v)
    have hz_norm : R ≤ ‖z‖ := by
      have h1 : ‖t • v‖ ≤ ‖z‖ := norm_fst_le_jointPair (t • v) (t • v)
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
      have htv : max R 0 + ‖v‖ = t * ‖v‖ := by dsimp [t]; field_simp [hvn.ne']
      linarith [le_max_left R 0]
    have hge_M : ((C + 1 : ℝ) : EReal) ≤
        objectiveL (logisticLoss a b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0) z := hR z hz_norm
    rw [hL_eq a z, EReal.coe_le_coe_iff] at hge_M
    have hlog_ub : logisticLoss a b (t • v) ≤ Real.log 2 := by
      rw [logisticLoss_def]
      have hsum : ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, t • v⟫_ℝ)) ≤
          ∑ _i : Fin n, Real.log 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Real.log_le_log (by positivity) ?_
        have hnp : -b i * ⟪a i, t • v⟫_ℝ ≤ 0 := by rw [real_inner_smul_right]; nlinarith [hge i]
        linarith [Real.exp_le_one_iff.2 hnp]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      calc
        (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, t • v⟫_ℝ))
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = Real.log 2 := by field_simp [hn_pos.ne']
    have hcap_ub : cappedL1Penalty lam θ (t • v) ≤ lam * (d : ℝ) * θ := by
      rw [cappedL1Penalty_def]
      have hs : ∑ j : Fin d, min |(t • v) j| θ ≤ (d : ℝ) * θ := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ min_le_right |(t • v) j| θ
      nlinarith
    dsimp only [z] at hge_M
    rw [jointPair_fst, jointPair_snd, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero] at hge_M
    linarith
  · intro hdir; rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
    cases d with
    | zero =>
      refine ⟨1, fun z hz ↦ ?_⟩
      have hz0 : z = 0 := by
        rw [← jointPair_eta z, ← jointPair_eta 0, jointPair_eq_iff]
        exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rw [hz0, norm_zero] at hz; linarith
    | succ d' =>
      let φ : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ :=
        fun v ↦ ∑ i : Fin n, max 0 (-b i * ⟪a i, v⟫_ℝ)
      have hφ_cont : Continuous φ := continuous_sum_univ fun i ↦
        continuous_const.max (continuous_const.mul (continuous_const.inner continuous_id))
      let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1
      have hS₁_ne : S₁.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S₁]⟩
      obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
        (isCompact_sphere 0 1).exists_isMinOn hS₁_ne hφ_cont.continuousOn
      have hδ_pos : 0 < φ v₀ := by
        have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀S
        obtain ⟨i₀, hi₀⟩ := hdir v₀ hv₀_ne
        exact lt_of_lt_of_le (lt_max_of_lt_right (by linarith))
          (Finset.single_le_sum (fun i _ ↦ le_max_left _ _) (Finset.mem_univ i₀))
      set δ : ℝ := φ v₀ / (n : ℝ); have hδn_pos : 0 < δ := div_pos hδ_pos (Nat.cast_pos.2 hn)
      have hlog_lb : ∀ x : EuclideanSpace ℝ (Fin (d' + 1)), δ * ‖x‖ ≤ logisticLoss a b x := by
        intro x
        have hφ_lb : φ v₀ * ‖x‖ ≤ φ x := by
          by_cases hx0 : x = 0
          · subst hx0; simp [φ]
          · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
            have huS : ‖x‖⁻¹ • x ∈ S₁ := by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_pos.2 hxn).le, inv_mul_cancel₀ hxn.ne']
            have hle : φ v₀ ≤ φ (‖x‖⁻¹ • x) := hv₀_min huS
            have hhom : φ (‖x‖⁻¹ • x) = ‖x‖⁻¹ * φ x := by
              dsimp only [φ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_right, mul_max_of_nonneg _ _ (inv_pos.2 hxn).le, mul_zero]
              congr 1; ring
            rw [hhom] at hle; have hm := mul_le_mul_of_nonneg_right hle hxn.le
            rwa [mul_comm (‖x‖⁻¹) (φ x), inv_mul_cancel_right₀ hxn.ne'] at hm
        have hφ_le_sum : φ x ≤ ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ max_le
            (Real.log_nonneg (by linarith [Real.exp_pos (-b i * ⟪a i, x⟫_ℝ)])) ?_
          have hexp := Real.log_le_log (Real.exp_pos _)
            (by linarith : Real.exp (-b i * ⟪a i, x⟫_ℝ) ≤ 1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))
          rwa [Real.log_exp] at hexp
        rw [logisticLoss_def]; calc
          δ * ‖x‖ = (1 / (n : ℝ)) * (φ v₀ * ‖x‖) := by dsimp [δ]; ring
          _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) :=
            mul_le_mul_of_nonneg_left (hφ_lb.trans hφ_le_sum) (by positivity)
      let R : ℝ := max (4 * (max M 0 + 1) / δ) (2 * Real.sqrt (2 * (max M 0 + 1) / μ))
      refine ⟨R, fun z hz ↦ ?_⟩
      change (M : EReal) ≤ objectiveL (logisticLoss a b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0) z
      rw [hL_eq a z, EReal.coe_le_coe_iff]
      have hcap_nn : 0 ≤ cappedL1Penalty lam θ z.snd := by
        rw [cappedL1Penalty_def]
        exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ le_min (abs_nonneg _) hθ)
      have hz_tri : ‖z‖ ≤ 2 * ‖z.fst‖ + ‖z.fst - z.snd‖ := by
        have h1 : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by simpa using norm_jointPair_le_add z.fst z.snd
        have h2 : ‖z.snd‖ ≤ ‖z.fst‖ + ‖z.fst - z.snd‖ := by
          conv_lhs => rw [show z.snd = z.fst - (z.fst - z.snd) by abel]
          exact norm_sub_le _ _
        linarith
      by_cases hfst : R / 4 ≤ ‖z.fst‖
      · have h1 : max M 0 + 1 ≤ δ * (R / 4) := by
          have := (div_le_iff₀ hδn_pos).1 (le_max_left (4 * (max M 0 + 1) / δ)
            (2 * Real.sqrt (2 * (max M 0 + 1) / μ))); linarith
        have h2 : δ * (R / 4) ≤ logisticLoss a b z.fst :=
          (mul_le_mul_of_nonneg_left hfst hδn_pos.le).trans (hlog_lb z.fst)
        linarith [le_max_left M 0, show 0 ≤ (μ / 2) * ‖z.fst - z.snd‖ ^ 2 by positivity]
      · have hdiff_ge : R / 2 ≤ ‖z.fst - z.snd‖ := by linarith
        have hR2 : Real.sqrt (2 * (max M 0 + 1) / μ) ≤ R / 2 := by
          linarith [le_max_right (4 * (max M 0 + 1) / δ) (2 * Real.sqrt (2 * (max M 0 + 1) / μ))]
        have hsq_ge : 2 * (max M 0 + 1) / μ ≤ ‖z.fst - z.snd‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR2.trans hdiff_ge) 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hpen_ge : max M 0 + 1 ≤ (μ / 2) * ‖z.fst - z.snd‖ ^ 2 := by
          have := (div_le_iff₀ hμ).1 hsq_ge; linarith
        linarith [le_max_left M 0, hlog_lb z.fst, mul_nonneg hδn_pos.le (norm_nonneg z.fst)]

/-- Standing **Assumption 3.2** (`IsRegularCoupledSplitting`) for sparse capped-`ℓ₁` logistic
regression `(4.7)` under the positive-nonseparability condition. -/
theorem isRegularCoupledSplitting_sparseLogistic {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {lam θ μ : ℝ}
    (hn : 0 < n) (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hμ : 0 < μ)
    (hdir : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ i : Fin n, b i * ⟪a i, v⟫_ℝ < 0) :
    IsRegularCoupledSplitting (logisticLoss a b) (sparseLogisticQ lam θ μ) (fun _ ↦ 0) := by
  obtain ⟨hcd_pen, hgrad_pen⟩ := contDiff_and_hasGradientAt_half_mul_norm_sub_sq (n := d) μ
  refine
    { coercive_L := (isCoercive_sparseLogisticObjective_iff a b hn hlam hθ hμ).2 hdir
      isClosed_effDom_Q := by
        have hdom : effDom (sparseLogisticQ (d := d) lam θ μ) = Set.univ := by
          ext z; rw [mem_effDom_iff, sparseLogisticQ_def]
          exact iff_of_true (EReal.coe_ne_top _) trivial
        exact hdom ▸ isClosed_univ
      subdiff_prod_subset := fun x y hdom px hpx py hpy ↦ by
        have heq : sparseLogisticQ (d := d) lam θ μ = fun z ↦
            ((0 : EReal) + (cappedL1Penalty lam θ z.snd : EReal)) +
              (((μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := by
          ext z; simp [sparseLogisticQ_def, EReal.coe_add]
        rw [heq] at hdom hpx hpy ⊢
        exact subdiff_prod_subset_of_sep_add_contDiff
          (fun _ ↦ EReal.zero_ne_bot) (fun _ ↦ EReal.coe_ne_bot _)
          hcd_pen (fun u v ↦ by simpa using hgrad_pen (jointPair u v)) hdom hpx hpy
      exists_decomposition :=
        ⟨fun x y ↦ cappedL1Penalty lam θ y + (μ / 2) * ‖x - y‖ ^ 2, fun _ ↦ 0,
          fun _ ↦ EReal.zero_ne_bot, fun x y ↦ by simp [sparseLogisticQ_def], continuousOn_const,
          (((continuous_cappedL1Penalty lam θ).comp continuous_joint_snd).add
            hcd_pen.continuous).continuousOn,
          fun y ↦ contDiff_const.add <|
            (show (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖x - y‖ ^ 2) =
                fun x ↦ sqEuclideanPotential μ (x - y) by ext x; rw [sqEuclideanPotential_def]) ▸
              (contDiff_one_of_differentiable_lip_grad (differentiable_sqEuclideanPotential μ)
                (abs_nonneg μ) (norm_gradient_sqEuclideanPotential_sub_le μ)).comp
                  (contDiff_id.sub contDiff_const),
          fun D₁ D₂ _ _ _ ↦ by
            have hg : ∀ x y : EuclideanSpace ℝ (Fin d),
                gradient (fun u ↦ cappedL1Penalty lam θ y + (μ / 2) * ‖u - y‖ ^ 2) x =
                  μ • (x - y) := fun x y ↦ by
              have hfn :
                  (fun u : EuclideanSpace ℝ (Fin d) ↦
                    cappedL1Penalty lam θ y + (μ / 2) * ‖u - y‖ ^ 2) =
                  fun u ↦ cappedL1Penalty lam θ y + sqEuclideanPotential μ (u - y) := by
                ext u; rw [sqEuclideanPotential_def]
              rw [hfn]
              exact (show HasGradientAt
                  (fun u ↦ cappedL1Penalty lam θ y + sqEuclideanPotential μ (u - y))
                  (μ • (x - y)) x by
                rw [hasGradientAt_iff_hasFDerivAt]
                exact (((hasGradientAt_sqEuclideanPotential μ (x - y)).hasFDerivAt.comp x
                  ((hasFDerivAt_id x).sub_const y)).const_add
                  (cappedL1Penalty lam θ y)).congr_fderiv (by ext v; rfl)).gradient
            refine ⟨μ + 1, by positivity, fun x _ y _ y' _ ↦ ?_⟩
            rw [hg, hg, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le,
              norm_sub_rev y' y]; nlinarith [norm_nonneg (y - y')]⟩ }

/-- Reduction of the sparse logistic `x`-subproblem by dropping the `x`-independent term
`cappedL1Penalty lam θ yHat` (`ABPLM.tex`, lines 1313–1315). -/
theorem isMinOn_sparseLogistic_xSubproblemObj_iff {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam θ μ : ℝ)
    (ϕ₁ : EuclideanSpace ℝ (Fin d) → ℝ) (xHat yHat xNext : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (xSubproblemObj (logisticLoss a b) (sparseLogisticQ lam θ μ) ϕ₁ xHat yHat)
      Set.univ xNext ↔
    IsMinOn (fun x ↦ (μ / 2) * ‖x - yHat‖ ^ 2 + ⟪gradient (logisticLoss a b) xHat, x⟫_ℝ +
      bregmanDivergence ϕ₁ x xHat) Set.univ xNext := by
  have hobj : ∀ x,
      xSubproblemObj (logisticLoss a b) (sparseLogisticQ lam θ μ) ϕ₁ xHat yHat x =
        ((cappedL1Penalty lam θ yHat +
          ((μ / 2) * ‖x - yHat‖ ^ 2 + ⟪gradient (logisticLoss a b) xHat, x⟫_ℝ +
            bregmanDivergence ϕ₁ x xHat) : ℝ) : EReal) := fun x ↦ by
    rw [xSubproblemObj_def, sparseLogisticQ_def, jointPair_fst, jointPair_snd, ← EReal.coe_add]
    congr 1; ring
  constructor <;> intro hmin x _
  · have hle := hmin (Set.mem_univ x)
    change xSubproblemObj _ _ _ _ _ xNext ≤ xSubproblemObj _ _ _ _ _ x at hle
    rw [hobj xNext, hobj x, EReal.coe_le_coe_iff] at hle
    exact le_of_add_le_add_left hle
  · change xSubproblemObj _ _ _ _ _ xNext ≤ xSubproblemObj _ _ _ _ _ x
    rw [hobj xNext, hobj x, EReal.coe_le_coe_iff]
    exact add_le_add_right (hmin (Set.mem_univ x)) _

/-- Scalar 1D capped-`ℓ₁` proximal objective `(1 / 2) (y - u)² + (λ / t) min(|y|, θ)` (`(4.9)`). -/
noncomputable def cappedL1ScalarObj (lam t θ u y : ℝ) : ℝ :=
  (1 / 2) * (y - u) ^ 2 + (lam / t) * min |y| θ
theorem cappedL1ScalarObj_def (lam t θ u y : ℝ) :
    cappedL1ScalarObj lam t θ u y = (1 / 2) * (y - u) ^ 2 + (lam / t) * min |y| θ := by rfl

/-- Multi-dimensional rescaled `y`-subproblem objective
`h(t, y, u) = (λ / t) ∑ⱼ min(|yⱼ|, θ) + (1 / 2) ‖y - u‖²` (`\label{(4.8)}`, line 1331). -/
noncomputable def cappedL1MultiObj {d : ℕ} (lam t θ : ℝ) (u y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam / t) * ∑ j, min |y j| θ + (1 / 2) * ‖y - u‖ ^ 2
theorem cappedL1MultiObj_def {d : ℕ} (lam t θ : ℝ) (u y : EuclideanSpace ℝ (Fin d)) :
    cappedL1MultiObj lam t θ u y = (lam / t) * ∑ j, min |y j| θ + (1 / 2) * ‖y - u‖ ^ 2 := by rfl

/-- Coordinatewise separability of `cappedL1MultiObj` (`ABPLM.tex`, lines 1334–1338). -/
theorem cappedL1MultiObj_eq_sum {d : ℕ} (lam t θ : ℝ) (u y : EuclideanSpace ℝ (Fin d)) :
    cappedL1MultiObj lam t θ u y = ∑ j : Fin d, cappedL1ScalarObj lam t θ (u j) (y j) := by
  rw [cappedL1MultiObj_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cappedL1ScalarObj_def]; ring

/-- Outer-branch candidate `ỹ = sign(u) max(θ, |u|)` (line 1357). -/
noncomputable def cappedL1Tilde (θ u : ℝ) : ℝ := Real.sign u * max θ |u|
theorem cappedL1Tilde_def (θ u : ℝ) : cappedL1Tilde θ u = Real.sign u * max θ |u| := by rfl

/-- Inner soft-thresholded candidate `ŷ = sign(u) min(θ, max(0, |u| - λ / t))` (line 1358). -/
noncomputable def cappedL1Hat (lam t θ u : ℝ) : ℝ :=
  Real.sign u * min θ (max 0 (|u| - lam / t))
theorem cappedL1Hat_def (lam t θ u : ℝ) :
    cappedL1Hat lam t θ u = Real.sign u * min θ (max 0 (|u| - lam / t)) := by rfl

/-- Closed-form 1D capped-`ℓ₁` proximal minimizer (lines 1363–1366). -/
noncomputable def cappedL1ProxScalar (lam t θ u : ℝ) : ℝ :=
  if cappedL1ScalarObj lam t θ u (cappedL1Tilde θ u) ≤
      cappedL1ScalarObj lam t θ u (cappedL1Hat lam t θ u) then
    cappedL1Tilde θ u
  else cappedL1Hat lam t θ u
theorem cappedL1ProxScalar_def (lam t θ u : ℝ) :
    cappedL1ProxScalar lam t θ u =
      if cappedL1ScalarObj lam t θ u (cappedL1Tilde θ u) ≤
          cappedL1ScalarObj lam t θ u (cappedL1Hat lam t θ u) then
        cappedL1Tilde θ u
      else cappedL1Hat lam t θ u := by rfl

private lemma isMinOn_cappedL1ProxScalar_of_pos {lam t θ u : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hθ : 0 < θ) (hu : 0 < u) :
    IsMinOn (cappedL1ScalarObj lam t θ u) Set.univ (cappedL1ProxScalar lam t θ u) := by
  intro y _; set α : ℝ := lam / t; have hα : 0 < α := div_pos hlam ht
  have hval_prox : cappedL1ScalarObj lam t θ u (cappedL1ProxScalar lam t θ u) =
      min (cappedL1ScalarObj lam t θ u (cappedL1Tilde θ u))
        (cappedL1ScalarObj lam t θ u (cappedL1Hat lam t θ u)) := by
    rw [cappedL1ProxScalar_def]; split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  rw [hval_prox]
  have habs_le : cappedL1ScalarObj lam t θ u |y| ≤ cappedL1ScalarObj lam t θ u y := by
    rw [cappedL1ScalarObj_def, cappedL1ScalarObj_def, abs_abs]; nlinarith [le_abs_self y, sq_abs y]
  refine le_trans ?_ habs_le
  set z : ℝ := |y|; have hz : 0 ≤ z := abs_nonneg y
  have htilde : cappedL1Tilde θ u = max θ u := by
    rw [cappedL1Tilde_def, Real.sign_of_pos hu, abs_of_pos hu, one_mul]
  have hhat : cappedL1Hat lam t θ u = min θ (max 0 (u - α)) := by
    rw [cappedL1Hat_def, Real.sign_of_pos hu, abs_of_pos hu, one_mul]
  by_cases hθz : θ ≤ z
  · refine (min_le_left _ _).trans ?_
    rw [htilde, cappedL1ScalarObj_def, cappedL1ScalarObj_def,
      abs_of_pos (hθ.trans_le (le_max_left θ u)), min_eq_right (le_max_left θ u),
      abs_of_nonneg hz, min_eq_right hθz]
    rcases le_total θ u with htu | hut
    · rw [max_eq_right htu, sub_self]; nlinarith [sq_nonneg (z - u)]
    · rw [max_eq_left hut]; nlinarith
  · push Not at hθz; refine (min_le_right _ _).trans ?_
    set yh : ℝ := min θ (max 0 (u - α))
    have hyh_nn : 0 ≤ yh := le_min hθ.le (le_max_left 0 _)
    have hyh_le : yh ≤ θ := min_le_left _ _
    rw [hhat, cappedL1ScalarObj_def, cappedL1ScalarObj_def, abs_of_nonneg hyh_nn,
      min_eq_left hyh_le, abs_of_nonneg hz, min_eq_left hθz.le]
    change (1 / 2) * (yh - u) ^ 2 + α * yh ≤ (1 / 2) * (z - u) ^ 2 + α * z
    have hid : ∀ s : ℝ, (1 / 2) * (s - u) ^ 2 + α * s =
        (1 / 2) * (s - (u - α)) ^ 2 + α * u - (1 / 2) * α ^ 2 := fun _ ↦ by ring
    rw [hid yh, hid z]
    have hproj : (yh - (u - α)) ^ 2 ≤ (z - (u - α)) ^ 2 := by
      dsimp only [yh]; rcases le_total (u - α) 0 with hw0 | hw0
      · rw [max_eq_left hw0, min_eq_right hθ.le]; nlinarith
      · rw [max_eq_right hw0]; rcases le_total θ (u - α) with hθw | hwθ
        · rw [min_eq_left hθw]; nlinarith [hθz.le]
        · rw [min_eq_right hwθ, sub_self]; nlinarith [sq_nonneg (z - (u - α))]
    linarith

/-- Global optimality of `cappedL1ProxScalar` for the 1D nonconvex capped-`ℓ₁` subproblem `(4.9)`
for all `0 < lam`, `0 < t`, `0 < θ`, and `u ∈ ℝ`. -/
theorem isMinOn_cappedL1ProxScalar {lam t θ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hθ : 0 < θ)
    (u : ℝ) :
    IsMinOn (cappedL1ScalarObj lam t θ u) Set.univ (cappedL1ProxScalar lam t θ u) := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · intro y _
    have hsym_obj : ∀ v s : ℝ, cappedL1ScalarObj lam t θ (-v) (-s) =
        cappedL1ScalarObj lam t θ v s := fun v s ↦ by
      rw [cappedL1ScalarObj_def, cappedL1ScalarObj_def, abs_neg]; ring
    have ht_neg : cappedL1Tilde θ u = -cappedL1Tilde θ (-u) := by
      rw [cappedL1Tilde_def, cappedL1Tilde_def, Real.sign_neg, abs_neg]; ring
    have hh_neg : cappedL1Hat lam t θ u = -cappedL1Hat lam t θ (-u) := by
      rw [cappedL1Hat_def, cappedL1Hat_def, Real.sign_neg, abs_neg]; ring
    have hp_neg : cappedL1ProxScalar lam t θ u = -cappedL1ProxScalar lam t θ (-u) := by
      rw [cappedL1ProxScalar_def, cappedL1ProxScalar_def, ht_neg, hh_neg]
      have h1 := hsym_obj (-u) (cappedL1Tilde θ (-u))
      have h2 := hsym_obj (-u) (cappedL1Hat lam t θ (-u))
      rw [neg_neg] at h1 h2; rw [h1, h2]; split_ifs <;> rfl
    have hpos := isMinOn_cappedL1ProxScalar_of_pos hlam ht hθ (neg_pos.2 hu_neg)
      (Set.mem_univ (-y))
    change cappedL1ScalarObj lam t θ u (cappedL1ProxScalar lam t θ u) ≤
      cappedL1ScalarObj lam t θ u y
    have heq1 := hsym_obj (-u) (cappedL1ProxScalar lam t θ (-u))
    have heq2 := hsym_obj (-u) (-y); simp only [neg_neg] at heq1 heq2
    rw [hp_neg, heq1, heq2]; exact hpos
  · intro y _
    have hp0 : cappedL1ProxScalar lam t θ 0 = 0 := by
      simp [cappedL1ProxScalar_def, cappedL1Tilde_def, cappedL1Hat_def]
    change cappedL1ScalarObj lam t θ 0 (cappedL1ProxScalar lam t θ 0) ≤
      cappedL1ScalarObj lam t θ 0 y
    rw [hp0, cappedL1ScalarObj_def, cappedL1ScalarObj_def]
    simp only [sub_zero, zero_pow two_ne_zero, mul_zero, abs_zero, min_eq_left hθ.le, add_zero]
    linarith [show 0 ≤ (1 / 2 : ℝ) * y ^ 2 by positivity,
      mul_nonneg (div_pos hlam ht).le (le_min (abs_nonneg y) hθ.le)]
  · exact isMinOn_cappedL1ProxScalar_of_pos hlam ht hθ hu_pos

/-- Componentwise closed-form global minimizer of the `d`-dimensional `y`-subproblem for sparse
capped-`ℓ₁` logistic regression (`\label{(4.8)}`–`\label{(4.9)}`, lines 1322–1366). -/
theorem isMinOn_sparseLogistic_ySubproblemObj {d : ℕ} {lam θ μ η : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hμ : 0 < μ) (hη : 0 < η)
    (xNext yHat : EuclideanSpace ℝ (Fin d)) :
    let u := (1 / (μ + η)) • (η • yHat + μ • xNext)
    let yStar : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j ↦ cappedL1ProxScalar lam (μ + η) θ (u j))
    IsMinOn (ySubproblemObj (sparseLogisticQ lam θ μ) (fun _ ↦ 0) (sqEuclideanPotential η)
      xNext yHat) Set.univ yStar := by
  intro u yStar y _; have ht : 0 < μ + η := add_pos hμ hη
  have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) yHat = 0 :=
    (show HasGradientAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) 0 yHat by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 yHat).gradient
  have hobj : ∀ w : EuclideanSpace ℝ (Fin d),
      ySubproblemObj (sparseLogisticQ lam θ μ) (fun _ ↦ 0) (sqEuclideanPotential η) xNext yHat w =
        (((μ + η) * ∑ j : Fin d, cappedL1ScalarObj lam (μ + η) θ (u j) (w j) +
          ∑ j : Fin d, (μ * η / (2 * (μ + η))) * (xNext j - yHat j) ^ 2 : ℝ) : EReal) := by
    intro w; rw [ySubproblemObj_def, sparseLogisticQ_def, jointPair_fst, jointPair_snd, hg0,
      inner_zero_left, zero_add, bregmanDivergence_sqEuclideanPotential, ← EReal.coe_add]
    congr 1
    rw [cappedL1Penalty_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cappedL1ScalarObj_def]
    have huj : u j = (1 / (μ + η)) * (η * yHat j + μ * xNext j) := by simp [u, mul_add]
    rw [huj]; have ht_ne : μ + η ≠ 0 := ht.ne'; field_simp [ht_ne]; ring
  change ySubproblemObj _ _ _ _ _ yStar ≤ ySubproblemObj _ _ _ _ _ y
  rw [hobj yStar, hobj y, EReal.coe_le_coe_iff]
  have hsum_le : ∑ j : Fin d, cappedL1ScalarObj lam (μ + η) θ (u j) (yStar j) ≤
      ∑ j : Fin d, cappedL1ScalarObj lam (μ + η) θ (u j) (y j) :=
    Finset.sum_le_sum fun j _ ↦
      isMinOn_cappedL1ProxScalar hlam ht hθ (u j) (Set.mem_univ (y j))
  linarith [mul_le_mul_of_nonneg_left hsum_le ht.le]

/-- **Joint Intended-Domain Non-Vacuity Witness (Section 4.2)**: on a 2-sample 1D dataset with
labels `b = ![1, -1]`, `IsBregmanSplitting` and `IsRegularCoupledSplitting` (including coercivity
of `objectiveL`) hold simultaneously for sparse capped-`ℓ₁` logistic regression (`λ = 1, θ = 1,
μ = 1`). -/
theorem sparseLogistic_joint_witness :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let b : Fin 2 → ℝ := ![1, -1]
    (∀ i, b i = -1 ∨ b i = 1) ∧
    IsBregmanSplitting (logisticLoss a b) (sparseLogisticQ 1 1 1) (fun _ ↦ 0)
      (sqEuclideanPotential (logisticLipConst a b + 1)) (sqEuclideanPotential 1)
      (logisticLipConst a b) 0 (logisticLipConst a b + 1) 1
      (logisticLipConst a b + 1) 1 ∧
    IsRegularCoupledSplitting (logisticLoss a b) (sparseLogisticQ 1 1 1) (fun _ ↦ 0) := by
  intro a b
  have hLf_nn : 0 ≤ logisticLipConst a b := by
    rw [logisticLipConst_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 → ∃ i : Fin 2, b i * ⟪a i, v⟫_ℝ < 0 := by
    intro v hv
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · refine ⟨0, ?_⟩
      simpa [a, b, PiLp.inner_apply] using hneg
    · refine ⟨1, ?_⟩
      simpa [a, b, PiLp.inner_apply] using hpos
  refine ⟨fun i ↦ by fin_cases i <;> simp [b],
    isBregmanSplitting_sparseLogistic a b zero_le_one zero_le_one zero_le_one (by linarith)
      one_pos (by linarith) zero_le_one
      (differentiable_sqEuclideanPotential _) (differentiable_sqEuclideanPotential 1)
      (strongConvexOn_sqEuclideanPotential _) (strongConvexOn_sqEuclideanPotential 1)
      (fun x₁ x₂ ↦ by
        simpa [abs_of_nonneg (by linarith : 0 ≤ logisticLipConst a b + 1)] using
          norm_gradient_sqEuclideanPotential_sub_le (logisticLipConst a b + 1) x₁ x₂)
      (fun y₁ y₂ ↦ by simp [gradient_sqEuclideanPotential]),
    isRegularCoupledSplitting_sparseLogistic a b two_pos zero_le_one zero_le_one one_pos hdir⟩

end SparseLogistic

end Papers.arxiv_2306_04208
