module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2303_06515.Representer
import TauCeti.Analysis.Calculus.Gradient

/-!
# Functional Objectives and Stochastic Gradient Descent in Product RKHS

Formalizes the functional objectives of Section 4 (`\eqref{expected_loss}`–`\eqref{stoc_reg_loss}`)
and Appendix B (`\eqref{augmented_loss2}`–`\eqref{stoc_reg_loss2}`), together with the Fréchet
gradient and Functional Stochastic Gradient Descent (FSGD) update formulas of Section 4.1
(`\eqref{diff_kernel}`–`\eqref{update_rule}`) from Dimitris Bertsimas and Kimberly Villalobos
Carballo, *"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.expectedLoss`, `Papers.arxiv_2303_06515.regExpectedLoss`,
  `Papers.arxiv_2303_06515.regEmpiricalLoss`, `Papers.arxiv_2303_06515.regStochasticLoss`,
  `Papers.arxiv_2303_06515.integral_regStochasticLoss_eq`: functional loss objectives $E$,
  $E^\lambda$, $E^\lambda_{\mathcal{S}}$, $E^\lambda_n$ (applicable to either $c$ or
  $c^\psi = \mathrm{penalizedLoss}\;c\;g\;\psi$).
* `Papers.arxiv_2303_06515.hasGradientAt_coordEval`,
  `Papers.arxiv_2303_06515.hasGradientAt_lossEval`,
  `Papers.arxiv_2303_06515.lossFuncGrad`,
  `Papers.arxiv_2303_06515.regStochasticGrad`,
  `Papers.arxiv_2303_06515.hasGradientAt_regStochasticLoss`: Fréchet gradients of reproducing
  evaluation `\eqref{diff_kernel}` and stochastic regularized loss `\eqref{grad_computation}`.
* `Papers.arxiv_2303_06515.fsgdStep`, `Papers.arxiv_2303_06515.fsgdCoeffAppend`,
  `Papers.arxiv_2303_06515.fsgdStep_multistageKernelExpansion`: FSGD update rule
  `\eqref{update_rule}` and corrected $-\eta$ matrix parameter update.

## Source correspondence

* Section 4 (`\eqref{expected_loss}`–`\eqref{stoc_reg_loss}`, lines 273–279) & Appendix B
  (`\eqref{expected_cost2}`–`\eqref{stoc_reg_loss2}`, lines 831–837): `expectedLoss`,
  `regExpectedLoss`, `regEmpiricalLoss`, `regStochasticLoss`, `integral_regStochasticLoss_eq`.
* Section 4.1 (`\eqref{diff_kernel}`–`\eqref{update_rule}`, lines 283–308):
  `hasGradientAt_coordEval`, `hasGradientAt_lossEval`, `hasGradientAt_regStochasticLoss`,
  `fsgdStep`, `fsgdStep_multistageKernelExpansion`.

## Formalization Notes

* **Section 4.1, 4.2 & Algorithm 2 (`arXiv:2303.06515v1`, lines 306, 314, 371)**: the scalar
  parameter append writes $+\eta_n \nabla c$ instead of $-\eta_n \nabla c$ required by the
  functional descent update `\eqref{update_rule}`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Set
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2303_06515

section Objectives

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}

/-- Population expected loss $E(\mathbf{u}) = \mathbb{E}_{\mathbf{z}}[L(\mathbf{u}(\mathbf{z}),
\mathbf{z})]$ (`\eqref{expected_loss}`, `\eqref{expected_cost2}`, `\eqref{expected_loss2}`). -/
def expectedLoss (H : Fin T → Type*) [∀ t, FunLike (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
    [MeasurableSpace (FullData X W)] (L : DecisionVec T r → FullData X W → ℝ)
    (μ : Measure (FullData X W)) (u : ProductRKHS H r) : ℝ :=
  ∫ z, L (evalDecision H u z) z ∂μ

theorem expectedLoss_def (H : Fin T → Type*) [∀ t, FunLike (H t) (PrefixData X W t) ℝ]
    {r : Fin T → ℕ} [MeasurableSpace (FullData X W)] (L : DecisionVec T r → FullData X W → ℝ)
    (μ : Measure (FullData X W)) (u : ProductRKHS H r) :
    expectedLoss H L μ u = ∫ z, L (evalDecision H u z) z ∂μ := by
  rw [expectedLoss]

variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)]
  [∀ t, FunLike (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Regularized population expected loss $E^\lambda(\mathbf{u}) = E(\mathbf{u}) +
\frac{\lambda}{2} \|\mathbf{u}\|_{\mathcal{H}}^2$ (`\eqref{exp_reg_loss}`, `\eqref{exp_reg_loss2}`).
-/
def regExpectedLoss [MeasurableSpace (FullData X W)]
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W)) (lam : ℝ)
    (u : ProductRKHS H r) : ℝ :=
  expectedLoss H L μ u + (lam / 2) * ‖u‖ ^ 2

theorem regExpectedLoss_def [MeasurableSpace (FullData X W)]
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W)) (lam : ℝ)
    (u : ProductRKHS H r) :
    regExpectedLoss H L μ lam u = expectedLoss H L μ u + (lam / 2) * ‖u‖ ^ 2 := by
  rw [regExpectedLoss]

/-- Regularized empirical loss $E^\lambda_{\mathcal{S}}(\mathbf{u}) =
\frac{1}{N} \sum_{n=1}^N L(\mathbf{u}(\mathbf{z}^n), \mathbf{z}^n) +
\frac{\lambda}{2} \|\mathbf{u}\|_{\mathcal{H}}^2$ (`\eqref{emp_reg_loss}`, `\eqref{emp_reg_loss2}`).
-/
def regEmpiricalLoss {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (S : Fin N → FullData X W) (lam : ℝ) (u : ProductRKHS H r) : ℝ :=
  multistageEmpRegObj H L S lam u

theorem regEmpiricalLoss_def {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (S : Fin N → FullData X W) (lam : ℝ) (u : ProductRKHS H r) :
    regEmpiricalLoss H L S lam u =
      (1 / (N : ℝ)) * ∑ n : Fin N, L (evalDecision H u (S n)) (S n) + (lam / 2) * ‖u‖ ^ 2 := by
  rw [regEmpiricalLoss, multistageEmpRegObj_def]

/-- Single-sample stochastic regularized loss $E^\lambda_n(\mathbf{u}) =
L(\mathbf{u}(\mathbf{z}), \mathbf{z}) + \frac{\lambda}{2} \|\mathbf{u}\|_{\mathcal{H}}^2$
(`\eqref{stoc_reg_loss}`, `\eqref{stoc_reg_loss2}`). -/
def regStochasticLoss (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W) (lam : ℝ)
    (u : ProductRKHS H r) : ℝ :=
  L (evalDecision H u z) z + (lam / 2) * ‖u‖ ^ 2

theorem regStochasticLoss_def (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W)
    (lam : ℝ) (u : ProductRKHS H r) :
    regStochasticLoss H L z lam u = L (evalDecision H u z) z + (lam / 2) * ‖u‖ ^ 2 := by
  rw [regStochasticLoss]

/-- Expectation of `regStochasticLoss H L z lam u` over $\mathbf{z} \sim \mu$ equals
`regExpectedLoss H L μ lam u` whenever $\mu$ is a probability measure and $z \mapsto
L(\mathbf{u}(\mathbf{z}), \mathbf{z})$ is integrable (`Section 4`, line 279). -/
theorem integral_regStochasticLoss_eq [MeasurableSpace (FullData X W)]
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W))
    [IsProbabilityMeasure μ] (lam : ℝ) {u : ProductRKHS H r}
    (hint : Integrable (fun z ↦ L (evalDecision H u z) z) μ) :
    (∫ z, regStochasticLoss H L z lam u ∂μ) = regExpectedLoss H L μ lam u := by
  simp only [regStochasticLoss_def, regExpectedLoss_def, expectedLoss_def]
  rw [integral_add hint (integrable_const _), integral_const]
  simp [Measure.real_def]

end Objectives

section FunctionalGradientsAndFSGD

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- **Reproducing kernel derivative `\eqref{diff_kernel}`**: the Fréchet gradient of coordinate
evaluation $\mathbf{u} \mapsto u_{t,i}(\mathbf{z}_{0:t-1})$ on `ProductRKHS H r` is
`productAtom H r t i zPref`. -/
theorem hasGradientAt_coordEval (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t)
    (u : ProductRKHS H r) :
    HasGradientAt (fun v : ProductRKHS H r ↦ v t i zPref)
      (productAtom H r t i zPref) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun v : ProductRKHS H r ↦ v t i zPref) =
      fun v ↦ (toDual ℝ (ProductRKHS H r) (productAtom H r t i zPref)) v := by
    funext v
    rw [toDual_apply_apply, inner_productAtom_left]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **Chain rule for functional loss gradient `\eqref{grad_computation}`**: when $v \mapsto L(v, z)$
has Euclidean gradient $g$ at $\mathbf{u}(\mathbf{z})$, the functional map
$\mathbf{u} \mapsto L(\mathbf{u}(\mathbf{z}), \mathbf{z})$ has Hilbert gradient
`fullGradAtom H g z`. -/
theorem hasGradientAt_lossEval {L : DecisionVec T r → FullData X W → ℝ} {z : FullData X W}
    {u : ProductRKHS H r} {g : DecisionVec T r}
    (hL : HasGradientAt (fun v ↦ L v z) g (evalDecision H u z)) :
    HasGradientAt (fun v : ProductRKHS H r ↦ L (evalDecision H v z) z)
      (fullGradAtom H g z) u := by
  rw [hasGradientAt_iff_hasFDerivAt] at hL ⊢
  have hL' : HasFDerivAt (fun v : DecisionVec T r ↦ L v z)
      (toDual ℝ (DecisionVec T r) g) (evalDecisionCLM H z u) := by
    rw [evalDecisionCLM_apply]
    exact hL
  have hcomp := HasFDerivAt.comp (𝕜 := ℝ) u hL' (evalDecisionCLM (r := r) H z).hasFDerivAt
  have hdual : (toDual ℝ (DecisionVec T r) g).comp (evalDecisionCLM (r := r) H z) =
      toDual ℝ (ProductRKHS H r) (fullGradAtom H g z) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, evalDecisionCLM_apply, toDual_apply_apply,
      inner_fullGradAtom_left]
  rw [hdual] at hcomp
  simpa only [Function.comp_def, evalDecisionCLM_apply] using hcomp

/-- Functional loss gradient vector $\nabla_{\mathbf{u}} L(\mathbf{u}(\mathbf{z}), \mathbf{z}) =
\sum_{t=1}^T \nabla_{\mathbf{u}_t(\mathbf{z}_{0:t-1})} L(\mathbf{u}(\mathbf{z}), \mathbf{z})
K_t(\mathbf{z}_{0:t-1}, \cdot)$ (`\eqref{grad_computation}`). -/
def lossFuncGrad (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W)
    (u : ProductRKHS H r) : ProductRKHS H r :=
  fullGradAtom H (gradient (fun v ↦ L v z) (evalDecision H u z)) z

theorem lossFuncGrad_def (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W)
    (u : ProductRKHS H r) :
    lossFuncGrad H L z u = fullGradAtom H (gradient (fun v ↦ L v z) (evalDecision H u z)) z := by
  rw [lossFuncGrad]

/-- Full stochastic regularized functional gradient $\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}) =
\nabla_{\mathbf{u}} L(\mathbf{u}(\mathbf{z}), \mathbf{z}) + \lambda \mathbf{u}$
(`\eqref{grad_computation}`, line 292). -/
def regStochasticGrad (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W) (lam : ℝ)
    (u : ProductRKHS H r) : ProductRKHS H r :=
  lossFuncGrad H L z u + lam • u

theorem regStochasticGrad_def (L : DecisionVec T r → FullData X W → ℝ) (z : FullData X W)
    (lam : ℝ) (u : ProductRKHS H r) :
    regStochasticGrad H L z lam u = lossFuncGrad H L z u + lam • u := by
  rw [regStochasticGrad]

/-- **Stochastic regularized Fréchet gradient theorem (`\eqref{grad_computation}`)**: if
$v \mapsto L(v, z)$ is differentiable at $\mathbf{u}(\mathbf{z})$, then `regStochasticLoss` has
Fréchet gradient `regStochasticGrad H L z lam u`, and `gradient` equals `regStochasticGrad`. -/
theorem hasGradientAt_regStochasticLoss {L : DecisionVec T r → FullData X W → ℝ}
    {z : FullData X W} (lam : ℝ) {u : ProductRKHS H r}
    (hdiff : DifferentiableAt ℝ (fun v ↦ L v z) (evalDecision H u z)) :
    HasGradientAt (regStochasticLoss H L z lam) (regStochasticGrad H L z lam u) u := by
  have h1 := hasGradientAt_lossEval H hdiff.hasGradientAt
  have h2 := TauCeti.hasGradientAt_mul_norm_sq_add lam (0 : ℝ) u
  simp only [add_zero] at h2
  rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
  have hsum := h1.add h2
  have hlin : toDual ℝ (ProductRKHS H r) (fullGradAtom H
        (gradient (fun v ↦ L v z) (evalDecision H u z)) z) +
      toDual ℝ (ProductRKHS H r) (lam • u) =
      toDual ℝ (ProductRKHS H r) (regStochasticGrad H L z lam u) := by
    rw [regStochasticGrad_def, lossFuncGrad_def, map_add]
  rw [hlin] at hsum
  exact hsum

/-- Gradient identity `gradient (regStochasticLoss H L z lam) u = regStochasticGrad H L z lam u`.
-/
theorem gradient_regStochasticLoss_eq {L : DecisionVec T r → FullData X W → ℝ}
    {z : FullData X W} (lam : ℝ) {u : ProductRKHS H r}
    (hdiff : DifferentiableAt ℝ (fun v ↦ L v z) (evalDecision H u z)) :
    gradient (regStochasticLoss H L z lam) u = regStochasticGrad H L z lam u :=
  (hasGradientAt_regStochasticLoss H lam hdiff).gradient

/-- Unprojected Functional Stochastic Gradient Descent (FSGD) step `\eqref{update_rule}`:
$\tilde{\mathbf{u}}^{n+1} = \mathbf{u}^n - \eta \nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n) =
(1 - \eta \lambda) \mathbf{u}^n - \eta \nabla_{\mathbf{u}} L(\mathbf{u}^n(\mathbf{z}^n),
\mathbf{z}^n)$. -/
def fsgdStep (L : DecisionVec T r → FullData X W → ℝ) (lam η : ℝ) (u : ProductRKHS H r)
    (z : FullData X W) : ProductRKHS H r :=
  (1 - η * lam) • u - η • lossFuncGrad H L z u

theorem fsgdStep_def (L : DecisionVec T r → FullData X W → ℝ) (lam η : ℝ)
    (u : ProductRKHS H r) (z : FullData X W) :
    fsgdStep H L lam η u z = (1 - η * lam) • u - η • lossFuncGrad H L z u := by
  rw [fsgdStep]

/-- Algebraic equivalence $\mathbf{u} - \eta \nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}) =
\mathrm{fsgdStep}$ (`\eqref{update_rule}`). -/
theorem sub_smul_regStochasticGrad_eq_fsgdStep (L : DecisionVec T r → FullData X W → ℝ)
    (lam η : ℝ) (u : ProductRKHS H r) (z : FullData X W) :
    u - η • regStochasticGrad H L z lam u = fsgdStep H L lam η u z := by
  rw [regStochasticGrad_def, fsgdStep_def, smul_add, smul_smul, sub_smul, one_smul,
    sub_add_eq_sub_sub, sub_right_comm]

/-- Append one sample $\mathbf{z}$ to a dictionary $\mathbf{D} : \mathrm{Fin}\;M \to \mathcal{Z}$.
-/
def dictSnoc {M : ℕ} (D : Fin M → FullData X W) (z : FullData X W) :
    Fin (M + 1) → FullData X W :=
  Fin.snoc D z

theorem dictSnoc_def {M : ℕ} (D : Fin M → FullData X W) (z : FullData X W) :
    dictSnoc D z = Fin.snoc D z := by
  rw [dictSnoc]

/-- Corrected scalar matrix parameter update (`Section 4.1`, line 306 with $-\eta$ descent sign):
$\tilde{\mathbf{A}}^{n+1} = [(1 - \eta \lambda)\mathbf{A}^n,\; -\eta \nabla L]$. -/
def fsgdCoeffAppend {M : ℕ} (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ)
    (g : DecisionVec T r) (lam η : ℝ) : (t : Fin T) → Matrix (Fin (r t)) (Fin (M + 1)) ℝ :=
  fun t ↦ Matrix.of fun i ↦ Fin.snoc (fun m ↦ (1 - η * lam) * A t i m) (-η * g t i)

theorem fsgdCoeffAppend_def {M : ℕ} (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ)
    (g : DecisionVec T r) (lam η : ℝ) :
    fsgdCoeffAppend A g lam η =
      fun t ↦ Matrix.of fun i ↦ Fin.snoc (fun m ↦ (1 - η * lam) * A t i m) (-η * g t i) := by
  funext t; rw [fsgdCoeffAppend]

private lemma multistageKernelExpansion_coord {M : ℕ} (D : Fin M → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ) (t : Fin T) (i : Fin (r t)) :
    (multistageKernelExpansion H D A) t i =
      singleKernelExpansion (H := H t) (fun m ↦ prefixDataProj t (D m)) (A t i) := by
  rw [multistageKernelExpansion_def]

/-- **Parametric FSGD update identity (`Section 4.1`, lines 304–308)**: applying `fsgdStep` to
`multistageKernelExpansion H D A` yields `multistageKernelExpansion` on `dictSnoc D z` with
coefficients `fsgdCoeffAppend A (gradient ...) lam η` (carrying the $-\eta$ descent sign). -/
theorem fsgdStep_multistageKernelExpansion {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (D : Fin M → FullData X W) (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ)
    (lam η : ℝ) (z : FullData X W) :
    fsgdStep H L lam η (multistageKernelExpansion H D A) z =
      multistageKernelExpansion H (dictSnoc D z)
        (fsgdCoeffAppend A
          (gradient (fun v ↦ L v z) (evalDecision H (multistageKernelExpansion H D A) z))
          lam η) := by
  set g := gradient (fun v ↦ L v z) (evalDecision H (multistageKernelExpansion H D A) z)
  refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
  rw [fsgdStep_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
  change (1 - η * lam) • (multistageKernelExpansion H D A) t i -
      η • (lossFuncGrad H L z (multistageKernelExpansion H D A)) t i =
    (multistageKernelExpansion H (dictSnoc D z) (fsgdCoeffAppend A g lam η)) t i
  rw [multistageKernelExpansion_coord, multistageKernelExpansion_coord]
  have hgrad_coord : (lossFuncGrad H L z (multistageKernelExpansion H D A)) t i =
      g t i • RKHS.scalarKer (H t) (prefixDataProj t z) := by
    rw [lossFuncGrad_def]
    change (fullGradAtom H g z) t i = _
    rw [fullGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ s : Fin T, (stageGradAtom H s (g s) (prefixDataProj s z)) t i) = _
    rw [Finset.sum_eq_single t]
    · rw [stageGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      change (∑ j : Fin (r t), (g t j • productAtom H r t j (prefixDataProj t z)) t i) = _
      rw [Finset.sum_eq_single i]
      · rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
          coordEmbed_apply_same]
      · intro j _ hji
        rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
          coordEmbed_apply_of_ne_coord H r t hji.symm, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro s _ hst
      rw [stageGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
          coordEmbed_apply_of_ne_stage H r hst.symm, smul_zero]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  rw [hgrad_coord, singleKernelExpansion_def, singleKernelExpansion_def, Fin.sum_univ_castSucc,
    Finset.smul_sum]
  simp only [dictSnoc_def, fsgdCoeffAppend_def, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last,
    smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

end FunctionalGradientsAndFSGD

end Papers.arxiv_2303_06515
