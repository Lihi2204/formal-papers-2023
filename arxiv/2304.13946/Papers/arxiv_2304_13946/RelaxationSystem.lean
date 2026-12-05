module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Niklas Kolbe, Siegfried
   Müller, "A central scheme for coupled hyperbolic systems", arXiv:2304.13946,
   https://arxiv.org/abs/2304.13946v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coupled Hyperbolic Relaxation Systems, Consistency, and Lax Curves

Formalizes Section 2 and
Section 3.1 of Herty, Kolbe, and Müller (`arXiv:2304.13946v1`):

- **Relaxation matrices and subcharacteristic condition** (`\eqref{eq:relsyst11}`,
  `\eqref{eq:subchar}`): positive diagonal relaxation matrices $A = \mathrm{diag}(a_1, \dots, a_n)$,
  their square roots $\sqrt{A}$ and inverses $(\sqrt{A})^{-1}$, and the positive-semidefiniteness
  subcharacteristic condition $A_i - (DF_i(U))^2 \ge 0$.
- **Coupled conservation laws, coupled relaxation PDEs, and consistency**
  (`\eqref{eq:hyperbolicsystem11}`, `\eqref{eq:originalcoupling}`, `\eqref{eq:relsyst11}`,
  `\eqref{eq:relaxationcoupling}`): classical solutions on
  $(0, \infty) \times (-\infty, 0)$ and $(0, \infty) \times (0, \infty)$, equilibrium initial data,
  consistency between original and relaxation coupling conditions, and the continuous asymptotic
  limit $\varepsilon \to 0^+$ along $C^1$ coupling conditions.
- **Block eigenstructure, characteristic variables, and half-Riemann problems**
  (`\eqref{eq:diagonalization}`, `\eqref{eq:eigenvalues}`, `\eqref{eq:characteristics}`,
  `\eqref{eq:individuallaxcurves}`, `\eqref{eq:laxcurves}`, `\eqref{eq:laxcondition}`,
  `\eqref{eq:RSdef}`): diagonalization $S_i = R_i \Lambda_i L_i$, right and left eigenvectors,
  characteristic variables $W_i^\mp$, Lax-curve sets $\mathcal{L}^-(Q_0^-)$ and
  $\mathcal{L}^+(Q_0^+)$, and Riemann solvers.

## Main declarations

- `Papers.arxiv_2304_13946.relaxationDiagMatrix`,
  `Papers.arxiv_2304_13946.relaxationSqrtMatrix`,
  `Papers.arxiv_2304_13946.relaxationInvSqrtMatrix`,
  `Papers.arxiv_2304_13946.IsSubcharacteristic`
- `Papers.arxiv_2304_13946.IsCoupledConservationLawSol`,
  `Papers.arxiv_2304_13946.IsCoupledRelaxationSol`,
  `Papers.arxiv_2304_13946.IsConsistentCoupling`,
  `Papers.arxiv_2304_13946.coupling_eq_zero_of_isBigO_tendsto`,
  `Papers.arxiv_2304_13946.coupling_sub_isBigO_of_differentiableAt`,
  `Papers.arxiv_2304_13946.coupledSystem_nonvacuity_witness`
- `Papers.arxiv_2304_13946.relaxationSystemMatrix`,
  `Papers.arxiv_2304_13946.relaxationRightEigMatrix`,
  `Papers.arxiv_2304_13946.relaxationLeftEigMatrix`,
  `Papers.arxiv_2304_13946.relaxationEigValMatrix`,
  `Papers.arxiv_2304_13946.relaxationSystemMatrix_eq_mul`
- `Papers.arxiv_2304_13946.charVarMinus`, `Papers.arxiv_2304_13946.charVarPlus`,
  `Papers.arxiv_2304_13946.laxCurveMinus`, `Papers.arxiv_2304_13946.laxCurvePlus`,
  `Papers.arxiv_2304_13946.individualLaxCurveMinus_mem_laxCurveMinus`,
  `Papers.arxiv_2304_13946.individualLaxCurvePlus_mem_laxCurvePlus`,
  `Papers.arxiv_2304_13946.IsHalfRiemannSolution`,
  `Papers.arxiv_2304_13946.IsRiemannSolverOn`

## Source correspondence

- `system-coupling.tex`:
  - Section 2:
    `\eqref{eq:hyperbolicsystem11}`–`\eqref{eq:relaxationcoupling}`.
  - Section 2.1: consistency.
  - Section 3.1: `\eqref{eq:diagonalization}`–`\eqref{eq:psiq}`.

## Source notes

None in this module; see `Papers/arxiv_2304_13946/README.md` (`## Formalization Notes`)
for formalization notes on Sections 3.2–3.3 and 4.2.
-/

@[expose] public section

namespace Papers.arxiv_2304_13946

open Filter Topology
open scoped Matrix

/-! ### 1. Positive Diagonal Relaxation Matrices and Subcharacteristic Condition -/

section DiagonalMatrices

variable {n : ℕ}

/-- Diagonal $n \times n$ relaxation matrix $A = \mathrm{diag}(a_1, \dots, a_n)$
(`\eqref{eq:relsyst11}`). -/
def relaxationDiagMatrix (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal a

/-- Diagonal square-root matrix $\sqrt{A} = \mathrm{diag}(\sqrt{a_1}, \dots, \sqrt{a_n})$
(`\eqref{eq:diagonalization}`). -/
noncomputable def relaxationSqrtMatrix (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (a j))

/-- Inverse diagonal square-root matrix
$(\sqrt{A})^{-1} = \mathrm{diag}(a_1^{-1/2}, \dots, a_n^{-1/2})$ (`\eqref{eq:diagonalization}`). -/
noncomputable def relaxationInvSqrtMatrix (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j ↦ (Real.sqrt (a j))⁻¹)

theorem relaxationDiagMatrix_def (a : Fin n → ℝ) :
    relaxationDiagMatrix a = Matrix.diagonal a := rfl

theorem relaxationSqrtMatrix_def (a : Fin n → ℝ) :
    relaxationSqrtMatrix a = Matrix.diagonal (fun j ↦ Real.sqrt (a j)) := rfl

theorem relaxationInvSqrtMatrix_def (a : Fin n → ℝ) :
    relaxationInvSqrtMatrix a = Matrix.diagonal (fun j ↦ (Real.sqrt (a j))⁻¹) := rfl

/-- When all diagonal entries satisfy $a_j \ge 0$, $(\sqrt{A})^2 = A$. -/
theorem relaxationSqrtMatrix_mul_self {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    relaxationSqrtMatrix a * relaxationSqrtMatrix a = relaxationDiagMatrix a := by
  ext i j
  simp only [relaxationSqrtMatrix, relaxationDiagMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    exact Real.mul_self_sqrt (ha i)
  · rfl

/-- When all diagonal entries satisfy $a_j > 0$, $(\sqrt{A})^{-1} \sqrt{A} = I_n$. -/
theorem relaxationInvSqrtMatrix_mul_sqrt {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    relaxationInvSqrtMatrix a * relaxationSqrtMatrix a = 1 := by
  ext i j
  simp only [relaxationInvSqrtMatrix, relaxationSqrtMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i))
  · rfl

/-- When all diagonal entries satisfy $a_j > 0$, $\sqrt{A} (\sqrt{A})^{-1} = I_n$. -/
theorem relaxationSqrtMatrix_mul_invSqrt {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    relaxationSqrtMatrix a * relaxationInvSqrtMatrix a = 1 := by
  ext i j
  simp only [relaxationSqrtMatrix, relaxationInvSqrtMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i))
  · rfl

/-- Action of a diagonal matrix on a vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def mulDiagVec (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ d j * x j)

@[simp, grind =]
theorem mulDiagVec_apply (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    mulDiagVec d x j = d j * x j := rfl

theorem mulDiagVec_def (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d x = WithLp.toLp 2 (fun j ↦ d j * x j) := rfl

theorem mulDiagVec_one (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec (fun _ ↦ 1) x = x := by
  ext j; simp

theorem mulDiagVec_add (d : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d (x + y) = mulDiagVec d x + mulDiagVec d y := by
  ext j; simp [mul_add]

theorem mulDiagVec_sub (d : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d (x - y) = mulDiagVec d x - mulDiagVec d y := by
  ext j; simp [mul_sub]

theorem mulDiagVec_smul (d : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d (c • x) = c • mulDiagVec d x := by
  ext j; simp [mul_left_comm]

theorem mulDiagVec_neg (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d (-x) = -mulDiagVec d x := by
  ext j; simp

theorem mulDiagVec_mulDiagVec (d₁ d₂ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec d₁ (mulDiagVec d₂ x) = mulDiagVec (fun j ↦ d₁ j * d₂ j) x := by
  ext j; simp [mul_assoc]

theorem mulDiagVec_sqrt_self {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec (fun j ↦ Real.sqrt (a j)) (mulDiagVec (fun j ↦ Real.sqrt (a j)) x) =
      mulDiagVec a x := by
  ext j; simp [← mul_assoc, Real.mul_self_sqrt (ha j)]

theorem mulDiagVec_invSqrt_sqrt {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec (fun j ↦ (Real.sqrt (a j))⁻¹) (mulDiagVec (fun j ↦ Real.sqrt (a j)) x) = x := by
  ext j; simp [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (ha j))]

theorem mulDiagVec_sqrt_invSqrt {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (x : EuclideanSpace ℝ (Fin n)) :
    mulDiagVec (fun j ↦ Real.sqrt (a j)) (mulDiagVec (fun j ↦ (Real.sqrt (a j))⁻¹) x) = x := by
  ext j; simp [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha j))]

/-- Jacobian matrix $DF(U) \in \mathbb{R}^{n \times n}$ of a flux map
$F : \mathbb{R}^n \to \mathbb{R}^n$ in the standard basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fluxJacobianMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F U).toLinearMap

/-- Subcharacteristic condition (`\eqref{eq:subchar}`): $A - (DF(U))^2 \ge 0$ in the Löwner
positive-semidefinite order on real $n \times n$ matrices. -/
def IsSubcharacteristic (a : Fin n → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n)) : Prop :=
  (relaxationDiagMatrix a - fluxJacobianMatrix F U ^ 2).PosSemidef

theorem isSubcharacteristic_iff (a : Fin n → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n)) :
    IsSubcharacteristic a F U ↔
      (relaxationDiagMatrix a - fluxJacobianMatrix F U ^ 2).PosSemidef := Iff.rfl

end DiagonalMatrices

/-! ### 2. Coupled PDE Systems, Consistency, and Continuous Relaxation Limit -/

section CoupledPDEAndConsistency

variable {n m l : ℕ}

/-- Classical solution of the coupled hyperbolic conservation law (`\eqref{eq:hyperbolicsystem11}`)
with coupling condition (`\eqref{eq:originalcoupling}`) given by one-sided spatial limits
$U(t, 0^-) = \lim_{x \to 0^-} U(t, x)$ and $U(t, 0^+) = \lim_{x \to 0^+} U(t, x)$, together with
pointwise differentiability on $(0, \infty) \times (-\infty, 0)$ and
$(0, \infty) \times (0, \infty)$. -/
def IsCoupledConservationLawSol
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (psiU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (UTrMinus UTrPlus : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t > 0, ∀ x < 0,
    DifferentiableAt ℝ (fun s ↦ U s x) t ∧
    DifferentiableAt ℝ (fun y ↦ U t y) x ∧
    DifferentiableAt ℝ F₁ (U t x) ∧
    deriv (fun s ↦ U s x) t + fderiv ℝ F₁ (U t x) (deriv (fun y ↦ U t y) x) = 0) ∧
  (∀ t > 0, ∀ x > 0,
    DifferentiableAt ℝ (fun s ↦ U s x) t ∧
    DifferentiableAt ℝ (fun y ↦ U t y) x ∧
    DifferentiableAt ℝ F₂ (U t x) ∧
    deriv (fun s ↦ U s x) t + fderiv ℝ F₂ (U t x) (deriv (fun y ↦ U t y) x) = 0) ∧
  (∀ t > 0, Tendsto (U t) (𝓝[<] (0 : ℝ)) (𝓝 (UTrMinus t))) ∧
  (∀ t > 0, Tendsto (U t) (𝓝[>] (0 : ℝ)) (𝓝 (UTrPlus t))) ∧
  (∀ t > 0, psiU (UTrMinus t) (UTrPlus t) = 0)

/-- Classical solution of the coupled relaxation system (`\eqref{eq:relsyst11}`) with relaxation
rate $\varepsilon > 0$, diagonal relaxation speeds $a_1, a_2$, pointwise differentiability on
$(0, \infty) \times (\mathbb{R} \setminus \{0\})$, and coupling condition
(`\eqref{eq:relaxationcoupling}`) on one-sided spatial limits $Q(t, 0^\mp)$ at $x = 0^\mp$. -/
def IsCoupledRelaxationSol
    (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (eps : ℝ)
    (U V : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (QTrMinus QTrPlus : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < eps ∧
  (∀ t > 0, ∀ x ≠ 0,
    DifferentiableAt ℝ (fun s ↦ U s x) t ∧
    DifferentiableAt ℝ (fun y ↦ V t y) x ∧
    deriv (fun s ↦ U s x) t + deriv (fun y ↦ V t y) x = 0) ∧
  (∀ t > 0, ∀ x < 0,
    DifferentiableAt ℝ (fun s ↦ V s x) t ∧
    DifferentiableAt ℝ (fun y ↦ U t y) x ∧
    deriv (fun s ↦ V s x) t + mulDiagVec a₁ (deriv (fun y ↦ U t y) x) =
      eps⁻¹ • (F₁ (U t x) - V t x)) ∧
  (∀ t > 0, ∀ x > 0,
    DifferentiableAt ℝ (fun s ↦ V s x) t ∧
    DifferentiableAt ℝ (fun y ↦ U t y) x ∧
    deriv (fun s ↦ V s x) t + mulDiagVec a₂ (deriv (fun y ↦ U t y) x) =
      eps⁻¹ • (F₂ (U t x) - V t x)) ∧
  (∀ t > 0, Tendsto (fun x ↦ (U t x, V t x)) (𝓝[<] (0 : ℝ)) (𝓝 (QTrMinus t))) ∧
  (∀ t > 0, Tendsto (fun x ↦ (U t x, V t x)) (𝓝[>] (0 : ℝ)) (𝓝 (QTrPlus t))) ∧
  (∀ t > 0, psiQ (QTrMinus t) (QTrPlus t) = 0)

/-- Equilibrium initial data (`\eqref{eq:relsyst11}`): $V^0(x) = F_1(U^0(x))$ for $x < 0$ and
$V^0(x) = F_2(U^0(x))$ for $x > 0$. -/
def IsEquilibriumInitialData
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U₀ V₀ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x < 0, V₀ x = F₁ (U₀ x)) ∧ (∀ x > 0, V₀ x = F₂ (U₀ x))

/-- Consistency of the coupled relaxation system with the coupled system of conservation laws. -/
def IsConsistentCoupling
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (psiU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)) :
    Prop :=
  ∀ UMinus UPlus : EuclideanSpace ℝ (Fin n),
    psiU UMinus UPlus = 0 ↔ psiQ (UMinus, F₁ UMinus) (UPlus, F₂ UPlus) = 0

@[simp, grind =]
theorem isConsistentCoupling_iff
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (psiU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)) :
    IsConsistentCoupling F₁ F₂ psiU psiQ ↔
      ∀ UMinus UPlus : EuclideanSpace ℝ (Fin n),
        psiU UMinus UPlus = 0 ↔ psiQ (UMinus, F₁ UMinus) (UPlus, F₂ UPlus) = 0 := Iff.rfl

/-- Continuous zero-relaxation limit of the coupling condition (Section 2.1): if $\Psi_Q$ is
continuous at $(\tilde{Q}^{0,-}, \tilde{Q}^{0,+})$,
$Q^\mp(\varepsilon) = \tilde{Q}^{0,\mp} + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$,
and $\Psi_Q(Q^-(\varepsilon), Q^+(\varepsilon)) = 0$ for sufficiently small $\varepsilon > 0$,
then $\Psi_Q(\tilde{Q}^{0,-}, \tilde{Q}^{0,+}) = 0$. -/
theorem coupling_eq_zero_of_isBigO_tendsto
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {psiQ : E₁ → E₂} {Q Q₀ : ℝ → E₁} {q₀ : E₁}
    (hcont : ContinuousAt psiQ q₀)
    (hQ₀ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Q₀ eps = q₀)
    (hexp : (fun eps ↦ Q eps - Q₀ eps) =O[𝓝[>] (0 : ℝ)] id)
    (hzero : ∀ᶠ eps in 𝓝[>] (0 : ℝ), psiQ (Q eps) = 0) :
    psiQ q₀ = 0 := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiff_tendsto : Tendsto (fun eps ↦ Q eps - Q₀ eps) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hexp.trans_tendsto hid
  have hQ_tendsto : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have h1 : Tendsto (fun eps ↦ (Q eps - Q₀ eps) + Q₀ eps) (𝓝[>] (0 : ℝ)) (𝓝 (0 + q₀)) :=
      hdiff_tendsto.add (tendsto_nhds_of_eventually_eq hQ₀)
    simpa only [sub_add_cancel, zero_add] using h1
  have hpsi_tendsto : Tendsto (fun eps ↦ psiQ (Q eps)) (𝓝[>] (0 : ℝ)) (𝓝 (psiQ q₀)) :=
    hcont.tendsto.comp hQ_tendsto
  exact tendsto_nhds_unique hpsi_tendsto (tendsto_nhds_of_eventually_eq hzero)

/-- First-order asymptotic remainder bound for a differentiable coupling condition: if $\Psi_Q$
is differentiable at $q_0$ and
$Q(\varepsilon) - q_0 = \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$, then
$\Psi_Q(Q(\varepsilon)) - \Psi_Q(q_0) = \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem coupling_sub_isBigO_of_differentiableAt
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {psiQ : E₁ → E₂} {Q : ℝ → E₁} {q₀ : E₁}
    (hdiff : DifferentiableAt ℝ psiQ q₀)
    (hexp : (fun eps ↦ Q eps - q₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ psiQ (Q eps) - psiQ q₀) =O[𝓝[>] (0 : ℝ)] id := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiff_tendsto : Tendsto (fun eps ↦ Q eps - q₀) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hexp.trans_tendsto hid
  have hQ_tendsto : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have h1 : Tendsto (fun eps ↦ (Q eps - q₀) + q₀) (𝓝[>] (0 : ℝ)) (𝓝 (0 + q₀)) :=
      hdiff_tendsto.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using h1
  exact (hdiff.hasFDerivAt.isBigO_sub.comp_tendsto hQ_tendsto).trans hexp

/-- In the continuous relaxation limit $\varepsilon \to 0^+$ at equilibrium
$\tilde{Q}^{0,\mp} = (\tilde{U}^{0,\mp}, F_{1,2}(\tilde{U}^{0,\mp}))$, a consistent coupling
$\Psi_Q$ forces the limit states $(\tilde{U}^{0,-}, \tilde{U}^{0,+})$ to satisfy
$\Psi_U(\tilde{U}^{0,-}, \tilde{U}^{0,+}) = 0$. -/
theorem originalCoupling_eq_zero_of_consistent_limit
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {psiU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)}
    (hcons : IsConsistentCoupling F₁ F₂ psiU psiQ)
    {Q Q₀ : ℝ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {UMinus₀ UPlus₀ : EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousAt (fun p ↦ psiQ p.1 p.2)
      ((UMinus₀, F₁ UMinus₀), (UPlus₀, F₂ UPlus₀)))
    (hQ₀ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Q₀ eps = ((UMinus₀, F₁ UMinus₀), (UPlus₀, F₂ UPlus₀)))
    (hexp : (fun eps ↦ Q eps - Q₀ eps) =O[𝓝[>] (0 : ℝ)] id)
    (hzero : ∀ᶠ eps in 𝓝[>] (0 : ℝ), psiQ (Q eps).1 (Q eps).2 = 0) :
    psiU UMinus₀ UPlus₀ = 0 := by
  have hlim : psiQ (UMinus₀, F₁ UMinus₀) (UPlus₀, F₂ UPlus₀) = 0 :=
    @coupling_eq_zero_of_isBigO_tendsto _ _ _ _ (fun p ↦ psiQ p.1 p.2) Q Q₀
      ((UMinus₀, F₁ UMinus₀), (UPlus₀, F₂ UPlus₀)) hcont hQ₀ hexp hzero
  exact (hcons UMinus₀ UPlus₀).mpr hlim

end CoupledPDEAndConsistency

/-! ### 3. Block Eigenstructure, Characteristic Variables, and Lax Curves -/

section EigenstructureAndLaxCurves

variable {n : ℕ}

/-- Block flux matrix
$S_i = \begin{pmatrix} 0 & I_n \\ A_i & 0 \end{pmatrix} \in \mathbb{R}^{2n \times 2n}$
(`\eqref{eq:diagonalization}`). -/
def relaxationSystemMatrix (a : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (relaxationDiagMatrix a) 0

theorem relaxationSystemMatrix_def (a : Fin n → ℝ) :
    relaxationSystemMatrix a = Matrix.fromBlocks 0 1 (relaxationDiagMatrix a) 0 := rfl

/-- Right eigenvector matrix
$R_i = \begin{pmatrix} -(\sqrt{A_i})^{-1} & (\sqrt{A_i})^{-1} \\ I_n & I_n \end{pmatrix}$
(`\eqref{eq:diagonalization}`). -/
noncomputable def relaxationRightEigMatrix (a : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-relaxationInvSqrtMatrix a) (relaxationInvSqrtMatrix a) 1 1

/-- Eigenvalue diagonal matrix
$\Lambda_i = \begin{pmatrix} -\sqrt{A_i} & 0 \\ 0 & \sqrt{A_i} \end{pmatrix}$
(`\eqref{eq:diagonalization}`, `\eqref{eq:eigenvalues}`). -/
noncomputable def relaxationEigValMatrix (a : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-relaxationSqrtMatrix a) 0 0 (relaxationSqrtMatrix a)

/-- Left eigenvector matrix
$L_i = R_i^{-1} = \begin{pmatrix} -\frac{1}{2}\sqrt{A_i} & \frac{1}{2}I_n \\
\frac{1}{2}\sqrt{A_i} & \frac{1}{2}I_n \end{pmatrix}$
(`\eqref{eq:diagonalization}`). -/
noncomputable def relaxationLeftEigMatrix (a : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (-(1 / 2 : ℝ) • relaxationSqrtMatrix a) ((1 / 2 : ℝ) • 1)
    ((1 / 2 : ℝ) • relaxationSqrtMatrix a) ((1 / 2 : ℝ) • 1)

/-- Left and right eigenvector matrices satisfy $L_i R_i = I_{2n}$ when $a_j > 0$
(`\eqref{eq:diagonalization}`). -/
theorem relaxationLeftEigMatrix_mul_right {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    relaxationLeftEigMatrix a * relaxationRightEigMatrix a = 1 := by
  have h1 : relaxationSqrtMatrix a * relaxationInvSqrtMatrix a = 1 :=
    relaxationSqrtMatrix_mul_invSqrt ha
  rw [relaxationLeftEigMatrix, relaxationRightEigMatrix, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · simp [h1]; module
  · simp [h1]
  · simp [h1]
  · simp [h1]; module

/-- Right and left eigenvector matrices satisfy $R_i L_i = I_{2n}$ when $a_j > 0$
(`\eqref{eq:diagonalization}`). -/
theorem relaxationRightEigMatrix_mul_left {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    relaxationRightEigMatrix a * relaxationLeftEigMatrix a = 1 := by
  have h1 : relaxationInvSqrtMatrix a * relaxationSqrtMatrix a = 1 :=
    relaxationInvSqrtMatrix_mul_sqrt ha
  rw [relaxationRightEigMatrix, relaxationLeftEigMatrix, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · simp [h1]; module
  · simp
  · simp
  · simp; module

/-- Eigenvalue decomposition $S_i = R_i \Lambda_i L_i$ (`\eqref{eq:diagonalization}`). -/
theorem relaxationSystemMatrix_eq_mul {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    relaxationSystemMatrix a =
      relaxationRightEigMatrix a * relaxationEigValMatrix a * relaxationLeftEigMatrix a := by
  have h_pos : ∀ j, 0 ≤ a j := fun j ↦ (ha j).le
  have h1 : relaxationInvSqrtMatrix a * relaxationSqrtMatrix a = 1 :=
    relaxationInvSqrtMatrix_mul_sqrt ha
  have h2 : relaxationSqrtMatrix a * relaxationSqrtMatrix a = relaxationDiagMatrix a :=
    relaxationSqrtMatrix_mul_self h_pos
  rw [relaxationSystemMatrix, relaxationRightEigMatrix, relaxationEigValMatrix,
    relaxationLeftEigMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp [h1]
  · simp [h1]; module
  · simp [h2]; module
  · simp

/-- Negative-speed characteristic variable $W_i^-(U, V) = \frac{1}{2}(V - \sqrt{A_i} U)$
(`\eqref{eq:characteristics}`). -/
noncomputable def charVarMinus (a : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (Q.2 - mulDiagVec (fun j ↦ Real.sqrt (a j)) Q.1)

/-- Positive-speed characteristic variable $W_i^+(U, V) = \frac{1}{2}(V + \sqrt{A_i} U)$
(`\eqref{eq:characteristics}`). -/
noncomputable def charVarPlus (a : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (Q.2 + mulDiagVec (fun j ↦ Real.sqrt (a j)) Q.1)

theorem charVarMinus_def (a : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    charVarMinus a Q = (1 / 2 : ℝ) • (Q.2 - mulDiagVec (fun j ↦ Real.sqrt (a j)) Q.1) := rfl

theorem charVarPlus_def (a : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    charVarPlus a Q = (1 / 2 : ℝ) • (Q.2 + mulDiagVec (fun j ↦ Real.sqrt (a j)) Q.1) := rfl

/-- Reconstruction of $Q = (U, V)$ from its characteristic variables $(W_i^-, W_i^+)$
(`\eqref{eq:characteristics}`). -/
theorem reconstruct_of_charVars {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    mulDiagVec (fun j ↦ (Real.sqrt (a j))⁻¹) (charVarPlus a Q - charVarMinus a Q) = Q.1 ∧
      charVarPlus a Q + charVarMinus a Q = Q.2 := by
  constructor
  · have hdiff : charVarPlus a Q - charVarMinus a Q =
        mulDiagVec (fun j ↦ Real.sqrt (a j)) Q.1 := by
      rw [charVarPlus_def, charVarMinus_def]
      ext j; simp; ring
    rw [hdiff, mulDiagVec_invSqrt_sqrt ha]
  · rw [charVarPlus_def, charVarMinus_def]
    ext j; simp; ring

/-- Individual negative-speed Lax curve $\mathcal{L}_{\lambda_j}(Q_0^*; \sigma_j^-)$
(`\eqref{eq:individuallaxcurves}`). -/
noncomputable def individualLaxCurveMinus (a₁ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (Q₀.1 - (σ * (Real.sqrt (a₁ j))⁻¹) • EuclideanSpace.single j 1,
    Q₀.2 + σ • EuclideanSpace.single j 1)

/-- Individual positive-speed Lax curve $\mathcal{L}_{\lambda_{n+j}}(Q_0^*; \sigma_j^+)$
(`\eqref{eq:individuallaxcurves}`). -/
noncomputable def individualLaxCurvePlus (a₂ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (Q₀.1 + (σ * (Real.sqrt (a₂ j))⁻¹) • EuclideanSpace.single j 1,
    Q₀.2 + σ • EuclideanSpace.single j 1)

/-- Parametrized left-state coupling point $Q_R(\Sigma^-; Q_0^-) = Q_0^- + R_1^- \Sigma^-$
(`\eqref{eq:laxcurves}`, `\eqref{eq:couplingdataparameterized}`). -/
noncomputable def laxStateMinus (a₁ : Fin n → ℝ)
    (Q₀Minus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (σMinus : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (Q₀Minus.1 - mulDiagVec (fun j ↦ (Real.sqrt (a₁ j))⁻¹) σMinus, Q₀Minus.2 + σMinus)

theorem laxStateMinus_def (a₁ : Fin n → ℝ)
    (Q₀Minus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (σMinus : EuclideanSpace ℝ (Fin n)) :
    laxStateMinus a₁ Q₀Minus σMinus =
      (Q₀Minus.1 - mulDiagVec (fun j ↦ (Real.sqrt (a₁ j))⁻¹) σMinus, Q₀Minus.2 + σMinus) := rfl

/-- Parametrized right-state coupling point $Q_L(\Sigma^+; Q_0^+) = Q_0^+ + R_2^+ \Sigma^+$
(`\eqref{eq:laxcurves}`, `\eqref{eq:couplingdataparameterized}`). -/
noncomputable def laxStatePlus (a₂ : Fin n → ℝ)
    (Q₀Plus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (σPlus : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (Q₀Plus.1 + mulDiagVec (fun j ↦ (Real.sqrt (a₂ j))⁻¹) σPlus, Q₀Plus.2 + σPlus)

theorem laxStatePlus_def (a₂ : Fin n → ℝ)
    (Q₀Plus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (σPlus : EuclideanSpace ℝ (Fin n)) :
    laxStatePlus a₂ Q₀Plus σPlus =
      (Q₀Plus.1 + mulDiagVec (fun j ↦ (Real.sqrt (a₂ j))⁻¹) σPlus, Q₀Plus.2 + σPlus) := rfl

@[simp, grind =]
theorem laxStateMinus_zero (a₁ : Fin n → ℝ)
    (Q₀Minus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    laxStateMinus a₁ Q₀Minus 0 = Q₀Minus := by
  ext j <;> simp [laxStateMinus]

@[simp, grind =]
theorem laxStatePlus_zero (a₂ : Fin n → ℝ)
    (Q₀Plus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    laxStatePlus a₂ Q₀Plus 0 = Q₀Plus := by
  ext j <;> simp [laxStatePlus]

/-- Negative-speed Lax-curve set $\mathcal{L}^-(Q_0^*)$ (`\eqref{eq:laxcurves}`). -/
noncomputable def laxCurveMinus (a₁ : Fin n → ℝ)
    (Q₀Minus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  Set.range (laxStateMinus a₁ Q₀Minus)

/-- Positive-speed Lax-curve set $\mathcal{L}^+(Q_0^*)$ (`\eqref{eq:laxcurves}`). -/
noncomputable def laxCurvePlus (a₂ : Fin n → ℝ)
    (Q₀Plus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  Set.range (laxStatePlus a₂ Q₀Plus)

/-- Each individual negative-speed Lax curve $\mathcal{L}_{\lambda_j}(Q_0^*; \sigma)$
coincides with the full negative-speed Lax parametrization along the $j$-th unit vector
(`\eqref{eq:individuallaxcurves}`, `\eqref{eq:laxcurves}`). -/
theorem individualLaxCurveMinus_eq_laxStateMinus (a₁ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    individualLaxCurveMinus a₁ Q₀ j σ =
      laxStateMinus a₁ Q₀ (σ • EuclideanSpace.single j 1) := by
  ext1
  · ext k
    simp only [individualLaxCurveMinus, laxStateMinus, EuclideanSpace.single,
      WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulDiagVec_apply]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · simp [hkj]
  · rfl

/-- Every point on an individual negative-speed Lax curve lies in $\mathcal{L}^-(Q_0^*)$
(`\eqref{eq:individuallaxcurves}`, `\eqref{eq:laxcurves}`). -/
theorem individualLaxCurveMinus_mem_laxCurveMinus (a₁ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    individualLaxCurveMinus a₁ Q₀ j σ ∈ laxCurveMinus a₁ Q₀ :=
  ⟨σ • EuclideanSpace.single j 1, (individualLaxCurveMinus_eq_laxStateMinus a₁ Q₀ j σ).symm⟩

/-- Each individual positive-speed Lax curve $\mathcal{L}_{\lambda_{n+j}}(Q_0^*; \sigma)$
coincides with the full positive-speed Lax parametrization along the $j$-th unit vector
(`\eqref{eq:individuallaxcurves}`, `\eqref{eq:laxcurves}`). -/
theorem individualLaxCurvePlus_eq_laxStatePlus (a₂ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    individualLaxCurvePlus a₂ Q₀ j σ =
      laxStatePlus a₂ Q₀ (σ • EuclideanSpace.single j 1) := by
  ext1
  · ext k
    simp only [individualLaxCurvePlus, laxStatePlus, EuclideanSpace.single,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulDiagVec_apply]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · simp [hkj]
  · rfl

/-- Every point on an individual positive-speed Lax curve lies in $\mathcal{L}^+(Q_0^*)$
(`\eqref{eq:individuallaxcurves}`, `\eqref{eq:laxcurves}`). -/
theorem individualLaxCurvePlus_mem_laxCurvePlus (a₂ : Fin n → ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (σ : ℝ) :
    individualLaxCurvePlus a₂ Q₀ j σ ∈ laxCurvePlus a₂ Q₀ :=
  ⟨σ • EuclideanSpace.single j 1, (individualLaxCurvePlus_eq_laxStatePlus a₂ Q₀ j σ).symm⟩

/-- Membership in $\mathcal{L}^-(Q_0^-)$ is equivalent to preservation of the outgoing
characteristic variable $W_1^+(Q_R) = W_1^+(Q_0^-)$ (`\eqref{eq:characteristics}`,
`\eqref{eq:laxcurves}`). -/
theorem mem_laxCurveMinus_iff_charVarPlus {a₁ : Fin n → ℝ} (ha₁ : ∀ j, 0 < a₁ j)
    (Q₀Minus QR : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    QR ∈ laxCurveMinus a₁ Q₀Minus ↔ charVarPlus a₁ QR = charVarPlus a₁ Q₀Minus := by
  constructor
  · rintro ⟨σ, rfl⟩
    rw [charVarPlus_def, charVarPlus_def, laxStateMinus, mulDiagVec_sub,
      mulDiagVec_sqrt_invSqrt ha₁]
    ext j; simp
  · intro hchar
    refine ⟨QR.2 - Q₀Minus.2, ?_⟩
    have h1 : QR.2 - Q₀Minus.2 =
        mulDiagVec (fun j ↦ Real.sqrt (a₁ j)) (Q₀Minus.1 - QR.1) := by
      have hsub := congrArg (fun w ↦ (2 : ℝ) • w) hchar
      simp only [charVarPlus_def, smul_smul] at hsub
      norm_num at hsub
      ext j
      have hj := congrFun (congrArg WithLp.ofLp hsub) j
      simp only [WithLp.ofLp_add, Pi.add_apply, mulDiagVec_apply] at hj
      simp only [WithLp.ofLp_sub, Pi.sub_apply, mulDiagVec_apply]
      linarith
    ext1
    · simp [laxStateMinus, h1, mulDiagVec_invSqrt_sqrt ha₁]
    · simp [laxStateMinus]

/-- Membership in $\mathcal{L}^+(Q_0^+)$ is equivalent to preservation of the outgoing
characteristic variable $W_2^-(Q_L) = W_2^-(Q_0^+)$ (`\eqref{eq:characteristics}`,
`\eqref{eq:laxcurves}`). -/
theorem mem_laxCurvePlus_iff_charVarMinus {a₂ : Fin n → ℝ} (ha₂ : ∀ j, 0 < a₂ j)
    (Q₀Plus QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    QL ∈ laxCurvePlus a₂ Q₀Plus ↔ charVarMinus a₂ QL = charVarMinus a₂ Q₀Plus := by
  constructor
  · rintro ⟨σ, rfl⟩
    rw [charVarMinus_def, charVarMinus_def, laxStatePlus, mulDiagVec_add,
      mulDiagVec_sqrt_invSqrt ha₂]
    ext j; simp
  · intro hchar
    refine ⟨QL.2 - Q₀Plus.2, ?_⟩
    have h1 : QL.2 - Q₀Plus.2 =
        mulDiagVec (fun j ↦ Real.sqrt (a₂ j)) (QL.1 - Q₀Plus.1) := by
      have hsub := congrArg (fun w ↦ (2 : ℝ) • w) hchar
      simp only [charVarMinus_def, smul_smul] at hsub
      norm_num at hsub
      ext j
      have hj := congrFun (congrArg WithLp.ofLp hsub) j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, mulDiagVec_apply] at hj ⊢
      linarith
    ext1
    · simp [laxStatePlus, h1, mulDiagVec_invSqrt_sqrt ha₂]
    · simp [laxStatePlus]

/-- Coupling data $(Q_R, Q_L)$ solves the coupled half-Riemann problem for trace data
$(Q_0^-, Q_0^+)$ and relaxation coupling function $\Psi_Q$ (`\eqref{eq:laxcondition}`,
`\eqref{eq:psiq}`). -/
def IsHalfRiemannSolution {l : ℕ} (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (Q₀Minus Q₀Plus QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  QR ∈ laxCurveMinus a₁ Q₀Minus ∧ QL ∈ laxCurvePlus a₂ Q₀Plus ∧ psiQ QR QL = 0

/-- A mapping $\mathcal{RS}$ is a Riemann solver on $\mathcal{S}$ for the coupling condition
$\Psi_Q = 0$ if it assigns a coupled half-Riemann solution to every $(Q_0^-, Q_0^+) \in \mathcal{S}$
(`\eqref{eq:RSdef}`). -/
def IsRiemannSolverOn {l : ℕ} (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (RS : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ Q₀ ∈ S, IsHalfRiemannSolution a₁ a₂ psiQ Q₀.1 Q₀.2 (RS Q₀).1 (RS Q₀).2

end EigenstructureAndLaxCurves

/-! ### 4. Non-Degenerate Traveling-Wave Witness -/

section NonVacuityWitness

/-- Non-degenerate non-vacuity witness for the coupled conservation law and relaxation system:
for $n = 1$, $a_1 = a_2 = 1$, linear advection flux $F_1(U) = F_2(U) = U$, and transmission
coupling $\Psi_U(U^-, U^+) = U^- - U^+$, $\Psi_Q(Q^-, Q^+) = Q_U^- - Q_U^+$, the smooth
non-constant traveling wave $U(t, x) = V(t, x) = (x - t)$ simultaneously satisfies the
subcharacteristic condition, equilibrium initial data, consistency, the coupled conservation law,
and the coupled relaxation PDE for every $\varepsilon > 0$. -/
theorem coupledSystem_nonvacuity_witness :
    ∃ (a : Fin 1 → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (psiU : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (U V : ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (UTr : ℝ → EuclideanSpace ℝ (Fin 1))
      (QTr : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      (∀ j, 0 < a j) ∧
      (∀ u, IsSubcharacteristic a F u) ∧
      IsEquilibriumInitialData F F (U 0) (V 0) ∧
      IsConsistentCoupling F F psiU psiQ ∧
      IsCoupledConservationLawSol F F psiU U UTr UTr ∧
      (∀ eps > 0, IsCoupledRelaxationSol a a F F psiQ eps U V QTr QTr) ∧
      U 0 1 ≠ U 0 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let psiU : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun UMinus UPlus ↦ UMinus - UPlus
  let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun QMinus QPlus ↦ QMinus.1 - QPlus.1
  let U : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t x ↦ (x - t) • e
  let UTr : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-t) • e
  let QTr : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun t ↦ (UTr t, UTr t)
  have hdt : ∀ t x : ℝ, HasDerivAt (fun s ↦ U s x) ((-1 : ℝ) • e) t := fun t x ↦ by
    simpa [U] using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).smul_const e
  have hdx : ∀ t x : ℝ, HasDerivAt (fun y ↦ U t y) ((1 : ℝ) • e) x := fun t x ↦ by
    simpa [U] using ((hasDerivAt_id x).sub (hasDerivAt_const x t)).smul_const e
  refine ⟨a, F, psiU, psiQ, U, U, UTr, QTr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact zero_lt_one
  · intro u
    rw [isSubcharacteristic_iff]
    have hjac : fluxJacobianMatrix F u = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [fluxJacobianMatrix, F, fderiv_id, LinearMap.toMatrix_apply]
    have hdiag : relaxationDiagMatrix a = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [relaxationDiagMatrix, a]
    rw [hdiag, hjac, one_pow, sub_self]
    exact Matrix.PosSemidef.zero
  · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro _ _; exact Iff.rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t _ x _
      refine ⟨(hdt t x).differentiableAt, (hdx t x).differentiableAt, differentiableAt_id, ?_⟩
      rw [(hdt t x).deriv, (hdx t x).deriv]
      simp [F, fderiv_id, neg_smul, one_smul]
    · intro t _ x _
      refine ⟨(hdt t x).differentiableAt, (hdx t x).differentiableAt, differentiableAt_id, ?_⟩
      rw [(hdt t x).deriv, (hdx t x).deriv]
      simp [F, fderiv_id, neg_smul, one_smul]
    · intro t _
      have h0 : U t 0 = UTr t := by simp [U, UTr]
      exact h0 ▸ ((hdx t 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · intro t _
      have h0 : U t 0 = UTr t := by simp [U, UTr]
      exact h0 ▸ ((hdx t 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · intro t _; simp [psiU]
  · intro eps heps
    refine ⟨heps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _ x _
      refine ⟨(hdt t x).differentiableAt, (hdx t x).differentiableAt, ?_⟩
      rw [(hdt t x).deriv, (hdx t x).deriv]
      simp [neg_smul, one_smul]
    · intro t _ x _
      refine ⟨(hdt t x).differentiableAt, (hdx t x).differentiableAt, ?_⟩
      rw [(hdt t x).deriv, (hdx t x).deriv]
      simp [F, a, mulDiagVec_one, neg_smul, one_smul]
    · intro t _ x _
      refine ⟨(hdt t x).differentiableAt, (hdx t x).differentiableAt, ?_⟩
      rw [(hdt t x).deriv, (hdx t x).deriv]
      simp [F, a, mulDiagVec_one, neg_smul, one_smul]
    · intro t _
      have h0 : U t 0 = UTr t := by simp [U, UTr]
      have ht : Tendsto (U t) (𝓝[<] (0 : ℝ)) (𝓝 (UTr t)) :=
        h0 ▸ ((hdx t 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact ht.prodMk_nhds ht
    · intro t _
      have h0 : U t 0 = UTr t := by simp [U, UTr]
      have ht : Tendsto (U t) (𝓝[>] (0 : ℝ)) (𝓝 (UTr t)) :=
        h0 ▸ ((hdx t 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact ht.prodMk_nhds ht
    · intro t _; simp [psiQ]
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp [U, e] at h0

end NonVacuityWitness

end Papers.arxiv_2304_13946
