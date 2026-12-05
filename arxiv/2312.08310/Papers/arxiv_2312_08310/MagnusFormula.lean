module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusExpansion
public import Papers.arxiv_2312_08310.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing

/-!
# Second- and Fourth-Order Magnus Expansions for Many-Body Spin Hamiltonians

This module derives the explicit algebraic forms of the second-order and fourth-order Magnus
expansions $\Theta_1(t_n)$ and $\Theta_2(t_n)$ for the $M$-body time-dependent spin Hamiltonian
$\mathcal{H}(t) = \mathbf{e}(t)^\top \mathbb{S} + \frac{1}{2} \mathbb{S}^\top C_{\mathrm{in}}
\mathbb{S}$, together with the commutator cancellation and exact reduction in the isotropic
identical-control regime.

## Main declarations

- `muVec`, `uVec`, `rVec`, `theta1`, `theta2`: Magnus integral parameter vectors and the
  second- and fourth-order Magnus operators.
- `theta1_eq_commonStructure`: explicit form of the second-order Magnus expansion.
- `comm_schrodingerGen`, `double_integral_sub_eq`, `theta2_eq`: commutator simplification and
  exact fourth-order Magnus expansion for arbitrary interaction tensors (Theorem 1).
- `theta2_conjTranspose`, `exp_theta2_mem_unitaryGroup`: skew-Hermiticity and unitarity of
  $e^{\Theta_2(t_n)}$.
- `isotropicTensor`, `comm_ones_axis_isotropic_eq_zero`,
  `comm_ones_axis_isotropic_eq_zero_of_isIsotropic`: vanishing commutator between uniform
  single-spin sums and isotropic Heisenberg-type couplings (Lemma 2, generalized to arbitrary
  $C_0 \in \mathbb{R}^{M \times M}$).
- `identicalControls`, `rVecIsotropic`, `uVec_identicalControls`,
  `rVec_identicalControls_eq_rVecIsotropic`, `theta2_isotropic_eq`: exact commutator-free
  reduction of $\Theta_2(t_n)$ for isotropic Hamiltonians with identical controls (Theorem 4).

## Source correspondence

- `2_theory.tex` (`arXiv:2312.08310v1`):
  - `\label{eq: Theta_1}`,
    `\label{eq: second-order Magnus parameters without new notation}`:
    `muVec`, `theta1`, `theta1_eq_commonStructure`.
  - `\label{eq: Theta_2}`,
    `\label{eq: magnus fourth order r}`:
    `uVec`, `rVec`, `theta2`, `theta2_eq`.
- `A_appendix.tex` (`arXiv:2312.08310v1`):
  - `\label{sec: proof of 4th Magnus}`, `\label{eq: general commutatorA}`:
    `comm_schrodingerGen`, `double_integral_sub_eq`, `theta2_eq`.
  - `\label{sec: proof of homonuclear reduction theorem}`: `comm_ones_axis_isotropic_eq_zero`.
- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  - `\label{lem: homonuclear reduction}`: `comm_ones_axis_isotropic_eq_zero`,
    `comm_ones_axis_isotropic_eq_zero_of_isIsotropic`.
  - `\label{thm: homonuclear reduction}`,
    `\label{eq: r reduced homo}`: `identicalControls`, `rVecIsotropic`, `theta2_isotropic_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instMagnusFormulaL2OpAlgReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Magnus Parameter Vectors and Truncations -/

/-- First-order integral control vector $\boldsymbol{\mu}(t_n) = \int_0^h \mathbf{e}(t_n+\zeta)\,
\mathrm{d}\zeta$. -/
noncomputable def muVec {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : SpinVec M ℝ :=
  fun α k ↦ ∫ ζ in (0 : ℝ)..h, e (tₙ + ζ) α k

/-- Definitional entry formula for `muVec`. -/
lemma muVec_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) (α : PauliAxis) (k : Fin M) :
    muVec e tₙ h α k = ∫ ζ in (0 : ℝ)..h, e (tₙ + ζ) α k :=
  rfl

/-- At step size `0`, `muVec` vanishes identically. -/
@[simp]
lemma muVec_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ : ℝ) :
    muVec e tₙ 0 = 0 := by
  ext α k; simp [muVec_def]

/-- Weighted control integral vector
$\mathbf{u}(t_n) = -\frac{1}{2} \int_0^h (\zeta - \frac{h}{2})\mathbf{e}(t_n+\zeta)\,
\mathrm{d}\zeta$ entering the commutator term of $\Theta_2(t_n)$. -/
noncomputable def uVec {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : SpinVec M ℝ :=
  fun α k ↦ -(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * e (tₙ + ζ) α k

/-- Definitional entry formula for `uVec`. -/
lemma uVec_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) (α : PauliAxis) (k : Fin M) :
    uVec e tₙ h α k = -(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * e (tₙ + ζ) α k :=
  rfl

/-- At step size `0`, `uVec` vanishes identically. -/
@[simp]
lemma uVec_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ : ℝ) :
    uVec e tₙ 0 = 0 := by
  ext α k; simp [uVec_def]

/-- Effective fourth-order single-spin vector
$\mathbf{r}(t_n) = \boldsymbol{\mu}(t_n) - \int_0^h \int_0^\zeta (\mathbf{e} \wedge \mathbf{e})
(t_n + \xi, t_n + \zeta)\,\mathrm{d}\xi\,\mathrm{d}\zeta$. -/
noncomputable def rVec {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : SpinVec M ℝ :=
  fun α k ↦
    muVec e tₙ h α k -
      ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k

/-- Definitional entry formula for `rVec`. -/
lemma rVec_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) (α : PauliAxis) (k : Fin M) :
    rVec e tₙ h α k =
      muVec e tₙ h α k -
        ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k :=
  rfl

/-- At step size `0`, `rVec` vanishes identically. -/
@[simp]
lemma rVec_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ : ℝ) :
    rVec e tₙ 0 = 0 := by
  ext α k; simp [rVec_def]

/-- Second-order Magnus expansion $\Theta_1(t_n) = \int_0^h \mathcal{A}(t_n + \zeta)\,
\mathrm{d}\zeta$ for the Schrödinger generator $\mathcal{A}(t) = -i\mathcal{H}(t)$. -/
noncomputable def theta1 {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (tₙ h : ℝ) : QubitMat M :=
  @NumericalAnalysis.magnusOrder2 (QubitMat M) _ Matrix.l2OpNormedAlgebraReal
    (schrodingerGen e C) tₙ h

/-- Definitional identity relating `theta1` to `NumericalAnalysis.magnusOrder2`. -/
lemma theta1_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (tₙ h : ℝ) :
    theta1 e C tₙ h = NumericalAnalysis.magnusOrder2 (schrodingerGen e C) tₙ h :=
  rfl

/-- At step size `0`, `theta1` vanishes. -/
@[simp]
lemma theta1_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (tₙ : ℝ) :
    theta1 e C tₙ 0 = 0 :=
  NumericalAnalysis.magnusOrder2_zero _ _

/-- Fourth-order Magnus expansion
$\Theta_2(t_n) = \int_0^h \mathcal{A}(t_n + \zeta)\,\mathrm{d}\zeta
- \frac{1}{2} \int_0^h \int_0^\zeta [\mathcal{A}(t_n + \xi), \mathcal{A}(t_n + \zeta)]\,
\mathrm{d}\xi\,\mathrm{d}\zeta$. -/
noncomputable def theta2 {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (tₙ h : ℝ) : QubitMat M :=
  @NumericalAnalysis.magnusOrder4 (QubitMat M) _ Matrix.l2OpNormedAlgebraReal
    (schrodingerGen e C) tₙ h

/-- Definitional identity relating `theta2` to `NumericalAnalysis.magnusOrder4`. -/
lemma theta2_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (tₙ h : ℝ) :
    theta2 e C tₙ h = NumericalAnalysis.magnusOrder4 (schrodingerGen e C) tₙ h :=
  rfl

/-- At step size `0`, `theta2` vanishes. -/
@[simp]
lemma theta2_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (tₙ : ℝ) :
    theta2 e C tₙ 0 = 0 :=
  NumericalAnalysis.magnusOrder4_zero _ _

/-! ### 2. Continuous Linearity of Spin-Operator Maps and Second-Order Magnus Form -/

private lemma continuous_sum_aux {ι α : Type*} [TopologicalSpace α] {M : ℕ}
    (s : Finset ι) (f : ι → α → QubitMat M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun t ↦ ∑ i ∈ s, f i t) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma integral_sum_aux {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℝ → QubitMat M)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | @insert a₀ s ha ih =>
    have h1 : Continuous (f a₀) := hf a₀ (Finset.mem_insert_self a₀ s)
    have h2 : Continuous (fun t ↦ ∑ i ∈ s, f i t) :=
      continuous_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ↦ ∑ i ∈ insert a₀ s, f i t) = fun t ↦ f a₀ t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, intervalIntegral.integral_add (h1.intervalIntegrable a b) (h2.intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma continuous_singleSpinTerm_comp {M : ℕ} {f : ℝ → SpinVec M ℝ}
    (hf : ∀ α k, Continuous (fun t ↦ f t α k)) :
    Continuous (fun t ↦ singleSpinTerm (f t)) := by
  change Continuous fun t ↦ ∑ α : PauliAxis, ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k
  refine continuous_sum_aux Finset.univ _ fun α _ ↦
    continuous_sum_aux Finset.univ _ fun k _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const

private lemma continuous_schrodingerGen {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M) :
    Continuous (schrodingerGen e C) := by
  change Continuous (fun t ↦ (-Complex.I) • (singleSpinTerm (e t) + interactionHam C))
  exact ((continuous_singleSpinTerm_comp he).add continuous_const).const_smul (-Complex.I)

private lemma integral_smul_real_const {M : ℕ} (f : ℝ → ℝ) (A : QubitMat M) (a b : ℝ) :
    (∫ t in a..b, (f t : ℂ) • A) = ((∫ t in a..b, f t : ℝ) : ℂ) • A := by
  have h1 : (fun t ↦ (f t : ℂ) • A) = fun t ↦ (f t) • A := by
    ext t i j; simp [Complex.real_smul]
  rw [h1, intervalIntegral.integral_smul_const]
  ext i j; simp [Complex.real_smul]

private lemma integral_singleSpinTerm {M : ℕ} (f : ℝ → SpinVec M ℝ)
    (hf : ∀ α k, Continuous (fun t ↦ f t α k)) (a b : ℝ) :
    (∫ t in a..b, singleSpinTerm (f t)) =
      singleSpinTerm (fun α k ↦ ∫ t in a..b, f t α k) := by
  change (∫ t in a..b, ∑ α : PauliAxis, ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k) =
    ∑ α : PauliAxis, ∑ k : Fin M, ((∫ t in a..b, f t α k : ℝ) : ℂ) • pauliSite M α k
  rw [integral_sum_aux Finset.univ
    (fun α t ↦ ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k)
    (fun α _ ↦ continuous_sum_aux Finset.univ _ fun k _ ↦
      (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_sum_aux Finset.univ
    (fun k t ↦ (f t α k : ℂ) • pauliSite M α k)
    (fun k _ ↦ (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_smul_real_const (fun t ↦ f t α k) (pauliSite M α k) a b

private lemma integral_complex_smul {M : ℕ} (c : ℂ) {f : ℝ → QubitMat M}
    (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, c • f t) = c • ∫ t in a..b, f t := by
  let L : QubitMat M →L[ℝ] QubitMat M :=
    ((LinearMap.lsmul ℂ (QubitMat M) c).restrictScalars ℝ).toContinuousLinearMap
  have hL : ∀ x : QubitMat M, L x = c • x := fun _ ↦ rfl
  simpa only [hL] using L.intervalIntegral_comp_comm (hf.intervalIntegrable a b)

private lemma integral_comm_right_const {M : ℕ} {f : ℝ → QubitMat M} (B : QubitMat M)
    (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, (f t * B - B * f t)) = (∫ t in a..b, f t) * B - B * (∫ t in a..b, f t) := by
  let L : QubitMat M →L[ℝ] QubitMat M :=
    (ContinuousLinearMap.mul ℝ (QubitMat M)).flip B - ContinuousLinearMap.mul ℝ (QubitMat M) B
  have hL : ∀ x : QubitMat M, L x = x * B - B * x := fun _ ↦ rfl
  simpa only [hL] using L.intervalIntegral_comp_comm (hf.intervalIntegrable a b)

/-- Explicit second-order Magnus expansion: for continuous controls $\mathbf{e}$,
$\Theta_1(t_n) = -i \boldsymbol{\mu}(t_n)^\top \mathbb{S}
- i\frac{h}{2}\mathbb{S}^\top C_{\mathrm{in}}\mathbb{S}$. -/
theorem theta1_eq_commonStructure {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M) (tₙ h : ℝ) :
    theta1 e C tₙ h = commonStructure (muVec e tₙ h) C h := by
  rw [theta1_def, NumericalAnalysis.magnusOrder2_def, NumericalAnalysis.magnusTerm1_def]
  have hA : ∀ t, schrodingerGen e C t =
      (-Complex.I) • (singleSpinTerm (e t) + interactionHam C) := fun _ ↦ rfl
  have hrewrite : (fun ζ ↦ schrodingerGen e C (tₙ + ζ)) =
      fun ζ ↦ (-Complex.I) • singleSpinTerm (e (tₙ + ζ)) +
        (-Complex.I) • interactionHam C := by
    ext ζ i j
    rw [hA, smul_add]
  have hcont_s : Continuous (fun ζ ↦ singleSpinTerm (e (tₙ + ζ))) :=
    continuous_singleSpinTerm_comp fun α k ↦ (he α k).comp (continuous_const.add continuous_id)
  have hcont_is : Continuous (fun ζ ↦ (-Complex.I) • singleSpinTerm (e (tₙ + ζ))) :=
    hcont_s.const_smul (-Complex.I)
  rw [hrewrite, intervalIntegral.integral_add (hcont_is.intervalIntegrable 0 h)
    (continuous_const.intervalIntegrable 0 h)]
  rw [integral_complex_smul (-Complex.I) hcont_s,
    integral_singleSpinTerm (fun ζ ↦ e (tₙ + ζ))
      (fun α k ↦ (he α k).comp (continuous_const.add continuous_id)),
    intervalIntegral.integral_const, sub_zero]
  have hcs : commonStructure (muVec e tₙ h) C h =
      (-Complex.I) • singleSpinTerm (muVec e tₙ h) +
        (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
  have hih : interactionHam C = ((1 / 2 : ℝ) : ℂ) • interactionOp C := rfl
  rw [hcs, hih]
  congr 1
  ext i j
  simp only [Complex.real_smul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-! ### 3. Fourth-Order Magnus Expansion (Theorem 1) -/

/-- Algebraic expansion of the generator commutator $[\mathcal{A}(t_1), \mathcal{A}(t_2)]$
appearing in the double integral of $\Theta_2(t_n)$: all four-spin interaction-interaction
commutators cancel identically. -/
theorem comm_schrodingerGen {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (t₁ t₂ : ℝ) :
    schrodingerGen e C t₁ * schrodingerGen e C t₂ -
      schrodingerGen e C t₂ * schrodingerGen e C t₁ =
      -(2 * Complex.I) • singleSpinTerm (wedgeProd e e t₁ t₂) -
        ((1 / 2 : ℝ) : ℂ) •
          (singleSpinTerm (fun α k ↦ e t₁ α k - e t₂ α k) * interactionOp C -
            interactionOp C * singleSpinTerm (fun α k ↦ e t₁ α k - e t₂ α k)) := by
  have hA : ∀ t, schrodingerGen e C t =
      (-Complex.I) • (singleSpinTerm (e t) + ((1 / 2 : ℝ) : ℂ) • interactionOp C) :=
    fun _ ↦ rfl
  rw [hA t₁, hA t₂, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [hI2, neg_one_smul]
  have hexpand :
      -((singleSpinTerm (e t₁) + ((1 / 2 : ℝ) : ℂ) • interactionOp C) *
          (singleSpinTerm (e t₂) + ((1 / 2 : ℝ) : ℂ) • interactionOp C) -
        (singleSpinTerm (e t₂) + ((1 / 2 : ℝ) : ℂ) • interactionOp C) *
          (singleSpinTerm (e t₁) + ((1 / 2 : ℝ) : ℂ) • interactionOp C)) =
        -(singleSpinTerm (e t₁) * singleSpinTerm (e t₂) -
            singleSpinTerm (e t₂) * singleSpinTerm (e t₁)) -
          ((1 / 2 : ℝ) : ℂ) •
            ((singleSpinTerm (e t₁) - singleSpinTerm (e t₂)) * interactionOp C -
              interactionOp C * (singleSpinTerm (e t₁) - singleSpinTerm (e t₂))) := by
    simp only [mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, comm_singleSpinTerm_eq_spinCross, ← wedgeProd_self_eq_spinCross,
    ← singleSpinTerm_sub, neg_smul]

/-- Scalar triangular double-integral identity
$\int_0^h \int_0^\zeta (f(\xi) - f(\zeta))\,\mathrm{d}\xi\,\mathrm{d}\zeta
= -2 \int_0^h (\zeta - \frac{h}{2}) f(\zeta)\,\mathrm{d}\zeta$ for continuous $f : \mathbb{R} \to
\mathbb{R}$, proved directly by the Fundamental Theorem of Calculus. -/
theorem double_integral_sub_eq (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) :
    (∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, (f ξ - f ζ)) =
      -2 * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * f ζ := by
  let F : ℝ → ℝ := fun t ↦ ∫ ξ in (0 : ℝ)..t, f ξ
  let G : ℝ → ℝ := fun t ↦ ∫ ζ in (0 : ℝ)..t, ζ * f ζ
  have hF_deriv : ∀ t, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hG_deriv : ∀ t, HasDerivAt G (t * f t) t := fun t ↦ by
    have hcf : Continuous (fun ζ : ℝ ↦ ζ * f ζ) := continuous_id.mul hf
    exact intervalIntegral.integral_hasDerivAt_right (hcf.intervalIntegrable 0 t)
      (hcf.stronglyMeasurableAtFilter _ _) hcf.continuousAt
  have hinner : ∀ ζ, (∫ ξ in (0 : ℝ)..ζ, (f ξ - f ζ)) = F ζ - ζ * f ζ := fun ζ ↦ by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 ζ)
      (continuous_const.intervalIntegrable 0 ζ), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  simp_rw [hinner]
  have hL_deriv : ∀ t, HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..s, (F ζ - ζ * f ζ))
      (F t - t * f t) t := fun t ↦ by
    have hcont : Continuous (fun ζ ↦ F ζ - ζ * f ζ) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt).sub
        (continuous_id.mul hf)
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hR_eq : ∀ t, -2 * (∫ ζ in (0 : ℝ)..t, (ζ - t / 2) * f ζ) = -2 * G t + t * F t := fun t ↦ by
    have hsplit : (fun ζ ↦ (ζ - t / 2) * f ζ) = fun ζ ↦ ζ * f ζ - (t / 2) * f ζ := by
      ext ζ; ring
    have hc1 : Continuous (fun ζ : ℝ ↦ ζ * f ζ) := continuous_id.mul hf
    have hc2 : Continuous (fun ζ : ℝ ↦ (t / 2) * f ζ) := continuous_const.mul hf
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t)
      (hc2.intervalIntegrable 0 t), intervalIntegral.integral_const_mul]
    dsimp only [F, G]; ring
  rw [hR_eq h]
  have hR_deriv : ∀ t, HasDerivAt (fun s ↦ -2 * G s + s * F s) (F t - t * f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ -2 * G s) (-2 * (t * f t)) t := (hG_deriv t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s ↦ s * F s) (1 * F t + t * f t) t :=
      (hasDerivAt_id t).mul (hF_deriv t)
    have h12 : HasDerivAt (fun s ↦ -2 * G s + s * F s) (-2 * (t * f t) + (1 * F t + t * f t)) t :=
      h1.add h2
    rwa [show -2 * (t * f t) + (1 * F t + t * f t) = F t - t * f t by ring] at h12
  have hdiff : ∀ t, HasDerivAt
      (fun s ↦ (∫ ζ in (0 : ℝ)..s, (F ζ - ζ * f ζ)) - (-2 * G s + s * F s)) 0 t := fun t ↦ by
    have hs : HasDerivAt
        (fun s ↦ (∫ ζ in (0 : ℝ)..s, (F ζ - ζ * f ζ)) - (-2 * G s + s * F s))
        ((F t - t * f t) - (F t - t * f t)) t :=
      (hL_deriv t).sub (hR_deriv t)
    rwa [sub_self] at hs
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdiff t).differentiableAt)
    (fun t ↦ (hdiff t).deriv) h 0
  have h0 : (∫ ζ in (0 : ℝ)..(0 : ℝ), (F ζ - ζ * f ζ)) - (-2 * G 0 + 0 * F 0) = 0 := by
    simp [G]
  linarith [hconst, h0]

private lemma continuous_wedgeProd_self_comp {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (tₙ : ℝ) (α : PauliAxis) (k : Fin M) :
    Continuous (fun p : ℝ × ℝ ↦ wedgeProd e e (tₙ + p.1) (tₙ + p.2) α k) := by
  have he' : ∀ β, Continuous (fun t ↦ e (tₙ + t) β k) := fun β ↦
    (he β k).comp (continuous_const.add continuous_id)
  cases α with
  | X =>
    exact ((he' .Y).comp continuous_fst).mul ((he' .Z).comp continuous_snd)
      |>.sub (((he' .Z).comp continuous_fst).mul ((he' .Y).comp continuous_snd))
  | Y =>
    exact ((he' .Z).comp continuous_fst).mul ((he' .X).comp continuous_snd)
      |>.sub (((he' .X).comp continuous_fst).mul ((he' .Z).comp continuous_snd))
  | Z =>
    exact ((he' .X).comp continuous_fst).mul ((he' .Y).comp continuous_snd)
      |>.sub (((he' .Y).comp continuous_fst).mul ((he' .X).comp continuous_snd))

private lemma continuous_inner_wedgeProd {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (tₙ : ℝ) (α : PauliAxis) (k : Fin M) :
    Continuous (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) := by
  have hcont : ∀ β γ : PauliAxis,
      Continuous (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) β k * e (tₙ + ζ) γ k) := by
    intro β γ
    have hβ : Continuous (fun t ↦ e (tₙ + t) β k) :=
      (he β k).comp (continuous_const.add continuous_id)
    have hγ : Continuous (fun t ↦ e (tₙ + t) γ k) :=
      (he γ k).comp (continuous_const.add continuous_id)
    have heq : (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) β k * e (tₙ + ζ) γ k) =
        fun ζ : ℝ ↦ (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) β k) * e (tₙ + ζ) γ k := by
      ext ζ; exact intervalIntegral.integral_mul_const _ _
    rw [heq]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hβ.intervalIntegrable a b) 0).mul hγ
  have hsub : ∀ β γ : PauliAxis,
      Continuous (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ,
        (e (tₙ + ξ) β k * e (tₙ + ζ) γ k - e (tₙ + ξ) γ k * e (tₙ + ζ) β k)) := by
    intro β γ
    have heq : (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ,
          (e (tₙ + ξ) β k * e (tₙ + ζ) γ k - e (tₙ + ξ) γ k * e (tₙ + ζ) β k)) =
        fun ζ : ℝ ↦ (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) β k * e (tₙ + ζ) γ k) -
          (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) γ k * e (tₙ + ζ) β k) := by
      ext ζ
      exact intervalIntegral.integral_sub
        ((((he β k).comp (continuous_const.add continuous_id)).mul
            continuous_const).intervalIntegrable 0 ζ)
        ((((he γ k).comp (continuous_const.add continuous_id)).mul
            continuous_const).intervalIntegrable 0 ζ)
    rw [heq]
    exact Continuous.sub (hcont β γ) (hcont γ β)
  cases α with
  | X => exact hsub .Y .Z
  | Y => exact hsub .Z .X
  | Z => exact hsub .X .Y

private lemma continuous_inner_diff {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (tₙ : ℝ) (α : PauliAxis) (k : Fin M) :
    Continuous (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) := by
  have he' : Continuous (fun t ↦ e (tₙ + t) α k) :=
    (he α k).comp (continuous_const.add continuous_id)
  have heq : (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) =
      fun ζ : ℝ ↦ (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) α k) - ζ * e (tₙ + ζ) α k := by
    ext ζ
    rw [intervalIntegral.integral_sub (he'.intervalIntegrable 0 ζ)
      (continuous_const.intervalIntegrable 0 ζ), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  rw [heq]
  exact (intervalIntegral.continuous_primitive (fun a b ↦ he'.intervalIntegrable a b) 0).sub
    (continuous_id.mul he')

/-- For continuous controls $\mathbf{e}$ and an arbitrary interaction tensor $C_{\mathrm{in}}$,
the fourth-order Magnus expansion decomposes as
$\Theta_2(t_n) = -i \mathbf{r}(t_n)^\top \mathbb{S} - i\frac{h}{2}\mathbb{S}^\top C_{\mathrm{in}}
\mathbb{S} + [\mathbf{u}(t_n)^\top \mathbb{S}, \mathbb{S}^\top C_{\mathrm{in}} \mathbb{S}]$. -/
theorem theta2_eq {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M) (tₙ h : ℝ) :
    theta2 e C tₙ h =
      commonStructure (rVec e tₙ h) C h +
        (singleSpinTerm (uVec e tₙ h) * interactionOp C -
          interactionOp C * singleSpinTerm (uVec e tₙ h)) := by
  rw [theta2_def, NumericalAnalysis.magnusOrder4_def, ← NumericalAnalysis.magnusOrder2_def,
    ← theta1_def, theta1_eq_commonStructure he C tₙ h, NumericalAnalysis.magnusTerm2_def]
  have hinner : ∀ ζ : ℝ,
      (∫ ξ in (0 : ℝ)..ζ,
        (schrodingerGen e C (tₙ + ξ) * schrodingerGen e C (tₙ + ζ) -
          schrodingerGen e C (tₙ + ζ) * schrodingerGen e C (tₙ + ξ))) =
      -(2 * Complex.I) • singleSpinTerm
          (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) -
        ((1 / 2 : ℝ) : ℂ) •
          (singleSpinTerm
              (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) *
              interactionOp C -
            interactionOp C *
              singleSpinTerm
                (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k))) := by
    intro ζ
    simp_rw [comm_schrodingerGen]
    have hc1_inner : Continuous (fun ξ ↦ singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ))) :=
      continuous_singleSpinTerm_comp fun α k ↦
        (continuous_wedgeProd_self_comp he tₙ α k).comp (continuous_id.prodMk continuous_const)
    have hc1 : Continuous (fun ξ ↦ -(2 * Complex.I) •
        singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ))) :=
      hc1_inner.const_smul (-(2 * Complex.I))
    have hc2_vec : Continuous (fun ξ ↦
        singleSpinTerm (fun α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k)) :=
      continuous_singleSpinTerm_comp fun α k ↦
        ((he α k).comp (continuous_const.add continuous_id)).sub continuous_const
    have hc2_comm : Continuous (fun ξ ↦
        singleSpinTerm (fun α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k) * interactionOp C -
          interactionOp C * singleSpinTerm (fun α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k)) :=
      (hc2_vec.mul continuous_const).sub (continuous_const.mul hc2_vec)
    have hc2 : Continuous (fun ξ ↦ ((1 / 2 : ℝ) : ℂ) •
        (singleSpinTerm (fun α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k) * interactionOp C -
          interactionOp C * singleSpinTerm (fun α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k))) :=
      hc2_comm.const_smul ((1 / 2 : ℝ) : ℂ)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 ζ) (hc2.intervalIntegrable 0 ζ),
      integral_complex_smul (-(2 * Complex.I)) hc1_inner,
      integral_singleSpinTerm (fun ξ ↦ wedgeProd e e (tₙ + ξ) (tₙ + ζ))
        (fun α k ↦ (continuous_wedgeProd_self_comp he tₙ α k).comp
          (continuous_id.prodMk continuous_const)),
      integral_complex_smul ((1 / 2 : ℝ) : ℂ) hc2_comm,
      integral_comm_right_const (interactionOp C) hc2_vec,
      integral_singleSpinTerm (fun ξ α k ↦ e (tₙ + ξ) α k - e (tₙ + ζ) α k)
        (fun α k ↦ ((he α k).comp (continuous_const.add continuous_id)).sub continuous_const)]
  simp_rw [hinner]
  have houter1_inner : Continuous (fun ζ ↦ singleSpinTerm
      (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)) :=
    continuous_singleSpinTerm_comp fun α k ↦ continuous_inner_wedgeProd he tₙ α k
  have houter1 : Continuous (fun ζ ↦ -(2 * Complex.I) • singleSpinTerm
      (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)) :=
    houter1_inner.const_smul (-(2 * Complex.I))
  have houter2_vec : Continuous (fun ζ ↦ singleSpinTerm
      (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k))) :=
    continuous_singleSpinTerm_comp fun α k ↦ continuous_inner_diff he tₙ α k
  have houter2_comm : Continuous (fun ζ ↦
      singleSpinTerm (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) *
          interactionOp C -
        interactionOp C * singleSpinTerm
          (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k))) :=
    (houter2_vec.mul continuous_const).sub (continuous_const.mul houter2_vec)
  have houter2 : Continuous (fun ζ ↦ ((1 / 2 : ℝ) : ℂ) •
      (singleSpinTerm (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) *
          interactionOp C -
        interactionOp C * singleSpinTerm
          (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)))) :=
    houter2_comm.const_smul ((1 / 2 : ℝ) : ℂ)
  rw [intervalIntegral.integral_sub (houter1.intervalIntegrable 0 h)
      (houter2.intervalIntegrable 0 h),
    integral_complex_smul (-(2 * Complex.I)) houter1_inner,
    integral_singleSpinTerm
      (fun ζ α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)
      (fun α k ↦ continuous_inner_wedgeProd he tₙ α k),
    integral_complex_smul ((1 / 2 : ℝ) : ℂ) houter2_comm,
    integral_comm_right_const (interactionOp C) houter2_vec,
    integral_singleSpinTerm
      (fun ζ α k ↦ ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k))
      (fun α k ↦ continuous_inner_diff he tₙ α k)]
  have hu_vec :
      (fun α k ↦ ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) α k - e (tₙ + ζ) α k)) =
        fun α k ↦ (4 : ℝ) * uVec e tₙ h α k := by
    ext α k
    rw [double_integral_sub_eq (fun s ↦ e (tₙ + s) α k)
      ((he α k).comp (continuous_const.add continuous_id)) h, uVec_def]
    ring
  rw [hu_vec, singleSpinTerm_smul]
  have hr_eq : singleSpinTerm (rVec e tₙ h) =
      singleSpinTerm (muVec e tₙ h) -
        singleSpinTerm (fun α k ↦
          ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) := by
    rw [← singleSpinTerm_sub]; rfl
  have hcs : commonStructure (muVec e tₙ h) C h =
      (-Complex.I) • singleSpinTerm (muVec e tₙ h) +
        (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
  have hcs' : commonStructure (rVec e tₙ h) C h =
      (-Complex.I) • singleSpinTerm (rVec e tₙ h) +
        (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
  rw [hcs, hcs', hr_eq, smul_sub]
  have hsmul : ∀ (r : ℝ) (X : QubitMat M), r • X = (r : ℂ) • X := fun r X ↦ by
    ext i j; simp [Complex.real_smul]
  simp only [hsmul, smul_mul_assoc, mul_smul_comm]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Skew-Hermiticity of $\Theta_2(t_n)$ for strictly pairwise couplings and continuous controls. -/
theorem theta2_conjTranspose {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (tₙ h : ℝ) :
    (theta2 e C tₙ h)ᴴ = -theta2 e C tₙ h :=
  NumericalAnalysis.star_magnusOrder4 (continuous_schrodingerGen he C)
    (fun t ↦ schrodingerGen_conjTranspose e hC t) tₙ h

/-- Unitarity of $e^{\Theta_2(t_n)}$ for strictly pairwise couplings and continuous controls. -/
theorem exp_theta2_mem_unitaryGroup {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (tₙ h : ℝ) :
    NormedSpace.exp (theta2 e C tₙ h) ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  NumericalAnalysis.exp_magnusOrder4_mem_unitary (continuous_schrodingerGen he C)
    (fun t ↦ schrodingerGen_conjTranspose e hC t) tₙ h

/-! ### 4. Isotropic Hamiltonians with Identical Controls (Lemma 2 and Theorem 4) -/

/-- Isotropic interaction tensor $C_{\mathrm{iso}}$ with equal diagonal blocks $C_0$ along
$X, Y, Z$ and zero off-diagonal blocks. -/
def isotropicTensor {M : ℕ} (C₀ : Matrix (Fin M) (Fin M) ℝ) : InteractionTensor M :=
  fun α β ↦ if α = β then C₀ else 0

/-- Definitional block evaluation of `isotropicTensor`. -/
lemma isotropicTensor_def {M : ℕ} (C₀ : Matrix (Fin M) (Fin M) ℝ) (α β : PauliAxis) :
    isotropicTensor C₀ α β = if α = β then C₀ else 0 :=
  rfl

private lemma comm_pauliSite_pair_sum {M : ℕ} (α : PauliAxis) (j k : Fin M) :
    (∑ l : Fin M, pauliSite M α l) *
        (pauliSite M .X j * pauliSite M .X k + pauliSite M .Y j * pauliSite M .Y k +
          pauliSite M .Z j * pauliSite M .Z k) -
      (pauliSite M .X j * pauliSite M .X k + pauliSite M .Y j * pauliSite M .Y k +
          pauliSite M .Z j * pauliSite M .Z k) *
        (∑ l : Fin M, pauliSite M α l) = 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [pauliSite_mul_self]
    noncomm_ring
  · have hcomm_site : ∀ (γ β : PauliAxis) (l : Fin M),
        pauliSite M γ l * (pauliSite M β j * pauliSite M β k) -
          (pauliSite M β j * pauliSite M β k) * pauliSite M γ l =
        (if l = j then (pauliSite M γ j * pauliSite M β j - pauliSite M β j * pauliSite M γ j) *
            pauliSite M β k else 0) +
        (if l = k then pauliSite M β j *
            (pauliSite M γ k * pauliSite M β k - pauliSite M β k * pauliSite M γ k) else 0) := by
      intro γ β l
      by_cases hlj : l = j
      · subst hlj
        have hlk : l ≠ k := hjk
        simp only [↓reduceIte, hlk, add_zero]
        have hck := pauliSite_mul_comm_of_ne (M := M) (α := γ) (β := β) hlk
        calc pauliSite M γ l * (pauliSite M β l * pauliSite M β k) -
              pauliSite M β l * pauliSite M β k * pauliSite M γ l
            = pauliSite M γ l * pauliSite M β l * pauliSite M β k -
                pauliSite M β l * (pauliSite M β k * pauliSite M γ l) := by
              simp only [Matrix.mul_assoc]
          _ = pauliSite M γ l * pauliSite M β l * pauliSite M β k -
                pauliSite M β l * (pauliSite M γ l * pauliSite M β k) := by rw [← hck]
          _ = (pauliSite M γ l * pauliSite M β l - pauliSite M β l * pauliSite M γ l) *
                pauliSite M β k := by noncomm_ring
      · by_cases hlk : l = k
        · subst hlk
          simp only [hlj, ↓reduceIte, zero_add]
          have hcj := pauliSite_mul_comm_of_ne (M := M) (α := γ) (β := β) hlj
          calc pauliSite M γ l * (pauliSite M β j * pauliSite M β l) -
                pauliSite M β j * pauliSite M β l * pauliSite M γ l
              = (pauliSite M γ l * pauliSite M β j) * pauliSite M β l -
                  pauliSite M β j * (pauliSite M β l * pauliSite M γ l) := by
                simp only [Matrix.mul_assoc]
            _ = (pauliSite M β j * pauliSite M γ l) * pauliSite M β l -
                  pauliSite M β j * (pauliSite M β l * pauliSite M γ l) := by rw [hcj]
            _ = pauliSite M β j *
                  (pauliSite M γ l * pauliSite M β l - pauliSite M β l * pauliSite M γ l) := by
                noncomm_ring
        · simp only [hlj, hlk, ↓reduceIte, add_zero]
          have hcj := pauliSite_mul_comm_of_ne (M := M) (α := γ) (β := β) hlj
          have hck := pauliSite_mul_comm_of_ne (M := M) (α := γ) (β := β) hlk
          calc pauliSite M γ l * (pauliSite M β j * pauliSite M β k) -
                pauliSite M β j * pauliSite M β k * pauliSite M γ l
              = (pauliSite M γ l * pauliSite M β j) * pauliSite M β k -
                  pauliSite M β j * (pauliSite M β k * pauliSite M γ l) := by
                simp only [Matrix.mul_assoc]
            _ = (pauliSite M β j * pauliSite M γ l) * pauliSite M β k -
                  pauliSite M β j * (pauliSite M γ l * pauliSite M β k) := by rw [hcj, ← hck]
            _ = 0 := by noncomm_ring
    have hsum_comm : ∀ (γ β : PauliAxis),
        (∑ l : Fin M, pauliSite M γ l) * (pauliSite M β j * pauliSite M β k) -
          (pauliSite M β j * pauliSite M β k) * (∑ l : Fin M, pauliSite M γ l) =
        (pauliSite M γ j * pauliSite M β j - pauliSite M β j * pauliSite M γ j) * pauliSite M β k +
          pauliSite M β j *
            (pauliSite M γ k * pauliSite M β k - pauliSite M β k * pauliSite M γ k) := by
      intro γ β
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [hcomm_site, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hXY : ∀ i : Fin M, pauliSite M .X i * pauliSite M .Y i -
        pauliSite M .Y i * pauliSite M .X i = (2 * Complex.I) • pauliSite M .Z i := fun i ↦ by
      simp only [← siteOp_pauliMat, siteOp_comm, ↓reduceIte, pauliMat_comm_XY, siteOp_smul]
    have hYZ : ∀ i : Fin M, pauliSite M .Y i * pauliSite M .Z i -
        pauliSite M .Z i * pauliSite M .Y i = (2 * Complex.I) • pauliSite M .X i := fun i ↦ by
      simp only [← siteOp_pauliMat, siteOp_comm, ↓reduceIte, pauliMat_comm_YZ, siteOp_smul]
    have hZX : ∀ i : Fin M, pauliSite M .Z i * pauliSite M .X i -
        pauliSite M .X i * pauliSite M .Z i = (2 * Complex.I) • pauliSite M .Y i := fun i ↦ by
      simp only [← siteOp_pauliMat, siteOp_comm, ↓reduceIte, pauliMat_comm_ZX, siteOp_smul]
    have hYX : ∀ i : Fin M, pauliSite M .Y i * pauliSite M .X i -
        pauliSite M .X i * pauliSite M .Y i = -((2 * Complex.I) • pauliSite M .Z i) := fun i ↦ by
      rw [← hXY i, neg_sub]
    have hZY : ∀ i : Fin M, pauliSite M .Z i * pauliSite M .Y i -
        pauliSite M .Y i * pauliSite M .Z i = -((2 * Complex.I) • pauliSite M .X i) := fun i ↦ by
      rw [← hYZ i, neg_sub]
    have hXZ : ∀ i : Fin M, pauliSite M .X i * pauliSite M .Z i -
        pauliSite M .Z i * pauliSite M .X i = -((2 * Complex.I) • pauliSite M .Y i) := fun i ↦ by
      rw [← hZX i, neg_sub]
    have hsplit :
        (∑ l : Fin M, pauliSite M α l) *
            (pauliSite M .X j * pauliSite M .X k + pauliSite M .Y j * pauliSite M .Y k +
              pauliSite M .Z j * pauliSite M .Z k) -
          (pauliSite M .X j * pauliSite M .X k + pauliSite M .Y j * pauliSite M .Y k +
              pauliSite M .Z j * pauliSite M .Z k) *
            (∑ l : Fin M, pauliSite M α l) =
        ((∑ l : Fin M, pauliSite M α l) * (pauliSite M .X j * pauliSite M .X k) -
          (pauliSite M .X j * pauliSite M .X k) * (∑ l : Fin M, pauliSite M α l)) +
        ((∑ l : Fin M, pauliSite M α l) * (pauliSite M .Y j * pauliSite M .Y k) -
          (pauliSite M .Y j * pauliSite M .Y k) * (∑ l : Fin M, pauliSite M α l)) +
        ((∑ l : Fin M, pauliSite M α l) * (pauliSite M .Z j * pauliSite M .Z k) -
          (pauliSite M .Z j * pauliSite M .Z k) * (∑ l : Fin M, pauliSite M α l)) := by
      noncomm_ring
    rw [hsplit, hsum_comm α .X, hsum_comm α .Y, hsum_comm α .Z]
    cases α with
    | X =>
      simp only [sub_self, zero_mul, mul_zero, add_zero, zero_add, hXY, hXZ, neg_mul, mul_neg,
        smul_mul_assoc, mul_smul_comm]
      abel
    | Y =>
      simp only [sub_self, zero_mul, mul_zero, add_zero, hYX, hYZ, neg_mul, mul_neg,
        smul_mul_assoc, mul_smul_comm]
      abel
    | Z =>
      simp only [sub_self, zero_mul, mul_zero, add_zero, hZX, hZY, neg_mul, mul_neg,
        smul_mul_assoc, mul_smul_comm]
      abel

/-- For every axis $\alpha \in \{X, Y, Z\}$ and arbitrary coupling matrix
$C_0 \in \mathbb{R}^{M \times M}$, the uniform single-spin sum $\mathbf{1}^\top \mathbb{S}^\alpha$
commutes with the isotropic Heisenberg-type interaction
$\sum_{\beta \in \{X, Y, Z\}} (\mathbb{S}^\beta)^\top C_0 \mathbb{S}^\beta$. -/
theorem comm_ones_axis_isotropic_eq_zero {M : ℕ} (α : PauliAxis)
    (C₀ : Matrix (Fin M) (Fin M) ℝ) :
    axisSingleSpinTerm α (fun _ ↦ 1) * interactionOp (isotropicTensor C₀) -
      interactionOp (isotropicTensor C₀) * axisSingleSpinTerm α (fun _ ↦ 1) = 0 := by
  have h1 : axisSingleSpinTerm α (fun _ ↦ 1) = ∑ l : Fin M, pauliSite M α l := by
    change ∑ l : Fin M, ((1 : ℝ) : ℂ) • pauliSite M α l = _
    simp
  have h2 : interactionOp (isotropicTensor C₀) =
      ∑ j : Fin M, ∑ k : Fin M, (C₀ j k : ℂ) •
        (pauliSite M .X j * pauliSite M .X k + pauliSite M .Y j * pauliSite M .Y k +
          pauliSite M .Z j * pauliSite M .Z k) := by
    change (∑ γ : PauliAxis, ∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
        ((if γ = β then C₀ else 0) j k : ℂ) • (pauliSite M γ j * pauliSite M β k)) = _
    have hdiag : ∀ γ : PauliAxis,
        (∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
          ((if γ = β then C₀ else 0) j k : ℂ) • (pauliSite M γ j * pauliSite M β k)) =
        ∑ j : Fin M, ∑ k : Fin M, (C₀ j k : ℂ) • (pauliSite M γ j * pauliSite M γ k) := by
      intro γ
      rw [Finset.sum_eq_single γ]
      · simp
      · intro β _ hβ; simp [hβ.symm]
      · intro h; exact absurd (Finset.mem_univ γ) h
    simp_rw [hdiag, sum_pauliAxis, ← Finset.sum_add_distrib, ← smul_add]
  rw [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, comm_pauliSite_pair_sum, smul_zero]

/-- For every axis $\alpha \in \{X, Y, Z\}$ and any isotropic interaction tensor `C` satisfying
`IsIsotropicCoupling C C₀`, the uniform single-spin sum $\mathbf{1}^\top \mathbb{S}^\alpha$
commutes with the interaction operator $\mathbb{S}^\top C \mathbb{S}$. -/
theorem comm_ones_axis_isotropic_eq_zero_of_isIsotropic {M : ℕ} (α : PauliAxis)
    {C : InteractionTensor M} {C₀ : Matrix (Fin M) (Fin M) ℝ} (hiso : IsIsotropicCoupling C C₀) :
    axisSingleSpinTerm α (fun _ ↦ 1) * interactionOp C -
      interactionOp C * axisSingleSpinTerm α (fun _ ↦ 1) = 0 := by
  have hC : C = isotropicTensor C₀ := by
    ext β γ j k; simp [isotropicTensor_def, hiso.2.2 β γ]
  rw [hC]
  exact comm_ones_axis_isotropic_eq_zero α C₀

/-- Identical-control pulse profile $\mathbf{e}(t) = (p_x(t)\mathbf{1}, p_y(t)\mathbf{1},
\boldsymbol{\Omega})$ arising in homonuclear liquid-state NMR. -/
def identicalControls {M : ℕ} (px py : ℝ → ℝ) (Ω : Fin M → ℝ) (t : ℝ) : SpinVec M ℝ
  | .X => fun _ ↦ px t
  | .Y => fun _ ↦ py t
  | .Z => Ω

/-- Reduced fourth-order single-spin parameter vector $\mathbf{r}(t_n)$ for isotropic Hamiltonians
with identical $X$- and $Y$-axis controls and static $Z$-axis spin offsets. -/
noncomputable def rVecIsotropic {M : ℕ} (px py : ℝ → ℝ) (Ω : Fin M → ℝ)
    (tₙ h : ℝ) : SpinVec M ℝ
  | .X => fun k ↦
      (∫ ζ in (0 : ℝ)..h, px (tₙ + ζ)) + (∫ ζ in (0 : ℝ)..h, (2 * ζ - h) * py (tₙ + ζ)) * Ω k
  | .Y => fun k ↦
      (∫ ζ in (0 : ℝ)..h, py (tₙ + ζ)) - (∫ ζ in (0 : ℝ)..h, (2 * ζ - h) * px (tₙ + ζ)) * Ω k
  | .Z => fun k ↦
      -(∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
          (px (tₙ + ξ) * py (tₙ + ζ) - px (tₙ + ζ) * py (tₙ + ξ))) + h * Ω k

/-- Explicit components of `uVec` under identical controls: the $Z$-component vanishes identically
and the $X$- and $Y$-components are uniform across all spins. -/
theorem uVec_identicalControls {M : ℕ} (px py : ℝ → ℝ) (Ω : Fin M → ℝ) (tₙ h : ℝ) :
    uVec (identicalControls px py Ω) tₙ h .X =
        (fun _ ↦ -(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * px (tₙ + ζ)) ∧
      uVec (identicalControls px py Ω) tₙ h .Y =
        (fun _ ↦ -(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * py (tₙ + ζ)) ∧
      uVec (identicalControls px py Ω) tₙ h .Z = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  ext k
  simp only [uVec_def, identicalControls, Pi.zero_apply]
  have hlin : (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * Ω k) = 0 := by
    have hid : Continuous (fun ζ : ℝ ↦ ζ) := continuous_id
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (hid.intervalIntegrable 0 h)
        (continuous_const.intervalIntegrable 0 h),
      integral_id, intervalIntegral.integral_const]
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_eq_mul]
    ring
  rw [hlin, mul_zero]

/-- Under identical controls, `rVec` simplifies to `rVecIsotropic`. -/
theorem rVec_identicalControls_eq_rVecIsotropic {M : ℕ} {px py : ℝ → ℝ}
    (hpx : Continuous px) (hpy : Continuous py) (Ω : Fin M → ℝ) (tₙ h : ℝ) :
    rVec (identicalControls px py Ω) tₙ h = rVecIsotropic px py Ω tₙ h := by
  ext α k
  cases α with
  | X =>
    have hw : ∀ t s, wedgeProd (identicalControls px py Ω) (identicalControls px py Ω) t s .X k =
        py t * Ω k - Ω k * py s := fun _ _ ↦ rfl
    simp only [rVec_def, muVec_def, rVecIsotropic, hw, identicalControls]
    have hfactor : ∀ ζ : ℝ, (∫ ξ in (0 : ℝ)..ζ, (py (tₙ + ξ) * Ω k - Ω k * py (tₙ + ζ))) =
        (∫ ξ in (0 : ℝ)..ζ, (py (tₙ + ξ) - py (tₙ + ζ))) * Ω k := fun ζ ↦ by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun ξ _ ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_mul_const,
      double_integral_sub_eq (fun s ↦ py (tₙ + s))
        (hpy.comp (continuous_const.add continuous_id)) h]
    have h2 : -2 * (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * py (tₙ + ζ)) =
        -(∫ ζ in (0 : ℝ)..h, (2 * ζ - h) * py (tₙ + ζ)) := by
      rw [show (fun ζ ↦ (2 * ζ - h) * py (tₙ + ζ)) = fun ζ ↦ 2 * ((ζ - h / 2) * py (tₙ + ζ))
        from by ext ζ; ring, intervalIntegral.integral_const_mul]
      ring
    rw [h2]; ring
  | Y =>
    have hw : ∀ t s, wedgeProd (identicalControls px py Ω) (identicalControls px py Ω) t s .Y k =
        Ω k * px s - px t * Ω k := fun _ _ ↦ rfl
    simp only [rVec_def, muVec_def, rVecIsotropic, hw, identicalControls]
    have hfactor : ∀ ζ : ℝ, (∫ ξ in (0 : ℝ)..ζ, (Ω k * px (tₙ + ζ) - px (tₙ + ξ) * Ω k)) =
        -(∫ ξ in (0 : ℝ)..ζ, (px (tₙ + ξ) - px (tₙ + ζ))) * Ω k := fun ζ ↦ by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun ξ _ ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      double_integral_sub_eq (fun s ↦ px (tₙ + s))
        (hpx.comp (continuous_const.add continuous_id)) h]
    have h2 : -2 * (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * px (tₙ + ζ)) =
        -(∫ ζ in (0 : ℝ)..h, (2 * ζ - h) * px (tₙ + ζ)) := by
      rw [show (fun ζ ↦ (2 * ζ - h) * px (tₙ + ζ)) = fun ζ ↦ 2 * ((ζ - h / 2) * px (tₙ + ζ))
        from by ext ζ; ring, intervalIntegral.integral_const_mul]
      ring
    rw [h2]; ring
  | Z =>
    have hw : ∀ t s, wedgeProd (identicalControls px py Ω) (identicalControls px py Ω) t s .Z k =
        px t * py s - py t * px s := fun _ _ ↦ rfl
    simp only [rVec_def, muVec_def, rVecIsotropic, hw, identicalControls,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hswap : ∀ ζ : ℝ,
        (∫ ξ in (0 : ℝ)..ζ, (px (tₙ + ξ) * py (tₙ + ζ) - py (tₙ + ξ) * px (tₙ + ζ))) =
        ∫ ξ in (0 : ℝ)..ζ, (px (tₙ + ξ) * py (tₙ + ζ) - px (tₙ + ζ) * py (tₙ + ξ)) := fun ζ ↦
      intervalIntegral.integral_congr fun ξ _ ↦ by ring
    simp_rw [hswap]; ring

/-- For an isotropic Hamiltonian with identical continuous controls
$\mathbf{e}(t) = (p_x(t)\mathbf{1}, p_y(t)\mathbf{1}, \boldsymbol{\Omega})$, the commutator in
the fourth-order Magnus expansion vanishes identically, leaving
$\Theta_2(t_n) = -i \mathbf{r}(t_n)^\top \mathbb{S} - i\frac{h}{2}\mathbb{S}^\top
C_{\mathrm{iso}}\mathbb{S}$ in the common structure with $\mathbf{r}(t_n)$ given by
`rVecIsotropic`. -/
theorem theta2_isotropic_eq {M : ℕ} {px py : ℝ → ℝ} (hpx : Continuous px) (hpy : Continuous py)
    (Ω : Fin M → ℝ) {C : InteractionTensor M} {C₀ : Matrix (Fin M) (Fin M) ℝ}
    (hiso : IsIsotropicCoupling C C₀) (tₙ h : ℝ) :
    theta2 (identicalControls px py Ω) C tₙ h =
      commonStructure (rVecIsotropic px py Ω tₙ h) C h := by
  have he : ∀ α k, Continuous (fun t ↦ identicalControls px py Ω t α k) := fun α k ↦ by
    cases α with
    | X => exact hpx
    | Y => exact hpy
    | Z => exact continuous_const
  rw [theta2_eq he C tₙ h, rVec_identicalControls_eq_rVecIsotropic hpx hpy Ω tₙ h]
  obtain ⟨huX, huY, huZ⟩ := uVec_identicalControls px py Ω tₙ h
  have hu_op : singleSpinTerm (uVec (identicalControls px py Ω) tₙ h) =
      ((-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * px (tₙ + ζ) : ℝ) : ℂ) •
          axisSingleSpinTerm .X (fun _ ↦ 1) +
        ((-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * py (tₙ + ζ) : ℝ) : ℂ) •
          axisSingleSpinTerm .Y (fun _ ↦ 1) := by
    change ∑ α : PauliAxis, axisSingleSpinTerm α (uVec (identicalControls px py Ω) tₙ h α) = _
    rw [sum_pauliAxis, huX, huY, huZ]
    have hZ0 : axisSingleSpinTerm .Z (0 : Fin M → ℝ) = 0 := by
      change ∑ k : Fin M, ((0 : ℝ) : ℂ) • pauliSite M .Z k = 0; simp
    rw [hZ0, add_zero]
    congr 1
    · simpa only [mul_one] using axisSingleSpinTerm_smul .X
        (-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * px (tₙ + ζ)) (fun _ ↦ 1)
    · simpa only [mul_one] using axisSingleSpinTerm_smul .Y
        (-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * py (tₙ + ζ)) (fun _ ↦ 1)
  have hcomm0 : singleSpinTerm (uVec (identicalControls px py Ω) tₙ h) * interactionOp C -
      interactionOp C * singleSpinTerm (uVec (identicalControls px py Ω) tₙ h) = 0 := by
    rw [hu_op]
    have hX0 := comm_ones_axis_isotropic_eq_zero_of_isIsotropic .X hiso
    have hY0 := comm_ones_axis_isotropic_eq_zero_of_isIsotropic .Y hiso
    calc _ = ((-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * px (tₙ + ζ) : ℝ) : ℂ) •
              (axisSingleSpinTerm .X (fun _ ↦ 1) * interactionOp C -
                interactionOp C * axisSingleSpinTerm .X (fun _ ↦ 1)) +
            ((-(1 / 2 : ℝ) * ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * py (tₙ + ζ) : ℝ) : ℂ) •
              (axisSingleSpinTerm .Y (fun _ ↦ 1) * interactionOp C -
                interactionOp C * axisSingleSpinTerm .Y (fun _ ↦ 1)) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
      _ = 0 := by rw [hX0, hY0, smul_zero, smul_zero, add_zero]
  rw [hcomm0, add_zero]

end Papers.arxiv_2312_08310
