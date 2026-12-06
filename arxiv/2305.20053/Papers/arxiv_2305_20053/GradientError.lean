module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Performance Gradient Error Bounds and Derivative-Informed Neural Operator Risks

This module formalizes the neural operator expected and empirical risk objectives, surrogate
performance chain rule, pointwise and Hilbert--Schmidt performance gradient error bounds, and
derivative-informed neural operator (DINO) risk functionals from Sections 3.1--3.2 of Luo,
O'Leary-Roseberry, Chen, and Ghattas (`arXiv:2305.20053v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.20053».bochnerL2SqRisk` and `Papers.«arxiv-2305.20053».empiricalL2SqRisk`:
  parametric Bochner $L^2_{\nu_x}$ squared expected risk and empirical squared $L^2$ risk.
* `Papers.«arxiv-2305.20053».surrogateSaaRisk`,
  `Papers.«arxiv-2305.20053».fderiv_surrogate_performance`, and
  `Papers.«arxiv-2305.20053».fderiv_eq_zero_of_isMinOn`: surrogate sample-average expectation,
  Fréchet chain rule for $z \mapsto Q(u_w(m, z))$, and first-order necessary optimality condition.
* `Papers.«arxiv-2305.20053».norm_fderiv_comp_sub_le` and its joint-differentiability, symmetric,
  true-state, and Hilbert--Schmidt corollaries bounding
  $\|\partial_z Q(u(m, z)) - \partial_z Q(u_w(m, z))\|_{\mathcal{Z}'}$.
* `Papers.«arxiv-2305.20053».dinoH1SqRisk` and `Papers.«arxiv-2305.20053».ouuDinoH01SqRisk`:
  squared $H^1_{\nu_x}$ and $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO risks, orthonormal-basis
  expansions `sq_hilbertSchmidtNorm_eq_tsum_inner` and `sq_hilbertSchmidtNorm_eq_sum_inner`,
  dominance `bochnerL2SqRisk_le_ouuDinoH01SqRisk`, and integrated $L^2(\nu_m \otimes \nu_z)$
  gradient error bound `integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk`.

## Source correspondence

* `sections/neural_operators.tex`, lines 28--38 (`\label{eq:no_exp_risk_min}`):
  `bochnerL2SqRisk` and `empiricalL2SqRisk`.
* `sections/neural_operators.tex`, lines 74--97 (`\label{eq:neural_operator_risk}`,
  `\label{eq:neural_operator_gradient}`): `surrogateSaaRisk`, `fderiv_surrogate_performance`,
  `fderiv_surrogateSaaRisk`, `fderiv_eq_zero_of_isMinOn`, and `norm_fderiv_eq_sub_of_isLocalMin`.
* `sections/neural_operators.tex`, lines 99--141 (`\label{prop:gradient_error}`,
  `\label{eq:gradient_error}`): `norm_fderiv_comp_sub_le`,
  `norm_fderiv_comp_sub_le_of_differentiable`, `norm_fderiv_comp_sub_le_symm`,
  `norm_fderiv_comp_sub_le_true_state`, `norm_fderiv_comp_sub_le_hilbertSchmidt`, and
  `norm_fderiv_comp_sub_le_hilbertSchmidt_of_finiteDimensional`.
* `sections/neural_operators.tex`, lines 150--186 (`\label{eq:generic_dino_exp_risk_min}`,
  `\label{eq:ouu_dino_exp_risk_min}`): `dinoH1SqRisk`, `ouuDinoH01SqRisk`,
  `sq_hilbertSchmidtNorm_eq_tsum_inner`, `sq_hilbertSchmidtNorm_eq_sum_inner`,
  `bochnerL2SqRisk_le_ouuDinoH01SqRisk`, and
  `integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk`.

## Formalization Notes

* `sections/neural_operators.tex`, line 165 (`arXiv:2305.20053v1`): the inline formula writes
  $\|A\|_{\mathrm{HS}(\mathcal{X}, \mathcal{Y})}^2 := \sum_i \langle A e_i, A e_i \rangle^2$ with
  an extra exponent $2$ on each inner product. Since $\langle A e_i, A e_i \rangle = \|A e_i\|^2$,
  the basis-independent squared Hilbert--Schmidt norm is $\sum_i \langle A e_i, A e_i \rangle$
  (`sq_hilbertSchmidtNorm_eq_tsum_inner`, `sq_hilbertSchmidtNorm_eq_sum_inner`), whereas
  `sum_sq_inner_planarFirstCoordProj_basis_dep` and
  `sum_sq_inner_two_smul_id_ne_sq_hilbertSchmidtNorm` show on `EuclideanSpace ℝ (Fin 2)` that the
  squared-inner-product sum is basis-dependent ($1$ vs. $1/2$) and differs from
  $\|2 I\|_{\mathrm{HS}}^2$ ($32$ vs. $8$).
-/

public section

namespace Papers.arxiv_2305_20053

open MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Parametric Bochner $L^2$ and empirical data-driven risks -/

section BochnerL2

variable {X Y : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Squared parametric Bochner $L^2(\nu_x; Y)$ expected risk $\int_X \|T_w(x) - T(x)\|^2 d\nu_x$. -/
noncomputable def bochnerL2SqRisk (ν_x : Measure X) (T_w T : X → Y) : ℝ :=
  ∫ x, ‖T_w x - T x‖ ^ 2 ∂ν_x

/-- Definitional unfolding of `bochnerL2SqRisk`. -/
theorem bochnerL2SqRisk_def (ν_x : Measure X) (T_w T : X → Y) :
    bochnerL2SqRisk ν_x T_w T = ∫ x, ‖T_w x - T x‖ ^ 2 ∂ν_x := by rfl

/-- Evaluation formula for `bochnerL2SqRisk`. -/
@[grind =]
theorem bochnerL2SqRisk_apply (ν_x : Measure X) (T_w T : X → Y) :
    bochnerL2SqRisk ν_x T_w T = ∫ x, ‖T_w x - T x‖ ^ 2 ∂ν_x := by rfl

/-- The squared Bochner $L^2$ expected risk vanishes when `T_w = T`. -/
@[simp]
theorem bochnerL2SqRisk_self (ν_x : Measure X) (T : X → Y) :
    bochnerL2SqRisk ν_x T T = 0 := by simp [bochnerL2SqRisk_apply]

/-- Nonnegativity of `bochnerL2SqRisk`. -/
theorem bochnerL2SqRisk_nonneg (ν_x : Measure X) (T_w T : X → Y) :
    0 ≤ bochnerL2SqRisk ν_x T_w T := integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of `bochnerL2SqRisk` in `T_w` and `T`. -/
theorem bochnerL2SqRisk_comm (ν_x : Measure X) (T_w T : X → Y) :
    bochnerL2SqRisk ν_x T_w T = bochnerL2SqRisk ν_x T T_w := by
  simp_rw [bochnerL2SqRisk_apply, norm_sub_rev]

end BochnerL2

section EmpiricalL2

variable {X Y : Type*} [SeminormedAddCommGroup Y] {N_s : ℕ}

/-- Empirical squared $L^2$ risk $\frac{1}{N_s} \sum_i \|T_w(x_i) - T(x_i)\|^2$ over a sample. -/
noncomputable def empiricalL2SqRisk (samples : Fin N_s → X) (T_w T : X → Y) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ i, ‖T_w (samples i) - T (samples i)‖ ^ 2

/-- Definitional unfolding of `empiricalL2SqRisk`. -/
theorem empiricalL2SqRisk_def (samples : Fin N_s → X) (T_w T : X → Y) :
    empiricalL2SqRisk samples T_w T =
      (N_s : ℝ)⁻¹ * ∑ i, ‖T_w (samples i) - T (samples i)‖ ^ 2 := by rfl

/-- Evaluation formula for `empiricalL2SqRisk`. -/
@[grind =]
theorem empiricalL2SqRisk_apply (samples : Fin N_s → X) (T_w T : X → Y) :
    empiricalL2SqRisk samples T_w T =
      (N_s : ℝ)⁻¹ * ∑ i, ‖T_w (samples i) - T (samples i)‖ ^ 2 := by rfl

/-- The empirical squared $L^2$ risk vanishes when `T_w = T`. -/
@[simp]
theorem empiricalL2SqRisk_self (samples : Fin N_s → X) (T : X → Y) :
    empiricalL2SqRisk samples T T = 0 := by simp [empiricalL2SqRisk_apply]

/-- Nonnegativity of `empiricalL2SqRisk`. -/
theorem empiricalL2SqRisk_nonneg (samples : Fin N_s → X) (T_w T : X → Y) :
    0 ≤ empiricalL2SqRisk samples T_w T := by rw [empiricalL2SqRisk_apply]; positivity

/-- Symmetry of `empiricalL2SqRisk` in `T_w` and `T`. -/
theorem empiricalL2SqRisk_comm (samples : Fin N_s → X) (T_w T : X → Y) :
    empiricalL2SqRisk samples T_w T = empiricalL2SqRisk samples T T_w := by
  simp_rw [empiricalL2SqRisk_apply, norm_sub_rev]

end EmpiricalL2

/-! ### Surrogate sample-average risk, performance chain rule, and first-order optimality -/

/-- Sample-average approximation $\frac{1}{N} \sum_{i=1}^N Q(u_w(m_i, z))$ of the expected
performance functional evaluated through a surrogate operator `u_w`. -/
noncomputable def surrogateSaaRisk {M Z U : Type*} {N : ℕ} (samples : Fin N → M) (Q : U → ℝ)
    (u_w : M → Z → U) (z : Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, Q (u_w (samples i) z)

/-- Unapplied definitional unfolding of `surrogateSaaRisk`. -/
theorem surrogateSaaRisk_def {M Z U : Type*} {N : ℕ} (samples : Fin N → M) (Q : U → ℝ)
    (u_w : M → Z → U) :
    surrogateSaaRisk samples Q u_w = fun z ↦ (N : ℝ)⁻¹ * ∑ i, Q (u_w (samples i) z) := by rfl

/-- Pointwise evaluation of `surrogateSaaRisk`. -/
@[simp, grind =]
theorem surrogateSaaRisk_apply {M Z U : Type*} {N : ℕ} (samples : Fin N → M) (Q : U → ℝ)
    (u_w : M → Z → U) (z : Z) :
    surrogateSaaRisk samples Q u_w z = (N : ℝ)⁻¹ * ∑ i, Q (u_w (samples i) z) := by rfl

/-- Chain rule for the Fréchet derivative of $z' \mapsto Q(u_w(m, z'))$ with respect to `z`. -/
theorem fderiv_surrogate_performance {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Q : U → ℝ} {u_w : M → Z → U} {m : M} {z : Z}
    (hQ : DifferentiableAt ℝ Q (u_w m z)) (hu_w : DifferentiableAt ℝ (u_w m) z) :
    fderiv ℝ (fun z' ↦ Q (u_w m z')) z = (fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u_w m) z) :=
  (hQ.hasFDerivAt.comp z hu_w.hasFDerivAt).fderiv

/-- Fréchet derivative of `surrogateSaaRisk` with respect to the control variable `z`. -/
theorem fderiv_surrogateSaaRisk {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ} (samples : Fin N → M) {Q : U → ℝ}
    {u_w : M → Z → U} {z : Z} (hQ : ∀ i, DifferentiableAt ℝ Q (u_w (samples i) z))
    (hu_w : ∀ i, DifferentiableAt ℝ (u_w (samples i)) z) :
    fderiv ℝ (surrogateSaaRisk samples Q u_w) z =
      (N : ℝ)⁻¹ • ∑ i, (fderiv ℝ Q (u_w (samples i) z)).comp (fderiv ℝ (u_w (samples i)) z) := by
  have hsum : HasFDerivAt (fun z' ↦ ∑ i, Q (u_w (samples i) z'))
      (∑ i, (fderiv ℝ Q (u_w (samples i) z)).comp (fderiv ℝ (u_w (samples i)) z)) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (hQ i).hasFDerivAt.comp z (hu_w i).hasFDerivAt
  rw [surrogateSaaRisk_def]
  exact (hsum.const_mul (N : ℝ)⁻¹).fderiv

/-- First-order necessary optimality condition: if `z_star` minimizes `J` over an admissible set
`Z_ad` that is a neighborhood of `z_star`, then `fderiv ℝ J z_star = 0`. -/
theorem fderiv_eq_zero_of_isMinOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {J : Z → ℝ} {Z_ad : Set Z} {z_star : Z}
    (hmin : IsMinOn J Z_ad z_star) (hnhds : Z_ad ∈ 𝓝 z_star) :
    fderiv ℝ J z_star = 0 :=
  (hmin.isLocalMin hnhds).fderiv_eq_zero

/-- At any local minimizer `z_star` of a surrogate objective `J_w`, `‖fderiv ℝ J z_star‖` equals
the gradient approximation error `‖fderiv ℝ J z_star - fderiv ℝ J_w z_star‖`. -/
theorem norm_fderiv_eq_sub_of_isLocalMin {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {J J_w : Z → ℝ} {z_star : Z} (hmin : IsLocalMin J_w z_star) :
    ‖fderiv ℝ J z_star‖ = ‖fderiv ℝ J z_star - fderiv ℝ J_w z_star‖ := by
  rw [hmin.fderiv_eq_zero, sub_zero]

/-! ### Pointwise and Hilbert--Schmidt performance gradient error bounds -/

/-- Upper bound on the error between the true performance Fréchet derivative
$\partial_z Q(u(m, z))$ and its surrogate $\partial_z Q(u_w(m, z))$ in terms of the state error
$\|u(m, z) - u_w(m, z)\|$ and control Jacobian operator-norm error
$\|\partial_z u(m, z) - \partial_z u_w(m, z)\|$ when `Q` is differentiable with `L_Q`-Lipschitz
derivative. -/
theorem norm_fderiv_comp_sub_le
    {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q))
    {u u_w : M → Z → U} {m : M} {z : Z}
    (hu : DifferentiableAt ℝ (u m) z) (hu_w : DifferentiableAt ℝ (u_w m) z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
        ‖fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by
  rw [fderiv_surrogate_performance (hQ_diff (u m z)) hu,
    fderiv_surrogate_performance (hQ_diff (u_w m z)) hu_w]
  have hdecomp :
      (fderiv ℝ Q (u m z)).comp (fderiv ℝ (u m) z) -
        (fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u_w m) z) =
      (fderiv ℝ Q (u m z) - fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z) +
        (fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z) := by
    ext v; simp [sub_eq_add_neg, add_assoc]
  have hlip : ‖fderiv ℝ Q (u m z) - fderiv ℝ Q (u_w m z)‖ ≤ (L_Q : ℝ) * ‖u m z - u_w m z‖ := by
    simpa [dist_eq_norm] using hQ_lip.dist_le_mul (u m z) (u_w m z)
  rw [hdecomp]
  calc
    ‖(fderiv ℝ Q (u m z) - fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z) +
        (fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z)‖
      ≤ ‖(fderiv ℝ Q (u m z) - fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z)‖ +
          ‖(fderiv ℝ Q (u_w m z)).comp (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ Q (u m z) - fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z‖ +
          ‖fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (L_Q : ℝ) * ‖u m z - u_w m z‖ * ‖fderiv ℝ (u m) z‖ +
          ‖fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by gcongr
    _ = (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
          ‖fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by ring

/-- Lipschitz growth bound controlling `‖fderiv ℝ Q (u_w m z)‖` via `‖fderiv ℝ Q (u m z)‖`. -/
theorem norm_fderiv_surrogate_le {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q))
    (u u_w : M → Z → U) (m : M) (z : Z) :
    ‖fderiv ℝ Q (u_w m z)‖ ≤ ‖fderiv ℝ Q (u m z)‖ + (L_Q : ℝ) * ‖u m z - u_w m z‖ := by
  have hlip : ‖fderiv ℝ Q (u_w m z) - fderiv ℝ Q (u m z)‖ ≤ (L_Q : ℝ) * ‖u m z - u_w m z‖ := by
    rw [norm_sub_rev]; simpa [dist_eq_norm] using hQ_lip.dist_le_mul (u m z) (u_w m z)
  exact (norm_le_insert' _ _).trans (by gcongr)

section NormedGradCorollaries

variable {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Specialization of `norm_fderiv_comp_sub_le` under joint differentiability on `M × Z`. -/
theorem norm_fderiv_comp_sub_le_of_differentiable [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U}
    (hu : Differentiable ℝ (Function.uncurry u))
    (hu_w : Differentiable ℝ (Function.uncurry u_w)) (m : M) (z : Z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
        ‖fderiv ℝ Q (u_w m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by
  have hmk : DifferentiableAt ℝ (fun z' : Z ↦ (m, z')) z :=
    (differentiableAt_const m).prodMk differentiableAt_id
  exact norm_fderiv_comp_sub_le hQ_diff hQ_lip
    ((hu (m, z)).comp z hmk) ((hu_w (m, z)).comp z hmk)

/-- Symmetric counterpart of `norm_fderiv_comp_sub_le` swapping `u` and `u_w` on the right. -/
theorem norm_fderiv_comp_sub_le_symm {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {m : M} {z : Z}
    (hu : DifferentiableAt ℝ (u m) z) (hu_w : DifferentiableAt ℝ (u_w m) z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u_w m) z‖ * ‖u m z - u_w m z‖ +
        ‖fderiv ℝ Q (u m z)‖ * ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by
  rw [norm_sub_rev (fderiv ℝ (fun z' ↦ Q (u m z')) z),
    norm_sub_rev (u m z), norm_sub_rev (fderiv ℝ (u m) z)]
  exact norm_fderiv_comp_sub_le hQ_diff hQ_lip hu_w hu

/-- Surrogate performance gradient error bound expressed purely in terms of true-state quantities
and the approximation errors `‖u m z - u_w m z‖` and `‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖`. -/
theorem norm_fderiv_comp_sub_le_true_state {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {m : M} {z : Z}
    (hu : DifferentiableAt ℝ (u m) z) (hu_w : DifferentiableAt ℝ (u_w m) z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
        (‖fderiv ℝ Q (u m z)‖ + (L_Q : ℝ) * ‖u m z - u_w m z‖) *
          ‖fderiv ℝ (u m) z - fderiv ℝ (u_w m) z‖ := by
  refine (norm_fderiv_comp_sub_le hQ_diff hQ_lip hu hu_w).trans ?_
  gcongr
  exact norm_fderiv_surrogate_le hQ_lip u u_w m z

/-- Sample-average surrogate gradient error bound over `samples : Fin N → M`. -/
theorem norm_fderiv_surrogateSaaRisk_sub_le {N : ℕ} (samples : Fin N → M) {Q : U → ℝ}
    {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q) (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q))
    {u u_w : M → Z → U} {z : Z} (hu : ∀ i, DifferentiableAt ℝ (u (samples i)) z)
    (hu_w : ∀ i, DifferentiableAt ℝ (u_w (samples i)) z) :
    ‖fderiv ℝ (surrogateSaaRisk samples Q u) z -
        fderiv ℝ (surrogateSaaRisk samples Q u_w) z‖ ≤
      (N : ℝ)⁻¹ * ∑ i,
        ((L_Q : ℝ) * ‖fderiv ℝ (u (samples i)) z‖ * ‖u (samples i) z - u_w (samples i) z‖ +
          ‖fderiv ℝ Q (u_w (samples i) z)‖ *
            ‖fderiv ℝ (u (samples i)) z - fderiv ℝ (u_w (samples i)) z‖) := by
  rw [fderiv_surrogateSaaRisk samples (fun i ↦ hQ_diff _) hu,
    fderiv_surrogateSaaRisk samples (fun i ↦ hQ_diff _) hu_w, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa [fderiv_surrogate_performance (hQ_diff _) (hu i),
    fderiv_surrogate_performance (hQ_diff _) (hu_w i)] using
    norm_fderiv_comp_sub_le hQ_diff hQ_lip (hu i) (hu_w i)

end NormedGradCorollaries

section HilbertGradCorollaries

variable {U M Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [CompleteSpace U] in
/-- Every continuous linear map from a finite-dimensional real inner product space into a Hilbert
space has finite Hilbert--Schmidt energy in any Hilbert basis. -/
theorem hilbertSchmidtEnergy_ne_top_of_finiteDimensional {ι : Type*} [FiniteDimensional ℝ Z]
    (A : Z →L[ℝ] U) (b : HilbertBasis ι ℝ Z) : A.hilbertSchmidtEnergy b ≠ ∞ := by
  rw [A.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]; exact ENNReal.ofReal_ne_top

omit [CompleteSpace U] in
/-- On finite-dimensional `Z`, `‖A‖` is unconditionally bounded by `A.hilbertSchmidtNorm`. -/
theorem norm_le_hilbertSchmidtNorm_of_finiteDimensional [FiniteDimensional ℝ Z] (A : Z →L[ℝ] U) :
    ‖A‖ ≤ A.hilbertSchmidtNorm :=
  let b := (stdOrthonormalBasis ℝ Z).toHilbertBasis
  A.norm_le_hilbertSchmidtNorm b (hilbertSchmidtEnergy_ne_top_of_finiteDimensional A b)

omit [CompleteSpace U] in
/-- Hilbert--Schmidt corollary of `norm_fderiv_comp_sub_le` on complete real Hilbert spaces when
the control Jacobian error has finite Hilbert--Schmidt energy. -/
theorem norm_fderiv_comp_sub_le_hilbertSchmidt {ι : Type*} [CompleteSpace Z]
    {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {m : M} {z : Z}
    (hu : DifferentiableAt ℝ (u m) z) (hu_w : DifferentiableAt ℝ (u_w m) z)
    (b : HilbertBasis ι ℝ Z)
    (hHS : (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z).hilbertSchmidtEnergy b ≠ ∞) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
        ‖fderiv ℝ Q (u_w m z)‖ *
          (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z).hilbertSchmidtNorm := by
  refine (norm_fderiv_comp_sub_le hQ_diff hQ_lip hu hu_w).trans ?_
  gcongr
  exact (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z).norm_le_hilbertSchmidtNorm b hHS

omit [CompleteSpace U] in
/-- Unconditional Hilbert--Schmidt performance gradient error bound on finite-dimensional `Z`. -/
theorem norm_fderiv_comp_sub_le_hilbertSchmidt_of_finiteDimensional [FiniteDimensional ℝ Z]
    {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {m : M} {z : Z}
    (hu : DifferentiableAt ℝ (u m) z) (hu_w : DifferentiableAt ℝ (u_w m) z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z - fderiv ℝ (fun z' ↦ Q (u_w m z')) z‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * ‖u m z - u_w m z‖ +
        ‖fderiv ℝ Q (u_w m z)‖ *
          (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z).hilbertSchmidtNorm := by
  refine (norm_fderiv_comp_sub_le hQ_diff hQ_lip hu hu_w).trans ?_
  gcongr
  exact norm_le_hilbertSchmidtNorm_of_finiteDimensional (fderiv ℝ (u m) z - fderiv ℝ (u_w m) z)

end HilbertGradCorollaries

/-! ### Orthonormal-basis inner-product expansion and counterexamples for the squared exponent -/

section HilbertSchmidtBasisExpansion

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- For `A : X →L[ℝ] Y` of finite Hilbert--Schmidt energy relative to `b`, the series of inner
products `⟪A (b i), A (b i)⟫_ℝ` sums to `A.hilbertSchmidtNorm ^ 2`. -/
theorem hasSum_inner_hilbertSchmidtNorm_sq (A : X →L[ℝ] Y) (b : HilbertBasis ι ℝ X)
    (hA : A.hilbertSchmidtEnergy b ≠ ∞) :
    HasSum (fun i ↦ ⟪A (b i), A (b i)⟫_ℝ) (A.hilbertSchmidtNorm ^ 2) := by
  have hsum : ∑' i, ‖A (b i)‖ₑ ^ 2 ≠ ∞ := by rwa [← A.hilbertSchmidtEnergy_def b]
  rw [A.sq_hilbertSchmidtNorm b, A.hilbertSchmidtEnergy_def b,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
  refine (ENNReal.hasSum_toReal hsum).congr_fun fun i ↦ ?_
  rw [ENNReal.toReal_pow, toReal_eNorm, real_inner_self_eq_norm_sq]

omit [CompleteSpace Y] in
/-- Orthonormal-basis expansion `‖A‖_HS ^ 2 = ∑' i, ⟪A (b i), A (b i)⟫_ℝ` for finite-energy `A`. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_inner (A : X →L[ℝ] Y) (b : HilbertBasis ι ℝ X)
    (hA : A.hilbertSchmidtEnergy b ≠ ∞) :
    A.hilbertSchmidtNorm ^ 2 = ∑' i, ⟪A (b i), A (b i)⟫_ℝ :=
  (hasSum_inner_hilbertSchmidtNorm_sq A b hA).tsum_eq.symm

omit [CompleteSpace Y] in
/-- Finite-dimensional orthonormal-basis expansion `‖A‖_HS ^ 2 = ∑ i, ⟪A (b i), A (b i)⟫_ℝ`. -/
theorem sq_hilbertSchmidtNorm_eq_sum_inner [Fintype ι] (A : X →L[ℝ] Y)
    (b : OrthonormalBasis ι ℝ X) : A.hilbertSchmidtNorm ^ 2 = ∑ i, ⟪A (b i), A (b i)⟫_ℝ := by
  have hfin : A.hilbertSchmidtEnergy b.toHilbertBasis ≠ ∞ := by
    rw [A.hilbertSchmidtEnergy_def, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top
  rw [sq_hilbertSchmidtNorm_eq_tsum_inner A b.toHilbertBasis hfin, tsum_fintype]
  simp [b.coe_toHilbertBasis]

end HilbertSchmidtBasisExpansion

private lemma planar_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private noncomputable def rotatedPlanarVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![(√2)⁻¹ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1),
    (√2)⁻¹ • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)]

private lemma orthonormal_rotatedPlanarVec : Orthonormal ℝ rotatedPlanarVec := by
  have hsq : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  rw [orthonormal_iff_ite]; intro i j; rw [planar_inner_eq]
  fin_cases i <;> fin_cases j <;> simp [rotatedPlanarVec] <;> nlinarith [hsq]

/-- The $45^\circ$-rotated orthonormal basis of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotatedPlanarOrthonormalBasis :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_rotatedPlanarVec.linearIndependent
    (by simp)).toOrthonormalBasis (by simpa using orthonormal_rotatedPlanarVec)

/-- Orthogonal projection `(x₀, x₁) ↦ (x₀, 0)` onto the first coordinate of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarFirstCoordProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)) (EuclideanSpace.basisFun (Fin 2) ℝ 0)

/-- Pointwise action of `planarFirstCoordProj` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem planarFirstCoordProj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarFirstCoordProj x = x 0 • EuclideanSpace.single 0 1 := by
  rw [planarFirstCoordProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]

/-- Counterexample refuting basis-independence of `∑ i, ⟪A (e i), A (e i)⟫_ℝ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` (`1` in the standard basis vs. `1 / 2` in the rotated basis). -/
theorem sum_sq_inner_planarFirstCoordProj_basis_dep :
    (∑ i : Fin 2, ⟪planarFirstCoordProj (EuclideanSpace.basisFun (Fin 2) ℝ i),
      planarFirstCoordProj (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ ^ 2) ≠
    (∑ i : Fin 2, ⟪planarFirstCoordProj (rotatedPlanarOrthonormalBasis i),
      planarFirstCoordProj (rotatedPlanarOrthonormalBasis i)⟫_ℝ ^ 2) := by
  have hstd : (∑ i : Fin 2, ⟪planarFirstCoordProj (EuclideanSpace.basisFun (Fin 2) ℝ i),
      planarFirstCoordProj (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ ^ 2) = 1 := by
    simp_rw [planar_inner_eq, Fin.sum_univ_two]; simp [planarFirstCoordProj_apply]
  have hrot : (∑ i : Fin 2, ⟪planarFirstCoordProj (rotatedPlanarOrthonormalBasis i),
      planarFirstCoordProj (rotatedPlanarOrthonormalBasis i)⟫_ℝ ^ 2) = 1 / 2 := by
    have hsq : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    simp_rw [planar_inner_eq, Fin.sum_univ_two]
    simp [rotatedPlanarOrthonormalBasis, rotatedPlanarVec, planarFirstCoordProj_apply]
    nlinarith [hsq]
  rw [hstd, hrot]; norm_num

/-- Counterexample refuting equality of `∑ i, ⟪A (e i), A (e i)⟫_ℝ ^ 2` with
`A.hilbertSchmidtNorm ^ 2` for `A = 2 • id` on `EuclideanSpace ℝ (Fin 2)` (`32` vs. `8`). -/
theorem sum_sq_inner_two_smul_id_ne_sq_hilbertSchmidtNorm :
    (∑ i : Fin 2,
      ⟪((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.basisFun (Fin 2) ℝ i),
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ ^ 2) ≠
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2 := by
  let A := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsum : (∑ i : Fin 2, ⟪A (e i), A (e i)⟫_ℝ ^ 2) = 32 := by
    simp_rw [planar_inner_eq, Fin.sum_univ_two]; simp [A, e]; norm_num
  have hhs : A.hilbertSchmidtNorm ^ 2 = 8 := by
    rw [sq_hilbertSchmidtNorm_eq_sum_inner A e]
    simp_rw [planar_inner_eq, Fin.sum_univ_two]; simp [A, e]; norm_num
  rw [hsum, hhs]; norm_num

/-! ### Derivative-informed neural operator risks and integrated gradient error -/

private lemma hilbertSchmidtNorm_sub_comm
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A B : X →L[ℝ] Y) :
    (A - B).hilbertSchmidtNorm = (B - A).hilbertSchmidtNorm := by
  have h : B - A = (-1 : ℝ) • (A - B) := by ext x; simp
  rw [h, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp

section DinoH1

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Generic derivative-informed neural operator squared $H^1_{\nu_x}$ expected risk. -/
noncomputable def dinoH1SqRisk (ν_x : Measure X) (T_w T : X → Y) : ℝ :=
  ∫ x, (‖T_w x - T x‖ ^ 2 + (fderiv ℝ T_w x - fderiv ℝ T x).hilbertSchmidtNorm ^ 2) ∂ν_x

/-- Definitional unfolding of `dinoH1SqRisk`. -/
theorem dinoH1SqRisk_def (ν_x : Measure X) (T_w T : X → Y) :
    dinoH1SqRisk ν_x T_w T =
      ∫ x, (‖T_w x - T x‖ ^ 2 + (fderiv ℝ T_w x - fderiv ℝ T x).hilbertSchmidtNorm ^ 2) ∂ν_x := by
  rfl

/-- Evaluation formula for `dinoH1SqRisk`. -/
@[grind =]
theorem dinoH1SqRisk_apply (ν_x : Measure X) (T_w T : X → Y) :
    dinoH1SqRisk ν_x T_w T =
      ∫ x, (‖T_w x - T x‖ ^ 2 + (fderiv ℝ T_w x - fderiv ℝ T x).hilbertSchmidtNorm ^ 2) ∂ν_x := by
  rfl

/-- The squared $H^1_{\nu_x}$ DINO risk vanishes when `T_w = T`. -/
@[simp]
theorem dinoH1SqRisk_self (ν_x : Measure X) (T : X → Y) :
    dinoH1SqRisk ν_x T T = 0 := by simp [dinoH1SqRisk_apply]

/-- Nonnegativity of `dinoH1SqRisk`. -/
theorem dinoH1SqRisk_nonneg (ν_x : Measure X) (T_w T : X → Y) :
    0 ≤ dinoH1SqRisk ν_x T_w T := integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Symmetry of `dinoH1SqRisk` in `T_w` and `T`. -/
theorem dinoH1SqRisk_comm (ν_x : Measure X) (T_w T : X → Y) :
    dinoH1SqRisk ν_x T_w T = dinoH1SqRisk ν_x T T_w := by
  simp_rw [dinoH1SqRisk_apply, norm_sub_rev, hilbertSchmidtNorm_sub_comm]

end DinoH1

section OuuDinoH01

variable {M Z U : Type*} [MeasurableSpace M] [MeasurableSpace Z]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Squared $H^{(0,1)}_{\nu_m \otimes \nu_z}$ derivative-informed neural operator expected risk
over the product measure `ν_m.prod ν_z`. -/
noncomputable def ouuDinoH01SqRisk (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U) : ℝ :=
  ∫ p, (‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
    (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) ∂(ν_m.prod ν_z)

/-- Definitional unfolding of `ouuDinoH01SqRisk`. -/
theorem ouuDinoH01SqRisk_def (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U) :
    ouuDinoH01SqRisk ν_m ν_z u_w u =
      ∫ p, (‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
        (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2)
          ∂(ν_m.prod ν_z) := by rfl

/-- Evaluation formula for `ouuDinoH01SqRisk`. -/
@[grind =]
theorem ouuDinoH01SqRisk_apply (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U) :
    ouuDinoH01SqRisk ν_m ν_z u_w u =
      ∫ p, (‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
        (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2)
          ∂(ν_m.prod ν_z) := by rfl

/-- The OUU squared $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO risk vanishes when `u_w = u`. -/
@[simp]
theorem ouuDinoH01SqRisk_self (ν_m : Measure M) (ν_z : Measure Z) (u : M → Z → U) :
    ouuDinoH01SqRisk ν_m ν_z u u = 0 := by simp [ouuDinoH01SqRisk_apply]

/-- Nonnegativity of `ouuDinoH01SqRisk`. -/
theorem ouuDinoH01SqRisk_nonneg (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U) :
    0 ≤ ouuDinoH01SqRisk ν_m ν_z u_w u :=
  integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Symmetry of `ouuDinoH01SqRisk` in `u_w` and `u`. -/
theorem ouuDinoH01SqRisk_comm (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U) :
    ouuDinoH01SqRisk ν_m ν_z u_w u = ouuDinoH01SqRisk ν_m ν_z u u_w := by
  simp_rw [ouuDinoH01SqRisk_apply, norm_sub_rev, hilbertSchmidtNorm_sub_comm]

/-- Additive decomposition of `ouuDinoH01SqRisk` into `bochnerL2SqRisk` plus the integrated squared
Hilbert--Schmidt control Jacobian error. -/
theorem ouuDinoH01SqRisk_eq_bochnerL2SqRisk_add
    (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U)
    (h_state : Integrable (fun p : M × Z ↦ ‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2) (ν_m.prod ν_z))
    (h_jac : Integrable (fun p : M × Z ↦
      (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) (ν_m.prod ν_z)) :
    ouuDinoH01SqRisk ν_m ν_z u_w u =
      bochnerL2SqRisk (ν_m.prod ν_z) (Function.uncurry u_w) (Function.uncurry u) +
        ∫ p, (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2
          ∂(ν_m.prod ν_z) :=
  integral_add h_state h_jac

/-- Dominance of `ouuDinoH01SqRisk` over the parametric Bochner $L^2(\nu_m \otimes \nu_z)$ risk
whenever the state and control-Jacobian error summands are integrable. -/
theorem bochnerL2SqRisk_le_ouuDinoH01SqRisk
    (ν_m : Measure M) (ν_z : Measure Z) (u_w u : M → Z → U)
    (h_state : Integrable (fun p : M × Z ↦ ‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2) (ν_m.prod ν_z))
    (h_jac : Integrable (fun p : M × Z ↦
      (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) (ν_m.prod ν_z)) :
    bochnerL2SqRisk (ν_m.prod ν_z) (Function.uncurry u_w) (Function.uncurry u) ≤
      ouuDinoH01SqRisk ν_m ν_z u_w u := by
  rw [ouuDinoH01SqRisk_eq_bochnerL2SqRisk_add ν_m ν_z u_w u h_state h_jac]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end OuuDinoH01

/-- Integrated $L^2(\nu_m \otimes \nu_z)$ squared performance-gradient error bound controlled by
`ouuDinoH01SqRisk` when the true control Jacobian norm and surrogate performance sensitivity are
essentially bounded by `C_u` and `C_Q`. -/
theorem integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk
    {M Z U ι : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (ν_m : Measure M) (ν_z : Measure Z) {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {C_u C_Q : ℝ}
    (hu : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (u p.1) p.2)
    (hu_w : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (u_w p.1) p.2)
    (b : HilbertBasis ι ℝ Z)
    (hHS : ∀ᵐ p ∂(ν_m.prod ν_z),
      (fderiv ℝ (u p.1) p.2 - fderiv ℝ (u_w p.1) p.2).hilbertSchmidtEnergy b ≠ ∞)
    (hC_u : ∀ᵐ p ∂(ν_m.prod ν_z), ‖fderiv ℝ (u p.1) p.2‖ ≤ C_u)
    (hC_Q : ∀ᵐ p ∂(ν_m.prod ν_z), ‖fderiv ℝ Q (u_w p.1 p.2)‖ ≤ C_Q)
    (h_meas : AEStronglyMeasurable (fun p : M × Z ↦
      fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 - fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2)
      (ν_m.prod ν_z))
    (h_int : Integrable (fun p : M × Z ↦ ‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
      (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) (ν_m.prod ν_z)) :
    (∫ p, ‖fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 -
        fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2‖ ^ 2 ∂(ν_m.prod ν_z)) ≤
      2 * max ((L_Q : ℝ) ^ 2 * C_u ^ 2) (C_Q ^ 2) * ouuDinoH01SqRisk ν_m ν_z u_w u := by
  let g : M × Z → ℝ := fun p ↦
    ‖fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 - fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2‖ ^ 2
  let M_c : ℝ := max ((L_Q : ℝ) ^ 2 * C_u ^ 2) (C_Q ^ 2)
  have hae : g ≤ᵐ[ν_m.prod ν_z] fun p ↦ 2 * M_c * (‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
      (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) := by
    filter_upwards [hu, hu_w, hHS, hC_u, hC_Q] with p hup huwp hHSp hCup hCQp
    have hpt := norm_fderiv_comp_sub_le_hilbertSchmidt hQ_diff hQ_lip hup huwp b hHSp
    rw [norm_sub_rev (u p.1 p.2), hilbertSchmidtNorm_sub_comm] at hpt
    have hlin : ‖fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 -
          fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2‖ ≤
        (L_Q : ℝ) * C_u * ‖u_w p.1 p.2 - u p.1 p.2‖ +
          C_Q * (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm :=
      hpt.trans (add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCup (NNReal.coe_nonneg L_Q)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hCQp (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have htwo : ((L_Q : ℝ) * C_u * ‖u_w p.1 p.2 - u p.1 p.2‖ +
        C_Q * (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm) ^ 2 ≤
        2 * ((L_Q : ℝ) ^ 2 * C_u ^ 2 * ‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
          C_Q ^ 2 *
            (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) := by
      nlinarith [sq_nonneg ((L_Q : ℝ) * C_u * ‖u_w p.1 p.2 - u p.1 p.2‖ -
        C_Q * (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm)]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left ((L_Q : ℝ) ^ 2 * C_u ^ 2) (C_Q ^ 2))
      (sq_nonneg ‖u_w p.1 p.2 - u p.1 p.2‖)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right ((L_Q : ℝ) ^ 2 * C_u ^ 2) (C_Q ^ 2))
      (sq_nonneg (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm)
    exact hsq.trans (htwo.trans (by dsimp [M_c]; linarith))
  have hg : Integrable g (ν_m.prod ν_z) :=
    (h_int.const_mul (2 * M_c)).mono' (h_meas.norm.pow 2)
      (hae.mono fun p hp ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact (integral_mono_ae hg (h_int.const_mul (2 * M_c)) hae).trans_eq
    (integral_const_mul (2 * M_c) _)

/-- Finite-dimensional specialization of `integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk`
requiring no Hilbert--Schmidt energy finiteness assumption when `[FiniteDimensional ℝ Z]`. -/
theorem integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk_of_finiteDimensional
    {M Z U : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (ν_m : Measure M) (ν_z : Measure Z) {Q : U → ℝ} {L_Q : ℝ≥0} (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q)) {u u_w : M → Z → U} {C_u C_Q : ℝ}
    (hu : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (u p.1) p.2)
    (hu_w : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (u_w p.1) p.2)
    (hC_u : ∀ᵐ p ∂(ν_m.prod ν_z), ‖fderiv ℝ (u p.1) p.2‖ ≤ C_u)
    (hC_Q : ∀ᵐ p ∂(ν_m.prod ν_z), ‖fderiv ℝ Q (u_w p.1 p.2)‖ ≤ C_Q)
    (h_meas : AEStronglyMeasurable (fun p : M × Z ↦
      fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 - fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2)
      (ν_m.prod ν_z))
    (h_int : Integrable (fun p : M × Z ↦ ‖u_w p.1 p.2 - u p.1 p.2‖ ^ 2 +
      (fderiv ℝ (u_w p.1) p.2 - fderiv ℝ (u p.1) p.2).hilbertSchmidtNorm ^ 2) (ν_m.prod ν_z)) :
    (∫ p, ‖fderiv ℝ (fun z' ↦ Q (u p.1 z')) p.2 -
        fderiv ℝ (fun z' ↦ Q (u_w p.1 z')) p.2‖ ^ 2 ∂(ν_m.prod ν_z)) ≤
      2 * max ((L_Q : ℝ) ^ 2 * C_u ^ 2) (C_Q ^ 2) * ouuDinoH01SqRisk ν_m ν_z u_w u :=
  let b := (stdOrthonormalBasis ℝ Z).toHilbertBasis
  integral_sq_norm_fderiv_comp_sub_le_ouuDinoH01SqRisk ν_m ν_z hQ_diff hQ_lip hu hu_w b
    (Filter.Eventually.of_forall fun _ ↦ hilbertSchmidtEnergy_ne_top_of_finiteDimensional _ b)
    hC_u hC_Q h_meas h_int

end Papers.arxiv_2305_20053
