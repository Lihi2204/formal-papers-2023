module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.AlmostPoissonBracket

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Jacobi Failure and Section 2 Nonholonomic Counterexamples

Explicit counterexamples for Section 2 of `heisenberg-motion.tex`:
failure of the Jacobi identity for the Heisenberg nonholonomic almost Poisson bracket on
$\mathcal{D}^* \cong \mathbb{R}^5$, and a smooth positive-definite Riemannian kinetic-energy
Lagrangian witnessing the omitted $\partial L / \partial \dot{q}^{m+j} = 0$ condition in the
unqualified generalized Euler--Lagrange and Hamiltonian statements.

## Main declarations

- **Jacobi failure** (`Papers.arxiv_2311_15746.Nonholonomic`):
  `jacobiator_nonholonomicOperatorField_heisenbergCartConstraint`,
  `not_satisfiesJacobiIdentity_heisenbergCartConstraint`,
  `not_isPoissonOperatorField_heisenbergCartConstraint`.
- **Riemannian counterexample** (`Papers.arxiv_2311_15746.Nonholonomic`):
  `riemannianKineticLagrangian`, `contDiff_riemannianKineticLagrangian`,
  `posDef_velHessianRestricted_riemannian`, `riemannianLegendreInv`,
  `contDiff_riemannianLegendreInv`, `momentumForm_distVelocity_riemannianLegendreInv`,
  `existsUnique_riemannianLegendre`, `riemannianCounterexampleCurve`,
  `isLagrangeDalembertSolvedOn_riemannianCounterexampleCurve`,
  `not_isGeneralizedEulerLagrangeOn_riemannianCounterexampleCurve`,
  `not_isRestrictedEulerLagrangeOn_riemannianCounterexampleCurve`,
  `not_isNonholonomicHamiltonOn_riemannianCounterexampleCurve`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`,
Section 2):
- Jacobi-identity remark on the nonholonomic bracket:
  `jacobiator_nonholonomicOperatorField_heisenbergCartConstraint`,
  `not_satisfiesJacobiIdentity_heisenbergCartConstraint`,
  `not_isPoissonOperatorField_heisenbergCartConstraint`.
- Section 2 counterexamples to unqualified Proposition 2.1 (Eq. (2.6)) and Proposition 2.2:
  `riemannianKineticLagrangian`, `riemannianCounterexampleCurve`,
  `isLagrangeDalembertSolvedOn_riemannianCounterexampleCurve`,
  `not_isGeneralizedEulerLagrangeOn_riemannianCounterexampleCurve`,
  `not_isRestrictedEulerLagrangeOn_riemannianCounterexampleCurve`,
  `not_isNonholonomicHamiltonOn_riemannianCounterexampleCurve`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 2),
Proposition 2.1 (Eq. (2.6)) and Proposition 2.2 (Eq. (2.8)) omit
$\partial L / \partial \dot{q}^{m+j} = 0$. `riemannianKineticLagrangian` with
`heisenbergCartConstraint` satisfies all assumptions of Section 2, while
`riemannianCounterexampleCurve` solves `IsLagrangeDalembertSolvedOn` (`λ = 0`) and fails
`IsGeneralizedEulerLagrangeOn`, `IsRestrictedEulerLagrangeOn`, and `IsNonholonomicHamiltonOn`.
-/

public section

namespace Papers.arxiv_2311_15746

open PaperLib

namespace Nonholonomic

open scoped Matrix

private lemma diffCoord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) x := differentiableAt_apply i x

private lemma diffDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private lemma hasDerivAt_coord_single {n : ℕ} (v : Fin n → ℝ) (r j : Fin n) : HasDerivAt
    (fun τ : ℝ ↦ (v + τ • (Pi.single r (1 : ℝ) : Fin n → ℝ)) j) (if j = r then 1 else 0) 0 := by
  rw [show (fun τ : ℝ ↦ (v + τ • (Pi.single r (1 : ℝ) : Fin n → ℝ)) j) = fun τ ↦
    v j + τ * (if j = r then 1 else 0) from funext fun _ ↦ by simp [Pi.single_apply, smul_eq_mul]]
  simpa using (hasDerivAt_const (0 : ℝ) (v j)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (if j = r then (1 : ℝ) else 0))

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ))) d 0) :
    Dynamics.partialDeriv i f x = d := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ); rw [Dynamics.partialDeriv_apply]
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
    (x + (0 : ℝ) • e)).comp_hasDerivAt 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)).unique hd

private lemma partialDeriv_quad3 (a b c d : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    Dynamics.partialDeriv r (fun u : Fin 3 → ℝ ↦
        (a * (u 0) ^ 2 + b * (u 1) ^ 2 + c * (u 2) ^ 2) / 2 + d) v =
      if r = 0 then a * v 0 else if r = 1 then b * v 1 else c * v 2 := by
  refine partialDeriv_eq_of_hasDerivAt ((((((diffCoord v 0).fun_pow 2).const_mul a).fun_add
    (((diffCoord v 1).fun_pow 2).const_mul b)).fun_add (((diffCoord v 2).fun_pow 2).const_mul
    c)).mul_const (2⁻¹ : ℝ) |>.fun_add (differentiableAt_const d)) ((((((hasDerivAt_coord_single
    v r 0).fun_pow 2).const_mul a).fun_add (((hasDerivAt_coord_single v r 1).fun_pow 2).const_mul
    b)).fun_add (((hasDerivAt_coord_single v r 2).fun_pow 2).const_mul c)).div_const (2 : ℝ)
    |>.fun_add (hasDerivAt_const (0 : ℝ) d) |>.congr_deriv ?_)
  fin_cases r <;> simp <;> ring

private lemma distVelocity_3_eval (f : (Fin (2 + 1) → ℝ) → Fin 1 → Fin 2 → ℝ)
    (q : Fin (2 + 1) → ℝ) (vD : Fin 2 → ℝ) : distVelocity f q vD 0 = vD 0 ∧
      distVelocity f q vD 1 = vD 1 ∧ distVelocity f q vD 2 = f q 0 0 * vD 0 + f q 0 1 * vD 1 :=
  ⟨distVelocity_castAdd f q vD 0, distVelocity_castAdd f q vD 1, by
    change distVelocity f q vD (Fin.natAdd 2 0) = _; rw [distVelocity_natAdd, Fin.sum_univ_two]⟩

/-! ### Failure of the Jacobi identity on $\mathbb{H}^1$ -/

section JacobiFailure

private lemma noncanonicalBracket_coord {n : ℕ} (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) (x : Fin n → ℝ) :
    Dynamics.noncanonicalBracket J (fun y ↦ y a) (fun y ↦ y b) x = J x a b := by
  rw [Dynamics.noncanonicalBracket_apply, Dynamics.grad_coord, Dynamics.grad_coord]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Evaluation of the Jacobiator of `nonholonomicOperatorField` for `heisenbergCartConstraint`
on `(z, p_X, p_Y)` equals `1` everywhere on $\mathbb{R}^5$. -/
theorem jacobiator_nonholonomicOperatorField_heisenbergCartConstraint (qp : Fin (2 + 1 + 2) → ℝ) :
    Dynamics.jacobiator (nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint)
      (fun w ↦ w 2) (fun w ↦ w 3) (fun w ↦ w 4) qp = 1 := by
  let f := HeisenbergKepler.heisenbergCartConstraint; let J := nonholonomicOperatorField f
  have hcmul : ∀ (a b : Fin 5) (c : ℝ), Dynamics.noncanonicalBracket J (fun w ↦ w a)
      (fun w ↦ c * w b) qp = c * J qp a b := fun a b c ↦ by
    rw [Dynamics.noncanonicalBracket_apply, Dynamics.grad_const_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, ← Dynamics.noncanonicalBracket_apply, noncanonicalBracket_coord]
  have h23 : Dynamics.noncanonicalBracket J (fun w ↦ w 2) (fun w ↦ w 3) = fun w ↦ -w 1 / 2 := by
    ext w; rw [noncanonicalBracket_coord]; dsimp only [J, f]
    change nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint w
      (Fin.castAdd 2 (Fin.natAdd 2 0)) (Fin.natAdd 3 0) = _
    rw [nonholonomicOperatorField_apply, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
    simp [HeisenbergKepler.heisenbergCartConstraint_zero, qPart_apply]
  have h34 : Dynamics.noncanonicalBracket J (fun w ↦ w 3) (fun w ↦ w 4) = fun _ ↦ 0 := by
    ext w; rw [noncanonicalBracket_coord]; dsimp only [J, f]
    change nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint w
      (Fin.natAdd 3 0) (Fin.natAdd 3 1) = 0
    rw [nonholonomicOperatorField_apply, Fin.addCases_right, Fin.addCases_right]
  have h42 : Dynamics.noncanonicalBracket J (fun w ↦ w 4) (fun w ↦ w 2) = fun w ↦ -w 0 / 2 := by
    ext w; rw [noncanonicalBracket_coord]; dsimp only [J, f]
    change nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint w
      (Fin.natAdd 3 1) (Fin.castAdd 2 (Fin.natAdd 2 0)) = _
    rw [nonholonomicOperatorField_apply, Fin.addCases_right, Fin.addCases_left, Fin.addCases_right]
    simp [HeisenbergKepler.heisenbergCartConstraint_one, qPart_apply]; ring
  have h1 : Dynamics.noncanonicalBracket J (fun w ↦ w 2) (fun _ ↦ (0 : ℝ)) qp = 0 := by
    rw [Dynamics.noncanonicalBracket_apply, Dynamics.grad_const, Matrix.mulVec_zero,
      dotProduct_zero]
  have h2 : Dynamics.noncanonicalBracket J (fun w ↦ w 3) (fun w ↦ -w 0 / 2) qp = 1 / 2 := by
    rw [show (fun w : Fin 5 → ℝ ↦ -w 0 / 2) = fun w ↦ (-(1 / 2 : ℝ)) * w 0 from funext fun _ ↦
      by ring, hcmul]; dsimp only [J, f]; change -(1 / 2 : ℝ) * nonholonomicOperatorField
      HeisenbergKepler.heisenbergCartConstraint qp (Fin.natAdd 3 0)
      (Fin.castAdd 2 (Fin.castAdd 1 0)) = _; rw [nonholonomicOperatorField_apply,
      Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]; norm_num
  have h3 : Dynamics.noncanonicalBracket J (fun w ↦ w 4) (fun w ↦ -w 1 / 2) qp = 1 / 2 := by
    rw [show (fun w : Fin 5 → ℝ ↦ -w 1 / 2) = fun w ↦ (-(1 / 2 : ℝ)) * w 1 from funext fun _ ↦
      by ring, hcmul]; dsimp only [J, f]; change -(1 / 2 : ℝ) * nonholonomicOperatorField
      HeisenbergKepler.heisenbergCartConstraint qp (Fin.natAdd 3 1)
      (Fin.castAdd 2 (Fin.castAdd 1 1)) = _; rw [nonholonomicOperatorField_apply,
      Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]; norm_num
  rw [Dynamics.jacobiator_apply, h34, h42, h23, h1, h2, h3]; norm_num

/-- The nonholonomic almost Poisson bracket on the Heisenberg cotangent space $\mathcal{D}^*$
violates the Jacobi identity. -/
theorem not_satisfiesJacobiIdentity_heisenbergCartConstraint :
    ¬ Dynamics.SatisfiesJacobiIdentity
        (nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint) := fun hJac ↦ by
  have hzero := hJac (fun w ↦ w 2) (fun w ↦ w 3) (fun w ↦ w 4)
    (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 2) (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 3)
    (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 4) 0
  rw [jacobiator_nonholonomicOperatorField_heisenbergCartConstraint] at hzero; norm_num at hzero

/-- `nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint` is not a Poisson
operator field. -/
theorem not_isPoissonOperatorField_heisenbergCartConstraint :
    ¬ Dynamics.IsPoissonOperatorField
        (nonholonomicOperatorField HeisenbergKepler.heisenbergCartConstraint) :=
  fun hP ↦ not_satisfiesJacobiIdentity_heisenbergCartConstraint hP.2

end JacobiFailure

/-! ### Section 2 Riemannian Counterexample to Unqualified Equations -/

section Section2Counterexamples

/-- Smooth positive-definite Riemannian kinetic energy Lagrangian on $\mathbb{R}^3$:
$L(q, v, t) = \frac{1}{2}((v^0)^2 + (v^1)^2 + (v^2)^2)$. -/
noncomputable def riemannianKineticLagrangian (_q v : Fin (2 + 1) → ℝ) (_t : ℝ) : ℝ :=
  ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2

theorem riemannianKineticLagrangian_def (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    riemannianKineticLagrangian q v t = ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 := by rfl

@[simp, grind =] theorem riemannianKineticLagrangian_apply (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    riemannianKineticLagrangian q v t = ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 := by rfl

/-- `riemannianKineticLagrangian` is `C^∞` in `(q, v, t)`. -/
theorem contDiff_riemannianKineticLagrangian : ContDiff ℝ ⊤
    (fun z : (Fin (2 + 1) → ℝ) × (Fin (2 + 1) → ℝ) × ℝ ↦
      riemannianKineticLagrangian z.1 z.2.1 z.2.2) := by
  have hv : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ ↦ z.2.1 i) :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)
  exact ((((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2)).div_const (2 : ℝ)

private lemma partialDeriv_restrictedLagrangian_riemannian (q : Fin (2 + 1) → ℝ) (t : ℝ) :
    Dynamics.partialDeriv 0 (fun u ↦ restrictedLagrangian riemannianKineticLagrangian
        HeisenbergKepler.heisenbergCartConstraint q u t) =
      (fun w ↦ (1 + (q 1) ^ 2 / 4) * w 0 - (q 0 * q 1 / 4) * w 1) ∧
    Dynamics.partialDeriv 1 (fun u ↦ restrictedLagrangian riemannianKineticLagrangian
        HeisenbergKepler.heisenbergCartConstraint q u t) =
      (fun w ↦ -(q 0 * q 1 / 4) * w 0 + (1 + (q 0) ^ 2 / 4) * w 1) := by
  have hres : ∀ w : Fin 2 → ℝ, restrictedLagrangian riemannianKineticLagrangian
        HeisenbergKepler.heisenbergCartConstraint q w t = ((1 + (q 1) ^ 2 / 4) * (w 0) ^ 2 -
      2 * (q 0 * q 1 / 4) * w 0 * w 1 + (1 + (q 0) ^ 2 / 4) * (w 1) ^ 2) / 2 := fun w ↦ by
    obtain ⟨d0, d1, d2⟩ := distVelocity_3_eval HeisenbergKepler.heisenbergCartConstraint q w
    rw [restrictedLagrangian_apply, riemannianKineticLagrangian_apply, d0, d1, d2,
      HeisenbergKepler.heisenbergCartConstraint_zero,
      HeisenbergKepler.heisenbergCartConstraint_one]; ring
  have hd : ∀ w : Fin 2 → ℝ, DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ restrictedLagrangian
      riemannianKineticLagrangian HeisenbergKepler.heisenbergCartConstraint q u t) w :=
    fun w ↦ by
      rw [show (fun u ↦ restrictedLagrangian riemannianKineticLagrangian
          HeisenbergKepler.heisenbergCartConstraint q u t) = fun u ↦ ((1 + (q 1) ^ 2 / 4) *
            (u 0) ^ 2 - 2 * (q 0 * q 1 / 4) * u 0 * u 1 + (1 + (q 0) ^ 2 / 4) * (u 1) ^ 2) / 2
        from funext hres]
      exact ((((diffCoord w 0).fun_pow 2).const_mul _).fun_sub (((diffCoord w 0).const_mul
        _).fun_mul (diffCoord w 1))).fun_add (((diffCoord w 1).fun_pow 2).const_mul _)
        |>.mul_const (2⁻¹ : ℝ)
  constructor <;> funext w <;> refine partialDeriv_eq_of_hasDerivAt (hd w) ?_ <;> simp_rw [hres]
  · exact (((((hasDerivAt_coord_single w 0 0).fun_pow 2).const_mul _).fun_sub (((
      hasDerivAt_coord_single w 0 0).const_mul _).fun_mul (hasDerivAt_coord_single w 0 1))).fun_add
      (((hasDerivAt_coord_single w 0 1).fun_pow 2).const_mul _)).div_const (2 : ℝ) |>.congr_deriv
      (by simp; ring)
  · exact (((((hasDerivAt_coord_single w 1 0).fun_pow 2).const_mul _).fun_sub (((
      hasDerivAt_coord_single w 1 0).const_mul _).fun_mul (hasDerivAt_coord_single w 1 1))).fun_add
      (((hasDerivAt_coord_single w 1 1).fun_pow 2).const_mul _)).div_const (2 : ℝ) |>.congr_deriv
      (by simp; ring)

/-- The velocity Hessian of `riemannianKineticLagrangian` restricted to the Heisenberg horizontal
distribution is everywhere positive definite. -/
theorem posDef_velHessianRestricted_riemannian (q : Fin (2 + 1) → ℝ) (vD : Fin 2 → ℝ) (t : ℝ) :
    (velHessianRestricted riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint q vD t).PosDef := by
  obtain ⟨hp0, hp1⟩ := partialDeriv_restrictedLagrangian_riemannian q t
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 + (q 1) ^ 2 / 4
    else if i = 1 ∧ j = 1 then 1 + (q 0) ^ 2 / 4 else -(q 0 * q 1 / 4)
  have hlin : ∀ (a b : ℝ) (i : Fin 2), Dynamics.partialDeriv i (fun w : Fin 2 → ℝ ↦
      a * w 0 + b * w 1) vD = if i = 0 then a else b := fun a b i ↦ by
    rw [Dynamics.partialDeriv_add i ((diffCoord vD 0).const_mul a) ((diffCoord vD 1).const_mul b),
      Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul]; fin_cases i
    · change a * Dynamics.partialDeriv 0 (fun w : Fin 2 → ℝ ↦ w 0) vD + b * Dynamics.partialDeriv 0
        (fun w : Fin 2 → ℝ ↦ w 1) vD = a; rw [Dynamics.partialDeriv_coord_self,
        Dynamics.partialDeriv_coord_of_ne (by decide)]; ring
    · change a * Dynamics.partialDeriv 1 (fun w : Fin 2 → ℝ ↦ w 0) vD + b * Dynamics.partialDeriv 1
        (fun w : Fin 2 → ℝ ↦ w 1) vD = b; rw [Dynamics.partialDeriv_coord_of_ne (by decide),
        Dynamics.partialDeriv_coord_self]; ring
  rw [show velHessianRestricted riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint q vD t = M from by
    ext i j; rw [velHessianRestricted_apply]; fin_cases j
    · change Dynamics.partialDeriv i (Dynamics.partialDeriv 0 (fun w ↦ restrictedLagrangian
        riemannianKineticLagrangian HeisenbergKepler.heisenbergCartConstraint q w t)) vD = M i 0
      rw [hp0]; simp_rw [sub_eq_add_neg, neg_mul_eq_neg_mul]
      rw [hlin (1 + (q 1) ^ 2 / 4) (-(q 0 * q 1 / 4)) i]; fin_cases i <;> simp [M]
    · change Dynamics.partialDeriv i (Dynamics.partialDeriv 1 (fun w ↦ restrictedLagrangian
        riemannianKineticLagrangian HeisenbergKepler.heisenbergCartConstraint q w t)) vD = M i 1
      rw [hp1, hlin (-(q 0 * q 1 / 4)) (1 + (q 0) ^ 2 / 4) i]; fin_cases i <;> simp [M]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]) fun w hw ↦ ?_
  have hsum : (w 0) ^ 2 + (w 1) ^ 2 > 0 := by
    by_contra hle; push Not at hle
    have h0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1)])
    have h1 : w 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0)])
    exact hw (by ext i; fin_cases i <;> [exact h0; exact h1])
  rw [show star w ⬝ᵥ (M.mulVec w) =
      (w 0) ^ 2 + (w 1) ^ 2 + (-q 1 / 2 * w 0 + q 0 / 2 * w 1) ^ 2 from by
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]; ring]
  linarith [sq_nonneg (-q 1 / 2 * w 0 + q 0 / 2 * w 1)]

/-- Explicit smooth inverse of the Legendre map $v_{\mathcal{D}} \mapsto (P\langle X_i \rangle)_i$
for `riemannianKineticLagrangian` under `heisenbergCartConstraint`. -/
noncomputable def riemannianLegendreInv (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (_t : ℝ) :
    Fin 2 → ℝ :=
  let d := 1 + ((q 0) ^ 2 + (q 1) ^ 2) / 4
  ![((1 + (q 0) ^ 2 / 4) * p 0 + (q 0 * q 1 / 4) * p 1) / d,
    ((q 0 * q 1 / 4) * p 0 + (1 + (q 1) ^ 2 / 4) * p 1) / d]

theorem riemannianLegendreInv_def (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    riemannianLegendreInv q p t = let d := 1 + ((q 0) ^ 2 + (q 1) ^ 2) / 4
      ![((1 + (q 0) ^ 2 / 4) * p 0 + (q 0 * q 1 / 4) * p 1) / d,
        ((q 0 * q 1 / 4) * p 0 + (1 + (q 1) ^ 2 / 4) * p 1) / d] := by rfl

@[simp, grind =] theorem riemannianLegendreInv_zero (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    riemannianLegendreInv q p t 0 = ((1 + (q 0) ^ 2 / 4) * p 0 + (q 0 * q 1 / 4) * p 1) /
      (1 + ((q 0) ^ 2 + (q 1) ^ 2) / 4) := by rfl

@[simp, grind =] theorem riemannianLegendreInv_one (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    riemannianLegendreInv q p t 1 = ((q 0 * q 1 / 4) * p 0 + (1 + (q 1) ^ 2 / 4) * p 1) /
      (1 + ((q 0) ^ 2 + (q 1) ^ 2) / 4) := by rfl

/-- `riemannianLegendreInv` is `C^∞` in `(q, p, t)`. -/
theorem contDiff_riemannianLegendreInv : ContDiff ℝ ⊤
    (fun z : (Fin (2 + 1) → ℝ) × (Fin 2 → ℝ) × ℝ ↦ riemannianLegendreInv z.1 z.2.1 z.2.2) := by
  have hq : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ z.1 i) :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst
  have hp : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ z.2.1 i) :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)
  have hd : ContDiff ℝ ⊤ (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      1 + ((z.1 0) ^ 2 + (z.1 1) ^ 2) / 4) :=
    contDiff_const.add ((((hq 0).pow 2).add ((hq 1).pow 2)).div_const (4 : ℝ))
  have hne : ∀ z : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ,
      1 + ((z.1 0) ^ 2 + (z.1 1) ^ 2) / 4 ≠ 0 := fun _ ↦ by positivity
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
  · exact (((contDiff_const.add (((hq 0).pow 2).div_const (4 : ℝ))).mul (hp 0)).add
      ((((hq 0).mul (hq 1)).div_const (4 : ℝ)).mul (hp 1))).div hd hne
  · exact (((((hq 0).mul (hq 1)).div_const (4 : ℝ)).mul (hp 0)).add
      ((contDiff_const.add (((hq 1).pow 2).div_const (4 : ℝ))).mul (hp 1))).div hd hne

private lemma momentumForm_riemannian_eq_dotProduct (q v w : Fin (2 + 1) → ℝ) (t : ℝ) :
    momentumForm riemannianKineticLagrangian q v t w = dotProduct v w := by
  have hfn : (fun u : Fin 3 → ℝ ↦ riemannianKineticLagrangian q u t) =
      fun u ↦ (1 * (u 0) ^ 2 + 1 * (u 1) ^ 2 + 1 * (u 2) ^ 2) / 2 + 0 := funext fun u ↦ by
    rw [riemannianKineticLagrangian_apply]; ring
  rw [momentumForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hfn, partialDeriv_quad3]; fin_cases r <;> simp

/-- `riemannianLegendreInv` recovers the momenta $p_i = P\langle X_i \rangle$ everywhere. -/
theorem momentumForm_distVelocity_riemannianLegendreInv (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ)
    (t : ℝ) (i : Fin 2) : momentumForm riemannianKineticLagrangian q
      (distVelocity HeisenbergKepler.heisenbergCartConstraint q (riemannianLegendreInv q p t)) t
      (frameVector HeisenbergKepler.heisenbergCartConstraint i q) = p i := by
  rw [momentumForm_riemannian_eq_dotProduct, dotProduct, Fin.sum_univ_three]
  obtain ⟨d0, d1, d2⟩ := distVelocity_3_eval HeisenbergKepler.heisenbergCartConstraint q
    (riemannianLegendreInv q p t)
  obtain ⟨f0, f1, f2⟩ := HeisenbergKepler.frameVector_3_eval
    HeisenbergKepler.heisenbergCartConstraint i q
  rw [d0, d1, d2, f0, f1, f2]; have hd : 1 + ((q 0) ^ 2 + (q 1) ^ 2) / 4 ≠ 0 := by positivity
  fin_cases i <;> simp [HeisenbergKepler.heisenbergCartConstraint_zero,
    HeisenbergKepler.heisenbergCartConstraint_one] <;> field_simp [hd] <;> ring

/-- Uniqueness and existence of the Legendre velocity inversion for
`riemannianKineticLagrangian` under `heisenbergCartConstraint`. -/
theorem existsUnique_riemannianLegendre (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    ∃! vD : Fin 2 → ℝ, ∀ i : Fin 2, momentumForm riemannianKineticLagrangian q
        (distVelocity HeisenbergKepler.heisenbergCartConstraint q vD) t
        (frameVector HeisenbergKepler.heisenbergCartConstraint i q) = p i := by
  refine ⟨riemannianLegendreInv q p t, momentumForm_distVelocity_riemannianLegendreInv q p t, ?_⟩
  intro vD hvD
  refine momentumForm_frameVector_injective_of_posDef (fun _ ↦ ((((diffCoord _ 0).fun_pow 2).fun_add
    ((diffCoord _ 1).fun_pow 2)).fun_add ((diffCoord _ 2).fun_pow 2)).mul_const (2⁻¹ : ℝ))
    (by
      rw [show (fun w : Fin 2 → ℝ ↦ restrictedLagrangian riemannianKineticLagrangian
          HeisenbergKepler.heisenbergCartConstraint q w t) =
          (fun u : Fin 3 → ℝ ↦ ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) / 2) ∘
            distVelocity HeisenbergKepler.heisenbergCartConstraint q from funext fun w ↦ by
          rw [Function.comp_apply, restrictedLagrangian_apply, riemannianKineticLagrangian_apply]]
      exact (((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 2).add ((contDiff_apply ℝ
        (fun _ : Fin 3 ↦ ℝ) 1).pow 2)).add ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).pow
          2)).div_const (2 : ℝ)).comp (contDiff_pi.mpr fun _ ↦ by
        simp only [distVelocity_apply, Fin.sum_univ_two]
        exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul contDiff_const).add
          ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).mul contDiff_const)))
    (fun w ↦ posDef_velHessianRestricted_riemannian q w t) (funext fun i ↦ ?_)
  dsimp only; rw [hvD i, momentumForm_distVelocity_riemannianLegendreInv]

/-- Explicit horizontal trajectory $q(t) = (t, 1, -t/2)$ for the Riemannian nonholonomic
counterexample. -/
noncomputable def riemannianCounterexampleCurve (t : ℝ) : Fin (2 + 1) → ℝ := ![t, 1, -t / 2]

theorem riemannianCounterexampleCurve_def (t : ℝ) :
    riemannianCounterexampleCurve t = ![t, 1, -t / 2] := by rfl

@[simp, grind =] theorem riemannianCounterexampleCurve_zero (t : ℝ) :
    riemannianCounterexampleCurve t 0 = t := by rfl

@[simp, grind =] theorem riemannianCounterexampleCurve_one (t : ℝ) :
    riemannianCounterexampleCurve t 1 = 1 := by rfl

@[simp, grind =] theorem riemannianCounterexampleCurve_two (t : ℝ) :
    riemannianCounterexampleCurve t 2 = -t / 2 := by rfl

private lemma hasDerivAt_riemannianCounterexampleCurve (t : ℝ) :
    HasDerivAt riemannianCounterexampleCurve ![1, 0, -1 / 2] t := by
  rw [hasDerivAt_pi]; intro r; fin_cases r <;>
    [exact (hasDerivAt_id t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl);
      simpa [riemannianCounterexampleCurve_one] using hasDerivAt_const t (1 : ℝ);
      simpa [riemannianCounterexampleCurve_two, neg_div] using (hasDerivAt_id t).neg.div_const 2]

private lemma deriv_riemannianCounterexampleCurve (t : ℝ) :
    deriv riemannianCounterexampleCurve t = ![1, 0, -1 / 2] :=
  (hasDerivAt_riemannianCounterexampleCurve t).deriv

/-- `riemannianCounterexampleCurve` solves the Lagrange--d'Alembert equations for
`riemannianKineticLagrangian` under `heisenbergCartConstraint` with zero multiplier `λ = 0`. -/
theorem isLagrangeDalembertSolvedOn_riemannianCounterexampleCurve :
    IsLagrangeDalembertSolvedOn riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint (fun _ _ ↦ 0)
      riemannianCounterexampleCurve Set.univ := by
  rw [isLagrangeDalembertSolvedOn_iff]; intro t _
  have hcp : ∀ r : Fin 3, (fun τ ↦ Dynamics.partialDeriv r (fun u ↦ riemannianKineticLagrangian
      (riemannianCounterexampleCurve τ) u τ) (deriv riemannianCounterexampleCurve τ)) =
      fun _ ↦ (![1, 0, -1 / 2] : Fin 3 → ℝ) r := fun r ↦ funext fun τ ↦ by
    rw [← momentumForm_single, momentumForm_riemannian_eq_dotProduct,
      deriv_riemannianCounterexampleCurve]; simp [dotProduct, Pi.single_apply]
  have hcx : ∀ r : Fin 3, Dynamics.partialDeriv r (fun x ↦ riemannianKineticLagrangian x
      (deriv riemannianCounterexampleCurve t) t) (riemannianCounterexampleCurve t) = 0 :=
    fun r ↦ by
      rw [show (fun x ↦ riemannianKineticLagrangian x (deriv riemannianCounterexampleCurve t) t) =
        fun _ ↦ riemannianKineticLagrangian 0 (deriv riemannianCounterexampleCurve t) t from rfl,
        Dynamics.partialDeriv_const]
  refine ⟨(hasDerivAt_riemannianCounterexampleCurve t).differentiableAt,
    (isConstrainedVelocity_iff _ _ _).mpr fun j ↦ by
      fin_cases j; simp [deriv_riemannianCounterexampleCurve, Fin.sum_univ_two,
        HeisenbergKepler.heisenbergCartConstraint_zero,
        HeisenbergKepler.heisenbergCartConstraint_one],
    fun i ↦ by rw [hcp, hcx]; simp [hasDerivAt_const], fun j ↦ by
    rw [hcp, hcx, add_zero]; exact hasDerivAt_const t _⟩

private lemma not_hasDerivAt_momentumForm_one_of_eq {rhs : ℝ} (hne : rhs ≠ -1 / 4)
    (h : HasDerivAt (fun τ ↦ momentumForm riemannianKineticLagrangian
      (riemannianCounterexampleCurve τ) (deriv riemannianCounterexampleCurve τ) τ
      (frameVector HeisenbergKepler.heisenbergCartConstraint 1
        (riemannianCounterexampleCurve τ))) rhs 0) : False := by
  rw [show (fun τ ↦ momentumForm riemannianKineticLagrangian (riemannianCounterexampleCurve τ)
      (deriv riemannianCounterexampleCurve τ) τ (frameVector
        HeisenbergKepler.heisenbergCartConstraint 1 (riemannianCounterexampleCurve τ))) =
      fun τ ↦ -(1 / 4 : ℝ) * τ from funext fun τ ↦ by
    rw [momentumForm_riemannian_eq_dotProduct, dotProduct, Fin.sum_univ_three,
      deriv_riemannianCounterexampleCurve]
    obtain ⟨f0, f1, f2⟩ := HeisenbergKepler.frameVector_3_eval
      HeisenbergKepler.heisenbergCartConstraint 1 (riemannianCounterexampleCurve τ)
    rw [f0, f1, f2, HeisenbergKepler.heisenbergCartConstraint_one,
      riemannianCounterexampleCurve_zero]; norm_num; ring] at h
  exact hne (by linarith [(by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 4 : ℝ)) :
    HasDerivAt (fun τ : ℝ ↦ -(1 / 4 : ℝ) * τ) (-(1 / 4 : ℝ)) 0).unique h])

/-- Counterexample to the unqualified generalized Euler--Lagrange proposition:
`riemannianCounterexampleCurve` satisfies `IsLagrangeDalembertSolvedOn` yet fails
`IsGeneralizedEulerLagrangeOn` because $\frac{d}{dt} P\langle X_1 \rangle = -1/4 \neq 0 = X_1 L$. -/
theorem not_isGeneralizedEulerLagrangeOn_riemannianCounterexampleCurve :
    ¬ IsGeneralizedEulerLagrangeOn riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint riemannianCounterexampleCurve Set.univ := by
  intro hEL; rw [isGeneralizedEulerLagrangeOn_iff] at hEL
  have h1 := (hEL 0 (Set.mem_univ 0)).2.2 1
  rw [show frameDeriv HeisenbergKepler.heisenbergCartConstraint
      (fun x ↦ riemannianKineticLagrangian x (deriv riemannianCounterexampleCurve 0) 0)
      (riemannianCounterexampleCurve 0) 1 = 0 from by
    rw [show (fun x ↦ riemannianKineticLagrangian x (deriv riemannianCounterexampleCurve 0) 0) =
      fun _ ↦ riemannianKineticLagrangian 0 (deriv riemannianCounterexampleCurve 0) 0 from rfl,
      frameDeriv_apply, fderiv_const_apply, zero_apply]] at h1
  exact not_hasDerivAt_momentumForm_one_of_eq (by norm_num) h1

/-- Counterexample to the unqualified restricted Euler--Lagrange reading:
`riemannianCounterexampleCurve` satisfies `IsLagrangeDalembertSolvedOn` yet fails
`IsRestrictedEulerLagrangeOn` because
$\frac{d}{dt} P\langle X_1 \rangle = -1/4 \neq 1/4 = X_1 (L|_{\mathcal{D}})$. -/
theorem not_isRestrictedEulerLagrangeOn_riemannianCounterexampleCurve :
    ¬ IsRestrictedEulerLagrangeOn riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint riemannianCounterexampleCurve Set.univ := by
  intro hREL; rw [isRestrictedEulerLagrangeOn_iff] at hREL
  have h1 := (hREL 0 (Set.mem_univ 0)).2.2 1
  rw [show frameDeriv HeisenbergKepler.heisenbergCartConstraint (fun x ↦ restrictedLagrangian
      riemannianKineticLagrangian HeisenbergKepler.heisenbergCartConstraint x
      (fun r ↦ deriv riemannianCounterexampleCurve 0 (Fin.castAdd 1 r)) 0)
      (riemannianCounterexampleCurve 0) 1 = 1 / 4 from by
    rw [show (fun x : Fin 3 → ℝ ↦ restrictedLagrangian riemannianKineticLagrangian
          HeisenbergKepler.heisenbergCartConstraint x (fun r ↦ deriv riemannianCounterexampleCurve
            0 (Fin.castAdd 1 r)) 0) = fun x ↦ (1 / 2 : ℝ) + (x 1) ^ 2 / 8 from funext fun x ↦ by
      obtain ⟨d0, d1, d2⟩ := distVelocity_3_eval HeisenbergKepler.heisenbergCartConstraint x
        (fun r ↦ deriv riemannianCounterexampleCurve 0 (Fin.castAdd 1 r))
      rw [restrictedLagrangian_apply, riemannianKineticLagrangian_apply, d0, d1, d2,
        deriv_riemannianCounterexampleCurve, HeisenbergKepler.heisenbergCartConstraint_zero]
      norm_num; ring, frameDeriv_eq_partialDeriv_add_sum, Fin.sum_univ_one]
    have hd : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) + (x 1) ^ 2 / 8)
        (riemannianCounterexampleCurve 0) := (differentiableAt_const _).fun_add
      (((diffCoord (riemannianCounterexampleCurve 0) 1).fun_pow 2).mul_const (8⁻¹ : ℝ))
    have h1x : Dynamics.partialDeriv (Fin.castAdd 1 (1 : Fin 2)) (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) + (x 1) ^ 2 / 8) (riemannianCounterexampleCurve 0) = 1 / 4 :=
      partialDeriv_eq_of_hasDerivAt hd (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
        (((hasDerivAt_coord_single (riemannianCounterexampleCurve 0) 1 1).fun_pow 2).div_const
          (8 : ℝ))).congr_deriv (by simp [riemannianCounterexampleCurve_one]; norm_num))
    have h2x : Dynamics.partialDeriv (Fin.natAdd 2 (0 : Fin 1)) (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) + (x 1) ^ 2 / 8) (riemannianCounterexampleCurve 0) = 0 :=
      partialDeriv_eq_of_hasDerivAt hd (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
        (((hasDerivAt_coord_single (riemannianCounterexampleCurve 0) 2 1).fun_pow 2).div_const
          (8 : ℝ))).congr_deriv (by simp))
    rw [h1x, h2x]; simp] at h1
  exact not_hasDerivAt_momentumForm_one_of_eq (by norm_num) h1

/-- Counterexample to the unqualified generalized Hamiltonian proposition
Proposition 2.2: with $p_i = P\langle X_i \rangle$, `(q, p)` fails
`IsNonholonomicHamiltonOn` for the Legendre Hamiltonian because
$\dot{p}_1(0) = -1/4 \neq 1/4 = -X_1 H(q(0), p(0))$. -/
theorem not_isNonholonomicHamiltonOn_riemannianCounterexampleCurve :
    ¬ IsNonholonomicHamiltonOn HeisenbergKepler.heisenbergCartConstraint
      (legendreHamiltonian riemannianKineticLagrangian
        HeisenbergKepler.heisenbergCartConstraint riemannianLegendreInv)
      riemannianCounterexampleCurve (fun t i ↦ momentumForm riemannianKineticLagrangian
        (riemannianCounterexampleCurve t) (deriv riemannianCounterexampleCurve t) t
        (frameVector HeisenbergKepler.heisenbergCartConstraint i
          (riemannianCounterexampleCurve t))) Set.univ := by
  intro hHam; rw [isNonholonomicHamiltonOn_iff] at hHam
  let p : ℝ → Fin 2 → ℝ := fun t i ↦ momentumForm riemannianKineticLagrangian
    (riemannianCounterexampleCurve t) (deriv riemannianCounterexampleCurve t) t
    (frameVector HeisenbergKepler.heisenbergCartConstraint i (riemannianCounterexampleCurve t))
  have hp1 := (hHam 0 (Set.mem_univ 0)).2.1 1
  have hp0 : p 0 = ![5 / 4, 0] := funext fun i ↦ by
    dsimp [p]; rw [momentumForm_riemannian_eq_dotProduct, dotProduct, Fin.sum_univ_three,
      deriv_riemannianCounterexampleCurve]
    obtain ⟨f0, f1, f2⟩ := HeisenbergKepler.frameVector_3_eval
      HeisenbergKepler.heisenbergCartConstraint i (riemannianCounterexampleCurve 0)
    rw [f0, f1, f2]; fin_cases i <;> simp [HeisenbergKepler.heisenbergCartConstraint_zero,
      HeisenbergKepler.heisenbergCartConstraint_one, riemannianCounterexampleCurve_zero,
      riemannianCounterexampleCurve_one]; norm_num
  have hformula : (fun x : Fin 3 → ℝ ↦ legendreHamiltonian riemannianKineticLagrangian
      HeisenbergKepler.heisenbergCartConstraint riemannianLegendreInv x (p 0) 0) =
      fun x ↦ (25 / 32 : ℝ) * (1 + (x 0) ^ 2 / 4) / (1 + ((x 0) ^ 2 + (x 1) ^ 2) / 4) :=
    funext fun x ↦ by
      rw [hp0, legendreHamiltonian_apply]; obtain ⟨d0, d1, d2⟩ := distVelocity_3_eval
        HeisenbergKepler.heisenbergCartConstraint x (riemannianLegendreInv x ![5 / 4, 0] 0)
      rw [riemannianKineticLagrangian_apply, d0, d1, d2]; have hd : 1 + ((x 0) ^ 2 + (x 1) ^ 2) / 4
        ≠ 0 := by positivity
      simp only [dotProduct, Fin.sum_univ_two, riemannianLegendreInv_zero,
        riemannianLegendreInv_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        HeisenbergKepler.heisenbergCartConstraint_zero,
        HeisenbergKepler.heisenbergCartConstraint_one]; field_simp [hd]; ring
  have hval : frameDeriv HeisenbergKepler.heisenbergCartConstraint (fun x ↦ legendreHamiltonian
      riemannianKineticLagrangian HeisenbergKepler.heisenbergCartConstraint riemannianLegendreInv x
      (p 0) 0) (riemannianCounterexampleCurve 0) 1 = -1 / 4 := by
    rw [hformula, frameDeriv_apply, show frameVector HeisenbergKepler.heisenbergCartConstraint 1
        (riemannianCounterexampleCurve 0) = Pi.single (1 : Fin 3) (1 : ℝ) from by
      obtain ⟨f0, f1, f2⟩ := HeisenbergKepler.frameVector_3_eval
        HeisenbergKepler.heisenbergCartConstraint 1 (riemannianCounterexampleCurve 0)
      ext r; fin_cases r <;> dsimp only <;> [simpa using f0; simpa using f1;
        simpa [HeisenbergKepler.heisenbergCartConstraint_one,
          riemannianCounterexampleCurve_zero] using f2], ← Dynamics.partialDeriv_apply]
    refine partialDeriv_eq_of_hasDerivAt (diffDiv (((differentiableAt_const _).fun_add
      (((diffCoord _ 0).fun_pow 2).mul_const (4⁻¹ : ℝ))).const_mul _)
      ((differentiableAt_const _).fun_add ((((diffCoord _ 0).fun_pow 2).fun_add
        ((diffCoord _ 1).fun_pow 2)).mul_const (4⁻¹ : ℝ))) (by norm_num
        [riemannianCounterexampleCurve_zero, riemannianCounterexampleCurve_one])) ?_
    have hc0 : HasDerivAt (fun τ : ℝ ↦ (riemannianCounterexampleCurve 0 +
        τ • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) 0) 0 0 := by
      simpa [riemannianCounterexampleCurve_zero] using hasDerivAt_coord_single
        (riemannianCounterexampleCurve 0) 1 0
    have hc1 : HasDerivAt (fun τ : ℝ ↦ (riemannianCounterexampleCurve 0 +
        τ • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) 1) 1 0 := by
      simpa using hasDerivAt_coord_single (riemannianCounterexampleCurve 0) 1 1
    exact (HasDerivAt.fun_div ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hc0.fun_pow 2).div_const (4 : ℝ))).const_mul (25 / 32 : ℝ)))
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (((hc0.fun_pow 2).fun_add (hc1.fun_pow 2)).div_const (4 : ℝ))) (by norm_num
        [riemannianCounterexampleCurve_zero, riemannianCounterexampleCurve_one])).congr_deriv
      (by norm_num [riemannianCounterexampleCurve_zero, riemannianCounterexampleCurve_one])
  rw [hval] at hp1; exact not_hasDerivAt_momentumForm_one_of_eq (by norm_num) hp1

end Section2Counterexamples

end Nonholonomic

end Papers.arxiv_2311_15746
