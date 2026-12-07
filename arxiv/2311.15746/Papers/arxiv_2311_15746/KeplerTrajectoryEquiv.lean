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

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heisenberg Kepler Lagrangians and Three-Way Trajectory Equivalences

Instantiation of the nonholonomic Lagrangian and Hamiltonian framework on the Cartesian and
cylindrical Heisenberg Kepler systems (Section 3 of
`heisenberg-motion.tex`), establishing restricted velocity-Hessian
positive definiteness, Legendre Hamiltonian identifications, non-canonical Hamiltonian vector field
equalities, and full three-way trajectory equivalences between explicit ODE solutions,
`IsNonholonomicHamiltonAutoOn`, and Lagrange--d'Alembert curves.

## Main declarations

- **Cartesian Heisenberg Kepler** (`Papers.arxiv_2311_15746.HeisenbergKepler`):
  `cartKeplerLagrangian`, `cartLegendreInv`, `partialDeriv_natAdd_cartKeplerLagrangian`,
  `posDef_velHessianRestricted_cartKeplerLagrangian`,
  `momentumForm_distVelocity_cartKeplerLagrangian`, `legendreHamiltonian_cartKeplerLagrangian`,
  `noncanonicalHamiltonianVec_cartHamiltonian`,
  `hasDerivAt_cartKeplerField_iff_isNonholonomicHamiltonAutoOn`,
  `isNonholonomicHamiltonAutoOn_cartHamiltonian_iff_lagrangeDalembert`,
  `hasDerivAt_cartKeplerField_iff_lagrangeDalembert`, `cartKepler_trajectory_equiv`.
- **Cylindrical Heisenberg Kepler** (`Papers.arxiv_2311_15746.HeisenbergKepler`):
  `cylKeplerLagrangian`, `cylLegendreInv`, `partialDeriv_natAdd_cylKeplerLagrangian`,
  `posDef_velHessianRestricted_cylKeplerLagrangian`,
  `momentumForm_distVelocity_cylKeplerLagrangian`, `legendreHamiltonian_cylKeplerLagrangian`,
  `noncanonicalHamiltonianVec_cylHamiltonian`,
  `hasDerivAt_cylKeplerField_iff_isNonholonomicHamiltonAutoOn`,
  `isNonholonomicHamiltonAutoOn_cylHamiltonian_iff_lagrangeDalembert`,
  `hasDerivAt_cylKeplerField_iff_lagrangeDalembert`, `cylKepler_trajectory_equiv`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`,
Section 3):
- Cartesian Kepler formulation: `cartKeplerLagrangian`, `cartLegendreInv`,
  `posDef_velHessianRestricted_cartKeplerLagrangian`, `legendreHamiltonian_cartKeplerLagrangian`,
  `noncanonicalHamiltonianVec_cartHamiltonian`, `cartKepler_trajectory_equiv`.
- Cylindrical Kepler formulation: `cylKeplerLagrangian`, `cylLegendreInv`,
  `posDef_velHessianRestricted_cylKeplerLagrangian`, `legendreHamiltonian_cylKeplerLagrangian`,
  `noncanonicalHamiltonianVec_cylHamiltonian`, `cylKepler_trajectory_equiv`.

## Formalization Notes

None (both `cartKeplerLagrangian` and `cylKeplerLagrangian` satisfy
$\partial L / \partial \dot{q}^2 = 0$, verified in `partialDeriv_natAdd_cartKeplerLagrangian` and
`partialDeriv_natAdd_cylKeplerLagrangian`).
-/

public section

namespace Papers.arxiv_2311_15746

namespace HeisenbergKepler

open PaperLib Nonholonomic
open scoped Topology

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

private lemma partialDeriv_quad2 (a b d : ℝ) (w : Fin 2 → ℝ) (j : Fin 2) :
    Dynamics.partialDeriv j (fun u : Fin 2 → ℝ ↦ (a * (u 0) ^ 2 + b * (u 1) ^ 2) / 2 + d) w =
      if j = 0 then a * w 0 else b * w 1 := by
  refine partialDeriv_eq_of_hasDerivAt (((((diffCoord w 0).fun_pow 2).const_mul a).fun_add
    (((diffCoord w 1).fun_pow 2).const_mul b)).mul_const (2⁻¹ : ℝ) |>.fun_add
    (differentiableAt_const d)) (((((hasDerivAt_coord_single w j 0).fun_pow 2).const_mul
    a).fun_add (((hasDerivAt_coord_single w j 1).fun_pow 2).const_mul b)).div_const (2 : ℝ)
    |>.fun_add (hasDerivAt_const (0 : ℝ) d) |>.congr_deriv ?_)
  fin_cases j <;> simp <;> ring

private lemma distVelocity_3_eval (f : (Fin (2 + 1) → ℝ) → Fin 1 → Fin 2 → ℝ)
    (q : Fin (2 + 1) → ℝ) (vD : Fin 2 → ℝ) : distVelocity f q vD 0 = vD 0 ∧
      distVelocity f q vD 1 = vD 1 ∧ distVelocity f q vD 2 = f q 0 0 * vD 0 + f q 0 1 * vD 1 :=
  ⟨distVelocity_castAdd f q vD 0, distVelocity_castAdd f q vD 1, by
    change distVelocity f q vD (Fin.natAdd 2 0) = _; rw [distVelocity_natAdd, Fin.sum_univ_two]⟩

private lemma diffProd1 (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) :
    DifferentiableAt ℝ (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w.1 i) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).differentiableAt

private lemma diffProd2 (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) :
    DifferentiableAt ℝ (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w.2 i) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).differentiableAt

private lemma joinQP_3_2_eval (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) :
    joinQP q p 0 = q 0 ∧ joinQP q p 1 = q 1 ∧ joinQP q p 2 = q 2 ∧
      joinQP q p 3 = p 0 ∧ joinQP q p 4 = p 1 :=
  ⟨by change joinQP q p (Fin.castAdd 2 0) = q 0; rw [joinQP_apply, Fin.addCases_left],
   by change joinQP q p (Fin.castAdd 2 1) = q 1; rw [joinQP_apply, Fin.addCases_left],
   by change joinQP q p (Fin.castAdd 2 2) = q 2; rw [joinQP_apply, Fin.addCases_left],
   by change joinQP q p (Fin.natAdd (2 + 1) 0) = p 0; rw [joinQP_apply, Fin.addCases_right],
   by change joinQP q p (Fin.natAdd (2 + 1) 1) = p 1; rw [joinQP_apply, Fin.addCases_right]⟩

private lemma noncanonicalHamiltonianVec_5_eval
    (f : (Fin (2 + 1) → ℝ) → Fin 1 → Fin 2 → ℝ) (H : (Fin 5 → ℝ) → ℝ) (qp : Fin 5 → ℝ) :
    Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp 0 =
        Dynamics.partialDeriv 3 H qp ∧
      Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp 1 =
        Dynamics.partialDeriv 4 H qp ∧
      Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp 2 =
        f (qPart (m := 2) (k := 1) qp) 0 0 * Dynamics.partialDeriv 3 H qp +
          f (qPart (m := 2) (k := 1) qp) 0 1 * Dynamics.partialDeriv 4 H qp ∧
      Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp 3 =
        -(Dynamics.partialDeriv 0 H qp +
          f (qPart (m := 2) (k := 1) qp) 0 0 * Dynamics.partialDeriv 2 H qp) ∧
      Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp 4 =
        -(Dynamics.partialDeriv 1 H qp +
          f (qPart (m := 2) (k := 1) qp) 0 1 * Dynamics.partialDeriv 2 H qp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp
      (Fin.castAdd 2 (Fin.castAdd 1 0)) = _; rw [Dynamics.noncanonicalHamiltonianVec_apply,
      mulVec_nonholonomicOperatorField_castAdd_castAdd, Dynamics.grad_apply]; rfl
  · change Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp
      (Fin.castAdd 2 (Fin.castAdd 1 1)) = _; rw [Dynamics.noncanonicalHamiltonianVec_apply,
      mulVec_nonholonomicOperatorField_castAdd_castAdd, Dynamics.grad_apply]; rfl
  · change Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp
      (Fin.castAdd 2 (Fin.natAdd 2 0)) = _; rw [Dynamics.noncanonicalHamiltonianVec_apply,
      mulVec_nonholonomicOperatorField_castAdd_natAdd, Fin.sum_univ_two]; simp [Dynamics.grad_apply]
  · change Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp
      (Fin.natAdd (2 + 1) 0) = _; rw [Dynamics.noncanonicalHamiltonianVec_apply,
      mulVec_nonholonomicOperatorField_natAdd, Fin.sum_univ_one]; simp [Dynamics.grad_apply]
  · change Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H qp
      (Fin.natAdd (2 + 1) 1) = _; rw [Dynamics.noncanonicalHamiltonianVec_apply,
      mulVec_nonholonomicOperatorField_natAdd, Fin.sum_univ_one]; simp [Dynamics.grad_apply]

/-! ### Cartesian Heisenberg Kepler System -/

section CartesianKepler

/-- Cartesian Heisenberg Kepler Lagrangian
$L(q, \dot{q}, t) = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) - U(x, y, z)$. -/
noncomputable def cartKeplerLagrangian (k : ℝ) (q v : Fin (2 + 1) → ℝ) (_t : ℝ) : ℝ :=
  ((v 0) ^ 2 + (v 1) ^ 2) / 2 - keplerPotential k (q 0, q 1, q 2)

theorem cartKeplerLagrangian_def (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    cartKeplerLagrangian k q v t =
      ((v 0) ^ 2 + (v 1) ^ 2) / 2 - keplerPotential k (q 0, q 1, q 2) := by rfl

@[simp, grind =] theorem cartKeplerLagrangian_apply (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    cartKeplerLagrangian k q v t =
      ((v 0) ^ 2 + (v 1) ^ 2) / 2 - keplerPotential k (q 0, q 1, q 2) := by rfl

/-- Cartesian Legendre velocity inversion $(q, p, t) \mapsto p$ for `cartKeplerLagrangian`. -/
def cartLegendreInv (_q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (_t : ℝ) : Fin 2 → ℝ := p

theorem cartLegendreInv_def (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    cartLegendreInv q p t = p := by rfl

@[simp, grind =] theorem cartLegendreInv_apply (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    cartLegendreInv q p t = p := by rfl

private lemma partialDeriv_cartKeplerLagrangian_vel (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ)
    (r : Fin 3) : Dynamics.partialDeriv r (fun u ↦ cartKeplerLagrangian k q u t) v =
      if r = 0 then v 0 else if r = 1 then v 1 else 0 := by
  rw [show (fun u : Fin 3 → ℝ ↦ cartKeplerLagrangian k q u t) = fun u ↦ (1 * (u 0) ^ 2 + 1 *
    (u 1) ^ 2 + 0 * (u 2) ^ 2) / 2 + (-keplerPotential k (q 0, q 1, q 2)) from funext fun u ↦ by
    rw [cartKeplerLagrangian_apply]; ring, partialDeriv_quad3]; fin_cases r <;> simp

/-- Dependent-velocity independence of `cartKeplerLagrangian`:
$\partial L / \partial \dot{q}^{2} = 0$. -/
theorem partialDeriv_natAdd_cartKeplerLagrangian (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ)
    (j : Fin 1) : Dynamics.partialDeriv (Fin.natAdd 2 j)
      (fun u ↦ cartKeplerLagrangian k q u t) v = 0 := by
  fin_cases j; rw [partialDeriv_cartKeplerLagrangian_vel]; simp

/-- Positive definiteness of the restricted velocity Hessian of `cartKeplerLagrangian` on
$\mathcal{D}$. -/
theorem posDef_velHessianRestricted_cartKeplerLagrangian (k : ℝ) (q : Fin (2 + 1) → ℝ)
    (vD : Fin 2 → ℝ) (t : ℝ) :
    (velHessianRestricted (cartKeplerLagrangian k) heisenbergCartConstraint q vD t).PosDef := by
  have hres : (fun w : Fin 2 → ℝ ↦ restrictedLagrangian (cartKeplerLagrangian k)
        heisenbergCartConstraint q w t) = fun w ↦ (1 * (w 0) ^ 2 + 1 * (w 1) ^ 2) / 2 +
        (-keplerPotential k (q 0, q 1, q 2)) := funext fun w ↦ by
    obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCartConstraint q w
    rw [restrictedLagrangian_apply, cartKeplerLagrangian_apply, d0, d1]; ring
  rw [show velHessianRestricted (cartKeplerLagrangian k) heisenbergCartConstraint q vD t = 1 from by
    ext i j; rw [velHessianRestricted_apply, show Dynamics.partialDeriv j (fun w ↦
      restrictedLagrangian (cartKeplerLagrangian k) heisenbergCartConstraint q w t) =
      fun w ↦ w j from funext fun w ↦ by rw [hres, partialDeriv_quad2]; fin_cases j <;> simp]
    by_cases hij : i = j
    · subst hij; rw [Dynamics.partialDeriv_coord_self]; simp
    · rw [Dynamics.partialDeriv_coord_of_ne hij]; simp [hij]]
  exact Matrix.PosDef.one

/-- Momentum evaluation $P\langle X_i \rangle = v_{\mathcal{D}}^i$ for `cartKeplerLagrangian`. -/
theorem momentumForm_distVelocity_cartKeplerLagrangian (k : ℝ) (q : Fin (2 + 1) → ℝ)
    (vD : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : momentumForm (cartKeplerLagrangian k) q
      (distVelocity heisenbergCartConstraint q vD) t (frameVector heisenbergCartConstraint i q) =
      vD i := by
  obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCartConstraint q vD
  rw [momentumForm_frameVector, Fin.sum_univ_one, partialDeriv_natAdd_cartKeplerLagrangian,
    mul_zero, add_zero, partialDeriv_cartKeplerLagrangian_vel, d0, d1]; fin_cases i <;> simp

/-- `legendreHamiltonian` for `cartKeplerLagrangian` coincides identically with
`cartHamiltonian k (joinQP q p)`. -/
theorem legendreHamiltonian_cartKeplerLagrangian (k : ℝ) (q : Fin (2 + 1) → ℝ)
    (p : Fin 2 → ℝ) (t : ℝ) : legendreHamiltonian (cartKeplerLagrangian k)
      heisenbergCartConstraint cartLegendreInv q p t = cartHamiltonian k (joinQP q p) := by
  obtain ⟨j0, j1, j2, j3, j4⟩ := joinQP_3_2_eval q p
  obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCartConstraint q p
  rw [legendreHamiltonian_apply, cartLegendreInv_apply, cartKeplerLagrangian_apply,
    cartHamiltonian_def, cartPos_apply, j0, j1, j2, j3, j4, d0, d1]
  simp only [dotProduct, Fin.sum_univ_two]; ring

private lemma differentiableAt_keplerPotential_of_ne_zero (k : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    DifferentiableAt ℝ (keplerPotential k) p := by
  have hden_pos : 0 < (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 := by
    by_contra hle; push Not at hle
    have hxy : p.1 ^ 2 + p.2.1 ^ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.2])
    exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1]))
      (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]))))
  rw [show keplerPotential k = fun q : ℝ × ℝ × ℝ ↦
    -k / √((q.1 ^ 2 + q.2.1 ^ 2) ^ 2 + 16 * q.2.2 ^ 2) from funext fun q ↦ keplerPotential_def k q]
  exact diffDiv (differentiableAt_const (-k)) (((((differentiableAt_fst.fun_pow 2).fun_add
    ((differentiableAt_fst.comp p differentiableAt_snd).fun_pow 2)).fun_pow 2).fun_add
    (((differentiableAt_snd.comp p differentiableAt_snd).fun_pow 2).const_mul 16)).sqrt
    hden_pos.ne') (Real.sqrt_ne_zero'.mpr hden_pos)

private lemma differentiableAt_cartHamiltonian' (k : ℝ) {qp : Fin 5 → ℝ} (hqp : cartPos qp ≠ 0) :
    DifferentiableAt ℝ (cartHamiltonian k) qp := by
  rw [show cartHamiltonian k = fun w : Fin 5 → ℝ ↦ ((w 3) ^ 2 + (w 4) ^ 2) / 2 +
    keplerPotential k (cartPos w) from funext fun w ↦ cartHamiltonian_def k w]
  have hcp_diff : DifferentiableAt ℝ cartPos qp := by
    rw [show cartPos = fun w : Fin 5 → ℝ ↦ (w 0, w 1, w 2) from funext fun w ↦ cartPos_apply w]
    exact (diffCoord qp 0).prodMk ((diffCoord qp 1).prodMk (diffCoord qp 2))
  exact ((((diffCoord qp 3).fun_pow 2).fun_add ((diffCoord qp 4).fun_pow 2)).mul_const
    (2⁻¹ : ℝ)).fun_add ((differentiableAt_keplerPotential_of_ne_zero k hqp).comp qp hcp_diff)

/-- Away from the origin `cartPos qp = 0`, the non-canonical Hamiltonian vector field of
`cartHamiltonian k` for `nonholonomicOperatorField heisenbergCartConstraint` equals
`cartKeplerField k`. -/
theorem noncanonicalHamiltonianVec_cartHamiltonian (k : ℝ) {qp : Fin 5 → ℝ}
    (hqp : cartPos qp ≠ 0) : Dynamics.noncanonicalHamiltonianVec
      (nonholonomicOperatorField heisenbergCartConstraint) (cartHamiltonian k) qp =
      cartKeplerField k qp := by
  have hdiff := differentiableAt_cartHamiltonian' k hqp
  obtain ⟨h0, h1, h2, h3, h4⟩ := cartKeplerField_eq_hamiltonian k hqp
  obtain ⟨v0, v1, v2, v3, v4⟩ :=
    noncanonicalHamiltonianVec_5_eval heisenbergCartConstraint (cartHamiltonian k) qp
  have hj : (fun x : Fin (2 + 1) → ℝ ↦
        cartHamiltonian k (joinQP (m := 2) (k := 1) x (pPart (m := 2) (k := 1) qp))) =
      fun x ↦ cartHamiltonian k ![x 0, x 1, x 2, qp 3, qp 4] := funext fun x ↦ by
    obtain ⟨j0, j1, j2, j3, j4⟩ := joinQP_3_2_eval x (pPart (m := 2) (k := 1) qp)
    exact congrArg (cartHamiltonian k) (by
      ext r; fin_cases r <;> dsimp
      · exact j0
      · exact j1
      · exact j2
      · simpa [pPart_apply] using j3
      · simpa [pPart_apply] using j4)
  have hcp : cartPos qp = (qPart (m := 2) (k := 1) qp 0,
      qPart (m := 2) (k := 1) qp 1, qPart (m := 2) (k := 1) qp 2) := by
    simp [cartPos_apply, qPart_apply]
  ext r; fin_cases r
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 0 = cartKeplerField k qp 0; rw [v0, h0]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 1 = cartKeplerField k qp 1; rw [v1, h1]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 2 = cartKeplerField k qp 2; rw [v2, h2]
    simp [qPart_apply, heisenbergCartConstraint_zero, heisenbergCartConstraint_one]; ring
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 3 = cartKeplerField k qp 3
    rw [v3, h3, hcp, ← frameDeriv_heisenbergCartConstraint_zero, ← hj,
      frameDeriv_comp_joinQP _ hdiff]
    simp [qPart_apply, heisenbergCartConstraint_zero]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 4 = cartKeplerField k qp 4
    rw [v4, h4, hcp, ← frameDeriv_heisenbergCartConstraint_one, ← hj,
      frameDeriv_comp_joinQP _ hdiff]
    simp [qPart_apply, heisenbergCartConstraint_one]

/-- Equivalence between solutions of `cartKeplerField k` and `IsNonholonomicHamiltonAutoOn` for
`cartHamiltonian k` away from the origin. -/
theorem hasDerivAt_cartKeplerField_iff_isNonholonomicHamiltonAutoOn
    {k : ℝ} {qp : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hpos : ∀ t ∈ s, cartPos (qp t) ≠ 0) :
    (∀ t ∈ s, HasDerivAt qp (cartKeplerField k (qp t)) t) ↔
      IsNonholonomicHamiltonAutoOn heisenbergCartConstraint (cartHamiltonian k) qp s := by
  rw [isNonholonomicHamiltonAutoOn_iff_hasDerivAt_noncanonicalHamiltonianVec
    (fun t ht ↦ differentiableAt_cartHamiltonian' k (hpos t ht))]
  exact forall₂_congr fun t ht ↦ by rw [noncanonicalHamiltonianVec_cartHamiltonian k (hpos t ht)]

/-- Equivalence between `IsNonholonomicHamiltonAutoOn` for `cartHamiltonian k` and
Lagrange--d'Alembert trajectories for `cartKeplerLagrangian k` on an open time set `s`. -/
theorem isNonholonomicHamiltonAutoOn_cartHamiltonian_iff_lagrangeDalembert
    {k : ℝ} {qp : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hpos : ∀ t ∈ s, cartPos (qp t) ≠ 0) :
    IsNonholonomicHamiltonAutoOn heisenbergCartConstraint (cartHamiltonian k) qp s ↔
      ((∃ lam, IsLagrangeDalembertSolvedOn (cartKeplerLagrangian k)
          heisenbergCartConstraint lam (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) s) ∧
        ∀ t ∈ s, ∀ i : Fin 2, pPart (m := 2) (k := 1) (qp t) i = momentumForm
          (cartKeplerLagrangian k) (qPart (m := 2) (k := 1) (qp t))
          (deriv (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) t) t
          (frameVector heisenbergCartConstraint i (qPart (m := 2) (k := 1) (qp t)))) := by
  rw [isNonholonomicHamiltonAutoOn_iff, show (fun q p _ ↦ cartHamiltonian k (joinQP q p)) =
      legendreHamiltonian (cartKeplerLagrangian k) heisenbergCartConstraint cartLegendreInv
    from funext fun q ↦ funext fun p ↦ funext fun t ↦
      (legendreHamiltonian_cartKeplerLagrangian k q p t).symm]
  have hf_diff : ∀ t ∈ s, ∀ (j : Fin 1) (r : Fin 2), DifferentiableAt ℝ
      (fun x ↦ heisenbergCartConstraint x j r) (qPart (m := 2) (k := 1) (qp t)) :=
    fun t _ j r ↦ by
      fin_cases r <;> dsimp
      · rw [show (fun x ↦ heisenbergCartConstraint x j 0) = fun x ↦ -x 1 / 2 from
          funext fun x ↦ heisenbergCartConstraint_zero x j]
        exact ((diffCoord (qPart (m := 2) (k := 1) (qp t)) 1).neg).mul_const (2⁻¹ : ℝ)
      · rw [show (fun x ↦ heisenbergCartConstraint x j 1) = fun x ↦ x 0 / 2 from
          funext fun x ↦ heisenbergCartConstraint_one x j]
        exact (diffCoord (qPart (m := 2) (k := 1) (qp t)) 0).mul_const (2⁻¹ : ℝ)
  have hL_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      cartKeplerLagrangian k z.1 z.2 t) (qPart (m := 2) (k := 1) (qp t), distVelocity
        heisenbergCartConstraint (qPart (m := 2) (k := 1) (qp t)) (cartLegendreInv
          (qPart (m := 2) (k := 1) (qp t)) (pPart (m := 2) (k := 1) (qp t)) t)) := by
    intro t ht
    rw [show (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ cartKeplerLagrangian k z.1 z.2 t) = fun z ↦
        ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2 - keplerPotential k (z.1 0, z.1 1, z.1 2) from
      funext fun z ↦ cartKeplerLagrangian_apply k z.1 z.2 t]
    have hp_ne : (qPart (m := 2) (k := 1) (qp t) 0, qPart (m := 2) (k := 1) (qp t) 1,
        qPart (m := 2) (k := 1) (qp t) 2) ≠ 0 := by
      simpa [cartPos_apply, qPart_apply] using hpos t ht
    let z₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (qPart (m := 2) (k := 1) (qp t), distVelocity
      heisenbergCartConstraint (qPart (m := 2) (k := 1) (qp t)) (cartLegendreInv
        (qPart (m := 2) (k := 1) (qp t)) (pPart (m := 2) (k := 1) (qp t)) t))
    have hpot : DifferentiableAt ℝ (keplerPotential k ∘ fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (w.1 0, w.1 1, w.1 2)) z₀ :=
      (differentiableAt_keplerPotential_of_ne_zero k hp_ne).comp z₀
        ((diffProd1 z₀ 0).prodMk ((diffProd1 z₀ 1).prodMk (diffProd1 z₀ 2)))
    exact ((((diffProd2 z₀ 0).fun_pow 2).fun_add ((diffProd2 z₀ 1).fun_pow 2)).mul_const
      (2⁻¹ : ℝ)).fun_sub hpot
  exact (isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn (f := heisenbergCartConstraint) hs
    (fun x v t j ↦ partialDeriv_natAdd_cartKeplerLagrangian k x v t j) hf_diff hL_diff
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_id)
    (fun t _ r ↦ by rw [momentumForm_distVelocity_cartKeplerLagrangian, cartLegendreInv_apply])
    (fun t _ w ↦ funext fun r ↦ by
      rw [cartLegendreInv_apply, momentumForm_distVelocity_cartKeplerLagrangian])).symm

/-- Direct equivalence between `cartKeplerField k` trajectories and Lagrange--d'Alembert
trajectories of `cartKeplerLagrangian k` on an open time set `s`. -/
theorem hasDerivAt_cartKeplerField_iff_lagrangeDalembert {k : ℝ} {qp : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpos : ∀ t ∈ s, cartPos (qp t) ≠ 0) :
    (∀ t ∈ s, HasDerivAt qp (cartKeplerField k (qp t)) t) ↔ ((∃ lam, IsLagrangeDalembertSolvedOn
      (cartKeplerLagrangian k) heisenbergCartConstraint lam
      (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) s) ∧ ∀ t ∈ s, ∀ i : Fin 2,
        pPart (m := 2) (k := 1) (qp t) i = momentumForm (cartKeplerLagrangian k)
          (qPart (m := 2) (k := 1) (qp t)) (deriv (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) t) t
          (frameVector heisenbergCartConstraint i (qPart (m := 2) (k := 1) (qp t)))) :=
  (hasDerivAt_cartKeplerField_iff_isNonholonomicHamiltonAutoOn hpos).trans
    (isNonholonomicHamiltonAutoOn_cartHamiltonian_iff_lagrangeDalembert hs hpos)

/-- Full three-way equivalence on an open time set `s` (avoiding `cartPos = 0`) between
Cartesian Kepler ODE solutions, `IsNonholonomicHamiltonAutoOn`, and Lagrange--d'Alembert solutions
with $p_i = P\langle X_i \rangle$. -/
theorem cartKepler_trajectory_equiv {k : ℝ} {qp : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hpos : ∀ t ∈ s, cartPos (qp t) ≠ 0) :
    ((∀ t ∈ s, HasDerivAt qp (cartKeplerField k (qp t)) t) ↔
        IsNonholonomicHamiltonAutoOn heisenbergCartConstraint (cartHamiltonian k) qp s) ∧
      (IsNonholonomicHamiltonAutoOn heisenbergCartConstraint (cartHamiltonian k) qp s ↔ ((∃ lam,
        IsLagrangeDalembertSolvedOn (cartKeplerLagrangian k) heisenbergCartConstraint lam
          (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) s) ∧ ∀ t ∈ s, ∀ i : Fin 2,
          pPart (m := 2) (k := 1) (qp t) i = momentumForm (cartKeplerLagrangian k)
            (qPart (m := 2) (k := 1) (qp t)) (deriv (fun τ ↦ qPart (m := 2) (k := 1) (qp τ)) t) t
            (frameVector heisenbergCartConstraint i (qPart (m := 2) (k := 1) (qp t))))) :=
  ⟨hasDerivAt_cartKeplerField_iff_isNonholonomicHamiltonAutoOn hpos,
    isNonholonomicHamiltonAutoOn_cartHamiltonian_iff_lagrangeDalembert hs hpos⟩

end CartesianKepler

/-! ### Cylindrical Heisenberg Kepler System -/

section CylindricalKepler

/-- Cylindrical Heisenberg Kepler Lagrangian
$L(r, \theta, z, \dot{r}, \dot{\theta}, \dot{z}, t) =
\frac{1}{2}(\dot{r}^2 + r^2 \dot{\theta}^2) + \frac{k}{\sqrt{r^4 + 16 z^2}}$. -/
noncomputable def cylKeplerLagrangian (k : ℝ) (q v : Fin (2 + 1) → ℝ) (_t : ℝ) : ℝ :=
  ((v 0) ^ 2 + (q 0) ^ 2 * (v 1) ^ 2) / 2 + k / √((q 0) ^ 4 + 16 * (q 2) ^ 2)

theorem cylKeplerLagrangian_def (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    cylKeplerLagrangian k q v t =
      ((v 0) ^ 2 + (q 0) ^ 2 * (v 1) ^ 2) / 2 + k / √((q 0) ^ 4 + 16 * (q 2) ^ 2) := by rfl

@[simp, grind =] theorem cylKeplerLagrangian_apply (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ) :
    cylKeplerLagrangian k q v t =
      ((v 0) ^ 2 + (q 0) ^ 2 * (v 1) ^ 2) / 2 + k / √((q 0) ^ 4 + 16 * (q 2) ^ 2) := by rfl

/-- Cylindrical Legendre velocity inversion $(q, p, t) \mapsto (p_R, p_S / r^2)$ for `q 0 ≠ 0`. -/
noncomputable def cylLegendreInv (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (_t : ℝ) : Fin 2 → ℝ :=
  ![p 0, p 1 / (q 0) ^ 2]

theorem cylLegendreInv_def (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    cylLegendreInv q p t = ![p 0, p 1 / (q 0) ^ 2] := by rfl

@[simp, grind =] theorem cylLegendreInv_zero (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    cylLegendreInv q p t 0 = p 0 := by rfl

@[simp, grind =] theorem cylLegendreInv_one (q : Fin (2 + 1) → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    cylLegendreInv q p t 1 = p 1 / (q 0) ^ 2 := by rfl

private lemma partialDeriv_cylKeplerLagrangian_vel (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ)
    (r : Fin 3) : Dynamics.partialDeriv r (fun u ↦ cylKeplerLagrangian k q u t) v =
      if r = 0 then v 0 else if r = 1 then (q 0) ^ 2 * v 1 else 0 := by
  rw [show (fun u : Fin 3 → ℝ ↦ cylKeplerLagrangian k q u t) = fun u ↦ (1 * (u 0) ^ 2 + (q 0) ^ 2 *
    (u 1) ^ 2 + 0 * (u 2) ^ 2) / 2 + k / √((q 0) ^ 4 + 16 * (q 2) ^ 2) from funext fun u ↦ by
    rw [cylKeplerLagrangian_apply]; ring, partialDeriv_quad3]; fin_cases r <;> simp

/-- Dependent-velocity independence of `cylKeplerLagrangian`:
$\partial L / \partial \dot{q}^{2} = 0$. -/
theorem partialDeriv_natAdd_cylKeplerLagrangian (k : ℝ) (q v : Fin (2 + 1) → ℝ) (t : ℝ)
    (j : Fin 1) : Dynamics.partialDeriv (Fin.natAdd 2 j)
      (fun u ↦ cylKeplerLagrangian k q u t) v = 0 := by
  fin_cases j; rw [partialDeriv_cylKeplerLagrangian_vel]; simp

/-- Positive definiteness of the restricted velocity Hessian of `cylKeplerLagrangian` whenever
`q 0 ≠ 0`. -/
theorem posDef_velHessianRestricted_cylKeplerLagrangian
    (k : ℝ) {q : Fin (2 + 1) → ℝ} (hq : q 0 ≠ 0) (vD : Fin 2 → ℝ) (t : ℝ) :
    (velHessianRestricted (cylKeplerLagrangian k) heisenbergCylConstraint q vD t).PosDef := by
  have hres : (fun w : Fin 2 → ℝ ↦ restrictedLagrangian (cylKeplerLagrangian k)
        heisenbergCylConstraint q w t) = fun w ↦ (1 * (w 0) ^ 2 + (q 0) ^ 2 * (w 1) ^ 2) / 2 +
        k / √((q 0) ^ 4 + 16 * (q 2) ^ 2) := funext fun w ↦ by
    obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCylConstraint q w
    rw [restrictedLagrangian_apply, cylKeplerLagrangian_apply, d0, d1]; ring
  have hpd0 : Dynamics.partialDeriv 0 (fun w ↦ restrictedLagrangian (cylKeplerLagrangian k)
      heisenbergCylConstraint q w t) = fun w ↦ w 0 := funext fun w ↦ by
    rw [hres, partialDeriv_quad2]; simp
  have hpd1 : Dynamics.partialDeriv 1 (fun w ↦ restrictedLagrangian (cylKeplerLagrangian k)
      heisenbergCylConstraint q w t) = fun w ↦ (q 0) ^ 2 * w 1 := funext fun w ↦ by
    rw [hres, partialDeriv_quad2]; simp
  rw [show velHessianRestricted (cylKeplerLagrangian k) heisenbergCylConstraint q vD t =
      Matrix.diagonal ![1, (q 0) ^ 2] from by
    ext i j; rw [velHessianRestricted_apply]; fin_cases j <;> fin_cases i
    · change Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 _) vD = _; rw [hpd0,
        Dynamics.partialDeriv_coord_self]; simp
    · change Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 _) vD = _; rw [hpd0,
        Dynamics.partialDeriv_coord_of_ne (by decide)]; simp
    · change Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 _) vD = _; rw [hpd1,
        Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_of_ne (by decide)]; simp
    · change Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 _) vD = _; rw [hpd1,
        Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_self]; simp]
  refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> [norm_num; exact sq_pos_of_ne_zero hq]

/-- Momentum evaluation $P\langle R \rangle = \dot{r}$, $P\langle S \rangle = r^2 \dot{\theta}$
for `cylKeplerLagrangian`. -/
theorem momentumForm_distVelocity_cylKeplerLagrangian
    (k : ℝ) (q : Fin (2 + 1) → ℝ) (vD : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    momentumForm (cylKeplerLagrangian k) q (distVelocity heisenbergCylConstraint q vD) t
        (frameVector heisenbergCylConstraint i q) =
      if i = 0 then vD 0 else (q 0) ^ 2 * vD 1 := by
  obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCylConstraint q vD
  rw [momentumForm_frameVector, Fin.sum_univ_one, partialDeriv_natAdd_cylKeplerLagrangian,
    mul_zero, add_zero, partialDeriv_cylKeplerLagrangian_vel, d0, d1]; fin_cases i <;> simp

/-- `legendreHamiltonian` for `cylKeplerLagrangian` agrees with `cylHamiltonian k (joinQP q p)`
whenever `q 0 ≠ 0`. -/
theorem legendreHamiltonian_cylKeplerLagrangian
    (k : ℝ) {q : Fin (2 + 1) → ℝ} (hq : q 0 ≠ 0) (p : Fin 2 → ℝ) (t : ℝ) :
    legendreHamiltonian (cylKeplerLagrangian k) heisenbergCylConstraint cylLegendreInv q p t =
      cylHamiltonian k (joinQP q p) := by
  obtain ⟨j0, j1, j2, j3, j4⟩ := joinQP_3_2_eval q p
  obtain ⟨d0, d1, _⟩ := distVelocity_3_eval heisenbergCylConstraint q (cylLegendreInv q p t)
  rw [legendreHamiltonian_apply, cylKeplerLagrangian_apply, cylHamiltonian_def, j0, j2, j3, j4,
    d0, d1]; simp only [dotProduct, Fin.sum_univ_two, cylLegendreInv_zero, cylLegendreInv_one]
  field_simp [hq]; ring

/-- Away from the singular axis `u 0 = 0`, the non-canonical Hamiltonian vector field of
`cylHamiltonian k` for `nonholonomicOperatorField heisenbergCylConstraint` equals
`cylKeplerField k`. -/
theorem noncanonicalHamiltonianVec_cylHamiltonian
    (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField heisenbergCylConstraint)
      (cylHamiltonian k) u = cylKeplerField k u := by
  obtain ⟨h0, h1, h2, h3, _, h5⟩ := cylKeplerField_eq_hamiltonian k hu
  obtain ⟨v0, v1, v2, v3, v4⟩ :=
    noncanonicalHamiltonianVec_5_eval heisenbergCylConstraint (cylHamiltonian k) u
  have hq0 : qPart (m := 2) (k := 1) u 0 = u 0 := by simp [qPart_apply]
  ext r; fin_cases r
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 0 = cylKeplerField k u 0; rw [v0, h0]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 1 = cylKeplerField k u 1; rw [v1, h1]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 2 = cylKeplerField k u 2
    rw [v2, heisenbergCylConstraint_zero, heisenbergCylConstraint_one, zero_mul, zero_add, hq0, h2]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 3 = cylKeplerField k u 3
    rw [v3, heisenbergCylConstraint_zero, zero_mul, add_zero, h3]
  · change Dynamics.noncanonicalHamiltonianVec _ _ _ 4 = cylKeplerField k u 4
    rw [v4, heisenbergCylConstraint_one, hq0, h5]

/-- Equivalence between solutions of `cylKeplerField k` and `IsNonholonomicHamiltonAutoOn` for
`cylHamiltonian k` away from `r = 0`. -/
theorem hasDerivAt_cylKeplerField_iff_isNonholonomicHamiltonAutoOn
    {k : ℝ} {u : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hr : ∀ t ∈ s, u t 0 ≠ 0) :
    (∀ t ∈ s, HasDerivAt u (cylKeplerField k (u t)) t) ↔
      IsNonholonomicHamiltonAutoOn heisenbergCylConstraint (cylHamiltonian k) u s := by
  rw [isNonholonomicHamiltonAutoOn_iff_hasDerivAt_noncanonicalHamiltonianVec
    (fun t ht ↦ differentiableAt_cylHamiltonian k (hr t ht))]
  exact forall₂_congr fun t ht ↦ by rw [noncanonicalHamiltonianVec_cylHamiltonian k (hr t ht)]

private lemma isNonholonomicHamiltonOn_cylLegendre_iff {k : ℝ} {u : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hr : ∀ t ∈ s, u t 0 ≠ 0) :
    IsNonholonomicHamiltonOn heisenbergCylConstraint
        (legendreHamiltonian (cylKeplerLagrangian k) heisenbergCylConstraint cylLegendreInv)
        (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) (fun τ ↦ pPart (m := 2) (k := 1) (u τ)) s ↔
      IsNonholonomicHamiltonAutoOn heisenbergCylConstraint (cylHamiltonian k) u s := by
  rw [isNonholonomicHamiltonAutoOn_iff, isNonholonomicHamiltonOn_iff, isNonholonomicHamiltonOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hq0 : qPart (m := 2) (k := 1) (u t) 0 ≠ 0 := by simpa [qPart_apply] using hr t ht
  simp_rw [show ∀ r : Fin 2, Dynamics.partialDeriv r (fun v ↦ legendreHamiltonian
      (cylKeplerLagrangian k) heisenbergCylConstraint cylLegendreInv (qPart (m := 2) (k := 1) (u t))
      v t) (pPart (m := 2) (k := 1) (u t)) = Dynamics.partialDeriv r (fun v ↦ cylHamiltonian k
      (joinQP (qPart (m := 2) (k := 1) (u t)) v)) (pPart (m := 2) (k := 1) (u t)) from fun r ↦ by
    rw [show (fun v ↦ legendreHamiltonian (cylKeplerLagrangian k) heisenbergCylConstraint
          cylLegendreInv (qPart (m := 2) (k := 1) (u t)) v t) = fun v ↦ cylHamiltonian k
          (joinQP (qPart (m := 2) (k := 1) (u t)) v) from funext fun v ↦
      legendreHamiltonian_cylKeplerLagrangian k hq0 v t],
    show ∀ r : Fin 2, frameDeriv heisenbergCylConstraint (fun x ↦ legendreHamiltonian
      (cylKeplerLagrangian k) heisenbergCylConstraint cylLegendreInv x (pPart (m := 2) (k := 1)
      (u t)) t) (qPart (m := 2) (k := 1) (u t)) r = frameDeriv heisenbergCylConstraint (fun x ↦
      cylHamiltonian k (joinQP x (pPart (m := 2) (k := 1) (u t)))) (qPart (m := 2) (k := 1) (u t))
      r from (fun r ↦ by
        have hev : (fun x ↦ legendreHamiltonian (cylKeplerLagrangian k) heisenbergCylConstraint
            cylLegendreInv x (pPart (m := 2) (k := 1) (u t)) t) =ᶠ[𝓝
              (qPart (m := 2) (k := 1) (u t))] fun x ↦ cylHamiltonian k (joinQP x
              (pPart (m := 2) (k := 1) (u t))) := Filter.mem_of_superset
          ((isOpen_ne.preimage (continuous_apply (0 : Fin 3))).mem_nhds hq0) fun x (hx : x 0 ≠ 0) ↦
            legendreHamiltonian_cylKeplerLagrangian k hx (pPart (m := 2) (k := 1) (u t)) t
        rw [frameDeriv_apply, frameDeriv_apply, hev.fderiv_eq])]

/-- Equivalence between `IsNonholonomicHamiltonAutoOn` for `cylHamiltonian k` and
Lagrange--d'Alembert trajectories for `cylKeplerLagrangian k` on an open time set `s` avoiding
`r = 0`. -/
theorem isNonholonomicHamiltonAutoOn_cylHamiltonian_iff_lagrangeDalembert
    {k : ℝ} {u : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsOpen s) (hr : ∀ t ∈ s, u t 0 ≠ 0) :
    IsNonholonomicHamiltonAutoOn heisenbergCylConstraint (cylHamiltonian k) u s ↔ ((∃ lam,
      IsLagrangeDalembertSolvedOn (cylKeplerLagrangian k) heisenbergCylConstraint lam
        (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) s) ∧ ∀ t ∈ s, ∀ i : Fin 2, pPart (m := 2)
        (k := 1) (u t) i = momentumForm (cylKeplerLagrangian k) (qPart (m := 2) (k := 1) (u t))
        (deriv (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) t) t
        (frameVector heisenbergCylConstraint i (qPart (m := 2) (k := 1) (u t)))) := by
  rw [← isNonholonomicHamiltonOn_cylLegendre_iff hr]
  have hf_diff : ∀ t ∈ s, ∀ (j : Fin 1) (r : Fin 2), DifferentiableAt ℝ
      (fun x ↦ heisenbergCylConstraint x j r) (qPart (m := 2) (k := 1) (u t)) := fun t _ j r ↦ by
    fin_cases r <;> dsimp
    · rw [show (fun x ↦ heisenbergCylConstraint x j 0) = fun _ ↦ (0 : ℝ) from
        funext fun x ↦ heisenbergCylConstraint_zero x j]
      exact differentiableAt_const 0
    · rw [show (fun x ↦ heisenbergCylConstraint x j 1) = fun x ↦ (x 0) ^ 2 / 2 from
        funext fun x ↦ heisenbergCylConstraint_one x j]
      exact ((diffCoord (qPart (m := 2) (k := 1) (u t)) 0).fun_pow 2).mul_const (2⁻¹ : ℝ)
  have hL_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      cylKeplerLagrangian k z.1 z.2 t) (qPart (m := 2) (k := 1) (u t), distVelocity
        heisenbergCylConstraint (qPart (m := 2) (k := 1) (u t)) (cylLegendreInv
          (qPart (m := 2) (k := 1) (u t)) (pPart (m := 2) (k := 1) (u t)) t)) := by
    intro t ht
    have hq0 : qPart (m := 2) (k := 1) (u t) 0 ≠ 0 := by simpa [qPart_apply] using hr t ht
    have hden_pos : 0 < (qPart (m := 2) (k := 1) (u t) 0) ^ 4 +
        16 * (qPart (m := 2) (k := 1) (u t) 2) ^ 2 := by positivity
    rw [show (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ cylKeplerLagrangian k z.1 z.2 t) = fun z ↦
        ((z.2 0) ^ 2 + (z.1 0) ^ 2 * (z.2 1) ^ 2) / 2 + k / √((z.1 0) ^ 4 + 16 * (z.1 2) ^ 2)
      from funext fun z ↦ cylKeplerLagrangian_apply k _ _ _]
    exact ((((diffProd2 _ 0).fun_pow 2).fun_add ((diffProd1 _ 0).fun_pow 2 |>.fun_mul
      ((diffProd2 _ 1).fun_pow 2))).mul_const (2⁻¹ : ℝ)).fun_add (diffDiv (differentiableAt_const k)
        ((((diffProd1 _ 0).fun_pow 4).fun_add (((diffProd1 _ 2).fun_pow 2).const_mul (16 : ℝ))).sqrt
          hden_pos.ne') (Real.sqrt_ne_zero'.mpr hden_pos))
  have hvD_q : ∀ t ∈ s, DifferentiableAt ℝ (fun x ↦ cylLegendreInv x
      (pPart (m := 2) (k := 1) (u t)) t) (qPart (m := 2) (k := 1) (u t)) := fun t ht ↦
    differentiableAt_pi.mpr fun r ↦ by
      fin_cases r <;> [exact differentiableAt_const _; exact diffDiv (differentiableAt_const _)
        ((diffCoord _ 0).fun_pow 2) (pow_ne_zero 2 (by simpa [qPart_apply] using hr t ht))]
  have hvD_p : ∀ t ∈ s, DifferentiableAt ℝ (fun v ↦ cylLegendreInv (qPart (m := 2) (k := 1) (u t))
      v t) (pPart (m := 2) (k := 1) (u t)) := fun t _ ↦ differentiableAt_pi.mpr fun r ↦ by
    fin_cases r <;> [exact diffCoord _ 0; exact (diffCoord _ 1).mul_const _]
  exact (isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn (f := heisenbergCylConstraint) hs
    (fun x v t j ↦ partialDeriv_natAdd_cylKeplerLagrangian k x v t j) hf_diff hL_diff hvD_q hvD_p
    (fun t ht r ↦ by
      rw [momentumForm_distVelocity_cylKeplerLagrangian]
      fin_cases r <;> [simp; simp [mul_div_cancel₀ _ (pow_ne_zero 2 (hr t ht))]])
    (fun t ht w ↦ funext fun r ↦ by
      simp only [momentumForm_distVelocity_cylKeplerLagrangian]
      fin_cases r <;> [simp [cylLegendreInv_zero];
        simp [cylLegendreInv_one, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hr t ht))]])).symm

/-- Direct equivalence between `cylKeplerField k` trajectories and Lagrange--d'Alembert
trajectories of `cylKeplerLagrangian k` on an open time set `s` avoiding `r = 0`. -/
theorem hasDerivAt_cylKeplerField_iff_lagrangeDalembert {k : ℝ} {u : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hr : ∀ t ∈ s, u t 0 ≠ 0) :
    (∀ t ∈ s, HasDerivAt u (cylKeplerField k (u t)) t) ↔ ((∃ lam, IsLagrangeDalembertSolvedOn
      (cylKeplerLagrangian k) heisenbergCylConstraint lam
      (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) s) ∧ ∀ t ∈ s, ∀ i : Fin 2,
        pPart (m := 2) (k := 1) (u t) i = momentumForm (cylKeplerLagrangian k)
          (qPart (m := 2) (k := 1) (u t)) (deriv (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) t) t
          (frameVector heisenbergCylConstraint i (qPart (m := 2) (k := 1) (u t)))) :=
  (hasDerivAt_cylKeplerField_iff_isNonholonomicHamiltonAutoOn hr).trans
    (isNonholonomicHamiltonAutoOn_cylHamiltonian_iff_lagrangeDalembert hs hr)

/-- Full three-way equivalence on an open time set `s` (avoiding `r = 0`) between cylindrical
Kepler ODE solutions, `IsNonholonomicHamiltonAutoOn`, and Lagrange--d'Alembert solutions with
$p_i = P\langle X_i \rangle$. -/
theorem cylKepler_trajectory_equiv {k : ℝ} {u : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hr : ∀ t ∈ s, u t 0 ≠ 0) :
    ((∀ t ∈ s, HasDerivAt u (cylKeplerField k (u t)) t) ↔
        IsNonholonomicHamiltonAutoOn heisenbergCylConstraint (cylHamiltonian k) u s) ∧
      (IsNonholonomicHamiltonAutoOn heisenbergCylConstraint (cylHamiltonian k) u s ↔ ((∃ lam,
        IsLagrangeDalembertSolvedOn (cylKeplerLagrangian k) heisenbergCylConstraint lam
          (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) s) ∧ ∀ t ∈ s, ∀ i : Fin 2,
          pPart (m := 2) (k := 1) (u t) i = momentumForm (cylKeplerLagrangian k)
            (qPart (m := 2) (k := 1) (u t)) (deriv (fun τ ↦ qPart (m := 2) (k := 1) (u τ)) t) t
            (frameVector heisenbergCylConstraint i (qPart (m := 2) (k := 1) (u t))))) :=
  ⟨hasDerivAt_cylKeplerField_iff_isNonholonomicHamiltonAutoOn hr,
    isNonholonomicHamiltonAutoOn_cylHamiltonian_iff_lagrangeDalembert hs hr⟩

end CylindricalKepler

end HeisenbergKepler

end Papers.arxiv_2311_15746
