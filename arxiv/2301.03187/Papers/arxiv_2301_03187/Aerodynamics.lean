module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v1), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03187.Kinematics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quasi-Steady Aerodynamics of Four-Winged Micro Ornithopters

This module formalizes Section 4 and Appendix A of `arXiv:2301.03187v1`:

1. **Wing geometry**: polynomial leading- and trailing-edge representations
   `WingPolynomialContour`, `leadingEdge`, `trailingEdge`,
   `chordLength`, bundled `Polynomial ℝ` representations `leadingEdgePoly`
   and `trailingEdgePoly`, continuity along the span, and chord point parametrization
   `chordPoint` ($\nu_i(r, \gamma)$).
2. **Chord velocity (`\label{lemma1}`, Appendix A `\label{apen2}`)**: inertial chord position
   `inertialChordPoint` ($\tilde{\nu}_{i,r,\gamma}$), exact time derivative
   `hasDerivAt_inertialChordPoint`, wing-frame chord velocity
   `chordVelocity` ($W_{i,r,\gamma}$) established in
   `lemma1_chordVelocity`, and three-component decomposition
   `chordVelocity_eq_add_three` into translational (`chordTransVel`),
   body-rotational (`chordBodyRotVel`), and flapping (`chordFlapVel`) parts.
3. **Effective velocity, angle of attack, and blade-element forces/torques
   (`\label{eqcif}`–`\label{eq12}`)**: chord-normal projection `effectiveVelocity`
   ($\overline{W}_{i,r,\gamma}$), angle of attack `angleOfAttack` ($\alpha_{i,r}$)
   with `[0, π]` range bound `angleOfAttack_mem_Icc`, constitutive aerodynamic law
   `WingAeroLaw`, aerodynamic center `aeroCenter` ($c_{i,r}^f$),
   effective aerodynamic center velocity `effectiveAeroCenterVel`
   ($\overline{W}_{i,r}^{ac}$), infinitesimal lift, drag, and root torque densities
   (`infinitesimalLift`, `infinitesimalDrag`,
   `infinitesimalTorque`) with orthogonality, squared-norm formulas, and four-quadrant
   lift sign analysis (`infinitesimalLift_four_quadrant_sign`), and span-wise integrated
   wing lift, drag, force, and torque (`wingLift`, `wingDrag`,
   `wingAeroForce`, `wingAeroTorque`).
4. **Non-triviality witnesses**: nonzero chord velocity, exact `π / 4` angle of attack under
   orthogonal projection, all four quadrants of lift direction, and integrated wing force/torque.

## Main declarations

- **Section 4.1 wing geometry**: `WingPolynomialContour`, `leadingEdge`,
  `trailingEdge`, `chordLength`, `leadingEdgePoly`,
  `trailingEdgePoly`, `leadingEdge_eq_eval`,
  `trailingEdge_eq_eval`, `continuous_leadingEdge`,
  `continuous_trailingEdge`, `continuous_chordLength`,
  `chordPoint`, `chordPoint_zero`, `chordPoint_one`,
  `chordPoint_two`, `chordPoint_half`.
- **Section 4.2 chord velocity & Lemma 1**: `inertialChordPoint`,
  `chordVelocity`, `chordTransVel`, `chordBodyRotVel`,
  `chordFlapVel`, `hasDerivAt_inertialChordPoint`,
  `chordVelocity_eq_transpose_mulVec`, `lemma1_chordVelocity`,
  `chordVelocity_eq_add_three`.
- **Section 4.2 effective velocity, angle of attack, aerodynamic center, and forces/torques**:
  `effectiveVelocity`, `effectiveVelocity_eq_vec`,
  `effectiveVelocity_one_eq_zero`, `angleOfAttack`,
  `angleOfAttack_mem_Icc`, `cos_angleOfAttack`,
  `WingAeroLaw`, `aeroCenter`, `effectiveAeroCenterVel`,
  `infinitesimalLift`, `infinitesimalDrag`,
  `infinitesimalTorque`,
  `infinitesimalLift_dotProduct_effectiveVel_eq_zero`,
  `infinitesimalLift_normSq_eq`, `infinitesimalDrag_normSq_eq`,
  `infinitesimalLift_four_quadrant_sign`, `wingLift`,
  `wingDrag`, `wingAeroForce`, `wingAeroTorque`,
  `wingAeroForce_eq_integral`, `wingAeroTorque_eq_add`.
- **Witnesses**: `chordVelocity_nonzero_witness`,
  `angleOfAttack_pi_div_four_witness`,
  `infinitesimalLift_four_quadrants_witness`,
  `wingAeroForce_and_torque_witness`.

## Source correspondence

From `main.tex` (`arXiv:2301.03187v1`):
- Section 4.1 (`\label{eq1}`, lines 158–173): `WingPolynomialContour`,
  `leadingEdge`, `trailingEdge`, `chordLength`,
  `leadingEdgePoly`, `trailingEdgePoly`.
- Section 4.2 & Appendix A (`\label{lemma1}`, lines 176–187, 774–790):
  `chordPoint`, `inertialChordPoint`, `chordVelocity`,
  `hasDerivAt_inertialChordPoint`, `lemma1_chordVelocity`,
  `chordVelocity_eq_add_three`.
- Section 4.2 (`\label{eqcif}`–`\label{eq12}`, Fig. 2 `\label{fig6}`, lines 188–260):
  `effectiveVelocity`, `angleOfAttack`,
  `angleOfAttack_mem_Icc`, `WingAeroLaw`, `aeroCenter`,
  `effectiveAeroCenterVel`, `infinitesimalLift`,
  `infinitesimalDrag`, `infinitesimalTorque`,
  `infinitesimalLift_dotProduct_effectiveVel_eq_zero`,
  `infinitesimalLift_normSq_eq`, `infinitesimalDrag_normSq_eq`,
  `infinitesimalLift_four_quadrant_sign`, `wingLift`,
  `wingDrag`, `wingAeroForce`, `wingAeroTorque`,
  `wingAeroTorque_eq_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_03187

open Matrix
open scoped Matrix intervalIntegral

/-! ### 1. Wing Geometry -/

section WingGeometry

/-- Polynomial wing contour parameters `\label{eq1}`: polynomial degree $n$ together with the
leading-edge coefficients $\lambda_{ij}^{LE}$ and trailing-edge coefficients $\lambda_{ij}^{TE}$.
-/
@[ext]
structure WingPolynomialContour where
  /-- Polynomial degree $n$ of the wing edge curves. -/
  degree : ℕ
  /-- Leading-edge polynomial coefficients $\lambda_{ij}^{LE}$ for $j = 0, \dots, n$. -/
  leCoeff : Fin (degree + 1) → ℝ
  /-- Trailing-edge polynomial coefficients $\lambda_{ij}^{TE}$ for $j = 0, \dots, n$. -/
  teCoeff : Fin (degree + 1) → ℝ

/-- Leading-edge coordinate $q_i^{LE}(r) = \sum_{j=0}^n \lambda_{ij}^{LE} r^j$ along $b_{ix}$
`\label{eq1}`. -/
def leadingEdge (w : WingPolynomialContour) (r : ℝ) : ℝ :=
  ∑ j : Fin (w.degree + 1), w.leCoeff j * r ^ j.val

theorem leadingEdge_def (w : WingPolynomialContour) (r : ℝ) :
    leadingEdge w r = ∑ j : Fin (w.degree + 1), w.leCoeff j * r ^ j.val := rfl

@[simp, grind =]
theorem leadingEdge_apply (w : WingPolynomialContour) (r : ℝ) :
    leadingEdge w r = ∑ j : Fin (w.degree + 1), w.leCoeff j * r ^ j.val := rfl

/-- Trailing-edge coordinate $q_i^{TE}(r) = \sum_{j=0}^n \lambda_{ij}^{TE} r^j$ along $b_{ix}$
`\label{eq1}`. -/
def trailingEdge (w : WingPolynomialContour) (r : ℝ) : ℝ :=
  ∑ j : Fin (w.degree + 1), w.teCoeff j * r ^ j.val

theorem trailingEdge_def (w : WingPolynomialContour) (r : ℝ) :
    trailingEdge w r = ∑ j : Fin (w.degree + 1), w.teCoeff j * r ^ j.val := rfl

@[simp, grind =]
theorem trailingEdge_apply (w : WingPolynomialContour) (r : ℝ) :
    trailingEdge w r = ∑ j : Fin (w.degree + 1), w.teCoeff j * r ^ j.val := rfl

/-- Chord length $c_i(r) := q_i^{LE}(r) - q_i^{TE}(r)$ at span coordinate $r$. -/
def chordLength (w : WingPolynomialContour) (r : ℝ) : ℝ :=
  leadingEdge w r - trailingEdge w r

theorem chordLength_def (w : WingPolynomialContour) (r : ℝ) :
    chordLength w r = leadingEdge w r - trailingEdge w r := rfl

@[simp, grind =]
theorem chordLength_apply (w : WingPolynomialContour) (r : ℝ) :
    chordLength w r = leadingEdge w r - trailingEdge w r := rfl

/-- Bundled `Polynomial ℝ` representing the leading-edge curve $q_i^{LE}$. -/
noncomputable def leadingEdgePoly (w : WingPolynomialContour) : Polynomial ℝ :=
  ∑ j : Fin (w.degree + 1), Polynomial.C (w.leCoeff j) * Polynomial.X ^ j.val

theorem leadingEdgePoly_def (w : WingPolynomialContour) :
    leadingEdgePoly w =
      ∑ j : Fin (w.degree + 1), Polynomial.C (w.leCoeff j) * Polynomial.X ^ j.val := rfl

@[simp, grind =]
theorem leadingEdgePoly_eval (w : WingPolynomialContour) (r : ℝ) :
    (leadingEdgePoly w).eval r = leadingEdge w r := by
  classical
  rw [leadingEdgePoly_def, leadingEdge_def]
  refine Finset.induction_on (Finset.univ : Finset (Fin (w.degree + 1)))
    (by simp) fun j s hjs ih ↦ ?_
  simp only [Finset.sum_insert hjs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]

/-- Equivalence between `leadingEdge w r` and `(leadingEdgePoly w).eval r`. -/
theorem leadingEdge_eq_eval (w : WingPolynomialContour) (r : ℝ) :
    leadingEdge w r = (leadingEdgePoly w).eval r :=
  (leadingEdgePoly_eval w r).symm

/-- Bundled `Polynomial ℝ` representing the trailing-edge curve $q_i^{TE}$. -/
noncomputable def trailingEdgePoly (w : WingPolynomialContour) : Polynomial ℝ :=
  ∑ j : Fin (w.degree + 1), Polynomial.C (w.teCoeff j) * Polynomial.X ^ j.val

theorem trailingEdgePoly_def (w : WingPolynomialContour) :
    trailingEdgePoly w =
      ∑ j : Fin (w.degree + 1), Polynomial.C (w.teCoeff j) * Polynomial.X ^ j.val := rfl

@[simp, grind =]
theorem trailingEdgePoly_eval (w : WingPolynomialContour) (r : ℝ) :
    (trailingEdgePoly w).eval r = trailingEdge w r := by
  classical
  rw [trailingEdgePoly_def, trailingEdge_def]
  refine Finset.induction_on (Finset.univ : Finset (Fin (w.degree + 1)))
    (by simp) fun j s hjs ih ↦ ?_
  simp only [Finset.sum_insert hjs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]

/-- Equivalence between `trailingEdge w r` and `(trailingEdgePoly w).eval r`. -/
theorem trailingEdge_eq_eval (w : WingPolynomialContour) (r : ℝ) :
    trailingEdge w r = (trailingEdgePoly w).eval r :=
  (trailingEdgePoly_eval w r).symm

private lemma continuous_poly_sum {n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun r : ℝ ↦ ∑ j : Fin n, c j * r ^ j.val) := by
  classical
  have h : ∀ s : Finset (Fin n), Continuous (fun r : ℝ ↦ ∑ j ∈ s, c j * r ^ j.val) := by
    intro s
    refine Finset.induction_on s (by simpa only [Finset.sum_empty] using continuous_const)
      fun j t hjt ih ↦ ?_
    have hterm : Continuous (fun r : ℝ ↦ c j * r ^ j.val) :=
      continuous_const.mul (continuous_pow j.val)
    exact (hterm.add ih).congr fun r ↦ by rw [Finset.sum_insert hjt]; rfl
  exact h Finset.univ

/-- Continuity of the leading-edge function $r \mapsto q_i^{LE}(r)$. -/
@[continuity, fun_prop]
theorem continuous_leadingEdge (w : WingPolynomialContour) : Continuous (leadingEdge w) := by
  change Continuous (fun r ↦ leadingEdge w r)
  simp only [leadingEdge_def]
  exact continuous_poly_sum w.leCoeff

/-- Continuity of the trailing-edge function $r \mapsto q_i^{TE}(r)$. -/
@[continuity, fun_prop]
theorem continuous_trailingEdge (w : WingPolynomialContour) : Continuous (trailingEdge w) := by
  change Continuous (fun r ↦ trailingEdge w r)
  simp only [trailingEdge_def]
  exact continuous_poly_sum w.teCoeff

/-- Continuity of the chord length function $r \mapsto c_i(r)$. -/
@[continuity, fun_prop]
theorem continuous_chordLength (w : WingPolynomialContour) : Continuous (chordLength w) := by
  change Continuous (fun r ↦ leadingEdge w r - trailingEdge w r)
  exact (continuous_leadingEdge w).sub (continuous_trailingEdge w)

/-- Wing-frame coordinates $\nu_i(r, \gamma) := (q_i^{LE}(r) - \gamma c_i(r)) e_1 +
(-1)^{i+1} r e_2$ of a point along the chord at span position $r$ and chord fraction
$\gamma \in [0, 1]$. -/
def chordPoint (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) : Fin 3 → ℝ :=
  (leadingEdge w r - gamma * chordLength w r) • stdBasis3 0 +
    (wingSpanSign i * r) • stdBasis3 1

theorem chordPoint_def (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) :
    chordPoint w i r gamma =
      (leadingEdge w r - gamma * chordLength w r) • stdBasis3 0 +
        (wingSpanSign i * r) • stdBasis3 1 := rfl

@[simp, grind =]
theorem chordPoint_apply (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) (a : Fin 3) :
    chordPoint w i r gamma a =
      ((leadingEdge w r - gamma * chordLength w r) • stdBasis3 0 +
        (wingSpanSign i * r) • stdBasis3 1) a := rfl

/-- First coordinate ($b_{ix}$) of `chordPoint`:
$q_i^{LE}(r) - \gamma c_i(r)$. -/
theorem chordPoint_zero (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) :
    chordPoint w i r gamma 0 = leadingEdge w r - gamma * chordLength w r := by
  simp [stdBasis3_zero]

/-- Second coordinate ($b_{iy}$) of `chordPoint`:
$(-1)^{i+1} r$. -/
theorem chordPoint_one (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) :
    chordPoint w i r gamma 1 = wingSpanSign i * r := by
  simp [stdBasis3_one]

/-- Third coordinate ($b_{iz}$) of `chordPoint` vanishes identically (`0`). -/
theorem chordPoint_two (w : WingPolynomialContour) (i : Fin 4) (r gamma : ℝ) :
    chordPoint w i r gamma 2 = 0 := by
  simp [stdBasis3_zero, stdBasis3_one]

/-- Chord midpoint $\nu_i(r, 1/2)$ at $\gamma = 1/2$:
$\frac{q_i^{LE}(r) + q_i^{TE}(r)}{2} e_1 + (-1)^{i+1} r e_2$. -/
theorem chordPoint_half (w : WingPolynomialContour) (i : Fin 4) (r : ℝ) :
    chordPoint w i r (1 / 2) =
      ((leadingEdge w r + trailingEdge w r) / 2) • stdBasis3 0 +
        (wingSpanSign i * r) • stdBasis3 1 := by
  rw [chordPoint_def, chordLength_def]
  congr 1
  congr 1
  ring

end WingGeometry

/-! ### 2. Chord Velocity and Lemma 1 (`\label{lemma1}`, Appendix A `\label{apen2}`) -/

section ChordVelocity

/-- Inertial-frame position $\tilde{\nu}_{i,r,\gamma}(\mathfrak{g}, \xi) :=
p + A_B \mu_i + A_B A_i \nu_i(r, \gamma)$ of a point on the `i`-th wing chord
`\label{apen2}`. -/
def inertialChordPoint (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r gamma : ℝ) : Fin 3 → ℝ :=
  cfg.body.position +
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
    ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ chordPoint w i r gamma

theorem inertialChordPoint_def (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r gamma : ℝ) :
    inertialChordPoint w geom cfg i r gamma =
      cfg.body.position +
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
        ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ chordPoint w i r gamma := rfl

@[simp, grind =]
theorem inertialChordPoint_apply (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r gamma : ℝ) (a : Fin 3) :
    inertialChordPoint w geom cfg i r gamma a =
      (cfg.body.position +
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
        ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ chordPoint w i r gamma) a := rfl

/-- Wing-frame linear velocity $W_{i,r,\gamma}(\mathfrak{g}, \xi)$ of a point on the `i`-th wing
chord with respect to $\mathcal{F}_I$, expressed in $\mathcal{F}_i$ `\label{lemma1}`:
$$W_{i,r,\gamma}(\mathfrak{g}, \xi) := (A_B A_i)^\top \dot{p} +
A_i^\top (\Omega_B \times (\mu_i + A_i \nu_i(r, \gamma))) + \Omega_i \times \nu_i(r, \gamma).$$
-/
def chordVelocity (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) : Fin 3 → ℝ :=
  ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
    (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel +
    (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
      (vel.body.angVel ⨯₃
        (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma)) +
    vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma

theorem chordVelocity_def (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    chordVelocity w geom cfg vel i r gamma =
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel +
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
          (vel.body.angVel ⨯₃
            (geom.mu i +
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma)) +
        vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma := rfl

@[simp, grind =]
theorem chordVelocity_apply (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) (a : Fin 3) :
    chordVelocity w geom cfg vel i r gamma a =
      (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel +
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
          (vel.body.angVel ⨯₃
            (geom.mu i +
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma)) +
        vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma) a := rfl

/-- Main-body translational contribution $(A_B A_i)^\top \dot{p}$ to the wing-frame chord
velocity. -/
def chordTransVel (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) : Fin 3 → ℝ :=
  ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
    (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel

theorem chordTransVel_def (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    chordTransVel cfg vel i =
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel := rfl

@[simp, grind =]
theorem chordTransVel_apply (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4)
    (a : Fin 3) :
    chordTransVel cfg vel i a =
      (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ vel.body.linVel) a := rfl

/-- Main-body rotational contribution
$A_i^\top (\Omega_B \times (\mu_i + A_i \nu_i(r, \gamma)))$ to the wing-frame chord velocity. -/
def chordBodyRotVel (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) : Fin 3 → ℝ :=
  (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
    (vel.body.angVel ⨯₃
      (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma))

theorem chordBodyRotVel_def (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    chordBodyRotVel w geom cfg vel i r gamma =
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        (vel.body.angVel ⨯₃
          (geom.mu i +
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma)) := rfl

@[simp, grind =]
theorem chordBodyRotVel_apply (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) (a : Fin 3) :
    chordBodyRotVel w geom cfg vel i r gamma a =
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        (vel.body.angVel ⨯₃
          (geom.mu i +
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ chordPoint w i r gamma))) a := rfl

/-- Wing-flapping rotational contribution $\Omega_i \times \nu_i(r, \gamma)$ to the wing-frame
chord velocity. -/
def chordFlapVel (w : WingPolynomialContour) (vel : MultibodyVelocity) (i : Fin 4)
    (r gamma : ℝ) : Fin 3 → ℝ :=
  vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma

theorem chordFlapVel_def (w : WingPolynomialContour) (vel : MultibodyVelocity) (i : Fin 4)
    (r gamma : ℝ) :
    chordFlapVel w vel i r gamma = vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma := rfl

@[simp, grind =]
theorem chordFlapVel_apply (w : WingPolynomialContour) (vel : MultibodyVelocity) (i : Fin 4)
    (r gamma : ℝ) (a : Fin 3) :
    chordFlapVel w vel i r gamma a = (vel.wings.wingAngVel i ⨯₃ chordPoint w i r gamma) a := rfl

/-- Three-component decomposition of `chordVelocity` into main-body translation,
main-body rotation, and wing flapping. -/
theorem chordVelocity_eq_add_three (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    chordVelocity w geom cfg vel i r gamma =
      chordTransVel cfg vel i + chordBodyRotVel w geom cfg vel i r gamma +
        chordFlapVel w vel i r gamma :=
  rfl

/-- **Inertial chord velocity formula (Appendix A)** `\label{apen2}`:
along a differentiable multibody configuration curve `cfg : ℝ → MultibodyConfig` with instantaneous
velocity `vel` at `t`, the inertial velocity of $\tilde{\nu}_{i,r,\gamma}$ is
$$\frac{d}{dt}\tilde{\nu}_{i,r,\gamma} = \dot{p} + A_B \hat{\Omega}_B \mu_i +
A_B \hat{\Omega}_B A_i \nu_i(r, \gamma) + A_B A_i \hat{\Omega}_i \nu_i(r, \gamma).$$ -/
theorem hasDerivAt_inertialChordPoint (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma t : ℝ)
    {AB' Ai' : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) vel.body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : Dynamics.bodyAngularVel
      ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) AB' = vel.body.angVel)
    (hAi : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' a b) t)
    (hΩi : Dynamics.bodyAngularVel
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) Ai' = vel.wings.wingAngVel i) :
    HasDerivAt (fun s ↦ inertialChordPoint w geom (cfg s) i r gamma)
      (vel.body.linVel +
        (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          TauCeti.crossProductMatrix ℝ vel.body.angVel) *ᵥ geom.mu i +
        (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          TauCeti.crossProductMatrix ℝ vel.body.angVel *
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ chordPoint w i r gamma +
        (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ chordPoint w i r gamma)
      t := by
  let AB : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (cfg s).body.attitude
  let Ai : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (cfg s).wings.wing i
  let ν : Fin 3 → ℝ := chordPoint w i r gamma
  have hABO : ∀ᶠ s in nhds t, AB s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall fun s ↦ (cfg s).body.attitude.2.1
  have hAiO : ∀ᶠ s in nhds t, Ai s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall fun s ↦ ((cfg s).wings.wing i).2.1
  have hμ : HasDerivAt (fun s ↦ AB s *ᵥ geom.mu i)
      ((AB t * TauCeti.crossProductMatrix ℝ vel.body.angVel) *ᵥ geom.mu i) t := by
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hABO hAB
      (hasDerivAt_const t (geom.mu i))).congr_deriv ?_
    rw [zero_add, hΩB, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_mulVec]
  have hAiν : HasDerivAt (fun s ↦ Ai s *ᵥ ν)
      ((Ai t * TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ ν) t := by
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hAiO hAi
      (hasDerivAt_const t ν)).congr_deriv ?_
    rw [zero_add, hΩi, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_mulVec]
  have hABAiν : HasDerivAt (fun s ↦ (AB s * Ai s) *ᵥ ν)
      ((AB t * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai t) *ᵥ ν +
        (AB t * Ai t * TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ ν) t := by
    have hcomp : (fun s ↦ (AB s * Ai s) *ᵥ ν) = (fun s ↦ AB s *ᵥ (Ai s *ᵥ ν)) := by
      ext s a; rw [Matrix.mulVec_mulVec]
    rw [hcomp]
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hABO hAB hAiν).congr_deriv ?_
    rw [hΩB, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc, add_comm]
  refine ((hp.add hμ).add hABAiν).congr_deriv ?_
  simp only [AB, Ai, ν]
  abel

/-- Algebraic transformation from the inertial chord velocity expression to the wing-frame chord
velocity `chordVelocity` via left multiplication by $(A_B A_i)^\top$. -/
theorem chordVelocity_eq_transpose_mulVec (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r gamma : ℝ) :
    (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ) *ᵥ
        (vel.body.linVel +
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            TauCeti.crossProductMatrix ℝ vel.body.angVel) *ᵥ geom.mu i +
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            TauCeti.crossProductMatrix ℝ vel.body.angVel *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ chordPoint w i r gamma +
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ chordPoint w i r gamma) =
      chordVelocity w geom cfg vel i r gamma := by
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
  let ν : Fin 3 → ℝ := chordPoint w i r gamma
  have hAB : ABᵀ * AB = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp cfg.body.attitude.2.1
  have hAi : Aiᵀ * Ai = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (cfg.wings.wing i).2.1
  have h2 : (AB * Ai)ᵀ *ᵥ ((AB * TauCeti.crossProductMatrix ℝ vel.body.angVel) *ᵥ geom.mu i) =
      Aiᵀ *ᵥ (vel.body.angVel ⨯₃ geom.mu i) := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    have hmat : (Aiᵀ * ABᵀ) * (AB * TauCeti.crossProductMatrix ℝ vel.body.angVel) =
        Aiᵀ * TauCeti.crossProductMatrix ℝ vel.body.angVel := by
      calc (Aiᵀ * ABᵀ) * (AB * TauCeti.crossProductMatrix ℝ vel.body.angVel)
          = Aiᵀ * (ABᵀ * AB) * TauCeti.crossProductMatrix ℝ vel.body.angVel := by
              simp only [Matrix.mul_assoc]
        _ = Aiᵀ * TauCeti.crossProductMatrix ℝ vel.body.angVel := by
            rw [hAB, Matrix.mul_one]
    rw [hmat, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  have h3 : (AB * Ai)ᵀ *ᵥ
      ((AB * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai) *ᵥ ν) =
      Aiᵀ *ᵥ (vel.body.angVel ⨯₃ (Ai *ᵥ ν)) := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    have hmat : (Aiᵀ * ABᵀ) * (AB * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai) =
        Aiᵀ * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai := by
      calc (Aiᵀ * ABᵀ) * (AB * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai)
          = Aiᵀ * (ABᵀ * AB) * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai := by
              simp only [Matrix.mul_assoc]
        _ = Aiᵀ * TauCeti.crossProductMatrix ℝ vel.body.angVel * Ai := by
            rw [hAB, Matrix.mul_one]
    rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  have h4 : (AB * Ai)ᵀ *ᵥ
      ((AB * Ai * TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ ν) =
      vel.wings.wingAngVel i ⨯₃ ν := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    have hmat : (Aiᵀ * ABᵀ) * (AB * Ai * TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i)) =
        TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i) := by
      calc (Aiᵀ * ABᵀ) * (AB * Ai * TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i))
          = (Aiᵀ * (ABᵀ * AB) * Ai) *
              TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i) := by
              simp only [Matrix.mul_assoc]
        _ = TauCeti.crossProductMatrix ℝ (vel.wings.wingAngVel i) := by
            rw [hAB, Matrix.mul_one, hAi, Matrix.one_mul]
    rw [hmat, TauCeti.crossProductMatrix_mulVec]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, h2, h3, h4, chordVelocity_def]
  change (AB * Ai)ᵀ *ᵥ vel.body.linVel + Aiᵀ *ᵥ (vel.body.angVel ⨯₃ geom.mu i) +
      Aiᵀ *ᵥ (vel.body.angVel ⨯₃ (Ai *ᵥ ν)) + vel.wings.wingAngVel i ⨯₃ ν =
    (AB * Ai)ᵀ *ᵥ vel.body.linVel +
      Aiᵀ *ᵥ (vel.body.angVel ⨯₃ (geom.mu i + Ai *ᵥ ν)) + vel.wings.wingAngVel i ⨯₃ ν
  rw [map_add, Matrix.mulVec_add, add_assoc ((AB * Ai)ᵀ *ᵥ vel.body.linVel)]

/-- **Lemma 1 (Chord velocity in wing frame)** `\label{lemma1}`, `\label{apen2}`:
left-multiplying the inertial velocity $\frac{d}{dt}\tilde{\nu}_{i,r,\gamma}(\mathfrak{g}, \xi)$ by
$(A_B A_i)^\top$ expresses it in frame $\mathcal{F}_i$ as $W_{i,r,\gamma}(\mathfrak{g}, \xi)$. -/
theorem lemma1_chordVelocity (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma t : ℝ)
    {AB' Ai' : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) vel.body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : Dynamics.bodyAngularVel
      ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) AB' = vel.body.angVel)
    (hAi : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' a b) t)
    (hΩi : Dynamics.bodyAngularVel
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) Ai' = vel.wings.wingAngVel i)
    (hv : HasDerivAt (fun s ↦ inertialChordPoint w geom (cfg s) i r gamma) v t) :
    (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ v =
      chordVelocity w geom (cfg t) vel i r gamma := by
  have hderiv := hasDerivAt_inertialChordPoint
    w geom cfg vel i r gamma t hp hAB hΩB hAi hΩi
  rw [hv.unique hderiv]
  exact chordVelocity_eq_transpose_mulVec w geom (cfg t) vel i r gamma

end ChordVelocity

/-! ### 3. Effective Velocity, Angle of Attack & Forces (`\label{eqcif}`–`\label{eq12}`) -/

section AerodynamicForces

/-- Effective chord velocity $\overline{W}_{i,r,\gamma}(\mathfrak{g}, \xi) :=
\mathbb{P}(e_2) W_{i,r,\gamma}(\mathfrak{g}, \xi)$ obtained by projecting $W_{i,r,\gamma}$ onto
the $b_{ix}$–$b_{iz}$ plane. -/
noncomputable def effectiveVelocity (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) : Fin 3 → ℝ :=
  orthogonalProjectionMatrix (stdBasis3 1) *ᵥ chordVelocity w geom cfg vel i r gamma

theorem effectiveVelocity_def (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    effectiveVelocity w geom cfg vel i r gamma =
      orthogonalProjectionMatrix (stdBasis3 1) *ᵥ chordVelocity w geom cfg vel i r gamma := rfl

@[simp, grind =]
theorem effectiveVelocity_apply (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) (a : Fin 3) :
    effectiveVelocity w geom cfg vel i r gamma a =
      (orthogonalProjectionMatrix (stdBasis3 1) *ᵥ
        chordVelocity w geom cfg vel i r gamma) a := rfl

/-- Explicit three-component form `![W 0, 0, W 2]` of `effectiveVelocity`. -/
theorem effectiveVelocity_eq_vec (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    effectiveVelocity w geom cfg vel i r gamma =
      ![chordVelocity w geom cfg vel i r gamma 0, 0,
        chordVelocity w geom cfg vel i r gamma 2] := by
  rw [effectiveVelocity_def, orthogonalProjectionMatrix_e1_mulVec]

/-- First coordinate ($b_{ix}$) of `effectiveVelocity` equals that of
`chordVelocity`. -/
theorem effectiveVelocity_zero (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    effectiveVelocity w geom cfg vel i r gamma 0 = chordVelocity w geom cfg vel i r gamma 0 := by
  rw [effectiveVelocity_eq_vec]
  rfl

/-- Second coordinate ($b_{iy}$) of `effectiveVelocity` vanishes identically (`0`). -/
theorem effectiveVelocity_one_eq_zero (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    effectiveVelocity w geom cfg vel i r gamma 1 = 0 := by
  rw [effectiveVelocity_eq_vec]
  rfl

/-- Third coordinate ($b_{iz}$) of `effectiveVelocity` equals that of
`chordVelocity`. -/
theorem effectiveVelocity_two (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ) :
    effectiveVelocity w geom cfg vel i r gamma 2 = chordVelocity w geom cfg vel i r gamma 2 := by
  rw [effectiveVelocity_eq_vec]
  rfl

/-- State-dependent angle of attack $\alpha_{i,r}(\mathfrak{g}, \xi) :=
\cos^{-1}\!\left(\frac{e_1^\top \overline{W}_{i,r,1/2}(\mathfrak{g}, \xi)}
{\|\overline{W}_{i,r,1/2}(\mathfrak{g}, \xi)\|}\right)$ at the chord midpoint $\gamma = 1/2$. -/
noncomputable def angleOfAttack (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ) : ℝ :=
  Real.arccos
    ((stdBasis3 0 ⬝ᵥ effectiveVelocity w geom cfg vel i r (1 / 2)) /
      Real.sqrt
        (effectiveVelocity w geom cfg vel i r (1 / 2) ⬝ᵥ
          effectiveVelocity w geom cfg vel i r (1 / 2)))

theorem angleOfAttack_def (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ) :
    angleOfAttack w geom cfg vel i r =
      Real.arccos
        ((stdBasis3 0 ⬝ᵥ effectiveVelocity w geom cfg vel i r (1 / 2)) /
          Real.sqrt
            (effectiveVelocity w geom cfg vel i r (1 / 2) ⬝ᵥ
              effectiveVelocity w geom cfg vel i r (1 / 2))) := rfl

@[simp, grind =]
theorem angleOfAttack_apply (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ) :
    angleOfAttack w geom cfg vel i r =
      Real.arccos
        ((stdBasis3 0 ⬝ᵥ effectiveVelocity w geom cfg vel i r (1 / 2)) /
          Real.sqrt
            (effectiveVelocity w geom cfg vel i r (1 / 2) ⬝ᵥ
              effectiveVelocity w geom cfg vel i r (1 / 2))) := rfl

private lemma abs_dotProduct_e0_div_sqrt_le_one {W : Fin 3 → ℝ} (hW : W ≠ 0) :
    -1 ≤ (stdBasis3 0 ⬝ᵥ W) / Real.sqrt (W ⬝ᵥ W) ∧
      (stdBasis3 0 ⬝ᵥ W) / Real.sqrt (W ⬝ᵥ W) ≤ 1 := by
  have hnonneg : 0 ≤ W ⬝ᵥ W := Fintype.sum_nonneg fun k ↦ mul_self_nonneg _
  have hpos : 0 < W ⬝ᵥ W := lt_of_le_of_ne hnonneg (Ne.symm (dotProduct_self_eq_zero.not.mpr hW))
  have hsqrt_pos : 0 < Real.sqrt (W ⬝ᵥ W) := Real.sqrt_pos.mpr hpos
  have hdot : stdBasis3 0 ⬝ᵥ W = W 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hsq_le : W 0 ^ 2 ≤ W ⬝ᵥ W := by
    have h1 : 0 ≤ W 1 * W 1 := mul_self_nonneg _
    have h2 : 0 ≤ W 2 * W 2 := mul_self_nonneg _
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith
  have habs_le : |W 0| ≤ Real.sqrt (W ⬝ᵥ W) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  rw [hdot, ← abs_le, abs_div, abs_of_pos hsqrt_pos]
  exact div_le_one_of_le₀ habs_le hsqrt_pos.le

/-- When the chord-midpoint effective velocity $\overline{W}_{i,r,1/2}$ is nonzero, the angle of
attack $\alpha_{i,r}$ lies in $[0, \pi]$. -/
theorem angleOfAttack_mem_Icc (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ)
    (hW : effectiveVelocity w geom cfg vel i r (1 / 2) ≠ 0) :
    angleOfAttack w geom cfg vel i r ∈ Set.Icc 0 Real.pi := by
  obtain ⟨hlo, hhi⟩ := abs_dotProduct_e0_div_sqrt_le_one hW
  rw [angleOfAttack_def]
  exact ⟨by simpa only [Real.arccos_one] using Real.arccos_le_arccos hhi,
    by simpa only [Real.arccos_neg_one] using Real.arccos_le_arccos hlo⟩

/-- Cosine of the angle of attack when $\overline{W}_{i,r,1/2} \ne 0$:
$$\cos \alpha_{i,r} = \frac{e_1^\top \overline{W}_{i,r,1/2}}{\|\overline{W}_{i,r,1/2}\|}.$$ -/
theorem cos_angleOfAttack (w : WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ)
    (hW : effectiveVelocity w geom cfg vel i r (1 / 2) ≠ 0) :
    Real.cos (angleOfAttack w geom cfg vel i r) =
      (stdBasis3 0 ⬝ᵥ effectiveVelocity w geom cfg vel i r (1 / 2)) /
        Real.sqrt
          (effectiveVelocity w geom cfg vel i r (1 / 2) ⬝ᵥ
            effectiveVelocity w geom cfg vel i r (1 / 2)) := by
  obtain ⟨hlo, hhi⟩ := abs_dotProduct_e0_div_sqrt_le_one hW
  rw [angleOfAttack_def]
  exact Real.cos_arccos hlo hhi

/-- Constitutive aerodynamic parameters and coefficient functions for a flapping wing: atmospheric
density $\rho$, aerodynamic center chord fraction $\gamma_{ac} : [0, \pi] \to [0, 1]$, lift
coefficient $C_L : [0, \pi] \to \mathbb{R}$, and drag coefficient
$C_D : [0, \pi] \to \mathbb{R}$. -/
@[ext]
structure WingAeroLaw where
  /-- Atmospheric density $\rho$. -/
  rho : ℝ
  /-- Chord-wise aerodynamic center location $\gamma_{ac}(\alpha) \in [0, 1]$. -/
  gammaAC : ℝ → ℝ
  /-- Lift coefficient $C_L(\alpha)$ as a function of angle of attack $\alpha$. -/
  liftCoeff : ℝ → ℝ
  /-- Drag coefficient $C_D(\alpha)$ as a function of angle of attack $\alpha$. -/
  dragCoeff : ℝ → ℝ

/-- State-dependent aerodynamic center $c_{i,r}^f(\mathfrak{g}, \xi) :=
\nu_i(r, \gamma_{ac}(\alpha_{i,r}(\mathfrak{g}, \xi)))$ `\label{eqcif}`. -/
noncomputable def aeroCenter (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  chordPoint w i r (aero.gammaAC (angleOfAttack w geom cfg vel i r))

theorem aeroCenter_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    aeroCenter aero w geom cfg vel i r =
      chordPoint w i r (aero.gammaAC (angleOfAttack w geom cfg vel i r)) := rfl

@[simp, grind =]
theorem aeroCenter_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (a : Fin 3) :
    aeroCenter aero w geom cfg vel i r a =
      chordPoint w i r (aero.gammaAC (angleOfAttack w geom cfg vel i r)) a := rfl

/-- Third coordinate ($b_{iz}$) of `aeroCenter` vanishes identically (`0`). -/
theorem aeroCenter_two (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    aeroCenter aero w geom cfg vel i r 2 = 0 :=
  chordPoint_two w i r _

/-- Effective velocity $\overline{W}_{i,r}^{ac}(\mathfrak{g}, \xi) :=
\overline{W}_{i,r, \gamma_{ac}(\alpha_{i,r})}(\mathfrak{g}, \xi)$ at the aerodynamic center. -/
noncomputable def effectiveAeroCenterVel (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  effectiveVelocity w geom cfg vel i r (aero.gammaAC (angleOfAttack w geom cfg vel i r))

theorem effectiveAeroCenterVel_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    effectiveAeroCenterVel aero w geom cfg vel i r =
      effectiveVelocity w geom cfg vel i r (aero.gammaAC (angleOfAttack w geom cfg vel i r)) :=
  rfl

@[simp, grind =]
theorem effectiveAeroCenterVel_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (a : Fin 3) :
    effectiveAeroCenterVel aero w geom cfg vel i r a =
      effectiveVelocity w geom cfg vel i r (aero.gammaAC (angleOfAttack w geom cfg vel i r)) a :=
  rfl

/-- Second coordinate ($b_{iy}$) of `effectiveAeroCenterVel` vanishes identically (`0`).
-/
theorem effectiveAeroCenterVel_one_eq_zero (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    effectiveAeroCenterVel aero w geom cfg vel i r 1 = 0 :=
  effectiveVelocity_one_eq_zero w geom cfg vel i r _

/-- Infinitesimal span-wise lift density $dL_{i,r}(\mathfrak{g}, \xi)$ in frame $\mathcal{F}_i$:
$$dL_{i,r} = \frac{1}{2} \rho C_L(\alpha_{i,r}) c_i(r) \|\overline{W}_{i,r}^{ac}\|
\mathrm{sign}(\bar{w}_{rx}^i \bar{w}_{rz}^i) (e_2 \times \overline{W}_{i,r}^{ac}).$$ -/
noncomputable def infinitesimalLift (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  ((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
      chordLength w r *
      Real.sqrt
        (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
          effectiveAeroCenterVel aero w geom cfg vel i r) *
      Real.sign
        (effectiveAeroCenterVel aero w geom cfg vel i r 0 *
          effectiveAeroCenterVel aero w geom cfg vel i r 2)) •
    (stdBasis3 1 ⨯₃ effectiveAeroCenterVel aero w geom cfg vel i r)

theorem infinitesimalLift_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalLift aero w geom cfg vel i r =
      ((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
          chordLength w r *
          Real.sqrt
            (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
              effectiveAeroCenterVel aero w geom cfg vel i r) *
          Real.sign
            (effectiveAeroCenterVel aero w geom cfg vel i r 0 *
              effectiveAeroCenterVel aero w geom cfg vel i r 2)) •
        (stdBasis3 1 ⨯₃ effectiveAeroCenterVel aero w geom cfg vel i r) := rfl

@[simp, grind =]
theorem infinitesimalLift_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (a : Fin 3) :
    infinitesimalLift aero w geom cfg vel i r a =
      (((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
          chordLength w r *
          Real.sqrt
            (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
              effectiveAeroCenterVel aero w geom cfg vel i r) *
          Real.sign
            (effectiveAeroCenterVel aero w geom cfg vel i r 0 *
              effectiveAeroCenterVel aero w geom cfg vel i r 2)) •
        (stdBasis3 1 ⨯₃ effectiveAeroCenterVel aero w geom cfg vel i r)) a := rfl

/-- Infinitesimal span-wise drag density $dD_{i,r}(\mathfrak{g}, \xi)$ in frame $\mathcal{F}_i$:
$$dD_{i,r} = -\frac{1}{2} \rho C_D(\alpha_{i,r}) c_i(r) \|\overline{W}_{i,r}^{ac}\|
\overline{W}_{i,r}^{ac}.$$ -/
noncomputable def infinitesimalDrag (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  (-((1 / 2 : ℝ) * aero.rho * aero.dragCoeff (angleOfAttack w geom cfg vel i r) *
      chordLength w r *
      Real.sqrt
        (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
          effectiveAeroCenterVel aero w geom cfg vel i r))) •
    effectiveAeroCenterVel aero w geom cfg vel i r

theorem infinitesimalDrag_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalDrag aero w geom cfg vel i r =
      (-((1 / 2 : ℝ) * aero.rho * aero.dragCoeff (angleOfAttack w geom cfg vel i r) *
          chordLength w r *
          Real.sqrt
            (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
              effectiveAeroCenterVel aero w geom cfg vel i r))) •
        effectiveAeroCenterVel aero w geom cfg vel i r := rfl

@[simp, grind =]
theorem infinitesimalDrag_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (a : Fin 3) :
    infinitesimalDrag aero w geom cfg vel i r a =
      ((-((1 / 2 : ℝ) * aero.rho * aero.dragCoeff (angleOfAttack w geom cfg vel i r) *
          chordLength w r *
          Real.sqrt
            (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
              effectiveAeroCenterVel aero w geom cfg vel i r))) •
        effectiveAeroCenterVel aero w geom cfg vel i r) a := rfl

/-- Infinitesimal span-wise aerodynamic torque density
$dM_{i,r}(\mathfrak{g}, \xi) := c_{i,r}^f(\mathfrak{g}, \xi) \times (dL_{i,r} + dD_{i,r})$
about the wing root in frame $\mathcal{F}_i$. -/
noncomputable def infinitesimalTorque (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  aeroCenter aero w geom cfg vel i r ⨯₃
    (infinitesimalLift aero w geom cfg vel i r + infinitesimalDrag aero w geom cfg vel i r)

theorem infinitesimalTorque_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalTorque aero w geom cfg vel i r =
      aeroCenter aero w geom cfg vel i r ⨯₃
        (infinitesimalLift aero w geom cfg vel i r +
          infinitesimalDrag aero w geom cfg vel i r) := rfl

@[simp, grind =]
theorem infinitesimalTorque_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (a : Fin 3) :
    infinitesimalTorque aero w geom cfg vel i r a =
      (aeroCenter aero w geom cfg vel i r ⨯₃
        (infinitesimalLift aero w geom cfg vel i r +
          infinitesimalDrag aero w geom cfg vel i r)) a := rfl

/-- Splitting of `infinitesimalTorque` into lift-induced and drag-induced moments. -/
theorem infinitesimalTorque_eq_add (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalTorque aero w geom cfg vel i r =
      aeroCenter aero w geom cfg vel i r ⨯₃ infinitesimalLift aero w geom cfg vel i r +
        aeroCenter aero w geom cfg vel i r ⨯₃ infinitesimalDrag aero w geom cfg vel i r := by
  rw [infinitesimalTorque_def, map_add]

/-- Span-wise ($b_{iy}$) component of `infinitesimalLift` vanishes identically. -/
theorem infinitesimalLift_one_eq_zero (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalLift aero w geom cfg vel i r 1 = 0 := by
  simp [infinitesimalLift_apply, PaperLib.Dynamics.crossProduct_apply_one]

/-- Span-wise ($b_{iy}$) component of `infinitesimalDrag` vanishes identically. -/
theorem infinitesimalDrag_one_eq_zero (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalDrag aero w geom cfg vel i r 1 = 0 := by
  rw [infinitesimalDrag_apply, Pi.smul_apply, smul_eq_mul, effectiveAeroCenterVel_one_eq_zero,
    mul_zero]

/-- Orthogonality of infinitesimal lift to the effective aerodynamic-center velocity:
$dL_{i,r} \cdot \overline{W}_{i,r}^{ac} = 0$. -/
theorem infinitesimalLift_dotProduct_effectiveVel_eq_zero (aero : WingAeroLaw)
    (w : WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ) :
    infinitesimalLift aero w geom cfg vel i r ⬝ᵥ
      effectiveAeroCenterVel aero w geom cfg vel i r = 0 := by
  rw [infinitesimalLift_def, smul_dotProduct, dotProduct_cross_right, smul_zero]

/-- Squared Euclidean norm of infinitesimal lift when $\bar{w}_{rx}^i \ne 0$ and
$\bar{w}_{rz}^i \ne 0$:
$$\|dL_{i,r}\|^2 = \left(\frac{1}{2} \rho C_L(\alpha_{i,r}) c_i(r)
\|\overline{W}_{i,r}^{ac}\|^2\right)^2.$$ -/
theorem infinitesimalLift_normSq_eq (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ)
    (hx : effectiveAeroCenterVel aero w geom cfg vel i r 0 ≠ 0)
    (hz : effectiveAeroCenterVel aero w geom cfg vel i r 2 ≠ 0) :
    infinitesimalLift aero w geom cfg vel i r ⬝ᵥ
        infinitesimalLift aero w geom cfg vel i r =
      ((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r *
        (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
          effectiveAeroCenterVel aero w geom cfg vel i r)) ^ 2 := by
  let Wac := effectiveAeroCenterVel aero w geom cfg vel i r
  have hW1 : Wac 1 = 0 := effectiveAeroCenterVel_one_eq_zero aero w geom cfg vel i r
  have hcross : (stdBasis3 1 ⨯₃ Wac) ⬝ᵥ (stdBasis3 1 ⨯₃ Wac) = Wac ⬝ᵥ Wac := by
    simp only [dotProduct, Fin.sum_univ_three, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      stdBasis3_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, hW1]
    ring
  have hsqrt : Real.sqrt (Wac ⬝ᵥ Wac) ^ 2 = Wac ⬝ᵥ Wac :=
    Real.sq_sqrt (Fintype.sum_nonneg fun k ↦ mul_self_nonneg _)
  have hprod : Wac 0 * Wac 2 ≠ 0 := mul_ne_zero hx hz
  have hsign : Real.sign (Wac 0 * Wac 2) ^ 2 = 1 := by
    rcases lt_trichotomy (Wac 0 * Wac 2) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · exact False.elim (hprod hzero)
    · rw [Real.sign_of_pos hpos]; norm_num
  rw [infinitesimalLift_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change _ * (_ * ((stdBasis3 1 ⨯₃ Wac) ⬝ᵥ (stdBasis3 1 ⨯₃ Wac))) = _
  rw [hcross]
  linear_combination
    (((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r) ^ 2 * (Wac ⬝ᵥ Wac) ^ 2) * hsign +
      (((1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r) ^ 2 * Real.sign (Wac 0 * Wac 2) ^ 2 * (Wac ⬝ᵥ Wac)) * hsqrt

/-- Squared Euclidean norm of infinitesimal drag:
$$\|dD_{i,r}\|^2 = \left(\frac{1}{2} \rho C_D(\alpha_{i,r}) c_i(r)
\|\overline{W}_{i,r}^{ac}\|^2\right)^2.$$ -/
theorem infinitesimalDrag_normSq_eq (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    infinitesimalDrag aero w geom cfg vel i r ⬝ᵥ
        infinitesimalDrag aero w geom cfg vel i r =
      ((1 / 2 : ℝ) * aero.rho * aero.dragCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r *
        (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
          effectiveAeroCenterVel aero w geom cfg vel i r)) ^ 2 := by
  let Wac := effectiveAeroCenterVel aero w geom cfg vel i r
  have hsqrt : Real.sqrt (Wac ⬝ᵥ Wac) ^ 2 = Wac ⬝ᵥ Wac :=
    Real.sq_sqrt (Fintype.sum_nonneg fun k ↦ mul_self_nonneg _)
  rw [infinitesimalDrag_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change _ * (_ * (Wac ⬝ᵥ Wac)) = _
  linear_combination
    (((1 / 2 : ℝ) * aero.rho * aero.dragCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r) ^ 2 * (Wac ⬝ᵥ Wac)) * hsqrt

/-- **Four-quadrant lift direction law (Fig. 2)** `\label{fig6}`:
in the $(\bar{w}_{rx}^i, \bar{w}_{rz}^i)$ plane, the lift direction is $+e_2 \times
\overline{W}_{i,r}^{ac}$ when $\bar{w}_{rx}^i$ and $\bar{w}_{rz}^i$ share the same sign
(quadrants 1 and 3) and $-e_2 \times \overline{W}_{i,r}^{ac}$ when they have opposite signs
(quadrants 2 and 4). -/
theorem infinitesimalLift_four_quadrant_sign (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) :
    let Wac := effectiveAeroCenterVel aero w geom cfg vel i r
    let k : ℝ :=
      (1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
        chordLength w r * Real.sqrt (Wac ⬝ᵥ Wac)
    (0 < Wac 0 ∧ 0 < Wac 2 →
      infinitesimalLift aero w geom cfg vel i r = k • (stdBasis3 1 ⨯₃ Wac)) ∧
    (Wac 0 < 0 ∧ 0 < Wac 2 →
      infinitesimalLift aero w geom cfg vel i r = (-k) • (stdBasis3 1 ⨯₃ Wac)) ∧
    (Wac 0 < 0 ∧ Wac 2 < 0 →
      infinitesimalLift aero w geom cfg vel i r = k • (stdBasis3 1 ⨯₃ Wac)) ∧
    (0 < Wac 0 ∧ Wac 2 < 0 →
      infinitesimalLift aero w geom cfg vel i r = (-k) • (stdBasis3 1 ⨯₃ Wac)) := by
  intro Wac k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hz⟩
    rw [infinitesimalLift_def]
    change (k * Real.sign (Wac 0 * Wac 2)) • (stdBasis3 1 ⨯₃ Wac) = _
    rw [Real.sign_of_pos (mul_pos hx hz), mul_one]
  · rintro ⟨hx, hz⟩
    rw [infinitesimalLift_def]
    change (k * Real.sign (Wac 0 * Wac 2)) • (stdBasis3 1 ⨯₃ Wac) = _
    rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hz), mul_neg_one]
  · rintro ⟨hx, hz⟩
    rw [infinitesimalLift_def]
    change (k * Real.sign (Wac 0 * Wac 2)) • (stdBasis3 1 ⨯₃ Wac) = _
    rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hz), mul_one]
  · rintro ⟨hx, hz⟩
    rw [infinitesimalLift_def]
    change (k * Real.sign (Wac 0 * Wac 2)) • (stdBasis3 1 ⨯₃ Wac) = _
    rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hz), mul_neg_one]

private lemma cross_e1_coord_zero (W : Fin 3 → ℝ) : (stdBasis3 1 ⨯₃ W) 0 = W 2 := by
  simp [PaperLib.Dynamics.crossProduct_apply_zero, stdBasis3_one, Matrix.cons_val_one]

private lemma cross_e1_coord_two (W : Fin 3 → ℝ) : (stdBasis3 1 ⨯₃ W) 2 = -W 0 := by
  simp [PaperLib.Dynamics.crossProduct_apply_two, stdBasis3_one, Matrix.cons_val_one]

/-- Coordinate-level sign behavior of `infinitesimalLift` across the four quadrants
when the scalar aerodynamic prefactor $k > 0$: $(dL_{i,r})_x$ has the same sign as $\bar{w}_{rx}^i$
while $(dL_{i,r})_z$ opposes $\bar{w}_{rz}^i$. -/
theorem infinitesimalLift_four_quadrant_coords (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ)
    (hk : 0 < (1 / 2 : ℝ) * aero.rho * aero.liftCoeff (angleOfAttack w geom cfg vel i r) *
      chordLength w r *
      Real.sqrt
        (effectiveAeroCenterVel aero w geom cfg vel i r ⬝ᵥ
          effectiveAeroCenterVel aero w geom cfg vel i r)) :
    let Wac := effectiveAeroCenterVel aero w geom cfg vel i r
    let dL := infinitesimalLift aero w geom cfg vel i r
    (0 < Wac 0 ∧ 0 < Wac 2 → 0 < dL 0 ∧ dL 2 < 0) ∧
    (Wac 0 < 0 ∧ 0 < Wac 2 → dL 0 < 0 ∧ dL 2 < 0) ∧
    (Wac 0 < 0 ∧ Wac 2 < 0 → dL 0 < 0 ∧ 0 < dL 2) ∧
    (0 < Wac 0 ∧ Wac 2 < 0 → 0 < dL 0 ∧ 0 < dL 2) := by
  intro Wac dL
  obtain ⟨hq1, hq2, hq3, hq4⟩ := infinitesimalLift_four_quadrant_sign aero w geom cfg vel i r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    dsimp only [dL]
    rw [hq1 h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cross_e1_coord_zero,
      cross_e1_coord_two]
    exact ⟨mul_pos hk h.2, by nlinarith [h.1]⟩
  · intro h
    dsimp only [dL]
    rw [hq2 h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cross_e1_coord_zero,
      cross_e1_coord_two]
    exact ⟨by nlinarith [h.2], by nlinarith [h.1]⟩
  · intro h
    dsimp only [dL]
    rw [hq3 h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cross_e1_coord_zero,
      cross_e1_coord_two]
    exact ⟨by nlinarith [h.2], by nlinarith [h.1]⟩
  · intro h
    dsimp only [dL]
    rw [hq4 h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cross_e1_coord_zero,
      cross_e1_coord_two]
    exact ⟨by nlinarith [h.2], by nlinarith [h.1]⟩

/-- Total aerodynamic lift $L_i(\mathfrak{g}, \xi) := \int_0^{l_i} dL_{i,r}(\mathfrak{g}, \xi)$
generated on the `i`-th wing `\label{eq10}`. -/
noncomputable def wingLift (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) : Fin 3 → ℝ :=
  ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalLift aero w geom cfg vel i r

theorem wingLift_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) :
    wingLift aero w geom cfg vel i =
      ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalLift aero w geom cfg vel i r := rfl

@[simp, grind =]
theorem wingLift_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (a : Fin 3) :
    wingLift aero w geom cfg vel i a =
      (∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalLift aero w geom cfg vel i r) a := rfl

/-- Total aerodynamic drag $D_i(\mathfrak{g}, \xi) := \int_0^{l_i} dD_{i,r}(\mathfrak{g}, \xi)$
generated on the `i`-th wing `\label{eq11}`. -/
noncomputable def wingDrag (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) : Fin 3 → ℝ :=
  ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalDrag aero w geom cfg vel i r

theorem wingDrag_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) :
    wingDrag aero w geom cfg vel i =
      ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalDrag aero w geom cfg vel i r := rfl

@[simp, grind =]
theorem wingDrag_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (a : Fin 3) :
    wingDrag aero w geom cfg vel i a =
      (∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalDrag aero w geom cfg vel i r) a := rfl

/-- Total resultant aerodynamic force $F_i(\mathfrak{g}, \xi) := L_i(\mathfrak{g}, \xi) +
D_i(\mathfrak{g}, \xi)$ on the `i`-th wing in frame $\mathcal{F}_i$. -/
noncomputable def wingAeroForce (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) : Fin 3 → ℝ :=
  wingLift aero w geom cfg vel i + wingDrag aero w geom cfg vel i

theorem wingAeroForce_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) :
    wingAeroForce aero w geom cfg vel i =
      wingLift aero w geom cfg vel i + wingDrag aero w geom cfg vel i := rfl

@[simp, grind =]
theorem wingAeroForce_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (a : Fin 3) :
    wingAeroForce aero w geom cfg vel i a =
      (wingLift aero w geom cfg vel i + wingDrag aero w geom cfg vel i) a := rfl

/-- Single-integral form of `wingAeroForce` when lift and drag densities are
interval-integrable over `[0, l_i]`. -/
theorem wingAeroForce_eq_integral (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4)
    (hL : IntervalIntegrable (infinitesimalLift aero w geom cfg vel i)
      MeasureTheory.volume 0 (geom.wingLength i))
    (hD : IntervalIntegrable (infinitesimalDrag aero w geom cfg vel i)
      MeasureTheory.volume 0 (geom.wingLength i)) :
    wingAeroForce aero w geom cfg vel i =
      ∫ r in (0 : ℝ)..geom.wingLength i,
        (infinitesimalLift aero w geom cfg vel i r +
          infinitesimalDrag aero w geom cfg vel i r) := by
  rw [wingAeroForce_def, wingLift_def, wingDrag_def, ← intervalIntegral.integral_add hL hD]

/-- Total aerodynamic torque $M_i(\mathfrak{g}, \xi) := \int_0^{l_i} dM_{i,r}(\mathfrak{g}, \xi)$
about the `i`-th wing root in frame $\mathcal{F}_i$ `\label{eq12}`. -/
noncomputable def wingAeroTorque (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) : Fin 3 → ℝ :=
  ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalTorque aero w geom cfg vel i r

theorem wingAeroTorque_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) :
    wingAeroTorque aero w geom cfg vel i =
      ∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalTorque aero w geom cfg vel i r := rfl

@[simp, grind =]
theorem wingAeroTorque_apply (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (a : Fin 3) :
    wingAeroTorque aero w geom cfg vel i a =
      (∫ r in (0 : ℝ)..geom.wingLength i, infinitesimalTorque aero w geom cfg vel i r) a := rfl

/-- Decomposition of `wingAeroTorque` into integrated lift torque and integrated drag
torque when both moment densities are interval-integrable over `[0, l_i]`. -/
theorem wingAeroTorque_eq_add (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4)
    (hL : IntervalIntegrable
      (fun r ↦ aeroCenter aero w geom cfg vel i r ⨯₃
        infinitesimalLift aero w geom cfg vel i r)
      MeasureTheory.volume 0 (geom.wingLength i))
    (hD : IntervalIntegrable
      (fun r ↦ aeroCenter aero w geom cfg vel i r ⨯₃
        infinitesimalDrag aero w geom cfg vel i r)
      MeasureTheory.volume 0 (geom.wingLength i)) :
    wingAeroTorque aero w geom cfg vel i =
      (∫ r in (0 : ℝ)..geom.wingLength i,
        aeroCenter aero w geom cfg vel i r ⨯₃ infinitesimalLift aero w geom cfg vel i r) +
      (∫ r in (0 : ℝ)..geom.wingLength i,
        aeroCenter aero w geom cfg vel i r ⨯₃ infinitesimalDrag aero w geom cfg vel i r) := by
  simp_rw [wingAeroTorque_def, infinitesimalTorque_eq_add]
  exact intervalIntegral.integral_add hL hD

end AerodynamicForces

/-! ### 4. Concrete Non-Triviality Witnesses -/

section Witnesses

private def witnessContour : WingPolynomialContour where
  degree := 1
  leCoeff := ![0.005, 0.001]
  teCoeff := ![-0.005, 0.001]

private def witnessGeometry : OrnithopterGeometry where
  mu := ![![0.003, 0.004, 0], ![0.003, -0.004, 0], ![-0.003, 0.004, 0], ![-0.003, -0.004, 0]]
  kappa := ![![0, 0.005, 0], ![0, -0.005, 0], ![0, 0.006, 0], ![0, -0.006, 0]]
  wingLength := ![0.02, 0.02, 0.025, 0.025]

private def witnessIdentityConfig : MultibodyConfig where
  body := ⟨0, 1⟩
  wings := ⟨fun _ ↦ 1⟩

private noncomputable def witnessAeroLaw : WingAeroLaw where
  rho := 1.225
  gammaAC := fun _ ↦ 1 / 4
  liftCoeff := fun _ ↦ 1
  dragCoeff := fun _ ↦ 1 / 2

private def witnessTransVel (wx wy wz : ℝ) : MultibodyVelocity where
  body := ⟨![wx, wy, wz], 0⟩
  wings := ⟨fun _ ↦ 0⟩

private lemma witness_effectiveVelocity_trans (w : WingPolynomialContour)
    (wx wy wz r gamma : ℝ) :
    effectiveVelocity w witnessGeometry witnessIdentityConfig (witnessTransVel wx wy wz) 0
      r gamma = ![wx, 0, wz] := by
  rw [effectiveVelocity_eq_vec]
  ext k
  fin_cases k <;>
    simp [witnessGeometry, witnessIdentityConfig, witnessTransVel, chordVelocity_apply]

/-- Positive non-triviality witness for `chordVelocity`: under forward flight and
flapping angular velocity, the chord velocity is nonzero. -/
theorem chordVelocity_nonzero_witness :
    ∃ (w : WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
      (vel : MultibodyVelocity) (i : Fin 4) (r gamma : ℝ),
      chordVelocity w geom cfg vel i r gamma = ![2, 0, -0.0005] ∧
        chordVelocity w geom cfg vel i r gamma ≠ 0 := by
  let vel : MultibodyVelocity :=
    { body := ⟨![2, 0, 0], 0⟩, wings := ⟨![![0, 50, 0], 0, 0, 0]⟩ }
  refine ⟨witnessContour, witnessGeometry, witnessIdentityConfig, vel, 0, 0.01, 1 / 2, ?_⟩
  have hval :
      chordVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) =
        ![2, 0, -0.0005] := by
    ext k
    fin_cases k <;>
      simp [witnessContour, witnessGeometry, witnessIdentityConfig, vel, chordVelocity_apply,
        chordPoint_apply, leadingEdge_apply, trailingEdge_apply, chordLength_apply,
        wingSpanSign_apply, PaperLib.Dynamics.crossProduct_apply_zero,
        PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
        Fin.sum_univ_two];
      norm_num
  refine ⟨hval, fun hzero ↦ ?_⟩
  have h0 := congrFun hval 0
  rw [hzero] at h0
  norm_num at h0

/-- Non-triviality witness for `angleOfAttack`: projecting a 3D chord velocity
`![1, 3, 1]` onto the $b_{ix}$–$b_{iz}$ plane annihilates the span-wise component `3` and yields
an exact angle of attack $\alpha_{0,r} = \pi / 4 \in [0, \pi]$. -/
theorem angleOfAttack_pi_div_four_witness :
    ∃ (w : WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
      (vel : MultibodyVelocity) (i : Fin 4) (r : ℝ),
      effectiveVelocity w geom cfg vel i r (1 / 2) = ![1, 0, 1] ∧
        angleOfAttack w geom cfg vel i r = Real.pi / 4 ∧
        angleOfAttack w geom cfg vel i r ∈ Set.Icc 0 Real.pi := by
  let vel := witnessTransVel 1 3 1
  refine ⟨witnessContour, witnessGeometry, witnessIdentityConfig, vel, 0, 0.01, ?_⟩
  have hW :
      effectiveVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) =
        ![1, 0, 1] :=
    witness_effectiveVelocity_trans witnessContour 1 3 1 0.01 (1 / 2)
  have hWne :
      effectiveVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) ≠
        0 := by
    intro h
    have h0 := congrFun hW 0
    rw [h] at h0
    norm_num at h0
  have hdot0 :
      stdBasis3 0 ⬝ᵥ
        effectiveVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) =
        1 := by
    rw [hW]
    simp [dotProduct, Fin.sum_univ_three]
  have hdotSelf :
      effectiveVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) ⬝ᵥ
        effectiveVelocity witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 (1 / 2) =
        2 := by
    rw [hW]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  have hα :
      angleOfAttack witnessContour witnessGeometry witnessIdentityConfig vel 0 0.01 =
        Real.pi / 4 := by
    rw [angleOfAttack_def, hdot0, hdotSelf]
    have hcos : (1 : ℝ) / Real.sqrt 2 = Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨hW, hα, angleOfAttack_mem_Icc _ _ _ _ _ _ hWne⟩

/-- Four-quadrant witness for `infinitesimalLift`: instantiating velocities in all four
quadrants of the $(\bar{w}_{rx}^i, \bar{w}_{rz}^i)$ plane produces strict sign reversal across
quadrants. -/
theorem infinitesimalLift_four_quadrants_witness :
    ∃ (aero : WingAeroLaw) (w : WingPolynomialContour) (geom : OrnithopterGeometry)
      (cfg : MultibodyConfig) (v₁ v₂ v₃ v₄ : MultibodyVelocity) (i : Fin 4) (r : ℝ),
      (0 < infinitesimalLift aero w geom cfg v₁ i r 0 ∧
        infinitesimalLift aero w geom cfg v₁ i r 2 < 0) ∧
      (infinitesimalLift aero w geom cfg v₂ i r 0 < 0 ∧
        infinitesimalLift aero w geom cfg v₂ i r 2 < 0) ∧
      (infinitesimalLift aero w geom cfg v₃ i r 0 < 0 ∧
        0 < infinitesimalLift aero w geom cfg v₃ i r 2) ∧
      (0 < infinitesimalLift aero w geom cfg v₄ i r 0 ∧
        0 < infinitesimalLift aero w geom cfg v₄ i r 2) := by
  refine ⟨witnessAeroLaw, witnessContour, witnessGeometry, witnessIdentityConfig,
    witnessTransVel 1 0 1, witnessTransVel (-1) 0 1, witnessTransVel (-1) 0 (-1),
    witnessTransVel 1 0 (-1), 0, 0.01, ?_⟩
  have hW : ∀ wx wz,
      effectiveAeroCenterVel witnessAeroLaw witnessContour witnessGeometry witnessIdentityConfig
        (witnessTransVel wx 0 wz) 0 0.01 = ![wx, 0, wz] :=
    fun wx wz ↦ witness_effectiveVelocity_trans witnessContour wx 0 wz 0.01 _
  have hchord : chordLength witnessContour 0.01 = 0.01 := by
    simp [witnessContour, chordLength_apply, leadingEdge_apply, trailingEdge_apply,
      Fin.sum_univ_two]
    norm_num
  have hk : ∀ wx wz : ℝ, wx ≠ 0 → wz ≠ 0 →
      0 < (1 / 2 : ℝ) * witnessAeroLaw.rho *
        witnessAeroLaw.liftCoeff
          (angleOfAttack witnessContour witnessGeometry witnessIdentityConfig
            (witnessTransVel wx 0 wz) 0 0.01) *
        chordLength witnessContour 0.01 *
        Real.sqrt
          (effectiveAeroCenterVel witnessAeroLaw witnessContour witnessGeometry
            witnessIdentityConfig (witnessTransVel wx 0 wz) 0 0.01 ⬝ᵥ
            effectiveAeroCenterVel witnessAeroLaw witnessContour witnessGeometry
              witnessIdentityConfig (witnessTransVel wx 0 wz) 0 0.01) := by
    intro wx wz hwx _
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) * witnessAeroLaw.rho *
        witnessAeroLaw.liftCoeff
          (angleOfAttack witnessContour witnessGeometry witnessIdentityConfig
            (witnessTransVel wx 0 wz) 0 0.01) *
        chordLength witnessContour 0.01 := by
      rw [hchord]
      norm_num [witnessAeroLaw]
    have hdot :
        0 < effectiveAeroCenterVel witnessAeroLaw witnessContour witnessGeometry
          witnessIdentityConfig (witnessTransVel wx 0 wz) 0 0.01 ⬝ᵥ
          effectiveAeroCenterVel witnessAeroLaw witnessContour witnessGeometry
            witnessIdentityConfig (witnessTransVel wx 0 wz) 0 0.01 := by
      rw [hW wx wz]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, mul_zero, add_zero]
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hwx) (mul_self_nonneg wz)
    exact mul_pos h1 (Real.sqrt_pos.mpr hdot)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq := (infinitesimalLift_four_quadrant_coords witnessAeroLaw witnessContour witnessGeometry
      witnessIdentityConfig (witnessTransVel 1 0 1) 0 0.01 (hk 1 1 one_ne_zero one_ne_zero)).1
    rw [hW 1 1] at hq
    exact hq ⟨zero_lt_one, zero_lt_one⟩
  · have hq := (infinitesimalLift_four_quadrant_coords witnessAeroLaw witnessContour witnessGeometry
      witnessIdentityConfig (witnessTransVel (-1) 0 1) 0 0.01
      (hk (-1) 1 (by norm_num) one_ne_zero)).2.1
    rw [hW (-1) 1] at hq
    exact hq ⟨by norm_num, zero_lt_one⟩
  · have hq := (infinitesimalLift_four_quadrant_coords witnessAeroLaw witnessContour witnessGeometry
      witnessIdentityConfig (witnessTransVel (-1) 0 (-1)) 0 0.01
      (hk (-1) (-1) (by norm_num) (by norm_num))).2.2.1
    rw [hW (-1) (-1)] at hq
    exact hq ⟨by norm_num, by norm_num⟩
  · have hq := (infinitesimalLift_four_quadrant_coords witnessAeroLaw witnessContour witnessGeometry
      witnessIdentityConfig (witnessTransVel 1 0 (-1)) 0 0.01
      (hk 1 (-1) one_ne_zero (by norm_num))).2.2.2
    rw [hW 1 (-1)] at hq
    exact hq ⟨zero_lt_one, by norm_num⟩

/-- Integrated aerodynamic lift, drag, force, and root torque witness on a uniform rectangular
wing in steady forward flight: `wingLift`, `wingDrag`, and `wingAeroTorque` are nonvanishing
with physically expected signs and positive wing spans. -/
theorem wingAeroForce_and_torque_witness :
    ∃ (aero : WingAeroLaw) (w : WingPolynomialContour) (geom : OrnithopterGeometry)
      (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4),
      (∀ j, 0 < geom.wingLength j) ∧
        wingLift aero w geom cfg vel i 2 < 0 ∧
        wingDrag aero w geom cfg vel i 0 < 0 ∧
        wingAeroTorque aero w geom cfg vel i 0 < 0 := by
  let rectWing : WingPolynomialContour :=
    { degree := 0, leCoeff := ![0.005], teCoeff := ![-0.005] }
  let vel := witnessTransVel 1 0 1
  have hW : ∀ r,
      effectiveAeroCenterVel witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 r =
        ![1, 0, 1] :=
    fun r ↦ witness_effectiveVelocity_trans rectWing 1 0 1 r _
  have hchord : ∀ r, chordLength rectWing r = 0.01 := by
    intro r
    simp [rectWing, chordLength_apply, leadingEdge_apply, trailingEdge_apply]
    norm_num
  have hdot : (![1, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 1] = 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  have hLconst : ∀ r,
      infinitesimalLift witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 r =
        ((1 / 2 : ℝ) * 1.225 * 1 * 0.01 * Real.sqrt 2) • ![1, 0, -1] := by
    intro r
    rw [infinitesimalLift_def, hW r, hchord r, hdot]
    have hsign : Real.sign ((1 : ℝ) * 1) = 1 := Real.sign_of_pos (by norm_num)
    have hcross : stdBasis3 1 ⨯₃ (![1, 0, 1] : Fin 3 → ℝ) = ![1, 0, -1] := by
      ext k
      fin_cases k <;>
        simp [PaperLib.Dynamics.crossProduct_apply_zero, PaperLib.Dynamics.crossProduct_apply_one,
          PaperLib.Dynamics.crossProduct_apply_two]
    simp only [witnessAeroLaw, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, Real.sign_one, hcross]
  have hDconst : ∀ r,
      infinitesimalDrag witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 r =
        (-((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)) • ![1, 0, 1] := by
    intro r
    rw [infinitesimalDrag_def, hW r, hchord r, hdot]
    simp only [witnessAeroLaw]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨witnessAeroLaw, rectWing, witnessGeometry, witnessIdentityConfig, vel, 0, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [witnessGeometry]
  · have hLval :
        wingLift witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 =
          (0.02 : ℝ) • (((1 / 2 : ℝ) * 1.225 * 1 * 0.01 * Real.sqrt 2) • ![1, 0, -1]) := by
      simp_rw [wingLift_def, hLconst, intervalIntegral.integral_const, sub_zero, witnessGeometry,
        Matrix.cons_val_zero]
    simp only [hLval, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    nlinarith
  · have hDval :
        wingDrag witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 =
          (0.02 : ℝ) • ((-((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)) • ![1, 0, 1]) := by
      simp_rw [wingDrag_def, hDconst, intervalIntegral.integral_const, sub_zero, witnessGeometry,
        Matrix.cons_val_zero]
    simp only [hDval, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    nlinarith
  · let v₀ : Fin 3 → ℝ :=
      ![-((1 / 2 : ℝ) * 1.225 * (3 / 2) * 0.01 * Real.sqrt 2),
        0,
        -((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)]
    let v₁ : Fin 3 → ℝ := ![0, 0.0025 * ((1 / 2 : ℝ) * 1.225 * (3 / 2) * 0.01 * Real.sqrt 2), 0]
    have hMfn : ∀ r,
        infinitesimalTorque witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 r =
          r • v₀ + v₁ := by
      intro r
      rw [infinitesimalTorque_def, hLconst r, hDconst r]
      have hac :
          aeroCenter witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 r =
            ![0.0025, r, 0] := by
        rw [aeroCenter_def, chordPoint_def]
        ext k
        fin_cases k
        · simp [witnessAeroLaw, rectWing]
          norm_num
        · simp [witnessAeroLaw, rectWing]
        · simp
      rw [hac]
      ext k
      fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v₀, v₁,
          PaperLib.Dynamics.crossProduct_apply_zero, PaperLib.Dynamics.crossProduct_apply_one,
          PaperLib.Dynamics.crossProduct_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] <;>
        ring
    have hMval :
        wingAeroTorque witnessAeroLaw rectWing witnessGeometry witnessIdentityConfig vel 0 =
          (((0.02 : ℝ) ^ 2 - 0 ^ 2) / 2) • v₀ + (0.02 : ℝ) • v₁ := by
      have hlen : witnessGeometry.wingLength 0 = 0.02 := by simp [witnessGeometry]
      simp_rw [wingAeroTorque_def, hMfn, hlen]
      have hi1 : IntervalIntegrable (fun r : ℝ ↦ r • v₀) MeasureTheory.volume 0 0.02 :=
        (continuous_id.smul continuous_const).intervalIntegrable 0 0.02
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ v₁) MeasureTheory.volume 0 0.02 :=
        continuous_const.intervalIntegrable 0 0.02
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
        integral_id, intervalIntegral.integral_const, sub_zero]
    simp only [hMval, v₀, v₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    nlinarith

end Witnesses

end Papers.arxiv_2301_03187
