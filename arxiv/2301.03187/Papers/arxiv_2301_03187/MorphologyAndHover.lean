module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.Aerodynamics
public import Papers.arxiv_2301_03187.Energies

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dragonfly Morphology, Wing Contours, Constitutive Aerodynamics, and Near-Hover Setup

Formalizes the physical dragonfly morphological parameters, degree-7 wing-contour polynomials,
constitutive aerodynamic coefficient laws, near-hover trajectory optimization cost, harmonic body
pitching kinematics, and optimized hover parameters from Section 7 (`\label{sec7}`, Fig. 6
`\label{fig22}`, Table 2 `\label{tab2}`) and Appendix E (Table 3 `\label{tab:morphology}`) of
`arXiv:2301.03187v2`, proved under standard Lean axioms.

## Main declarations

- **Morphology & mass-matrix positive definiteness**:
  `dragonflyGeometry`, `dragonflyWingInertia`, `dragonflyInertiaParams`,
  `dragonflyGeometry_wingLength_pos`, `dragonflyInertiaParams_bodyMass_pos`,
  `dragonflyInertiaParams_wingMass_pos`, `dragonflyInertiaParams_bodyInertia_posDef`,
  `dragonflyInertiaParams_wingInertia_posDef`, `dragonflyInertiaParams_wingInertiaCOM_posDef`,
  `dragonfly_massMatrix_posDef`.
- **Wing contour polynomials**: `dragonflyForeWingContour`,
  `dragonflyHindWingContour`, `dragonflyWingContour`,
  `natDegree_leadingEdgePoly_dragonflyForeWingContour`,
  `natDegree_leadingEdgePoly_dragonflyHindWingContour`.
- **Constitutive aerodynamic law**: `dragonflyGammaAC`, `dragonflyAlphaDeg`,
  `dragonflyCL`, `dragonflyCD`, `dragonflyAeroLaw`, `dragonflyGammaAC_mem_Icc`,
  `dragonflyGammaAC_angleOfAttack_mem_Icc`, `dragonflyAlphaDeg_pi_sub`,
  `dragonflyAlphaDeg_mem_Icc`, `dragonflyCL_pi_sub`, `dragonflyCD_pi_sub`,
  `dragonflyCL_mem_Icc`, `dragonflyCL_pi_div_six_ge`, `dragonflyCL_pi_div_four_ge`,
  `dragonflyCD_mem_Icc`, `dragonflyCD_pos`.
- **Near-hover cost, body pitching kinematics, & optimized parameters**: `hoverRefPos`,
  `hoverCost`, `hoverCost_eq_integral`, `hoverCost_nonneg`,
  `hoverCost_eq_zero_at_ref`, `bodyPitchAngle`, `hasDerivAt_bodyPitchAngle`, `bodyPitchAttitude`,
  `bodyPitchAttitude_eq_rodrigues`, `bodyPitchAttitude_eq_exp`, `hasDerivAt_bodyPitchAttitude`,
  `bodyAngularVel_bodyPitchAttitude`, `bodyAngularVel_bodyPitchAttitude_matrixEntryDeriv`,
  `dragonflyForeWingHoverParams`, `dragonflyHindWingHoverParams`,
  `dragonflyOptimizedHoverParams`, `dragonflyHoverPhiBm`, `dragonflyHoverPhiBa`,
  `dragonflyHoverPhiB0`, `dragonflyHoverBodyPitchAngle`, `dragonflyHoverBodyPitchAttitude`,
  `dragonflyOptimizedHoverParams_admissible`, `hoverCost_pos_witness`.

## Source correspondence

From `main.tex` (`arXiv:2301.03187v2`):
- Table 3 & Appendix E (`\label{tab:morphology}`, lines 960–1031):
  `dragonflyGeometry`, `dragonflyWingInertia`, `dragonflyInertiaParams`,
  `dragonflyInertiaParams_bodyInertia_posDef`, `dragonflyInertiaParams_wingInertia_posDef`,
  `dragonflyInertiaParams_wingInertiaCOM_posDef`, `dragonfly_massMatrix_posDef`.
- Section 7, Fig. 6 (`\label{sec7}`, lines 607–642): `dragonflyForeWingContour`,
  `dragonflyHindWingContour`, `dragonflyWingContour`.
- Section 7 (`\label{sec7}`, lines 644–655): `dragonflyGammaAC`, `dragonflyAlphaDeg`,
  `dragonflyCL`, `dragonflyCD`, `dragonflyAeroLaw`, `dragonflyGammaAC_mem_Icc`,
  `dragonflyAlphaDeg_mem_Icc`.
- Section 7 & Table 2 (`\label{sec7}`, lines 662–704): `hoverRefPos`, `hoverCost`,
  `hoverCost_nonneg`, `bodyPitchAngle`, `bodyPitchAttitude`, `bodyPitchAttitude_eq_rodrigues`,
  `bodyAngularVel_bodyPitchAttitude`, `dragonflyOptimizedHoverParams`, `dragonflyHoverPhiBm`,
  `dragonflyHoverPhiBa`, `dragonflyHoverPhiB0`, `dragonflyHoverBodyPitchAngle`,
  `dragonflyHoverBodyPitchAttitude`.

## Implementation notes

In Section 7 (`main.tex`, lines 651–654), the empirical Dickinson et al. lift and drag laws
$C_L(\alpha_{i,r}) = 0.225 + 1.58\sin(2.13\overline{\alpha}_{i,r}^\circ - 7.20)$ and
$C_D(\alpha_{i,r}) = 1.92 - 1.55\cos(2.04\overline{\alpha}_{i,r}^\circ - 9.82)$ pass degree-valued
arguments via $\overline{\alpha}_{i,r}^\circ$. Because `Real.sin` and `Real.cos` in Lean take
radians, `dragonflyCL` and `dragonflyCD` convert the degree arguments by `* Real.pi / 180`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open scoped Matrix intervalIntegral

/-! ### 1. Dragonfly Morphology and System Mass Matrix Positive Definiteness -/

section DragonflyMorphology

/-- Morphological geometry of the dragonfly ornithopter ($\mu_i$, $\kappa_i$, $l_i$ in meters). -/
noncomputable def dragonflyGeometry : OrnithopterGeometry :=
  { mu := ![![2.71e-3, 3.8e-3, 0], ![2.71e-3, -3.8e-3, 0],
            ![-2.71e-3, 3.8e-3, 0], ![-2.71e-3, -3.8e-3, 0]]
    kappa := ![![7.978e-3, 4.975e-3, 0], ![7.978e-3, -4.975e-3, 0],
               ![1.175e-3, 5.89e-3, 0], ![1.175e-3, -5.89e-3, 0]]
    wingLength := ![0.0185, 0.0185, 0.025, 0.025] }
theorem dragonflyGeometry_def : dragonflyGeometry =
    { mu := ![![2.71e-3, 3.8e-3, 0], ![2.71e-3, -3.8e-3, 0],
              ![-2.71e-3, 3.8e-3, 0], ![-2.71e-3, -3.8e-3, 0]]
      kappa := ![![7.978e-3, 4.975e-3, 0], ![7.978e-3, -4.975e-3, 0],
                 ![1.175e-3, 5.89e-3, 0], ![1.175e-3, -5.89e-3, 0]]
      wingLength := ![0.0185, 0.0185, 0.025, 0.025] } := by rfl
@[simp, grind =] theorem dragonflyGeometry_mu_apply (i : Fin 4) (a : Fin 3) :
    dragonflyGeometry.mu i a =
      (![![2.71e-3, 3.8e-3, 0], ![2.71e-3, -3.8e-3, 0],
         ![-2.71e-3, 3.8e-3, 0], ![-2.71e-3, -3.8e-3, 0]] : Fin 4 → Fin 3 → ℝ) i a := by rfl
@[simp, grind =] theorem dragonflyGeometry_kappa_apply (i : Fin 4) (a : Fin 3) :
    dragonflyGeometry.kappa i a =
      (![![7.978e-3, 4.975e-3, 0], ![7.978e-3, -4.975e-3, 0],
         ![1.175e-3, 5.89e-3, 0], ![1.175e-3, -5.89e-3, 0]] : Fin 4 → Fin 3 → ℝ) i a := by rfl
@[simp, grind =] theorem dragonflyGeometry_wingLength_apply (i : Fin 4) :
    dragonflyGeometry.wingLength i = (![0.0185, 0.0185, 0.025, 0.025] : Fin 4 → ℝ) i := by rfl

/-- Strict positivity of every dragonfly wing span $l_i > 0$. -/
theorem dragonflyGeometry_wingLength_pos (i : Fin 4) : 0 < dragonflyGeometry.wingLength i := by
  fin_cases i <;> norm_num

/-- Joint-frame inertia tensor $J_i$ of the `i`-th dragonfly wing with span-wise chirality
factor $(-1)^{i+1}$ (`wingSpanSign i`). -/
noncomputable def dragonflyWingInertia (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1e-3 : ℝ) • Matrix.of fun r c : Fin 3 ↦
    if i.val < 2 then
      match r, c with
      | 0, 0 => 0.2303 | 0, 1 => wingSpanSign i * 0.1902
      | 1, 0 => wingSpanSign i * 0.1902 | 1, 1 => 0.1731 | 2, 2 => 0.4034 | _, _ => 0
    else
      match r, c with
      | 0, 0 => 0.4164 | 0, 1 => wingSpanSign i * 0.0693
      | 1, 0 => wingSpanSign i * 0.0693 | 1, 1 => 0.0326 | 2, 2 => 0.4489 | _, _ => 0
theorem dragonflyWingInertia_def : dragonflyWingInertia = fun i ↦
    (1e-3 : ℝ) • Matrix.of fun r c : Fin 3 ↦
      if i.val < 2 then
        match r, c with
        | 0, 0 => 0.2303 | 0, 1 => wingSpanSign i * 0.1902
        | 1, 0 => wingSpanSign i * 0.1902 | 1, 1 => 0.1731 | 2, 2 => 0.4034 | _, _ => 0
      else
        match r, c with
        | 0, 0 => 0.4164 | 0, 1 => wingSpanSign i * 0.0693
        | 1, 0 => wingSpanSign i * 0.0693 | 1, 1 => 0.0326 | 2, 2 => 0.4489 | _, _ => 0 := by rfl
@[simp, grind =] theorem dragonflyWingInertia_apply (i : Fin 4) (r c : Fin 3) :
    dragonflyWingInertia i r c = (1e-3 : ℝ) *
      (if i.val < 2 then
        match r, c with
        | 0, 0 => 0.2303 | 0, 1 => wingSpanSign i * 0.1902
        | 1, 0 => wingSpanSign i * 0.1902 | 1, 1 => 0.1731 | 2, 2 => 0.4034 | _, _ => 0
      else
        match r, c with
        | 0, 0 => 0.4164 | 0, 1 => wingSpanSign i * 0.0693
        | 1, 0 => wingSpanSign i * 0.0693 | 1, 1 => 0.0326 | 2, 2 => 0.4489 | _, _ => 0) := by rfl

/-- Mass, inertia, and gravitational parameters of the five-body dragonfly model. -/
noncomputable def dragonflyInertiaParams : BodyInertiaParams :=
  { bodyMass := 5.4483e-5, wingMass := ![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6],
    bodyInertia := (1e-8 : ℝ) • Matrix.diagonal ![0.0109, 0.2847, 0.2847],
    wingInertia := dragonflyWingInertia, gravity := 9.81 }
theorem dragonflyInertiaParams_def : dragonflyInertiaParams =
    { bodyMass := 5.4483e-5, wingMass := ![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6],
      bodyInertia := (1e-8 : ℝ) • Matrix.diagonal ![0.0109, 0.2847, 0.2847],
      wingInertia := dragonflyWingInertia, gravity := 9.81 } := by rfl
@[simp, grind =] theorem dragonflyInertiaParams_bodyMass :
    dragonflyInertiaParams.bodyMass = 5.4483e-5 := by rfl
@[simp, grind =] theorem dragonflyInertiaParams_wingMass_apply (i : Fin 4) :
    dragonflyInertiaParams.wingMass i =
      (![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6] : Fin 4 → ℝ) i := by rfl
@[simp, grind =] theorem dragonflyInertiaParams_bodyInertia :
    dragonflyInertiaParams.bodyInertia =
      (1e-8 : ℝ) • Matrix.diagonal ![0.0109, 0.2847, 0.2847] := by rfl
@[simp, grind =] theorem dragonflyInertiaParams_wingInertia_apply (i : Fin 4) :
    dragonflyInertiaParams.wingInertia i = dragonflyWingInertia i := by rfl
@[simp, grind =] theorem dragonflyInertiaParams_gravity :
    dragonflyInertiaParams.gravity = 9.81 := by rfl

/-- Strict positivity of the dragonfly main-body mass $m_B > 0$. -/
theorem dragonflyInertiaParams_bodyMass_pos : 0 < dragonflyInertiaParams.bodyMass := by norm_num

/-- Strict positivity of every dragonfly wing mass $m_i > 0$. -/
theorem dragonflyInertiaParams_wingMass_pos (i : Fin 4) :
    0 < dragonflyInertiaParams.wingMass i := by fin_cases i <;> norm_num

private lemma posDef_of_block2x2_and_diag {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : M 1 0 = M 0 1) (h02 : M 0 2 = 0) (h20 : M 2 0 = 0) (h12 : M 1 2 = 0)
    (h21 : M 2 1 = 0) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) (h22 : 0 < M 2 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h02, h20, h12, h21]
  · simp only [star_trivial]
    have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 +
          M 0 0 * M 2 2 * x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, h10, h02, h20, h12,
        h21]
      ring
    have hpos_prod : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
      rw [hquad]
      by_cases hx2 : x 2 = 0
      · by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := by intro hx0; apply hx; ext k; fin_cases k <;> assumption
          have hsq : 0 < (M 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
          simp only [hx1, hx2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          linarith
        · have h1 : 0 < (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 :=
            mul_pos hdet (sq_pos_of_ne_zero hx1)
          linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1),
            show 0 ≤ M 0 0 * M 2 2 * x 2 ^ 2 by positivity]
      · have h2 : 0 < M 0 0 * M 2 2 * x 2 ^ 2 := mul_pos (mul_pos h00 h22) (sq_pos_of_ne_zero hx2)
        linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), mul_nonneg hdet.le (sq_nonneg (x 1))]
    nlinarith

/-- Positive definiteness of the dragonfly main-body inertia matrix $J_B$. -/
theorem dragonflyInertiaParams_bodyInertia_posDef : dragonflyInertiaParams.bodyInertia.PosDef := by
  refine posDef_of_block2x2_and_diag ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Positive definiteness of every dragonfly wing joint-frame inertia matrix $J_i$. -/
theorem dragonflyInertiaParams_wingInertia_posDef (i : Fin 4) :
    (dragonflyInertiaParams.wingInertia i).PosDef := by
  fin_cases i <;> (refine posDef_of_block2x2_and_diag ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num)

/-- Positive definiteness of every dragonfly wing center-of-mass inertia matrix
$J_i^{\mathrm{COM}} = J_i + m_i \hat{\kappa}_i^2$. -/
theorem dragonflyInertiaParams_wingInertiaCOM_posDef (i : Fin 4) :
    (wingInertiaCOM dragonflyInertiaParams dragonflyGeometry i).PosDef := by
  fin_cases i <;>
    (refine posDef_of_block2x2_and_diag ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [pow_two, TauCeti.crossProductMatrix_apply] <;> norm_num)

/-- **Positive definiteness of the $18 \times 18$ dragonfly generalized inertia matrix**:
for every configuration $\mathfrak{g}$, `massMatrix dragonflyInertiaParams dragonflyGeometry cfg`
is positive definite. -/
theorem dragonfly_massMatrix_posDef (cfg : MultibodyConfig) :
    (massMatrix dragonflyInertiaParams dragonflyGeometry cfg).PosDef :=
  massMatrix_posDef dragonflyInertiaParams dragonflyGeometry cfg
    dragonflyInertiaParams_bodyMass_pos dragonflyInertiaParams_wingMass_pos
    dragonflyInertiaParams_bodyInertia_posDef dragonflyInertiaParams_wingInertiaCOM_posDef

end DragonflyMorphology

/-! ### 2. Degree-7 Wing Contour Polynomials -/

section WingContours

/-- Fitted degree-7 polynomial contour parameters $(\lambda_{1j}^{LE}, \lambda_{1j}^{TE})_{j=0}^7$
for the dragonfly fore-wings ($i \in \{0, 1\}$). -/
@[expose] noncomputable def dragonflyForeWingContour : WingPolynomialContour :=
  { degree := 7
    leCoeff := ![-0.873, 5.648, -13.85, 15.16, -6.111, -0.579, 1.789, 0.122]
    teCoeff := ![2.133, -12.12, 26.20, -26.25, -11.47, -0.728, -0.429, -0.096] }
theorem dragonflyForeWingContour_def : dragonflyForeWingContour =
    { degree := 7
      leCoeff := ![-0.873, 5.648, -13.85, 15.16, -6.111, -0.579, 1.789, 0.122]
      teCoeff := ![2.133, -12.12, 26.20, -26.25, -11.47, -0.728, -0.429, -0.096] } := by rfl
@[simp, grind =] theorem dragonflyForeWingContour_degree :
    dragonflyForeWingContour.degree = 7 := by rfl
@[simp, grind =] theorem dragonflyForeWingContour_leCoeff_apply
    (j : Fin (dragonflyForeWingContour.degree + 1)) : dragonflyForeWingContour.leCoeff j =
      (![-0.873, 5.648, -13.85, 15.16, -6.111, -0.579, 1.789, 0.122] : Fin 8 → ℝ) j := by rfl
@[simp, grind =] theorem dragonflyForeWingContour_teCoeff_apply
    (j : Fin (dragonflyForeWingContour.degree + 1)) : dragonflyForeWingContour.teCoeff j =
      (![2.133, -12.12, 26.20, -26.25, -11.47, -0.728, -0.429, -0.096] : Fin 8 → ℝ) j := by rfl

/-- Fitted degree-7 polynomial contour parameters $(\lambda_{3j}^{LE}, \lambda_{3j}^{TE})_{j=0}^7$
for the dragonfly hind-wings ($i \in \{2, 3\}$). -/
@[expose] noncomputable def dragonflyHindWingContour : WingPolynomialContour :=
  { degree := 7
    leCoeff := ![-0.214, 1.8389, -6.153, 9.981, -7.857, 2.625, 0.051, 0.140]
    teCoeff := ![0.183, -1.372, 3.574, -3.016, -2.210, 5.627, -3.164, -0.082] }
theorem dragonflyHindWingContour_def : dragonflyHindWingContour =
    { degree := 7
      leCoeff := ![-0.214, 1.8389, -6.153, 9.981, -7.857, 2.625, 0.051, 0.140]
      teCoeff := ![0.183, -1.372, 3.574, -3.016, -2.210, 5.627, -3.164, -0.082] } := by rfl
@[simp, grind =] theorem dragonflyHindWingContour_degree :
    dragonflyHindWingContour.degree = 7 := by rfl
@[simp, grind =] theorem dragonflyHindWingContour_leCoeff_apply
    (j : Fin (dragonflyHindWingContour.degree + 1)) : dragonflyHindWingContour.leCoeff j =
      (![-0.214, 1.8389, -6.153, 9.981, -7.857, 2.625, 0.051, 0.140] : Fin 8 → ℝ) j := by rfl
@[simp, grind =] theorem dragonflyHindWingContour_teCoeff_apply
    (j : Fin (dragonflyHindWingContour.degree + 1)) : dragonflyHindWingContour.teCoeff j =
      (![0.183, -1.372, 3.574, -3.016, -2.210, 5.627, -3.164, -0.082] : Fin 8 → ℝ) j := by rfl

/-- Indexed family assigning `dragonflyForeWingContour` to fore-wings (`0, 1`) and
`dragonflyHindWingContour` to hind-wings (`2, 3`). -/
noncomputable def dragonflyWingContour : Fin 4 → WingPolynomialContour :=
  ![dragonflyForeWingContour, dragonflyForeWingContour,
    dragonflyHindWingContour, dragonflyHindWingContour]
theorem dragonflyWingContour_def : dragonflyWingContour =
    ![dragonflyForeWingContour, dragonflyForeWingContour,
      dragonflyHindWingContour, dragonflyHindWingContour] := by rfl
@[simp, grind =] theorem dragonflyWingContour_apply (i : Fin 4) : dragonflyWingContour i =
    (![dragonflyForeWingContour, dragonflyForeWingContour,
       dragonflyHindWingContour, dragonflyHindWingContour] :
      Fin 4 → WingPolynomialContour) i := by rfl

/-- The fore-wing leading-edge contour polynomial has exact `Polynomial.natDegree` equal to `7`. -/
theorem natDegree_leadingEdgePoly_dragonflyForeWingContour :
    (leadingEdgePoly dragonflyForeWingContour).natDegree = 7 := by
  rw [leadingEdgePoly_def, dragonflyForeWingContour_def]
  refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ j.val).trans (Nat.lt_succ_iff.mp j.isLt))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Fin.sum_univ_eight]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num

/-- The hind-wing leading-edge contour polynomial has exact `Polynomial.natDegree` equal to `7`. -/
theorem natDegree_leadingEdgePoly_dragonflyHindWingContour :
    (leadingEdgePoly dragonflyHindWingContour).natDegree = 7 := by
  rw [leadingEdgePoly_def, dragonflyHindWingContour_def]
  refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ j.val).trans (Nat.lt_succ_iff.mp j.isLt))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Fin.sum_univ_eight]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num

end WingContours

/-! ### 3. Empirical Constitutive Aerodynamic Law -/

section ConstitutiveAerodynamics

/-- Chord-wise aerodynamic center location law $\gamma_{ac}(\alpha) := 0.82|\alpha|/\pi + 0.05$. -/
noncomputable def dragonflyGammaAC (α : ℝ) : ℝ := 0.82 * |α| / Real.pi + 0.05
theorem dragonflyGammaAC_def : dragonflyGammaAC = fun α ↦ 0.82 * |α| / Real.pi + 0.05 := by rfl
@[simp, grind =] theorem dragonflyGammaAC_apply (α : ℝ) :
    dragonflyGammaAC α = 0.82 * |α| / Real.pi + 0.05 := by rfl

/-- Folded degree-converted angle of attack $\overline{\alpha}^\circ = 180\alpha/\pi$ for
$\alpha \le \pi/2$ and $180(\pi - \alpha)/\pi$ for $\alpha > \pi/2$. -/
noncomputable def dragonflyAlphaDeg (α : ℝ) : ℝ :=
  if α ≤ Real.pi / 2 then 180 * α / Real.pi else 180 * (Real.pi - α) / Real.pi
theorem dragonflyAlphaDeg_def : dragonflyAlphaDeg = fun α ↦
    if α ≤ Real.pi / 2 then 180 * α / Real.pi else 180 * (Real.pi - α) / Real.pi := by rfl
@[simp, grind =] theorem dragonflyAlphaDeg_apply (α : ℝ) : dragonflyAlphaDeg α =
    if α ≤ Real.pi / 2 then 180 * α / Real.pi else 180 * (Real.pi - α) / Real.pi := by rfl

/-- Dragonfly lift-coefficient law
$C_L(\alpha) := 0.225 + 1.58\sin((2.13\overline{\alpha}^\circ - 7.20)\pi/180)$, where
$\overline{\alpha}^\circ$ is in degrees (`dragonflyAlphaDeg`) and `Real.sin` takes radians. -/
noncomputable def dragonflyCL (α : ℝ) : ℝ :=
  0.225 + 1.58 * Real.sin ((2.13 * dragonflyAlphaDeg α - 7.20) * Real.pi / 180)
theorem dragonflyCL_def :
    dragonflyCL = fun α ↦
      0.225 + 1.58 * Real.sin ((2.13 * dragonflyAlphaDeg α - 7.20) * Real.pi / 180) := by rfl
@[simp, grind =] theorem dragonflyCL_apply (α : ℝ) :
    dragonflyCL α =
      0.225 + 1.58 * Real.sin ((2.13 * dragonflyAlphaDeg α - 7.20) * Real.pi / 180) := by rfl

/-- Dragonfly drag-coefficient law
$C_D(\alpha) := 1.92 - 1.55\cos((2.04\overline{\alpha}^\circ - 9.82)\pi/180)$, where
$\overline{\alpha}^\circ$ is in degrees (`dragonflyAlphaDeg`) and `Real.cos` takes radians. -/
noncomputable def dragonflyCD (α : ℝ) : ℝ :=
  1.92 - 1.55 * Real.cos ((2.04 * dragonflyAlphaDeg α - 9.82) * Real.pi / 180)
theorem dragonflyCD_def :
    dragonflyCD = fun α ↦
      1.92 - 1.55 * Real.cos ((2.04 * dragonflyAlphaDeg α - 9.82) * Real.pi / 180) := by rfl
@[simp, grind =] theorem dragonflyCD_apply (α : ℝ) :
    dragonflyCD α =
      1.92 - 1.55 * Real.cos ((2.04 * dragonflyAlphaDeg α - 9.82) * Real.pi / 180) := by rfl

/-- Bundled constitutive aerodynamic law for the dragonfly ($\rho = 1.2\,\mathrm{kg/m^3}$). -/
noncomputable def dragonflyAeroLaw : WingAeroLaw :=
  { rho := 1.2, gammaAC := dragonflyGammaAC, liftCoeff := dragonflyCL, dragCoeff := dragonflyCD }
theorem dragonflyAeroLaw_def : dragonflyAeroLaw =
    { rho := 1.2, gammaAC := dragonflyGammaAC,
      liftCoeff := dragonflyCL, dragCoeff := dragonflyCD } := by rfl
@[simp, grind =] theorem dragonflyAeroLaw_rho : dragonflyAeroLaw.rho = 1.2 := by rfl
@[simp, grind =] theorem dragonflyAeroLaw_gammaAC :
    dragonflyAeroLaw.gammaAC = dragonflyGammaAC := by rfl
@[simp, grind =] theorem dragonflyAeroLaw_liftCoeff :
    dragonflyAeroLaw.liftCoeff = dragonflyCL := by rfl
@[simp, grind =] theorem dragonflyAeroLaw_dragCoeff :
    dragonflyAeroLaw.dragCoeff = dragonflyCD := by rfl

/-- For every angle of attack $\alpha \in [0, \pi]$, `dragonflyGammaAC α` lies in $[0, 1]$. -/
theorem dragonflyGammaAC_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    dragonflyGammaAC α ∈ Set.Icc (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 : 0 ≤ α := hα.1
  rw [dragonflyGammaAC_apply, abs_of_nonneg hα0]
  refine ⟨by positivity, ?_⟩
  have hdiv : 0.82 * α / Real.pi ≤ 0.82 := (div_le_iff₀ hpi).mpr (by linarith [hα.2])
  linarith

/-- Whenever the chord-midpoint effective velocity is nonzero, the dragonfly aerodynamic center
chord fraction at `angleOfAttack` lies in $[0, 1]$. -/
theorem dragonflyGammaAC_angleOfAttack_mem_Icc (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (r : ℝ) (hW : effectiveVelocity w geom cfg vel i r (1 / 2) ≠ 0) :
    dragonflyAeroLaw.gammaAC (angleOfAttack w geom cfg vel i r) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dragonflyAeroLaw_gammaAC]
  exact dragonflyGammaAC_mem_Icc (angleOfAttack_mem_Icc w geom cfg vel i r hW)

/-- Reflection symmetry of `dragonflyAlphaDeg` across $\pi / 2$:
$\overline{(\pi - \alpha)}^\circ = \overline{\alpha}^\circ$. -/
theorem dragonflyAlphaDeg_pi_sub (α : ℝ) :
    dragonflyAlphaDeg (Real.pi - α) = dragonflyAlphaDeg α := by
  rw [dragonflyAlphaDeg_apply, dragonflyAlphaDeg_apply]
  split_ifs with h1 h2
  · have heq : α = Real.pi / 2 := by linarith
    rw [heq]; ring
  · ring
  · ring
  · linarith

/-- For every angle of attack $\alpha \in [0, \pi]$, `dragonflyAlphaDeg α` lies in $[0, 90]$. -/
theorem dragonflyAlphaDeg_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    dragonflyAlphaDeg α ∈ Set.Icc (0 : ℝ) 90 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [dragonflyAlphaDeg_apply]
  split_ifs with h
  · exact ⟨div_nonneg (by linarith [hα.1]) hpi.le, (div_le_iff₀ hpi).mpr (by linarith [h])⟩
  · have hsub_nonneg : 0 ≤ Real.pi - α := by linarith [hα.2]
    have hsub_le : Real.pi - α ≤ Real.pi / 2 := by linarith [not_le.mp h]
    exact ⟨div_nonneg (by linarith) hpi.le, (div_le_iff₀ hpi).mpr (by linarith)⟩

/-- Reflection symmetry of `dragonflyCL` across $\pi / 2$: $C_L(\pi - \alpha) = C_L(\alpha)$. -/
theorem dragonflyCL_pi_sub (α : ℝ) : dragonflyCL (Real.pi - α) = dragonflyCL α := by
  simp only [dragonflyCL_apply, dragonflyAlphaDeg_pi_sub]

/-- Reflection symmetry of `dragonflyCD` across $\pi / 2$: $C_D(\pi - \alpha) = C_D(\alpha)$. -/
theorem dragonflyCD_pi_sub (α : ℝ) : dragonflyCD (Real.pi - α) = dragonflyCD α := by
  simp only [dragonflyCD_apply, dragonflyAlphaDeg_pi_sub]

/-- Uniform two-sided bound $-1.355 \le C_L(\alpha) \le 1.805$ on `dragonflyCL`. -/
theorem dragonflyCL_mem_Icc (α : ℝ) : dragonflyCL α ∈ Set.Icc (-1.355 : ℝ) 1.805 := by
  rw [dragonflyCL_apply]
  have hlo := Real.neg_one_le_sin ((2.13 * dragonflyAlphaDeg α - 7.20) * Real.pi / 180)
  have hhi := Real.sin_le_one ((2.13 * dragonflyAlphaDeg α - 7.20) * Real.pi / 180)
  exact ⟨by linarith, by linarith⟩

/-- Lower bound $C_L(\pi/6) \ge 1.015$ at $30^\circ$ angle of attack (distinguishing the
degree-to-radian Dickinson formula from a raw-radian evaluation). -/
theorem dragonflyCL_pi_div_six_ge : (1.015 : ℝ) ≤ dragonflyCL (Real.pi / 6) := by
  have hle : Real.pi / 6 ≤ Real.pi / 2 := by linarith only [Real.pi_pos]
  have hdeg : dragonflyAlphaDeg (Real.pi / 6) = 30 := by
    rw [dragonflyAlphaDeg_apply]
    simp only [hle, ↓reduceIte]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [dragonflyCL_apply, hdeg]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    (by linarith only [Real.pi_pos] : Real.pi / 6 ≤ (2.13 * 30 - 7.20) * Real.pi / 180)
  rw [Real.sin_pi_div_six] at hsin
  linarith only [hsin]

/-- Lower bound $C_L(\pi/4) \ge 1.015$ at $45^\circ$ angle of attack. -/
theorem dragonflyCL_pi_div_four_ge : (1.015 : ℝ) ≤ dragonflyCL (Real.pi / 4) := by
  have hle : Real.pi / 4 ≤ Real.pi / 2 := by linarith only [Real.pi_pos]
  have hdeg : dragonflyAlphaDeg (Real.pi / 4) = 45 := by
    rw [dragonflyAlphaDeg_apply]
    simp only [hle, ↓reduceIte]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [dragonflyCL_apply, hdeg]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    (by linarith only [Real.pi_pos] : Real.pi / 6 ≤ (2.13 * 45 - 7.20) * Real.pi / 180)
  rw [Real.sin_pi_div_six] at hsin
  linarith only [hsin]

/-- Uniform two-sided bound $0.37 \le C_D(\alpha) \le 3.47$ on `dragonflyCD`. -/
theorem dragonflyCD_mem_Icc (α : ℝ) : dragonflyCD α ∈ Set.Icc (0.37 : ℝ) 3.47 := by
  rw [dragonflyCD_apply]
  have hlo := Real.neg_one_le_cos ((2.04 * dragonflyAlphaDeg α - 9.82) * Real.pi / 180)
  have hhi := Real.cos_le_one ((2.04 * dragonflyAlphaDeg α - 9.82) * Real.pi / 180)
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the dragonfly drag coefficient $C_D(\alpha) > 0$ for all $\alpha$. -/
theorem dragonflyCD_pos (α : ℝ) : 0 < dragonflyCD α :=
  lt_of_lt_of_le (by norm_num) (dragonflyCD_mem_Icc α).1

end ConstitutiveAerodynamics

/-! ### 4. Near-Hover Cost Functional, Body Pitching Kinematics, and Optimized Hover Parameters -/

section NearHoverSetup

/-- Reference hovering position $p_{\mathrm{ref}} = [0, 0, 2]^\top$ (altitude $2\,\mathrm{m}$). -/
def hoverRefPos : Fin 3 → ℝ := ![0, 0, 2]
theorem hoverRefPos_def : hoverRefPos = ![0, 0, 2] := by rfl
@[simp, grind =] theorem hoverRefPos_apply (a : Fin 3) :
    hoverRefPos a = (![0, 0, 2] : Fin 3 → ℝ) a := by rfl

/-- Near-hover trajectory tracking cost functional
$\mathcal{J} := w_1 \int_{t_0}^{T_f} \|p - p_{\mathrm{ref}}\|^2\,dt +
w_2 \int_{t_0}^{T_f} \|v\|^2\,dt$. -/
noncomputable def hoverCost (w₁ w₂ t₀ tf : ℝ) (p v : ℝ → Fin 3 → ℝ) : ℝ :=
  w₁ * (∫ t in t₀..tf, (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos)) +
    w₂ * (∫ t in t₀..tf, v t ⬝ᵥ v t)
theorem hoverCost_def : hoverCost = fun w₁ w₂ t₀ tf p v ↦
    w₁ * (∫ t in t₀..tf, (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos)) +
      w₂ * (∫ t in t₀..tf, v t ⬝ᵥ v t) := by rfl
@[simp, grind =] theorem hoverCost_apply (w₁ w₂ t₀ tf : ℝ) (p v : ℝ → Fin 3 → ℝ) :
    hoverCost w₁ w₂ t₀ tf p v =
      w₁ * (∫ t in t₀..tf, (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos)) +
        w₂ * (∫ t in t₀..tf, v t ⬝ᵥ v t) := by rfl

/-- Single-integral representation of `hoverCost` for interval-integrable error norms. -/
theorem hoverCost_eq_integral (w₁ w₂ t₀ tf : ℝ) (p v : ℝ → Fin 3 → ℝ)
    (hp : IntervalIntegrable (fun t ↦ (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos))
      MeasureTheory.volume t₀ tf)
    (hv : IntervalIntegrable (fun t ↦ v t ⬝ᵥ v t) MeasureTheory.volume t₀ tf) :
    hoverCost w₁ w₂ t₀ tf p v = ∫ t in t₀..tf,
      (w₁ * ((p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos)) + w₂ * (v t ⬝ᵥ v t)) := by
  rw [hoverCost_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hp.const_mul w₁) (hv.const_mul w₂)]

/-- Non-negativity of `hoverCost` for $t_0 \le T_f$, $w_1, w_2 \ge 0$, and integrable integrands. -/
theorem hoverCost_nonneg {w₁ w₂ t₀ tf : ℝ} {p v : ℝ → Fin 3 → ℝ}
    (ht : t₀ ≤ tf) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hp : IntervalIntegrable (fun t ↦ (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos))
      MeasureTheory.volume t₀ tf)
    (hv : IntervalIntegrable (fun t ↦ v t ⬝ᵥ v t) MeasureTheory.volume t₀ tf) :
    0 ≤ hoverCost w₁ w₂ t₀ tf p v := by
  rw [hoverCost_eq_integral w₁ w₂ t₀ tf p v hp hv]
  refine intervalIntegral.integral_nonneg_of_forall ht fun t ↦ ?_
  exact add_nonneg (mul_nonneg hw₁ (Fintype.sum_nonneg fun _ ↦ mul_self_nonneg _))
    (mul_nonneg hw₂ (Fintype.sum_nonneg fun _ ↦ mul_self_nonneg _))

/-- Stationary reference trajectory $p(t) = p_{\mathrm{ref}}$, $v(t) = 0$ has zero `hoverCost`. -/
theorem hoverCost_eq_zero_at_ref (w₁ w₂ t₀ tf : ℝ) :
    hoverCost w₁ w₂ t₀ tf (fun _ ↦ hoverRefPos) 0 = 0 := by simp [hoverCost_apply]

/-- Harmonic body pitching angle $\Phi_B(t) := \Phi_{B_m} \cos(2\pi f t + \Phi_{B_a}) +
\Phi_{B_0}$. -/
noncomputable def bodyPitchAngle (f ΦBm ΦBa ΦB0 t : ℝ) : ℝ :=
  ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa) + ΦB0
theorem bodyPitchAngle_def : bodyPitchAngle = fun f ΦBm ΦBa ΦB0 t ↦
    ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa) + ΦB0 := by rfl
@[simp, grind =] theorem bodyPitchAngle_apply (f ΦBm ΦBa ΦB0 t : ℝ) :
    bodyPitchAngle f ΦBm ΦBa ΦB0 t = ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa) + ΦB0 := by rfl

/-- Exact time derivative $\dot{\Phi}_B(t) = -2\pi f \Phi_{B_m} \sin(2\pi f t + \Phi_{B_a})$. -/
theorem hasDerivAt_bodyPitchAngle (f ΦBm ΦBa ΦB0 t : ℝ) :
    HasDerivAt (bodyPitchAngle f ΦBm ΦBa ΦB0)
      (-(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa))) t := by
  let u : ℝ → ℝ := fun s ↦ 2 * Real.pi * f * s + ΦBa
  have hu : HasDerivAt u (2 * Real.pi * f) t :=
    (((hasDerivAt_const t (2 * Real.pi * f)).mul (hasDerivAt_id t)).add
      (hasDerivAt_const t ΦBa)).congr_deriv (by ring)
  exact (((Real.hasDerivAt_cos (u t)).comp t hu).const_mul ΦBm |>.add_const ΦB0).congr_deriv
    (by dsimp only [u]; ring)

/-- Oscillating body pitching attitude $A_B(t) = \mathrm{rotMatY}(\Phi_B(t)) \in \mathrm{SO}(3)$. -/
noncomputable def bodyPitchAttitude (f ΦBm ΦBa ΦB0 t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatY (bodyPitchAngle f ΦBm ΦBa ΦB0 t),
    Dynamics.rotMatY_mem_specialOrthogonalGroup _⟩
theorem bodyPitchAttitude_def (f ΦBm ΦBa ΦB0 t : ℝ) : bodyPitchAttitude f ΦBm ΦBa ΦB0 t =
    ⟨Dynamics.rotMatY (bodyPitchAngle f ΦBm ΦBa ΦB0 t),
      Dynamics.rotMatY_mem_specialOrthogonalGroup _⟩ := by rfl
/-- Underlying $3 \times 3$ matrix of `bodyPitchAttitude`. -/
theorem coe_bodyPitchAttitude (f ΦBm ΦBa ΦB0 t : ℝ) :
    (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) =
      Dynamics.rotMatY (bodyPitchAngle f ΦBm ΦBa ΦB0 t) := by rfl
@[simp, grind =] theorem bodyPitchAttitude_apply (f ΦBm ΦBa ΦB0 t : ℝ) (a b : Fin 3) :
    (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) a b =
      Dynamics.rotMatY (bodyPitchAngle f ΦBm ΦBa ΦB0 t) a b := by rfl

/-- Agreement of `bodyPitchAttitude` with Rodrigues rotation about `stdBasis3 1` ($e_2$). -/
theorem bodyPitchAttitude_eq_rodrigues (f ΦBm ΦBa ΦB0 t : ℝ) :
    (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) =
      rodriguesMatrix (stdBasis3 1) (bodyPitchAngle f ΦBm ΦBa ΦB0 t) := by
  rw [coe_bodyPitchAttitude, rodriguesMatrix_e1_eq_rotMatY]

/-- Matrix-exponential form $A_B(t) = \exp(\Phi_B(t) \hat{e}_2)$ of `bodyPitchAttitude`. -/
theorem bodyPitchAttitude_eq_exp (f ΦBm ΦBa ΦB0 t : ℝ) :
    (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp
        (bodyPitchAngle f ΦBm ΦBa ΦB0 t • TauCeti.crossProductMatrix ℝ (stdBasis3 1)) := by
  rw [bodyPitchAttitude_eq_rodrigues,
    exp_crossProductMatrix_eq_rodrigues (stdBasis3_dotProduct_self 1)]

/-- Entrywise time derivative $\dot{A}_B(t) = A_B(t) \hat{\Omega}_B(t)$ of `bodyPitchAttitude`. -/
theorem hasDerivAt_bodyPitchAttitude (f ΦBm ΦBa ΦB0 t : ℝ) (a b : Fin 3) :
    HasDerivAt (fun s ↦ (bodyPitchAttitude f ΦBm ΦBa ΦB0 s : Matrix (Fin 3) (Fin 3) ℝ) a b)
      (((bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) *
        TauCeti.crossProductMatrix ℝ
          ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0]) a b) t := by
  let ω : ℝ := -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa))
  have hcomp := (Dynamics.hasDerivAt_rotMatY (bodyPitchAngle f ΦBm ΦBa ΦB0 t) a b).comp t
    (hasDerivAt_bodyPitchAngle f ΦBm ΦBa ΦB0 t)
  simp only [bodyPitchAttitude_apply]
  refine hcomp.congr_deriv ?_
  have hvec : ω • (![0, 1, 0] : Fin 3 → ℝ) = ![0, ω, 0] := by ext k; fin_cases k <;> simp [ω]
  rw [coe_bodyPitchAttitude, ← hvec, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    mul_comm]

/-- Body angular velocity $\Omega_B(t) =
[0, -2\pi f \Phi_{B_m} \sin(2\pi f t + \Phi_{B_a}), 0]^\top$ of `bodyPitchAttitude`. -/
theorem bodyAngularVel_bodyPitchAttitude (f ΦBm ΦBa ΦB0 t : ℝ) {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA' : ∀ a b, HasDerivAt
      (fun s ↦ (bodyPitchAttitude f ΦBm ΦBa ΦB0 s : Matrix (Fin 3) (Fin 3) ℝ) a b) (A' a b) t) :
    Dynamics.bodyAngularVel (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) A' =
      ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0] := by
  have heq : A' = (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ) *
      TauCeti.crossProductMatrix ℝ
        ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0] := by
    ext a b; exact (hA' a b).unique (hasDerivAt_bodyPitchAttitude f ΦBm ΦBa ΦB0 t a b)
  exact Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
    (bodyPitchAttitude f ΦBm ΦBa ΦB0 t).2.1 heq

/-- Unconditional form of `bodyAngularVel_bodyPitchAttitude` via `Dynamics.matrixEntryDeriv`. -/
theorem bodyAngularVel_bodyPitchAttitude_matrixEntryDeriv (f ΦBm ΦBa ΦB0 t : ℝ) :
    Dynamics.bodyAngularVel (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ)
        (Dynamics.matrixEntryDeriv
          (fun s ↦ (bodyPitchAttitude f ΦBm ΦBa ΦB0 s : Matrix (Fin 3) (Fin 3) ℝ)) t) =
      ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0] := by
  have hA := hasDerivAt_bodyPitchAttitude f ΦBm ΦBa ΦB0 t
  refine bodyAngularVel_bodyPitchAttitude f ΦBm ΦBa ΦB0 t fun a b ↦ ?_
  rw [Dynamics.matrixEntryDeriv_eq hA]; exact hA a b

/-- Optimized hovering kinematic parameters for the dragonfly fore-wings ($i \in \{0, 1\}$). -/
noncomputable def dragonflyForeWingHoverParams : WingKinematicParams :=
  { phiAmp := 58.42 * Real.pi / 180, psiAmp := 11.16 * Real.pi / 180,
    thetaAmp := 1.43 * Real.pi / 180, phiOffset := 4.64 * Real.pi / 180,
    psiOffset := 26.49 * Real.pi / 180, thetaOffset := -35.24 * Real.pi / 180,
    phiPhase := 0, psiPhase := -40.10 * Real.pi / 180, thetaPhase := -98.82 * Real.pi / 180,
    phiShape := 0.533, thetaShape := 2.394, strokeAngle := 10.95 * Real.pi / 180, psiHarmonic := 1 }
theorem dragonflyForeWingHoverParams_def : dragonflyForeWingHoverParams =
    { phiAmp := 58.42 * Real.pi / 180, psiAmp := 11.16 * Real.pi / 180,
      thetaAmp := 1.43 * Real.pi / 180, phiOffset := 4.64 * Real.pi / 180,
      psiOffset := 26.49 * Real.pi / 180, thetaOffset := -35.24 * Real.pi / 180,
      phiPhase := 0, psiPhase := -40.10 * Real.pi / 180, thetaPhase := -98.82 * Real.pi / 180,
      phiShape := 0.533, thetaShape := 2.394,
      strokeAngle := 10.95 * Real.pi / 180, psiHarmonic := 1 } := by rfl
@[simp, grind =] theorem dragonflyForeWingHoverParams_phiShape :
    dragonflyForeWingHoverParams.phiShape = 0.533 := by rfl
@[simp, grind =] theorem dragonflyForeWingHoverParams_thetaShape :
    dragonflyForeWingHoverParams.thetaShape = 2.394 := by rfl
@[simp, grind =] theorem dragonflyForeWingHoverParams_strokeAngle :
    dragonflyForeWingHoverParams.strokeAngle = 10.95 * Real.pi / 180 := by rfl
@[simp, grind =] theorem dragonflyForeWingHoverParams_psiHarmonic :
    dragonflyForeWingHoverParams.psiHarmonic = 1 := by rfl

/-- Optimized hovering kinematic parameters for the dragonfly hind-wings ($i \in \{2, 3\}$). -/
noncomputable def dragonflyHindWingHoverParams : WingKinematicParams :=
  { phiAmp := 32.48 * Real.pi / 180, psiAmp := 4.26 * Real.pi / 180,
    thetaAmp := 37.18 * Real.pi / 180, phiOffset := 28.49 * Real.pi / 180,
    psiOffset := 20.29 * Real.pi / 180, thetaOffset := -1.83 * Real.pi / 180,
    phiPhase := 92.56 * Real.pi / 180, psiPhase := 29.37 * Real.pi / 180,
    thetaPhase := -138.47 * Real.pi / 180, phiShape := 0.895, thetaShape := 1.613,
    strokeAngle := 23.53 * Real.pi / 180, psiHarmonic := 1 }
theorem dragonflyHindWingHoverParams_def : dragonflyHindWingHoverParams =
    { phiAmp := 32.48 * Real.pi / 180, psiAmp := 4.26 * Real.pi / 180,
      thetaAmp := 37.18 * Real.pi / 180, phiOffset := 28.49 * Real.pi / 180,
      psiOffset := 20.29 * Real.pi / 180, thetaOffset := -1.83 * Real.pi / 180,
      phiPhase := 92.56 * Real.pi / 180, psiPhase := 29.37 * Real.pi / 180,
      thetaPhase := -138.47 * Real.pi / 180, phiShape := 0.895, thetaShape := 1.613,
      strokeAngle := 23.53 * Real.pi / 180, psiHarmonic := 1 } := by rfl
@[simp, grind =] theorem dragonflyHindWingHoverParams_phiShape :
    dragonflyHindWingHoverParams.phiShape = 0.895 := by rfl
@[simp, grind =] theorem dragonflyHindWingHoverParams_thetaShape :
    dragonflyHindWingHoverParams.thetaShape = 1.613 := by rfl
@[simp, grind =] theorem dragonflyHindWingHoverParams_strokeAngle :
    dragonflyHindWingHoverParams.strokeAngle = 23.53 * Real.pi / 180 := by rfl
@[simp, grind =] theorem dragonflyHindWingHoverParams_psiHarmonic :
    dragonflyHindWingHoverParams.psiHarmonic = 1 := by rfl

/-- Complete optimized four-wing hovering kinematic parameter set $\Theta$. -/
noncomputable def dragonflyOptimizedHoverParams : OrnithopterKinematicParams :=
  { freq := 35.6476, wing := ![dragonflyForeWingHoverParams, dragonflyForeWingHoverParams,
      dragonflyHindWingHoverParams, dragonflyHindWingHoverParams] }
theorem dragonflyOptimizedHoverParams_def : dragonflyOptimizedHoverParams =
    { freq := 35.6476, wing := ![dragonflyForeWingHoverParams, dragonflyForeWingHoverParams,
        dragonflyHindWingHoverParams, dragonflyHindWingHoverParams] } := by rfl
@[simp, grind =] theorem dragonflyOptimizedHoverParams_freq :
    dragonflyOptimizedHoverParams.freq = 35.6476 := by rfl
@[simp, grind =] theorem dragonflyOptimizedHoverParams_wing_apply (i : Fin 4) :
    dragonflyOptimizedHoverParams.wing i =
      (![dragonflyForeWingHoverParams, dragonflyForeWingHoverParams,
         dragonflyHindWingHoverParams, dragonflyHindWingHoverParams] :
        Fin 4 → WingKinematicParams) i := by rfl

/-- Optimized hovering body-pitch amplitude $\Phi_{B_m} = 0.37^\circ$ in radians. -/
noncomputable def dragonflyHoverPhiBm : ℝ := 0.37 * Real.pi / 180
theorem dragonflyHoverPhiBm_def : dragonflyHoverPhiBm = 0.37 * Real.pi / 180 := by rfl
@[simp, grind =] theorem dragonflyHoverPhiBm_apply :
    dragonflyHoverPhiBm = 0.37 * Real.pi / 180 := by rfl

/-- Optimized hovering body-pitch phase $\Phi_{B_a} = -5.72^\circ$ in radians. -/
noncomputable def dragonflyHoverPhiBa : ℝ := -5.72 * Real.pi / 180
theorem dragonflyHoverPhiBa_def : dragonflyHoverPhiBa = -5.72 * Real.pi / 180 := by rfl
@[simp, grind =] theorem dragonflyHoverPhiBa_apply :
    dragonflyHoverPhiBa = -5.72 * Real.pi / 180 := by rfl

/-- Optimized hovering body-pitch offset $\Phi_{B_0} = 0.434^\circ$ in radians. -/
noncomputable def dragonflyHoverPhiB0 : ℝ := 0.434 * Real.pi / 180
theorem dragonflyHoverPhiB0_def : dragonflyHoverPhiB0 = 0.434 * Real.pi / 180 := by rfl
@[simp, grind =] theorem dragonflyHoverPhiB0_apply :
    dragonflyHoverPhiB0 = 0.434 * Real.pi / 180 := by rfl

/-- Optimized dragonfly near-hover body pitch angle trajectory $\Phi_B(t)$. -/
noncomputable def dragonflyHoverBodyPitchAngle (t : ℝ) : ℝ :=
  bodyPitchAngle dragonflyOptimizedHoverParams.freq
    dragonflyHoverPhiBm dragonflyHoverPhiBa dragonflyHoverPhiB0 t
theorem dragonflyHoverBodyPitchAngle_def : dragonflyHoverBodyPitchAngle = fun t ↦
    bodyPitchAngle dragonflyOptimizedHoverParams.freq
      dragonflyHoverPhiBm dragonflyHoverPhiBa dragonflyHoverPhiB0 t := by rfl
@[simp, grind =] theorem dragonflyHoverBodyPitchAngle_apply (t : ℝ) :
    dragonflyHoverBodyPitchAngle t =
      (0.37 * Real.pi / 180) * Real.cos (2 * Real.pi * 35.6476 * t + (-5.72 * Real.pi / 180)) +
        0.434 * Real.pi / 180 := by rfl

/-- Optimized dragonfly near-hover body attitude trajectory $A_B(t) \in \mathrm{SO}(3)$. -/
noncomputable def dragonflyHoverBodyPitchAttitude (t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  bodyPitchAttitude dragonflyOptimizedHoverParams.freq
    dragonflyHoverPhiBm dragonflyHoverPhiBa dragonflyHoverPhiB0 t
theorem dragonflyHoverBodyPitchAttitude_def (t : ℝ) : dragonflyHoverBodyPitchAttitude t =
    bodyPitchAttitude dragonflyOptimizedHoverParams.freq
      dragonflyHoverPhiBm dragonflyHoverPhiBa dragonflyHoverPhiB0 t := by rfl
@[simp, grind =] theorem dragonflyHoverBodyPitchAttitude_apply (t : ℝ) (a b : Fin 3) :
    (dragonflyHoverBodyPitchAttitude t : Matrix (Fin 3) (Fin 3) ℝ) a b = Dynamics.rotMatY
      ((0.37 * Real.pi / 180) * Real.cos (2 * Real.pi * 35.6476 * t + (-5.72 * Real.pi / 180)) +
        0.434 * Real.pi / 180) a b := by rfl

/-- Admissibility and smoothness non-degeneracy of `dragonflyOptimizedHoverParams`. -/
theorem dragonflyOptimizedHoverParams_admissible :
    dragonflyOptimizedHoverParams.freq ∈ Set.Icc (30 : ℝ) 45 ∧ ∀ i : Fin 4,
      0 < (dragonflyOptimizedHoverParams.wing i).phiShape ∧
      (dragonflyOptimizedHoverParams.wing i).phiShape < 1 ∧
      Real.arcsin (dragonflyOptimizedHoverParams.wing i).phiShape ≠ 0 ∧
      0 < (dragonflyOptimizedHoverParams.wing i).thetaShape ∧
      Real.tanh (dragonflyOptimizedHoverParams.wing i).thetaShape ≠ 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
  fin_cases i <;> refine ⟨by norm_num, by norm_num, (Real.arcsin_pos.mpr (by norm_num)).ne',
    by norm_num, (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num) |>.trans_eq'
      Real.tanh_zero).ne'⟩

/-- Non-triviality witness for `hoverCost`: a constant-altitude offset trajectory
$p(t) = [0, 0, 1]$ over $[0, 1]$ with unit weights yields strictly positive cost
$\mathcal{J} = 1 > 0$. -/
theorem hoverCost_pos_witness :
    let p : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    let v : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    IntervalIntegrable (fun t ↦ (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos))
        MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (fun t ↦ v t ⬝ᵥ v t) MeasureTheory.volume 0 1 ∧
      hoverCost 1 1 0 1 p v = 1 := by
  intro p v
  have hp_eq : (fun t : ℝ ↦ (p t - hoverRefPos) ⬝ᵥ (p t - hoverRefPos)) = fun _ ↦ (1 : ℝ) := by
    ext t; simp [p, dotProduct, Fin.sum_univ_three]; norm_num
  have hv_eq : (fun t : ℝ ↦ v t ⬝ᵥ v t) = fun _ ↦ (0 : ℝ) := by ext t; simp [v]
  refine ⟨hp_eq ▸ intervalIntegrable_const, hv_eq ▸ intervalIntegrable_const, ?_⟩
  rw [hoverCost_apply, hp_eq, hv_eq]; simp

end NearHoverSetup

end Papers.arxiv_2301_03187
