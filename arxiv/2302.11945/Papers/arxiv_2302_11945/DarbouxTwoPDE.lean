module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import Papers.arxiv_2302_11945.DarbouxTwo
public import Papers.arxiv_2302_11945.DiffOps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D PDE Realization and Bessel Separation for the Darboux Space $D_{\mathrm{II}}$

Formalization of the differential-operator realization on `SmoothSection (darbouxTwoDomain a₁ a₂)`,
the symmetry commutators, the Casimir identity, `\eqref{eq:19}`, and the Bessel ODE separation
`\eqref{eq:23}` from Section 3.2 (lines 406–428) of Marquette–Zhang–Zhang (`arXiv:2302.11945v1`).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2302_11945.DarbouxTwo

local instance instSMulCommClassSmoothSection (U : Set (ℝ × ℝ)) :
    SMulCommClass ℝ ℝ (SmoothSection U) :=
  Submodule.Quotient.smulCommClass (vanishingIdeal U) ℝ

private lemma comm_of_commute {A : Type*} [Ring A] {a b : A} (h : Commute a b) : comm a b = 0 :=
  (comm_eq_zero_iff_commute a b).mpr h

section DomainAndCoeffs

/-- Regular locus `{ (x, y) | a₂ - a₁ * x^2 ≠ 0 }` of the 2D Darboux space $D_{\mathrm{II}}$. -/
@[expose] def darbouxTwoDomain (a₁ a₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a₂ - a₁ * p.1 ^ 2 ≠ 0}

theorem isOpen_darbouxTwoDomain (a₁ a₂ : ℝ) : IsOpen (darbouxTwoDomain a₁ a₂) :=
  isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_fst.pow 2)))

/-- Reciprocal denominator section `(a₂ - a₁ * x^2)⁻¹` on `darbouxTwoDomain a₁ a₂`. -/
@[expose] noncomputable def darbouxTwoDenom (a₁ a₂ : ℝ) :
    SmoothSection (darbouxTwoDomain a₁ a₂) :=
  SmoothSection.liftX (darbouxTwoDomain a₁ a₂) (fun x ↦ (a₂ - a₁ * x ^ 2)⁻¹) fun _ hp ↦
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).inv hp

/-- Metric factor `φ₂(x) = x^2 / (a₂ - a₁ * x^2)` on `darbouxTwoDomain a₁ a₂`. -/
@[expose] noncomputable def darbouxTwoPhi2 (a₁ a₂ : ℝ) :
    SmoothSection (darbouxTwoDomain a₁ a₂) :=
  SmoothSection.liftX (darbouxTwoDomain a₁ a₂) (fun x ↦ x ^ 2 / (a₂ - a₁ * x ^ 2)) fun p hp ↦ by
    have hs : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x ^ 2) p.1 := contDiffAt_id.pow 2
    have hd : ContDiffAt ℝ ∞ (fun x : ℝ ↦ (a₂ - a₁ * x ^ 2)⁻¹) p.1 :=
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).inv hp
    simpa [div_eq_mul_inv] using hs.mul hd

theorem darbouxTwoPhi2_eq_coordX_sq_mul_denom (a₁ a₂ : ℝ) :
    darbouxTwoPhi2 a₁ a₂ = SmoothSection.coordX _ ^ 2 * darbouxTwoDenom a₁ a₂ := by
  rw [darbouxTwoPhi2, darbouxTwoDenom, SmoothSection.liftX_def, SmoothSection.liftX_def,
    sq, SmoothSection.coordX_eq_mk, SmoothSection.mk_mul, SmoothSection.mk_mul]
  refine SmoothSection.mk_eq_of_eqOn fun p _ ↦ ?_
  change p.1 ^ 2 / (a₂ - a₁ * p.1 ^ 2) = p.1 * p.1 * (a₂ - a₁ * p.1 ^ 2)⁻¹; ring

theorem denom_sub_phi2_eq_one (a₁ a₂ : ℝ) :
    a₂ • darbouxTwoDenom a₁ a₂ - a₁ • darbouxTwoPhi2 a₁ a₂ = 1 := by
  rw [darbouxTwoDenom, darbouxTwoPhi2, SmoothSection.liftX_def, SmoothSection.liftX_def,
    SmoothSection.mk_smul, SmoothSection.mk_smul, SmoothSection.mk_sub, SmoothSection.one_eq_mk]
  refine SmoothSection.mk_eq_of_eqOn fun p hp ↦ ?_
  change a₂ * (a₂ - a₁ * p.1 ^ 2)⁻¹ - a₁ * (p.1 ^ 2 / (a₂ - a₁ * p.1 ^ 2)) = 1
  have hne : a₂ - a₁ * p.1 ^ 2 ≠ 0 := hp; field_simp [hne]

theorem one_add_phi2_eq_denom (a₁ a₂ : ℝ) :
    1 + a₁ • darbouxTwoPhi2 a₁ a₂ = a₂ • darbouxTwoDenom a₁ a₂ :=
  eq_of_sub_eq_zero (by rw [← sub_eq_zero] at *; rw [← denom_sub_phi2_eq_one a₁ a₂]; abel)

theorem sub_coordX_sq_mul_phi2 (a₁ a₂ : ℝ) :
    (a₂ • (1 : SmoothSection (darbouxTwoDomain a₁ a₂)) -
        a₁ • SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) * darbouxTwoPhi2 a₁ a₂ =
      SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2 := by
  rw [darbouxTwoPhi2, SmoothSection.liftX_def, sq, SmoothSection.coordX_eq_mk,
    SmoothSection.one_eq_mk, SmoothSection.mk_mul, SmoothSection.mk_smul, SmoothSection.mk_smul,
    SmoothSection.mk_sub, SmoothSection.mk_mul]
  refine SmoothSection.mk_eq_of_eqOn fun p hp ↦ ?_
  change (a₂ * 1 - a₁ * (p.1 * p.1)) * (p.1 ^ 2 / (a₂ - a₁ * p.1 ^ 2)) = p.1 * p.1
  have hne : a₂ - a₁ * p.1 ^ 2 ≠ 0 := hp; field_simp [hne]

@[simp] theorem partialY_darbouxTwoDenom (a₁ a₂ : ℝ) :
    SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) (darbouxTwoDenom a₁ a₂) = 0 :=
  SmoothSection.partialY_liftX _ _

@[simp] theorem partialY_darbouxTwoPhi2 (a₁ a₂ : ℝ) :
    SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) (darbouxTwoPhi2 a₁ a₂) = 0 :=
  SmoothSection.partialY_liftX _ _

theorem coordX_mul_partialX_phi2 (a₁ a₂ : ℝ) :
    SmoothSection.coordX _ *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) (darbouxTwoPhi2 a₁ a₂) =
      (2 : ℝ) • (darbouxTwoPhi2 a₁ a₂ * (1 + a₁ • darbouxTwoPhi2 a₁ a₂)) := by
  have hder : ∀ p ∈ darbouxTwoDomain a₁ a₂,
      HasDerivAt (fun x ↦ x ^ 2 / (a₂ - a₁ * x ^ 2))
        (2 * a₂ * p.1 / (a₂ - a₁ * p.1 ^ 2) ^ 2) p.1 := fun p hp ↦ by
    have hd1 := hasDerivAt_pow 2 p.1
    have hd2 : HasDerivAt (fun x : ℝ ↦ a₂ - a₁ * x ^ 2) (0 - a₁ * (↑2 * p.1 ^ (2 - 1))) p.1 :=
      (hasDerivAt_const p.1 a₂).sub ((hasDerivAt_pow 2 p.1).const_mul a₁)
    refine (hd1.div hd2 hp).congr_deriv ?_
    have hne : a₂ - a₁ * p.1 ^ 2 ≠ 0 := hp; field_simp [hne]; ring
  have hsm : ∀ p ∈ darbouxTwoDomain a₁ a₂,
      ContDiffAt ℝ ∞ (fun x : ℝ ↦ 2 * a₂ * x / (a₂ - a₁ * x ^ 2) ^ 2) p.1 := fun p hp ↦
    (contDiffAt_const.mul contDiffAt_id).div
      ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).pow 2)
      (pow_ne_zero 2 hp)
  rw [darbouxTwoPhi2, SmoothSection.partialX_liftX_of_hasDerivAt _ _ hsm hder,
    SmoothSection.coordX_eq_mk, SmoothSection.liftX_def, SmoothSection.liftX_def,
    SmoothSection.one_eq_mk, SmoothSection.mk_smul, SmoothSection.mk_add, SmoothSection.mk_mul,
    SmoothSection.mk_mul, SmoothSection.mk_smul]
  refine SmoothSection.mk_eq_of_eqOn fun p hp ↦ ?_
  change p.1 * (2 * a₂ * p.1 / (a₂ - a₁ * p.1 ^ 2) ^ 2) =
    2 * ((p.1 ^ 2 / (a₂ - a₁ * p.1 ^ 2)) * (1 + a₁ * (p.1 ^ 2 / (a₂ - a₁ * p.1 ^ 2))))
  have hne : a₂ - a₁ * p.1 ^ 2 ≠ 0 := hp
  have hi : (a₂ - a₁ * p.1 ^ 2) * (a₂ - a₁ * p.1 ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  linear_combination (2 * p.1 ^ 2 * (a₂ - a₁ * p.1 ^ 2)⁻¹) * hi

end DomainAndCoeffs

section AbstractAlgebra

private lemma abstract_2_1_dx {A : Type*} [Ring A] [Algebra ℝ A] (dx dy : A) :
    ((2 : ℝ) • (1 * dx) + 0) + ((2 : ℝ) • (0 * dy) + 0) = (2 : ℝ) • dx := by
  simp

private lemma abstract_comm_H_y2 {A : Type*} [Ring A] [Algebra ℝ A]
    {H phi y dy : A}
    (hHy : comm H y = (2 : ℝ) • (phi * dy))
    (hy_phi : y * phi = phi * y)
    (hdy_y : dy * y = y * dy + 1) :
    comm H (y * y) = phi * ((4 : ℝ) • (y * dy) + (2 : ℝ) • 1) := by
  rw [comm_mul_right, hHy]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [hdy_y, ← mul_assoc y phi, hy_phi]
  simp only [mul_add, mul_smul_comm, mul_one, mul_assoc, smul_add]; module

private lemma abstract_comm_H_x2 {A : Type*} [Ring A] [Algebra ℝ A]
    {c₂ : ℝ} {phi L mx2 xdx Q : A}
    (hphi : comm phi mx2 = 0)
    (hL : comm L mx2 = (2 : ℝ) • ((2 : ℝ) • xdx) + (2 : ℝ) • 1)
    (hQ : Q = (2 : ℝ) • xdx + 1) :
    comm (phi * L + c₂ • phi) mx2 = (2 : ℝ) • (phi * Q) := by
  rw [comm_add_left, comm_smul_left, hphi, smul_zero, add_zero,
    comm_mul_left, hphi, zero_mul, add_zero, hL, hQ]
  simp only [mul_add, mul_smul_comm, smul_add, smul_smul]

private lemma abstract_comm_H_xdx {A : Type*} [Ring A] [Algebra ℝ A]
    {a₁ c₂ : ℝ} {H phi L dx dy xdx P2 : A}
    (hH : H = phi * L + c₂ • phi)
    (hL : L = dx ^ 2 + dy ^ 2)
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hL_xdx : comm L xdx = (2 : ℝ) • dx ^ 2)
    (hphi_xdx : comm phi xdx = -(2 : ℝ) • (phi * (1 + a₁ • phi))) :
    comm H xdx = -(2 : ℝ) • (phi * P2) := by
  have hc : phi * (1 + a₁ • phi) = (1 + a₁ • phi) * phi := by
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  rw [hH, comm_add_left, comm_mul_left, comm_smul_left, hL_xdx, hphi_xdx, hc, hP2, hH, hL]
  simp only [mul_add, add_mul, mul_one, one_mul, neg_smul, smul_neg, neg_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

private lemma abstract_pdeX2_eq_polyY {A : Type*} [Ring A] [Algebra ℝ A]
    {a₁ a₂ c₂ : ℝ} {mx my my2 mx2 dx dy phi L D : A}
    (hyx : mx * my = my * mx)
    (hD : (a₂ * c₂) • D = c₂ • 1 + (a₁ * c₂) • phi) :
    (2 : ℝ) • (mx * my * dx * dy) + (my2 - mx2) * dy ^ 2 + mx * dx + my * dy +
        a₁ • (my2 * phi * L) + (a₂ * c₂) • (my2 * D) =
      my2 * (dy ^ 2 + (a₁ • (phi * L + c₂ • phi) + c₂ • 1)) +
        my * (((2 : ℝ) • (mx * dx) + 1) * dy) + (-mx2 * dy ^ 2 + mx * dx) := by
  rw [hyx, ← mul_smul_comm (a₂ * c₂) my2 D, hD]
  simp only [add_mul, mul_add, neg_mul, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    smul_add, smul_smul, mul_assoc]
  module

private lemma abstract_comm_H_X2 {A : Type*} [Ring A] [Algebra ℝ A] {a₁ c₂ : ℝ}
    {H phi my my2 mx2 xdx dy P2 Q P1 P0 X₂ : A}
    (hX2 : X₂ = my2 * P2 + my * P1 + P0)
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hP1 : P1 = Q * dy)
    (hQ : Q = (2 : ℝ) • xdx + 1)
    (hP0 : P0 = -mx2 * dy ^ 2 + xdx)
    (hHdy : comm H dy = 0)
    (hHmy : comm H my = (2 : ℝ) • (phi * dy))
    (hHmy2 : comm H my2 = phi * ((4 : ℝ) • (my * dy) + (2 : ℝ) • 1))
    (hHmx2 : comm H mx2 = (2 : ℝ) • (phi * Q))
    (hHxdx : comm H xdx = -(2 : ℝ) • (phi * P2))
    (hdyP1 : dy * P1 = P1 * dy)
    (hdyP2 : dy * P2 = P2 * dy)
    (hphimy : phi * my = my * phi) :
    comm H X₂ = 0 := by
  have hHP2 : comm H P2 = 0 := by
    rw [hP2]
    have h1 : Commute H dy := (comm_eq_zero_iff_commute H dy).mp hHdy
    exact comm_of_commute ((h1.pow_right 2).add_right
      (((Commute.refl H).smul_right a₁).add_right ((Commute.one_right H).smul_right c₂)))
  have hHP1 : comm H P1 = -(4 : ℝ) • (phi * P2 * dy) := by
    rw [hP1, comm_mul_right, hHdy, mul_zero, add_zero, hQ, comm_add_right, comm_one_right,
      add_zero, comm_smul_right, hHxdx]
    simp only [neg_smul, smul_neg, smul_smul]; norm_num
  have hHyP1 : comm H (my * P1) =
      (2 : ℝ) • (phi * P1 * dy) - (4 : ℝ) • (my * phi * P2 * dy) := by
    rw [comm_mul_right, hHmy, hHP1]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hdyP1]; module
  have hHy2P2 : comm H (my2 * P2) =
      (4 : ℝ) • (my * phi * P2 * dy) + (2 : ℝ) • (phi * P2) := by
    rw [comm_mul_right, hHP2, mul_zero, add_zero, hHmy2]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    rw [hdyP2, ← mul_assoc phi my, hphimy, mul_assoc]
  have hHP0 : comm H P0 = -(2 : ℝ) • (phi * P1 * dy) - (2 : ℝ) • (phi * P2) := by
    have hHdy2 : comm H (dy ^ 2) = 0 :=
      comm_of_commute (((comm_eq_zero_iff_commute H dy).mp hHdy).pow_right 2)
    rw [hP0, comm_add_right, comm_mul_right, comm_neg_right, hHmx2, hHdy2, mul_zero, add_zero,
      hHxdx, hP1]
    simp only [neg_mul, smul_mul_assoc, neg_smul, mul_assoc, sq]; module
  rw [hX2, comm_add_right, comm_add_right, hHy2P2, hHyP1, hHP0]; module

private lemma abstract_sq_Q_eq {A : Type*} [Ring A] [Algebra ℝ A] {mx mx2 dx Q : A}
    (hQ : Q = (2 : ℝ) • (mx * dx) + 1)
    (hmx2 : mx2 = mx * mx)
    (hdx_x : dx * mx = mx * dx + 1) :
    Q ^ 2 = (4 : ℝ) • (mx2 * dx ^ 2) + (8 : ℝ) • (mx * dx) + 1 := by
  have hxdx2 : (mx * dx) ^ 2 = mx2 * dx ^ 2 + mx * dx := by
    calc (mx * dx) ^ 2 = mx * (dx * mx) * dx := by rw [sq]; noncomm_ring
      _ = mx * (mx * dx + 1) * dx := by rw [hdx_x]
      _ = mx2 * dx ^ 2 + mx * dx := by rw [hmx2, sq]; noncomm_ring
  rw [hQ, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← sq (mx * dx), hxdx2]; module

private lemma abstract_comm_P2_y {A : Type*} [Ring A] [Algebra ℝ A] {a₁ c₂ : ℝ}
    {H phi y dy P2 : A}
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hdy2_y : comm (dy ^ 2) y = (2 : ℝ) • dy)
    (hHy : comm H y = (2 : ℝ) • (phi * dy)) :
    P2 * y - y * P2 = (2 : ℝ) • ((1 + a₁ • phi) * dy) := by
  rw [← comm_def, hP2, comm_add_left, hdy2_y, comm_add_left, comm_smul_left, comm_smul_left,
    comm_one_left, smul_zero, add_zero, hHy]
  simp only [add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul]; module

private lemma abstract_comm_Q_my {A : Type*} [Ring A] [Algebra ℝ A] {mx dx my Q : A}
    (hQ : Q = (2 : ℝ) • (mx * dx) + 1)
    (hmx_my : comm mx my = 0) (hdx_my : comm dx my = 0) :
    comm Q my = 0 := by
  rw [hQ, comm_add_left, comm_one_left, add_zero, comm_smul_left, comm_mul_left, hdx_my,
    hmx_my, mul_zero, zero_mul, add_zero, smul_zero]

private lemma abstract_comm_P1_y {A : Type*} [Ring A] {Q dy my P1 : A}
    (hP1 : P1 = Q * dy) (hQ_my : comm Q my = 0) (hdy_my : comm dy my = 1) :
    P1 * my - my * P1 = Q := by
  rw [← comm_def, hP1, comm_mul_left, hdy_my, mul_one, hQ_my, zero_mul, add_zero]

private lemma abstract_comm_P0_P1 {A : Type*} [Ring A] [Algebra ℝ A]
    {mx mx2 dx dy Q P1 P0 : A}
    (hP0 : P0 = -mx2 * dy ^ 2 + mx * dx)
    (hP1 : P1 = Q * dy)
    (hQ : Q = (2 : ℝ) • (mx * dx) + 1)
    (hmx2 : mx2 = mx * mx)
    (hdx_mx2 : comm dx mx2 = (2 : ℝ) • mx)
    (hmx_mx2 : comm mx mx2 = 0)
    (hdyQ : dy * Q = Q * dy)
    (hdy_mx2 : dy * mx2 = mx2 * dy)
    (hdy_mxdx : dy * (mx * dx) = (mx * dx) * dy) :
    P0 * P1 - P1 * P0 = (4 : ℝ) • (mx2 * dy ^ 3) := by
  have hmxdx : mx * dx * mx2 - mx2 * (mx * dx) = (2 : ℝ) • mx2 := by
    calc mx * dx * mx2 - mx2 * (mx * dx)
        = mx * comm dx mx2 + comm mx mx2 * dx := by rw [← comm_def, comm_mul_left]
      _ = mx * ((2 : ℝ) • mx) := by rw [hdx_mx2, hmx_mx2, zero_mul, add_zero]
      _ = (2 : ℝ) • mx2 := by rw [mul_smul_comm, hmx2]
  have hQ_mx2 : Q * mx2 - mx2 * Q = (4 : ℝ) • mx2 := by
    rw [hQ]
    calc ((2 : ℝ) • (mx * dx) + 1) * mx2 - mx2 * ((2 : ℝ) • (mx * dx) + 1)
        = (2 : ℝ) • (mx * dx * mx2 - mx2 * (mx * dx)) := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      _ = (4 : ℝ) • mx2 := by rw [hmxdx, smul_smul]; norm_num
  have hQmxdx : mx * dx * Q = Q * (mx * dx) := by
    rw [hQ]; exact (((Commute.refl _).smul_right 2).add_right (Commute.one_right _)).eq
  have hdy2Q : dy ^ 2 * Q = Q * dy ^ 2 := (Commute.pow_left hdyQ 2).eq
  calc P0 * P1 - P1 * P0
      = (-mx2 * dy ^ 2) * (Q * dy) - (Q * dy) * (-mx2 * dy ^ 2) +
          ((mx * dx) * (Q * dy) - (Q * dy) * (mx * dx)) := by rw [hP0, hP1]; noncomm_ring
    _ = -mx2 * (dy ^ 2 * Q) * dy + Q * (dy * mx2) * dy ^ 2 +
          ((mx * dx * Q) * dy - Q * (dy * (mx * dx))) := by noncomm_ring
    _ = -mx2 * (Q * dy ^ 2) * dy + Q * (mx2 * dy) * dy ^ 2 := by
          rw [hdy2Q, hdy_mx2, hQmxdx, hdy_mxdx]; noncomm_ring
    _ = (Q * mx2 - mx2 * Q) * dy ^ 3 := by noncomm_ring
    _ = (4 : ℝ) • (mx2 * dy ^ 3) := by rw [hQ_mx2, smul_mul_assoc]

private lemma abstract_P0_eq_form {A : Type*} [Ring A] [Algebra ℝ A] {mx2 dy mxdx Q : A}
    (hQ : Q = (2 : ℝ) • mxdx + 1) :
    -mx2 * dy ^ 2 + mxdx = -mx2 * dy ^ 2 + (Q - 1) * (1 / 2 : ℝ) • (1 : A) := by
  rw [hQ]; simp only [add_sub_cancel_right, mul_smul_comm, mul_one, smul_smul]; norm_num

private lemma abstract_Q_sq_eq_form {A : Type*} [Ring A] [Algebra ℝ A] {mx2dx2 mxdx Q : A}
    (hQ2 : Q ^ 2 = (4 : ℝ) • mx2dx2 + (8 : ℝ) • mxdx + 1)
    (hQ : Q = (2 : ℝ) • mxdx + 1) :
    Q ^ 2 = (4 : ℝ) • mx2dx2 + (4 : ℝ) • (Q - 1) + 1 := by
  rw [hQ2, hQ]; simp only [add_sub_cancel_right, smul_smul]; norm_num

private lemma abstract_comm_P2_P1 {A : Type*} [Ring A] [Algebra ℝ A] {a₁ c₂ : ℝ}
    {H phi xdx dy P2 Q P1 : A}
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hP1 : P1 = Q * dy)
    (hQ : Q = (2 : ℝ) • xdx + 1)
    (hdyP1 : Commute dy P1)
    (hHdy : comm H dy = 0)
    (hHxdx : comm H xdx = -(2 : ℝ) • (phi * P2)) :
    P2 * P1 - P1 * P2 = -(4 * a₁) • (phi * P2 * dy) := by
  rw [← comm_def]
  conv_lhs =>
    rw [hP2, comm_add_left, comm_of_commute (hdyP1.pow_left 2), zero_add, comm_add_left,
      comm_smul_left, comm_smul_left, comm_one_left, smul_zero, add_zero, hP1, comm_mul_right,
      hHdy, mul_zero, add_zero, hQ, comm_add_right, comm_one_right, add_zero, comm_smul_right,
      hHxdx]
  simp only [neg_smul, smul_neg, neg_mul, smul_mul_assoc, smul_smul]; module

private lemma abstract_comm_P2_y2 {A : Type*} [Ring A] [Algebra ℝ A] {a₁ c₂ : ℝ}
    {H phi y y2 dy P2 : A}
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hdy2_y2 : comm (dy ^ 2) y2 = (2 : ℝ) • ((2 : ℝ) • y * dy) + (2 : ℝ) • 1)
    (hHy2 : comm H y2 = phi * ((4 : ℝ) • (y * dy) + (2 : ℝ) • 1))
    (hphiy : phi * y = y * phi) :
    P2 * y2 - y2 * P2 =
      (4 : ℝ) • (y * (1 + a₁ • phi) * dy) + (2 : ℝ) • (1 + a₁ • phi) := by
  rw [← comm_def, hP2, comm_add_left, hdy2_y2, comm_add_left, comm_smul_left, comm_smul_left,
    comm_one_left, smul_zero, add_zero, hHy2]
  simp only [mul_add, add_mul, mul_one, smul_add, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_assoc]
  rw [← mul_assoc phi y, hphiy]
  simp only [mul_assoc]; module

private lemma abstract_comm_P1_y2 {A : Type*} [Ring A] [Algebra ℝ A] {P1 y y2 Q : A}
    (hy2 : y2 = y * y) (hP1y : P1 * y - y * P1 = Q) (hQy : comm Q y = 0) :
    P1 * y2 - y2 * P1 = (2 : ℝ) • (y * Q) := by
  have hq : Q * y = y * Q := ((comm_eq_zero_iff_commute Q y).mp hQy).eq
  calc P1 * y2 - y2 * P1
      = (P1 * y - y * P1) * y + y * (P1 * y - y * P1) := by rw [hy2]; noncomm_ring
    _ = Q * y + y * Q := by rw [hP1y]
    _ = (2 : ℝ) • (y * Q) := by rw [hq, two_smul ℝ]

private lemma abstract_comm_P0_y {A : Type*} [Ring A] [Algebra ℝ A] {mx2 mx dx dy y P0 : A}
    (hP0 : P0 = -mx2 * dy ^ 2 + mx * dx)
    (hmx2_y : comm mx2 y = 0) (hmx_y : comm mx y = 0)
    (hdy2_y : comm (dy ^ 2) y = (2 : ℝ) • dy) (hdx_y : comm dx y = 0) :
    P0 * y - y * P0 = (-2 : ℝ) • (mx2 * dy) := by
  rw [← comm_def, hP0, comm_add_left, comm_mul_left, comm_neg_left, hmx2_y, neg_zero, zero_mul,
    add_zero, hdy2_y, comm_mul_left, hdx_y, mul_zero, zero_add, hmx_y, zero_mul, add_zero]
  simp only [neg_mul, mul_smul_comm, neg_smul]; module

private lemma abstract_comm_P0_P2 {A : Type*} [Ring A] [Algebra ℝ A] {a₁ c₂ : ℝ}
    {H phi mx2 xdx dy P2 Q P1 P0 : A}
    (hP0 : P0 = -mx2 * dy ^ 2 + xdx)
    (hP2 : P2 = dy ^ 2 + (a₁ • H + c₂ • 1))
    (hP1 : P1 = Q * dy)
    (hdyP0 : Commute dy P0)
    (hHdy2 : comm H (dy ^ 2) = 0)
    (hHmx2 : comm H mx2 = (2 : ℝ) • (phi * Q))
    (hHxdx : comm H xdx = -(2 : ℝ) • (phi * P2)) :
    P0 * P2 - P2 * P0 = (2 * a₁) • (phi * P1 * dy + phi * P2) := by
  rw [← comm_def, comm_antisymm]
  conv_lhs =>
    rw [hP2, comm_add_left, comm_of_commute (hdyP0.pow_left 2), zero_add, comm_add_left,
      comm_smul_left, comm_smul_left, comm_one_left, smul_zero, add_zero, hP0, comm_add_right,
      comm_mul_right, comm_neg_right, hHdy2, mul_zero, add_zero, hHmx2, hHxdx]
  rw [hP1]
  simp only [neg_mul, smul_add, smul_neg, neg_smul, smul_mul_assoc, smul_smul, mul_assoc, sq]
  module

private lemma abstract_comm_X2_F {A : Type*} [Ring A] [Algebra ℝ A] {a₁ a₂ c₂ : ℝ}
    {H φ my my2 mx2 dx dy P2 P1 P0 Q B X₂ F : A}
    (hX2 : X₂ = my2 * P2 + my * P1 + P0) (hF : F = (2 : ℝ) • (my * P2) + P1)
    (hF_comm : dy * X₂ - X₂ * dy = F) (hP2 : P2 = dy ^ 2 + B) (hB : B = a₁ • H + c₂ • 1)
    (hP1 : P1 = Q * dy) (hP0 : P0 = -mx2 * dy ^ 2 + (Q - 1) * (1 / 2 : ℝ) • 1)
    (hQ2 : Q ^ 2 = (4 : ℝ) • (mx2 * dx ^ 2) + (4 : ℝ) • (Q - 1) + 1)
    (hsubH : (a₂ • 1 - a₁ • mx2) * H = mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1))
    (hmy2 : my2 = my * my) (hdyP2 : dy * P2 = P2 * dy) (hdyP1 : dy * P1 = P1 * dy)
    (hP2y : P2 * my - my * P2 = (2 : ℝ) • ((1 + a₁ • φ) * dy))
    (hP2y2 : P2 * my2 - my2 * P2 = (4 : ℝ) • (my * (1 + a₁ • φ) * dy) + (2 : ℝ) • (1 + a₁ • φ))
    (hP1y : P1 * my - my * P1 = Q) (hP1y2 : P1 * my2 - my2 * P1 = (2 : ℝ) • (my * Q))
    (hP0y : P0 * my - my * P0 = (-2 : ℝ) • (mx2 * dy))
    (hP2P1 : P2 * P1 - P1 * P2 = -(4 * a₁) • (φ * P2 * dy))
    (hP0P2 : P0 * P2 - P2 * P0 = (2 * a₁) • (φ * P1 * dy + φ * P2))
    (hP0P1 : P0 * P1 - P1 * P0 = (4 : ℝ) • (mx2 * dy ^ 3)) :
    comm X₂ F = (-2 : ℝ) • anticomm dy X₂ + dy - (4 * a₂) • (H * dy) := by
  have hc1 : comm (my2 * P2) (my * P2) =
      -(2 : ℝ) • (my2 * (1 + a₁ • φ) * P2 * dy) - (2 : ℝ) • (my * (1 + a₁ • φ) * P2) := by
    rw [comm_def]
    calc my2 * P2 * (my * P2) - my * P2 * (my2 * P2)
        = my2 * (P2 * my - my * P2) * P2 - my * (P2 * my2 - my2 * P2) * P2 := by
            rw [hmy2]; noncomm_ring
      _ = _ := by
            rw [hP2y, hP2y2]
            simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hdyP2, hmy2]
            module
  have hc2 : comm (my2 * P2) P1 = -(4 * a₁) • (my2 * φ * P2 * dy) - (2 : ℝ) • (my * Q * P2) := by
    rw [comm_def]
    calc my2 * P2 * P1 - P1 * (my2 * P2)
        = my2 * (P2 * P1 - P1 * P2) - (P1 * my2 - my2 * P1) * P2 := by noncomm_ring
      _ = _ := by rw [hP2P1, hP1y2]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hc3 : comm (my * P1) (my * P2) = my * Q * P2 + (4 * a₁) • (my2 * φ * P2 * dy) -
      (2 : ℝ) • (my * (1 + a₁ • φ) * P1 * dy) := by
    rw [comm_def]
    calc my * P1 * (my * P2) - my * P2 * (my * P1)
        = my * ((P1 * my - my * P1) * P2 - my * (P2 * P1 - P1 * P2) -
            (P2 * my - my * P2) * P1) := by noncomm_ring
      _ = _ := by
            rw [hP1y, hP2P1, hP2y]
            simp only [mul_sub, smul_mul_assoc, mul_smul_comm]
            rw [mul_assoc (1 + a₁ • φ) dy P1, hdyP1]
            simp only [mul_assoc, hmy2]; module
  have hc4 : comm (my * P1) P1 = -(Q ^ 2 * dy) := by
    rw [comm_def]
    calc my * P1 * P1 - P1 * (my * P1) = -(P1 * my - my * P1) * P1 := by noncomm_ring
      _ = -(Q ^ 2 * dy) := by rw [hP1y, hP1, neg_mul, ← mul_assoc, sq]
  have hc5 : comm P0 (my * P2) =
      -(2 : ℝ) • (mx2 * P2 * dy) + (2 * a₁) • (my * φ * P1 * dy + my * φ * P2) := by
    rw [comm_def]
    calc P0 * (my * P2) - my * P2 * P0
        = (P0 * my - my * P0) * P2 + my * (P0 * P2 - P2 * P0) := by noncomm_ring
      _ = _ := by
            rw [hP0y, hP0P2]
            simp only [mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc, hdyP2]
  have hsub4 : (4 * a₂) • H - (4 * a₁) • (mx2 * H) =
      (4 : ℝ) • (mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1)) := by
    simpa only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul] using
      congrArg ((4 : ℝ) • ·) hsubH
  have hcore : -Q ^ 2 - (4 : ℝ) • (mx2 * P2) + (4 : ℝ) • (mx2 * dy ^ 2) =
      -(4 : ℝ) • P0 - (2 : ℝ) • Q + 1 - (4 * a₂) • H := by
    rw [← sub_eq_zero, hQ2, hP2, hB, hP0]
    calc _ = ((4 * a₂) • H - (4 * a₁) • (mx2 * H)) -
          (4 : ℝ) • (mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1)) := by
          simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_sub, smul_smul, neg_mul]
          module
      _ = 0 := by rw [hsub4, sub_self]
  have hQ2dy : Q ^ 2 * dy = (4 : ℝ) • (P0 * dy) + (2 : ℝ) • P1 - dy + (4 * a₂) • (H * dy) -
      (4 : ℝ) • (mx2 * P2 * dy) + (4 : ℝ) • (mx2 * dy ^ 3) := by
    calc Q ^ 2 * dy = Q ^ 2 * dy +
          ((-Q ^ 2 - (4 : ℝ) • (mx2 * P2) + (4 : ℝ) • (mx2 * dy ^ 2)) -
            (-(4 : ℝ) • P0 - (2 : ℝ) • Q + 1 - (4 * a₂) • H)) * dy := by
          rw [hcore, sub_self, zero_mul, add_zero]
      _ = _ := by
          simp only [sub_mul, add_mul, neg_mul, smul_mul_assoc, one_mul, hP1, mul_assoc,
            show dy ^ 2 * dy = dy ^ 3 by noncomm_ring]; module
  have hAnti : (-2 : ℝ) • anticomm dy X₂ + dy - (4 * a₂) • (H * dy) =
      -(4 : ℝ) • (my2 * P2 * dy + my * P1 * dy + P0 * dy) - (4 : ℝ) • (my * P2) -
        (2 : ℝ) • P1 + dy - (4 * a₂) • (H * dy) := by
    rw [anticomm_def, show dy * X₂ + X₂ * dy = (2 : ℝ) • (X₂ * dy) + (dy * X₂ - X₂ * dy) by
      rw [two_smul ℝ]; abel, hF_comm, hX2, hF]
    simp only [add_mul, smul_add, smul_smul, mul_assoc]; module
  rw [hAnti, hX2, hF, comm_add_left, comm_add_left, comm_add_right, comm_add_right, comm_add_right,
    comm_smul_right, comm_smul_right, comm_smul_right, hc1, hc2, hc3, hc4, hc5,
    comm_def P0 P1, hP0P1, hQ2dy]
  simp only [mul_add, add_mul, mul_one, smul_add, smul_sub, smul_neg, neg_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

private lemma abstract_casimir_eq {A : Type*} [Ring A] [Algebra ℝ A] {a₁ a₂ c₂ : ℝ}
    {H φ my my2 mx2 dx dy P2 P1 P0 Q B X₂ F : A}
    (hX2 : X₂ = my2 * P2 + my * P1 + P0) (hF : F = (2 : ℝ) • (my * P2) + P1)
    (hF_comm : dy * X₂ - X₂ * dy = F) (hP2 : P2 = dy ^ 2 + B) (hB : B = a₁ • H + c₂ • 1)
    (hP1 : P1 = Q * dy) (hP0 : P0 = -mx2 * dy ^ 2 + (Q - 1) * (1 / 2 : ℝ) • 1)
    (hQ2 : Q ^ 2 = (4 : ℝ) • (mx2 * dx ^ 2) + (4 : ℝ) • (Q - 1) + 1)
    (hsubH : (a₂ • 1 - a₁ • mx2) * H = mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1))
    (hmy2 : my2 = my * my) (hdyP2 : dy * P2 = P2 * dy) (hdyQ : dy * Q = Q * dy)
    (hHX2 : H * X₂ = X₂ * H) (hdyF : dy * F - F * dy = (2 : ℝ) • B + (2 : ℝ) • dy ^ 2)
    (hP2y : P2 * my - my * P2 = (2 : ℝ) • ((1 + a₁ • φ) * dy))
    (hP1y : P1 * my - my * P1 = Q)
    (hP2P1 : P2 * P1 - P1 * P2 = -(4 * a₁) • (φ * P2 * dy)) :
    F ^ 2 - (2 : ℝ) • (dy ^ 2 * X₂ + X₂ * dy ^ 2) +
        ((5 : ℝ) • 1 - (4 * a₂) • H) * dy ^ 2 - (4 : ℝ) • (B * X₂) =
      -(2 : ℝ) • B := by
  have hBX2 : B * X₂ = X₂ * B := by
    rw [hB]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hHX2]
  have hanti2 : dy ^ 2 * X₂ + X₂ * dy ^ 2 =
      (2 : ℝ) • (X₂ * dy ^ 2) + (2 : ℝ) • (F * dy) + (2 : ℝ) • B + (2 : ℝ) • dy ^ 2 := by
    calc dy ^ 2 * X₂ + X₂ * dy ^ 2
        = (2 : ℝ) • (X₂ * dy ^ 2) + (2 : ℝ) • (F * dy) + (dy * F - F * dy) := by
          rw [← hF_comm, two_smul ℝ, two_smul ℝ]; noncomm_ring
      _ = _ := by rw [hdyF]; module
  have hF2 : F ^ 2 = (4 : ℝ) • (my2 * P2 ^ 2) + (8 : ℝ) • (my * P2 * dy) +
      (4 : ℝ) • (my * P1 * P2) + (2 : ℝ) • (Q * P2) + Q ^ 2 * dy ^ 2 := by
    have hp1 : my * P2 * (my * P2) = my2 * P2 ^ 2 + (2 : ℝ) • (my * P2 * dy) +
        (2 * a₁) • (my * φ * P2 * dy) := by
      calc my * P2 * (my * P2) = my * (P2 * my - my * P2) * P2 + (my * my) * (P2 * P2) := by
            noncomm_ring
        _ = _ := by
            rw [hP2y, ← hmy2, ← sq]
            simp only [mul_add, add_mul, one_mul, mul_smul_comm, smul_mul_assoc, smul_add,
              smul_smul, mul_assoc, hdyP2]; module
    have hp2 : my * P2 * P1 + P1 * (my * P2) =
        (2 : ℝ) • (my * P1 * P2) - (4 * a₁) • (my * φ * P2 * dy) + Q * P2 := by
      calc my * P2 * P1 + P1 * (my * P2)
          = (2 : ℝ) • (my * P1 * P2) + my * (P2 * P1 - P1 * P2) + (P1 * my - my * P1) * P2 := by
            rw [two_smul ℝ]; noncomm_ring
        _ = _ := by
            rw [hP2P1, hP1y]; simp only [mul_neg, mul_smul_comm, mul_assoc, neg_smul]; module
    have hp3 : P1 ^ 2 = Q ^ 2 * dy ^ 2 := by
      calc P1 ^ 2 = Q * (dy * Q) * dy := by rw [sq, hP1]; noncomm_ring
        _ = Q ^ 2 * dy ^ 2 := by rw [hdyQ]; noncomm_ring
    calc F ^ 2 = ((2 : ℝ) • (my * P2) + P1) * ((2 : ℝ) • (my * P2) + P1) := by rw [hF, sq]
      _ = (4 : ℝ) • (my * P2 * (my * P2)) + (2 : ℝ) • (my * P2 * P1 + P1 * (my * P2)) + P1 ^ 2 := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq]; module
      _ = _ := by rw [hp1, hp2, hp3]; simp only [smul_add, smul_sub, smul_smul]; module
  have hFdy : F * dy = (2 : ℝ) • (my * P2 * dy) + Q * dy ^ 2 := by
    rw [hF, add_mul, smul_mul_assoc, hP1, mul_assoc Q dy dy, ← sq]
  have hX2P2 : X₂ * P2 = my2 * P2 ^ 2 + my * P1 * P2 + P0 * P2 := by
    rw [hX2]; simp only [add_mul, mul_assoc, sq]
  have hQ_P0 : (2 : ℝ) • Q - (4 : ℝ) • P0 - (2 : ℝ) • 1 = (4 : ℝ) • (mx2 * dy ^ 2) := by
    rw [hP0]; simp only [smul_add, smul_sub, smul_neg, neg_mul, mul_smul_comm, smul_smul, mul_one]
    module
  have hQP0B : (2 : ℝ) • (Q * P2) - (4 : ℝ) • (P0 * P2) - (2 : ℝ) • B =
      (4 : ℝ) • (mx2 * P2 * dy ^ 2) + (2 : ℝ) • dy ^ 2 := by
    have hdy2P2 : dy ^ 2 * P2 = P2 * dy ^ 2 := (Commute.pow_left hdyP2 2).eq
    have hmul := congrArg (· * P2) hQ_P0
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc mx2 (dy ^ 2) P2, hdy2P2,
      ← mul_assoc mx2 P2 (dy ^ 2)] at hmul
    calc _ = ((2 : ℝ) • (Q * P2) - (4 : ℝ) • (P0 * P2) - (2 : ℝ) • P2) + (2 : ℝ) • (P2 - B) := by
          simp only [smul_sub]; module
      _ = _ := by rw [hmul, hP2]; simp only [add_sub_cancel_right]
  have hcoeff : ((4 : ℝ) • (mx2 * P2) + (Q ^ 2 - (4 : ℝ) • Q + (3 : ℝ) • 1 - (4 * a₂) • H)) *
      dy ^ 2 = 0 := by
    have hsub4 : (4 * a₂) • H - (4 * a₁) • (mx2 * H) =
        (4 : ℝ) • (mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1)) := by
      simpa only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul] using
        congrArg ((4 : ℝ) • ·) hsubH
    have h0 : (4 : ℝ) • (mx2 * P2) + (Q ^ 2 - (4 : ℝ) • Q + (3 : ℝ) • 1 - (4 * a₂) • H) = 0 := by
      rw [hP2, hB, hQ2]
      calc _ = (4 : ℝ) • (mx2 * (dx ^ 2 + dy ^ 2 + c₂ • 1)) -
            ((4 * a₂) • H - (4 * a₁) • (mx2 * H)) := by
            simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_sub, smul_smul]; module
        _ = 0 := by rw [hsub4, sub_self]
    rw [h0, zero_mul]
  have hsum : F ^ 2 - (2 : ℝ) • (dy ^ 2 * X₂ + X₂ * dy ^ 2) +
      ((5 : ℝ) • 1 - (4 * a₂) • H) * dy ^ 2 - (4 : ℝ) • (B * X₂) + (2 : ℝ) • B = 0 := by
    calc _ = F ^ 2 - (4 : ℝ) • (F * dy) + ((1 : ℝ) • 1 - (4 * a₂) • H) * dy ^ 2 -
            (4 : ℝ) • (X₂ * P2) - (2 : ℝ) • B := by
          rw [hanti2, hBX2, hP2]; simp only [sub_mul, mul_add, smul_mul_assoc, one_mul]; module
      _ = ((2 : ℝ) • (Q * P2) - (4 : ℝ) • (P0 * P2) - (2 : ℝ) • B) +
            (Q ^ 2 * dy ^ 2 - (4 : ℝ) • (Q * dy ^ 2) +
              ((1 : ℝ) • 1 - (4 * a₂) • H) * dy ^ 2) := by
          rw [hF2, hFdy, hX2P2]; module
      _ = ((4 : ℝ) • (mx2 * P2) + (Q ^ 2 - (4 : ℝ) • Q + (3 : ℝ) • 1 - (4 * a₂) • H)) *
            dy ^ 2 := by
          rw [hQP0B]; simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]; module
      _ = 0 := hcoeff
  exact eq_neg_of_add_eq_zero_left hsum |>.trans (by rw [neg_smul])

private lemma abstract_eq19 {A : Type*} [Ring A] [Algebra ℝ A] {a₁ a₂ c₂ : ℝ}
    {X₁ X₂ F H : A}
    (hF : X₁ * X₂ - X₂ * X₁ = F)
    (hX₁F : X₁ * F - F * X₁ = (2 * a₁) • H + (2 : ℝ) • X₁ ^ 2 + (2 * c₂) • 1)
    (hcas : F ^ 2 - (2 : ℝ) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) +
        ((5 : ℝ) • 1 - (4 * a₂) • H) * X₁ ^ 2 - (4 : ℝ) • ((a₁ • H + c₂ • 1) * X₂) =
      (-2 : ℝ) • (a₁ • H + c₂ • 1)) :
    F ^ 2 - (4 / 3 : ℝ) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) -
        (4 : ℝ) • ((a₁ • H + c₂ • 1) * X₂) + ((11 / 3 : ℝ) • 1 - (4 * a₂) • H) * X₁ ^ 2 -
        (4 / 3 : ℝ) • (X₁ * X₂ * X₁) + (2 / 3 * a₁) • H + (2 / 3 * c₂) • 1 = 0 := by
  have hd : X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2 - (2 : ℝ) • (X₁ * X₂ * X₁) =
      (2 * a₁) • H + (2 : ℝ) • X₁ ^ 2 + (2 * c₂) • 1 := by
    rw [show X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2 - (2 : ℝ) • (X₁ * X₂ * X₁) =
        X₁ * (X₁ * X₂ - X₂ * X₁) - (X₁ * X₂ - X₂ * X₁) * X₁ by rw [two_smul ℝ]; noncomm_ring,
      hF, hX₁F]
  calc _ = (F ^ 2 - (2 : ℝ) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) + ((5 : ℝ) • 1 - (4 * a₂) • H) * X₁ ^ 2 -
          (4 : ℝ) • ((a₁ • H + c₂ • 1) * X₂) + (2 : ℝ) • (a₁ • H + c₂ • 1)) +
          ((2 / 3 : ℝ) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2 - (2 : ℝ) • (X₁ * X₂ * X₁)) -
            (2 / 3 : ℝ) • ((2 * a₁) • H + (2 : ℝ) • X₁ ^ 2 + (2 * c₂) • 1)) := by
          simp only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_add, smul_smul]; module
    _ = 0 := by rw [hcas, neg_smul, neg_add_cancel, hd, sub_self, add_zero]

end AbstractAlgebra

section PDEOperators

private lemma partialX_one {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    SmoothSection.partialX U hU 1 = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection U)), SmoothSection.partialX_const]

private lemma partialY_one {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    SmoothSection.partialY U hU 1 = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection U)), SmoothSection.partialY_const]

/-- Hamiltonian `\hat{\mathcal{H}}_2 = φ₂(x)(∂_x^2 + ∂_y^2) + c₂ φ₂(x)`. -/
@[expose] noncomputable def ham2 (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
      SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂) +
    c₂ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂)

/-- Repaired symmetry `\hat{X}_1 = ∂_y` commuting with `ham2`. -/
@[expose] noncomputable def pdeX₁Fix (a₁ a₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)

/-- Literal misprinted `\hat{X}_1 = ∂_x` on line 409 of `arXiv:2302.11945v1`. -/
@[expose] noncomputable def pdeX₁Paper (a₁ a₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)

/-- Quadratic symmetry integral `\hat{X}_2` from Section 3.2 (lines 409–411). -/
@[expose] noncomputable def pdeX₂ (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  (2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _) *
      SmoothSection.mulOp (SmoothSection.coordY _) *
      SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) *
      SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) +
    SmoothSection.mulOp (SmoothSection.coordY _ ^ 2 - SmoothSection.coordX _ ^ 2) *
      SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
    SmoothSection.mulOp (SmoothSection.coordX _) *
      SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) +
    SmoothSection.mulOp (SmoothSection.coordY _) *
      SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) +
    a₁ • (SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) *
      SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
      SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂)) +
    (a₂ * c₂) • (SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) *
      SmoothSection.mulOp (darbouxTwoDenom a₁ a₂))

/-- Cubic symmetry generator `\hat{F} = [\hat{X}_1, \hat{X}_2]`. -/
@[expose] noncomputable def pdeF (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  comm (pdeX₁Fix a₁ a₂) (pdeX₂ a₁ a₂ c₂)

/-- Casimir operator `K₂` of the 2D PDE realization on `SmoothSection (darbouxTwoDomain a₁ a₂)`. -/
@[expose] noncomputable def pdeCasimir (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  pdeF a₁ a₂ c₂ ^ 2 -
    (2 : ℝ) • (pdeX₁Fix a₁ a₂ ^ 2 * pdeX₂ a₁ a₂ c₂ + pdeX₂ a₁ a₂ c₂ * pdeX₁Fix a₁ a₂ ^ 2) +
    ((5 : ℝ) • 1 - (4 * a₂) • ham2 a₁ a₂ c₂) * pdeX₁Fix a₁ a₂ ^ 2 -
    (4 : ℝ) • ((a₁ • ham2 a₁ a₂ c₂ + c₂ • 1) * pdeX₂ a₁ a₂ c₂)

private noncomputable def pdeB (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  a₁ • ham2 a₁ a₂ c₂ + c₂ • 1

private noncomputable def pdeP₂ (a₁ a₂ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 + pdeB a₁ a₂ c₂

private noncomputable def pdeQ (a₁ a₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  (2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _) *
      SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) + 1

private noncomputable def pdeP₁ (a₁ a₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  pdeQ a₁ a₂ * SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)

private noncomputable def pdeP₀ (a₁ a₂ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂)) :=
  -SmoothSection.mulOp (SmoothSection.coordX _ ^ 2) *
      SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
    SmoothSection.mulOp (SmoothSection.coordX _) *
      SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)

private lemma ham2_eq (a₁ a₂ c₂ : ℝ) :
    ham2 a₁ a₂ c₂ = SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        SmoothSection.laplacian (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) +
      c₂ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) :=
  rfl

private lemma pdeB_eq (a₁ a₂ c₂ : ℝ) :
    pdeB a₁ a₂ c₂ = a₁ • ham2 a₁ a₂ c₂ + c₂ • 1 :=
  rfl

private lemma pdeP2_eq_B (a₁ a₂ c₂ : ℝ) :
    pdeP₂ a₁ a₂ c₂ =
      SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
        pdeB a₁ a₂ c₂ :=
  rfl

private lemma pdeP2_eq (a₁ a₂ c₂ : ℝ) :
    pdeP₂ a₁ a₂ c₂ =
      SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
        (a₁ • ham2 a₁ a₂ c₂ + c₂ • 1) := by
  rw [pdeP₂, pdeB]

private lemma pdeQ_eq (a₁ a₂ : ℝ) :
    pdeQ a₁ a₂ =
      (2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂)) + 1 :=
  rfl

private lemma pdeP1_eq (a₁ a₂ : ℝ) :
    pdeP₁ a₁ a₂ = pdeQ a₁ a₂ *
      SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) :=
  rfl

private lemma pdeP0_eq (a₁ a₂ : ℝ) :
    pdeP₀ a₁ a₂ =
      -SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) *
          SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
        SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
          SmoothSection.partialX (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) :=
  rfl

private lemma sub_coordX_sq_mul_ham2 (a₁ a₂ c₂ : ℝ) :
    (a₂ • (1 : Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂))) -
        a₁ • SmoothSection.mulOp (U := darbouxTwoDomain a₁ a₂)
          (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2)) *
        ham2 a₁ a₂ c₂ =
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) *
        (SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂) + c₂ • 1) := by
  have hmul : (a₂ • (1 : Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂))) -
        a₁ • SmoothSection.mulOp (U := darbouxTwoDomain a₁ a₂)
          (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2)) *
      SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) =
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) := by
    rw [← SmoothSection.mulOp_one, ← SmoothSection.mulOp_smul, ← SmoothSection.mulOp_smul,
      ← SmoothSection.mulOp_sub, ← SmoothSection.mulOp_mul, sub_coordX_sq_mul_phi2]
  rw [ham2, show SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
      SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂) +
      c₂ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) =
      SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        (SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂) + c₂ • 1) by
      rw [mul_add, mul_smul_comm, mul_one], ← mul_assoc, hmul]

private lemma comm_ham2_mulOp_liftY (a₁ a₂ c₂ : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ darbouxTwoDomain a₁ a₂, ContDiffAt ℝ ∞ φ p.2) :
    comm (ham2 a₁ a₂ c₂)
        (SmoothSection.mulOp (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ)) =
      SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        ((2 : ℝ) • (SmoothSection.mulOp (SmoothSection.partialY (darbouxTwoDomain a₁ a₂)
            (isOpen_darbouxTwoDomain a₁ a₂)
            (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ)) *
            SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂)) +
          SmoothSection.mulOp (SmoothSection.partialY (darbouxTwoDomain a₁ a₂)
            (isOpen_darbouxTwoDomain a₁ a₂)
            (SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂)
              (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ)))) := by
  have hcg := comm_of_commute (SmoothSection.commute_mulOp (darbouxTwoPhi2 a₁ a₂)
    (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ))
  have hpx : SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ) = 0 :=
    SmoothSection.partialX_liftY (isOpen_darbouxTwoDomain a₁ a₂) hφ
  have hlap : SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ) =
      SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)
        (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)
          (SmoothSection.liftY (darbouxTwoDomain a₁ a₂) φ hφ)) := by
    rw [SmoothSection.laplacian_def, LinearMap.add_apply, sq, sq, mul_apply_eq_comp,
      mul_apply_eq_comp, hpx, map_zero, zero_add]
  rw [ham2, comm_add_left, comm_smul_left, hcg, smul_zero, add_zero, comm_mul_left, hcg, zero_mul,
    add_zero, SmoothSection.comm_laplacian_mulOp, hpx, SmoothSection.mulOp_zero, zero_mul, zero_add,
    hlap]

private lemma comm_ham2_mulOp_y (a₁ a₂ c₂ : ℝ) :
    comm (ham2 a₁ a₂ c₂) (SmoothSection.mulOp (SmoothSection.coordY _)) =
      (2 : ℝ) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) := by
  have h := comm_ham2_mulOp_liftY a₁ a₂ c₂ (fun _ _ ↦ contDiffAt_id)
  rwa [← SmoothSection.coordY_def, SmoothSection.partialY_coordY,
    partialY_one (isOpen_darbouxTwoDomain a₁ a₂), SmoothSection.mulOp_one,
    SmoothSection.mulOp_zero, add_zero, one_mul, mul_smul_comm] at h

private lemma comm_ham2_mulOp_y_sq (a₁ a₂ c₂ : ℝ) :
    comm (ham2 a₁ a₂ c₂) (SmoothSection.mulOp (SmoothSection.coordY _ ^ 2)) =
      SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        ((4 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordY _) *
            SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) + (2 : ℝ) • 1) := by
  have hy_dy : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) *
      SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) =
      SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) + 1 := by
    have h := SmoothSection.comm_partialY_mulOp (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))
    rw [SmoothSection.partialY_coordY, SmoothSection.mulOp_one, comm_def] at h
    exact eq_add_of_sub_eq' h
  rw [show SmoothSection.coordY (darbouxTwoDomain a₁ a₂) ^ 2 =
      SmoothSection.coordY (darbouxTwoDomain a₁ a₂) *
        SmoothSection.coordY (darbouxTwoDomain a₁ a₂) from sq _,
    SmoothSection.mulOp_mul]
  exact abstract_comm_H_y2 (comm_ham2_mulOp_y a₁ a₂ c₂)
    (SmoothSection.commute_mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))
      (darbouxTwoPhi2 a₁ a₂)).eq
    hy_dy

private lemma comm_ham2_mulOp_x_sq (a₁ a₂ c₂ : ℝ) :
    comm (ham2 a₁ a₂ c₂) (SmoothSection.mulOp (SmoothSection.coordX _ ^ 2)) =
      (2 : ℝ) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) * pdeQ a₁ a₂) := by
  have hcx := comm_of_commute (SmoothSection.commute_mulOp (darbouxTwoPhi2 a₁ a₂)
    (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2))
  have hpy : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) = 0 := by
    rw [sq, SmoothSection.partialY_mul, SmoothSection.partialY_coordX, zero_mul, mul_zero, add_zero]
  have hpx : SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) =
      (2 : ℝ) • SmoothSection.coordX (darbouxTwoDomain a₁ a₂) := by
    rw [sq, SmoothSection.partialX_mul, SmoothSection.partialX_coordX, one_mul, mul_one,
      ← two_smul ℝ]
  have hlap : SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) = (2 : ℝ) • 1 := by
    rw [SmoothSection.laplacian_def, LinearMap.add_apply,
      pow_two (SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)),
      pow_two (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)),
      mul_apply_eq_comp, mul_apply_eq_comp, hpy, map_zero, add_zero, hpx, map_smul,
      SmoothSection.partialX_coordX]
  have hL : comm (SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2)) =
      (2 : ℝ) • ((2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂))) + (2 : ℝ) • 1 := by
    rw [SmoothSection.comm_laplacian_mulOp, hpx, hpy, hlap, SmoothSection.mulOp_zero, zero_mul,
      add_zero, SmoothSection.mulOp_smul, SmoothSection.mulOp_smul, SmoothSection.mulOp_one,
      smul_mul_assoc]
  rw [ham2]
  exact abstract_comm_H_x2 hcx hL (pdeQ_eq a₁ a₂)

private lemma comm_ham2_mulX_partialX (a₁ a₂ c₂ : ℝ) :
    comm (ham2 a₁ a₂ c₂)
      (SmoothSection.mulOp (SmoothSection.coordX _) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) =
      -(2 : ℝ) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) * pdeP₂ a₁ a₂ c₂) := by
  have hL_x_dx : comm (SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) =
      (2 : ℝ) • SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 := by
    have hLdx := comm_of_commute
      (SmoothSection.commute_partialX_laplacian (isOpen_darbouxTwoDomain a₁ a₂)).symm
    have hLx : comm (SmoothSection.laplacian _ (isOpen_darbouxTwoDomain a₁ a₂))
        (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂))) =
        (2 : ℝ) • SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) := by
      rw [SmoothSection.laplacian_def, comm_add_left, SmoothSection.comm_partialX_sq_mulOp,
        SmoothSection.comm_partialY_sq_mulOp, SmoothSection.partialX_coordX,
        SmoothSection.partialY_coordX, partialX_one (isOpen_darbouxTwoDomain a₁ a₂), map_zero,
        SmoothSection.mulOp_one, SmoothSection.mulOp_zero]
      exact abstract_2_1_dx _ _
    rw [comm_mul_right, hLdx, mul_zero, add_zero, hLx, smul_mul_assoc, sq]
  have hphi_xdx : comm (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) =
      -(2 : ℝ) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) *
        (1 + a₁ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂))) := by
    have hcm := comm_of_commute (SmoothSection.commute_mulOp (darbouxTwoPhi2 a₁ a₂)
      (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)))
    rw [comm_mul_right, hcm, zero_mul, zero_add,
      SmoothSection.comm_mulOp_partialX, mul_neg, ← SmoothSection.mulOp_mul,
      coordX_mul_partialX_phi2, SmoothSection.mulOp_smul, SmoothSection.mulOp_mul,
      SmoothSection.mulOp_add, SmoothSection.mulOp_one, SmoothSection.mulOp_smul, ← neg_smul]
  exact abstract_comm_H_xdx (ham2_eq a₁ a₂ c₂)
    (SmoothSection.laplacian_def (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂))
    (pdeP2_eq a₁ a₂ c₂) hL_x_dx hphi_xdx

private lemma pdeX₂_eq_polyY (a₁ a₂ c₂ : ℝ) :
    pdeX₂ a₁ a₂ c₂ =
      SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) * pdeP₂ a₁ a₂ c₂ +
        SmoothSection.mulOp (SmoothSection.coordY _) * pdeP₁ a₁ a₂ + pdeP₀ a₁ a₂ := by
  have hy_x := SmoothSection.commute_mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂))
    (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))
  have hD : (a₂ * c₂) • SmoothSection.mulOp (darbouxTwoDenom a₁ a₂) =
      c₂ • 1 + (a₁ * c₂) • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) := by
    have h := congrArg (fun s : SmoothSection (darbouxTwoDomain a₁ a₂) ↦
      c₂ • SmoothSection.mulOp s) (denom_sub_phi2_eq_one a₁ a₂)
    simp only [SmoothSection.mulOp_sub, SmoothSection.mulOp_smul, SmoothSection.mulOp_one,
      smul_sub, smul_smul] at h
    exact eq_add_of_sub_eq (by simpa only [mul_comm c₂ a₂, mul_comm c₂ a₁] using h)
  rw [pdeX₂, pdeP₂, pdeP₁, pdeQ, pdeP₀, pdeB, ham2, SmoothSection.mulOp_sub]
  exact abstract_pdeX2_eq_polyY hy_x.eq hD

private lemma commute_partialY_ham2 (a₁ a₂ c₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) (ham2 a₁ a₂ c₂) := by
  have h1 : Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂)) := by
    rw [← comm_eq_zero_iff_commute, SmoothSection.comm_partialY_mulOp,
      partialY_darbouxTwoPhi2, SmoothSection.mulOp_zero]
  exact (h1.mul_right (SmoothSection.commute_partialY_laplacian _)).add_right (h1.smul_right c₂)

theorem ham2_comm_pdeX₁Fix (a₁ a₂ c₂ : ℝ) : comm (ham2 a₁ a₂ c₂) (pdeX₁Fix a₁ a₂) = 0 :=
  comm_of_commute (commute_partialY_ham2 a₁ a₂ c₂).symm

/-- Erratum (Section 3.2, line 409): literal `\hat{X}_1 = ∂_x` fails to commute with `ham2`. -/
theorem erratum_pdeX₁Paper_not_commute :
    comm (ham2 0 1 0) (pdeX₁Paper 0 1) ≠ 0 := by
  intro h
  have happ := congrArg (fun op : Module.End ℝ (SmoothSection (darbouxTwoDomain 0 1)) ↦
    op (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2)) h
  have hp_mem : (1, (0 : ℝ)) ∈ darbouxTwoDomain 0 1 := by simp [darbouxTwoDomain]
  have hphi : darbouxTwoPhi2 (0 : ℝ) 1 = SmoothSection.coordX (darbouxTwoDomain 0 1) ^ 2 := by
    rw [darbouxTwoPhi2, SmoothSection.liftX_def, sq, SmoothSection.coordX_eq_mk,
      SmoothSection.mk_mul]
    refine SmoothSection.mk_eq_of_eqOn fun p _ ↦ ?_
    change p.1 ^ 2 / (1 - 0 * p.1 ^ 2) = p.1 * p.1; ring
  have hdy : SmoothSection.partialY (darbouxTwoDomain 0 1) (isOpen_darbouxTwoDomain 0 1)
      (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2) =
      (2 : ℝ) • SmoothSection.coordY (darbouxTwoDomain 0 1) := by
    rw [sq, SmoothSection.partialY_mul, SmoothSection.partialY_coordY, one_mul, mul_one,
      ← two_smul ℝ]
  have hdx : SmoothSection.partialX (darbouxTwoDomain 0 1) (isOpen_darbouxTwoDomain 0 1)
      (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2) = 0 := by
    rw [sq, SmoothSection.partialX_mul, SmoothSection.partialX_coordY, zero_mul, mul_zero, add_zero]
  have hlhs : ham2 (0 : ℝ) 1 0
      (pdeX₁Paper 0 1 (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2)) = 0 := by
    rw [pdeX₁Paper, hdx, map_zero]
  have hrhs : pdeX₁Paper 0 1
      (ham2 0 1 0 (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2)) =
      (4 : ℝ) • SmoothSection.coordX (darbouxTwoDomain 0 1) := by
    have hH : ham2 (0 : ℝ) 1 0 (SmoothSection.coordY (darbouxTwoDomain 0 1) ^ 2) =
        (2 : ℝ) • SmoothSection.coordX (darbouxTwoDomain 0 1) ^ 2 := by
      rw [ham2, zero_smul, add_zero, mul_apply_eq_comp, SmoothSection.laplacian_def,
        LinearMap.add_apply,
        pow_two (SmoothSection.partialX (darbouxTwoDomain 0 1) (isOpen_darbouxTwoDomain 0 1)),
        pow_two (SmoothSection.partialY (darbouxTwoDomain 0 1) (isOpen_darbouxTwoDomain 0 1)),
        mul_apply_eq_comp, mul_apply_eq_comp, hdx, map_zero, zero_add, hdy, map_smul,
        SmoothSection.partialY_coordY, hphi, SmoothSection.mulOp_apply, mul_smul_comm, mul_one]
    rw [pdeX₁Paper, hH, map_smul, pow_two (SmoothSection.coordX (darbouxTwoDomain 0 1)),
      SmoothSection.partialX_mul, SmoothSection.partialX_coordX, one_mul, mul_one, ← two_smul ℝ,
      smul_smul]
    norm_num
  rw [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hlhs, hrhs,
    LinearMap.zero_apply, zero_sub] at happ
  rw [SmoothSection.coordX_eq_mk, SmoothSection.mk_smul, SmoothSection.mk_neg,
    SmoothSection.zero_eq_mk, SmoothSection.mk_eq_mk_iff] at happ
  have hcoord := happ (1, 0) hp_mem
  norm_num at hcoord

private lemma commute_partialY_pdeP₂ (a₁ a₂ c₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) (pdeP₂ a₁ a₂ c₂) :=
  ((Commute.refl _).pow_right 2).add_right
    (((commute_partialY_ham2 a₁ a₂ c₂).smul_right a₁).add_right
      ((Commute.one_right _).smul_right c₂))

private lemma commute_partialY_coordX (a₁ a₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordX _)) := by
  rw [← comm_eq_zero_iff_commute, SmoothSection.comm_partialY_mulOp,
    SmoothSection.partialY_coordX, SmoothSection.mulOp_zero]

private lemma commute_partialY_pdeQ (a₁ a₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) (pdeQ a₁ a₂) :=
  (((commute_partialY_coordX a₁ a₂).mul_right
    (SmoothSection.commute_partialX_partialY _ _).symm).smul_right 2).add_right
    (Commute.one_right _)

private lemma commute_partialY_pdeP₁ (a₁ a₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) (pdeP₁ a₁ a₂) :=
  (commute_partialY_pdeQ a₁ a₂).mul_right (Commute.refl _)

private lemma commute_partialY_pdeP₀ (a₁ a₂ : ℝ) :
    Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) (pdeP₀ a₁ a₂) := by
  have hcy := commute_partialY_coordX a₁ a₂
  have hcy2 : Commute (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂))
      (-SmoothSection.mulOp (SmoothSection.coordX _ ^ 2)) := by
    rw [sq, SmoothSection.mulOp_mul]; exact (hcy.mul_right hcy).neg_right
  exact (hcy2.mul_right ((Commute.refl _).pow_right 2)).add_right
    (hcy.mul_right (SmoothSection.commute_partialX_partialY _ _).symm)

private lemma comm_partialY_coordY (a₁ a₂ : ℝ) :
    comm (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) = 1 := by
  rw [SmoothSection.comm_partialY_mulOp, SmoothSection.partialY_coordY, SmoothSection.mulOp_one]

private lemma comm_partialX_coordY (a₁ a₂ : ℝ) :
    comm (SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) = 0 := by
  rw [SmoothSection.comm_partialX_mulOp, SmoothSection.partialX_coordY, SmoothSection.mulOp_zero]

private lemma comm_partialY_sq_coordY (a₁ a₂ : ℝ) :
    comm (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2)
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) =
      (2 : ℝ) • SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) := by
  rw [SmoothSection.comm_partialY_sq_mulOp, SmoothSection.partialY_coordY,
    partialY_one (isOpen_darbouxTwoDomain a₁ a₂), SmoothSection.mulOp_one,
    SmoothSection.mulOp_zero, add_zero, one_mul]

private lemma pdeF_eq_polyY (a₁ a₂ c₂ : ℝ) :
    pdeF a₁ a₂ c₂ = (2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordY _) * pdeP₂ a₁ a₂ c₂) +
      pdeP₁ a₁ a₂ := by
  have hdy_y2 : comm (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂) ^ 2)) =
      (2 : ℝ) • SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) := by
    rw [sq, SmoothSection.mulOp_mul, comm_mul_right, comm_partialY_coordY, one_mul, mul_one,
      two_smul ℝ]
  rw [pdeF, pdeX₁Fix, pdeX₂_eq_polyY, comm_add_right, comm_add_right, comm_mul_right,
    comm_mul_right, comm_of_commute (commute_partialY_pdeP₂ a₁ a₂ c₂),
    comm_of_commute (commute_partialY_pdeP₁ a₁ a₂), comm_of_commute (commute_partialY_pdeP₀ a₁ a₂),
    hdy_y2, comm_partialY_coordY, one_mul, mul_zero, mul_zero, add_zero, add_zero, add_zero,
    smul_mul_assoc]

theorem ham2_comm_pdeX₂ (a₁ a₂ c₂ : ℝ) : comm (ham2 a₁ a₂ c₂) (pdeX₂ a₁ a₂ c₂) = 0 := by
  have hHdy : comm (ham2 a₁ a₂ c₂)
      (SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂)) = 0 := by
    rw [← pdeX₁Fix]; exact ham2_comm_pdeX₁Fix a₁ a₂ c₂
  exact abstract_comm_H_X2 (pdeX₂_eq_polyY a₁ a₂ c₂) (pdeP2_eq a₁ a₂ c₂)
    (pdeP1_eq a₁ a₂) (pdeQ_eq a₁ a₂) (pdeP0_eq a₁ a₂) hHdy
    (comm_ham2_mulOp_y a₁ a₂ c₂) (comm_ham2_mulOp_y_sq a₁ a₂ c₂) (comm_ham2_mulOp_x_sq a₁ a₂ c₂)
    (comm_ham2_mulX_partialX a₁ a₂ c₂) (commute_partialY_pdeP₁ a₁ a₂).eq
    (commute_partialY_pdeP₂ a₁ a₂ c₂).eq
    (SmoothSection.commute_mulOp (darbouxTwoPhi2 a₁ a₂)
      (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))).eq

theorem ham2_comm_pdeF (a₁ a₂ c₂ : ℝ) : comm (ham2 a₁ a₂ c₂) (pdeF a₁ a₂ c₂) = 0 := by
  have h1 : Commute (ham2 a₁ a₂ c₂) (pdeX₁Fix a₁ a₂) :=
    (commute_partialY_ham2 a₁ a₂ c₂).symm
  have h2 : Commute (ham2 a₁ a₂ c₂) (pdeX₂ a₁ a₂ c₂) :=
    (comm_eq_zero_iff_commute _ _).mp (ham2_comm_pdeX₂ a₁ a₂ c₂)
  have hF : Commute (ham2 a₁ a₂ c₂) (pdeF a₁ a₂ c₂) := by
    rw [pdeF, comm_def]; exact (h1.mul_right h2).sub_right (h2.mul_right h1)
  exact comm_of_commute hF

theorem comm_pdeX₁Fix_pdeF (a₁ a₂ c₂ : ℝ) :
    comm (pdeX₁Fix a₁ a₂) (pdeF a₁ a₂ c₂) =
      (2 * a₁) • ham2 a₁ a₂ c₂ + (2 : ℝ) • pdeX₁Fix a₁ a₂ ^ 2 + (2 * c₂) • 1 := by
  rw [pdeF_eq_polyY, pdeX₁Fix, comm_add_right, comm_of_commute (commute_partialY_pdeP₁ a₁ a₂),
    add_zero, comm_smul_right, comm_mul_right, comm_of_commute (commute_partialY_pdeP₂ a₁ a₂ c₂),
    mul_zero, add_zero, comm_partialY_coordY, one_mul, pdeP₂, pdeB]
  simp only [smul_add, smul_smul]; module

private lemma sq_pdeQ_eq (a₁ a₂ : ℝ) :
    pdeQ a₁ a₂ ^ 2 = (4 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _ ^ 2) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2) +
      (8 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) + 1 := by
  have hdx_x : SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) *
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) =
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) + 1 := by
    have h := SmoothSection.comm_partialX_mulOp (isOpen_darbouxTwoDomain a₁ a₂)
      (SmoothSection.coordX (darbouxTwoDomain a₁ a₂))
    rw [SmoothSection.partialX_coordX, SmoothSection.mulOp_one, comm_def] at h
    exact eq_add_of_sub_eq' h
  exact abstract_sq_Q_eq (pdeQ_eq a₁ a₂) (by rw [sq, SmoothSection.mulOp_mul]) hdx_x

private lemma comm_pdeP2_y (a₁ a₂ c₂ : ℝ) :
    pdeP₂ a₁ a₂ c₂ * SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) -
      SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) * pdeP₂ a₁ a₂ c₂ =
      (2 : ℝ) • ((1 + a₁ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂)) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) :=
  abstract_comm_P2_y (pdeP2_eq a₁ a₂ c₂) (comm_partialY_sq_coordY a₁ a₂)
    (comm_ham2_mulOp_y a₁ a₂ c₂)

private lemma comm_pdeP1_y (a₁ a₂ : ℝ) :
    pdeP₁ a₁ a₂ * SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) -
      SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) * pdeP₁ a₁ a₂ =
      pdeQ a₁ a₂ ∧
    comm (pdeQ a₁ a₂)
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) = 0 := by
  have hmx_y : comm (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)))
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) = 0 :=
    comm_of_commute (SmoothSection.commute_mulOp _ _)
  have hQx : comm (pdeQ a₁ a₂)
      (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂))) = 0 :=
    abstract_comm_Q_my (pdeQ_eq a₁ a₂) hmx_y (comm_partialX_coordY a₁ a₂)
  exact ⟨abstract_comm_P1_y (pdeP1_eq a₁ a₂) hQx (comm_partialY_coordY a₁ a₂), hQx⟩

private lemma comm_pdeP0_P1 (a₁ a₂ : ℝ) :
    pdeP₀ a₁ a₂ * pdeP₁ a₁ a₂ - pdeP₁ a₁ a₂ * pdeP₀ a₁ a₂ =
      (4 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 3) := by
  have hdx_x2 : comm (SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂))
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2)) =
      (2 : ℝ) • SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) := by
    have h' : SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)
        (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) =
        (2 : ℝ) • SmoothSection.coordX (darbouxTwoDomain a₁ a₂) := by
      rw [sq, SmoothSection.partialX_mul, SmoothSection.partialX_coordX, one_mul, mul_one,
        ← two_smul ℝ]
    rw [SmoothSection.comm_partialX_mulOp, h', SmoothSection.mulOp_smul]
  have hmx_mx2 : comm (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)))
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2)) = 0 :=
    comm_of_commute (SmoothSection.commute_mulOp _ _)
  have hdymx2 : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) *
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) =
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂) ^ 2) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) := by
    refine ((comm_eq_zero_iff_commute _ _).mp ?_).eq
    rw [SmoothSection.comm_partialY_mulOp, sq, SmoothSection.partialY_mul,
      SmoothSection.partialY_coordX, zero_mul, mul_zero, add_zero, SmoothSection.mulOp_zero]
  have hdymxdx : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) *
      (SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂)) =
      SmoothSection.mulOp (SmoothSection.coordX (darbouxTwoDomain a₁ a₂)) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) :=
    ((commute_partialY_coordX a₁ a₂).mul_right
      (SmoothSection.commute_partialX_partialY _ (isOpen_darbouxTwoDomain a₁ a₂)).symm).eq
  exact abstract_comm_P0_P1 (pdeP0_eq a₁ a₂) (pdeP1_eq a₁ a₂) (pdeQ_eq a₁ a₂)
    (by rw [sq, SmoothSection.mulOp_mul]) hdx_x2 hmx_mx2
    (commute_partialY_pdeQ a₁ a₂).eq hdymx2 hdymxdx

private lemma pdeP0_eq_form (a₁ a₂ : ℝ) :
    pdeP₀ a₁ a₂ = -SmoothSection.mulOp (SmoothSection.coordX _ ^ 2) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 +
      (pdeQ a₁ a₂ - 1) * (1 / 2 : ℝ) •
        (1 : Module.End ℝ (SmoothSection (darbouxTwoDomain a₁ a₂))) := by
  rw [pdeP0_eq]; exact abstract_P0_eq_form (pdeQ_eq a₁ a₂)

private lemma pdeQ_sq_eq_form (a₁ a₂ : ℝ) :
    pdeQ a₁ a₂ ^ 2 = (4 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _ ^ 2) *
        SmoothSection.partialX _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2) +
      (4 : ℝ) • (pdeQ a₁ a₂ - 1) + 1 :=
  abstract_Q_sq_eq_form (sq_pdeQ_eq a₁ a₂) (pdeQ_eq a₁ a₂)

private lemma comm_pdeP2_pdeP1 (a₁ a₂ c₂ : ℝ) :
    pdeP₂ a₁ a₂ c₂ * pdeP₁ a₁ a₂ - pdeP₁ a₁ a₂ * pdeP₂ a₁ a₂ c₂ =
      -(4 * a₁) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) * pdeP₂ a₁ a₂ c₂ *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) := by
  have hHdy : comm (ham2 a₁ a₂ c₂)
      (SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂)) = 0 := by
    rw [← pdeX₁Fix]; exact ham2_comm_pdeX₁Fix a₁ a₂ c₂
  exact abstract_comm_P2_P1 (pdeP2_eq a₁ a₂ c₂) (pdeP1_eq a₁ a₂) (pdeQ_eq a₁ a₂)
    (commute_partialY_pdeP₁ a₁ a₂) hHdy (comm_ham2_mulX_partialX a₁ a₂ c₂)

private lemma partialY_comm_pdeX₂ (a₁ a₂ c₂ : ℝ) :
    SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) *
        pdeX₂ a₁ a₂ c₂ -
      pdeX₂ a₁ a₂ c₂ *
        SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) =
      pdeF a₁ a₂ c₂ := by
  rw [pdeF, pdeX₁Fix, comm_def]

theorem comm_pdeX₂_pdeF (a₁ a₂ c₂ : ℝ) :
    comm (pdeX₂ a₁ a₂ c₂) (pdeF a₁ a₂ c₂) =
      (-2 : ℝ) • anticomm (pdeX₁Fix a₁ a₂) (pdeX₂ a₁ a₂ c₂) + pdeX₁Fix a₁ a₂ -
        (4 * a₂) • (ham2 a₁ a₂ c₂ * pdeX₁Fix a₁ a₂) := by
  have hP2_y2 : pdeP₂ a₁ a₂ c₂ * SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) -
      SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) * pdeP₂ a₁ a₂ c₂ =
      (4 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordY _) *
        (1 + a₁ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂)) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) +
        (2 : ℝ) • (1 + a₁ • SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂)) := by
    have hdy1 : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)
        (SmoothSection.coordY (darbouxTwoDomain a₁ a₂) ^ 2) =
        (2 : ℝ) • SmoothSection.coordY (darbouxTwoDomain a₁ a₂) := by
      rw [sq, SmoothSection.partialY_mul, SmoothSection.partialY_coordY, one_mul, mul_one,
        ← two_smul ℝ]
    have hdy2 : SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)
        ((2 : ℝ) • SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) = (2 : ℝ) • 1 := by
      rw [map_smul, SmoothSection.partialY_coordY]
    have hdy2_y2 : comm (SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) ^ 2)
        (SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂) ^ 2)) =
        (2 : ℝ) • ((2 : ℝ) • SmoothSection.mulOp (SmoothSection.coordY (darbouxTwoDomain a₁ a₂)) *
          SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) + (2 : ℝ) • 1 := by
      rw [SmoothSection.comm_partialY_sq_mulOp, hdy1, hdy2, SmoothSection.mulOp_smul,
        SmoothSection.mulOp_smul, SmoothSection.mulOp_one]
    exact abstract_comm_P2_y2 (pdeP2_eq a₁ a₂ c₂) hdy2_y2 (comm_ham2_mulOp_y_sq a₁ a₂ c₂)
      (SmoothSection.commute_mulOp _ _).eq
  have hP1_y2 : pdeP₁ a₁ a₂ * SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) -
      SmoothSection.mulOp (SmoothSection.coordY _ ^ 2) * pdeP₁ a₁ a₂ =
      (2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordY _) * pdeQ a₁ a₂) :=
    abstract_comm_P1_y2 (by rw [sq, SmoothSection.mulOp_mul])
      (comm_pdeP1_y a₁ a₂).1 (comm_pdeP1_y a₁ a₂).2
  have hP0_y : pdeP₀ a₁ a₂ * SmoothSection.mulOp (SmoothSection.coordY _) -
      SmoothSection.mulOp (SmoothSection.coordY _) * pdeP₀ a₁ a₂ =
      (-2 : ℝ) • (SmoothSection.mulOp (SmoothSection.coordX _ ^ 2) *
        SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂)) :=
    abstract_comm_P0_y (pdeP0_eq a₁ a₂) (comm_of_commute (SmoothSection.commute_mulOp _ _))
      (comm_of_commute (SmoothSection.commute_mulOp _ _)) (comm_partialY_sq_coordY a₁ a₂)
      (comm_partialX_coordY a₁ a₂)
  have hP0_P2 : pdeP₀ a₁ a₂ * pdeP₂ a₁ a₂ c₂ - pdeP₂ a₁ a₂ c₂ * pdeP₀ a₁ a₂ =
      (2 * a₁) • (SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) * pdeP₁ a₁ a₂ *
          SmoothSection.partialY _ (isOpen_darbouxTwoDomain a₁ a₂) +
        SmoothSection.mulOp (darbouxTwoPhi2 a₁ a₂) * pdeP₂ a₁ a₂ c₂) :=
    abstract_comm_P0_P2 (pdeP0_eq a₁ a₂) (pdeP2_eq a₁ a₂ c₂) (pdeP1_eq a₁ a₂)
      (commute_partialY_pdeP₀ a₁ a₂)
      (comm_of_commute ((commute_partialY_ham2 a₁ a₂ c₂).symm.pow_right 2))
      (comm_ham2_mulOp_x_sq a₁ a₂ c₂) (comm_ham2_mulX_partialX a₁ a₂ c₂)
  have hsubH := sub_coordX_sq_mul_ham2 a₁ a₂ c₂
  rw [SmoothSection.laplacian_def] at hsubH
  rw [pdeX₁Fix]
  exact abstract_comm_X2_F (pdeX₂_eq_polyY a₁ a₂ c₂) (pdeF_eq_polyY a₁ a₂ c₂)
    (partialY_comm_pdeX₂ a₁ a₂ c₂) (pdeP2_eq_B a₁ a₂ c₂) (pdeB_eq a₁ a₂ c₂) (pdeP1_eq a₁ a₂)
    (pdeP0_eq_form a₁ a₂) (pdeQ_sq_eq_form a₁ a₂) hsubH (by rw [sq, SmoothSection.mulOp_mul])
    (commute_partialY_pdeP₂ a₁ a₂ c₂).eq (commute_partialY_pdeP₁ a₁ a₂).eq
    (comm_pdeP2_y a₁ a₂ c₂) hP2_y2 (comm_pdeP1_y a₁ a₂).1 hP1_y2 hP0_y (comm_pdeP2_pdeP1 a₁ a₂ c₂)
    hP0_P2 (comm_pdeP0_P1 a₁ a₂)

theorem pde_casimir_eq (a₁ a₂ c₂ : ℝ) :
    pdeCasimir a₁ a₂ c₂ = (-2 : ℝ) • (a₁ • ham2 a₁ a₂ c₂ + c₂ • 1) := by
  have hsubH := sub_coordX_sq_mul_ham2 a₁ a₂ c₂
  rw [SmoothSection.laplacian_def] at hsubH
  have hdyF :
      SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) *
          pdeF a₁ a₂ c₂ -
        pdeF a₁ a₂ c₂ *
          SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) =
      (2 : ℝ) • pdeB a₁ a₂ c₂ +
        (2 : ℝ) •
          SmoothSection.partialY (darbouxTwoDomain a₁ a₂) (isOpen_darbouxTwoDomain a₁ a₂) ^ 2 := by
    have h := comm_pdeX₁Fix_pdeF a₁ a₂ c₂
    rw [pdeX₁Fix, comm_def] at h
    exact h.trans (by rw [pdeB]; simp only [smul_add, smul_smul]; module)
  rw [pdeCasimir, pdeX₁Fix]
  exact abstract_casimir_eq (pdeX₂_eq_polyY a₁ a₂ c₂) (pdeF_eq_polyY a₁ a₂ c₂)
    (partialY_comm_pdeX₂ a₁ a₂ c₂) (pdeP2_eq_B a₁ a₂ c₂) (pdeB_eq a₁ a₂ c₂) (pdeP1_eq a₁ a₂)
    (pdeP0_eq_form a₁ a₂) (pdeQ_sq_eq_form a₁ a₂) hsubH (by rw [sq, SmoothSection.mulOp_mul])
    (commute_partialY_pdeP₂ a₁ a₂ c₂).eq (commute_partialY_pdeQ a₁ a₂).eq
    ((comm_eq_zero_iff_commute _ _).mp (ham2_comm_pdeX₂ a₁ a₂ c₂))
    hdyF (comm_pdeP2_y a₁ a₂ c₂) (comm_pdeP1_y a₁ a₂).1 (comm_pdeP2_pdeP1 a₁ a₂ c₂)

/-- Exact PDE verification of `\eqref{eq:19}` on `SmoothSection (darbouxTwoDomain a₁ a₂)`. -/
theorem pde_eq19 (a₁ a₂ c₂ : ℝ) :
    pdeF a₁ a₂ c₂ ^ 2 -
      (4 / 3 : ℝ) • (pdeX₁Fix a₁ a₂ ^ 2 * pdeX₂ a₁ a₂ c₂ + pdeX₂ a₁ a₂ c₂ * pdeX₁Fix a₁ a₂ ^ 2) -
      (4 : ℝ) • ((a₁ • ham2 a₁ a₂ c₂ + c₂ • 1) * pdeX₂ a₁ a₂ c₂) +
      ((11 / 3 : ℝ) • 1 - (4 * a₂) • ham2 a₁ a₂ c₂) * pdeX₁Fix a₁ a₂ ^ 2 -
      (4 / 3 : ℝ) • (pdeX₁Fix a₁ a₂ * pdeX₂ a₁ a₂ c₂ * pdeX₁Fix a₁ a₂) +
      (2 / 3 * a₁) • ham2 a₁ a₂ c₂ + (2 / 3 * c₂) • 1 = 0 := by
  have hcas := pde_casimir_eq a₁ a₂ c₂
  rw [pdeCasimir] at hcas
  exact abstract_eq19 (comm_def _ _).symm
    (by rw [← comm_def]; exact comm_pdeX₁Fix_pdeF a₁ a₂ c₂) hcas

end PDEOperators

section BesselSeparation

private lemma bessel_lincomb_ode (μ b₁ b₂ : ℝ) {z : ℝ} (hz : 0 < z) :
    let u : ℝ → ℝ := fun w ↦ b₁ * Real.besselJ μ w + b₂ * Real.besselY μ w
    DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z ∧
      z ^ 2 * deriv (deriv u) z + z * deriv u z + (z ^ 2 - μ ^ 2) * u z = 0 := by
  intro u
  have hu1 : ∀ {w : ℝ}, 0 < w → HasDerivAt u
      (b₁ * ((Real.besselJ (μ - 1) w - Real.besselJ (μ + 1) w) / 2) +
        b₂ * ((Real.besselY (μ - 1) w - Real.besselY (μ + 1) w) / 2)) w := fun {w} hw ↦
    ((Real.hasDerivAt_besselJ_div μ hw).const_mul b₁).add
      ((Real.hasDerivAt_besselY_div μ hw).const_mul b₂)
  have hevJ : deriv (Real.besselJ μ) =ᶠ[𝓝 z]
      fun w ↦ (Real.besselJ (μ - 1) w - Real.besselJ (μ + 1) w) / 2 := by
    filter_upwards [eventually_gt_nhds hz] with w hw using
      (Real.hasDerivAt_besselJ_div μ hw).deriv
  have hevY : deriv (Real.besselY μ) =ᶠ[𝓝 z]
      fun w ↦ (Real.besselY (μ - 1) w - Real.besselY (μ + 1) w) / 2 := by
    filter_upwards [eventually_gt_nhds hz] with w hw using
      (Real.hasDerivAt_besselY_div μ hw).deriv
  have hdJ : HasDerivAt (deriv (Real.besselJ μ)) (deriv (deriv (Real.besselJ μ)) z) z :=
    ((((Real.hasDerivAt_besselJ_div (μ - 1) hz).sub
      (Real.hasDerivAt_besselJ_div (μ + 1) hz)).div_const 2).congr_of_eventuallyEq
      hevJ).differentiableAt.hasDerivAt
  have hdY : HasDerivAt (deriv (Real.besselY μ)) (deriv (deriv (Real.besselY μ)) z) z :=
    ((((Real.hasDerivAt_besselY_div (μ - 1) hz).sub
      (Real.hasDerivAt_besselY_div (μ + 1) hz)).div_const 2).congr_of_eventuallyEq
      hevY).differentiableAt.hasDerivAt
  have hev_u : deriv u =ᶠ[𝓝 z]
      fun w ↦ b₁ * deriv (Real.besselJ μ) w + b₂ * deriv (Real.besselY μ) w := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    rw [(hu1 hw).deriv, (Real.hasDerivAt_besselJ_div μ hw).deriv,
      (Real.hasDerivAt_besselY_div μ hw).deriv]
  have hd2 := ((hdJ.const_mul b₁).add (hdY.const_mul b₂)).congr_of_eventuallyEq hev_u
  refine ⟨(hu1 hz).differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hev_u.eq_of_nhds]
  linear_combination b₁ * Real.sq_mul_deriv_deriv_besselJ_add μ hz +
    b₂ * Real.sq_mul_deriv_deriv_besselY_add μ hz

/-- Core Bessel transformation ODE: `X(x) = √x (b₁ J_μ(kx) + b₂ Y_μ(kx))` satisfies
`x^2 X''(x) + (k^2 x^2 + 1/4 - μ^2) X(x) = 0` for `0 < k`, `0 < x`. -/
theorem sqrt_mul_bessel_ode (μ k b₁ b₂ : ℝ) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    let X : ℝ → ℝ := fun y ↦
      Real.sqrt y * (b₁ * Real.besselJ μ (k * y) + b₂ * Real.besselY μ (k * y))
    DifferentiableAt ℝ X x ∧ DifferentiableAt ℝ (deriv X) x ∧
      x ^ 2 * deriv (deriv X) x + (k ^ 2 * x ^ 2 + 1 / 4 - μ ^ 2) * X x = 0 := by
  intro X
  let u : ℝ → ℝ := fun z ↦ b₁ * Real.besselJ μ z + b₂ * Real.besselY μ z
  have hlin (y : ℝ) : HasDerivAt (fun t : ℝ ↦ k * t) k y :=
    ((hasDerivAt_id y).const_mul k).congr_deriv (mul_one k)
  have hX1 : ∀ {y : ℝ}, 0 < y → HasDerivAt X
      ((2 * Real.sqrt y)⁻¹ * u (k * y) + k * Real.sqrt y * deriv u (k * y)) y := fun {y} hy ↦ by
    have hu := ((bessel_lincomb_ode μ b₁ b₂ (mul_pos hk hy)).1.hasDerivAt.comp y (hlin y))
    exact ((Real.hasDerivAt_sqrt hy.ne').mul hu).congr_deriv (by dsimp [u]; ring)
  have hevX : deriv X =ᶠ[𝓝 x]
      fun y ↦ (2 * Real.sqrt y)⁻¹ * u (k * y) + k * Real.sqrt y * deriv u (k * y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (hX1 hy).deriv
  have hsne : Real.sqrt x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y ↦ (2 * Real.sqrt y)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2) x :=
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (by positivity)
  have hu_comp := (bessel_lincomb_ode μ b₁ b₂ (mul_pos hk hx)).1.hasDerivAt.comp x (hlin x)
  have hdu_comp := (bessel_lincomb_ode μ b₁ b₂ (mul_pos hk hx)).2.1.hasDerivAt.comp x (hlin x)
  have hksq := ((Real.hasDerivAt_sqrt hx.ne').const_mul k).mul hdu_comp
  have hd2 := ((hinv.mul hu_comp).add hksq).congr_of_eventuallyEq hevX
  refine ⟨(hX1 hx).differentiableAt, hd2.differentiableAt, ?_⟩
  have hode_u := (bessel_lincomb_ode μ b₁ b₂ (mul_pos hk hx)).2.2
  have hxsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have halg : x ^ 2 * deriv (deriv X) x + (k ^ 2 * x ^ 2 + 1 / 4 - μ ^ 2) * X x =
      Real.sqrt x * ((k * x) ^ 2 * deriv (deriv u) (k * x) +
        (k * x) * deriv u (k * x) + ((k * x) ^ 2 - μ ^ 2) * u (k * x)) := by
    rw [hd2.deriv]
    dsimp only [X, u, Function.comp_def]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne, hsne]
    rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, hxsq]; ring
  rw [halg, hode_u, mul_zero]

/-- Repaired Bessel ODE from Section 3.2 (`\eqref{eq:23}`): for `0 < x`, `0 < k`,
`k^2 = t + a₁ E + c₂`, and `μ^2 = 1 / 4 + a₂ E`, `X(x) = √x (b₁ J_μ(kx) + b₂ Y_μ(kx))`
satisfies `x^2 X''(x) + ((t + a₁ E + c₂) x^2 - a₂ E) X(x) = 0`. -/
theorem darbouxTwo_bessel_ode {a₁ a₂ c₂ E t k μ b₁ b₂ x : ℝ} (hx : 0 < x) (hk : 0 < k)
    (hk_eq : k ^ 2 = t + a₁ * E + c₂) (hμ_eq : μ ^ 2 = 1 / 4 + a₂ * E) :
    let X : ℝ → ℝ := fun y ↦
      Real.sqrt y * (b₁ * Real.besselJ μ (k * y) + b₂ * Real.besselY μ (k * y))
    x ^ 2 * deriv (deriv X) x + ((t + a₁ * E + c₂) * x ^ 2 - a₂ * E) * X x = 0 := by
  intro X
  have h := (sqrt_mul_bessel_ode μ k b₁ b₂ hk hx).2.2
  rw [hk_eq, hμ_eq] at h
  linear_combination h

/-- Full 2D Bessel separation solution `\eqref{eq:23}` of the $D_{\mathrm{II}}$ Schrödinger
PDE `x^2 / (a₂ - a₁ x^2) * (∂_x^2 + ∂_y^2 + c₂) Ψ = E Ψ`. -/
theorem darbouxTwo_bessel_separation_pde {a₁ a₂ c₂ E t k μ st b₁ b₂ b₃ b₄ x y : ℝ}
    (hx : 0 < x) (hk : 0 < k) (hdom : a₂ - a₁ * x ^ 2 ≠ 0)
    (hk_eq : k ^ 2 = t + a₁ * E + c₂) (hμ_eq : μ ^ 2 = 1 / 4 + a₂ * E) (hst : st ^ 2 = t) :
    let X : ℝ → ℝ := fun u ↦
      Real.sqrt u * (b₁ * Real.besselJ μ (k * u) + b₂ * Real.besselY μ (k * u))
    let Y : ℝ → ℝ := fun v ↦ b₃ * Real.exp (st * v) + b₄ * Real.exp (-st * v)
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ X u * Y v
    x ^ 2 / (a₂ - a₁ * x ^ 2) *
        (deriv (deriv (fun u ↦ Ψ u y)) x + deriv (deriv (fun v ↦ Ψ x v)) y + c₂ * Ψ x y) =
      E * Ψ x y := by
  intro X Y Ψ
  have hX_prop (u : ℝ) (hu : 0 < u) := sqrt_mul_bessel_ode μ k b₁ b₂ hk hu
  have hlin (c u : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c u :=
    ((hasDerivAt_id u).const_mul c).congr_deriv (mul_one c)
  have hevX : deriv (fun u ↦ X u * Y y) =ᶠ[𝓝 x] fun u ↦ deriv X u * Y y := by
    filter_upwards [eventually_gt_nhds hx] with u hu using
      ((hX_prop u hu).1.hasDerivAt.mul_const (Y y)).deriv
  have hX2 : deriv (deriv (fun u ↦ X u * Y y)) x = deriv (deriv X) x * Y y :=
    (((hX_prop x hx).2.1.hasDerivAt.mul_const (Y y)).congr_of_eventuallyEq hevX).deriv
  have hY_d : ∀ v, HasDerivAt Y
      (b₃ * (st * Real.exp (st * v)) + b₄ * (-st * Real.exp (-st * v))) v := fun v ↦ by
    have ha := ((Real.hasDerivAt_exp (st * v)).comp v (hlin st v)).const_mul b₃
    have hb := ((Real.hasDerivAt_exp (-st * v)).comp v (hlin (-st) v)).const_mul b₄
    exact (ha.add hb).congr_deriv (by ring)
  have hdY : deriv Y = fun v ↦ b₃ * (st * Real.exp (st * v)) + b₄ * (-st * Real.exp (-st * v)) :=
    funext fun v ↦ (hY_d v).deriv
  have hY2_d : HasDerivAt (deriv Y)
      (b₃ * (st * (st * Real.exp (st * y))) + b₄ * (-st * (-st * Real.exp (-st * y)))) y := by
    rw [hdY]
    have ha := (((Real.hasDerivAt_exp (st * y)).comp y (hlin st y)).const_mul st).const_mul b₃
    have hb := (((Real.hasDerivAt_exp (-st * y)).comp y (hlin (-st) y)).const_mul
      (-st)).const_mul b₄
    exact (ha.add hb).congr_deriv (by ring)
  have hY2 : deriv (deriv Y) y = t * Y y := by
    rw [hY2_d.deriv, ← hst]; dsimp [Y]; ring
  have hY2_mul : deriv (deriv (fun v ↦ X x * Y v)) y = X x * (t * Y y) := by
    have hevY : deriv (fun v ↦ X x * Y v) = fun v ↦ X x * deriv Y v := funext fun v ↦
      ((hY_d v).differentiableAt.hasDerivAt.const_mul (X x)).deriv
    rw [hevY, (hY2_d.differentiableAt.hasDerivAt.const_mul (X x)).deriv, hY2]
  have hode := darbouxTwo_bessel_ode (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E) (t := t)
    (b₁ := b₁) (b₂ := b₂) hx hk hk_eq hμ_eq
  dsimp only [Ψ]
  rw [hX2, hY2_mul, div_mul_eq_mul_div, div_eq_iff hdom]
  linear_combination Y y * hode

end BesselSeparation

section BesselErrata

private lemma sqrt_mul_besselJ_half (x : ℝ) (hx : 0 < x) :
    Real.sqrt x * Real.besselJ (1 / 2) x = Real.sqrt (2 / Real.pi) * Real.sin x := by
  have hsne : Real.sqrt x ≠ 0 := by positivity
  rw [Real.besselJ_one_half hx, show (2 : ℝ) / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]
  field_simp [hsne]

private lemma deriv_deriv_sin_const_mul (c x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ c * Real.sin y)) x = -(c * Real.sin x) := by
  have hd1 : deriv (fun y : ℝ ↦ c * Real.sin y) = fun y ↦ c * Real.cos y := funext fun y ↦
    ((Real.hasDerivAt_sin y).const_mul c).deriv
  rw [hd1, ((Real.hasDerivAt_cos x).const_mul c).deriv]; ring

/-- Erratum (Section 3.2, line 425): `X'' - (E / x^2 - (t + a₁ E - c₂)) X = 0` omits `a₂` and
mis-signs `c₂`. At `(a₁ = 0, a₂ = 0, c₂ = 1, E = 1, t = 0)`, `X(x) = √x J_{1/2}(x)` satisfies the
true ODE at all `x > 0` yet fails line 425 at `x = π / 2`. -/
theorem erratum_bessel_ode_line425 :
    let X : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.besselJ (1 / 2) (1 * x)
    let x := Real.pi / 2
    (x ^ 2 * deriv (deriv X) x + ((0 + 0 * 1 + 1) * x ^ 2 - 0 * 1) * X x = 0) ∧
      deriv (deriv X) x - (1 / x ^ 2 - (0 + 0 * 1 - 1)) * X x ≠ 0 := by
  intro X x
  have hx : 0 < x := by positivity
  refine ⟨?_, ?_⟩
  · have h := darbouxTwo_bessel_ode (a₁ := 0) (a₂ := 0) (c₂ := 1) (E := 1) (t := 0) (k := 1)
      (μ := 1 / 2) (b₁ := 1) (b₂ := 0) hx one_pos (by norm_num) (by norm_num)
    simpa only [X, one_mul, zero_mul, add_zero] using h
  · have hev : X =ᶠ[𝓝 x] fun y ↦ Real.sqrt (2 / Real.pi) * Real.sin y := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simpa [X] using sqrt_mul_besselJ_half y hy
    rw [hev.deriv.deriv_eq, hev.eq_of_nhds, deriv_deriv_sin_const_mul, Real.sin_pi_div_two, mul_one]
    have hpos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h1 : 0 < (2 + 1 / x ^ 2) * Real.sqrt (2 / Real.pi) := by positivity
    intro h; linarith

/-- Erratum (Section 3.2, line 425, missing `a₂`): at `(a₁ = 0, a₂ = 2, c₂ = 0, E = 1, t = 1)`,
there exist `(b₁, b₂)` for `X(x) = √x (b₁ J_{3/2}(x) + b₂ Y_{3/2}(x))` satisfying the true ODE
while failing line 425's `X'' - (1 / x^2 - 1) X = 0` at `x = 1`. -/
theorem erratum_bessel_ode_line425_missing_a2 :
    ∃ b₁ b₂ : ℝ,
      let X : ℝ → ℝ := fun x ↦
        Real.sqrt x * (b₁ * Real.besselJ (3 / 2) x + b₂ * Real.besselY (3 / 2) x)
      (∀ x : ℝ, 0 < x →
        x ^ 2 * deriv (deriv X) x + ((1 + 0 * 1 + 0) * x ^ 2 - 2 * 1) * X x = 0) ∧
        deriv (deriv X) 1 - (1 / (1 : ℝ) ^ 2 - (1 + 0 * 1 - 0)) * X 1 ≠ 0 := by
  have hw := Real.besselJ_mul_besselY_sub (3 / 2 : ℝ) one_pos
  have hnz : Real.besselJ (3 / 2) 1 ≠ 0 ∨ Real.besselY (3 / 2) 1 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hw
    have : (-2 : ℝ) / (Real.pi * 1) ≠ 0 := div_ne_zero (by norm_num) (by positivity)
    exact this (by linarith)
  rcases hnz with hJ | hY
  · refine ⟨1, 0, fun x hx ↦ ?_, ?_⟩
    · have h := darbouxTwo_bessel_ode (a₁ := 0) (a₂ := 2) (c₂ := 0) (E := 1) (t := 1) (k := 1)
        (μ := 3 / 2) (b₁ := 1) (b₂ := 0) hx one_pos (by norm_num) (by norm_num)
      simpa only [one_mul, zero_mul, add_zero] using h
    · have h1 := darbouxTwo_bessel_ode (a₁ := 0) (a₂ := 2) (c₂ := 0) (E := 1) (t := 1) (k := 1)
        (μ := 3 / 2) (b₁ := 1) (b₂ := 0) one_pos one_pos (by norm_num) (by norm_num)
      simp only [one_mul, zero_mul, add_zero, one_pow, mul_one, Real.sqrt_one] at h1 ⊢
      intro h; exact hJ (by linarith)
  · refine ⟨0, 1, fun x hx ↦ ?_, ?_⟩
    · have h := darbouxTwo_bessel_ode (a₁ := 0) (a₂ := 2) (c₂ := 0) (E := 1) (t := 1) (k := 1)
        (μ := 3 / 2) (b₁ := 0) (b₂ := 1) hx one_pos (by norm_num) (by norm_num)
      simpa only [one_mul, zero_mul, add_zero, zero_add] using h
    · have h1 := darbouxTwo_bessel_ode (a₁ := 0) (a₂ := 2) (c₂ := 0) (E := 1) (t := 1) (k := 1)
        (μ := 3 / 2) (b₁ := 0) (b₂ := 1) one_pos one_pos (by norm_num) (by norm_num)
      simp only [one_mul, zero_mul, add_zero, zero_add, one_pow, mul_one, Real.sqrt_one] at h1 ⊢
      intro h; exact hY (by linarith)

/-- Erratum (Section 3.2, line 427): wave number `\sqrt{t}` instead of `\sqrt{t + a₁ E + c₂}`
fails at `(a₁ = 1, a₂ = 0, c₂ = 0, E = 1, t = 1, μ = 1/2)` and `x = π / 2`. -/
theorem erratum_bessel_arg_line427 :
    let Xpaper : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.besselJ (1 / 2) (Real.sqrt 1 * x)
    let x := Real.pi / 2
    x ^ 2 * deriv (deriv Xpaper) x + ((1 + 1 * 1 + 0) * x ^ 2 - 0 * 1) * Xpaper x ≠ 0 := by
  intro Xpaper x
  have hx : 0 < x := by positivity
  have hev : Xpaper =ᶠ[𝓝 x] fun y ↦ Real.sqrt (2 / Real.pi) * Real.sin y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simpa [Xpaper, Real.sqrt_one] using sqrt_mul_besselJ_half y hy
  rw [hev.deriv.deriv_eq, hev.eq_of_nhds, deriv_deriv_sin_const_mul, Real.sin_pi_div_two, mul_one]
  have hpos : 0 < x ^ 2 * Real.sqrt (2 / Real.pi) := by positivity
  intro h; linarith

/-- Erratum (Section 3.2, line 428): Bessel order `\frac{1}{2} \sqrt{1 - 4 c₂ + 4 E a₂}` has
a stray `-4 c₂`. At `(a₁ = 0, a₂ = 1, c₂ = 1, E = 1, t = 0)`, the paper's order evaluates to `1/2`
(whereas `μ^2 = 1/4 + a₂ E = 5/4`) and fails the true ODE at `x = π / 2`. -/
theorem erratum_bessel_order_line428 :
    let μPaper : ℝ := 1 / 2 * Real.sqrt (1 - 4 * 1 + 4 * 1 * 1)
    let k : ℝ := Real.sqrt (0 + 0 * 1 + 1)
    let Xpaper : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.besselJ μPaper (k * x)
    let x := Real.pi / 2
    μPaper = 1 / 2 ∧
      x ^ 2 * deriv (deriv Xpaper) x + ((0 + 0 * 1 + 1) * x ^ 2 - 1 * 1) * Xpaper x ≠ 0 := by
  intro μPaper k Xpaper x
  have hμ : μPaper = 1 / 2 := by dsimp [μPaper]; norm_num
  have hk : k = 1 := by dsimp [k]; norm_num
  refine ⟨hμ, ?_⟩
  have hx : 0 < x := by positivity
  have hev : Xpaper =ᶠ[𝓝 x] fun y ↦ Real.sqrt (2 / Real.pi) * Real.sin y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simpa [Xpaper, hμ, hk] using sqrt_mul_besselJ_half y hy
  rw [hev.deriv.deriv_eq, hev.eq_of_nhds, deriv_deriv_sin_const_mul, Real.sin_pi_div_two, mul_one]
  have hpos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  intro h; linarith

end BesselErrata

end Papers.arxiv_2302_11945.DarbouxTwo
