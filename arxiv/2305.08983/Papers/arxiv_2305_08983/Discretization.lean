module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rylan C. Paye, Dmitriy Y. Anistratov, Jim
   E. Morel, James S. Warsa, "Reduced-Memory Methods for Linear Discontinuous Discretization of
   the Time-Dependent Boltzmann Transport Equation", arXiv:2305.08983 (arXiv:2305.08983v1),
   https://arxiv.org/abs/2305.08983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2305_08983.TransportMoments

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# LD-BE Discretization, Energy Coercivity, Discrete LOSM Consistency, and Source Discrepancies

Complete formalization under standard Lean axioms of the Linear-Discontinuous Backward-Euler
(LD-BE) phase-space and time discretization of the one-group 1D slab Boltzmann transport equation,
including cell-wise Galerkin weak-form derivation via integration by parts, explicit $2 \times 2$
upwind cell solvers and multi-cell sweeps, global coupled multi-angle discrete energy identity and
unique solvability, algebraic consistency with the discrete Low-Order Second Moment (LOSM) closure
(and the inconsistency defect of modified reduced-memory FSM equations), Algorithm 1 stopping
criteria, compiled-source discrepancy witnesses, and non-positivity of outgoing LD-BE fluxes.

## Main declarations

* `Papers.arxiv_2305_08983.CellStepCoeff`, `Papers.arxiv_2305_08983.upwindEdgeFlux`,
  `Papers.arxiv_2305_08983.cell_galerkin_ldbe_of_hasDerivAt`,
  `Papers.arxiv_2305_08983.IsFixedSourceSweep`, `Papers.arxiv_2305_08983.IsModifiedLDBEStep`,
  `Papers.arxiv_2305_08983.IsLDBEStep`: step coefficients, upwind edge flux, Galerkin derivation,
  and fixed-source / modified / reference LD-BE step predicates.
* `Papers.arxiv_2305_08983.IsLiteralEq4dLDBEStep`,
  `Papers.arxiv_2305_08983.not_exists_isLiteralEq4dLDBEStep`,
  `Papers.arxiv_2305_08983.IsLiteralUnscaledLDBEStep`,
  `Papers.arxiv_2305_08983.isLDBEStep_homogeneous_be`,
  `Papers.arxiv_2305_08983.not_isLiteralUnscaledLDBEStep_homogeneous_be`: compiled-source
  discrepancy witnesses on genuine slab meshes and `doubleS4Quadrature`.
* `Papers.arxiv_2305_08983.ldCellDet`, `Papers.arxiv_2305_08983.ldCellSolveBar`,
  `Papers.arxiv_2305_08983.ldCellSolveHat`,
  `Papers.arxiv_2305_08983.existsUnique_isFixedSourceSweep`,
  `Papers.arxiv_2305_08983.upwindStreamingEnergy`, `Papers.arxiv_2305_08983.ldStepOpBar`,
  `Papers.arxiv_2305_08983.ldStepOpHat`, `Papers.arxiv_2305_08983.sum_ldStepOp_pairing_eq`,
  `Papers.arxiv_2305_08983.existsUnique_isModifiedLDBEStep`,
  `Papers.arxiv_2305_08983.modifiedLDBESolve`: $2 \times 2$ upwind cell solver, sweep solvability,
  global discrete energy identity, and coupled LD-BE unique solvability and $L^2$ contractivity.
* `Papers.arxiv_2305_08983.IsDiscreteLOSMStep`,
  `Papers.arxiv_2305_08983.isDiscreteLOSMStep_of_isLDBEStep`,
  `Papers.arxiv_2305_08983.modifiedLDBE_scalar_fsm_defect`,
  `Papers.arxiv_2305_08983.smSpectralRatio`, `Papers.arxiv_2305_08983.IsSMStoppingReached`,
  `Papers.arxiv_2305_08983.exists_isLDBEStep_neg_outgoing_flux`: discrete LOSM consistency,
  modified-FSM residual, SM iteration stopping criterion, and LD-BE non-positivity witness.

## Source correspondence

* Section 2, Eqs. (4a)–(4d) `\label{bte-ld-be}`–`\label{bte-ld-aux}` (lines 231–290):
  `CellStepCoeff`, `upwindEdgeFlux`, `cell_galerkin_ldbe_of_hasDerivAt`, `IsFixedSourceSweep`,
  `IsLDBEStep`, `ldCellDet`, `ldCellSolveBar`, `ldCellSolveHat`, `existsUnique_isFixedSourceSweep`,
  `existsUnique_isLDBEStep`.
* Section 3, Eqs. (10a)–(12) and Algorithm 1 `\label{SM-algorithm}` (lines 295–353):
  `IsDiscreteLOSMStep`, `isDiscreteLOSMStep_of_isLDBEStep`, `smSpectralRatio`,
  `IsSMStoppingReached`.
* Section 4, Eqs. (13)–(14) `\label{bte-ld1-mod}` and lines 358–375: `IsModifiedLDBEStep`,
  `existsUnique_isModifiedLDBEStep`, `modifiedLDBESolve`, `modifiedLDBE_scalar_fsm_defect`.
* Section 6 (line 648): `exists_isLDBEStep_neg_outgoing_flux`.

## Formalization Notes

In `arXiv:2305.08983v1`, Section 2 contains two typographical omissions in Eqs. (4a)–(4d):
1. Eq. (4d) (line 256) prints the left inflow condition for $\mu_m > 0$ as
   $\psi_{m,1}^n = \psi_{in,m}^{+,n}$ rather than $\psi_{m,0}^n = \psi_{in,m}^{+,n}$
   (`not_exists_isLiteralEq4dLDBEStep`).
2. Eqs. (4a)–(4b) (lines 239, 244) omit $\Delta x_i$ in the cell-integrated time-derivative terms,
   printing $\frac{1}{v\Delta t^n}(\bar{\psi}_{m,i}^n - \bar{\psi}_{m,i}^{n-1})$ and
   $\frac{1}{v\Delta t^n}(\hat{\psi}_{m,i}^n - \hat{\psi}_{m,i}^{n-1})$ rather than
   $\frac{\Delta x_i}{v\Delta t^n}(\bar{\psi}_{m,i}^n - \bar{\psi}_{m,i}^{n-1})$ and
   $\frac{\Delta x_i}{v\Delta t^n}(\hat{\psi}_{m,i}^n - \hat{\psi}_{m,i}^{n-1})$
   (`cell_galerkin_ldbe_of_hasDerivAt`, `isLDBEStep_homogeneous_be`,
   `not_isLiteralUnscaledLDBEStep_homogeneous_be`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Single-step discrete transport coefficients and upwind edge flux -/

/-- Physical parameters, cell-wise cross sections, spatial source moments, and incoming boundary
fluxes for a single implicit backward-Euler time step on an `I`-cell slab mesh with `M` discrete
ordinate directions. -/
@[ext]
structure CellStepCoeff (I M : ℕ) where
  /-- Particle speed $v > 0$. -/
  speed : ℝ
  /-- Time-step size $\Delta t^n > 0$. -/
  dt : ℝ
  /-- Cell-wise total cross section $\sigma_{t,i}^n$. -/
  sigmaT : Fin I → ℝ
  /-- Cell-wise isotropic scattering cross section $\sigma_{s,i}^n$. -/
  sigmaS : Fin I → ℝ
  /-- Cell-average external source moment $\bar{q}_i^n$. -/
  sourceBar : Fin I → ℝ
  /-- First spatial moment $\hat{q}_i^n$ of the external source. -/
  sourceHat : Fin I → ℝ
  /-- Left incoming boundary angular flux $\psi_{\mathrm{in},m}^{+,n}$ at $x_0 = 0$. -/
  inflowLeft : Fin M → ℝ
  /-- Right incoming boundary angular flux $\psi_{\mathrm{in},m}^{-,n}$ at $x_I = X$. -/
  inflowRight : Fin M → ℝ
  /-- Strict positivity of particle speed. -/
  speed_pos : 0 < speed
  /-- Strict positivity of the backward-Euler time step. -/
  dt_pos : 0 < dt
  /-- Nonnegativity of the cell-wise scattering cross section. -/
  sigmaS_nonneg : ∀ i, 0 ≤ sigmaS i
  /-- Scattering cross section does not exceed total cross section on every cell. -/
  sigmaS_le_sigmaT : ∀ i, sigmaS i ≤ sigmaT i

/-- Cell-wise absorption cross section $\sigma_{a,i}^n = \sigma_{t,i}^n - \sigma_{s,i}^n$. -/
def CellStepCoeff.sigmaA {I M : ℕ} (c : CellStepCoeff I M) (i : Fin I) : ℝ :=
  c.sigmaT i - c.sigmaS i
theorem CellStepCoeff.sigmaA_def {I M : ℕ} (c : CellStepCoeff I M) :
    c.sigmaA = fun i ↦ c.sigmaT i - c.sigmaS i := rfl
@[simp, grind =] theorem CellStepCoeff.sigmaA_apply {I M : ℕ} (c : CellStepCoeff I M) (i : Fin I) :
    c.sigmaA i = c.sigmaT i - c.sigmaS i := rfl
/-- Nonnegativity of $\sigma_{a,i}^n$. -/
theorem CellStepCoeff.sigmaA_nonneg {I M : ℕ} (c : CellStepCoeff I M) (i : Fin I) :
    0 ≤ c.sigmaA i := sub_nonneg.mpr (c.sigmaS_le_sigmaT i)
/-- Nonnegativity of $\sigma_{t,i}^n$. -/
theorem CellStepCoeff.sigmaT_nonneg {I M : ℕ} (c : CellStepCoeff I M) (i : Fin I) :
    0 ≤ c.sigmaT i := (c.sigmaS_nonneg i).trans (c.sigmaS_le_sigmaT i)
/-- Strict positivity of $v \Delta t^n$. -/
theorem CellStepCoeff.speed_mul_dt_pos {I M : ℕ} (c : CellStepCoeff I M) :
    0 < c.speed * c.dt := mul_pos c.speed_pos c.dt_pos

/-- Upwind cell-edge angular flux $\psi_{m,k}$ at mesh node $k \in \{0, \dots, I\}$ determined by
incoming boundary values and interior upwind LD corner values. -/
noncomputable def upwindEdgeFlux {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ)
    (m : Fin M) (k : Fin (I + 1)) : ℝ :=
  if 0 < quad.ordinate m then
    Fin.cases (inflowLeft m) (fun i ↦ cornerRight (bar m i) (hat m i)) k
  else
    Fin.lastCases (inflowRight m) (fun i ↦ cornerLeft (bar m i) (hat m i)) k

theorem upwindEdgeFlux_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ) :
    upwindEdgeFlux quad inflowLeft inflowRight bar hat = fun m k ↦
      if 0 < quad.ordinate m then
        Fin.cases (inflowLeft m) (fun i ↦ cornerRight (bar m i) (hat m i)) k
      else
        Fin.lastCases (inflowRight m) (fun i ↦ cornerLeft (bar m i) (hat m i)) k := rfl

/-- Left boundary evaluation of `upwindEdgeFlux` for positive ordinates $\mu_m > 0$. -/
@[simp] theorem upwindEdgeFlux_zero_of_pos {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ)
    {m : Fin M} (hm : 0 < quad.ordinate m) :
    upwindEdgeFlux quad inflowLeft inflowRight bar hat m 0 = inflowLeft m := by
  simp [upwindEdgeFlux, hm]

/-- Right cell-edge evaluation of `upwindEdgeFlux` for positive ordinates $\mu_m > 0$. -/
@[simp] theorem upwindEdgeFlux_succ_of_pos {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ)
    {m : Fin M} (hm : 0 < quad.ordinate m) (i : Fin I) :
    upwindEdgeFlux quad inflowLeft inflowRight bar hat m i.succ = cornerRight (bar m i) (hat m i) :=
  by simp [upwindEdgeFlux, hm]

/-- Right boundary evaluation of `upwindEdgeFlux` for negative ordinates $\mu_m < 0$. -/
@[simp] theorem upwindEdgeFlux_last_of_neg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ)
    {m : Fin M} (hm : quad.ordinate m < 0) :
    upwindEdgeFlux quad inflowLeft inflowRight bar hat m (Fin.last I) = inflowRight m := by
  simp [upwindEdgeFlux, not_lt.mpr hm.le]

/-- Left cell-edge evaluation of `upwindEdgeFlux` for negative ordinates $\mu_m < 0$. -/
@[simp] theorem upwindEdgeFlux_castSucc_of_neg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ)
    {m : Fin M} (hm : quad.ordinate m < 0) (i : Fin I) :
    upwindEdgeFlux quad inflowLeft inflowRight bar hat m i.castSucc =
      cornerLeft (bar m i) (hat m i) := by simp [upwindEdgeFlux, not_lt.mpr hm.le]

/-- Vanishing of `upwindEdgeFlux` when inflow and interior modal arrays are zero. -/
@[simp] theorem upwindEdgeFlux_zero_all {M I : ℕ} (quad : AngularQuadrature M) (m : Fin M)
    (k : Fin (I + 1)) : upwindEdgeFlux quad 0 0 0 0 m k = 0 := by
  dsimp only [upwindEdgeFlux]; split_ifs
  · refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp [cornerRight_apply]
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp [cornerLeft_apply]

/-- Additivity of `upwindEdgeFlux` jointly in `(inflowLeft, inflowRight, bar, hat)`. -/
theorem upwindEdgeFlux_add {M I : ℕ} (quad : AngularQuadrature M)
    (inL₁ inL₂ inR₁ inR₂ : Fin M → ℝ) (bar₁ bar₂ hat₁ hat₂ : Fin M → Fin I → ℝ)
    (m : Fin M) (k : Fin (I + 1)) :
    upwindEdgeFlux quad (inL₁ + inL₂) (inR₁ + inR₂) (bar₁ + bar₂) (hat₁ + hat₂) m k =
      upwindEdgeFlux quad inL₁ inR₁ bar₁ hat₁ m k +
        upwindEdgeFlux quad inL₂ inR₂ bar₂ hat₂ m k := by
  dsimp only [upwindEdgeFlux]; split_ifs
  · refine Fin.cases (by simp) (fun _ ↦ ?_) k
    simp only [Fin.cases_succ, Pi.add_apply, cornerRight_apply]; ring
  · refine Fin.lastCases (by simp) (fun _ ↦ ?_) k
    simp only [Fin.lastCases_castSucc, Pi.add_apply, cornerLeft_apply]; ring

/-- Homogeneous scalar-multiplication linearity of `upwindEdgeFlux`. -/
theorem upwindEdgeFlux_smul {M I : ℕ} (quad : AngularQuadrature M) (a : ℝ)
    (inL inR : Fin M → ℝ) (bar hat : Fin M → Fin I → ℝ) (m : Fin M) (k : Fin (I + 1)) :
    upwindEdgeFlux quad (a • inL) (a • inR) (a • bar) (a • hat) m k =
      a * upwindEdgeFlux quad inL inR bar hat m k := by
  dsimp only [upwindEdgeFlux]; split_ifs
  · refine Fin.cases (by simp) (fun _ ↦ ?_) k
    simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, cornerRight_apply]; ring
  · refine Fin.lastCases (by simp) (fun _ ↦ ?_) k
    simp only [Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, cornerLeft_apply]; ring

/-! ### Galerkin weak-form derivation, modified LD-BE, and reference LD-BE steps -/

private theorem intervalIntegrable_sub_mid_mul {a b : ℝ} (mid : ℝ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hxg : IntervalIntegrable (fun x ↦ x * g x) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ (x - mid) * g x) MeasureTheory.volume a b := by
  rw [show (fun x ↦ (x - mid) * g x) = fun x ↦ x * g x - mid * g x by ext x; ring]
  exact hxg.sub (hg.const_mul mid)

/-- **Exact cell-wise Galerkin weak-form derivation of the LD-BE moment equations**: if a
differentiable angular profile $\psi$ on cell $[x_i, x_{i+1}]$ satisfies the backward-Euler
semi-discrete transport equation, testing against $1$ and $\frac{6}{\Delta x_i}(x - \bar{x}_i)$ via
integration by parts yields the exact $\Delta x_i$-weighted cell-average and FSM balance laws. -/
theorem cell_galerkin_ldbe_of_hasDerivAt {I : ℕ} (mesh : SlabMesh I) (i : Fin I)
    {v dt μ sigmaT sigmaS : ℝ} (hv : v ≠ 0) (hdt : dt ≠ 0)
    {ψ ψ' ψPrev φ q : ℝ → ℝ}
    (hψ_deriv : ∀ x ∈ Set.Icc (mesh.cellLeft i) (mesh.cellRight i), HasDerivAt ψ (ψ' x) x)
    (hψ' : IntervalIntegrable ψ' MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hψPrev : IntervalIntegrable ψPrev MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hφ : IntervalIntegrable φ MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hq : IntervalIntegrable q MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hxψPrev : IntervalIntegrable (fun x ↦ x * ψPrev x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hxφ : IntervalIntegrable (fun x ↦ x * φ x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hxq : IntervalIntegrable (fun x ↦ x * q x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hEq : ∀ x ∈ Set.Icc (mesh.cellLeft i) (mesh.cellRight i),
      (1 / (v * dt)) * (ψ x - ψPrev x) + μ * ψ' x + sigmaT * ψ x =
        (1 / 2) * (sigmaS * φ x + q x)) :
    ((mesh.cellWidth i / (v * dt)) * (cellAvg mesh i ψ - cellAvg mesh i ψPrev) +
      μ * (ψ (mesh.cellRight i) - ψ (mesh.cellLeft i)) +
      sigmaT * mesh.cellWidth i * cellAvg mesh i ψ =
        (mesh.cellWidth i / 2) * (sigmaS * cellAvg mesh i φ + cellAvg mesh i q)) ∧
    ((mesh.cellWidth i / (v * dt)) * (cellFSM mesh i ψ - cellFSM mesh i ψPrev) +
      3 * μ * (ψ (mesh.cellRight i) + ψ (mesh.cellLeft i) - 2 * cellAvg mesh i ψ) +
      sigmaT * mesh.cellWidth i * cellFSM mesh i ψ =
        (mesh.cellWidth i / 2) * (sigmaS * cellFSM mesh i φ + cellFSM mesh i q)) := by
  set a := mesh.cellLeft i; set b := mesh.cellRight i
  set h := mesh.cellWidth i; set mid := mesh.cellMid i
  have hh : h ≠ 0 := (mesh.cellWidth_pos i).ne'
  have hvdt : v * dt ≠ 0 := mul_ne_zero hv hdt
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le (mesh.cellLeft_lt_cellRight i).le
  have hψ_u : ∀ x ∈ Set.uIcc a b, HasDerivAt ψ (ψ' x) x := by rwa [huIcc]
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) :=
    fun x hx ↦ (hψ_u x hx).continuousAt.continuousWithinAt
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume a b := hψ_cont.intervalIntegrable
  have hxψ_int : IntervalIntegrable (fun x ↦ x * ψ x) MeasureTheory.volume a b :=
    (continuousOn_id.mul hψ_cont).intervalIntegrable
  constructor
  · have hint0 : ∫ x in a..b,
        ((1 / (v * dt)) * (ψ x - ψPrev x) + μ * ψ' x + sigmaT * ψ x) =
        ∫ x in a..b, (1 / 2) * (sigmaS * φ x + q x) :=
      intervalIntegral.integral_congr fun x hx ↦ hEq x (huIcc ▸ hx)
    have hi1 := (hψ_int.sub hψPrev).const_mul (1 / (v * dt))
    rw [intervalIntegral.integral_add (hi1.add (hψ'.const_mul μ)) (hψ_int.const_mul sigmaT),
      intervalIntegral.integral_add hi1 (hψ'.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hψ_int hψPrev,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_u hψ',
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hφ.const_mul sigmaS) hq,
      intervalIntegral.integral_const_mul] at hint0
    simp only [cellAvg_apply]
    set Iψ := ∫ x in a..b, ψ x; set Ip := ∫ x in a..b, ψPrev x
    set Iφ := ∫ x in a..b, φ x; set Iq := ∫ x in a..b, q x
    change (h / (v * dt)) * ((1 / h) * Iψ - (1 / h) * Ip) + μ * (ψ b - ψ a) +
      sigmaT * h * ((1 / h) * Iψ) = (h / 2) * (sigmaS * ((1 / h) * Iφ) + (1 / h) * Iq)
    rw [show (h / (v * dt)) * ((1 / h) * Iψ - (1 / h) * Ip) = (1 / (v * dt)) * (Iψ - Ip) by
        field_simp [hh, hvdt],
      show sigmaT * h * ((1 / h) * Iψ) = sigmaT * Iψ by field_simp [hh],
      show (h / 2) * (sigmaS * ((1 / h) * Iφ) + (1 / h) * Iq) = (1 / 2) * (sigmaS * Iφ + Iq) by
        field_simp [hh]]
    exact hint0
  · have hibp : ∫ x in a..b, (x - mid) * ψ' x = (h / 2) * (ψ b + ψ a) - ∫ x in a..b, ψ x := by
      have raw := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ (hasDerivAt_id x).sub_const mid) hψ_u intervalIntegrable_const hψ'
      have hb_mid : b - mid = h / 2 := by
        simp only [b, h, mid, SlabMesh.cellWidth_apply, SlabMesh.cellMid_apply]; ring
      have ha_mid : a - mid = -(h / 2) := by
        simp only [a, h, mid, SlabMesh.cellWidth_apply, SlabMesh.cellMid_apply]; ring
      simp only [one_mul, id_eq] at raw; rw [raw, hb_mid, ha_mid]; ring
    have hint1 : ∫ x in a..b, (x - mid) *
        ((1 / (v * dt)) * (ψ x - ψPrev x) + μ * ψ' x + sigmaT * ψ x) =
        ∫ x in a..b, (x - mid) * ((1 / 2) * (sigmaS * φ x + q x)) :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hEq x (huIcc ▸ hx)]
    have hmψ := intervalIntegrable_sub_mid_mul mid hψ_int hxψ_int
    have hmψPrev := intervalIntegrable_sub_mid_mul mid hψPrev hxψPrev
    have hmφ := intervalIntegrable_sub_mid_mul mid hφ hxφ
    have hmq := intervalIntegrable_sub_mid_mul mid hq hxq
    have hmψ' : IntervalIntegrable (fun x ↦ (x - mid) * ψ' x) MeasureTheory.volume a b :=
      hψ'.continuousOn_mul (continuousOn_id.sub continuousOn_const)
    have hi1 := (hmψ.sub hmψPrev).const_mul (1 / (v * dt))
    rw [show (fun x ↦ (x - mid) * ((1 / (v * dt)) * (ψ x - ψPrev x) + μ * ψ' x + sigmaT * ψ x)) =
        fun x ↦ (1 / (v * dt)) * ((x - mid) * ψ x - (x - mid) * ψPrev x) +
          μ * ((x - mid) * ψ' x) + sigmaT * ((x - mid) * ψ x) by ext x; ring,
      intervalIntegral.integral_add (hi1.add (hmψ'.const_mul μ)) (hmψ.const_mul sigmaT),
      intervalIntegral.integral_add hi1 (hmψ'.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hmψ hmψPrev, hibp,
      show (fun x ↦ (x - mid) * ((1 / 2) * (sigmaS * φ x + q x))) =
        fun x ↦ (1 / 2) * (sigmaS * ((x - mid) * φ x) + (x - mid) * q x) by ext x; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hmφ.const_mul sigmaS) hmq,
      intervalIntegral.integral_const_mul] at hint1
    have hmul := congrArg (fun z ↦ (6 / h) * z) hint1
    simp only [cellFSM_apply, cellAvg_apply]
    set Iψ := ∫ x in a..b, ψ x; set Imψ := ∫ x in a..b, (x - mid) * ψ x
    set Imp := ∫ x in a..b, (x - mid) * ψPrev x
    set Imφ := ∫ x in a..b, (x - mid) * φ x; set Imq := ∫ x in a..b, (x - mid) * q x
    change (h / (v * dt)) * ((6 / h ^ 2) * Imψ - (6 / h ^ 2) * Imp) +
      3 * μ * (ψ b + ψ a - 2 * ((1 / h) * Iψ)) + sigmaT * h * ((6 / h ^ 2) * Imψ) =
      (h / 2) * (sigmaS * ((6 / h ^ 2) * Imφ) + (6 / h ^ 2) * Imq)
    rw [show (h / (v * dt)) * ((6 / h ^ 2) * Imψ - (6 / h ^ 2) * Imp) +
        3 * μ * (ψ b + ψ a - 2 * ((1 / h) * Iψ)) + sigmaT * h * ((6 / h ^ 2) * Imψ) =
        (6 / h) * ((1 / (v * dt)) * (Imψ - Imp) + μ * ((h / 2) * (ψ b + ψ a) - Iψ) +
          sigmaT * Imψ) by field_simp [hh, hvdt]; ring,
      show (h / 2) * (sigmaS * ((6 / h ^ 2) * Imφ) + (6 / h ^ 2) * Imq) =
        (6 / h) * ((1 / 2) * (sigmaS * Imφ + Imq)) by field_simp [hh]]
    exact hmul

/-- Fixed-source LD-BE transport sweep predicate for prescribed scalar-flux moments
`(phiBar, phiHat)`, previous-step cell-average angular flux `psiBarPrev`, and previous/reconstructed
angular FSM `psiHatStar`. -/
def IsFixedSourceSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
    quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
    coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
      (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)) ∧
  (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiHat m i - psiHatStar m i) +
    3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
    coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
      (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)) ∧
  (∀ m i, (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
    (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
  (∀ m, (0 < quad.ordinate m → psiEdge m 0 = coeff.inflowLeft m) ∧
    (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m))

theorem isFixedSourceSweep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar psiBar psiHat psiEdge =
      ((∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
        quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)) ∧
      (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiHat m i - psiHatStar m i) +
        3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
        coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)) ∧
      (∀ m i,
        (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
        (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
      (∀ m, (0 < quad.ordinate m → psiEdge m 0 = coeff.inflowLeft m) ∧
        (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m))) := rfl

/-- Modified reduced-memory LD-BE time-step predicate coupling the scattering source to the
self-consistent discrete scalar moments of `(psiBar, psiHat)` while replacing the previous-step
angular FSM with `psiHatStar`. -/
def IsModifiedLDBEStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsFixedSourceSweep mesh quad coeff (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
    (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i)) psiBarPrev psiHatStar psiBar psiHat psiEdge

theorem isModifiedLDBEStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge =
      IsFixedSourceSweep mesh quad coeff (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
        (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
        psiBarPrev psiHatStar psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isModifiedLDBEStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge ↔
      IsFixedSourceSweep mesh quad coeff (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
        (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
        psiBarPrev psiHatStar psiBar psiHat psiEdge := Iff.rfl

/-- Reference full-memory LD-BE time-step predicate where `psiHatStar = psiHatPrev`. -/
def IsLDBEStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge

theorem isLDBEStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isLDBEStep_iff {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge := Iff.rfl

/-- Every solution of `IsFixedSourceSweep` has cell-edge angular flux uniquely determined as
`upwindEdgeFlux`. -/
theorem IsFixedSourceSweep.psiEdge_eq {I M : ℕ} {mesh : SlabMesh I} {quad : AngularQuadrature M}
    {coeff : CellStepCoeff I M} {phiBar phiHat : Fin I → ℝ}
    {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
      psiBar psiHat psiEdge) :
    psiEdge = upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight psiBar psiHat := by
  ext m k; rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa [upwindEdgeFlux, not_lt.mpr hneg.le] using (h.2.2.2 m).2 hneg
    · simpa [upwindEdgeFlux, not_lt.mpr hneg.le] using (h.2.2.1 m i).1 hneg
  · exact absurd hzero (quad.ordinate_ne_zero m)
  · refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [upwindEdgeFlux, hpos] using (h.2.2.2 m).1 hpos
    · simpa [upwindEdgeFlux, hpos] using (h.2.2.1 m i).2 hpos

/-- Every solution of `IsModifiedLDBEStep` has cell-edge angular flux equal to `upwindEdgeFlux`. -/
theorem IsModifiedLDBEStep.psiEdge_eq {I M : ℕ} {mesh : SlabMesh I} {quad : AngularQuadrature M}
    {coeff : CellStepCoeff I M} {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge) :
    psiEdge = upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight psiBar psiHat :=
  IsFixedSourceSweep.psiEdge_eq h

/-- Every solution of `IsLDBEStep` has cell-edge angular flux equal to `upwindEdgeFlux`. -/
theorem IsLDBEStep.psiEdge_eq {I M : ℕ} {mesh : SlabMesh I} {quad : AngularQuadrature M}
    {coeff : CellStepCoeff I M} {psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge) :
    psiEdge = upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight psiBar psiHat :=
  IsFixedSourceSweep.psiEdge_eq h

/-! ### Compiled-source discrepancy witnesses on genuine slab meshes and `doubleS4Quadrature` -/

/-- Literal printed left-boundary subscript predicate (`psiEdge m ⟨1, hI⟩ = coeff.inflowLeft m`
for `0 < quad.ordinate m` instead of `psiEdge m 0 = coeff.inflowLeft m`). -/
def IsLiteralEq4dLDBEStep {I M : ℕ} (hI : 1 ≤ I) (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
    quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
    coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
      (mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiBar m' i) + coeff.sourceBar i)) ∧
  (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiHat m i - psiHatPrev m i) +
    3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
    coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
      (mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiHat m' i) + coeff.sourceHat i)) ∧
  (∀ m i, (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
    (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
  (∀ m, (0 < quad.ordinate m → psiEdge m ⟨1, Nat.succ_le_succ hI⟩ = coeff.inflowLeft m) ∧
    (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m))

/-- Positive ordinate witness `m₀ = ⟨4, _⟩` in `doubleS4Quadrature`. -/
theorem doubleS4Quadrature_ordinate_four_pos :
    0 < doubleS4Quadrature.ordinate ⟨4, by omega⟩ := by
  rw [doubleS4Quadrature_def]
  change 0 < (Quadrature.gaussLegendreUnitRule 3).nodes ⟨0, by omega⟩
  rw [Quadrature.gaussLegendreUnitRule_nodes]
  exact (Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨0, by omega⟩).1

/-- **Discrepancy 1 counterexample**: on a unit 1-cell uniform slab mesh ($\Delta x_0 = 1$, where
scaled and unscaled time factors coincide) with `doubleS4Quadrature`, vacuum cross sections, zero
initial state, unit left inflow, and $\Delta t = (3\mu_{m_0})^{-1}$, no state satisfies
`IsLiteralEq4dLDBEStep`. -/
theorem not_exists_isLiteralEq4dLDBEStep :
    let mesh := uniformSlabMesh 1 (by omega) 1 zero_lt_one
    let m₀ : Fin 8 := ⟨4, by omega⟩
    let hm₀ : 0 < doubleS4Quadrature.ordinate m₀ := doubleS4Quadrature_ordinate_four_pos
    let coeff : CellStepCoeff 1 8 := {
      speed := 1, dt := (3 * doubleS4Quadrature.ordinate m₀)⁻¹
      sigmaT := 0, sigmaS := 0, sourceBar := 0, sourceHat := 0
      inflowLeft := fun _ ↦ 1, inflowRight := 0, speed_pos := zero_lt_one
      dt_pos := inv_pos.mpr (mul_pos (by norm_num) hm₀)
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ le_rfl }
    ¬ ∃ psiBar psiHat psiEdge,
      IsLiteralEq4dLDBEStep (by omega) mesh doubleS4Quadrature coeff 0 0
        psiBar psiHat psiEdge := by
  intro mesh m₀ hm₀ coeff ⟨psiBar, psiHat, psiEdge, h0, h1, haux, hbc⟩
  have hw : mesh.cellWidth 0 = 1 := by rw [uniformSlabMesh_cellWidth]; norm_num
  have hμ : doubleS4Quadrature.ordinate m₀ ≠ 0 := hm₀.ne'
  have hdt_inv : 1 / (coeff.speed * coeff.dt) = 3 * doubleS4Quadrature.ordinate m₀ := by
    change 1 / (1 * (3 * doubleS4Quadrature.ordinate m₀)⁻¹) = 3 * doubleS4Quadrature.ordinate m₀
    field_simp [hμ]
  have he0 := h0 m₀ 0; have he1 := h1 m₀ 0
  have hcr : psiEdge m₀ ⟨1, by omega⟩ = cornerRight (psiBar m₀ 0) (psiHat m₀ 0) :=
    (haux m₀ 0).2 hm₀
  have hin : psiEdge m₀ ⟨1, by omega⟩ = 1 := (hbc m₀).1 hm₀
  rw [hw, hdt_inv] at he0 he1
  change (3 * doubleS4Quadrature.ordinate m₀) * (psiBar m₀ 0 - 0) +
    doubleS4Quadrature.ordinate m₀ * (psiEdge m₀ ⟨1, by omega⟩ - psiEdge m₀ 0) +
    0 * 1 * psiBar m₀ 0 = (1 / 2) * (0 * discScalarMoment doubleS4Quadrature
      (fun m' ↦ psiBar m' 0) + 0) at he0
  change (3 * doubleS4Quadrature.ordinate m₀) * (psiHat m₀ 0 - 0) +
    3 * doubleS4Quadrature.ordinate m₀ * (psiEdge m₀ ⟨1, by omega⟩ + psiEdge m₀ 0 -
      2 * psiBar m₀ 0) + 0 * 1 * psiHat m₀ 0 =
    (1 / 2) * (0 * discScalarMoment doubleS4Quadrature (fun m' ↦ psiHat m' 0) + 0) at he1
  rw [hin] at he0 he1 hcr; rw [cornerRight_apply] at hcr
  have hcomb : 9 * doubleS4Quadrature.ordinate m₀ = 0 := by
    linear_combination 3 * he0 + he1 - 3 * doubleS4Quadrature.ordinate m₀ * hcr.symm
  exact hμ (by linarith)

/-- Literal printed unscaled-time LD-BE predicate omitting the cell width $\Delta x_i$ in the
time-derivative terms. -/
def IsLiteralUnscaledLDBEStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  (∀ m i, (1 / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
    quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
    coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
      (mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiBar m' i) + coeff.sourceBar i)) ∧
  (∀ m i, (1 / (coeff.speed * coeff.dt)) * (psiHat m i - psiHatPrev m i) +
    3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
    coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
      (mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiHat m' i) + coeff.sourceHat i)) ∧
  (∀ m i, (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
    (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
  (∀ m, (0 < quad.ordinate m → psiEdge m 0 = coeff.inflowLeft m) ∧
    (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m))

/-- Spatially homogeneous pure-absorber backward-Euler benchmark on a 2-cell unit slab
($\Delta x_i = 1/2$): the exact spatially uniform backward-Euler state $\bar{\psi} = 1/2$,
$\hat{\psi} = 0$, $\psi_{\mathrm{edge}} = 1/2$ satisfies `IsLDBEStep`. -/
theorem isLDBEStep_homogeneous_be :
    let mesh := uniformSlabMesh 2 (by omega) 1 zero_lt_one
    let coeff : CellStepCoeff 2 8 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaS := 0
      sourceBar := 0, sourceHat := 0, inflowLeft := fun _ ↦ 1 / 2, inflowRight := fun _ ↦ 1 / 2
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ zero_le_one }
    IsLDBEStep mesh doubleS4Quadrature coeff (fun _ _ ↦ 1) 0
      (fun _ _ ↦ 1 / 2) 0 (fun _ _ ↦ 1 / 2) := by
  refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun _ _ ↦ ⟨fun _ ↦ by rw [cornerLeft_apply]; norm_num,
    fun _ ↦ by rw [cornerRight_apply]; norm_num⟩, fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · rw [uniformSlabMesh_cellWidth]
    change ((1 : ℝ) / (2 : ℕ) / (1 * 1)) * (1 / 2 - 1) +
      doubleS4Quadrature.ordinate m * (1 / 2 - 1 / 2) + 1 * ((1 : ℝ) / (2 : ℕ)) * (1 / 2) =
      ((1 : ℝ) / (2 : ℕ) / 2) * (0 * discScalarMoment doubleS4Quadrature (fun _ ↦ 1 / 2) + 0)
    norm_num
  · rw [uniformSlabMesh_cellWidth]
    change ((1 : ℝ) / (2 : ℕ) / (1 * 1)) * (0 - 0) +
      3 * doubleS4Quadrature.ordinate m * (1 / 2 + 1 / 2 - 2 * (1 / 2)) +
      1 * ((1 : ℝ) / (2 : ℕ)) * 0 =
      ((1 : ℝ) / (2 : ℕ) / 2) * (0 * discScalarMoment doubleS4Quadrature (fun _ ↦ 0) + 0)
    norm_num

/-- **Discrepancy 2 counterexample**: on the same 2-cell uniform slab ($\Delta x_i = 1/2 \ne 1$),
the exact spatially homogeneous backward-Euler state fails `IsLiteralUnscaledLDBEStep`. -/
theorem not_isLiteralUnscaledLDBEStep_homogeneous_be :
    let mesh := uniformSlabMesh 2 (by omega) 1 zero_lt_one
    let coeff : CellStepCoeff 2 8 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaS := 0
      sourceBar := 0, sourceHat := 0, inflowLeft := fun _ ↦ 1 / 2, inflowRight := fun _ ↦ 1 / 2
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ zero_le_one }
    ¬ IsLiteralUnscaledLDBEStep mesh doubleS4Quadrature coeff (fun _ _ ↦ 1) 0
      (fun _ _ ↦ 1 / 2) 0 (fun _ _ ↦ 1 / 2) := by
  intro mesh coeff h
  have h0 := h.1 0 0; rw [uniformSlabMesh_cellWidth] at h0
  change (1 / (1 * 1)) * (1 / 2 - 1) +
    doubleS4Quadrature.ordinate 0 * (1 / 2 - 1 / 2) + 1 * ((1 : ℝ) / (2 : ℕ)) * (1 / 2) =
    ((1 : ℝ) / (2 : ℕ) / 2) * (0 * discScalarMoment doubleS4Quadrature (fun _ ↦ 1 / 2) + 0) at h0
  norm_num at h0

/-! ### General $2 \times 2$ upwind cell solver and fixed-source sweep unique solvability -/

/-- Determinant $\alpha_0 \alpha_1 + 3|\mu|\alpha_0 + |\mu|\alpha_1 + 6\mu^2$ of the $2 \times 2$
upwind LD cell moment system. -/
noncomputable def ldCellDet (α0 α1 μ : ℝ) : ℝ :=
  α0 * α1 + 3 * |μ| * α0 + |μ| * α1 + 6 * μ ^ 2
theorem ldCellDet_def (α0 α1 μ : ℝ) :
    ldCellDet α0 α1 μ = α0 * α1 + 3 * |μ| * α0 + |μ| * α1 + 6 * μ ^ 2 := rfl
@[simp, grind =] theorem ldCellDet_apply (α0 α1 μ : ℝ) :
    ldCellDet α0 α1 μ = α0 * α1 + 3 * |μ| * α0 + |μ| * α1 + 6 * μ ^ 2 := rfl

/-- Strict positivity of `ldCellDet α0 α1 μ` whenever $\alpha_0 > 0$, $\alpha_1 \ge 0$, and
$\mu \ne 0$. -/
theorem ldCellDet_pos {α0 α1 μ : ℝ} (hα0 : 0 < α0) (hα1 : 0 ≤ α1) (hμ : μ ≠ 0) :
    0 < ldCellDet α0 α1 μ := by
  rw [ldCellDet_apply]
  linarith [mul_nonneg hα0.le hα1,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg μ)) hα0.le,
    mul_nonneg (abs_nonneg μ) hα1, mul_pos (by norm_num : (0 : ℝ) < 6) (sq_pos_of_ne_zero hμ)]

/-- Explicit cell-average component $\bar{\psi}$ of the $2 \times 2$ upwind LD cell solver. -/
noncomputable def ldCellSolveBar (α0 α1 μ psiIn b0 b1 : ℝ) : ℝ :=
  ((α1 + 3 * |μ|) * (b0 + |μ| * psiIn) - μ * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ
theorem ldCellSolveBar_def (α0 α1 μ psiIn b0 b1 : ℝ) :
    ldCellSolveBar α0 α1 μ psiIn b0 b1 =
      ((α1 + 3 * |μ|) * (b0 + |μ| * psiIn) - μ * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ := rfl
@[simp, grind =] theorem ldCellSolveBar_apply (α0 α1 μ psiIn b0 b1 : ℝ) :
    ldCellSolveBar α0 α1 μ psiIn b0 b1 =
      ((α1 + 3 * |μ|) * (b0 + |μ| * psiIn) - μ * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ := rfl

/-- Explicit first-spatial-moment component $\hat{\psi}$ of the $2 \times 2$ upwind LD cell
solver. -/
noncomputable def ldCellSolveHat (α0 α1 μ psiIn b0 b1 : ℝ) : ℝ :=
  (3 * μ * (b0 + |μ| * psiIn) + (α0 + |μ|) * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ
theorem ldCellSolveHat_def (α0 α1 μ psiIn b0 b1 : ℝ) :
    ldCellSolveHat α0 α1 μ psiIn b0 b1 =
      (3 * μ * (b0 + |μ| * psiIn) + (α0 + |μ|) * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ := rfl
@[simp, grind =] theorem ldCellSolveHat_apply (α0 α1 μ psiIn b0 b1 : ℝ) :
    ldCellSolveHat α0 α1 μ psiIn b0 b1 =
      (3 * μ * (b0 + |μ| * psiIn) + (α0 + |μ|) * (b1 - 3 * μ * psiIn)) / ldCellDet α0 α1 μ := rfl

/-- Exact unique characterization of the $2 \times 2$ upwind LD cell equations for $\mu > 0$. -/
theorem ldCellSolve_iff_of_pos {α0 α1 μ psiIn b0 b1 uBar uHat : ℝ}
    (hμ : 0 < μ) (hdet : ldCellDet α0 α1 μ ≠ 0) :
    (α0 * uBar + μ * (cornerRight uBar uHat - psiIn) = b0 ∧
      α1 * uHat + 3 * μ * (cornerRight uBar uHat + psiIn - 2 * uBar) = b1) ↔
      (uBar = ldCellSolveBar α0 α1 μ psiIn b0 b1 ∧
        uHat = ldCellSolveHat α0 α1 μ psiIn b0 b1) := by
  have habs : |μ| = μ := abs_of_pos hμ
  have hdet_eq : ldCellDet α0 α1 μ = α0 * α1 + 3 * μ * α0 + μ * α1 + 6 * μ ^ 2 := by
    rw [ldCellDet_apply, habs]
  constructor
  · rintro ⟨h0, h1⟩
    rw [cornerRight_apply] at h0 h1
    rw [ldCellSolveBar_apply, ldCellSolveHat_apply, habs]
    refine ⟨?_, ?_⟩ <;> apply eq_div_of_mul_eq hdet <;> rw [hdet_eq]
    · linear_combination (α1 + 3 * μ) * h0 - μ * h1
    · linear_combination 3 * μ * h0 + (α0 + μ) * h1
  · rintro ⟨rfl, rfl⟩
    rw [cornerRight_apply, ldCellSolveBar_apply, ldCellSolveHat_apply, habs]
    exact ⟨by field_simp [hdet]; rw [hdet_eq]; ring, by field_simp [hdet]; rw [hdet_eq]; ring⟩

/-- Exact unique characterization of the $2 \times 2$ upwind LD cell equations for $\mu < 0$. -/
theorem ldCellSolve_iff_of_neg {α0 α1 μ psiIn b0 b1 uBar uHat : ℝ}
    (hμ : μ < 0) (hdet : ldCellDet α0 α1 μ ≠ 0) :
    (α0 * uBar + μ * (psiIn - cornerLeft uBar uHat) = b0 ∧
      α1 * uHat + 3 * μ * (psiIn + cornerLeft uBar uHat - 2 * uBar) = b1) ↔
      (uBar = ldCellSolveBar α0 α1 μ psiIn b0 b1 ∧
        uHat = ldCellSolveHat α0 α1 μ psiIn b0 b1) := by
  have habs : |μ| = -μ := abs_of_neg hμ
  have hdet_eq : ldCellDet α0 α1 μ = α0 * α1 - 3 * μ * α0 - μ * α1 + 6 * μ ^ 2 := by
    rw [ldCellDet_apply, habs]; ring
  constructor
  · rintro ⟨h0, h1⟩
    rw [cornerLeft_apply] at h0 h1
    rw [ldCellSolveBar_apply, ldCellSolveHat_apply, habs]
    refine ⟨?_, ?_⟩ <;> apply eq_div_of_mul_eq hdet <;> rw [hdet_eq]
    · linear_combination (α1 - 3 * μ) * h0 - μ * h1
    · linear_combination 3 * μ * h0 + (α0 - μ) * h1
  · rintro ⟨rfl, rfl⟩
    rw [cornerLeft_apply, ldCellSolveBar_apply, ldCellSolveHat_apply, habs]
    exact ⟨by field_simp [hdet]; rw [hdet_eq]; ring, by field_simp [hdet]; rw [hdet_eq]; ring⟩

/-! ### Coupled multi-angle discrete energy identity, coercivity, and unique solvability -/

private theorem sum_fin_succ_sub_castSucc : ∀ {I : ℕ} (f : Fin (I + 1) → ℝ),
    ∑ i : Fin I, (f i.succ - f i.castSucc) = f (Fin.last I) - f 0
  | 0, f => by simp
  | I + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin I, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin I, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, sum_fin_succ_sub_castSucc (fun k ↦ f k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Nonnegative upwind streaming energy quadratic form comprising boundary outflow squares and
interior/inflow upwind jump squares across all discrete ordinates. -/
noncomputable def upwindStreamingEnergy {M I : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → Fin I → ℝ) : ℝ :=
  let uEdge := upwindEdgeFlux quad 0 0 uBar uHat
  ∑ m : Fin M, quad.weight m * |quad.ordinate m| *
    (if 0 < quad.ordinate m then
      (1 / 2) * (uEdge m (Fin.last I)) ^ 2 +
        (1 / 2) * ∑ i : Fin I, (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2
    else
      (1 / 2) * (uEdge m 0) ^ 2 +
        (1 / 2) * ∑ i : Fin I, (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2)

theorem upwindStreamingEnergy_def {M I : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → Fin I → ℝ) :
    upwindStreamingEnergy quad uBar uHat =
      let uEdge := upwindEdgeFlux quad 0 0 uBar uHat
      ∑ m : Fin M, quad.weight m * |quad.ordinate m| *
        (if 0 < quad.ordinate m then
          (1 / 2) * (uEdge m (Fin.last I)) ^ 2 +
            (1 / 2) * ∑ i : Fin I, (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2
        else
          (1 / 2) * (uEdge m 0) ^ 2 +
            (1 / 2) * ∑ i : Fin I,
              (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2) := rfl

/-- Nonnegativity of `upwindStreamingEnergy`. -/
theorem upwindStreamingEnergy_nonneg {M I : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → Fin I → ℝ) :
    0 ≤ upwindStreamingEnergy quad uBar uHat := by
  dsimp only [upwindStreamingEnergy]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg
    (mul_nonneg (quad.weight_pos m).le (abs_nonneg _)) ?_
  split_ifs <;> refine add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Interior interface jump control: for any ordinate `m` and adjacent cells `j` and `j + 1`,
`upwindStreamingEnergy` dominates $\frac{1}{2} w_m |\mu_m| (u_{L,m,j+1} - u_{R,m,j})^2$. -/
theorem jump_sq_le_upwindStreamingEnergy {M I : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → Fin I → ℝ) (m : Fin M) {j : ℕ} (hj : j + 1 < I) :
    (1 / 2) * quad.weight m * |quad.ordinate m| *
      (cornerLeft (uBar m ⟨j + 1, hj⟩) (uHat m ⟨j + 1, hj⟩) -
        cornerRight (uBar m ⟨j, by omega⟩) (uHat m ⟨j, by omega⟩)) ^ 2 ≤
      upwindStreamingEnergy quad uBar uHat := by
  set uEdge := upwindEdgeFlux quad 0 0 uBar uHat
  let i0 : Fin I := ⟨j, by omega⟩; let i1 : Fin I := ⟨j + 1, hj⟩
  have hnode : i1.castSucc = i0.succ := by ext; simp [i0, i1]
  have hwμ : 0 ≤ quad.weight m * |quad.ordinate m| :=
    mul_nonneg (quad.weight_pos m).le (abs_nonneg _)
  refine le_trans ?_ (by
    dsimp only [upwindStreamingEnergy]
    refine Finset.single_le_sum (fun m' _ ↦ mul_nonneg
      (mul_nonneg (quad.weight_pos m').le (abs_nonneg _)) ?_) (Finset.mem_univ m)
    split_ifs <;> exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte]
    have hterm := Finset.single_le_sum (f := fun i : Fin I ↦
      (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0)
    have heval : uEdge m i0.succ = cornerLeft (uBar m i1) (uHat m i1) := by
      rw [← hnode]; exact upwindEdgeFlux_castSucc_of_neg quad 0 0 uBar uHat hneg i1
    rw [heval, show (cornerRight (uBar m i0) (uHat m i0) - cornerLeft (uBar m i1) (uHat m i1)) ^ 2 =
      (cornerLeft (uBar m i1) (uHat m i1) - cornerRight (uBar m i0) (uHat m i0)) ^ 2 by ring]
      at hterm
    have hm := mul_le_mul_of_nonneg_left (show (1 / 2) *
        (cornerLeft (uBar m i1) (uHat m i1) - cornerRight (uBar m i0) (uHat m i0)) ^ 2 ≤
        (1 / 2) * (uEdge m 0) ^ 2 +
          (1 / 2) * ∑ i : Fin I, (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2 by
      linarith [sq_nonneg (uEdge m 0)]) hwμ
    linarith
  · exact absurd hzero (quad.ordinate_ne_zero m)
  · simp only [hpos, ↓reduceIte]
    have hterm := Finset.single_le_sum (f := fun i : Fin I ↦
      (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i1)
    have heval : uEdge m i1.castSucc = cornerRight (uBar m i0) (uHat m i0) := by
      rw [hnode]; exact upwindEdgeFlux_succ_of_pos quad 0 0 uBar uHat hpos i0
    rw [heval] at hterm
    have hm := mul_le_mul_of_nonneg_left (show (1 / 2) *
        (cornerLeft (uBar m i1) (uHat m i1) - cornerRight (uBar m i0) (uHat m i0)) ^ 2 ≤
        (1 / 2) * (uEdge m (Fin.last I)) ^ 2 +
          (1 / 2) * ∑ i : Fin I, (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2 by
      linarith [sq_nonneg (uEdge m (Fin.last I))]) hwμ
    linarith

/-- Homogeneous cell-average left-hand-side operator of the coupled LD-BE system on
`FullAngularState M I`. -/
noncomputable def ldStepOpBar {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (u : FullAngularState M I) (m : Fin M) (i : Fin I) : ℝ :=
  let uEdge := upwindEdgeFlux quad 0 0 u.1 u.2
  (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.1 m i +
    quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc) +
    coeff.sigmaT i * mesh.cellWidth i * u.1 m i -
    (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.1 m' i)

theorem ldStepOpBar_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (u : FullAngularState M I) :
    ldStepOpBar mesh quad coeff u = fun m i ↦
      let uEdge := upwindEdgeFlux quad 0 0 u.1 u.2
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.1 m i +
        quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * u.1 m i -
        (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.1 m' i) := rfl

@[simp, grind =] theorem ldStepOpBar_apply {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) (u : FullAngularState M I)
    (m : Fin M) (i : Fin I) :
    ldStepOpBar mesh quad coeff u m i =
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.1 m i +
        quad.ordinate m * (upwindEdgeFlux quad 0 0 u.1 u.2 m i.succ -
          upwindEdgeFlux quad 0 0 u.1 u.2 m i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * u.1 m i -
        (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.1 m' i) := rfl

/-- Homogeneous first-spatial-moment left-hand-side operator of the coupled LD-BE system on
`FullAngularState M I`. -/
noncomputable def ldStepOpHat {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (u : FullAngularState M I) (m : Fin M) (i : Fin I) : ℝ :=
  let uEdge := upwindEdgeFlux quad 0 0 u.1 u.2
  (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.2 m i +
    3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * u.1 m i) +
    coeff.sigmaT i * mesh.cellWidth i * u.2 m i -
    (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.2 m' i)

theorem ldStepOpHat_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (u : FullAngularState M I) :
    ldStepOpHat mesh quad coeff u = fun m i ↦
      let uEdge := upwindEdgeFlux quad 0 0 u.1 u.2
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.2 m i +
        3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * u.1 m i) +
        coeff.sigmaT i * mesh.cellWidth i * u.2 m i -
        (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.2 m' i) := rfl

@[simp, grind =] theorem ldStepOpHat_apply {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) (u : FullAngularState M I)
    (m : Fin M) (i : Fin I) :
    ldStepOpHat mesh quad coeff u m i =
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * u.2 m i +
        3 * quad.ordinate m * (upwindEdgeFlux quad 0 0 u.1 u.2 m i.succ +
          upwindEdgeFlux quad 0 0 u.1 u.2 m i.castSucc - 2 * u.1 m i) +
        coeff.sigmaT i * mesh.cellWidth i * u.2 m i -
        (mesh.cellWidth i / 2) * coeff.sigmaS i * discScalarMoment quad (fun m' ↦ u.2 m' i) := rfl

private theorem cell_collision_pairing_eq {M : ℕ} (quad : AngularQuadrature M)
    (αt h σt σs : ℝ) (v : Fin M → ℝ) :
    (∑ m : Fin M, quad.weight m * (v m *
      (αt * v m + σt * h * v m - (h / 2) * σs * discScalarMoment quad v))) =
      (αt + (σt - σs) * h) * (∑ m : Fin M, quad.weight m * (v m) ^ 2) +
        σs * h * ∑ m : Fin M, quad.weight m * (v m - (1 / 2) * discScalarMoment quad v) ^ 2 := by
  rw [sum_weight_mul_sub_half_discScalarMoment_sq]
  set S := discScalarMoment quad v
  simp_rw [show ∀ m : Fin M, quad.weight m * (v m * (αt * v m + σt * h * v m - (h / 2) * σs * S)) =
      (αt + σt * h) * (quad.weight m * (v m) ^ 2) - ((h / 2) * σs * S) * (quad.weight m * v m) from
    fun _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (αt + σt * h) * (∑ m, quad.weight m * (v m) ^ 2) - h / 2 * σs * S * S = _; ring

private theorem sum_streaming_pairing_eq {M I : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → Fin I → ℝ) :
    let uEdge := upwindEdgeFlux quad 0 0 uBar uHat
    (∑ i : Fin I, ∑ m : Fin M, quad.weight m *
      (uBar m i * (quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc)) +
        (1 / 3) * uHat m i *
          (3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * uBar m i)))) =
      upwindStreamingEnergy quad uBar uHat := by
  dsimp only [upwindStreamingEnergy]
  set uEdge := upwindEdgeFlux quad 0 0 uBar uHat
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, abs_of_neg hneg]
    have hcell : ∀ i : Fin I,
        uBar m i * (quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc)) +
          (1 / 3) * uHat m i *
            (3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * uBar m i)) =
        (-quad.ordinate m) * ((1 / 2) * ((uEdge m i.castSucc) ^ 2 - (uEdge m i.succ) ^ 2) +
          (1 / 2) * (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2) := fun i ↦ by
      have hcs : uEdge m i.castSucc = cornerLeft (uBar m i) (uHat m i) :=
        upwindEdgeFlux_castSucc_of_neg quad 0 0 uBar uHat hneg i
      rw [hcs, cornerLeft_apply, cornerRight_apply]; ring
    simp_rw [hcell, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlast : uEdge m (Fin.last I) = 0 := upwindEdgeFlux_last_of_neg quad 0 0 uBar uHat hneg
    rw [show (∑ x : Fin I, ((uEdge m x.castSucc) ^ 2 - (uEdge m x.succ) ^ 2)) =
        -∑ x : Fin I, ((uEdge m x.succ) ^ 2 - (uEdge m x.castSucc) ^ 2) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_fin_succ_sub_castSucc (fun k ↦ (uEdge m k) ^ 2), hlast]; ring
  · exact absurd hzero (quad.ordinate_ne_zero m)
  · simp only [hpos, ↓reduceIte, abs_of_pos hpos]
    have hcell : ∀ i : Fin I,
        uBar m i * (quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc)) +
          (1 / 3) * uHat m i *
            (3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * uBar m i)) =
        quad.ordinate m * ((1 / 2) * ((uEdge m i.succ) ^ 2 - (uEdge m i.castSucc) ^ 2) +
          (1 / 2) * (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2) := fun i ↦ by
      have hsc : uEdge m i.succ = cornerRight (uBar m i) (uHat m i) :=
        upwindEdgeFlux_succ_of_pos quad 0 0 uBar uHat hpos i
      rw [hsc, cornerRight_apply, cornerLeft_apply]; ring
    simp_rw [hcell, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero0 : uEdge m 0 = 0 := upwindEdgeFlux_zero_of_pos quad 0 0 uBar uHat hpos
    rw [sum_fin_succ_sub_castSucc (fun k ↦ (uEdge m k) ^ 2), hzero0]; ring

/-- **Global coupled multi-cell, multi-angle discrete LD-BE energy identity**: pairing
`(ldStepOpBar, ldStepOpHat)` with `(uBar, (1/3) • uHat)` decomposes into strictly positive
time-plus-absorption modal $L^2$ norms, nonnegative angular-anisotropy scattering dissipation, and
`upwindStreamingEnergy`. -/
theorem sum_ldStepOp_pairing_eq {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (uBar uHat : Fin M → Fin I → ℝ) :
    (∑ i : Fin I, ∑ m : Fin M, quad.weight m *
      (uBar m i * ldStepOpBar mesh quad coeff (uBar, uHat) m i +
        (1 / 3) * uHat m i * ldStepOpHat mesh quad coeff (uBar, uHat) m i)) =
      (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt) +
          coeff.sigmaA i * mesh.cellWidth i) *
        ∑ m : Fin M, quad.weight m * ((uBar m i) ^ 2 + (1 / 3) * (uHat m i) ^ 2)) +
      (∑ i : Fin I, coeff.sigmaS i * mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m *
          ((uBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uBar m' i)) ^ 2 +
            (1 / 3) * (uHat m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uHat m' i)) ^ 2)) +
      upwindStreamingEnergy quad uBar uHat := by
  set uEdge := upwindEdgeFlux quad 0 0 uBar uHat
  have hcomb : ∀ (f g : Fin M → ℝ),
      (∑ m : Fin M, quad.weight m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2)) =
        (∑ m : Fin M, quad.weight m * (f m) ^ 2) +
          (1 / 3) * ∑ m : Fin M, quad.weight m * (g m) ^ 2 := fun f g ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : ∀ i : Fin I, (∑ m : Fin M, quad.weight m *
      (uBar m i * ldStepOpBar mesh quad coeff (uBar, uHat) m i +
        (1 / 3) * uHat m i * ldStepOpHat mesh quad coeff (uBar, uHat) m i)) =
      ((mesh.cellWidth i / (coeff.speed * coeff.dt) + coeff.sigmaA i * mesh.cellWidth i) *
        ∑ m : Fin M, quad.weight m * ((uBar m i) ^ 2 + (1 / 3) * (uHat m i) ^ 2)) +
      (coeff.sigmaS i * mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m *
          ((uBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uBar m' i)) ^ 2 +
            (1 / 3) * (uHat m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uHat m' i)) ^ 2)) +
      ∑ m : Fin M, quad.weight m *
        (uBar m i * (quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc)) +
          (1 / 3) * uHat m i *
            (3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * uBar m i))) := by
    intro i
    have h0 := cell_collision_pairing_eq quad (mesh.cellWidth i / (coeff.speed * coeff.dt))
      (mesh.cellWidth i) (coeff.sigmaT i) (coeff.sigmaS i) (fun m ↦ uBar m i)
    have h1 := cell_collision_pairing_eq quad (mesh.cellWidth i / (coeff.speed * coeff.dt))
      (mesh.cellWidth i) (coeff.sigmaT i) (coeff.sigmaS i) (fun m ↦ uHat m i)
    simp_rw [show ∀ m : Fin M, quad.weight m *
        (uBar m i * ldStepOpBar mesh quad coeff (uBar, uHat) m i +
          (1 / 3) * uHat m i * ldStepOpHat mesh quad coeff (uBar, uHat) m i) =
        quad.weight m * (uBar m i * ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * uBar m i +
          coeff.sigmaT i * mesh.cellWidth i * uBar m i - (mesh.cellWidth i / 2) *
            coeff.sigmaS i * discScalarMoment quad (fun m' ↦ uBar m' i))) +
        (1 / 3) * (quad.weight m * (uHat m i *
          ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * uHat m i +
            coeff.sigmaT i * mesh.cellWidth i * uHat m i - (mesh.cellWidth i / 2) *
              coeff.sigmaS i * discScalarMoment quad (fun m' ↦ uHat m' i)))) +
        quad.weight m * (uBar m i * (quad.ordinate m * (uEdge m i.succ - uEdge m i.castSucc)) +
          (1 / 3) * uHat m i *
            (3 * quad.ordinate m * (uEdge m i.succ + uEdge m i.castSucc - 2 * uBar m i))) from
      fun _ ↦ by simp only [ldStepOpBar_apply, ldStepOpHat_apply]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0, h1, ← CellStepCoeff.sigmaA_apply, hcomb (fun m ↦ uBar m i) (fun m ↦ uHat m i),
      hcomb (fun m ↦ uBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uBar m' i))
        (fun m ↦ uHat m i - (1 / 2) * discScalarMoment quad (fun m' ↦ uHat m' i))]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [sum_streaming_pairing_eq]

private noncomputable def ldStepLinearMap {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) :
    FullAngularState M I →ₗ[ℝ] FullAngularState M I where
  toFun u := (ldStepOpBar mesh quad coeff u, ldStepOpHat mesh quad coeff u)
  map_add' u v := by
    have hedge : ∀ m k, upwindEdgeFlux quad 0 0 (u.1 + v.1) (u.2 + v.2) m k =
        upwindEdgeFlux quad 0 0 u.1 u.2 m k + upwindEdgeFlux quad 0 0 v.1 v.2 m k :=
      fun m k ↦ by simpa using upwindEdgeFlux_add quad 0 0 0 0 u.1 v.1 u.2 v.2 m k
    have hmom : ∀ (f g : Fin M → ℝ), discScalarMoment quad (fun m' ↦ f m' + g m') =
        discScalarMoment quad f + discScalarMoment quad g := fun f g ↦ by
      simp only [discScalarMoment_apply, mul_add, Finset.sum_add_distrib]
    ext m i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ldStepOpBar_apply,
      ldStepOpHat_apply, hedge, hmom] <;> ring
  map_smul' a u := by
    have hedge : ∀ m k, upwindEdgeFlux quad 0 0 (a • u.1) (a • u.2) m k =
        a * upwindEdgeFlux quad 0 0 u.1 u.2 m k :=
      fun m k ↦ by simpa using upwindEdgeFlux_smul quad a 0 0 u.1 u.2 m k
    have hmom : ∀ (f : Fin M → ℝ), discScalarMoment quad (fun m' ↦ a * f m') =
        a * discScalarMoment quad f := fun f ↦ by
      simp only [discScalarMoment_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    ext m i <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, ldStepOpBar_apply, ldStepOpHat_apply, hedge, hmom] <;> ring

private theorem quad_modal_sq_nonneg {M : ℕ} (quad : AngularQuadrature M) (f g : Fin M → ℝ) :
    0 ≤ ∑ m : Fin M, quad.weight m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2) :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (quad.weight_pos m).le
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))

private theorem ldStepLinearMap_injective {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) :
    Function.Injective (ldStepLinearMap mesh quad coeff) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu; rw [LinearMap.mem_ker] at hu
  have hbar : ldStepOpBar mesh quad coeff (u.1, u.2) = 0 := congrArg Prod.fst hu
  have hhat : ldStepOpHat mesh quad coeff (u.1, u.2) = 0 := congrArg Prod.snd hu
  have hpair := sum_ldStepOp_pairing_eq mesh quad coeff u.1 u.2
  simp only [hbar, hhat, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero] at hpair
  have haniso : 0 ≤ ∑ i : Fin I, coeff.sigmaS i * mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m *
        ((u.1 m i - (1 / 2) * discScalarMoment quad (fun m' ↦ u.1 m' i)) ^ 2 +
          (1 / 3) * (u.2 m i - (1 / 2) * discScalarMoment quad (fun m' ↦ u.2 m' i)) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (coeff.sigmaS_nonneg i) (mesh.cellWidth_pos i).le) (quad_modal_sq_nonneg quad _ _)
  have hstr := upwindStreamingEnergy_nonneg quad u.1 u.2
  have hcell_nn : ∀ i : Fin I, 0 ≤ (mesh.cellWidth i / (coeff.speed * coeff.dt) +
        coeff.sigmaA i * mesh.cellWidth i) *
      ∑ m : Fin M, quad.weight m * ((u.1 m i) ^ 2 + (1 / 3) * (u.2 m i) ^ 2) := fun i ↦
    mul_nonneg (add_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos).le
      (mul_nonneg (coeff.sigmaA_nonneg i) (mesh.cellWidth_pos i).le))
      (quad_modal_sq_nonneg quad _ _)
  have hmass_le : ∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt) +
        coeff.sigmaA i * mesh.cellWidth i) *
      ∑ m : Fin M, quad.weight m * ((u.1 m i) ^ 2 + (1 / 3) * (u.2 m i) ^ 2) ≤ 0 := by linarith
  have hall_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hcell_nn i).mp
    (le_antisymm hmass_le (Finset.sum_nonneg fun i _ ↦ hcell_nn i))
  have hzero_mi : ∀ m i, u.1 m i = 0 ∧ u.2 m i = 0 := fun m i ↦ by
    have hα : 0 < mesh.cellWidth i / (coeff.speed * coeff.dt) +
        coeff.sigmaA i * mesh.cellWidth i := add_pos_of_pos_of_nonneg
      (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos)
      (mul_nonneg (coeff.sigmaA_nonneg i) (mesh.cellWidth_pos i).le)
    have hsum_m := (mul_eq_zero.mp (hall_i i (Finset.mem_univ i))).resolve_left hα.ne'
    have hm := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ mul_nonneg (quad.weight_pos m').le
      (add_nonneg (sq_nonneg (u.1 m' i)) (mul_nonneg (by norm_num) (sq_nonneg (u.2 m' i))))).mp
      hsum_m m (Finset.mem_univ m)
    have hsq0 := (mul_eq_zero.mp hm).resolve_left (quad.weight_pos m).ne'
    have h1 := sq_nonneg (u.1 m i); have h2 := sq_nonneg (u.2 m i)
    exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith) h1),
      sq_eq_zero_iff.mp (le_antisymm (by linarith) h2)⟩
  ext m i
  · exact (hzero_mi m i).1
  · exact (hzero_mi m i).2

/-- **Unconditional existence and uniqueness of `IsModifiedLDBEStep`**: for every slab mesh,
discrete-ordinates quadrature, step coefficients, previous cell-average state `psiBarPrev`, and
reconstructed/previous FSM `psiHatStar`, there exists a unique `(psiBar, psiHat, psiEdge)`
satisfying `IsModifiedLDBEStep`. -/
theorem existsUnique_isModifiedLDBEStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar sol.1 sol.2.1 sol.2.2 := by
  let L := ldStepLinearMap mesh quad coeff
  let eqv := L.linearEquivOfInjective (ldStepLinearMap_injective mesh quad coeff) rfl
  let e0 := upwindEdgeFlux (I := I) quad coeff.inflowLeft coeff.inflowRight 0 0
  let rhs : FullAngularState M I :=
    (fun m i ↦ (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i +
        (mesh.cellWidth i / 2) * coeff.sourceBar i -
        quad.ordinate m * (e0 m i.succ - e0 m i.castSucc),
      fun m i ↦ (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiHatStar m i +
        (mesh.cellWidth i / 2) * coeff.sourceHat i -
        3 * quad.ordinate m * (e0 m i.succ + e0 m i.castSucc))
  have hiff : ∀ (uBar uHat : Fin M → Fin I → ℝ) (uEdge : Fin M → Fin (I + 1) → ℝ),
      IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar uBar uHat uEdge ↔
        L (uBar, uHat) = rhs ∧
          uEdge = upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight uBar uHat := by
    intro uBar uHat uEdge
    have he : ∀ m k, upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight uBar uHat m k =
        e0 m k + upwindEdgeFlux quad 0 0 uBar uHat m k := fun m k ↦ by
      simpa [e0] using upwindEdgeFlux_add quad coeff.inflowLeft 0 coeff.inflowRight 0
        0 uBar 0 uHat m k
    refine ⟨fun h ↦ ⟨?_, h.psiEdge_eq⟩, fun ⟨hL, hE⟩ ↦ ?_⟩
    · ext m i
      · have h0 := h.1 m i; rw [h.psiEdge_eq, he m i.succ, he m i.castSucc] at h0
        change ldStepOpBar mesh quad coeff (uBar, uHat) m i = rhs.1 m i
        rw [ldStepOpBar_apply]; dsimp only [rhs]; linarith
      · have h1 := h.2.1 m i; rw [h.psiEdge_eq, he m i.succ, he m i.castSucc] at h1
        change ldStepOpHat mesh quad coeff (uBar, uHat) m i = rhs.2 m i
        rw [ldStepOpHat_apply]; dsimp only [rhs]; linarith
    · subst hE
      refine ⟨fun m i ↦ ?_, fun m i ↦ ?_,
        fun m i ↦ ⟨fun hm ↦ upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hm i,
          fun hm ↦ upwindEdgeFlux_succ_of_pos _ _ _ _ _ hm i⟩,
        fun m ↦ ⟨fun hm ↦ upwindEdgeFlux_zero_of_pos _ _ _ _ _ hm,
          fun hm ↦ upwindEdgeFlux_last_of_neg _ _ _ _ _ hm⟩⟩
      · have h0 := congr_fun (congr_fun (congrArg Prod.fst hL) m) i
        change ldStepOpBar mesh quad coeff (uBar, uHat) m i = rhs.1 m i at h0
        rw [ldStepOpBar_apply] at h0; dsimp only [rhs] at h0
        rw [he m i.succ, he m i.castSucc]; linarith
      · have h1 := congr_fun (congr_fun (congrArg Prod.snd hL) m) i
        change ldStepOpHat mesh quad coeff (uBar, uHat) m i = rhs.2 m i at h1
        rw [ldStepOpHat_apply] at h1; dsimp only [rhs] at h1
        rw [he m i.succ, he m i.castSucc]; linarith
  let uSol := eqv.symm rhs
  have huSol : L uSol = rhs := eqv.apply_symm_apply rhs
  refine ⟨(uSol.1, uSol.2, upwindEdgeFlux quad coeff.inflowLeft coeff.inflowRight uSol.1 uSol.2),
    (hiff uSol.1 uSol.2 _).mpr ⟨huSol, rfl⟩, fun ⟨bar', hat', edge'⟩ h' ↦ ?_⟩
  obtain ⟨hL', hedge'⟩ := (hiff bar' hat' edge').mp h'
  rcases Prod.mk.inj (eqv.injective (hL'.trans huSol.symm)) with ⟨rfl, rfl⟩; subst hedge'; rfl

/-- **Unconditional existence and uniqueness of the multi-cell fixed-source LD-BE sweep** for
prescribed scalar-flux moments `(phiBar, phiHat)`. -/
theorem existsUnique_isFixedSourceSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
        sol.1 sol.2.1 sol.2.2 := by
  let coeff0 : CellStepCoeff I M := {
    speed := coeff.speed, dt := coeff.dt, sigmaT := coeff.sigmaT, sigmaS := 0
    sourceBar := fun i ↦ coeff.sigmaS i * phiBar i + coeff.sourceBar i
    sourceHat := fun i ↦ coeff.sigmaS i * phiHat i + coeff.sourceHat i
    inflowLeft := coeff.inflowLeft, inflowRight := coeff.inflowRight
    speed_pos := coeff.speed_pos, dt_pos := coeff.dt_pos
    sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := coeff.sigmaT_nonneg }
  have heqv : ∀ sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
        sol.1 sol.2.1 sol.2.2 ↔
      IsModifiedLDBEStep mesh quad coeff0 psiBarPrev psiHatStar sol.1 sol.2.1 sol.2.2 := by
    intro sol; simp only [IsModifiedLDBEStep, IsFixedSourceSweep]
    refine and_congr (forall₂_congr fun _ _ ↦ ?_) (and_congr (forall₂_congr fun _ _ ↦ ?_) Iff.rfl)
      <;> (dsimp only [coeff0]; simp only [Pi.zero_apply, zero_mul, zero_add])
  simpa only [heqv] using existsUnique_isModifiedLDBEStep mesh quad coeff0 psiBarPrev psiHatStar

/-- **Unconditional existence and uniqueness of the reference `IsLDBEStep`**. -/
theorem existsUnique_isLDBEStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev psiHatPrev

/-- Canonical solution operator returning the unique `(psiBar, psiHat, psiEdge)` of
`IsModifiedLDBEStep`. -/
noncomputable def modifiedLDBESolve {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ) :=
  (existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar).choose

/-- `modifiedLDBESolve` satisfies `IsModifiedLDBEStep`. -/
theorem modifiedLDBESolve_spec {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    let sol := modifiedLDBESolve mesh quad coeff psiBarPrev psiHatStar
    IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar sol.1 sol.2.1 sol.2.2 :=
  (existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar).choose_spec.1

/-- Uniqueness characterization of `modifiedLDBESolve`. -/
theorem modifiedLDBESolve_unique {I M : ℕ} {mesh : SlabMesh I} {quad : AngularQuadrature M}
    {coeff : CellStepCoeff I M} {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge) :
    (psiBar, psiHat, psiEdge) = modifiedLDBESolve mesh quad coeff psiBarPrev psiHatStar :=
  (existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar).choose_spec.2
    (psiBar, psiHat, psiEdge) h

/-- **Unconditional discrete modal $L^2$ contractivity** of `IsModifiedLDBEStep` (and hence of
`IsLDBEStep`) for zero external source and zero incoming boundary flux. -/
theorem weighted_l2_le_of_isModifiedLDBEStep_homogeneous {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge)
    (hsrcBar : coeff.sourceBar = 0) (hsrcHat : coeff.sourceHat = 0)
    (hinL : coeff.inflowLeft = 0) (hinR : coeff.inflowRight = 0) :
    (∑ i : Fin I, mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) ≤
    ∑ i : Fin I, mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * ((psiBarPrev m i) ^ 2 + (1 / 3) * (psiHatStar m i) ^ 2) := by
  have hedge : psiEdge = upwindEdgeFlux quad 0 0 psiBar psiHat := by
    simpa only [hinL, hinR] using h.psiEdge_eq
  have hopBar : ∀ m i, ldStepOpBar mesh quad coeff (psiBar, psiHat) m i =
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i := fun m i ↦ by
    have h0 := h.1 m i; rw [hedge, hsrcBar, Pi.zero_apply] at h0; rw [ldStepOpBar_apply]; linarith
  have hopHat : ∀ m i, ldStepOpHat mesh quad coeff (psiBar, psiHat) m i =
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiHatStar m i := fun m i ↦ by
    have h1 := h.2.1 m i; rw [hedge, hsrcHat, Pi.zero_apply] at h1; rw [ldStepOpHat_apply]; linarith
  have hpair := sum_ldStepOp_pairing_eq mesh quad coeff psiBar psiHat
  simp_rw [hopBar, hopHat] at hpair
  have hdiss : 0 ≤ (∑ i : Fin I, coeff.sigmaA i * mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) +
      (∑ i : Fin I, coeff.sigmaS i * mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m *
          ((psiBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiBar m' i)) ^ 2 +
            (1 / 3) * (psiHat m i -
              (1 / 2) * discScalarMoment quad (fun m' ↦ psiHat m' i)) ^ 2)) +
      upwindStreamingEnergy quad psiBar psiHat :=
    add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (mul_nonneg (coeff.sigmaA_nonneg i) (mesh.cellWidth_pos i).le)
        (quad_modal_sq_nonneg quad _ _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (mul_nonneg (coeff.sigmaS_nonneg i) (mesh.cellWidth_pos i).le)
        (quad_modal_sq_nonneg quad _ _)))
      (upwindStreamingEnergy_nonneg quad psiBar psiHat)
  rw [show (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt) +
        coeff.sigmaA i * mesh.cellWidth i) *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) =
      (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) +
      ∑ i : Fin I, coeff.sigmaA i * mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hpair
  have hvdt_pos := coeff.speed_mul_dt_pos
  have hyoung : (∑ i : Fin I, ∑ m : Fin M, quad.weight m *
      (psiBar m i * ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i) +
        (1 / 3) * psiHat m i *
          ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiHatStar m i))) ≤
      (1 / 2) * (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) +
      (1 / 2) * (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        ∑ m : Fin M, quad.weight m * ((psiBarPrev m i) ^ 2 + (1 / 3) * (psiHatStar m i) ^ 2)) := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have hc : 0 ≤ (mesh.cellWidth i / (coeff.speed * coeff.dt)) * quad.weight m :=
      mul_nonneg (div_pos (mesh.cellWidth_pos i) hvdt_pos).le (quad.weight_pos m).le
    have hsq1 := sq_nonneg (psiBar m i - psiBarPrev m i)
    have hsq2 := sq_nonneg (psiHat m i - psiHatStar m i)
    have hm := mul_le_mul_of_nonneg_left (show psiBar m i * psiBarPrev m i +
        (1 / 3) * (psiHat m i * psiHatStar m i) ≤
        (1 / 2) * ((psiBar m i) ^ 2 + (psiBarPrev m i) ^ 2) +
          (1 / 6) * ((psiHat m i) ^ 2 + (psiHatStar m i) ^ 2) by linarith) hc
    linarith [show quad.weight m *
        (psiBar m i * ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i) +
          (1 / 3) * psiHat m i *
            ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiHatStar m i)) =
      ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * quad.weight m) *
        (psiBar m i * psiBarPrev m i + (1 / 3) * (psiHat m i * psiHatStar m i)) by ring,
      show ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * quad.weight m) *
        ((1 / 2) * ((psiBar m i) ^ 2 + (psiBarPrev m i) ^ 2) +
          (1 / 6) * ((psiHat m i) ^ 2 + (psiHatStar m i) ^ 2)) =
      (1 / 2) * ((mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        (quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2))) +
      (1 / 2) * ((mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        (quad.weight m * ((psiBarPrev m i) ^ 2 + (1 / 3) * (psiHatStar m i) ^ 2))) by ring]
  have hmul := mul_le_mul_of_nonneg_left (show
    (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) ≤
    ∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      ∑ m : Fin M, quad.weight m * ((psiBarPrev m i) ^ 2 + (1 / 3) * (psiHatStar m i) ^ 2) by
    linarith) hvdt_pos.le
  have hfac : ∀ (f g : Fin M → Fin I → ℝ),
      (coeff.speed * coeff.dt) * (∑ i : Fin I, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        ∑ m : Fin M, quad.weight m * ((f m i) ^ 2 + (1 / 3) * (g m i) ^ 2)) =
      ∑ i : Fin I, mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m * ((f m i) ^ 2 + (1 / 3) * (g m i) ^ 2) := fun f g ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hvdt_pos.ne']
  rwa [hfac, hfac] at hmul

/-! ### Discrete LOSM algebraic consistency, modified-FSM defect, and SM stopping criterion -/

/-- Algebraically consistent discrete Low-Order Second Moment (LOSM) balance predicate comprising
the cell-average and first-spatial-moment zeroth and first angular moment equations closed by
discrete second-moment factors `(FBar, FEdge)`. -/
def IsDiscreteLOSMStep {I M : ℕ} (mesh : SlabMesh I) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev JBarPrev JHatPrev FBar : Fin I → ℝ) (FEdge : Fin (I + 1) → ℝ)
    (phiBar phiHat JBar JHat : Fin I → ℝ) (phiEdge JEdge : Fin (I + 1) → ℝ) : Prop :=
  (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiBar i - phiBarPrev i) +
    (JEdge i.succ - JEdge i.castSucc) + coeff.sigmaA i * mesh.cellWidth i * phiBar i =
      mesh.cellWidth i * coeff.sourceBar i) ∧
  (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat i - phiHatPrev i) +
    3 * (JEdge i.succ + JEdge i.castSucc - 2 * JBar i) +
    coeff.sigmaA i * mesh.cellWidth i * phiHat i = mesh.cellWidth i * coeff.sourceHat i) ∧
  (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (JBar i - JBarPrev i) +
    (1 / 3) * (phiEdge i.succ - phiEdge i.castSucc) +
    coeff.sigmaT i * mesh.cellWidth i * JBar i = FEdge i.succ - FEdge i.castSucc) ∧
  (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (JHat i - JHatPrev i) +
    (phiEdge i.succ + phiEdge i.castSucc - 2 * phiBar i) +
    coeff.sigmaT i * mesh.cellWidth i * JHat i =
      3 * (FEdge i.succ + FEdge i.castSucc - 2 * FBar i))

theorem isDiscreteLOSMStep_def {I M : ℕ} (mesh : SlabMesh I) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev JBarPrev JHatPrev FBar : Fin I → ℝ) (FEdge : Fin (I + 1) → ℝ)
    (phiBar phiHat JBar JHat : Fin I → ℝ) (phiEdge JEdge : Fin (I + 1) → ℝ) :
    IsDiscreteLOSMStep mesh coeff phiBarPrev phiHatPrev JBarPrev JHatPrev FBar FEdge
      phiBar phiHat JBar JHat phiEdge JEdge =
      ((∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiBar i - phiBarPrev i) +
        (JEdge i.succ - JEdge i.castSucc) + coeff.sigmaA i * mesh.cellWidth i * phiBar i =
          mesh.cellWidth i * coeff.sourceBar i) ∧
      (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat i - phiHatPrev i) +
        3 * (JEdge i.succ + JEdge i.castSucc - 2 * JBar i) +
        coeff.sigmaA i * mesh.cellWidth i * phiHat i = mesh.cellWidth i * coeff.sourceHat i) ∧
      (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (JBar i - JBarPrev i) +
        (1 / 3) * (phiEdge i.succ - phiEdge i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * JBar i = FEdge i.succ - FEdge i.castSucc) ∧
      (∀ i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (JHat i - JHatPrev i) +
        (phiEdge i.succ + phiEdge i.castSucc - 2 * phiBar i) +
        coeff.sigmaT i * mesh.cellWidth i * JHat i =
          3 * (FEdge i.succ + FEdge i.castSucc - 2 * FBar i))) := rfl

private theorem sum_weight_mul_ordinate_sq_moment {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) :
    (∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 * u m) =
      (1 / 3) * discScalarMoment quad u - discSecondMomentFactor quad u := by
  simp only [discScalarMoment_apply, discSecondMomentFactor_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_zeroth_moment_cell {M : ℕ} (quad : AngularQuadrature M)
    (αt c σth rhs : ℝ) (u uPrev stream : Fin M → ℝ)
    (heq : ∀ m, αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m = rhs) :
    αt * (discScalarMoment quad u - discScalarMoment quad uPrev) +
      c * discCurrentMoment quad stream + σth * discScalarMoment quad u = 2 * rhs := by
  have hsum : (∑ m : Fin M, quad.weight m *
      (αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m)) =
      ∑ m : Fin M, quad.weight m * rhs := Finset.sum_congr rfl fun m _ ↦ by rw [heq m]
  rw [← Finset.sum_mul, quad.sum_weight] at hsum
  rwa [show (∑ m : Fin M, quad.weight m *
      (αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m)) =
      αt * (discScalarMoment quad u - discScalarMoment quad uPrev) +
        c * discCurrentMoment quad stream + σth * discScalarMoment quad u by
    simp only [discScalarMoment_apply, discCurrentMoment_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum

private theorem sum_first_moment_cell {M : ℕ} (quad : AngularQuadrature M)
    (αt c σth rhs : ℝ) (u uPrev stream : Fin M → ℝ)
    (heq : ∀ m, αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m = rhs) :
    αt * (discCurrentMoment quad u - discCurrentMoment quad uPrev) +
      c * ((1 / 3) * discScalarMoment quad stream - discSecondMomentFactor quad stream) +
      σth * discCurrentMoment quad u = 0 := by
  have hsum : (∑ m : Fin M, (quad.weight m * quad.ordinate m) *
      (αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m)) =
      ∑ m : Fin M, (quad.weight m * quad.ordinate m) * rhs :=
    Finset.sum_congr rfl fun m _ ↦ by rw [heq m]
  rw [← Finset.sum_mul, quad.sum_weight_mul_ordinate, zero_mul] at hsum
  rwa [show (∑ m : Fin M, (quad.weight m * quad.ordinate m) *
      (αt * (u m - uPrev m) + c * quad.ordinate m * stream m + σth * u m)) =
      αt * (discCurrentMoment quad u - discCurrentMoment quad uPrev) +
        c * (∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 * stream m) +
        σth * discCurrentMoment quad u by
    simp only [discCurrentMoment_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring, sum_weight_mul_ordinate_sq_moment] at hsum

/-- **Exact algebraic consistency of the discrete LOSM system with reference LD-BE**: taking the
zeroth and first discrete angular moments of any `IsLDBEStep` solution yields a solution of
`IsDiscreteLOSMStep` with `FBar` and `FEdge` given by `discSecondMomentFactor`. -/
theorem isDiscreteLOSMStep_of_isLDBEStep {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge) :
    IsDiscreteLOSMStep mesh coeff
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarPrev m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatPrev m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBarPrev m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiHatPrev m i))
      (fun i ↦ discSecondMomentFactor quad (fun m ↦ psiBar m i))
      (fun k ↦ discSecondMomentFactor quad (fun m ↦ psiEdge m k))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiHat m i))
      (fun k ↦ discScalarMoment quad (fun m ↦ psiEdge m k))
      (fun k ↦ discCurrentMoment quad (fun m ↦ psiEdge m k)) := by
  have wsub : ∀ (w f g : Fin M → ℝ),
      (∑ m : Fin M, w m * (f m - g m)) = (∑ m, w m * f m) - ∑ m, w m * g m := fun _ _ _ ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have wtri : ∀ (w f g b : Fin M → ℝ),
      (∑ m : Fin M, w m * (f m + g m - 2 * b m)) =
        (∑ m, w m * f m) + (∑ m, w m * g m) - 2 * ∑ m, w m * b m := fun _ _ _ _ ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm := sum_zeroth_moment_cell quad (mesh.cellWidth i / (coeff.speed * coeff.dt)) 1
      (coeff.sigmaT i * mesh.cellWidth i) ((mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiBar m' i) + coeff.sourceBar i))
      (fun m ↦ psiBar m i) (fun m ↦ psiBarPrev m i)
      (fun m ↦ psiEdge m i.succ - psiEdge m i.castSucc) (fun m ↦ by simpa [one_mul] using h.1 m i)
    simp only [discCurrentMoment_apply] at hm ⊢
    rw [wsub (fun m ↦ quad.weight m * quad.ordinate m)] at hm
    rw [CellStepCoeff.sigmaA_apply]; linarith
  · have hm := sum_zeroth_moment_cell quad (mesh.cellWidth i / (coeff.speed * coeff.dt)) 3
      (coeff.sigmaT i * mesh.cellWidth i) ((mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiHat m' i) + coeff.sourceHat i))
      (fun m ↦ psiHat m i) (fun m ↦ psiHatPrev m i)
      (fun m ↦ psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) (fun m ↦ h.2.1 m i)
    simp only [discCurrentMoment_apply] at hm ⊢
    rw [wtri (fun m ↦ quad.weight m * quad.ordinate m)] at hm
    rw [CellStepCoeff.sigmaA_apply]; linarith
  · have hm := sum_first_moment_cell quad (mesh.cellWidth i / (coeff.speed * coeff.dt)) 1
      (coeff.sigmaT i * mesh.cellWidth i) ((mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiBar m' i) + coeff.sourceBar i))
      (fun m ↦ psiBar m i) (fun m ↦ psiBarPrev m i)
      (fun m ↦ psiEdge m i.succ - psiEdge m i.castSucc) (fun m ↦ by simpa [one_mul] using h.1 m i)
    simp only [discScalarMoment_apply, discSecondMomentFactor_apply] at hm ⊢
    rw [wsub quad.weight, wsub (fun m ↦ quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2))] at hm
    linarith
  · have hm := sum_first_moment_cell quad (mesh.cellWidth i / (coeff.speed * coeff.dt)) 3
      (coeff.sigmaT i * mesh.cellWidth i) ((mesh.cellWidth i / 2) *
        (coeff.sigmaS i * discScalarMoment quad (fun m' ↦ psiHat m' i) + coeff.sourceHat i))
      (fun m ↦ psiHat m i) (fun m ↦ psiHatPrev m i)
      (fun m ↦ psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) (fun m ↦ h.2.1 m i)
    simp only [discScalarMoment_apply, discSecondMomentFactor_apply] at hm ⊢
    rw [wtri quad.weight, wtri (fun m ↦ quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2))] at hm
    linarith

/-- **Exact LOSM scalar-FSM consistency defect under reduced-memory FSM modification**: when
`psiHatStar` replaces `psiHatPrev` in `IsModifiedLDBEStep` while the LOSM equation retains the
unapproximated previous-step scalar FSM `phiHatPrev`, the zeroth-moment FSM residual equals
$(\Delta x_i / (v\Delta t^n))(\sum_m w_m \hat{\psi}_{m,i}^{\star,n-1} - \hat{\phi}_i^{n-1})$. -/
theorem modifiedLDBE_scalar_fsm_defect {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ} (phiHatPrev : Fin I → ℝ)
    (h : IsModifiedLDBEStep mesh quad coeff psiBarPrev psiHatStar psiBar psiHat psiEdge)
    (i : Fin I) :
    let phiHat := discScalarMoment quad (fun m ↦ psiHat m i)
    let JBar := discCurrentMoment quad (fun m ↦ psiBar m i)
    let JEdgeR := discCurrentMoment quad (fun m ↦ psiEdge m i.succ)
    let JEdgeL := discCurrentMoment quad (fun m ↦ psiEdge m i.castSucc)
    ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat - phiHatPrev i) +
      3 * (JEdgeR + JEdgeL - 2 * JBar) +
      coeff.sigmaA i * mesh.cellWidth i * phiHat) -
      mesh.cellWidth i * coeff.sourceHat i =
      (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
        (discScalarMoment quad (fun m ↦ psiHatStar m i) - phiHatPrev i) := by
  have hlosm := (isDiscreteLOSMStep_of_isLDBEStep h).2.1 i
  dsimp only; linarith

/-- Empirical spectral-radius estimate
$\rho_\phi^s = \|\phi^{n,s} - \phi^{n,s-1}\|_\infty / \|\phi^{n,s-1} - \phi^{n,s-2}\|_\infty$
for the two-level SM iteration on `Fin I → ℝ`. -/
noncomputable def smSpectralRatio {I : ℕ} (phiCurr phiPrev phiPrev2 : Fin I → ℝ) : ℝ :=
  ‖phiCurr - phiPrev‖ / ‖phiPrev - phiPrev2‖
theorem smSpectralRatio_def {I : ℕ} (phiCurr phiPrev phiPrev2 : Fin I → ℝ) :
    smSpectralRatio phiCurr phiPrev phiPrev2 = ‖phiCurr - phiPrev‖ / ‖phiPrev - phiPrev2‖ := rfl
@[simp, grind =] theorem smSpectralRatio_apply {I : ℕ} (phiCurr phiPrev phiPrev2 : Fin I → ℝ) :
    smSpectralRatio phiCurr phiPrev phiPrev2 = ‖phiCurr - phiPrev‖ / ‖phiPrev - phiPrev2‖ := rfl

/-- Nonnegativity of `smSpectralRatio`. -/
theorem smSpectralRatio_nonneg {I : ℕ} (phiCurr phiPrev phiPrev2 : Fin I → ℝ) :
    0 ≤ smSpectralRatio phiCurr phiPrev phiPrev2 := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Two-level SM iteration stopping predicate with explicit contraction guard $0 < \rho < 1$:
$\|\phi^{n,s} - \phi^{n,s-1}\|_\infty < \varepsilon_\phi (1 / \rho - 1)$. -/
def IsSMStoppingReached {I : ℕ} (eps rho : ℝ) (phiCurr phiPrev : Fin I → ℝ) : Prop :=
  0 < rho ∧ rho < 1 ∧ ‖phiCurr - phiPrev‖ < eps * (1 / rho - 1)
theorem isSMStoppingReached_def {I : ℕ} (eps rho : ℝ) (phiCurr phiPrev : Fin I → ℝ) :
    IsSMStoppingReached eps rho phiCurr phiPrev =
      (0 < rho ∧ rho < 1 ∧ ‖phiCurr - phiPrev‖ < eps * (1 / rho - 1)) := rfl
@[simp, grind =] theorem isSMStoppingReached_iff {I : ℕ} (eps rho : ℝ)
    (phiCurr phiPrev : Fin I → ℝ) :
    IsSMStoppingReached eps rho phiCurr phiPrev ↔
      0 < rho ∧ rho < 1 ∧ ‖phiCurr - phiPrev‖ < eps * (1 / rho - 1) := Iff.rfl

/-- A posteriori contraction error bound explaining the $(1 / \rho - 1)$ factor in
`IsSMStoppingReached`: whenever the fixed-point error is bounded by
$\frac{\rho}{1 - \rho}\|\phi^{n,s} - \phi^{n,s-1}\|_\infty$ and `IsSMStoppingReached` holds, the
error $\|\phi^\star - \phi^{n,s}\|_\infty$ is strictly less than $\varepsilon_\phi$. -/
theorem norm_sub_lt_of_isSMStoppingReached {I : ℕ} {eps rho : ℝ}
    {phiStar phiCurr phiPrev : Fin I → ℝ}
    (hstop : IsSMStoppingReached eps rho phiCurr phiPrev)
    (hcontr : ‖phiStar - phiCurr‖ ≤ (rho / (1 - rho)) * ‖phiCurr - phiPrev‖) :
    ‖phiStar - phiCurr‖ < eps := by
  obtain ⟨hr0, hr1, hlt⟩ := hstop
  have h1mr : 0 < 1 - rho := sub_pos.mpr hr1
  calc ‖phiStar - phiCurr‖
      ≤ (rho / (1 - rho)) * ‖phiCurr - phiPrev‖ := hcontr
    _ < (rho / (1 - rho)) * (eps * (1 / rho - 1)) := mul_lt_mul_of_pos_left hlt (div_pos hr0 h1mr)
    _ = eps := by field_simp [hr0.ne', h1mr.ne']

/-! ### Non-positivity of outgoing LD-BE fluxes on an optically thick cell -/

/-- **Non-positivity of the reference LD-BE scheme**: on a unit 1-cell slab (`Δx_0 = 1`) with
`doubleS4Quadrature`, pure-absorber cross section $\sigma_t = 4$, $\sigma_s = 0$, $q = 0$, $v = 1$,
$\Delta t = 1$, zero initial state, and strictly positive left inflow $\psi_{\mathrm{in}}^+ = 1$,
the unique `IsLDBEStep` solution has strictly negative outgoing right-edge flux
`psiEdge m 1 = cornerRight (psiBar m 0) (psiHat m 0) < 0` for every positive ordinate
`0 < doubleS4Quadrature.ordinate m` (including `m = ⟨4, _⟩`). -/
theorem exists_isLDBEStep_neg_outgoing_flux :
    let mesh := uniformSlabMesh 1 (by omega) 1 zero_lt_one
    let coeff : CellStepCoeff 1 8 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 4, sigmaS := 0
      sourceBar := 0, sourceHat := 0, inflowLeft := fun _ ↦ 1, inflowRight := 0
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ by norm_num }
    ∃! sol : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsLDBEStep mesh doubleS4Quadrature coeff 0 0 sol.1 sol.2.1 sol.2.2 ∧
      (∀ m : Fin 8, 0 < doubleS4Quadrature.ordinate m →
        sol.2.2 m 1 < 0 ∧ cornerRight (sol.1 m 0) (sol.2.1 m 0) < 0) := by
  intro mesh coeff
  obtain ⟨⟨psiBar, psiHat, psiEdge⟩, hsol, huniq⟩ :=
    existsUnique_isLDBEStep mesh doubleS4Quadrature coeff 0 0
  have hneg_out : ∀ (b h : Fin 8 → Fin 1 → ℝ) (e : Fin 8 → Fin 2 → ℝ),
      IsLDBEStep mesh doubleS4Quadrature coeff 0 0 b h e →
      ∀ m : Fin 8, 0 < doubleS4Quadrature.ordinate m →
        e m 1 < 0 ∧ cornerRight (b m 0) (h m 0) < 0 := by
    intro b h e hs m hm
    set μ := doubleS4Quadrature.ordinate m
    have hμ_le : μ ≤ 1 := (doubleS4Quadrature.ordinate_mem_Icc m).2
    have hw : mesh.cellWidth 0 = 1 := by rw [uniformSlabMesh_cellWidth]; norm_num
    have he0 : e m 0 = 1 := (hs.2.2.2 m).1 hm
    have he1 : e m 1 = cornerRight (b m 0) (h m 0) := (hs.2.2.1 m 0).2 hm
    have hc0 := hs.1 m 0; have hc1 := hs.2.1 m 0; rw [hw] at hc0 hc1
    change (1 / (1 * 1)) * (b m 0 - 0) + μ * (e m 1 - e m 0) + 4 * 1 * b m 0 =
      (1 / 2) * (0 * discScalarMoment doubleS4Quadrature (fun m' ↦ b m' 0) + 0) at hc0
    change (1 / (1 * 1)) * (h m 0 - 0) + 3 * μ * (e m 1 + e m 0 - 2 * b m 0) + 4 * 1 * h m 0 =
      (1 / 2) * (0 * discScalarMoment doubleS4Quadrature (fun m' ↦ h m' 0) + 0) at hc1
    rw [he0, he1] at hc0 hc1
    have hdet_pos : 0 < ldCellDet 5 5 μ := ldCellDet_pos (by norm_num) (by norm_num) hm.ne'
    obtain ⟨hb_eq, hh_eq⟩ := (ldCellSolve_iff_of_pos hm hdet_pos.ne').mp
      ⟨show 5 * b m 0 + μ * (cornerRight (b m 0) (h m 0) - 1) = 0 by linarith,
       show 5 * h m 0 + 3 * μ * (cornerRight (b m 0) (h m 0) + 1 - 2 * b m 0) = 0 by linarith⟩
    have hcr_neg : cornerRight (b m 0) (h m 0) < 0 := by
      rw [show cornerRight (b m 0) (h m 0) = μ * (6 * μ - 10) / ldCellDet 5 5 μ by
        rw [cornerRight_apply, hb_eq, hh_eq, ldCellSolveBar_apply, ldCellSolveHat_apply,
          abs_of_pos hm]; field_simp [hdet_pos.ne']; ring]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm (by linarith)) hdet_pos
    exact ⟨he1 ▸ hcr_neg, hcr_neg⟩
  exact ⟨(psiBar, psiHat, psiEdge), ⟨hsol, hneg_out psiBar psiHat psiEdge hsol⟩,
    fun ⟨b', h', e'⟩ ⟨hs', _⟩ ↦ huniq (b', h', e') hs'⟩

end Papers.arxiv_2305_08983
