module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v1), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.BoundaryConditions
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.Killing
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Chern-Simons Formulation of Root-$T\overline{T}$ Deformed $\mathrm{AdS}_3$ Gravity

Section 4.2 of Ebert, Ferko, and Sun (`arXiv:2304.08723v1`), covering $\mathfrak{sl}(2, \mathbb{R})$
Ba\~nados connections, coordinate and covariant root-$T\overline{T}$ approaches, and Errata 3
and 4.

## Main declarations
- `Papers.arxiv_2304_08723.slGenLneg1`, `Papers.arxiv_2304_08723.slGenL0`,
  `Papers.arxiv_2304_08723.slGenL1`, `Papers.arxiv_2304_08723.lie_slGen_eq`:
  $\mathfrak{sl}(2, \mathbb{R})$ generators via `TauCeti.slFinTwoBasis`.
- `Papers.arxiv_2304_08723.banadosConn_flat`,
  `Papers.arxiv_2304_08723.banadosConnU_eq_radialGauge`,
  `Papers.arxiv_2304_08723.banados_csMetric_eq`: Ba\~nados flatness, radial gauge, and metric
  recovery.
- `Papers.arxiv_2304_08723.rootTTBdry_diag`, `Papers.arxiv_2304_08723.rootTT_cs_entropy`,
  `Papers.arxiv_2304_08723.rootTT_cs_boundary_variation`,
  `Papers.arxiv_2304_08723.rootTT_cs_boundary_action_eq_energy`: coordinate root-$T\overline{T}$
  diagonalization, entropy, first variation, and boundary energy matching.
- `Papers.arxiv_2304_08723.erratum_covariant_stress_factor_half`,
  `Papers.arxiv_2304_08723.covStress_flat`: Erratum 3 disproof and sharp repair.
- `Papers.arxiv_2304_08723.erratum_covariant_rootTT_bcs_sign`,
  `Papers.arxiv_2304_08723.erratum_covariant_rootTT_expectation_sign`,
  `Papers.arxiv_2304_08723.erratum_covariant_rootTT_bcs`,
  `Papers.arxiv_2304_08723.covRootTT_reproduces_metric_and_stress`,
  `Papers.arxiv_2304_08723.covRootTT_banados_matches_coord`: Erratum 4 disproofs, sharp repairs,
  and equivalence with the coordinate approach.

## Source correspondence
- `arxiv_v3.tex`: Section 4.2, equations (1584)--(1920).

## Formalization Notes
- Eq. (1891): $T^k_a e^a_j g_{ki}$ evaluates to $\frac{1}{2}$ of the claimed matrix; the sharp
  repair is $2\, T^k_a e^a_j g_{ki}$.
- Eq. (1879) and line 1918: missing factors of $4\pi G$ on $\mathcal{R}^{(0)}$ and flipped
  $+\sinh(\mu/2)$ signs; the sharp repairs use $-\sinh(\mu/2)$ and $4\pi G \mathcal{R}^{(0)}$
  applied to the traceless expectation $\widetilde{f}_i^a$.
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real LieAlgebra

noncomputable section

/-! ### 1. $\mathfrak{sl}(2, \mathbb{R})$ Generators via `TauCeti.slFinTwoBasis` -/

/-- Raising generator $L_{-1} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, eq. (1632). -/
def slGenLneg1 : SpecialLinear.sl (Fin 2) ℝ := TauCeti.slFinTwoBasis ℝ 0

/-- Cartan generator $L_0 = \frac{1}{2}\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$,
eq. (1635). -/
def slGenL0 : SpecialLinear.sl (Fin 2) ℝ := (1 / 2 : ℝ) • TauCeti.slFinTwoBasis ℝ 2

/-- Lowering generator $L_1 = \begin{pmatrix} 0 & 0 \\ -1 & 0 \end{pmatrix}$, eq. (1638). -/
def slGenL1 : SpecialLinear.sl (Fin 2) ℝ := -(TauCeti.slFinTwoBasis ℝ 1)

/-- Ordered triple of $\mathfrak{sl}(2, \mathbb{R})$ generators $(L_{-1}, L_0, L_1)$. -/
def slGen : Fin 3 → SpecialLinear.sl (Fin 2) ℝ := ![slGenLneg1, slGenL0, slGenL1]

theorem slGenLneg1_val : slGenLneg1.val = !![(0 : ℝ), 1; 0, 0] := by
  rw [slGenLneg1, TauCeti.slFinTwoBasis_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem slGenL0_val : slGenL0.val = !![(1 / 2 : ℝ), 0; 0, -(1 / 2 : ℝ)] := by
  rw [slGenL0, SetLike.val_smul, TauCeti.slFinTwoBasis_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem slGenL1_val : slGenL1.val = !![(0 : ℝ), 0; -1, 0] := by
  rw [slGenL1, NegMemClass.coe_neg, TauCeti.slFinTwoBasis_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem slGen_zero : slGen 0 = slGenLneg1 := by rfl
theorem slGen_one : slGen 1 = slGenL0 := by rfl
theorem slGen_two : slGen 2 = slGenL1 := by rfl

/-- Lie bracket $[L_{-1}, L_0] = -L_{-1}$, eq. (1648). -/
theorem lie_slGenLneg1_slGenL0 : ⁅slGenLneg1, slGenL0⁆ = (-1 : ℝ) • slGenLneg1 := by
  rw [slGenLneg1, slGenL0, lie_smul, ← lie_skew (TauCeti.slFinTwoBasis ℝ 0),
    TauCeti.lie_slFinTwoBasis_two_zero, smul_neg, smul_smul]; norm_num

/-- Lie bracket $[L_{-1}, L_1] = -2 L_0$, eq. (1648). -/
theorem lie_slGenLneg1_slGenL1 : ⁅slGenLneg1, slGenL1⁆ = (-2 : ℝ) • slGenL0 := by
  rw [slGenLneg1, slGenL1, slGenL0, lie_neg, TauCeti.lie_slFinTwoBasis_zero_one, smul_smul]
  norm_num

/-- Lie bracket $[L_0, L_1] = -L_1$, eq. (1648). -/
theorem lie_slGenL0_slGenL1 : ⁅slGenL0, slGenL1⁆ = (-1 : ℝ) • slGenL1 := by
  rw [slGenL0, slGenL1, smul_lie, lie_neg, TauCeti.lie_slFinTwoBasis_two_one, neg_neg, smul_smul]
  norm_num

/-- Unified commutation relations $[L_m, L_n] = (m - n) L_{m+n}$, eq. (1648). -/
theorem lie_slGen_eq (i j : Fin 3) :
    ⁅slGen i, slGen j⁆ =
      ![![0, (-1 : ℝ) • slGenLneg1, (-2 : ℝ) • slGenL0],
        ![(1 : ℝ) • slGenLneg1, 0, (-1 : ℝ) • slGenL1],
        ![(2 : ℝ) • slGenL0, (1 : ℝ) • slGenL1, 0]] i j := by
  have h10 : ⁅slGenL0, slGenLneg1⁆ = (1 : ℝ) • slGenLneg1 := by
    rw [← lie_skew, lie_slGenLneg1_slGenL0, neg_smul, neg_neg]
  have h20 : ⁅slGenL1, slGenLneg1⁆ = (2 : ℝ) • slGenL0 := by
    rw [← lie_skew, lie_slGenLneg1_slGenL1, neg_smul, neg_neg]
  have h21 : ⁅slGenL1, slGenL0⁆ = (1 : ℝ) • slGenL1 := by
    rw [← lie_skew, lie_slGenL0_slGenL1, neg_smul, neg_neg]
  fin_cases i <;> fin_cases j <;> simp [slGen_zero, slGen_one, slGen_two,
    lie_slGenLneg1_slGenL0, lie_slGenLneg1_slGenL1, lie_slGenL0_slGenL1, h10, h20, h21]

/-- Trace bilinear pairing $\mathrm{Tr}(L_m L_n)$ in the $(L_{-1}, L_0, L_1)$ ordering. -/
theorem slGen_trace_mul (i j : Fin 3) :
    ((slGen i).val * (slGen j).val).trace =
      ![![(0 : ℝ), 0, -1], ![0, 1 / 2, 0], ![-1, 0, 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp [slGen_zero, slGen_one, slGen_two,
    slGenLneg1_val, slGenL0_val, slGenL1_val, Matrix.trace_fin_two]; norm_num

/-- Cartan-Killing pairing on $(L_{-1}, L_0, L_1)$ equals $4\,\mathrm{Tr}(L_m L_n)$. -/
theorem killingForm_slGen (i j : Fin 3) :
    killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) (slGen i) (slGen j) =
      4 * ![![(0 : ℝ), 0, -1], ![0, 1 / 2, 0], ![-1, 0, 0]] i j := by
  rw [TauCeti.killingForm_slFinTwo_apply, slGen_trace_mul]

/-! ### 2. Ba\~nados Connections, Flatness, Radial Gauge, and Metric Recovery -/

/-- Radial component $A_\rho = -\frac{1}{2\rho} L_0$, eq. (1618). -/
def banadosConnRho (rho : ℝ) : SpecialLinear.sl (Fin 2) ℝ := -(1 / (2 * rho)) • slGenL0

/-- Null component $A_u = \frac{1}{\ell}(-\sqrt{\rho}\mathcal{L}_0 L_{-1} +
\frac{1}{\sqrt{\rho}} L_1)$, eq. (1618). -/
def banadosConnU (ell rho L0 : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / ell) • ((-Real.sqrt rho * L0) • slGenLneg1 + (1 / Real.sqrt rho) • slGenL1)

/-- Radial component $\bar{A}_\rho = \frac{1}{2\rho} L_0$, eq. (1622). -/
def banadosConnAbRho (rho : ℝ) : SpecialLinear.sl (Fin 2) ℝ := (1 / (2 * rho)) • slGenL0

/-- Null component $\bar{A}_v = \frac{1}{\ell}(\frac{1}{\sqrt{\rho}} L_{-1} -
\sqrt{\rho}\bar{\mathcal{L}}_0 L_1)$, eq. (1622). -/
def banadosConnAbV (ell rho Lb0 : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / ell) • ((1 / Real.sqrt rho) • slGenLneg1 - (Real.sqrt rho * Lb0) • slGenL1)

theorem banadosConnRho_val (rho : ℝ) :
    (banadosConnRho rho).val = !![-(1 / (4 * rho)), 0; 0, 1 / (4 * rho)] := by
  rw [banadosConnRho, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem banadosConnU_val (ell rho L0 : ℝ) :
    (banadosConnU ell rho L0).val =
      !![0, -(Real.sqrt rho * L0) / ell; -(1 / (ell * Real.sqrt rho)), 0] := by
  rw [banadosConnU, SetLike.val_smul, AddMemClass.coe_add, SetLike.val_smul, SetLike.val_smul,
    slGenLneg1_val, slGenL1_val]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem banadosConnAbRho_val (rho : ℝ) :
    (banadosConnAbRho rho).val = !![1 / (4 * rho), 0; 0, -(1 / (4 * rho))] := by
  rw [banadosConnAbRho, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem banadosConnAbV_val (ell rho Lb0 : ℝ) :
    (banadosConnAbV ell rho Lb0).val =
      !![0, 1 / (ell * Real.sqrt rho); (Real.sqrt rho * Lb0) / ell, 0] := by
  rw [banadosConnAbV, SetLike.val_smul, AddSubgroupClass.coe_sub, SetLike.val_smul,
    SetLike.val_smul, slGenLneg1_val, slGenL1_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem coe_lie_sl (x y : SpecialLinear.sl (Fin 2) ℝ) :
    (⁅x, y⁆ : SpecialLinear.sl (Fin 2) ℝ).val = x.val * y.val - y.val * x.val := by rfl

private theorem hasDerivAt_mat2_offdiag (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ → ℝ}
    {da db x : ℝ} (heq : ∀ᶠ r in nhds x, M r = !![0, a r; b r, 0])
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (i j : Fin 2) :
    HasDerivAt (fun r ↦ M r i j) (!![0, da; db, 0] i j) x := by
  fin_cases i <;> fin_cases j
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact ha.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact hb.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])

private theorem hasDerivAt_mat2_diag (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ → ℝ}
    {da db x : ℝ} (heq : ∀ᶠ r in nhds x, M r = !![a r, 0; 0, b r])
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (i j : Fin 2) :
    HasDerivAt (fun r ↦ M r i j) (!![da, 0; 0, db] i j) x := by
  fin_cases i <;> fin_cases j
  · exact ha.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact hb.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])

private theorem hasDerivAt_inv_sqrt_mul {rho c : ℝ} (hrho : 0 < rho) :
    HasDerivAt (fun r ↦ c / Real.sqrt r) (-c / (2 * rho * Real.sqrt rho)) rho := by
  have hs0 : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
  convert ((Real.hasDerivAt_sqrt hrho.ne').inv hs0).const_mul c using 1
  · ext r; exact div_eq_mul_inv c _
  · rw [Real.sq_sqrt hrho.le]; field_simp [hrho.ne', hs0]

private theorem hasDerivAt_sqrt_mul {rho c : ℝ} (hrho : 0 < rho) :
    HasDerivAt (fun r ↦ c * Real.sqrt r) (c / (2 * Real.sqrt rho)) rho := by
  convert (Real.hasDerivAt_sqrt hrho.ne').const_mul c using 1; ring

/-- Flatness of $A$, eq. (1605): $\partial_\rho A_u + [A_\rho, A_u] = 0$. -/
theorem banadosConn_flat {ell rho L0 : ℝ} (hrho : 0 < rho) (i j : Fin 2) :
    HasDerivAt (fun r ↦ (banadosConnU ell r L0).val i j)
      (-(⁅banadosConnRho rho, banadosConnU ell rho L0⁆).val i j) rho := by
  have hs0 : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
  have hcomm : -(⁅banadosConnRho rho, banadosConnU ell rho L0⁆).val =
      !![0, (-L0 / ell) / (2 * Real.sqrt rho); -(-1 / ell) / (2 * rho * Real.sqrt rho), 0] := by
    rw [coe_lie_sl, banadosConnRho_val, banadosConnU_val]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;>
      · field_simp [hrho.ne', hs0]; (try rw [Real.sq_sqrt hrho.le]); ring
  rw [← Matrix.neg_apply, hcomm]
  refine hasDerivAt_mat2_offdiag (fun r ↦ (banadosConnU ell r L0).val)
    (Filter.Eventually.of_forall fun r ↦ ?_)
    (hasDerivAt_sqrt_mul (c := -L0 / ell) hrho) (hasDerivAt_inv_sqrt_mul (c := -1 / ell) hrho) i j
  rw [banadosConnU_val]; ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Flatness of $\bar{A}$, eq. (1605): $\partial_\rho \bar{A}_v + [\bar{A}_\rho, \bar{A}_v] = 0$. -/
theorem banadosConn_flat_bar {ell rho Lb0 : ℝ} (hrho : 0 < rho) (i j : Fin 2) :
    HasDerivAt (fun r ↦ (banadosConnAbV ell r Lb0).val i j)
      (-(⁅banadosConnAbRho rho, banadosConnAbV ell rho Lb0⁆).val i j) rho := by
  have hs0 : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
  have hcomm : -(⁅banadosConnAbRho rho, banadosConnAbV ell rho Lb0⁆).val =
      !![0, -(1 / ell) / (2 * rho * Real.sqrt rho); (Lb0 / ell) / (2 * Real.sqrt rho), 0] := by
    rw [coe_lie_sl, banadosConnAbRho_val, banadosConnAbV_val]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;>
      · field_simp [hrho.ne', hs0]; (try rw [Real.sq_sqrt hrho.le]); ring
  rw [← Matrix.neg_apply, hcomm]
  refine hasDerivAt_mat2_offdiag (fun r ↦ (banadosConnAbV ell r Lb0).val)
    (Filter.Eventually.of_forall fun r ↦ ?_)
    (hasDerivAt_inv_sqrt_mul (c := 1 / ell) hrho) (hasDerivAt_sqrt_mul (c := Lb0 / ell) hrho) i j
  rw [banadosConnAbV_val]; ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Radial gauge element $b(\rho) = \mathrm{diag}(\rho^{-1/4}, \rho^{1/4})$, eq. (1668). -/
def banadosGaugeB (rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![rho ^ (-(1 / 4 : ℝ)), 0; 0, rho ^ (1 / 4 : ℝ)]

/-- Undeformed boundary connection $a_u = \frac{1}{\ell}(-\mathcal{L}_0 L_{-1} + L_1)$, eq. (1679).
-/
def banadosBdryU (ell L0 : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / ell) • ((-L0) • slGenLneg1 + slGenL1)

/-- Undeformed barred boundary connection $\bar{a}_v = \frac{1}{\ell}(L_{-1} -
\bar{\mathcal{L}}_0 L_1)$, eq. (1679). -/
def banadosBdryAbV (ell Lb0 : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / ell) • (slGenLneg1 - Lb0 • slGenL1)

theorem banadosGaugeB_det {rho : ℝ} (hrho : 0 < rho) : (banadosGaugeB rho).det = 1 := by
  rw [banadosGaugeB, Matrix.det_fin_two]; simp [← Real.rpow_add hrho]

theorem banadosGaugeB_inv {rho : ℝ} (hrho : 0 < rho) :
    (banadosGaugeB rho)⁻¹ = !![rho ^ (1 / 4 : ℝ), 0; 0, rho ^ (-(1 / 4 : ℝ))] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [banadosGaugeB, Matrix.mul_apply, Fin.sum_univ_two, ← Real.rpow_add hrho]

private theorem rpow_quarter_deriv {rho p : ℝ} (hrho : 0 < rho) :
    HasDerivAt (fun r ↦ rho ^ (-p) * r ^ p) (p / rho) rho := by
  convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl hrho.ne')).const_mul (rho ^ (-p)) using 1
  rw [show rho ^ (-p) * (p * rho ^ (p - 1)) = p * (rho ^ (-p) * rho ^ (p - 1)) by ring,
    ← Real.rpow_add hrho, show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]; ring

/-- Radial Maurer-Cartan identity $b(\rho)^{-1}\partial_\rho b(\rho) = A_\rho$, eq. (1668). -/
theorem banadosGaugeB_inv_mul_deriv {rho : ℝ} (hrho : 0 < rho) (i j : Fin 2) :
    HasDerivAt (fun r ↦ ((banadosGaugeB rho)⁻¹ * banadosGaugeB r) i j)
      ((banadosConnRho rho).val i j) rho := by
  rw [banadosConnRho_val]
  have hmat : !![-(1 / (4 * rho)), 0; 0, 1 / (4 * rho)] =
      !![-(1 / 4 : ℝ) / rho, 0; 0, (1 / 4 : ℝ) / rho] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  rw [hmat]; refine hasDerivAt_mat2_diag (fun r ↦ (banadosGaugeB rho)⁻¹ * banadosGaugeB r)
    (Filter.Eventually.of_forall fun r ↦ ?_)
    (rpow_quarter_deriv (p := -(1 / 4 : ℝ)) hrho) (rpow_quarter_deriv (p := (1 / 4 : ℝ)) hrho) i j
  rw [banadosGaugeB_inv hrho, banadosGaugeB]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Barred Maurer-Cartan identity $b(\rho)\partial_\rho(b(\rho)^{-1}) = \bar{A}_\rho$, eq. (1668).
-/
theorem banadosGaugeB_mul_deriv_inv {rho : ℝ} (hrho : 0 < rho) (i j : Fin 2) :
    HasDerivAt (fun r ↦ (banadosGaugeB rho * (banadosGaugeB r)⁻¹) i j)
      ((banadosConnAbRho rho).val i j) rho := by
  rw [banadosConnAbRho_val]
  have hmat : !![1 / (4 * rho), 0; 0, -(1 / (4 * rho))] =
      !![(1 / 4 : ℝ) / rho, 0; 0, -(1 / 4 : ℝ) / rho] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  rw [hmat]; refine hasDerivAt_mat2_diag (fun r ↦ banadosGaugeB rho * (banadosGaugeB r)⁻¹) ?_
    (rpow_quarter_deriv (p := (1 / 4 : ℝ)) hrho) (rpow_quarter_deriv (p := -(1 / 4 : ℝ)) hrho) i j
  filter_upwards [eventually_gt_nhds hrho] with r hr
  rw [banadosGaugeB, banadosGaugeB_inv hr]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem banadosBdryU_val (ell L0 : ℝ) :
    (banadosBdryU ell L0).val = !![0, -L0 / ell; -(1 / ell), 0] := by
  rw [banadosBdryU, SetLike.val_smul, AddMemClass.coe_add, SetLike.val_smul, slGenLneg1_val,
    slGenL1_val]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem banadosBdryAbV_val (ell Lb0 : ℝ) :
    (banadosBdryAbV ell Lb0).val = !![0, 1 / ell; Lb0 / ell, 0] := by
  rw [banadosBdryAbV, SetLike.val_smul, AddSubgroupClass.coe_sub, SetLike.val_smul, slGenLneg1_val,
    slGenL1_val]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private theorem diag_mul_offdiag_mul_diag (a b c d x y : ℝ) :
    !![a, 0; 0, b] * !![0, x; y, 0] * !![c, 0; 0, d] = !![0, a * x * d; b * y * c, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_offdiag_eq {a b c d : ℝ} (h1 : a = c) (h2 : b = d) :
    !![(0 : ℝ), a; b, 0] = !![(0 : ℝ), c; d, 0] := by subst h1 h2; rfl

/-- Radial gauge conjugation $A_u = b(\rho)^{-1} a_u b(\rho)$, eq. (1668). -/
theorem banadosConnU_eq_radialGauge {ell rho L0 : ℝ} (hrho : 0 < rho) :
    (banadosConnU ell rho L0).val =
      (banadosGaugeB rho)⁻¹ * (banadosBdryU ell L0).val * banadosGaugeB rho := by
  have h1 : rho ^ (1 / 4 : ℝ) * rho ^ (1 / 4 : ℝ) = Real.sqrt rho := by
    rw [← Real.rpow_add hrho, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h2 : rho ^ (-(1 / 4 : ℝ)) * rho ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt rho := by
    rw [← Real.rpow_add hrho, show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hrho.le, ← Real.sqrt_eq_rpow, one_div]
  rw [banadosConnU_val, banadosGaugeB_inv hrho, banadosBdryU_val, banadosGaugeB,
    diag_mul_offdiag_mul_diag]
  refine mat2_offdiag_eq ?_ ?_
  · rw [show rho ^ (1 / 4 : ℝ) * (-L0 / ell) * rho ^ (1 / 4 : ℝ) =
      (-L0 / ell) * (rho ^ (1 / 4 : ℝ) * rho ^ (1 / 4 : ℝ)) by ring, h1]; ring
  · rw [show rho ^ (-(1 / 4 : ℝ)) * -(1 / ell) * rho ^ (-(1 / 4 : ℝ)) =
      -(1 / ell) * (rho ^ (-(1 / 4 : ℝ)) * rho ^ (-(1 / 4 : ℝ))) by ring, h2]
    rw [one_div, mul_inv]; ring

/-- Barred radial gauge conjugation $\bar{A}_v = b(\rho)\bar{a}_v b(\rho)^{-1}$, eq. (1668). -/
theorem banadosConnAbV_eq_radialGauge {ell rho Lb0 : ℝ} (hrho : 0 < rho) :
    (banadosConnAbV ell rho Lb0).val =
      banadosGaugeB rho * (banadosBdryAbV ell Lb0).val * (banadosGaugeB rho)⁻¹ := by
  have h1 : rho ^ (1 / 4 : ℝ) * rho ^ (1 / 4 : ℝ) = Real.sqrt rho := by
    rw [← Real.rpow_add hrho, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h2 : rho ^ (-(1 / 4 : ℝ)) * rho ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt rho := by
    rw [← Real.rpow_add hrho, show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hrho.le, ← Real.sqrt_eq_rpow, one_div]
  rw [banadosConnAbV_val, banadosGaugeB_inv hrho, banadosBdryAbV_val, banadosGaugeB,
    diag_mul_offdiag_mul_diag]
  refine mat2_offdiag_eq ?_ ?_
  · rw [show rho ^ (-(1 / 4 : ℝ)) * (1 / ell) * rho ^ (-(1 / 4 : ℝ)) =
      (1 / ell) * (rho ^ (-(1 / 4 : ℝ)) * rho ^ (-(1 / 4 : ℝ))) by ring, h2]
    rw [one_div, mul_inv]; ring
  · rw [show rho ^ (1 / 4 : ℝ) * (Lb0 / ell) * rho ^ (1 / 4 : ℝ) =
      (Lb0 / ell) * (rho ^ (1 / 4 : ℝ) * rho ^ (1 / 4 : ℝ)) by ring, h1]; ring

/-- Bulk metric component $g_{\alpha\beta} = \frac{\ell^2}{2}\mathrm{Tr}((A_\alpha -
\bar{A}_\alpha)(A_\beta - \bar{A}_\beta))$, eq. (1610). -/
def csMetricComponent (ell : ℝ) (A B Ab Bb : SpecialLinear.sl (Fin 2) ℝ) : ℝ :=
  (ell ^ 2 / 2) * ((A.val - Ab.val) * (B.val - Bb.val)).trace

/-- Exact reproduction of the Ba\~nados metric eq. (1374) from eq. (1610). -/
theorem banados_csMetric_eq {ell rho L0 Lb0 : ℝ} (hrho : 0 < rho) (hell : ell ≠ 0)
    (a b : Fin 3) :
    let As : Fin 3 → SpecialLinear.sl (Fin 2) ℝ :=
      ![banadosConnRho rho, banadosConnU ell rho L0, 0]
    let Abs : Fin 3 → SpecialLinear.sl (Fin 2) ℝ :=
      ![banadosConnAbRho rho, 0, banadosConnAbV ell rho Lb0]
    csMetricComponent ell (As a) (As b) (Abs a) (Abs b) =
      ![![ell ^ 2 / (4 * rho ^ 2), 0, 0],
        ![0, L0, 1 / (2 * rho) + (rho * L0 * Lb0) / 2],
        ![0, 1 / (2 * rho) + (rho * L0 * Lb0) / 2, Lb0]] a b := by
  have hs0 : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
  have hsq : Real.sqrt rho ^ 2 = rho := Real.sq_sqrt hrho.le
  fin_cases a <;> fin_cases b <;>
    simp [csMetricComponent, banadosConnRho_val, banadosConnU_val, banadosConnAbRho_val,
      banadosConnAbV_val, Matrix.trace_fin_two] <;>
    · field_simp [hrho.ne', hell, hs0]
      try rw [show Real.sqrt rho ^ 4 = (Real.sqrt rho ^ 2) ^ 2 by ring, hsq]
      ring

/-- Undeformed chiral boundary conditions and boundary action density, eqs. (1686)--(1699). -/
theorem undeformed_chiral_bcs_and_action {ell rho L0 Lb0 G : ℝ}
    (hrho : 0 < rho) (hell : ell ≠ 0) (hG : G ≠ 0) :
    let At := banadosConnU ell rho L0 + 0; let Aphi := banadosConnU ell rho L0 - 0
    let Abt := (0 : SpecialLinear.sl (Fin 2) ℝ) + banadosConnAbV ell rho Lb0
    let Abphi := (0 : SpecialLinear.sl (Fin 2) ℝ) - banadosConnAbV ell rho Lb0
    At = Aphi ∧ Abt = -Abphi ∧
      (ell / (16 * Real.pi * G)) * ((Aphi.val * Aphi.val).trace + (Abphi.val * Abphi.val).trace) =
        (1 / (8 * Real.pi * G * ell)) * (L0 + Lb0) := by
  refine ⟨by simp, by simp, ?_⟩
  simp only [sub_zero, zero_sub, NegMemClass.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [banadosConnU_val, banadosConnAbV_val]; simp [Matrix.trace_fin_two]
  have hs0 : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
  field_simp [hell, hG, Real.pi_ne_zero, hs0]; ring

/-! ### 3. Section 4.2 Root-$T\overline{T}$ Coordinate Approach -/

/-- Deformed connection $A_U(\mu)$, eq. (1720). -/
def rootTTConnU (ell rho mu Lmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  Real.cosh (mu / 2) • banadosConnU ell rho Lmu

/-- Deformed connection $A_V(\mu)$, eq. (1720). -/
def rootTTConnV (ell rho mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-(Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2))) • banadosConnU ell rho Lmu

/-- Deformed connection $\bar{A}_U(\mu)$, eq. (1721). -/
def rootTTConnAbU (ell rho mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-(Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2))) • banadosConnAbV ell rho Lbmu

/-- Deformed connection $\bar{A}_V(\mu)$, eq. (1721). -/
def rootTTConnAbV (ell rho mu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  Real.cosh (mu / 2) • banadosConnAbV ell rho Lbmu

/-- Mixed $(U, V)$ boundary conditions for root-$T\overline{T}$, eq. (1728). -/
theorem rootTTConn_mixed_bcs {ell rho mu Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) :
    (Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2)) • rootTTConnU ell rho mu Lmu +
        Real.cosh (mu / 2) • rootTTConnV ell rho mu Lmu Lbmu = 0 ∧
      (Real.sqrt (Lbmu / Lmu) * Real.cosh (mu / 2)) • rootTTConnAbU ell rho mu Lmu Lbmu +
        Real.sinh (mu / 2) • rootTTConnAbV ell rho mu Lbmu = 0 := by
  have hprod : Real.sqrt (Lbmu / Lmu) * Real.sqrt (Lmu / Lbmu) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hLb.le hL.le),
      div_mul_div_cancel₀ hL.ne', div_self hLb.ne', Real.sqrt_one]
  refine ⟨?_, ?_⟩
  · simp [rootTTConnU, rootTTConnV, smul_smul, mul_comm]
  · simp only [rootTTConnAbU, rootTTConnAbV, smul_smul, ← add_smul]
    rw [show Real.sqrt (Lbmu / Lmu) * Real.cosh (mu / 2) *
          (-(Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2))) +
          Real.sinh (mu / 2) * Real.cosh (mu / 2) =
        -(Real.sqrt (Lbmu / Lmu) * Real.sqrt (Lmu / Lbmu)) *
          Real.cosh (mu / 2) * Real.sinh (mu / 2) + Real.sinh (mu / 2) * Real.cosh (mu / 2)
        by ring, hprod]; ring_nf; rw [zero_smul]

/-- Root-$T\overline{T}$ boundary connection $a_\phi(\mu)$, eq. (1749). -/
def rootTTBdryPhi (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (Real.cosh (mu / 2) - Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2)) • banadosBdryU ell Lmu

/-- Root-$T\overline{T}$ boundary connection $a_T(\mu)$, eq. (1749). -/
def rootTTBdryT (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (Real.cosh (mu / 2) + Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2)) • banadosBdryU ell Lmu

/-- Root-$T\overline{T}$ barred boundary connection $\bar{a}_\phi(\mu)$, eq. (1751). -/
def rootTTBdryAbPhi (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (Real.cosh (mu / 2) - Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2)) • banadosBdryAbV ell Lbmu

/-- Root-$T\overline{T}$ barred boundary connection $\bar{a}_T(\mu)$, eq. (1751). -/
def rootTTBdryAbT (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-(Real.cosh (mu / 2) + Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2))) • banadosBdryAbV ell Lbmu

/-- Mixed $(T, \phi)$ boundary conditions, eq. (1759). -/
theorem rootTTBdry_mixed_bcs {ell mu Lmu Lbmu : ℝ}
    (hc1 : Real.cosh (mu / 2) - Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2) ≠ 0)
    (hc2 : Real.cosh (mu / 2) - Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2) ≠ 0) :
    rootTTBdryT ell mu Lmu Lbmu =
        ((Real.cosh (mu / 2) + Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2)) /
          (Real.cosh (mu / 2) - Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2))) •
          rootTTBdryPhi ell mu Lmu Lbmu ∧
      rootTTBdryAbT ell mu Lmu Lbmu =
        (-((Real.cosh (mu / 2) + Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2)) /
          (Real.cosh (mu / 2) - Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2)))) •
          rootTTBdryAbPhi ell mu Lmu Lbmu :=
  ⟨by rw [rootTTBdryT, rootTTBdryPhi, smul_smul, div_mul_cancel₀ _ hc1],
   by rw [rootTTBdryAbT, rootTTBdryAbPhi, smul_smul, neg_mul, div_mul_cancel₀ _ hc2]⟩

/-- Diagonalized angular boundary connection $\lambda_\phi$, eq. (1777). -/
def rootTTLambdaPhi (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((2 / ell) * (Real.sqrt Lmu * Real.cosh (mu / 2) - Real.sqrt Lbmu * Real.sinh (mu / 2))) •
    slGenL0

/-- Diagonalized barred angular boundary connection $\bar{\lambda}_\phi$, eq. (1781). -/
def rootTTLambdaAbPhi (ell mu Lmu Lbmu : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((2 / ell) * (-Real.sqrt Lbmu * Real.cosh (mu / 2) + Real.sqrt Lmu * Real.sinh (mu / 2))) •
    slGenL0

theorem rootTTLambdaPhi_val (ell mu Lmu Lbmu : ℝ) :
    (rootTTLambdaPhi ell mu Lmu Lbmu).val =
      !![(Real.sqrt Lmu * Real.cosh (mu / 2) - Real.sqrt Lbmu * Real.sinh (mu / 2)) / ell, 0;
        0, -(Real.sqrt Lmu * Real.cosh (mu / 2) - Real.sqrt Lbmu * Real.sinh (mu / 2)) / ell] := by
  rw [rootTTLambdaPhi, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rootTTLambdaAbPhi_val (ell mu Lmu Lbmu : ℝ) :
    (rootTTLambdaAbPhi ell mu Lmu Lbmu).val =
      !![(-Real.sqrt Lbmu * Real.cosh (mu / 2) + Real.sqrt Lmu * Real.sinh (mu / 2)) / ell, 0;
        0, -(-Real.sqrt Lbmu * Real.cosh (mu / 2) + Real.sqrt Lmu * Real.sinh (mu / 2)) / ell] := by
  rw [rootTTLambdaAbPhi, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem rootTTBdryPhi_val (ell mu Lmu Lbmu : ℝ) :
    (rootTTBdryPhi ell mu Lmu Lbmu).val =
      !![0, (-Lmu * (Real.cosh (mu / 2) - Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2))) / ell;
         -(Real.cosh (mu / 2) - Real.sqrt (Lbmu / Lmu) * Real.sinh (mu / 2)) / ell, 0] := by
  rw [rootTTBdryPhi, SetLike.val_smul, banadosBdryU_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem rootTTBdryAbPhi_val (ell mu Lmu Lbmu : ℝ) :
    (rootTTBdryAbPhi ell mu Lmu Lbmu).val =
      !![0, (Real.cosh (mu / 2) - Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2)) / ell;
         (Lbmu * (Real.cosh (mu / 2) - Real.sqrt (Lmu / Lbmu) * Real.sinh (mu / 2))) / ell, 0] := by
  rw [rootTTBdryAbPhi, SetLike.val_smul, banadosBdryAbV_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem offdiag_mul_mat2 (a b p11 p12 p21 p22 : ℝ) :
    !![0, a; b, 0] * !![p11, p12; p21, p22] = !![a * p21, a * p22; b * p11, b * p12] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_mul_diag2 (p11 p12 p21 p22 d1 d2 : ℝ) :
    !![p11, p12; p21, p22] * !![d1, 0; 0, d2] = !![p11 * d1, p12 * d2; p21 * d1, p22 * d2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_ext {a b c d a' b' c' d' : ℝ}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by subst h1 h2 h3 h4; rfl

/-- Explicit $\mathrm{SL}(2, \mathbb{R})$ diagonalization of $a_\phi(\mu)$ and
$\bar{a}_\phi(\mu)$, eqs. (1777)--(1784). -/
theorem rootTTBdry_diag {ell mu Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) :
    let s := Real.sqrt Lmu; let sb := Real.sqrt Lbmu
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, s; -(1 / (2 * s)), 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (2 * sb), 1; -(1 / 2), sb]
    P.det = 1 ∧ Q.det = 1 ∧
      P⁻¹ * (rootTTBdryPhi ell mu Lmu Lbmu).val * P = (rootTTLambdaPhi ell mu Lmu Lbmu).val ∧
      Q⁻¹ * (rootTTBdryAbPhi ell mu Lmu Lbmu).val * Q =
        (rootTTLambdaAbPhi ell mu Lmu Lbmu).val := by
  intro s sb P Q
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsb0 : sb ≠ 0 := (Real.sqrt_pos.mpr hLb).ne'
  have hPdet : P.det = 1 := by rw [Matrix.det_fin_two]; simp [P]; field_simp [hs0]; norm_num
  have hQdet : Q.det = 1 := by rw [Matrix.det_fin_two]; simp [Q]; field_simp [hsb0]; norm_num
  have hPmul : (rootTTBdryPhi ell mu Lmu Lbmu).val * P =
      P * (rootTTLambdaPhi ell mu Lmu Lbmu).val := by
    rw [rootTTBdryPhi_val, rootTTLambdaPhi_val, Real.sqrt_div hLb.le]
    dsimp [P, s]; rw [offdiag_mul_mat2, mat2_mul_diag2]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> field_simp [hs0] <;> rw [Real.sq_sqrt hL.le]
  have hQmul : (rootTTBdryAbPhi ell mu Lmu Lbmu).val * Q =
      Q * (rootTTLambdaAbPhi ell mu Lmu Lbmu).val := by
    rw [rootTTBdryAbPhi_val, rootTTLambdaAbPhi_val, Real.sqrt_div hL.le]
    dsimp [Q, sb]; rw [offdiag_mul_mat2, mat2_mul_diag2]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> field_simp [hsb0] <;>
      first | (rw [Real.sq_sqrt hLb.le]; ring) | ring
  refine ⟨hPdet, hQdet, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hPmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (by rw [hPdet]; exact isUnit_one), Matrix.one_mul]
  · rw [Matrix.mul_assoc, hQmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Q (by rw [hQdet]; exact isUnit_one), Matrix.one_mul]

/-- Chern-Simons Bekenstein-Hawking entropy formula, eqs. (1766) and (1791). -/
theorem rootTT_cs_entropy (C ell mu Lmu Lbmu : ℝ) :
    C * (((rootTTLambdaPhi ell mu Lmu Lbmu).val -
        (rootTTLambdaAbPhi ell mu Lmu Lbmu).val) * slGenL0.val).trace =
      (C / ell) * Real.exp (-mu / 2) * (Real.sqrt Lmu + Real.sqrt Lbmu) := by
  rw [rootTTLambdaPhi_val, rootTTLambdaAbPhi_val, slGenL0_val, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
  rw [show Real.exp (-mu / 2) = Real.cosh (mu / 2) - Real.sinh (mu / 2) by
    rw [neg_div, ← Real.cosh_sub_sinh]]; ring

private theorem hasDerivAt_sqrt_ratio {F G : ℝ → ℝ} {dF dG t : ℝ} (hF : 0 < F t) (hG : 0 < G t)
    (hdF : HasDerivAt F dF t) (hdG : HasDerivAt G dG t) :
    HasDerivAt (fun r ↦ Real.sqrt (F r / G r))
      ((dF / (2 * Real.sqrt (F t)) * Real.sqrt (G t) -
        Real.sqrt (F t) * (dG / (2 * Real.sqrt (G t)))) / Real.sqrt (G t) ^ 2) t := by
  have h1 : HasDerivAt (fun r ↦ Real.sqrt (F r)) (dF / (2 * Real.sqrt (F t))) t :=
    ((Real.hasDerivAt_sqrt hF.ne').comp t hdF).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r ↦ Real.sqrt (G r)) (dG / (2 * Real.sqrt (G t))) t :=
    ((Real.hasDerivAt_sqrt hG.ne').comp t hdG).congr_deriv (by ring)
  refine (h1.div h2 (Real.sqrt_pos.mpr hG).ne').congr_of_eventuallyEq ?_
  filter_upwards [hdF.continuousAt.eventually (eventually_gt_nhds hF)] with r hr
  exact Real.sqrt_div hr.le _

/-- First variation of $a_\phi(\mu)$ and $\bar{a}_\phi(\mu)$ and recovery of
$\delta S_{\mathrm{bdry}} = \frac{1}{8\pi G \ell}(\delta\mathcal{L}_\mu +
\delta\bar{\mathcal{L}}_\mu)$, eqs. (1799)--(1817). -/
theorem rootTT_cs_boundary_variation {ell mu G t dL dLb : ℝ} {Lpath Lbpath : ℝ → ℝ}
    (hell : ell ≠ 0) (hG : G ≠ 0) (hL : 0 < Lpath t) (hLb : 0 < Lbpath t)
    (hdL : HasDerivAt Lpath dL t) (hdLb : HasDerivAt Lbpath dLb t)
    (hc1 : Real.cosh (mu / 2) - Real.sqrt (Lbpath t / Lpath t) * Real.sinh (mu / 2) ≠ 0)
    (hc2 : Real.cosh (mu / 2) - Real.sqrt (Lpath t / Lbpath t) * Real.sinh (mu / 2) ≠ 0) :
    ∃ daPhi dabPhi : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j : Fin 2, HasDerivAt (fun s ↦ (rootTTBdryPhi ell mu (Lpath s) (Lbpath s)).val i j)
          (daPhi i j) t) ∧
      (∀ i j : Fin 2, HasDerivAt (fun s ↦ (rootTTBdryAbPhi ell mu (Lpath s) (Lbpath s)).val i j)
          (dabPhi i j) t) ∧
      (ell / (8 * Real.pi * G)) *
          (((Real.cosh (mu / 2) + Real.sqrt (Lbpath t / Lpath t) * Real.sinh (mu / 2)) /
              (Real.cosh (mu / 2) - Real.sqrt (Lbpath t / Lpath t) * Real.sinh (mu / 2))) *
            ((rootTTBdryPhi ell mu (Lpath t) (Lbpath t)).val * daPhi).trace +
          ((Real.cosh (mu / 2) + Real.sqrt (Lpath t / Lbpath t) * Real.sinh (mu / 2)) /
              (Real.cosh (mu / 2) - Real.sqrt (Lpath t / Lbpath t) * Real.sinh (mu / 2))) *
            ((rootTTBdryAbPhi ell mu (Lpath t) (Lbpath t)).val * dabPhi).trace) =
        (1 / (8 * Real.pi * G * ell)) * (dL + dLb) := by
  let s := Real.sqrt (Lpath t); let sb := Real.sqrt (Lbpath t)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsb0 : sb ≠ 0 := (Real.sqrt_pos.mpr hLb).ne'
  have hs2 : s * s = Lpath t := Real.mul_self_sqrt hL.le
  have hsb2 : sb * sb = Lbpath t := Real.mul_self_sqrt hLb.le
  let c := Real.cosh (mu / 2); let sh := Real.sinh (mu / 2)
  let dc1 := ((dLb / (2 * sb) * s - sb * (dL / (2 * s))) / s ^ 2) * sh
  let dc2 := ((dL / (2 * s) * sb - s * (dLb / (2 * sb))) / sb ^ 2) * sh
  let daPhi : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (-dL * (c - (sb / s) * sh) + Lpath t * dc1) / ell; dc1 / ell, 0]
  let dabPhi : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, -(dc2 / ell); (dLb * (c - (s / sb) * sh) - Lbpath t * dc2) / ell, 0]
  refine ⟨daPhi, dabPhi, ?_, ?_, ?_⟩
  · intro i j
    have hf := (hasDerivAt_const t c).sub ((hasDerivAt_sqrt_ratio hLb hL hdLb hdL).mul_const sh)
    have ha1 : HasDerivAt (fun r ↦ (-Lpath r * (c - Real.sqrt (Lbpath r / Lpath r) * sh)) / ell)
        (daPhi 0 1) t := by
      convert (hdL.neg.mul hf).div_const ell using 1
      dsimp [daPhi, c, sh, dc1, s, sb]; rw [Real.sqrt_div hLb.le]; ring
    have hb1 : HasDerivAt (fun r ↦ -(c - Real.sqrt (Lbpath r / Lpath r) * sh) / ell)
        (daPhi 1 0) t := by
      convert hf.neg.div_const ell using 1; dsimp [daPhi, dc1]; ring
    refine hasDerivAt_mat2_offdiag (fun r ↦ (rootTTBdryPhi ell mu (Lpath r) (Lbpath r)).val)
      (Filter.Eventually.of_forall fun r ↦ ?_) ha1 hb1 i j
    rw [rootTTBdryPhi_val]
  · intro i j
    have hf := (hasDerivAt_const t c).sub ((hasDerivAt_sqrt_ratio hL hLb hdL hdLb).mul_const sh)
    have ha2 : HasDerivAt (fun r ↦ (c - Real.sqrt (Lpath r / Lbpath r) * sh) / ell)
        (dabPhi 0 1) t := by
      convert hf.div_const ell using 1; dsimp [dabPhi, dc2]; ring
    have hb2 : HasDerivAt (fun r ↦ (Lbpath r * (c - Real.sqrt (Lpath r / Lbpath r) * sh)) / ell)
        (dabPhi 1 0) t := by
      convert (hdLb.mul hf).div_const ell using 1
      dsimp [dabPhi, c, sh, dc2, s, sb]; rw [Real.sqrt_div hL.le]; ring
    refine hasDerivAt_mat2_offdiag (fun r ↦ (rootTTBdryAbPhi ell mu (Lpath r) (Lbpath r)).val)
      (Filter.Eventually.of_forall fun r ↦ ?_) ha2 hb2 i j
    rw [rootTTBdryAbPhi_val]
  · rw [Real.sqrt_div hLb.le] at hc1; rw [Real.sqrt_div hL.le] at hc2
    rw [rootTTBdryPhi_val, rootTTBdryAbPhi_val, Real.sqrt_div hLb.le, Real.sqrt_div hL.le]
    simp only [daPhi, dabPhi, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add]
    have hc1' : c * s - sb * sh ≠ 0 :=
      fun h0 ↦ hc1 (by dsimp [c, s, sb, sh] at h0; field_simp [hs0]; linarith)
    have hc2' : c * sb - s * sh ≠ 0 :=
      fun h0 ↦ hc2 (by dsimp [c, s, sb, sh] at h0; field_simp [hsb0]; linarith)
    have hcomb : ((c + sb / s * sh) / (c - sb / s * sh)) *
          ((-Lpath t * (c - sb / s * sh) / ell) * (dc1 / ell) +
            -(c - sb / s * sh) / ell * ((-dL * (c - sb / s * sh) + Lpath t * dc1) / ell)) +
        ((c + s / sb * sh) / (c - s / sb * sh)) *
          ((c - s / sb * sh) / ell * ((dLb * (c - s / sb * sh) - Lbpath t * dc2) / ell) +
            (Lbpath t * (c - s / sb * sh) / ell) * -(dc2 / ell)) = (dL + dLb) / ell ^ 2 := by
      rw [← hs2, ← hsb2]; dsimp [dc1, dc2]; field_simp [hell, hs0, hsb0, hc1', hc2']; ring_nf
      rw [show c ^ 2 = sh ^ 2 + 1 by
        dsimp [c, sh]; linear_combination Real.cosh_sq_sub_sinh_sq (mu / 2)]
      ring
    change (ell / (8 * Real.pi * G)) * _ = _; rw [hcomb]; field_simp [hell, hG, Real.pi_ne_zero]

/-- Integrated boundary action eq. (1824) matches root-$T\overline{T}$ energy eq. (1487). -/
theorem rootTT_cs_boundary_action_eq_energy {R ell G mu Lmu Lbmu : ℝ} (hell : ell ≠ 0)
    (hG : G ≠ 0) (hL : 0 < Lmu) (hLb : 0 < Lbmu) :
    R * ((ell / (16 * Real.pi * G)) *
        (((rootTTBdryT ell mu Lmu Lbmu).val * (rootTTBdryPhi ell mu Lmu Lbmu).val).trace -
          ((rootTTBdryAbT ell mu Lmu Lbmu).val * (rootTTBdryAbPhi ell mu Lmu Lbmu).val).trace)) =
      R / (8 * Real.pi * G * ell) * (Lmu + Lbmu) := by
  have h1 : ((banadosBdryU ell Lmu).val * (banadosBdryU ell Lmu).val).trace =
      2 * Lmu / ell ^ 2 := by
    rw [banadosBdryU_val, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
  have h2 : ((banadosBdryAbV ell Lbmu).val * (banadosBdryAbV ell Lbmu).val).trace =
      2 * Lbmu / ell ^ 2 := by
    rw [banadosBdryAbV_val, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
  rw [rootTTBdryT, rootTTBdryPhi, rootTTBdryAbT, rootTTBdryAbPhi,
    SetLike.val_smul, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    h1, h2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  let c := Real.cosh (mu / 2); let sh := Real.sinh (mu / 2)
  let s1 := Real.sqrt (Lbmu / Lmu); let s2 := Real.sqrt (Lmu / Lbmu)
  have hs1 : s1 ^ 2 = Lbmu / Lmu := Real.sq_sqrt (div_nonneg hLb.le hL.le)
  have hs2 : s2 ^ 2 = Lmu / Lbmu := Real.sq_sqrt (div_nonneg hL.le hLb.le)
  have hcs : c ^ 2 = sh ^ 2 + 1 := by
    dsimp [c, sh]; linear_combination Real.cosh_sq_sub_sinh_sq (mu / 2)
  have hdiff : (c + s1 * sh) * ((c - s1 * sh) * (2 * Lmu / ell ^ 2)) -
      -(c + s2 * sh) * ((c - s2 * sh) * (2 * Lbmu / ell ^ 2)) = 2 * (Lmu + Lbmu) / ell ^ 2 := by
    field_simp [hell]; ring_nf; rw [hs1, hs2, hcs]; field_simp [hL.ne', hLb.ne']; ring
  change R * ((ell / (16 * Real.pi * G)) * _) = _
  rw [hdiff]; field_simp [hell, hG, Real.pi_ne_zero]; ring

/-! ### 4. Section 4.2 Covariant Approach + Errata 3 & 4 -/

/-- Flat $2$-dimensional tangent metric $\eta_{ab}$ in lightcone $(+, -)$ conventions (L1859). -/
def eta2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

/-- Flat Levi-Civita symbol $\epsilon_{ab}$, eq. (1856). -/
def epsFlat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Curved Levi-Civita symbol $\epsilon^{ij} = \frac{1}{2e}\epsilon$, eq. (1856). -/
def epsCurved (e : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * e.det)) • !![0, 1; -1, 0]

/-- Covariant unbarred connection $a_i = 2 e_i^+ L_1 - f_i^- L_{-1} + \omega_i L_0$, eq. (1837).
-/
def covConn (e f : Matrix (Fin 2) (Fin 2) ℝ) (omega : Fin 2 → ℝ) (i : Fin 2) :
    SpecialLinear.sl (Fin 2) ℝ :=
  (2 * e i 0) • slGenL1 - (f i 1) • slGenLneg1 + (omega i) • slGenL0

/-- Covariant barred connection $\bar{a}_i = f_i^+ L_1 - 2 e_i^- L_{-1} + \omega_i L_0$,
eq. (1838). -/
def covConnAb (e f : Matrix (Fin 2) (Fin 2) ℝ) (omega : Fin 2 → ℝ) (i : Fin 2) :
    SpecialLinear.sl (Fin 2) ℝ :=
  (f i 0) • slGenL1 - (2 * e i 1) • slGenLneg1 + (omega i) • slGenL0

/-- Covariant boundary metric $\gamma_{ij} = 2 e_i^a \eta_{ab} e_j^b$, eq. (1844). -/
def covMetric (e : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (e * eta2 * eᵀ)

theorem covMetric_def (e : Matrix (Fin 2) (Fin 2) ℝ) :
    covMetric e = (2 : ℝ) • (e * eta2 * eᵀ) := by rfl

theorem covMetric_isSymm (e : Matrix (Fin 2) (Fin 2) ℝ) : (covMetric e).IsSymm := by
  rw [covMetric_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    show eta2ᵀ = eta2 by ext i j; fin_cases i <;> fin_cases j <;> simp [eta2], Matrix.mul_assoc]

/-- Determinant $\det(\gamma_{ij}) = -4 e^2$, eq. (1853). -/
theorem covMetric_det (e : Matrix (Fin 2) (Fin 2) ℝ) : (covMetric e).det = -4 * e.det ^ 2 := by
  rw [covMetric_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, show eta2.det = -1 by rw [Matrix.det_fin_two]; norm_num [eta2]]; ring

theorem covMetric_isLorentzian {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    IsLorentzianMatrix2 (covMetric e) := by
  refine (isLorentzianMatrix2_def _).mpr ⟨covMetric_isSymm e, ?_⟩
  rw [covMetric_det]; nlinarith [sq_pos_of_ne_zero he]

private theorem eta2_sq : eta2 * eta2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem covMetric_inv_eq {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    (covMetric e)⁻¹ = (1 / 2 : ℝ) • ((eᵀ)⁻¹ * eta2 * e⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have huet : IsUnit eᵀ.det := by rw [Matrix.det_transpose]; exact he.isUnit
  rw [covMetric_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  calc e * eta2 * eᵀ * ((eᵀ)⁻¹ * eta2 * e⁻¹)
      = e * eta2 * (eᵀ * (eᵀ)⁻¹) * eta2 * e⁻¹ := by simp only [Matrix.mul_assoc]
    _ = e * (eta2 * eta2) * e⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ huet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [eta2_sq, Matrix.mul_one, Matrix.mul_nonsing_inv _ he.isUnit]

private theorem eta2_bilinear_sym {e ft M Tt : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ}
    (h1 : e * eta2 * eᵀ = (1 / 2 : ℝ) • M) (h2 : e * eta2 * ftᵀ = -(α / 2) • Tt)
    (h3 : ft * eta2 * eᵀ = -(α / 2) • Tt) (h4 : ft * eta2 * ftᵀ = (β / 2) • M) (a b c d : ℝ) :
    (a • e + b • ft) * eta2 * (c • e + d • ft)ᵀ =
      ((a * c + b * d * β) / 2) • M - ((a * d + b * c) * α / 2) • Tt := by
  have hbil : (a • e + b • ft) * eta2 * (c • e + d • ft)ᵀ =
      (a * c) • (e * eta2 * eᵀ) + (a * d) • (e * eta2 * ftᵀ) +
        (b * c) • (ft * eta2 * eᵀ) + (b * d) • (ft * eta2 * ftᵀ) := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hbil, h1, h2, h3, h4]
  ext i j; simp [smul_eq_mul]; ring

/-- Inverse metric identity $g^{ij} = -\epsilon^{ik}\epsilon^{jl} g_{kl}$ (eq. (1859)). -/
theorem covMetric_inv_eq_eps {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    (covMetric e)⁻¹ = -(epsCurved e * covMetric e * (epsCurved e)ᵀ) := by
  apply Matrix.inv_eq_right_inv; have hdet := Matrix.det_fin_two e
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [covMetric, epsCurved, eta2, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul] <;>
    · norm_num; field_simp [he]; rw [hdet]; ring

/-- Flat Levi-Civita pullback $\epsilon^{ab} = 2\epsilon^{ij} e_i^a e_j^b$ (eq. (1859)). -/
theorem epsFlat_eq_two_mul_epsCurved {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    (2 : ℝ) • (eᵀ * epsCurved e * e) = epsFlat := by
  have hdet := Matrix.det_fin_two e
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [epsCurved, epsFlat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] <;>
    · norm_num; field_simp [he]; rw [hdet]; ring

/-- Mixed-index stress tensor $T^i_a = \frac{1}{4\pi G}\epsilon_{ab}\epsilon^{ij} f_j^b$,
eq. (1864). -/
def covStressMixed (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * Real.pi * G)) • (epsCurved e * f * epsFlatᵀ)

/-- Paper's un-repaired eq. (1891): $T_{ij}^{\mathrm{paper}} = T^k_a e^a_j g_{ki}$. -/
def covStressPaper (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  covMetric e * covStressMixed f e G * eᵀ

/-- Sharp repair of eq. (1891): $T_{ij} = 2 T^k_a e^a_j g_{ki}$. -/
def covStress (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (covMetric e * covStressMixed f e G * eᵀ)

/-- Flat-background vielbein eq. (1885). -/
def flatVielbein : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![0, 1; 1, 0]

/-- Flat-background dual expectation matrix eq. (1885). -/
def flatExpectation (G Tzz Tzzb Tzbzb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((4 * Real.pi * G) / Real.sqrt 2) • !![Tzz, -Tzzb; -Tzzb, Tzbzb]

theorem flatVielbein_det : flatVielbein.det = -(1 / 2 : ℝ) := by
  rw [flatVielbein, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem covMetric_flatVielbein : covMetric flatVielbein = !![(0 : ℝ), -1; -1, 0] := by
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [covMetric, flatVielbein, eta2]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul] <;>
    · field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]; norm_num

private theorem covStress_flat_eval {G Tzz Tzzb Tzbzb : ℝ} (hG : G ≠ 0) :
    covStress (flatExpectation G Tzz Tzzb Tzbzb) flatVielbein G = !![Tzz, Tzzb; Tzzb, Tzbzb] := by
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  rw [covStress, covStressMixed, covMetric_flatVielbein, epsCurved, flatVielbein_det,
    flatExpectation, flatVielbein, epsFlat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue] <;>
    · field_simp [hG, Real.pi_ne_zero, hsq]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- **Erratum 3 (eq. (1891))**: Under eqs. (1844), (1856), (1864), and (1885),
$T_{ij} = T^k_a e^a_j g_{ki}$ evaluates to $\frac{1}{2}$ of the claimed matrix. -/
theorem erratum_covariant_stress_factor_half {G Tzz Tzzb Tzbzb : ℝ} (hG : G ≠ 0)
    (hne : Tzz ≠ 0 ∨ Tzzb ≠ 0 ∨ Tzbzb ≠ 0) :
    covStressPaper (flatExpectation G Tzz Tzzb Tzbzb) flatVielbein G =
        (1 / 2 : ℝ) • !![Tzz, Tzzb; Tzzb, Tzbzb] ∧
      covStressPaper (flatExpectation G Tzz Tzzb Tzbzb) flatVielbein G ≠
        !![Tzz, Tzzb; Tzzb, Tzbzb] := by
  have hval : covStressPaper (flatExpectation G Tzz Tzzb Tzbzb) flatVielbein G =
      (1 / 2 : ℝ) • !![Tzz, Tzzb; Tzzb, Tzbzb] := by
    rw [← covStress_flat_eval (Tzz := Tzz) (Tzzb := Tzzb) (Tzbzb := Tzbzb) hG, covStress,
      covStressPaper, smul_smul]; norm_num
  refine ⟨hval, fun heq ↦ ?_⟩; rw [hval] at heq
  rcases hne with h | h | h
  · have := congrFun (congrFun heq 0) 0; simp at this; apply h; linarith
  · have := congrFun (congrFun heq 0) 1; simp at this; apply h; linarith
  · have := congrFun (congrFun heq 1) 1; simp at this; apply h; linarith

/-- Sharp repair of eq. (1891) on eq. (1885), reproducing eqs. (1894) and (1897). -/
theorem covStress_flat {G Tzz Tzzb Tzbzb : ℝ} (hG : G ≠ 0) :
    let e := flatVielbein; let T := covStress (flatExpectation G Tzz Tzzb Tzbzb) e G
    T = !![Tzz, Tzzb; Tzzb, Tzbzb] ∧
      stressTrace (covMetric e) T = -2 * Tzzb ∧
      stressSqTrace (covMetric e) T = 2 * (Tzz * Tzbzb + Tzzb ^ 2) := by
  have hT := covStress_flat_eval (Tzz := Tzz) (Tzzb := Tzzb) (Tzbzb := Tzbzb) hG
  have hginv : (covMetric flatVielbein)⁻¹ = !![(0 : ℝ), -1; -1, 0] := by
    rw [covMetric_flatVielbein]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hT, ?_, ?_⟩
  · rw [hT, stressTrace_def, hginv]; simp [Matrix.trace_fin_two]; ring
  · rw [hT, stressSqTrace_def, hginv]; simp [Matrix.trace_fin_two]; ring

private theorem covStress_eq_decomp {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) :
    covStress f e G = -(1 / (2 * Real.pi * G)) • (e * eta2 * fᵀ) +
      (2 * (eᵀ * covStressMixed f e G).trace) • covMetric e := by
  have hdet := Matrix.det_fin_two e
  rw [covStress, covStressMixed, covMetric, epsCurved, epsFlat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eta2, smul_eq_mul] <;>
    · norm_num; field_simp [he, hG, Real.pi_ne_zero]; rw [hdet]; ring

private theorem covStress_trace_inv {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ} (he : e.det ≠ 0) :
    2 * (eᵀ * covStressMixed f e G).trace = (1 / (4 * Real.pi * G)) * (f * e⁻¹).trace := by
  rw [covStressMixed, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, show eᵀ * epsCurved e = (1 / 2 : ℝ) • (epsFlat * e⁻¹) by
      rw [← epsFlat_eq_two_mul_epsCurved he, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv e he.isUnit, Matrix.mul_one, smul_smul]; norm_num,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc epsFlat, Matrix.trace_mul_cycle,
    show epsFlatᵀ * epsFlat = 1 by
      ext a b; fin_cases a <;> fin_cases b <;> simp [epsFlat, Matrix.mul_apply, Fin.sum_univ_two],
    Matrix.one_mul, Matrix.trace_mul_comm]; ring

/-- Trace pairing identity $\mathrm{tr}(\gamma^{-1} T) = 2\,\mathrm{tr}(e^\top T_{\mathrm{mix}})$
(L1909). -/
theorem covStress_trace_eq {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) :
    stressTrace (covMetric e) (covStress f e G) = 2 * (eᵀ * covStressMixed f e G).trace := by
  have hinv_eta : ((eᵀ)⁻¹ * eta2 * e⁻¹) * (e * eta2 * fᵀ) = (f * e⁻¹)ᵀ := by
    calc ((eᵀ)⁻¹ * eta2 * e⁻¹) * (e * eta2 * fᵀ)
        = (eᵀ)⁻¹ * (eta2 * (e⁻¹ * e) * eta2) * fᵀ := by simp only [Matrix.mul_assoc]
      _ = (f * e⁻¹)ᵀ := by
          rw [Matrix.nonsing_inv_mul e he.isUnit, Matrix.mul_one, eta2_sq, Matrix.mul_one,
            Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  rw [covStress_eq_decomp he hG, stressTrace_def, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, Matrix.nonsing_inv_mul _ (covMetric_isLorentzian he).isUnit, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, covMetric_inv_eq he, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, hinv_eta, Matrix.trace_transpose, covStress_trace_inv he]; ring

/-- Key identity: for invertible $e$, $\widehat{T}(f, e) = -\frac{1}{2\pi G} e\eta f^\top$. -/
theorem traceReversed_covStress_eq {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) :
    traceReversed (covMetric e) (covStress f e G) =
      -(1 / (2 * Real.pi * G)) • (e * eta2 * fᵀ) := by
  rw [traceReversed_def, covStress_trace_eq he hG, covStress_eq_decomp he hG, add_sub_cancel_right]

/-- Calibration identity: $f = 4\pi G\, e$ yields $T_{ij} = \gamma_{ij}$. -/
theorem covStress_self_eq_covMetric {e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) :
    covStress ((4 * Real.pi * G) • e) e G = covMetric e := by
  have hmix : 2 * (eᵀ * covStressMixed ((4 * Real.pi * G) • e) e G).trace = 2 := by
    rw [covStress_trace_inv he, Matrix.smul_mul, Matrix.mul_nonsing_inv e he.isUnit,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hG, Real.pi_ne_zero]
  rw [covStress_eq_decomp he hG, hmix, Matrix.transpose_smul, Matrix.mul_smul, smul_smul,
    show -(1 / (2 * Real.pi * G)) * (4 * Real.pi * G) = -2 by
      field_simp [hG, Real.pi_ne_zero]; ring,
    neg_smul, ← covMetric_def, neg_add_eq_sub, two_smul, add_sub_cancel_left]

private theorem covStress_symm_mul_comm {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) (hsymm : (covStress f e G).IsSymm) :
    f * eta2 * eᵀ = e * eta2 * fᵀ := by
  have ht : (-(1 / (2 * Real.pi * G)) • (e * eta2 * fᵀ))ᵀ =
      -(1 / (2 * Real.pi * G)) • (e * eta2 * fᵀ) := by
    rw [← traceReversed_covStress_eq he hG]; exact traceReversed_isSymm (covMetric_isSymm e) hsymm
  have heta : eta2ᵀ = eta2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [eta2]
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    heta, ← Matrix.mul_assoc] at ht
  have hc : (-(2 * Real.pi * G)) * -(1 / (2 * Real.pi * G)) = 1 := by
    field_simp [hG, Real.pi_ne_zero]
  simpa only [smul_smul, hc, one_smul] using congrArg (fun m ↦ (-(2 * Real.pi * G)) • m) ht

private theorem covTraceRev_sq_eq {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) (hsymm : (covStress f e G).IsSymm) :
    traceReversed (covMetric e) (covStress f e G) * (covMetric e)⁻¹ *
        traceReversed (covMetric e) (covStress f e G) =
      (2 / (4 * Real.pi * G) ^ 2) • (f * eta2 * fᵀ) := by
  have hfe := covStress_symm_mul_comm he hG hsymm
  have huet : IsUnit eᵀ.det := by rw [Matrix.det_transpose]; exact he.isUnit
  have hprod : ((f * eta2 * eᵀ) * ((eᵀ)⁻¹ * eta2 * e⁻¹)) * (e * eta2 * fᵀ) = f * eta2 * fᵀ := by
    calc ((f * eta2 * eᵀ) * ((eᵀ)⁻¹ * eta2 * e⁻¹)) * (e * eta2 * fᵀ)
        = (f * eta2) * (eᵀ * (eᵀ)⁻¹) * (eta2 * (e⁻¹ * e) * eta2) * fᵀ := by
            simp only [Matrix.mul_assoc]
      _ = f * eta2 * fᵀ := by
          rw [Matrix.mul_nonsing_inv _ huet, Matrix.nonsing_inv_mul _ he.isUnit,
            Matrix.mul_one, Matrix.mul_one, eta2_sq, Matrix.mul_one]
  rw [traceReversed_covStress_eq he hG, covMetric_inv_eq he]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  nth_rw 1 [← hfe]; rw [hprod]; congr 1; field_simp [hG, Real.pi_ne_zero]; ring

/-- Covariant $T\overline{T}$-deformed vielbein eq. (1873). -/
def covTTDeformedVielbein (e f : Matrix (Fin 2) (Fin 2) ℝ) (G lam : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  e + (lam / (4 * Real.pi * G)) • f

/-- Eq. (1873) reproduces `ttDeformedMetric` eq. (720) identically. -/
theorem covTTDeformedVielbein_metric {e f : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) (hsymm : (covStress f e G).IsSymm) (lam : ℝ) :
    covMetric (covTTDeformedVielbein e f G lam) =
      ttDeformedMetric (covMetric e) (covStress f e G) lam := by
  have h1 : e * eta2 * eᵀ = (1 / 2 : ℝ) • covMetric e := by
    rw [covMetric_def, smul_smul]; norm_num
  have h2 : e * eta2 * fᵀ = -(2 * Real.pi * G) • traceReversed (covMetric e) (covStress f e G) := by
    rw [traceReversed_covStress_eq he hG, smul_smul]
    rw [show -(2 * Real.pi * G) * -(1 / (2 * Real.pi * G)) = 1 by
      field_simp [hG, Real.pi_ne_zero], one_smul]
  have h3 : f * eta2 * eᵀ = -(2 * Real.pi * G) • traceReversed (covMetric e) (covStress f e G) := by
    rw [covStress_symm_mul_comm he hG hsymm, h2]
  have h4 := covTraceRev_sq_eq he hG hsymm
  have h4' : f * eta2 * fᵀ = ((4 * Real.pi * G) ^ 2 / 2) •
      (traceReversed (covMetric e) (covStress f e G) * (covMetric e)⁻¹ *
        traceReversed (covMetric e) (covStress f e G)) := by
    rw [h4, smul_smul, show ((4 * Real.pi * G) ^ 2 / 2) * (2 / (4 * Real.pi * G) ^ 2) = 1 by
      field_simp [hG, Real.pi_ne_zero], one_smul]
  have hbil : (covTTDeformedVielbein e f G lam) * eta2 * (covTTDeformedVielbein e f G lam)ᵀ =
      (e * eta2 * eᵀ) + (lam / (4 * Real.pi * G)) • (e * eta2 * fᵀ) +
        (lam / (4 * Real.pi * G)) • (f * eta2 * eᵀ) +
        ((lam / (4 * Real.pi * G)) ^ 2) • (f * eta2 * fᵀ) := by
    rw [covTTDeformedVielbein]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [covMetric_def, hbil, h1, h2, h3, h4', ttDeformedMetric_def]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hG, Real.pi_ne_zero]; ring

/-- Covariant root-$T\overline{T}$ operator $\mathcal{R}^{(0)} =
\frac{1}{4\pi G}\sqrt{-f_i^a f_j^b\epsilon_{ab}\epsilon^{ij}}$, eq. (1903). -/
def covRootTT (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) : ℝ :=
  (1 / (4 * Real.pi * G)) * Real.sqrt (-(fᵀ * (epsCurved e * f * epsFlatᵀ)).trace)

/-- Traceless part $\widetilde{f}_i^a = f_i^a - 4\pi G\, e_i^a (e_j^b T^j_b)$, eq. (1909). -/
def covTracelessExpectation (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  f - (4 * Real.pi * G * (eᵀ * covStressMixed f e G).trace) • e

private theorem covStress_add_smul (f g e : Matrix (Fin 2) (Fin 2) ℝ) (G c : ℝ) :
    covStress (f + c • g) e G = covStress f e G + c • covStress g e G := by
  rw [covStress, covStress, covStress, covStressMixed, covStressMixed, covStressMixed]
  ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring

/-- Compatibility of $\widetilde{f}_i^a$ (eq. (1909)) with metric tracelessness. -/
theorem covTracelessExpectation_stress {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : G ≠ 0) :
    covStress (covTracelessExpectation f e G) e G =
      tracelessPart (covMetric e) (covStress f e G) := by
  rw [covTracelessExpectation, sub_eq_add_neg, ← neg_smul,
    show (-(4 * Real.pi * G * (eᵀ * covStressMixed f e G).trace)) • e =
      (-(eᵀ * covStressMixed f e G).trace) • ((4 * Real.pi * G) • e) by rw [smul_smul]; ring_nf,
    covStress_add_smul, covStress_self_eq_covMetric he hG, tracelessPart_def,
    covStress_trace_eq he hG]
  ext i j; simp [smul_eq_mul]; ring

private theorem covRootTT_eq_sqrt_neg_det_div (f e : Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ) :
    covRootTT f e G = (1 / (4 * Real.pi * G)) * Real.sqrt (-f.det / e.det) := by
  have htr : -(fᵀ * (epsCurved e * f * epsFlatᵀ)).trace = -f.det / e.det := by
    rw [epsCurved, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      one_div, mul_inv, epsFlat, Matrix.det_fin_two f, Matrix.det_fin_two e]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      smul_eq_mul, Fin.isValue]; ring
  rw [covRootTT, htr]

/-- Equivalence of eq. (1903) and `rootTTOperator` for conformal (traceless) stress tensors. -/
theorem covRootTT_eq_rootTTOperator_of_traceless {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : 0 < G) (htr : stressTrace (covMetric e) (covStress f e G) = 0) :
    covRootTT f e G = rootTTOperator (covMetric e) (covStress f e G) := by
  have hg := (covMetric_isLorentzian he).isUnit
  have hdetT : (covStress f e G).det = -(4 * e.det / (4 * Real.pi * G) ^ 2) * f.det := by
    rw [covStress, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      covMetric_det, Matrix.det_transpose, covStressMixed, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_mul, epsCurved, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_transpose,
      show (!![(0 : ℝ), 1; -1, 0]).det = 1 by rw [Matrix.det_fin_two]; norm_num,
      show epsFlat.det = 1 by rw [epsFlat, Matrix.det_fin_two]; norm_num]
    field_simp [he, hG.ne', Real.pi_ne_zero]
  have hTt : tracelessPart (covMetric e) (covStress f e G) = covStress f e G := by
    rw [tracelessPart_def, htr]; simp
  rw [rootTTOperator_def, rootTTOpSq_eq_neg_det_div_det hg, hTt, hdetT, covMetric_det,
    covRootTT_eq_sqrt_neg_det_div,
    show -(-(4 * e.det / (4 * Real.pi * G) ^ 2) * f.det) / (-4 * e.det ^ 2) =
        (1 / (4 * Real.pi * G)) ^ 2 * (-f.det / e.det) by
      field_simp [he, hG.ne', Real.pi_ne_zero],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Equivalence of eq. (1915) and `rootTTOperator` for general (non-conformal) stress tensors. -/
theorem covRootTT_traceless_eq_rootTTOperator {f e : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : 0 < G) :
    covRootTT (covTracelessExpectation f e G) e G =
      rootTTOperator (covMetric e) (covStress f e G) := by
  have hg := (covMetric_isLorentzian he).isUnit
  have htr : stressTrace (covMetric e) (covStress (covTracelessExpectation f e G) e G) = 0 := by
    rw [covTracelessExpectation_stress he hG.ne', tracelessPart_trace hg]
  rw [covRootTT_eq_rootTTOperator_of_traceless he hG htr,
    covTracelessExpectation_stress he hG.ne', rootTTOperator_def, rootTTOpSq_eq_traceless hg,
    rootTTOperator_def, rootTTOpSq_eq_traceless hg,
    show tracelessPart (covMetric e) (tracelessPart (covMetric e) (covStress f e G)) =
        tracelessPart (covMetric e) (covStress f e G) by
      rw [tracelessPart_def, tracelessPart_trace hg]; simp]

/-- Paper's un-repaired eq. (1879): deformed vielbein with $+\sinh(\mu/2)$ and no $4\pi G$. -/
def covRootTTVielbeinPaper (e f : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh (mu / 2) • e + (Real.sinh (mu / 2) / covRootTT f e G) • f

/-- Paper's un-repaired eq. (1879): deformed expectation with $+\sinh(\mu/2)$ and no $4\pi G$. -/
def covRootTTExpectationPaper (e f : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh (mu / 2) • f + (Real.sinh (mu / 2) * covRootTT f e G) • e

/-- Sharp repair of eq. (1879) & L1918: $e_i^a(\mu) = \cosh\frac{\mu}{2}\, e_i^a -
\frac{\sinh(\mu/2)}{4\pi G \mathcal{R}^{(0)}} \widetilde{f}_i^a$. -/
def covRootTTVielbein (e f : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let ft := covTracelessExpectation f e G
  Real.cosh (mu / 2) • e - (Real.sinh (mu / 2) / (4 * Real.pi * G * covRootTT ft e G)) • ft

/-- Sharp repair of eq. (1879): $\widetilde{f}_i^a(\mu) = \cosh\frac{\mu}{2}\, \widetilde{f}_i^a
- \sinh\frac{\mu}{2}(4\pi G\mathcal{R}^{(0)}) e_i^a$. -/
def covRootTTTracelessExpectation (e f : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let ft := covTracelessExpectation f e G
  Real.cosh (mu / 2) • ft - (Real.sinh (mu / 2) * (4 * Real.pi * G * covRootTT ft e G)) • e

/-- Sharp repair of eq. (1879) & L1918 for general seeds:
$f_i^a(\mu) = \widetilde{f}_i^a(\mu) + 4\pi G (e_j^b T^j_b) e_i^a(\mu)$. -/
def covRootTTExpectation (e f : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  covRootTTTracelessExpectation e f G mu +
    (4 * Real.pi * G * (eᵀ * covStressMixed f e G).trace) • covRootTTVielbein e f G mu

/-- Exact determinant invariance $\det e(\mu) = \det e(0)$ of `covRootTTVielbein`. -/
theorem covRootTTVielbein_det {e f : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : 0 < G) (hR : 0 < rootTTOpSq (covMetric e) (covStress f e G))
    (mu : ℝ) : (covRootTTVielbein e f G mu).det = e.det := by
  let ft := covTracelessExpectation f e G; let R := covRootTT ft e G; let k := 4 * Real.pi * G * R
  have hRpos : 0 < R := by
    rw [show R = rootTTOperator (covMetric e) (covStress f e G) from
      covRootTT_traceless_eq_rootTTOperator he hG]; exact rootTTOperator_pos hR
  have hk0 : k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG.ne') hRpos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / k) • (e⁻¹ * ft)
  have hfe0 : (e⁻¹ * ft).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    have h0 : stressTrace (covMetric e) (covStress ft e G) = 0 := by
      rw [covTracelessExpectation_stress he hG.ne',
        tracelessPart_trace (covMetric_isLorentzian he).isUnit]
    rw [covStress_trace_eq he hG.ne', covStress_trace_inv he] at h0
    rcases mul_eq_zero.mp h0 with hpi | htr; · exfalso; revert hpi; positivity
    · exact htr
  have hk2 : k ^ 2 = -ft.det / e.det := by
    have hsq : Real.sqrt (-ft.det / e.det) = k := by
      dsimp [k, R]; rw [covRootTT_eq_sqrt_neg_det_div]; field_simp [hG.ne', Real.pi_ne_zero]
    rw [← hsq, Real.sq_sqrt]; by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsq; exact hk0 hsq.symm
  have hMdet : M.det = -1 := by
    rw [show M = (1 / k) • (e⁻¹ * ft) by rfl, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, show ft.det = -(k ^ 2 * e.det) by
        rw [hk2]; field_simp [he]]
    field_simp [he, hk0]
  have hfac : covRootTTVielbein e f G mu =
      e * (Real.cosh (mu / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sinh (mu / 2) • M) := by
    rw [covRootTTVielbein, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      show e * M = (1 / k) • ft by
        simp [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv e he.isUnit],
      smul_smul, div_eq_mul_inv, one_div]; rfl
  have hunit : (Real.cosh (mu / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Real.sinh (mu / 2) • M).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      one_ne_zero, ↓reduceIte, zero_ne_one, smul_eq_mul, mul_one, mul_zero, zero_sub]
    have htr : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using show M.trace = 0 by simp [M, Matrix.trace_smul, hfe0]
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by simpa [Matrix.det_fin_two] using hMdet
    linear_combination Real.cosh_sq_sub_sinh_sq (mu / 2) -
      Real.cosh (mu / 2) * Real.sinh (mu / 2) * htr + Real.sinh (mu / 2) ^ 2 * hdet
  rw [hfac, Matrix.det_mul, hunit, mul_one]

/-- Sharp repair theorem: `covRootTTVielbein` and `covRootTTExpectation` reproduce both
$\gamma^{(\mu)}_{ij}$ and $T^{(\mu)}_{ij}$ identically for arbitrary seeds. -/
theorem covRootTT_reproduces_metric_and_stress {e f : Matrix (Fin 2) (Fin 2) ℝ} {G : ℝ}
    (he : e.det ≠ 0) (hG : 0 < G) (hsymm : (covStress f e G).IsSymm)
    (hR : 0 < rootTTOpSq (covMetric e) (covStress f e G)) (mu : ℝ) :
    covMetric (covRootTTVielbein e f G mu) =
        rootTTDeformedMetric (covMetric e) (covStress f e G) mu ∧
      covStress (covRootTTTracelessExpectation e f G mu) (covRootTTVielbein e f G mu) G =
        rootTTDeformedTraceless (covMetric e) (covStress f e G) mu ∧
      covStress (covRootTTExpectation e f G mu) (covRootTTVielbein e f G mu) G =
        rootTTDeformedStress (covMetric e) (covStress f e G) mu := by
  let g := covMetric e; let T := covStress f e G
  let Tt := tracelessPart g T; let ft := covTracelessExpectation f e G
  let R := covRootTT ft e G; let k := 4 * Real.pi * G * R
  have hg := (covMetric_isLorentzian he).isUnit
  have hR_eq : R = rootTTOperator g T := covRootTT_traceless_eq_rootTTOperator he hG
  have hRpos : 0 < R := by rw [hR_eq]; exact rootTTOperator_pos hR
  have hk0 : k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG.ne') hRpos.ne'
  have hft_stress : covStress ft e G = Tt := covTracelessExpectation_stress he hG.ne'
  have hft_symm : (covStress ft e G).IsSymm := by
    rw [hft_stress]; exact tracelessPart_isSymm (covMetric_isSymm e) hsymm
  have hft_tr : traceReversed g (covStress ft e G) = Tt := by
    rw [traceReversed_def, hft_stress, tracelessPart_trace hg]; simp
  have h1 : e * eta2 * eᵀ = (1 / 2 : ℝ) • g := by
    rw [show g = covMetric e by rfl, covMetric_def, smul_smul]; norm_num
  have h2 : e * eta2 * ftᵀ = -((4 * Real.pi * G) / 2) • Tt := by
    have := traceReversed_covStress_eq (f := ft) he hG.ne'; rw [hft_tr] at this
    rw [this, smul_smul, show -((4 * Real.pi * G) / 2) * -(1 / (2 * Real.pi * G)) = 1 by
      field_simp [hG.ne', Real.pi_ne_zero]; ring, one_smul]
  have h3 : ft * eta2 * eᵀ = -((4 * Real.pi * G) / 2) • Tt := by
    rw [covStress_symm_mul_comm he hG.ne' hft_symm, h2]
  have h4 : ft * eta2 * ftᵀ = (k ^ 2 / 2) • g := by
    have hsq := covTraceRev_sq_eq (f := ft) he hG.ne' hft_symm
    rw [hft_tr, traceless_sq_eq_rootTTOpSq_smul hg, ← rootTTOperator_sq hR, ← hR_eq] at hsq
    have hft4 := congrArg (fun m ↦ ((4 * Real.pi * G) ^ 2 / 2) • m) hsq.symm
    have hc4 : ((4 * Real.pi * G) ^ 2 / 2) * (2 / (4 * Real.pi * G) ^ 2) = 1 := by
      field_simp [hG.ne', Real.pi_ne_zero]
    rw [smul_smul, hc4, one_smul, smul_smul] at hft4
    rw [hft4]; congr 1; dsimp [k]; ring
  have hc2s2 : Real.cosh (mu / 2) ^ 2 + Real.sinh (mu / 2) ^ 2 = Real.cosh mu := by
    rw [show mu = mu / 2 + mu / 2 by ring, Real.cosh_add]; ring
  have h2cs : 2 * Real.cosh (mu / 2) * Real.sinh (mu / 2) = Real.sinh mu := by
    rw [show mu = mu / 2 + mu / 2 by ring, Real.sinh_add]; ring
  have heMu_eq : covRootTTVielbein e f G mu =
      Real.cosh (mu / 2) • e + (-(Real.sinh (mu / 2) / k)) • ft := by
    rw [covRootTTVielbein, sub_eq_add_neg, neg_smul]
  have hgMu : covMetric (covRootTTVielbein e f G mu) = rootTTDeformedMetric g T mu := by
    rw [covMetric_def, heMu_eq, eta2_bilinear_sym h1 h2 h3 h4, rootTTDeformedMetric_def, ← hR_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hc2s2, ← h2cs]; dsimp [k]; field_simp [hG.ne', Real.pi_ne_zero, hRpos.ne']; ring
  have heMu_det : (covRootTTVielbein e f G mu).det ≠ 0 := by
    rw [covRootTTVielbein_det he hG hR mu]; exact he
  have hTR_ftMu : traceReversed (covMetric (covRootTTVielbein e f G mu))
      (covStress (covRootTTTracelessExpectation e f G mu) (covRootTTVielbein e f G mu) G) =
      rootTTDeformedTraceless g T mu := by
    rw [traceReversed_covStress_eq heMu_det hG.ne', heMu_eq,
      show covRootTTTracelessExpectation e f G mu =
        (-(Real.sinh (mu / 2) * k)) • e + Real.cosh (mu / 2) • ft by
        rw [covRootTTTracelessExpectation, sub_eq_add_neg, neg_smul, add_comm],
      eta2_bilinear_sym h1 h2 h3 h4, rootTTDeformedTraceless_def, ← hR_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hc2s2, ← h2cs]; dsimp [k]; field_simp [hG.ne', Real.pi_ne_zero, hRpos.ne']; ring
  have hT_ftMu : covStress (covRootTTTracelessExpectation e f G mu)
      (covRootTTVielbein e f G mu) G = rootTTDeformedTraceless g T mu := by
    have hgMu_u : IsUnit (covMetric (covRootTTVielbein e f G mu)).det :=
      (covMetric_isLorentzian heMu_det).isUnit
    rw [stress_eq_traceReversed_sub_trace
        (T := covStress (covRootTTTracelessExpectation e f G mu)
          (covRootTTVielbein e f G mu) G) hgMu_u,
      hTR_ftMu, hgMu, rootTTDeformedTraceless_trace hg hR mu, zero_smul, sub_zero]
  have hT_fMu : covStress (covRootTTExpectation e f G mu) (covRootTTVielbein e f G mu) G =
      rootTTDeformedStress g T mu := by
    rw [covRootTTExpectation,
      show (4 * Real.pi * G * (eᵀ * covStressMixed f e G).trace) • covRootTTVielbein e f G mu =
        (eᵀ * covStressMixed f e G).trace • ((4 * Real.pi * G) • covRootTTVielbein e f G mu) by
        rw [smul_smul]; ring_nf,
      covStress_add_smul, covStress_self_eq_covMetric heMu_det hG.ne',
      hT_ftMu, hgMu, rootTTDeformedStress_def, covStress_trace_eq he hG.ne']; ring_nf
  exact ⟨hgMu, hT_ftMu, hT_fMu⟩

private theorem flatSeed_props {G Tzz Tzbzb : ℝ} (hG : 0 < G) :
    let e := flatVielbein; let f := flatExpectation G Tzz 0 Tzbzb
    e.det ≠ 0 ∧ (covStress f e G).IsSymm ∧ stressTrace (covMetric e) (covStress f e G) = 0 ∧
      rootTTOpSq (covMetric e) (covStress f e G) = Tzz * Tzbzb ∧
      covTracelessExpectation f e G = f ∧ covRootTT f e G = Real.sqrt (Tzz * Tzbzb) := by
  intro e f
  have hedet : e.det ≠ 0 := by simp [e, flatVielbein_det]
  have hf := covStress_flat (Tzz := Tzz) (Tzzb := 0) (Tzbzb := Tzbzb) hG.ne'
  have hsymm : (covStress f e G).IsSymm := by
    rw [hf.1, Matrix.IsSymm]; ext a b; fin_cases a <;> fin_cases b <;> simp
  have htr0 : stressTrace (covMetric e) (covStress f e G) = 0 := by simpa [e, f] using hf.2.1
  have hR_op : rootTTOpSq (covMetric e) (covStress f e G) = Tzz * Tzbzb := by
    rw [rootTTOpSq_eq_traceless (covMetric_isLorentzian hedet).isUnit, tracelessPart_def, htr0,
      mul_zero, zero_smul, sub_zero]; linarith [hf.2.2]
  have hft : covTracelessExpectation f e G = f := by
    have h0 := htr0; rw [covStress_trace_eq hedet hG.ne'] at h0
    simp [covTracelessExpectation, show (eᵀ * covStressMixed f e G).trace = 0 by linarith]
  have hRcov : covRootTT f e G = Real.sqrt (Tzz * Tzbzb) := by
    rw [covRootTT_eq_rootTTOperator_of_traceless hedet hG htr0, rootTTOperator_def, hR_op]
  exact ⟨hedet, hsymm, htr0, hR_op, hft, hRcov⟩

/-- **Erratum 4 (sign part, eq. (1879))**: Even when $4\pi G = 1$ on a conformal Lorentzian seed,
eq. (1879)'s $+\sinh(\mu/2)$ yields $\gamma^{(-\mu)}$ instead of $\gamma^{(\mu)}$. -/
theorem erratum_covariant_rootTT_bcs_sign {G Tzz Tzbzb mu : ℝ} (hG : 4 * Real.pi * G = 1)
    (hTzz : 0 < Tzz) (hTzbzb : 0 < Tzbzb) (hmu : mu ≠ 0) :
    let e := flatVielbein; let f := flatExpectation G Tzz 0 Tzbzb
    covMetric (covRootTTVielbeinPaper e f G mu) =
        rootTTDeformedMetric (covMetric e) (covStress f e G) (-mu) ∧
      covMetric (covRootTTVielbeinPaper e f G mu) ≠
        rootTTDeformedMetric (covMetric e) (covStress f e G) mu := by
  intro e f
  have hGpos : 0 < G := by nlinarith [Real.pi_pos]
  obtain ⟨hedet, hsymm, htr0, hR_op, hft, _⟩ := flatSeed_props hGpos
  have hRpos : 0 < rootTTOpSq (covMetric e) (covStress f e G) := by rw [hR_op]; positivity
  have hpap : covRootTTVielbeinPaper e f G mu = covRootTTVielbein e f G (-mu) := by
    rw [covRootTTVielbeinPaper, covRootTTVielbein, hft, hG, neg_div, Real.cosh_neg, Real.sinh_neg]
    ext i j; simp; ring
  have heq := (covRootTT_reproduces_metric_and_stress hedet hGpos hsymm hRpos (-mu)).1
  rw [← hpap] at heq; refine ⟨heq, fun hne ↦ ?_⟩; rw [heq] at hne
  have hf1 := (covStress_flat (Tzz := Tzz) (Tzzb := 0) (Tzbzb := Tzbzb) hGpos.ne').1
  dsimp [e, f] at hne htr0
  simp only [rootTTDeformedMetric_def, tracelessPart_def, htr0,
    mul_zero, zero_smul, sub_zero] at hne
  simp only [covMetric_flatVielbein, hf1, Real.sinh_neg, neg_div] at hne
  have h00 := congrFun (congrFun hne 0) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    smul_eq_mul, mul_zero, zero_add] at h00
  have hRp : 0 < rootTTOperator (covMetric e) (covStress f e G) := rootTTOperator_pos hRpos
  have hRpe : rootTTOperator !![(0 : ℝ), -1; -1, 0] !![Tzz, 0; 0, Tzbzb] =
      rootTTOperator (covMetric e) (covStress f e G) := by
    dsimp [e, f]; rw [covMetric_flatVielbein, hf1]
  rw [hRpe] at h00
  have hsh0 : Real.sinh mu ≠ 0 := mt Real.sinh_eq_zero.mp hmu
  have hzero : Real.sinh mu / rootTTOperator (covMetric e) (covStress f e G) * Tzz = 0 := by
    linarith [h00]
  rcases mul_eq_zero.mp hzero with hdiv | hT0
  · rcases div_eq_zero_iff.mp hdiv with hs | hr; · exact hsh0 hs
    · exact hRp.ne' hr
  · exact hTzz.ne' hT0

/-- **Erratum 4 (sign part for $f_i^a(\mu)$, eq. (1879))**: Even when $4\pi G = 1$ on a conformal
Lorentzian seed, eq. (1879)'s $+\sinh(\mu/2)$ yields $\widetilde{T}^{(-\mu)}$ instead of
$\widetilde{T}^{(\mu)}$. -/
theorem erratum_covariant_rootTT_expectation_sign {G Tzz Tzbzb mu : ℝ} (hG : 4 * Real.pi * G = 1)
    (hTzz : 0 < Tzz) (hTzbzb : 0 < Tzbzb) (hmu : mu ≠ 0) :
    let e := flatVielbein; let f := flatExpectation G Tzz 0 Tzbzb
    covStress (covRootTTExpectationPaper e f G mu) (covRootTTVielbeinPaper e f G mu) G =
        rootTTDeformedTraceless (covMetric e) (covStress f e G) (-mu) ∧
      covStress (covRootTTExpectationPaper e f G mu) (covRootTTVielbeinPaper e f G mu) G ≠
        rootTTDeformedTraceless (covMetric e) (covStress f e G) mu := by
  intro e f
  have hGpos : 0 < G := by nlinarith [Real.pi_pos]
  obtain ⟨hedet, hsymm, htr0, hR_op, hft, _⟩ := flatSeed_props hGpos
  have hRpos : 0 < rootTTOpSq (covMetric e) (covStress f e G) := by rw [hR_op]; positivity
  have hpap : covRootTTVielbeinPaper e f G mu = covRootTTVielbein e f G (-mu) := by
    rw [covRootTTVielbeinPaper, covRootTTVielbein, hft, hG, neg_div, Real.cosh_neg, Real.sinh_neg]
    ext i j; simp; ring
  have hfpap : covRootTTExpectationPaper e f G mu = covRootTTTracelessExpectation e f G (-mu) := by
    rw [covRootTTExpectationPaper, covRootTTTracelessExpectation, hft, hG, neg_div,
      Real.cosh_neg, Real.sinh_neg]
    ext i j; simp; ring
  have heq := (covRootTT_reproduces_metric_and_stress hedet hGpos hsymm hRpos (-mu)).2.1
  rw [← hpap, ← hfpap] at heq
  refine ⟨heq, fun hne ↦ ?_⟩; rw [heq] at hne
  have hf1 := (covStress_flat (Tzz := Tzz) (Tzzb := 0) (Tzbzb := Tzbzb) hGpos.ne').1
  have hTt : tracelessPart (covMetric e) (covStress f e G) = !![Tzz, 0; 0, Tzbzb] := by
    rw [tracelessPart_def, htr0, mul_zero, zero_smul, sub_zero]; exact hf1
  rw [rootTTDeformedTraceless_def, rootTTDeformedTraceless_def, hTt] at hne
  dsimp [e, f] at hne; rw [covMetric_flatVielbein, hf1, Real.cosh_neg, Real.sinh_neg] at hne
  have h01 := congrFun (congrFun hne 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h01
  have hRp : 0 < rootTTOperator !![(0 : ℝ), -1; -1, 0] !![Tzz, 0; 0, Tzbzb] := by
    rw [← covMetric_flatVielbein, ← hf1]; exact rootTTOperator_pos hRpos
  have hsh0 : Real.sinh mu ≠ 0 := mt Real.sinh_eq_zero.mp hmu
  have hzero : Real.sinh mu *
      rootTTOperator !![(0 : ℝ), -1; -1, 0] !![Tzz, 0; 0, Tzbzb] = 0 := by linarith [h01]
  rcases mul_eq_zero.mp hzero with hs | hr
  · exact hsh0 hs
  · exact hRp.ne' hr

/-- **Erratum 4 (eq. (1879) & L1918)**: For every $G > 0$ and $\mu \neq 0$, eq. (1879) fails to
reproduce $\gamma^{(\mu)}$ on a genuine conformal Lorentzian seed. -/
theorem erratum_covariant_rootTT_bcs {G Tzz Tzbzb mu : ℝ} (hG : 0 < G) (hTzz : 0 < Tzz)
    (hTzbzb : 0 < Tzbzb) (hmu : mu ≠ 0) :
    let e := flatVielbein; let f := flatExpectation G Tzz 0 Tzbzb
    IsLorentzianMatrix2 (covMetric e) ∧ (covStress f e G).IsSymm ∧
      stressTrace (covMetric e) (covStress f e G) = 0 ∧
      0 < rootTTOpSq (covMetric e) (covStress f e G) ∧
      covMetric (covRootTTVielbeinPaper e f G mu) ≠
        rootTTDeformedMetric (covMetric e) (covStress f e G) mu := by
  intro e f
  obtain ⟨hedet, hsymm, htr0, hR_op, _, hRcov⟩ := flatSeed_props hG
  have hRpos : 0 < rootTTOpSq (covMetric e) (covStress f e G) := by rw [hR_op]; positivity
  refine ⟨covMetric_isLorentzian hedet, hsymm, htr0, hRpos, fun hne ↦ ?_⟩
  have h00 := congrFun (congrFun hne 0) 0
  have h2cs : 2 * Real.cosh (mu / 2) * Real.sinh (mu / 2) = Real.sinh mu := by
    rw [show mu = mu / 2 + mu / 2 by ring, Real.sinh_add]; ring
  have hlhs : covMetric (covRootTTVielbeinPaper e f G mu) 0 0 =
      -(4 * Real.pi * G) * Real.sinh mu / Real.sqrt (Tzz * Tzbzb) * Tzz := by
    rw [covMetric_def, covRootTTVielbeinPaper, hRcov]
    simp only [e, f, flatVielbein, flatExpectation, eta2, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    rw [← h2cs]; have hr0 : Real.sqrt (Tzz * Tzbzb) ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2, hr0]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hf1 := (covStress_flat (Tzz := Tzz) (Tzzb := 0) (Tzbzb := Tzbzb) hG.ne').1
  have hrhs : rootTTDeformedMetric (covMetric e) (covStress f e G) mu 0 0 =
      Real.sinh mu / Real.sqrt (Tzz * Tzbzb) * Tzz := by
    rw [rootTTDeformedMetric_def, tracelessPart_def, htr0, mul_zero, zero_smul, sub_zero,
      rootTTOperator_def, hR_op]; dsimp [e, f]; rw [covMetric_flatVielbein, hf1]; simp
  rw [hlhs, hrhs] at h00
  have hr0 : Real.sqrt (Tzz * Tzbzb) ≠ 0 := by positivity
  have hsh0 : Real.sinh mu ≠ 0 := mt Real.sinh_eq_zero.mp hmu
  have hfac : Real.sinh mu / Real.sqrt (Tzz * Tzbzb) * Tzz ≠ 0 :=
    mul_ne_zero (div_ne_zero hsh0 hr0) hTzz.ne'
  have h01 : -(4 * Real.pi * G) * (Real.sinh mu / Real.sqrt (Tzz * Tzbzb) * Tzz) =
      1 * (Real.sinh mu / Real.sqrt (Tzz * Tzbzb) * Tzz) := by
    linear_combination h00
  exact absurd (mul_right_cancel₀ hfac h01) (by nlinarith [Real.pi_pos])

private theorem covRootTT_banados_matches_aux {ell G mu s sb : ℝ} (hell : ell ≠ 0) (hG : 0 < G)
    (hs : 0 < s) (hsb : 0 < sb) :
    let e0 : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / (2 * ell), -(1 / (2 * ell)); 1 / (2 * ell), 1 / (2 * ell)]
    let f0 : Matrix (Fin 2) (Fin 2) ℝ := !![-(sb ^ 2) / ell, s ^ 2 / ell; sb ^ 2 / ell, s ^ 2 / ell]
    let eMu := covRootTTVielbein e0 f0 G (-mu)
    let fMu := covRootTTExpectation e0 f0 G (-mu)
    covConn eMu fMu 0 0 = rootTTBdryPhi ell mu (s ^ 2) (sb ^ 2) ∧
      covConn eMu fMu 0 1 = rootTTBdryT ell mu (s ^ 2) (sb ^ 2) ∧
      covConnAb eMu fMu 0 0 = rootTTBdryAbPhi ell mu (s ^ 2) (sb ^ 2) ∧
      covConnAb eMu fMu 0 1 = rootTTBdryAbT ell mu (s ^ 2) (sb ^ 2) := by
  intro e0 f0 eMu fMu
  have hedet : e0.det = 1 / (2 * ell ^ 2) := by
    rw [Matrix.det_fin_two]; simp [e0]; field_simp [hell]; ring
  have htr_mix : (e0ᵀ * covStressMixed f0 e0 G).trace = 0 := by
    rw [covStressMixed, epsCurved, hedet, epsFlat]
    simp only [e0, f0, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue]; ring
  have hft : covTracelessExpectation f0 e0 G = f0 := by simp [covTracelessExpectation, htr_mix]
  have hR : 4 * Real.pi * G * covRootTT f0 e0 G = 2 * s * sb := by
    rw [covRootTT_eq_sqrt_neg_det_div, hedet]
    have hdetf : f0.det = -2 * s ^ 2 * sb ^ 2 / ell ^ 2 := by
      rw [Matrix.det_fin_two]; simp [f0]; field_simp [hell]; ring
    rw [hdetf, show -(-2 * s ^ 2 * sb ^ 2 / ell ^ 2) / (1 / (2 * ell ^ 2)) = (2 * s * sb) ^ 2 by
        field_simp [hell], Real.sqrt_sq (by positivity)]
    field_simp [hG.ne', Real.pi_ne_zero]
  have hs1 : Real.sqrt (sb ^ 2 / s ^ 2) = sb / s := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsb.le, Real.sqrt_sq hs.le]
  have hs2 : Real.sqrt (s ^ 2 / sb ^ 2) = s / sb := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.le, Real.sqrt_sq hsb.le]
  have heMu : eMu = Real.cosh (mu / 2) • e0 + (Real.sinh (mu / 2) / (2 * s * sb)) • f0 := by
    rw [show eMu = covRootTTVielbein e0 f0 G (-mu) by rfl, covRootTTVielbein, hft, hR,
      neg_div, Real.cosh_neg, Real.sinh_neg]; ext i j; simp; ring
  have hfMu : fMu = Real.cosh (mu / 2) • f0 + (Real.sinh (mu / 2) * (2 * s * sb)) • e0 := by
    rw [show fMu = covRootTTExpectation e0 f0 G (-mu) by rfl, covRootTTExpectation,
      covRootTTTracelessExpectation, htr_mix, hft, hR, neg_div, Real.cosh_neg, Real.sinh_neg]
    ext i j; simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [covConn, covConnAb, rootTTBdryPhi, rootTTBdryT, rootTTBdryAbPhi, rootTTBdryAbT,
          banadosBdryU_val, banadosBdryAbV_val, slGenLneg1_val, slGenL1_val, heMu,
          hfMu, e0, f0, hs1, hs2, AddSubgroupClass.coe_sub, SetLike.val_smul]
      all_goals field_simp [hell, hs.ne', hsb.ne']
      all_goals ring

/-- Equivalence of the covariant and coordinate root-$T\overline{T}$ approaches on the
Ba\~nados background (eqs. (1749)--(1751) vs (1879)--(1920), pulled back by eq. (1426)). -/
theorem covRootTT_banados_matches_coord {ell G mu Lmu Lbmu : ℝ} (hell : ell ≠ 0) (hG : 0 < G)
    (hL : 0 < Lmu) (hLb : 0 < Lbmu) :
    let e0 : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / (2 * ell), -(1 / (2 * ell)); 1 / (2 * ell), 1 / (2 * ell)]
    let f0 : Matrix (Fin 2) (Fin 2) ℝ := !![-Lbmu / ell, Lmu / ell; Lbmu / ell, Lmu / ell]
    let eMu := covRootTTVielbein e0 f0 G (-mu)
    let fMu := covRootTTExpectation e0 f0 G (-mu)
    covConn eMu fMu 0 0 = rootTTBdryPhi ell mu Lmu Lbmu ∧
      covConn eMu fMu 0 1 = rootTTBdryT ell mu Lmu Lbmu ∧
      covConnAb eMu fMu 0 0 = rootTTBdryAbPhi ell mu Lmu Lbmu ∧
      covConnAb eMu fMu 0 1 = rootTTBdryAbT ell mu Lmu Lbmu := by
  have haux := covRootTT_banados_matches_aux hell hG (Real.sqrt_pos.mpr hL)
    (Real.sqrt_pos.mpr hLb) (mu := mu)
  simpa [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le] using haux

/-- Non-vacuity witness for Errata 3 and 4 and the covariant sharp repairs on both conformal
and non-conformal Lorentzian seeds. -/
theorem covariant_errata_nonvacuous :
    ∃ (e f fn : Matrix (Fin 2) (Fin 2) ℝ) (G mu : ℝ),
      0 < G ∧ e.det ≠ 0 ∧ IsLorentzianMatrix2 (covMetric e) ∧
        (covStress f e G).IsSymm ∧ stressTrace (covMetric e) (covStress f e G) = 0 ∧
        0 < rootTTOpSq (covMetric e) (covStress f e G) ∧
        covStressPaper f e G ≠ !![(1 : ℝ), 0; 0, 1] ∧
        covStress f e G = !![(1 : ℝ), 0; 0, 1] ∧
        covMetric (covRootTTVielbeinPaper e f G mu) ≠
          rootTTDeformedMetric (covMetric e) (covStress f e G) mu ∧
        covMetric (covRootTTVielbein e f G mu) =
          rootTTDeformedMetric (covMetric e) (covStress f e G) mu ∧
        (covStress fn e G).IsSymm ∧ stressTrace (covMetric e) (covStress fn e G) ≠ 0 ∧
        0 < rootTTOpSq (covMetric e) (covStress fn e G) ∧
        covMetric (covRootTTVielbein e fn G mu) =
          rootTTDeformedMetric (covMetric e) (covStress fn e G) mu ∧
        covStress (covRootTTExpectation e fn G mu) (covRootTTVielbein e fn G mu) G =
          rootTTDeformedStress (covMetric e) (covStress fn e G) mu := by
  refine ⟨flatVielbein, flatExpectation 1 1 0 1, flatExpectation 1 1 1 1, 1, 1, one_pos, ?_⟩
  obtain ⟨hedet, hsymm, htr0, hR_op, _, _⟩ := flatSeed_props (Tzz := 1) (Tzbzb := 1) one_pos
  have hR : 0 < rootTTOpSq (covMetric flatVielbein)
      (covStress (flatExpectation 1 1 0 1) flatVielbein 1) := by rw [hR_op]; norm_num
  have hf := covStress_flat (Tzz := 1) (Tzzb := 1) (Tzbzb := 1) one_ne_zero
  have hsymm' : (covStress (flatExpectation 1 1 1 1) flatVielbein 1).IsSymm := by
    rw [hf.1]; ext a b; fin_cases a <;> fin_cases b <;> simp
  have hR' : 0 < rootTTOpSq (covMetric flatVielbein)
      (covStress (flatExpectation 1 1 1 1) flatVielbein 1) := by
    rw [rootTTOpSq_def, hf.2.1, hf.2.2]; norm_num
  have hrep := covRootTT_reproduces_metric_and_stress hedet one_pos hsymm hR 1
  have hrep' := covRootTT_reproduces_metric_and_stress hedet one_pos hsymm' hR' 1
  refine ⟨hedet, covMetric_isLorentzian hedet, hsymm, htr0, hR,
    (erratum_covariant_stress_factor_half one_ne_zero (Or.inl one_ne_zero)).2,
    (covStress_flat (Tzz := 1) (Tzzb := 0) (Tzbzb := 1) one_ne_zero).1,
    (erratum_covariant_rootTT_bcs one_pos one_pos one_pos one_ne_zero).2.2.2.2,
    hrep.1, hsymm', by linarith [hf.2.1], hR', hrep'.1, hrep'.2.2⟩

end

end Papers.arxiv_2304_08723
