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

public import Papers.arxiv_2304_08723.ChernSimons
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chern-Simons Formulation of $T\overline{T}$ Deformed $\mathrm{AdS}_3$ Gravity

Appendix A.2 of Ebert, Ferko, and Sun (`arXiv:2304.08723v1`), covering the $T\overline{T}$
deformed bulk and boundary Chern-Simons connections, $\mathrm{SL}(2, \mathbb{R})$
diagonalization, Bekenstein-Hawking entropy, variational boundary action, and matching with the
deformed spacetime energy $E_\lambda$.

## Main declarations
- `Papers.arxiv_2304_08723.ttConnU`, `Papers.arxiv_2304_08723.ttConnV`,
  `Papers.arxiv_2304_08723.ttConnAbU`, `Papers.arxiv_2304_08723.ttConnAbV`,
  `Papers.arxiv_2304_08723.ttConn_mixed_bcs`: $T\overline{T}$-deformed bulk connections and
  mixed $(U, V)$ boundary conditions.
- `Papers.arxiv_2304_08723.ttBdryPhi`, `Papers.arxiv_2304_08723.ttBdryT`,
  `Papers.arxiv_2304_08723.ttBdryAbPhi`, `Papers.arxiv_2304_08723.ttBdryAbT`,
  `Papers.arxiv_2304_08723.ttBdry_mixed_bcs`: deformed $(T, \phi)$ boundary connections.
- `Papers.arxiv_2304_08723.ttBdry_diag`, `Papers.arxiv_2304_08723.tt_cs_entropy`:
  $\mathrm{SL}(2, \mathbb{R})$ diagonalization and Chern-Simons entropy.
- `Papers.arxiv_2304_08723.tt_cs_boundary_variation`,
  `Papers.arxiv_2304_08723.tt_cs_boundary_action_hasDerivAt`,
  `Papers.arxiv_2304_08723.tt_cs_boundary_action_eq_energy`: first variation of the boundary
  connections, boundary action, and agreement with $E_\lambda$.

## Source correspondence
- `arxiv_v3.tex`: Appendix A.2, equations (2304)--(2446).
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real LieAlgebra

noncomputable section

/-! ### 1. $T\overline{T}$-Deformed Bulk and Boundary Chern-Simons Connections -/

/-- Deformed bulk connection $A_U(\rho_c)$, eq. (2304). -/
def ttConnU (ell rho rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnU ell rho L_lam

/-- Deformed bulk connection $A_V(\rho_c)$, eq. (2304). -/
def ttConnV (ell rho rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-(rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnU ell rho L_lam

/-- Deformed barred bulk connection $\bar{A}_U(\rho_c)$, eq. (2305). -/
def ttConnAbU (ell rho rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-(rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnAbV ell rho Lb_lam

/-- Deformed barred bulk connection $\bar{A}_V(\rho_c)$, eq. (2305). -/
def ttConnAbV (ell rho rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (1 / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnAbV ell rho Lb_lam

/-- Mixed $(U, V)$ boundary conditions for $T\overline{T}$, eq. (2312). -/
theorem ttConn_mixed_bcs (ell rho rc L_lam Lb_lam : ℝ) :
    (rc * Lb_lam) • ttConnU ell rho rc L_lam Lb_lam +
        ttConnV ell rho rc L_lam Lb_lam = 0 ∧
      ttConnAbU ell rho rc L_lam Lb_lam +
        (rc * L_lam) • ttConnAbV ell rho rc L_lam Lb_lam = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [ttConnU, ttConnV, smul_smul, ← add_smul]
    rw [show rc * Lb_lam * (1 / (1 - rc ^ 2 * L_lam * Lb_lam)) +
      -(rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam) = 0 by ring, zero_smul]
  · simp only [ttConnAbU, ttConnAbV, smul_smul, ← add_smul]
    rw [show -(rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam) +
      rc * L_lam * (1 / (1 - rc ^ 2 * L_lam * Lb_lam)) = 0 by ring, zero_smul]

/-- Bulk $(T, \phi)$ components $A_\phi = A_U + A_V, A_T = A_U - A_V$ and barred analogues,
eqs. (2329)--(2342). -/
theorem ttConn_bulk_TP {ell rho rc L_lam Lb_lam : ℝ}
    (hc1 : 1 - rc * Lb_lam ≠ 0) (hc2 : 1 - rc * L_lam ≠ 0) :
    let Aphi := ttConnU ell rho rc L_lam Lb_lam + ttConnV ell rho rc L_lam Lb_lam
    let AT := ttConnU ell rho rc L_lam Lb_lam - ttConnV ell rho rc L_lam Lb_lam
    let Abphi := ttConnAbU ell rho rc L_lam Lb_lam + ttConnAbV ell rho rc L_lam Lb_lam
    let AbT := ttConnAbU ell rho rc L_lam Lb_lam - ttConnAbV ell rho rc L_lam Lb_lam
    Aphi = ((1 - rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnU ell rho L_lam ∧
      AT = ((1 + rc * Lb_lam) / (1 - rc * Lb_lam)) • Aphi ∧
      Abphi = ((1 - rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnAbV ell rho Lb_lam ∧
      AbT = (-((1 + rc * L_lam) / (1 - rc * L_lam))) • Abphi := by
  have hAphi : ttConnU ell rho rc L_lam Lb_lam + ttConnV ell rho rc L_lam Lb_lam =
      ((1 - rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnU ell rho L_lam := by
    simp only [ttConnU, ttConnV, ← add_smul]; congr 1; ring
  have hAT : ttConnU ell rho rc L_lam Lb_lam - ttConnV ell rho rc L_lam Lb_lam =
      ((1 + rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnU ell rho L_lam := by
    simp only [ttConnU, ttConnV, ← sub_smul]; congr 1; ring
  have hAbphi : ttConnAbU ell rho rc L_lam Lb_lam + ttConnAbV ell rho rc L_lam Lb_lam =
      ((1 - rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosConnAbV ell rho Lb_lam := by
    simp only [ttConnAbU, ttConnAbV, ← add_smul]; congr 1; ring
  have hAbT : ttConnAbU ell rho rc L_lam Lb_lam - ttConnAbV ell rho rc L_lam Lb_lam =
      (-((1 + rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam))) •
        banadosConnAbV ell rho Lb_lam := by
    simp only [ttConnAbU, ttConnAbV, ← sub_smul]; congr 1; ring
  refine ⟨hAphi, ?_, hAbphi, ?_⟩
  · rw [hAphi, hAT, smul_smul]; congr 1; field_simp [hc1]
  · rw [hAbphi, hAbT, smul_smul]; congr 1; field_simp [hc2]

/-- $T\overline{T}$-deformed boundary connection $a_\phi(\rho_c)$, eq. (2350). -/
def ttBdryPhi (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((1 - rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosBdryU ell L_lam

/-- $T\overline{T}$-deformed boundary connection $a_T(\rho_c)$, eq. (2350). -/
def ttBdryT (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((1 + rc * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosBdryU ell L_lam

/-- $T\overline{T}$-deformed barred boundary connection $\bar{a}_\phi(\rho_c)$, eq. (2358). -/
def ttBdryAbPhi (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((1 - rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) • banadosBdryAbV ell Lb_lam

/-- $T\overline{T}$-deformed barred boundary connection $\bar{a}_T(\rho_c)$, eq. (2358). -/
def ttBdryAbT (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  (-((1 + rc * L_lam) / (1 - rc ^ 2 * L_lam * Lb_lam))) • banadosBdryAbV ell Lb_lam

theorem ttBdryPhi_val (ell rc L_lam Lb_lam : ℝ) :
    (ttBdryPhi ell rc L_lam Lb_lam).val =
      !![0, (-L_lam * (1 - rc * Lb_lam)) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam));
         -(1 - rc * Lb_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam)), 0] := by
  rw [ttBdryPhi, SetLike.val_smul, banadosBdryU_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

theorem ttBdryAbPhi_val (ell rc L_lam Lb_lam : ℝ) :
    (ttBdryAbPhi ell rc L_lam Lb_lam).val =
      !![0, (1 - rc * L_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam));
         (Lb_lam * (1 - rc * L_lam)) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam)), 0] := by
  rw [ttBdryAbPhi, SetLike.val_smul, banadosBdryAbV_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

/-- Mixed $(T, \phi)$ boundary conditions, eqs. (2350) and (2358). -/
theorem ttBdry_mixed_bcs {ell rc L_lam Lb_lam : ℝ}
    (hc1 : 1 - rc * Lb_lam ≠ 0) (hc2 : 1 - rc * L_lam ≠ 0) :
    ttBdryT ell rc L_lam Lb_lam =
        ((1 + rc * Lb_lam) / (1 - rc * Lb_lam)) • ttBdryPhi ell rc L_lam Lb_lam ∧
      ttBdryAbT ell rc L_lam Lb_lam =
        (-((1 + rc * L_lam) / (1 - rc * L_lam))) • ttBdryAbPhi ell rc L_lam Lb_lam := by
  refine ⟨?_, ?_⟩
  · rw [ttBdryT, ttBdryPhi, smul_smul]; congr 1; field_simp [hc1]
  · rw [ttBdryAbT, ttBdryAbPhi, smul_smul]; congr 1; field_simp [hc2]

/-! ### 2. $\mathrm{SL}(2, \mathbb{R})$ Diagonalization and Chern-Simons Entropy -/

/-- Diagonalized angular boundary connection $\lambda_\phi$, eq. (2365). -/
def ttLambdaPhi (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((2 / ell) * ((1 - rc * Lb_lam) * Real.sqrt L_lam / (1 - rc ^ 2 * L_lam * Lb_lam))) • slGenL0

/-- Diagonalized barred angular boundary connection $\bar{\lambda}_\phi$, eq. (2369). -/
def ttLambdaAbPhi (ell rc L_lam Lb_lam : ℝ) : SpecialLinear.sl (Fin 2) ℝ :=
  ((2 / ell) * (-((1 - rc * L_lam) * Real.sqrt Lb_lam / (1 - rc ^ 2 * L_lam * Lb_lam)))) •
    slGenL0

theorem ttLambdaPhi_val (ell rc L_lam Lb_lam : ℝ) :
    (ttLambdaPhi ell rc L_lam Lb_lam).val =
      !![((1 - rc * Lb_lam) * Real.sqrt L_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam)), 0;
         0, -((1 - rc * Lb_lam) * Real.sqrt L_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam))] := by
  rw [ttLambdaPhi, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

theorem ttLambdaAbPhi_val (ell rc L_lam Lb_lam : ℝ) :
    (ttLambdaAbPhi ell rc L_lam Lb_lam).val =
      !![-((1 - rc * L_lam) * Real.sqrt Lb_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam)), 0;
         0, ((1 - rc * L_lam) * Real.sqrt Lb_lam) / (ell * (1 - rc ^ 2 * L_lam * Lb_lam))] := by
  rw [ttLambdaAbPhi, SetLike.val_smul, slGenL0_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

private theorem tt_offdiag_mul_mat2 (a b p11 p12 p21 p22 : ℝ) :
    !![0, a; b, 0] * !![p11, p12; p21, p22] = !![a * p21, a * p22; b * p11, b * p12] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem tt_mat2_mul_diag2 (p11 p12 p21 p22 d1 d2 : ℝ) :
    !![p11, p12; p21, p22] * !![d1, 0; 0, d2] = !![p11 * d1, p12 * d2; p21 * d1, p22 * d2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem tt_mat2_ext {a b c d a' b' c' d' : ℝ}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by subst h1 h2 h3 h4; rfl

/-- Explicit $\mathrm{SL}(2, \mathbb{R})$ diagonalization of $a_\phi(\rho_c)$ and
$\bar{a}_\phi(\rho_c)$, eqs. (2365)--(2372). -/
theorem ttBdry_diag {ell rc L_lam Lb_lam : ℝ} (hL : 0 < L_lam) (hLb : 0 < Lb_lam) :
    let s := Real.sqrt L_lam; let sb := Real.sqrt Lb_lam
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, s; -(1 / (2 * s)), 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (2 * sb), 1; -(1 / 2), sb]
    P.det = 1 ∧ Q.det = 1 ∧
      P⁻¹ * (ttBdryPhi ell rc L_lam Lb_lam).val * P = (ttLambdaPhi ell rc L_lam Lb_lam).val ∧
      Q⁻¹ * (ttBdryAbPhi ell rc L_lam Lb_lam).val * Q =
        (ttLambdaAbPhi ell rc L_lam Lb_lam).val := by
  intro s sb P Q
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsb0 : sb ≠ 0 := (Real.sqrt_pos.mpr hLb).ne'
  have hPdet : P.det = 1 := by rw [Matrix.det_fin_two]; simp [P]; field_simp [hs0]; norm_num
  have hQdet : Q.det = 1 := by rw [Matrix.det_fin_two]; simp [Q]; field_simp [hsb0]; norm_num
  have hPmul : (ttBdryPhi ell rc L_lam Lb_lam).val * P =
      P * (ttLambdaPhi ell rc L_lam Lb_lam).val := by
    rw [ttBdryPhi_val, ttLambdaPhi_val]
    dsimp [P, s]; rw [tt_offdiag_mul_mat2, tt_mat2_mul_diag2]
    refine tt_mat2_ext ?_ ?_ ?_ ?_ <;> field_simp [hs0] <;> rw [Real.sq_sqrt hL.le] <;> ring
  have hQmul : (ttBdryAbPhi ell rc L_lam Lb_lam).val * Q =
      Q * (ttLambdaAbPhi ell rc L_lam Lb_lam).val := by
    rw [ttBdryAbPhi_val, ttLambdaAbPhi_val]
    dsimp [Q, sb]; rw [tt_offdiag_mul_mat2, tt_mat2_mul_diag2]
    refine tt_mat2_ext ?_ ?_ ?_ ?_ <;> field_simp [hsb0] <;> rw [Real.sq_sqrt hLb.le] <;> ring
  refine ⟨hPdet, hQdet, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hPmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (by rw [hPdet]; exact isUnit_one), Matrix.one_mul]
  · rw [Matrix.mul_assoc, hQmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Q (by rw [hQdet]; exact isUnit_one), Matrix.one_mul]

/-- Chern-Simons Bekenstein-Hawking entropy for $T\overline{T}$, eq. (2380). -/
theorem tt_cs_entropy {C ell rc L_lam Lb_lam : ℝ} (hL : 0 ≤ L_lam) (hLb : 0 ≤ Lb_lam)
    (hden : 1 - rc ^ 2 * L_lam * Lb_lam ≠ 0) :
    C * (((ttLambdaPhi ell rc L_lam Lb_lam).val -
        (ttLambdaAbPhi ell rc L_lam Lb_lam).val) * slGenL0.val).trace =
      (C / ell) * ((Real.sqrt L_lam + Real.sqrt Lb_lam) /
        (1 + rc * Real.sqrt (L_lam * Lb_lam))) := by
  have hs2 : Real.sqrt L_lam ^ 2 = L_lam := Real.sq_sqrt hL
  have hsb2 : Real.sqrt Lb_lam ^ 2 = Lb_lam := Real.sq_sqrt hLb
  have hprod : Real.sqrt (L_lam * Lb_lam) = Real.sqrt L_lam * Real.sqrt Lb_lam :=
    Real.sqrt_mul hL _
  have hfac : (1 - rc * Real.sqrt L_lam * Real.sqrt Lb_lam) *
      (1 + rc * Real.sqrt L_lam * Real.sqrt Lb_lam) = 1 - rc ^ 2 * L_lam * Lb_lam := by
    linear_combination -(rc ^ 2 * Real.sqrt Lb_lam ^ 2) * hs2 - (rc ^ 2 * L_lam) * hsb2
  have h2 : 1 + rc * Real.sqrt L_lam * Real.sqrt Lb_lam ≠ 0 :=
    fun h0 ↦ hden (by rw [← hfac, h0, mul_zero])
  have hden' : 1 - rc ^ 2 * Lb_lam * L_lam ≠ 0 := by convert hden using 2; ring
  rw [ttLambdaPhi_val, ttLambdaAbPhi_val, slGenL0_val, Matrix.trace_fin_two, hprod]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
  by_cases hell : ell = 0
  · subst hell; simp
  · field_simp [hell, hden, hden', h2]; ring_nf; rw [hs2, hsb2]; ring

/-! ### 3. Variational Principle, Boundary Action, and Deformed Energy -/

/-- $T\overline{T}$-deformed Chern-Simons boundary Lagrangian density, eq. (2439). -/
def ttBdryActionDensity (ell G rc L_lam Lb_lam : ℝ) : ℝ :=
  (1 / (8 * Real.pi * G * ell)) *
    ((L_lam + Lb_lam - 2 * rc * L_lam * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam))

theorem ttBdryActionDensity_def (ell G rc L_lam Lb_lam : ℝ) :
    ttBdryActionDensity ell G rc L_lam Lb_lam =
      (1 / (8 * Real.pi * G * ell)) *
        ((L_lam + Lb_lam - 2 * rc * L_lam * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam)) := by
  rfl

/-- Vanishing of the total variation integrand on the constraints (2350)--(2358), eq. (2394). -/
theorem tt_cs_variational_vanishes {ell rc L_lam Lb_lam : ℝ}
    (hc1 : 1 - rc * Lb_lam ≠ 0) (hc2 : 1 - rc * L_lam ≠ 0)
    (daPhi dabPhi : Matrix (Fin 2) (Fin 2) ℝ) :
    (((ttBdryT ell rc L_lam Lb_lam).val -
          ((1 + rc * Lb_lam) / (1 - rc * Lb_lam)) • (ttBdryPhi ell rc L_lam Lb_lam).val) *
        daPhi).trace -
      (((ttBdryAbT ell rc L_lam Lb_lam).val +
          ((1 + rc * L_lam) / (1 - rc * L_lam)) • (ttBdryAbPhi ell rc L_lam Lb_lam).val) *
        dabPhi).trace = 0 := by
  obtain ⟨h1, h2⟩ := ttBdry_mixed_bcs (ell := ell) hc1 hc2
  rw [h1, h2, SetLike.val_smul, SetLike.val_smul, neg_smul, sub_self,
    neg_add_cancel, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, sub_zero]

private theorem tt_hasDerivAt_mat2_offdiag (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ → ℝ}
    {da db x : ℝ} (heq : ∀ᶠ r in nhds x, M r = !![0, a r; b r, 0])
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (i j : Fin 2) :
    HasDerivAt (fun r ↦ M r i j) (!![0, da; db, 0] i j) x := by
  fin_cases i <;> fin_cases j
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact ha.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact hb.congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])
  · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (heq.mono fun r hr ↦ by simp [hr])

/-- First variation of $a_\phi(\rho_c)$ and $\bar{a}_\phi(\rho_c)$, trace pairings, and boundary
action variation, eqs. (2405)--(2432). -/
theorem tt_cs_boundary_variation {ell rc G t dL dLb : ℝ} {Lpath Lbpath : ℝ → ℝ}
    (hell : ell ≠ 0) (hG : G ≠ 0) (hc1 : 1 - rc * Lbpath t ≠ 0) (hc2 : 1 - rc * Lpath t ≠ 0)
    (hden : 1 - rc ^ 2 * Lpath t * Lbpath t ≠ 0)
    (hdL : HasDerivAt Lpath dL t) (hdLb : HasDerivAt Lbpath dLb t) :
    let L := Lpath t; let Lb := Lbpath t; let den := 1 - rc ^ 2 * L * Lb
    ∃ daPhi dabPhi : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j : Fin 2, HasDerivAt (fun s ↦ (ttBdryPhi ell rc (Lpath s) (Lbpath s)).val i j)
          (daPhi i j) t) ∧
      (∀ i j : Fin 2, HasDerivAt (fun s ↦ (ttBdryAbPhi ell rc (Lpath s) (Lbpath s)).val i j)
          (dabPhi i j) t) ∧
      ((ttBdryPhi ell rc L Lb).val * daPhi).trace =
        ((1 - rc * Lb) ^ 2 * (1 + rc ^ 2 * L * Lb) * dL -
          2 * rc * L * (1 - rc * L) * (1 - rc * Lb) * dLb) / (ell ^ 2 * den ^ 3) ∧
      ((ttBdryAbPhi ell rc L Lb).val * dabPhi).trace =
        (-2 * rc * Lb * (1 - rc * L) * (1 - rc * Lb) * dL +
          (1 - rc * L) ^ 2 * (1 + rc ^ 2 * L * Lb) * dLb) / (ell ^ 2 * den ^ 3) ∧
      (ell / (8 * Real.pi * G)) *
          (((1 + rc * Lb) / (1 - rc * Lb)) * ((ttBdryPhi ell rc L Lb).val * daPhi).trace +
            ((1 + rc * L) / (1 - rc * L)) * ((ttBdryAbPhi ell rc L Lb).val * dabPhi).trace) =
        (1 / (8 * Real.pi * G * ell)) *
          (((1 - rc * Lb) / den) ^ 2 * dL + ((1 - rc * L) / den) ^ 2 * dLb) := by
  intro L Lb den
  let daPhi : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (-(1 - rc * Lb) * dL + rc * L * (1 - rc * L) * dLb) / (ell * den ^ 2);
       (-(1 - rc * Lb) * rc ^ 2 * Lb * dL + rc * (1 - rc * L) * dLb) / (ell * den ^ 2), 0]
  let dabPhi : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (-rc * (1 - rc * Lb) * dL + rc ^ 2 * L * (1 - rc * L) * dLb) / (ell * den ^ 2);
       (-rc * Lb * (1 - rc * Lb) * dL + (1 - rc * L) * dLb) / (ell * den ^ 2), 0]
  have hf1 : HasDerivAt (fun s ↦ 1 - rc * Lbpath s) (-rc * dLb) t := by
    convert (hasDerivAt_const t 1).sub (hdLb.const_mul rc) using 1; ring
  have hf2 : HasDerivAt (fun s ↦ 1 - rc * Lpath s) (-rc * dL) t := by
    convert (hasDerivAt_const t 1).sub (hdL.const_mul rc) using 1; ring
  have hL2 : HasDerivAt (fun s ↦ rc ^ 2 * Lpath s * Lbpath s)
      (rc ^ 2 * (dL * Lb + L * dLb)) t := by
    refine (((hdL.const_mul (rc ^ 2)).mul hdLb).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [L, Lb]; ring
  have hfd : HasDerivAt (fun s ↦ ell * (1 - rc ^ 2 * Lpath s * Lbpath s))
      (ell * (-(rc ^ 2 * (dL * Lb + L * dLb)))) t := by
    refine ((((hasDerivAt_const t 1).sub hL2).const_mul ell).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hfd0 : ell * (1 - rc ^ 2 * Lpath t * Lbpath t) ≠ 0 := mul_ne_zero hell hden
  have htr1 : ((ttBdryPhi ell rc L Lb).val * daPhi).trace =
      ((1 - rc * Lb) ^ 2 * (1 + rc ^ 2 * L * Lb) * dL -
        2 * rc * L * (1 - rc * L) * (1 - rc * Lb) * dLb) / (ell ^ 2 * den ^ 3) := by
    rw [ttBdryPhi_val]; simp only [daPhi, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
    dsimp [L, Lb, den]; field_simp [hell, hden]; ring
  have htr2 : ((ttBdryAbPhi ell rc L Lb).val * dabPhi).trace =
      (-2 * rc * Lb * (1 - rc * L) * (1 - rc * Lb) * dL +
        (1 - rc * L) ^ 2 * (1 + rc ^ 2 * L * Lb) * dLb) / (ell ^ 2 * den ^ 3) := by
    rw [ttBdryAbPhi_val]; simp only [dabPhi, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
    dsimp [L, Lb, den]; field_simp [hell, hden]; ring
  refine ⟨daPhi, dabPhi, ?_, ?_, htr1, htr2, ?_⟩
  · intro i j
    have ha : HasDerivAt (fun s ↦ (-Lpath s * (1 - rc * Lbpath s)) /
        (ell * (1 - rc ^ 2 * Lpath s * Lbpath s))) (daPhi 0 1) t := by
      refine ((hdL.neg.mul hf1).div hfd hfd0).congr_deriv ?_
      dsimp [daPhi, L, Lb, den]; field_simp [hell, hden]; ring
    have hb : HasDerivAt (fun s ↦ -(1 - rc * Lbpath s) /
        (ell * (1 - rc ^ 2 * Lpath s * Lbpath s))) (daPhi 1 0) t := by
      refine (hf1.neg.div hfd hfd0).congr_deriv ?_
      dsimp [daPhi, L, Lb, den]; field_simp [hell, hden]; ring
    refine tt_hasDerivAt_mat2_offdiag (fun s ↦ (ttBdryPhi ell rc (Lpath s) (Lbpath s)).val)
      (Filter.Eventually.of_forall fun s ↦ ttBdryPhi_val _ _ _ _) ha hb i j
  · intro i j
    have ha : HasDerivAt (fun s ↦ (1 - rc * Lpath s) /
        (ell * (1 - rc ^ 2 * Lpath s * Lbpath s))) (dabPhi 0 1) t := by
      refine (hf2.div hfd hfd0).congr_deriv ?_
      dsimp [dabPhi, L, Lb, den]; field_simp [hell, hden]; ring
    have hb : HasDerivAt (fun s ↦ (Lbpath s * (1 - rc * Lpath s)) /
        (ell * (1 - rc ^ 2 * Lpath s * Lbpath s))) (dabPhi 1 0) t := by
      refine ((hdLb.mul hf2).div hfd hfd0).congr_deriv ?_
      dsimp [dabPhi, L, Lb, den]; field_simp [hell, hden]; ring
    refine tt_hasDerivAt_mat2_offdiag (fun s ↦ (ttBdryAbPhi ell rc (Lpath s) (Lbpath s)).val)
      (Filter.Eventually.of_forall fun s ↦ ttBdryAbPhi_val _ _ _ _) ha hb i j
  · have h1f : ((1 + rc * Lb) / (1 - rc * Lb)) * ((ttBdryPhi ell rc L Lb).val * daPhi).trace =
        ((1 + rc * Lb) * ((1 - rc * Lb) * (1 + rc ^ 2 * L * Lb) * dL -
          2 * rc * L * (1 - rc * L) * dLb)) / (ell ^ 2 * den ^ 3) := by
      rw [htr1, show (1 - rc * Lb) ^ 2 * (1 + rc ^ 2 * L * Lb) * dL -
            2 * rc * L * (1 - rc * L) * (1 - rc * Lb) * dLb =
          (1 - rc * Lb) * ((1 - rc * Lb) * (1 + rc ^ 2 * L * Lb) * dL -
            2 * rc * L * (1 - rc * L) * dLb) by ring,
        div_mul_div_comm, ← mul_assoc, mul_comm (1 + rc * Lb) (1 - rc * Lb), mul_assoc,
        mul_div_mul_left _ _ hc1]
    have h2f : ((1 + rc * L) / (1 - rc * L)) * ((ttBdryAbPhi ell rc L Lb).val * dabPhi).trace =
        ((1 + rc * L) * (-2 * rc * Lb * (1 - rc * Lb) * dL +
          (1 - rc * L) * (1 + rc ^ 2 * L * Lb) * dLb)) / (ell ^ 2 * den ^ 3) := by
      rw [htr2, show -2 * rc * Lb * (1 - rc * L) * (1 - rc * Lb) * dL +
            (1 - rc * L) ^ 2 * (1 + rc ^ 2 * L * Lb) * dLb =
          (1 - rc * L) * (-2 * rc * Lb * (1 - rc * Lb) * dL +
            (1 - rc * L) * (1 + rc ^ 2 * L * Lb) * dLb) by ring,
        div_mul_div_comm, ← mul_assoc, mul_comm (1 + rc * L) (1 - rc * L), mul_assoc,
        mul_div_mul_left _ _ hc2]
    have hnum : (1 + rc * Lb) * ((1 - rc * Lb) * (1 + rc ^ 2 * L * Lb) * dL -
          2 * rc * L * (1 - rc * L) * dLb) +
        (1 + rc * L) * (-2 * rc * Lb * (1 - rc * Lb) * dL +
          (1 - rc * L) * (1 + rc ^ 2 * L * Lb) * dLb) =
        ((1 - rc * Lb) ^ 2 * dL + (1 - rc * L) ^ 2 * dLb) * den := by
      dsimp [den]; ring
    rw [h1f, h2f, ← add_div, hnum]
    field_simp [hell, hG, Real.pi_ne_zero, hden]

/-- The boundary Lagrangian density (2439) is the exact antiderivative of eq. (2432). -/
theorem tt_cs_boundary_action_hasDerivAt {ell rc G t dL dLb : ℝ} {Lpath Lbpath : ℝ → ℝ}
    (hell : ell ≠ 0) (hG : G ≠ 0) (hden : 1 - rc ^ 2 * Lpath t * Lbpath t ≠ 0)
    (hdL : HasDerivAt Lpath dL t) (hdLb : HasDerivAt Lbpath dLb t) :
    let L := Lpath t; let Lb := Lbpath t; let den := 1 - rc ^ 2 * L * Lb
    HasDerivAt (fun s ↦ ttBdryActionDensity ell G rc (Lpath s) (Lbpath s))
      ((1 / (8 * Real.pi * G * ell)) *
        (((1 - rc * Lb) / den) ^ 2 * dL + ((1 - rc * L) / den) ^ 2 * dLb)) t := by
  intro L Lb den
  have hmul2 : HasDerivAt (fun s ↦ 2 * rc * Lpath s * Lbpath s)
      (2 * rc * (dL * Lb + L * dLb)) t := by
    refine (((hdL.const_mul (2 * rc)).mul hdLb).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [L, Lb]; ring
  have hnum : HasDerivAt (fun s ↦ Lpath s + Lbpath s - 2 * rc * Lpath s * Lbpath s)
      (dL + dLb - 2 * rc * (dL * Lb + L * dLb)) t := by
    refine (((hdL.add hdLb).sub hmul2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hmulr : HasDerivAt (fun s ↦ rc ^ 2 * Lpath s * Lbpath s)
      (rc ^ 2 * (dL * Lb + L * dLb)) t := by
    refine (((hdL.const_mul (rc ^ 2)).mul hdLb).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [L, Lb]; ring
  have hden' : HasDerivAt (fun s ↦ 1 - rc ^ 2 * Lpath s * Lbpath s)
      (-(rc ^ 2 * (dL * Lb + L * dLb))) t := by
    refine (((hasDerivAt_const t 1).sub hmulr).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine ((hnum.div hden' hden).const_mul (1 / (8 * Real.pi * G * ell))).congr_deriv ?_
  dsimp [L, Lb, den]; field_simp [hell, hG, Real.pi_ne_zero, hden]; ring

/-- Integrated $T\overline{T}$ Chern-Simons boundary action eq. (2439) matches $E_\lambda$
eq. (2226)/(2446). -/
theorem tt_cs_boundary_action_eq_energy (R ell G rc L_lam Lb_lam : ℝ) :
    R * ttBdryActionDensity ell G rc L_lam Lb_lam =
      R * (L_lam + Lb_lam - 2 * rc * L_lam * Lb_lam) /
        (8 * Real.pi * G * ell * (1 - rc ^ 2 * L_lam * Lb_lam)) := by
  rw [ttBdryActionDensity]
  rw [show R * ((1 / (8 * Real.pi * G * ell)) *
        ((L_lam + Lb_lam - 2 * rc * L_lam * Lb_lam) / (1 - rc ^ 2 * L_lam * Lb_lam))) =
      R * (((1 : ℝ) * (L_lam + Lb_lam - 2 * rc * L_lam * Lb_lam)) /
        ((8 * Real.pi * G * ell) * (1 - rc ^ 2 * L_lam * Lb_lam))) by
    rw [div_mul_div_comm]]
  rw [one_mul, ← mul_div_assoc]

end

end Papers.arxiv_2304_08723
