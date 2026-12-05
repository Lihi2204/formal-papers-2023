module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Generalized Information Bottleneck for Gaussian Variables", arXiv:2303.17762 (v1),
   https://arxiv.org/abs/2303.17762v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17762.Defs
public import Papers.arxiv_2303_17762.GaussianInformation
public import Papers.arxiv_2303_17762.RenyiEncoder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Rényi Information Bottleneck Stationarity, Phase Transitions, and Frontier

Second half of Section 4 and Appendix C of Ngampruetikorn and Schwab (`arXiv:2303.17762v1`):
directional log-determinant derivative and matrix first-order stationarity
(`hasDerivAt_logDet_one_add_quad`, `hasDerivAt_renyiIB_mixing`,
`renyiFirstOrder_stationarity_iff`, `renyiFirstOrder_diag_iff`), mode gain positivity, strict
monotonicity, decay, and phase transition at $\beta_c(\lambda) = (1 - \lambda)^{-1}$
(`renyiModeGain_pos`, `strictAntiOn_renyiModeGain`, `tendsto_renyiModeGain_atTop`,
`existsUnique_renyiOptWeight`, `renyiModeGain_eq_inv_iff_renyiCubicPoly_eq_zero`), optimal
Rényi IB frontier and encoder construction (`renyiFrontierTX`, `renyiFrontierTY`,
`renyiFrontier_diag_eq_sum`, `exists_optimal_renyiEncoder`), and the $q \to 1$ Chechik Shannon
Gaussian IB limit (`chechik_limit_one`, `tendsto_renyiFrontierTX_one`,
`tendsto_renyiFrontierTY_one`).

## Source correspondence

* `main.tex` (Section 4 & Appendix C):
  Eqs. `\label{eq:first-order_cond}`–`\label{eq:I_q_ty_u}`, lines 306–433.

## Formalization Notes

None.
-/

public section

open Matrix Real Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_17762

section Stationarity

/-- **Log-determinant directional derivative**: for any positive-semidefinite symmetric matrix $C$,
$\left.\frac{d}{dt}\right|_{t=0} \ln \det(I + (W + t H) C (W + t H)^\top) =
2\,\mathrm{tr}(H^\top W (I + C W^\top W)^{-1} C)$. -/
theorem hasDerivAt_logDet_one_add_quad {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    {C : Matrix ιX ιX ℝ} (hC : C.PosSemidef) (W H : Matrix ιT ιX ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + (W + t • H) * C * (W + t • H)ᵀ).det)
      (2 * (Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C).trace) 0 := by
  open scoped Matrix.Norms.Operator in
  let P := 1 + W * C * Wᵀ; let B₁ := H * C * Wᵀ + W * C * Hᵀ; let B₂ := H * C * Hᵀ
  have hP : P.PosDef := (Matrix.PosDef.one (R := ℝ)).add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same W)
  have hdP : 0 < P.det := hP.det_pos; have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdP.ne'
  have hexp (t : ℝ) : 1 + (W + t • H) * C * (W + t • H)ᵀ = P + t • B₁ + (t ^ 2) • B₂ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    dsimp only [P, B₁, B₂]; rw [smul_add]; abel
  have hφ : HasDerivAt (fun t : ℝ ↦ 1 + (W + t • H) * C * (W + t • H)ᵀ) B₁ 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const B₁).const_add P).congr_deriv (one_smul ℝ B₁)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • B₂) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const B₂).congr_deriv (by simp)
    exact ((h1.add h2).congr_deriv (add_zero B₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hexp)
  have h0_eq : 1 + (W + (0 : ℝ) • H) * C * (W + (0 : ℝ) • H)ᵀ = P := by simp [P]
  have hdet : HasDerivAt (fun t : ℝ ↦ (1 + (W + t • H) * C * (W + t • H)ᵀ).det)
      (P.det * (P⁻¹ * B₁).trace) 0 :=
    ((Matrix.hasFDerivAt_det hP_unit).comp_hasDerivAt_of_eq (0 : ℝ) hφ h0_eq.symm).congr_deriv
      (by rw [smul_apply, smul_eq_mul]; rfl)
  have hlog := (hdet.log (by rw [h0_eq]; exact hdP.ne')).congr_deriv (by rw [h0_eq])
  have hC_symm : Cᵀ = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC.isHermitian.eq
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hP.isHermitian.eq]
  have hcomm_inv : P⁻¹ * W = W * (1 + C * Wᵀ * W)⁻¹ := by
    have hPW : P * W = W * (1 + C * Wᵀ * W) := by
      simp only [P, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    have hdet_eq : (1 + C * Wᵀ * W).det = P.det := by
      simpa [P, Matrix.mul_assoc] using det_one_add_mul_comm (C * Wᵀ) W
    have hdetQ : IsUnit (1 + C * Wᵀ * W).det := hdet_eq.symm ▸ hP_unit
    calc P⁻¹ * W = (P⁻¹ * W) * ((1 + C * Wᵀ * W) * (1 + C * Wᵀ * W)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (1 + C * Wᵀ * W) hdetQ, Matrix.mul_one]
      _ = P⁻¹ * (P * W) * (1 + C * Wᵀ * W)⁻¹ := by simp only [Matrix.mul_assoc, hPW]
      _ = W * (1 + C * Wᵀ * W)⁻¹ := by
          rw [← Matrix.mul_assoc P⁻¹ P W, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
  have htr : (P⁻¹ * B₁).trace = 2 * (Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C).trace := by
    have hm1 : (Hᵀ * P⁻¹) * (W * C) = Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C := by
      calc (Hᵀ * P⁻¹) * (W * C) = Hᵀ * (P⁻¹ * W) * C := by simp only [Matrix.mul_assoc]
        _ = Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C := by rw [hcomm_inv]; simp only [Matrix.mul_assoc]
    have h1 : (P⁻¹ * (H * C * Wᵀ)).trace = (Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C).trace := by
      rw [← Matrix.trace_transpose (P⁻¹ * (H * C * Wᵀ)),
        show (P⁻¹ * (H * C * Wᵀ))ᵀ = (W * C) * (Hᵀ * P⁻¹) by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hC_symm, hPinv_symm]; simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (W * C) (Hᵀ * P⁻¹), hm1]
    have h2 : (P⁻¹ * (W * C * Hᵀ)).trace = (Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C).trace := by
      rw [show P⁻¹ * (W * C * Hᵀ) = ((P⁻¹ * W) * C) * Hᵀ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm ((P⁻¹ * W) * C) Hᵀ,
        show Hᵀ * ((P⁻¹ * W) * C) = Hᵀ * W * (1 + C * Wᵀ * W)⁻¹ * C by
          rw [hcomm_inv]; simp only [Matrix.mul_assoc]]
    change (P⁻¹ * (H * C * Wᵀ + W * C * Hᵀ)).trace = _
    rw [Matrix.mul_add, Matrix.trace_add, h1, h2, two_mul]
  rwa [mul_div_cancel_left₀ _ hdP.ne', htr] at hlog

/-- **Directional derivative of the Rényi IB objective in mixing coordinates**: along
$t \mapsto W + t H$ at $t = 0$, the derivative of
$I_q((W + t H) V X; X) - \beta I_q((W + t H) V X; Y)$ equals
$-\frac{1}{1 - q}\mathrm{tr}(H^\top W \mathcal{M}_q(W) R)$ where $\mathcal{M}_q(W)$ is the
matrix first-order stationarity residual. -/
theorem hasDerivAt_renyiIB_mixing {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    [Fintype ιT] [DecidableEq ιT]
    {q beta : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2) (hq₁ : q ≠ 1)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {V : Matrix ιX ιX ℝ} {lam r : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r)
    (hlam : ∀ i, lam i ∈ Set.Ioc 0 1) (hr : ∀ i, 0 < r i)
    (W H : Matrix ιT ιX ℝ) :
    let qbar := 1 - q; let R := Matrix.diagonal r; let Λ := Matrix.diagonal lam
    let M :=
      (q • (1 + R * (Wᵀ * W))⁻¹ -
        (1 - qbar ^ 2) • (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹) -
      beta • (q • (1 + R * (Wᵀ * W))⁻¹ +
        qbar • (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ -
        (1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ *
          (1 - qbar ^ 2 • (1 - Λ)))
    HasDerivAt
      (fun t : ℝ ↦
        gaussianEncoderRenyiTX q ((W + t • H) * V) S.toBlocks₁₁ -
          beta * gaussianEncoderRenyiTY q ((W + t • H) * V) S)
      ((-1 / qbar) * (Hᵀ * W * M * R).trace) 0 := by
  dsimp only
  set qbar := 1 - q
  set R := Matrix.diagonal r
  set Λ := Matrix.diagonal lam
  have hqb : qbar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hqb2 : qbar ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have hqb_ne : qbar ≠ 0 := sub_ne_zero.mpr hq₁.symm
  set C₁ : Matrix ιX ιX ℝ := R
  set C₂ : Matrix ιX ιX ℝ := (1 - qbar ^ 2) • R
  set C₃ : Matrix ιX ιX ℝ := Λ * R
  set C₄ : Matrix ιX ιX ℝ := (1 - qbar ^ 2 • (1 - Λ)) * R
  have hC₁ : C₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ (hr i).le
  have hC₂ : C₂.PosSemidef := hC₁.smul (by linarith)
  have hC₃ : C₃.PosSemidef := by
    dsimp [C₃, Λ, R]
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ mul_nonneg (hlam i).1.le (hr i).le
  have hdiag4 : (1 : Matrix ιX ιX ℝ) - qbar ^ 2 • (1 - Λ) =
      Matrix.diagonal (fun i ↦ 1 - qbar ^ 2 * (1 - lam i)) := by
    dsimp [Λ]
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub (fun _ ↦ (1 : ℝ)) lam,
      ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    simp [smul_eq_mul]
  have hC₄ : C₄.PosSemidef := by
    dsimp [C₄, R]
    rw [hdiag4, Matrix.diagonal_mul_diagonal]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      have h1lam : 0 ≤ 1 - lam i := sub_nonneg.mpr (hlam i).2
      have h1lam1 : 1 - lam i ≤ 1 := by linarith [(hlam i).1]
      have hfac : 0 ≤ 1 - qbar ^ 2 * (1 - lam i) := by nlinarith
      exact mul_nonneg hfac (hr i).le
  have hdet_pos : ∀ {C : Matrix ιX ιX ℝ} (_ : C.PosSemidef) (M₀ : Matrix ιT ιX ℝ),
      0 < (1 + M₀ * C * M₀ᵀ).det := fun {C} hC M₀ ↦
    ((Matrix.PosDef.one (R := ℝ)).add_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC.mul_mul_conjTranspose_same M₀)).det_pos
  have heq_obj : ∀ t : ℝ,
      gaussianEncoderRenyiTX q ((W + t • H) * V) S.toBlocks₁₁ -
        beta * gaussianEncoderRenyiTY q ((W + t • H) * V) S =
      (-1 / (2 * qbar)) *
        ((q * Real.log (1 + (W + t • H) * C₁ * (W + t • H)ᵀ).det -
            Real.log (1 + (W + t • H) * C₂ * (W + t • H)ᵀ).det) -
          beta * (qbar * Real.log (1 + (W + t • H) * C₃ * (W + t • H)ᵀ).det +
            q * Real.log (1 + (W + t • H) * C₁ * (W + t • H)ᵀ).det -
            Real.log (1 + (W + t • H) * C₄ * (W + t • H)ᵀ).det)) := by
    intro t
    set Wt := W + t • H
    have hC₂_mul : 1 + (1 - qbar ^ 2) • (Wt * R * Wtᵀ) = 1 + Wt * C₂ * Wtᵀ := by
      simp [C₂, Matrix.mul_smul, Matrix.smul_mul]
    have hC₃_mul : 1 + Wt * Λ * R * Wtᵀ = 1 + Wt * C₃ * Wtᵀ := by
      simp [C₃, Matrix.mul_assoc]
    have hC₄_mul : 1 + Wt * (1 - qbar ^ 2 • (1 - Λ)) * R * Wtᵀ = 1 + Wt * C₄ * Wtᵀ := by
      simp [C₄, Matrix.mul_assoc]
    rw [gaussianEncoderRenyiTX_eq_eigenbasis q hV_cov Wt,
      gaussianEncoderRenyiTY_eq_eigenbasis q hS hV_eig hV_cov Wt]
    change (-1 / (2 * qbar)) *
        Real.log (((1 + Wt * C₁ * Wtᵀ).det ^ q) / (1 + (1 - qbar ^ 2) • (Wt * R * Wtᵀ)).det) -
      beta * ((-1 / (2 * qbar)) *
        Real.log ((((1 + Wt * Λ * R * Wtᵀ).det ^ qbar) * ((1 + Wt * C₁ * Wtᵀ).det ^ q)) /
          (1 + Wt * (1 - qbar ^ 2 • (1 - Λ)) * R * Wtᵀ).det)) = _
    rw [hC₂_mul, hC₃_mul, hC₄_mul,
      Real.log_div (Real.rpow_pos_of_pos (hdet_pos hC₁ Wt) _).ne' (hdet_pos hC₂ Wt).ne',
      Real.log_rpow (hdet_pos hC₁ Wt),
      Real.log_div (mul_pos (Real.rpow_pos_of_pos (hdet_pos hC₃ Wt) _)
        (Real.rpow_pos_of_pos (hdet_pos hC₁ Wt) _)).ne' (hdet_pos hC₄ Wt).ne',
      Real.log_mul (Real.rpow_pos_of_pos (hdet_pos hC₃ Wt) _).ne'
        (Real.rpow_pos_of_pos (hdet_pos hC₁ Wt) _).ne',
      Real.log_rpow (hdet_pos hC₃ Wt), Real.log_rpow (hdet_pos hC₁ Wt)]
    ring
  have hd1 := hasDerivAt_logDet_one_add_quad hC₁ W H
  have hd2 := hasDerivAt_logDet_one_add_quad hC₂ W H
  have hd3 := hasDerivAt_logDet_one_add_quad hC₃ W H
  have hd4 := hasDerivAt_logDet_one_add_quad hC₄ W H
  have hcomb := (((hd1.const_mul q).sub hd2).sub
    (((hd3.const_mul qbar).add (hd1.const_mul q)).sub hd4 |>.const_mul beta)).const_mul
    (-1 / (2 * qbar))
  refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall heq_obj)
  have htr1 : (Hᵀ * W * (1 + C₁ * Wᵀ * W)⁻¹ * C₁).trace =
      (Hᵀ * W * (1 + R * (Wᵀ * W))⁻¹ * R).trace := by
    dsimp only [C₁]; rw [Matrix.mul_assoc R Wᵀ W]
  have htr2 : (Hᵀ * W * (1 + C₂ * Wᵀ * W)⁻¹ * C₂).trace =
      (1 - qbar ^ 2) * (Hᵀ * W * (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹ * R).trace := by
    dsimp only [C₂]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc R Wᵀ W, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
  have htr3 : (Hᵀ * W * (1 + C₃ * Wᵀ * W)⁻¹ * C₃).trace =
      (Hᵀ * W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R).trace := by
    congr 1; simp only [C₃, Matrix.mul_assoc]
  have htr4 : (Hᵀ * W * (1 + C₄ * Wᵀ * W)⁻¹ * C₄).trace =
      (Hᵀ * W * ((1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ *
        (1 - qbar ^ 2 • (1 - Λ))) * R).trace := by
    congr 1; simp only [C₄, Matrix.mul_assoc]
  rw [htr1, htr2, htr3, htr4]
  set T₁ := (Hᵀ * W * (1 + R * (Wᵀ * W))⁻¹ * R).trace
  set T₂ := (1 - qbar ^ 2) * (Hᵀ * W * (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹ * R).trace
  set T₃ := (Hᵀ * W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R).trace
  set T₄ := (Hᵀ * W * ((1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ *
    (1 - qbar ^ 2 • (1 - Λ))) * R).trace
  have hT_lin : (Hᵀ * W *
      ((q • (1 + R * (Wᵀ * W))⁻¹ -
        (1 - qbar ^ 2) • (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹) -
      beta • (q • (1 + R * (Wᵀ * W))⁻¹ +
        qbar • (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ -
        (1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ *
          (1 - qbar ^ 2 • (1 - Λ)))) * R).trace =
      (q * T₁ - T₂) - beta * (qbar * T₃ + q * T₁ - T₄) := by
    have h1 : (Hᵀ * W * (q • (1 + R * (Wᵀ * W))⁻¹ -
        (1 - qbar ^ 2) • (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹) * R).trace = q * T₁ - T₂ := by
      rw [Matrix.mul_sub (Hᵀ * W), Matrix.sub_mul _ _ R, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : (Hᵀ * W * (beta • (q • (1 + R * (Wᵀ * W))⁻¹ +
        qbar • (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ -
        (1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ *
          (1 - qbar ^ 2 • (1 - Λ)))) * R).trace =
        beta * (qbar * T₃ + q * T₁ - T₄) := by
      rw [Matrix.mul_smul (Hᵀ * W) beta, Matrix.smul_mul beta _ R, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sub (Hᵀ * W), Matrix.sub_mul _ _ R, Matrix.trace_sub,
        Matrix.mul_add (Hᵀ * W), Matrix.add_mul _ _ R, Matrix.trace_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.smul_mul qbar, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      dsimp only [T₁, T₃, T₄]
      ring
    rw [Matrix.mul_sub (Hᵀ * W), Matrix.sub_mul _ _ R, Matrix.trace_sub, h1, h2]
  rw [hT_lin]
  field_simp [hqb_ne]

/-- **Matrix first-order stationarity equivalence**: for invertible square mixing matrix $W$,
positive diagonal covariance $R = \mathrm{diag}(r_i)$ ($r_i > 0$), and $q \ne 1$, the directional
derivative $-\frac{1}{1 - q}\mathrm{tr}(H^\top W \mathcal{M} R)$ vanishes for every perturbation
$H$ if and only if $\mathcal{M} = 0$ (yielding the matrix first-order stationarity equation). -/
theorem renyiFirstOrder_stationarity_iff {ιX : Type*} [Fintype ιX] [DecidableEq ιX]
    {q : ℝ} (hq₁ : q ≠ 1) {W M : Matrix ιX ιX ℝ} (hW : IsUnit W.det)
    {r : ιX → ℝ} (hr : ∀ i, 0 < r i) :
    (∀ H : Matrix ιX ιX ℝ,
      (-1 / (1 - q)) * (Hᵀ * W * M * Matrix.diagonal r).trace = 0) ↔ M = 0 := by
  have hqb_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hpref_ne : (-1 / (1 - q)) ≠ 0 := div_ne_zero (by norm_num) hqb_ne
  refine ⟨fun hall ↦ ?_, fun hM H ↦ by simp [hM]⟩
  have hR_det : IsUnit (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hr i).ne')
  have hW_inv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW
  have hR_inv : Matrix.diagonal r * (Matrix.diagonal r)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Matrix.diagonal r) hR_det
  let H₀ : Matrix ιX ιX ℝ := ((Matrix.diagonal r)⁻¹ * Mᵀ * W⁻¹)ᵀ
  have htr0 : (H₀ᵀ * W * M * Matrix.diagonal r).trace = 0 := by
    have h0 := hall H₀
    exact (mul_eq_zero.mp h0).resolve_left hpref_ne
  have hprod : H₀ᵀ * W * M * Matrix.diagonal r =
      (Matrix.diagonal r)⁻¹ * ((Mᵀ * M) * Matrix.diagonal r) := by
    dsimp [H₀]
    rw [Matrix.transpose_transpose]
    calc (Matrix.diagonal r)⁻¹ * Mᵀ * W⁻¹ * W * M * Matrix.diagonal r
        = (Matrix.diagonal r)⁻¹ * (Mᵀ * (W⁻¹ * W) * M * Matrix.diagonal r) := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal r)⁻¹ * ((Mᵀ * M) * Matrix.diagonal r) := by
          rw [hW_inv, Matrix.mul_one]
  rw [hprod, Matrix.trace_mul_comm (Matrix.diagonal r)⁻¹ ((Mᵀ * M) * Matrix.diagonal r),
    Matrix.mul_assoc (Mᵀ * M), hR_inv, Matrix.mul_one] at htr0
  ext i j
  rw [Matrix.zero_apply]
  have hsum : ∑ a : ιX, ∑ b : ιX, M b a ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using htr0
  have ha : ∑ b : ιX, M b j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (M b a)).mp hsum j (Finset.mem_univ j)
  have hb : M i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M b j)).mp ha i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hb

private lemma renyiModeGain_factors_pos {q u lam : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    0 < 1 + u * lam ∧ 0 < 1 + (1 - (1 - q) ^ 2) * u ∧
    0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u ∧ 0 < 1 + (1 + (1 - q)) * u ∧
    0 < 1 + (1 + (1 - q) * (1 - lam)) * u := by
  have hqb_lo : -1 ≤ 1 - q := by linarith [hq.2]
  have hqb_hi : 1 - q ≤ 1 := by linarith [hq.1]
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  have hprod_le := mul_le_of_le_one_left (show 0 ≤ 1 - lam by linarith [hlam.2]) hqb2
  have hprod_ge : -(1 - lam) ≤ (1 - q) * (1 - lam) := by nlinarith [hlam.2]
  exact ⟨by nlinarith [hlam.1], by nlinarith, by nlinarith [hlam.1],
    by nlinarith, by nlinarith [hlam.1]⟩

private lemma renyiModeGain_rational_eq {q u lam : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    let qbar := 1 - q
    renyiModeGain q u lam =
      ((1 - lam) * (1 + (1 + qbar * (1 - lam)) * u) * (1 + (1 - qbar ^ 2) * u)) /
        ((1 + lam * u) * (1 + (1 - qbar ^ 2 * (1 - lam)) * u) * (1 + (1 + qbar) * u)) := by
  dsimp only; rcases renyiModeGain_factors_pos hq hlam hu with ⟨_, hd1, hd2, hd3, _⟩
  have hd4 : 0 < 1 + lam * u := by linarith [hlam.1]
  rw [renyiModeGain_def]; dsimp only
  rw [show 1 + (1 - q) * (1 + (1 - q)) * (1 - lam) * u / (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) =
      (1 + (1 + (1 - q) * (1 - lam)) * u) / (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) by
        rw [eq_div_iff hd2.ne', add_mul, div_mul_cancel₀ _ hd2.ne']; ring,
    show 1 + (1 - q) * (1 + (1 - q)) * u / (1 + (1 - (1 - q) ^ 2) * u) =
      (1 + (1 + (1 - q)) * u) / (1 + (1 - (1 - q) ^ 2) * u) by
        rw [eq_div_iff hd1.ne', add_mul, div_mul_cancel₀ _ hd1.ne']; ring]
  field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne']

private lemma mode_firstOrder_mode_iff {q beta u lam : ℝ}
    (hq : q ∈ Set.Ioo 0 1 ∪ Set.Ioc 1 2) (hbeta : 0 < beta)
    (hlam : lam ∈ Set.Ioo 0 1) (hu : 0 < u) :
    let qbar := 1 - q
    q * (1 + u)⁻¹ - (1 - qbar ^ 2) * (1 + (1 - qbar ^ 2) * u)⁻¹ =
      beta * (q * (1 + u)⁻¹ + qbar * (1 + lam * u)⁻¹ * lam -
        (1 + (1 - qbar ^ 2 * (1 - lam)) * u)⁻¹ * (1 - qbar ^ 2 * (1 - lam))) ↔
    beta⁻¹ = renyiModeGain q u lam := by
  dsimp only
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 2 := by
    rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hqb_ne : 1 - q ≠ 0 := by rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> linarith
  have hq_ne : q ≠ 0 := by rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> linarith
  rcases renyiModeGain_factors_pos hq_icc hlam hu.le with ⟨_, hd1, hd3, hd4, _⟩
  have hd0 : 0 < 1 + u := by linarith
  have hd2 : 0 < 1 + lam * u := by linarith [hlam.1]
  rw [renyiModeGain_rational_eq hq_icc hlam hu.le]
  have ha := inv_mul_cancel₀ hd0.ne'; have hb := inv_mul_cancel₀ hd1.ne'
  have hc := inv_mul_cancel₀ hd2.ne'; have hd := inv_mul_cancel₀ hd3.ne'
  rw [show q * (1 + u)⁻¹ - (1 - (1 - q) ^ 2) * (1 + (1 - (1 - q) ^ 2) * u)⁻¹ =
      (-(1 - q) * q * (1 + (1 + (1 - q)) * u)) / ((1 + u) * (1 + (1 - (1 - q) ^ 2) * u)) by
        rw [eq_div_iff (mul_ne_zero hd0.ne' hd1.ne')]
        linear_combination q * (1 + (1 - (1 - q) ^ 2) * u) * ha - (1 - (1 - q) ^ 2) * (1 + u) * hb,
    show q * (1 + u)⁻¹ + (1 - q) * (1 + lam * u)⁻¹ * lam -
      (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)⁻¹ * (1 - (1 - q) ^ 2 * (1 - lam)) =
      (-(1 - q) * q * (1 - lam) * (1 + (1 + (1 - q) * (1 - lam)) * u)) /
        ((1 + u) * (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) by
        rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd0.ne' hd2.ne') hd3.ne')]
        linear_combination
          q * ((1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) * ha +
          (1 - q) * lam * ((1 + u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) * hc -
          (1 - (1 - q) ^ 2 * (1 - lam)) * ((1 + u) * (1 + lam * u)) * hd,
    mul_div_assoc', div_eq_div_iff (mul_ne_zero hd0.ne' hd1.ne')
      (mul_ne_zero (mul_ne_zero hd0.ne' hd2.ne') hd3.ne'),
    eq_div_iff (mul_ne_zero (mul_ne_zero hd2.ne' hd3.ne') hd4.ne'),
    inv_mul_eq_iff_eq_mul₀ hbeta.ne']
  exact ⟨fun h ↦ mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hqb_ne) hq_ne) hd0.ne') (by linear_combination h),
    fun h ↦ by linear_combination -(1 - q) * q * (1 + u) * h⟩

private lemma inv_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
  exact mul_inv_cancel₀ (hd i)

/-- **First-order stationarity & diagonal mode decoupling**: when
$R W^\top W = \mathrm{diag}(u_1, u_2, \dots)$ with $u_i > 0$, the matrix first-order stationarity
equation holds if and only if $\beta^{-1} = g_q(u_i, \lambda_i)$ for every mode $i$. -/
theorem renyiFirstOrder_diag_iff {ιX ιT : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιT]
    {q beta : ℝ} (hq : q ∈ Set.Ioo 0 1 ∪ Set.Ioc 1 2) (hbeta : 0 < beta)
    {lam r u : ιX → ℝ} (hlam : ∀ i, lam i ∈ Set.Ioo 0 1)
    (hu : ∀ i, 0 < u i) {W : Matrix ιT ιX ℝ}
    (hdiag : Matrix.diagonal r * (Wᵀ * W) = Matrix.diagonal u) :
    let qbar := 1 - q; let R := Matrix.diagonal r; let Λ := Matrix.diagonal lam
    q • (1 + R * (Wᵀ * W))⁻¹ - (1 - qbar ^ 2) • (1 + (1 - qbar ^ 2) • (R * (Wᵀ * W)))⁻¹ =
      beta • (q • (1 + R * (Wᵀ * W))⁻¹ + qbar • (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ -
        (1 + (1 - qbar ^ 2 • (1 - Λ)) * R * (Wᵀ * W))⁻¹ * (1 - qbar ^ 2 • (1 - Λ))) ↔
    ∀ i, beta⁻¹ = renyiModeGain q (u i) (lam i) := by
  dsimp only
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 2 := by
    rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [smul_mul_assoc,
    show (1 + Matrix.diagonal r * (Wᵀ * W))⁻¹ = Matrix.diagonal (fun i ↦ (1 + u i)⁻¹) by
      rw [hdiag, ← Matrix.diagonal_one, Matrix.diagonal_add,
        inv_diagonal_real (fun i ↦ by linarith [hu i])],
    show (1 + (1 - (1 - q) ^ 2) • (Matrix.diagonal r * (Wᵀ * W)))⁻¹ =
        Matrix.diagonal (fun i ↦ (1 + (1 - (1 - q) ^ 2) * u i)⁻¹) by
      rw [hdiag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
        inv_diagonal_real (fun i ↦ by simpa [smul_eq_mul] using
          (renyiModeGain_factors_pos hq_icc (hlam i) (hu i).le).2.1.ne')]; simp [smul_eq_mul],
    show (1 + Matrix.diagonal lam * Matrix.diagonal r * (Wᵀ * W))⁻¹ * Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ (1 + lam i * u i)⁻¹ * lam i) by
      rw [Matrix.mul_assoc (Matrix.diagonal lam), hdiag, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one, Matrix.diagonal_add,
        inv_diagonal_real (fun i ↦ by linarith [(hlam i).1, mul_pos (hlam i).1 (hu i)]),
        Matrix.diagonal_mul_diagonal],
    show (1 + (1 - (1 - q) ^ 2 • (1 - Matrix.diagonal lam)) *
          Matrix.diagonal r * (Wᵀ * W))⁻¹ * (1 - (1 - q) ^ 2 • (1 - Matrix.diagonal lam)) =
        Matrix.diagonal (fun i ↦
          (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i)⁻¹ * (1 - (1 - q) ^ 2 * (1 - lam i))) by
      rw [show (1 : Matrix ιX ιX ℝ) - (1 - q) ^ 2 • (1 - Matrix.diagonal lam) =
          Matrix.diagonal (fun i ↦ 1 - (1 - q) ^ 2 * (1 - lam i)) by
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub (fun _ ↦ (1 : ℝ)) lam,
          ← Matrix.diagonal_smul, Matrix.diagonal_sub]; simp [smul_eq_mul],
        Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one, Matrix.diagonal_add, inv_diagonal_real (fun i ↦
          (renyiModeGain_factors_pos hq_icc (hlam i) (hu i).le).2.2.1.ne'),
        Matrix.diagonal_mul_diagonal],
    show q • Matrix.diagonal (fun i ↦ (1 + u i)⁻¹) -
        (1 - (1 - q) ^ 2) • Matrix.diagonal (fun i ↦ (1 + (1 - (1 - q) ^ 2) * u i)⁻¹) =
      Matrix.diagonal (fun i ↦
        q * (1 + u i)⁻¹ - (1 - (1 - q) ^ 2) * (1 + (1 - (1 - q) ^ 2) * u i)⁻¹) by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_sub]; simp [smul_eq_mul],
    show beta • (q • Matrix.diagonal (fun i ↦ (1 + u i)⁻¹) +
        (1 - q) • Matrix.diagonal (fun i ↦ (1 + lam i * u i)⁻¹ * lam i) -
        Matrix.diagonal (fun i ↦
          (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i)⁻¹ * (1 - (1 - q) ^ 2 * (1 - lam i)))) =
      Matrix.diagonal (fun i ↦ beta * (q * (1 + u i)⁻¹ + (1 - q) * (1 + lam i * u i)⁻¹ * lam i -
        (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i)⁻¹ * (1 - (1 - q) ^ 2 * (1 - lam i)))) by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add,
        Matrix.diagonal_sub, ← Matrix.diagonal_smul]; congr 1; funext i; dsimp; ring]
  refine ⟨fun heq i ↦ ?_, fun hmodes ↦ ?_⟩
  · have hi := congr_fun (congr_fun heq i) i; simp only [Matrix.diagonal_apply_eq] at hi
    exact (mode_firstOrder_mode_iff hq hbeta (hlam i) (hu i)).mp hi
  · congr 1; funext i; exact (mode_firstOrder_mode_iff hq hbeta (hlam i) (hu i)).mpr (hmodes i)

end Stationarity

section ModeAnalysis

/-- **Positivity of the Rényi mode gain** $g_q(u, \lambda) > 0$ for $q \in [0, 2]$,
$\lambda \in (0, 1)$, and $u \ge 0$. -/
theorem renyiModeGain_pos {q u lam : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) (hu : 0 ≤ u) : 0 < renyiModeGain q u lam := by
  rw [renyiModeGain_rational_eq hq hlam hu]
  rcases renyiModeGain_factors_pos hq hlam hu with ⟨_, hd1, hd2, hd3, hn1⟩
  have hd4 : 0 < 1 + lam * u := by linarith [hlam.1]
  have h1 : 0 < 1 - lam := by linarith [hlam.2]
  positivity

private lemma quad_cubic_cross_diff (n1 n2 d1 d2 d3 u₁ u₂ : ℝ) :
    (1 + n1 * u₁ + n2 * u₁ ^ 2) * (1 + d1 * u₂ + d2 * u₂ ^ 2 + d3 * u₂ ^ 3) -
      (1 + n1 * u₂ + n2 * u₂ ^ 2) * (1 + d1 * u₁ + d2 * u₁ ^ 2 + d3 * u₁ ^ 3) =
    (u₂ - u₁) * ((d1 - n1) + (d2 - n2) * (u₁ + u₂) + d3 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) +
      (n1 * d2 - n2 * d1) * (u₁ * u₂) + (n1 * d3) * (u₁ * u₂ * (u₁ + u₂)) +
      (n2 * d3) * (u₁ ^ 2 * u₂ ^ 2)) := by ring

private lemma renyiModeGain_coeff_nonneg {qbar lam : ℝ}
    (hqb : qbar ∈ Set.Icc (-1 : ℝ) 1) (hlam : lam ∈ Set.Ioo 0 1) :
    let n1 := (1 + qbar * (1 - lam)) + (1 - qbar ^ 2)
    let n2 := (1 + qbar * (1 - lam)) * (1 - qbar ^ 2)
    let d1 := lam + (1 - qbar ^ 2 * (1 - lam)) + (1 + qbar)
    let d2 := lam * (1 - qbar ^ 2 * (1 - lam)) + lam * (1 + qbar) +
        (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar)
    let d3 := lam * (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar)
    0 < d1 - n1 ∧ 0 ≤ d2 - n2 ∧ 0 ≤ d3 ∧ 0 ≤ n1 * d2 - n2 * d1 ∧ 0 ≤ n1 ∧ 0 ≤ n2 := by
  dsimp only
  have hqb2 : qbar ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have h1lam : 0 < 1 - lam := by linarith [hlam.2]
  have hs_nonneg : 0 ≤ 1 + qbar := by linarith [hqb.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, mul_nonneg (by nlinarith [hqb.1, hlam.1, hlam.2]) (by linarith)⟩
  · rw [show lam + (1 - qbar ^ 2 * (1 - lam)) + (1 + qbar) -
      ((1 + qbar * (1 - lam)) + (1 - qbar ^ 2)) = lam * (1 + qbar + qbar ^ 2) by ring]
    exact mul_pos hlam.1 (by nlinarith)
  · rw [show lam * (1 - qbar ^ 2 * (1 - lam)) + lam * (1 + qbar) +
      (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar) - (1 + qbar * (1 - lam)) * (1 - qbar ^ 2) =
      lam * (2 + 2 * qbar + lam * qbar ^ 2) by ring]
    exact mul_nonneg hlam.1.le (by nlinarith [hqb.1, hlam.1])
  · rw [show lam * (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar) =
      lam * (1 + qbar) * (1 - (1 - lam) * qbar ^ 2) by ring]
    exact mul_nonneg (mul_nonneg hlam.1.le hs_nonneg) (by nlinarith [hlam.1, hlam.2])
  · rw [show ((1 + qbar * (1 - lam)) + (1 - qbar ^ 2)) *
      (lam * (1 - qbar ^ 2 * (1 - lam)) + lam * (1 + qbar) +
        (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar)) -
      ((1 + qbar * (1 - lam)) * (1 - qbar ^ 2)) *
        (lam + (1 - qbar ^ 2 * (1 - lam)) + (1 + qbar)) =
      lam * ((1 - lam) * (1 + qbar) ^ 2 * ((1 - qbar) ^ 2 * (2 + qbar) + (1 + qbar)) +
        3 * lam * (1 - lam) * (1 + qbar) +
        lam ^ 2 * ((1 + qbar) * (2 + qbar - qbar ^ 2) + 1)) by ring]
    exact mul_nonneg hlam.1.le (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg h1lam.le (sq_nonneg _))
        (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hqb.1])) hs_nonneg))
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam.1.le) h1lam.le) hs_nonneg))
      (mul_nonneg (sq_nonneg _)
        (add_nonneg (mul_nonneg hs_nonneg (by nlinarith [hqb.1, hqb.2])) zero_le_one)))
  · rw [show (1 + qbar * (1 - lam)) + (1 - qbar ^ 2) = 2 + qbar * (1 - lam) - qbar ^ 2 by ring]
    nlinarith [hqb.1, hqb.2, hlam.1, hlam.2]

/-- **Strict antitonicity of the Rényi mode gain**: for $q \in [0, 2]$ and $\lambda \in (0, 1)$,
$u \mapsto g_q(u, \lambda)$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_renyiModeGain {q lam : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) : StrictAntiOn (fun u ↦ renyiModeGain q u lam) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt; change renyiModeGain q u₂ lam < renyiModeGain q u₁ lam
  rw [renyiModeGain_rational_eq hq hlam hu₁, renyiModeGain_rational_eq hq hlam hu₂]
  rcases renyiModeGain_factors_pos hq hlam hu₁ with ⟨_, _, hb₁, hc₁, _⟩
  rcases renyiModeGain_factors_pos hq hlam hu₂ with ⟨_, _, hb₂, hc₂, _⟩
  let qbar := 1 - q
  have hqb : qbar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [div_lt_div_iff₀ (mul_pos (mul_pos (by linarith [hlam.1]) hb₂) hc₂)
    (mul_pos (mul_pos (by linarith [hlam.1]) hb₁) hc₁)]
  rcases renyiModeGain_coeff_nonneg hqb hlam with
    ⟨hc0, hc1, hd3_nonneg, hc3, hn1_nonneg, hn2_nonneg⟩
  let n1 := (1 + qbar * (1 - lam)) + (1 - qbar ^ 2)
  let n2 := (1 + qbar * (1 - lam)) * (1 - qbar ^ 2)
  let d1 := lam + (1 - qbar ^ 2 * (1 - lam)) + (1 + qbar)
  let d2 := lam * (1 - qbar ^ 2 * (1 - lam)) + lam * (1 + qbar) +
      (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar)
  let d3 := lam * (1 - qbar ^ 2 * (1 - lam)) * (1 + qbar)
  have hN (u : ℝ) : (1 + (1 + qbar * (1 - lam)) * u) * (1 + (1 - qbar ^ 2) * u) =
      1 + n1 * u + n2 * u ^ 2 := by dsimp only [n1, n2]; ring
  have hD (u : ℝ) : (1 + lam * u) * (1 + (1 - qbar ^ 2 * (1 - lam)) * u) * (1 + (1 + qbar) * u) =
      1 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3 := by dsimp only [d1, d2, d3]; ring
  have hsum_pos : 0 < (d1 - n1) + (d2 - n2) * (u₁ + u₂) + d3 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) +
      (n1 * d2 - n2 * d1) * (u₁ * u₂) + (n1 * d3) * (u₁ * u₂ * (u₁ + u₂)) +
      (n2 * d3) * (u₁ ^ 2 * u₂ ^ 2) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc0
        (mul_nonneg hc1 (add_nonneg hu₁ hu₂)))
        (mul_nonneg hd3_nonneg
          (add_nonneg (add_nonneg (sq_nonneg u₁) (mul_nonneg hu₁ hu₂)) (sq_nonneg u₂))))
        (mul_nonneg hc3 (mul_nonneg hu₁ hu₂)))
        (mul_nonneg (mul_nonneg hn1_nonneg hd3_nonneg)
          (mul_nonneg (mul_nonneg hu₁ hu₂) (add_nonneg hu₁ hu₂))))
        (mul_nonneg (mul_nonneg hn2_nonneg hd3_nonneg) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hdiff_pos : 0 < ((1 + (1 + qbar * (1 - lam)) * u₁) * (1 + (1 - qbar ^ 2) * u₁)) *
      ((1 + lam * u₂) * (1 + (1 - qbar ^ 2 * (1 - lam)) * u₂) * (1 + (1 + qbar) * u₂)) -
      ((1 + (1 + qbar * (1 - lam)) * u₂) * (1 + (1 - qbar ^ 2) * u₂)) *
      ((1 + lam * u₁) * (1 + (1 - qbar ^ 2 * (1 - lam)) * u₁) * (1 + (1 + qbar) * u₁)) := by
    rw [hN u₁, hN u₂, hD u₁, hD u₂, quad_cubic_cross_diff]; exact mul_pos (sub_pos.mpr hlt) hsum_pos
  have hmul := mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (show 0 < 1 - lam by linarith [hlam.2])
  dsimp only [qbar] at hmul ⊢; simp only [mul_assoc] at hmul ⊢; exact hmul

/-- **Asymptotic decay of the Rényi mode gain**: $\lim_{u \to \infty} g_q(u, \lambda) = 0$ for all
$q \in [0, 2]$ and $\lambda \in (0, 1)$. -/
theorem tendsto_renyiModeGain_atTop {q lam : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) : Tendsto (fun u ↦ renyiModeGain q u lam) atTop (nhds 0) := by
  have hqb : (1 - q) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have hbound : ∀ᶠ u : ℝ in atTop, 0 ≤ renyiModeGain q u lam ∧
      renyiModeGain q u lam ≤ ((1 - lam) * (4 / lam)) / (1 + u * lam) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine ⟨(renyiModeGain_pos hq hlam hu).le, ?_⟩
    rw [renyiModeGain_rational_eq hq hlam hu]
    rcases renyiModeGain_factors_pos hq hlam hu with ⟨hd1, _, hd2, hd3, _⟩
    have h1lam : 0 < 1 - lam := by linarith [hlam.2]
    have hf1 : (1 + (1 + (1 - q) * (1 - lam)) * u) /
        (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) ≤ 2 / lam := by
      rw [div_le_div_iff₀ hd2 hlam.1]
      have hu1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h1lam.le hqb2) hu
      have hu2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h1lam.le hqb.2) hu
      nlinarith [hlam.1, hlam.2]
    have hf2 : (1 + (1 - (1 - q) ^ 2) * u) / (1 + (1 + (1 - q)) * u) ≤ 2 := by
      rw [div_le_iff₀ hd3]; nlinarith [hqb.1, hqb.2]
    have hmul : ((1 + (1 + (1 - q) * (1 - lam)) * u) / (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) *
        ((1 + (1 - (1 - q) ^ 2) * u) / (1 + (1 + (1 - q)) * u)) ≤ 4 / lam := by
      have hm := mul_le_mul hf1 hf2 (div_nonneg (by nlinarith) hd3.le)
        (div_nonneg zero_le_two hlam.1.le)
      rwa [show (2 / lam) * 2 = 4 / lam by ring] at hm
    rw [show ((1 - lam) * (1 + (1 + (1 - q) * (1 - lam)) * u) * (1 + (1 - (1 - q) ^ 2) * u)) /
          ((1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 + (1 - q)) * u)) =
        ((1 - lam) * (((1 + (1 + (1 - q) * (1 - lam)) * u) /
          (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) *
          ((1 + (1 - (1 - q) ^ 2) * u) / (1 + (1 + (1 - q)) * u)))) / (1 + u * lam) by
      field_simp [hd1.ne', hd2.ne', hd3.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul h1lam.le) hd1.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_mul_const hlam.1)))
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Phase transition & unique active mode weight**: for $q \in [0, 2]$, $\lambda \in (0, 1)$, and
$\beta > 0$, there exists a unique $u > 0$ satisfying $\beta^{-1} = g_q(u, \lambda)$ if and only if
$\beta > \beta_c(\lambda) = (1 - \lambda)^{-1}$. -/
theorem existsUnique_renyiOptWeight {q lam beta : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioo 0 1) (hbeta : 0 < beta) :
    (∃! u : ℝ, 0 < u ∧ beta⁻¹ = renyiModeGain q u lam) ↔ criticalBeta lam < beta := by
  have h1lam : 0 < 1 - lam := by linarith [hlam.2]
  have hanti := strictAntiOn_renyiModeGain hq hlam
  constructor
  · rintro ⟨u, ⟨hu_pos, hu_eq⟩, _⟩
    have hlt := hanti (Set.mem_Ici.mpr le_rfl) hu_pos.le hu_pos
    dsimp only at hlt; rw [renyiModeGain_zero, ← hu_eq] at hlt
    rwa [criticalBeta_def, inv_lt_comm₀ h1lam hbeta]
  · intro hcrit
    have h0_gt : beta⁻¹ < renyiModeGain q 0 lam := by
      rw [criticalBeta_def, inv_lt_comm₀ h1lam hbeta] at hcrit; simpa [renyiModeGain_zero]
    have hev : ∀ᶠ u : ℝ in atTop, renyiModeGain q u lam < beta⁻¹ :=
      (tendsto_renyiModeGain_atTop hq hlam).eventually (gt_mem_nhds (inv_pos.mpr hbeta))
    rcases (hev.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨M, hM_lt, hM_pos⟩
    have hcont : ContinuousOn (fun u ↦ renyiModeGain q u lam) (Set.Icc 0 M) := by
      intro u hu; rcases renyiModeGain_factors_pos hq hlam hu.1 with ⟨hd1, hd3, hd2, hd4_num, _⟩
      have hd4 : 1 + (1 - q) * (1 + (1 - q)) * u / (1 + (1 - (1 - q) ^ 2) * u) ≠ 0 := by
        rw [show 1 + (1 - q) * (1 + (1 - q)) * u / (1 + (1 - (1 - q) ^ 2) * u) =
          (1 + (1 + (1 - q)) * u) / (1 + (1 - (1 - q) ^ 2) * u) by
            rw [eq_div_iff hd3.ne', add_mul, div_mul_cancel₀ _ hd3.ne']; ring]
        exact div_ne_zero hd4_num.ne' hd3.ne'
      simp_rw [renyiModeGain_def]
      fun_prop (disch := first | exact hd1.ne' | exact hd2.ne' | exact hd3.ne' | exact hd4)
    rcases intermediate_value_Icc' hM_pos.le hcont ⟨hM_lt.le, h0_gt.le⟩ with ⟨u, hu_icc, hu_eq⟩
    have hu_eq' : renyiModeGain q u lam = beta⁻¹ := hu_eq
    have hu_pos : 0 < u := lt_of_le_of_ne hu_icc.1 (fun h0 ↦ h0_gt.ne' (h0 ▸ hu_eq'))
    exact ⟨u, ⟨hu_pos, hu_eq'.symm⟩, fun v ⟨hv_pos, hv_eq⟩ ↦
      hanti.injOn hv_pos.le hu_pos.le (hv_eq.symm.trans hu_eq'.symm)⟩

/-- **Equivalent cubic polynomial equation**: for $q \in [0, 2]$, $\lambda \in (0, 1)$, $\beta > 0$,
and $u \ge 0$, $\beta^{-1} = g_q(u, \lambda)$ holds if and only if $a u^3 + b u^2 + c u + d = 0$. -/
theorem renyiModeGain_eq_inv_iff_renyiCubicPoly_eq_zero {q beta lam u : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 2) (hlam : lam ∈ Set.Ioo 0 1) (hbeta : 0 < beta) (hu : 0 ≤ u) :
    beta⁻¹ = renyiModeGain q u lam ↔ renyiCubicPoly q beta lam u = 0 := by
  rw [renyiModeGain_rational_eq hq hlam hu, renyiCubicPoly_def]
  rcases renyiModeGain_factors_pos hq hlam hu with ⟨_, _, hd2, hd3, _⟩
  have hd : 0 < (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) *
      (1 + (1 + (1 - q)) * u) := mul_pos (mul_pos (by linarith [hlam.1]) hd2) hd3
  rw [← show (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 + (1 - q)) * u) -
        beta * ((1 - lam) * (1 + (1 + (1 - q) * (1 - lam)) * u) * (1 + (1 - (1 - q) ^ 2) * u)) =
      lam * (1 + (1 - q)) * (1 - (1 - lam) * (1 - q) ^ 2) * u ^ 3 +
        (lam * (2 + 2 * (1 - q) + lam * (1 - q) ^ 2) +
          (1 - beta * (1 - lam)) * (1 + (1 - q)) *
            (1 - lam * (1 - q) - (1 - lam) * (1 - q) ^ 2)) * u ^ 2 +
        (lam * (1 + (1 - q) + (1 - q) ^ 2) +
          (1 - beta * (1 - lam)) * (2 + (1 - lam) * (1 - q) - (1 - q) ^ 2)) * u +
        (1 - beta * (1 - lam)) by ring,
    sub_eq_zero, eq_div_iff hd.ne', inv_mul_eq_iff_eq_mul₀ hbeta.ne']

/-- Optimal Rényi IB extracted information $I_q(T; X)$ summed over active eigenmodes
($\lambda_i < 1$ and $\beta > \beta_c^{(i)}$). -/
noncomputable def renyiFrontierTX {ιX : Type*} [Fintype ιX]
    (q beta : ℝ) (lam u : ιX → ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) *
    ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
      Real.log (((1 + u i) ^ q) / (1 + (1 - qbar ^ 2) * u i))

/-- Definitional unfolding of `renyiFrontierTX`. -/
theorem renyiFrontierTX_def {ιX : Type*} [Fintype ιX]
    (q beta : ℝ) (lam u : ιX → ℝ) :
    renyiFrontierTX q beta lam u = let qbar := 1 - q
      (-1 / (2 * qbar)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          Real.log (((1 + u i) ^ q) / (1 + (1 - qbar ^ 2) * u i)) := by rfl

/-- Optimal Rényi IB relevant information $I_q(T; Y)$ summed over active eigenmodes
($\lambda_i < 1$ and $\beta > \beta_c^{(i)}$). -/
noncomputable def renyiFrontierTY {ιX : Type*} [Fintype ιX]
    (q beta : ℝ) (lam u : ιX → ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) *
    ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
      Real.log ((((1 + lam i * u i) ^ qbar) * ((1 + u i) ^ q)) /
        (1 + (1 - qbar ^ 2 * (1 - lam i)) * u i))

/-- Definitional unfolding of `renyiFrontierTY`. -/
theorem renyiFrontierTY_def {ιX : Type*} [Fintype ιX]
    (q beta : ℝ) (lam u : ιX → ℝ) :
    renyiFrontierTY q beta lam u = let qbar := 1 - q
      (-1 / (2 * qbar)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          Real.log ((((1 + lam i * u i) ^ qbar) * ((1 + u i) ^ q)) /
            (1 + (1 - qbar ^ 2 * (1 - lam i)) * u i)) := by rfl

private lemma log_prod_rpow_ratio {ι : Type*} [Fintype ι] {a b c : ι → ℝ} {p q : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    Real.log ((((∏ i, a i) ^ p) * ((∏ i, b i) ^ q)) / (∏ i, c i)) =
      ∑ i, Real.log (((a i ^ p) * (b i ^ q)) / c i) := by
  have hpa : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hpb : 0 < ∏ i, b i := Finset.prod_pos fun i _ ↦ hb i
  have hpc : 0 < ∏ i, c i := Finset.prod_pos fun i _ ↦ hc i
  rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hpa p) (Real.rpow_pos_of_pos hpb q)).ne' hpc.ne',
    Real.log_mul (Real.rpow_pos_of_pos hpa p).ne' (Real.rpow_pos_of_pos hpb q).ne',
    Real.log_rpow hpa, Real.log_rpow hpb, Real.log_prod (fun i _ ↦ (ha i).ne'),
    Real.log_prod (fun i _ ↦ (hb i).ne'), Real.log_prod (fun i _ ↦ (hc i).ne'),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos (ha i) p) (Real.rpow_pos_of_pos (hb i) q)).ne'
      (hc i).ne', Real.log_mul (Real.rpow_pos_of_pos (ha i) p).ne'
      (Real.rpow_pos_of_pos (hb i) q).ne', Real.log_rpow (ha i), Real.log_rpow (hb i)]

/-- **Optimal Rényi IB frontier sums**: for a diagonal mixing matrix
$W = \mathrm{diag}(w_1, w_2, \dots)$ with $r_i w_i^2 = u_i$ ($u_i \ge 0$ and $u_i = 0$ on
inactive modes $\neg (\lambda_i < 1 \land \beta > \beta_c^{(i)})$), $I_q(T; X)$ and $I_q(T; Y)$
reduce to `renyiFrontierTX` and `renyiFrontierTY`. -/
theorem renyiFrontier_diag_eq_sum {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {q beta : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {V : Matrix ιX ιX ℝ} {lam r u w : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r)
    (hlam : ∀ i, lam i ∈ Set.Ioc 0 1) (hu_nonneg : ∀ i, 0 ≤ u i)
    (hu_zero : ∀ i, ¬ (lam i < 1 ∧ criticalBeta (lam i) < beta) → u i = 0)
    (hw : ∀ i, r i * w i ^ 2 = u i) :
    gaussianEncoderRenyiTX q (Matrix.diagonal w * V) S.toBlocks₁₁ = renyiFrontierTX q beta lam u ∧
    gaussianEncoderRenyiTY q (Matrix.diagonal w * V) S = renyiFrontierTY q beta lam u := by
  have hqb : 1 - q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have hWRW : Matrix.diagonal w * Matrix.diagonal r * (Matrix.diagonal w)ᵀ = Matrix.diagonal u := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; linear_combination hw i
  have hpos_a (i : ιX) : 0 < 1 + u i := by linarith [hu_nonneg i]
  have hpos_b (i : ιX) : 0 < 1 + (1 - (1 - q) ^ 2) * u i := by
    nlinarith [hu_nonneg i]
  have hpos_c (i : ιX) : 0 < 1 + lam i * u i := by
    have hlam_pos : 0 < lam i := (hlam i).1
    nlinarith [hu_nonneg i]
  have hpos_d (i : ιX) : 0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i := by
    have h1lam : 0 ≤ 1 - lam i := sub_nonneg.mpr (hlam i).2
    have h1lam1 : 1 - lam i ≤ 1 := by linarith [(hlam i).1]
    have hfac : 0 ≤ 1 - (1 - q) ^ 2 * (1 - lam i) := by nlinarith
    nlinarith [hu_nonneg i]
  constructor
  · rw [gaussianEncoderRenyiTX_eq_eigenbasis q hV_cov (Matrix.diagonal w), renyiFrontierTX_def]
    dsimp only; rw [hWRW, ← Matrix.diagonal_one, Matrix.diagonal_add, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.det_diagonal, Matrix.det_diagonal]; congr 1
    have hlog := log_prod_rpow_ratio (fun _ ↦ zero_lt_one) hpos_a hpos_b (p := 0) (q := q)
    simp only [Finset.prod_const_one, Real.one_rpow, one_mul, Pi.smul_apply, smul_eq_mul] at hlog ⊢
    rw [hlog]; symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi_not; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
    simp [hu_zero i hi_not]
  · rw [gaussianEncoderRenyiTY_eq_eigenbasis q hS hV_eig hV_cov (Matrix.diagonal w),
      renyiFrontierTY_def]; dsimp only
    rw [show Matrix.diagonal w * Matrix.diagonal lam * Matrix.diagonal r * (Matrix.diagonal w)ᵀ =
        Matrix.diagonal (fun i ↦ lam i * u i) by
          rw [Matrix.diagonal_transpose]; simp only [Matrix.diagonal_mul_diagonal]
          congr 1; funext i; linear_combination lam i * hw i,
      hWRW,
      show Matrix.diagonal w * (1 - (1 - q) ^ 2 • (1 - Matrix.diagonal lam)) *
          Matrix.diagonal r * (Matrix.diagonal w)ᵀ =
        Matrix.diagonal (fun i ↦ (1 - (1 - q) ^ 2 * (1 - lam i)) * u i) by
          rw [show (1 : Matrix ιX ιX ℝ) - (1 - q) ^ 2 • (1 - Matrix.diagonal lam) =
              Matrix.diagonal (fun i ↦ 1 - (1 - q) ^ 2 * (1 - lam i)) by
            rw [← Matrix.diagonal_one, Matrix.diagonal_sub (fun _ ↦ (1 : ℝ)) lam,
              ← Matrix.diagonal_smul, Matrix.diagonal_sub]; simp [smul_eq_mul],
            Matrix.diagonal_transpose]; simp only [Matrix.diagonal_mul_diagonal]
          congr 1; funext i; linear_combination (1 - (1 - q) ^ 2 * (1 - lam i)) * hw i,
      ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_add, Matrix.diagonal_add,
      Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_diagonal]
    congr 1; rw [log_prod_rpow_ratio hpos_c hpos_a hpos_d (p := 1 - q) (q := q)]
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi_not; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
    simp [hu_zero i hi_not]

/-- **Existence and construction of an optimal Rényi IB linear Gaussian encoder**: for any
positive-definite joint Gaussian covariance $\Sigma$, Rényi order $q \in (0, 1) \cup (1, 2]$, and
tradeoff parameter $\beta > 0$, there exists a simultaneous left eigenbasis $(V, \Lambda, R)$ of
$\Sigma_{X|Y}\Sigma_X^{-1}$ and $\Sigma_X$ together with a square linear encoder
$A = \mathrm{diag}(w) V$ ($r_i w_i^2 = u_i \ge 0$) solving $\beta^{-1} = g_q(u_i, \lambda_i)$ on
active modes ($\lambda_i < 1$ and $\beta > \beta_c^{(i)}$) and vanishing otherwise, achieving the
active-mode frontier values `renyiFrontierTX` and `renyiFrontierTY`. -/
theorem exists_optimal_renyiEncoder {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {q beta : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2) (hbeta : 0 < beta) :
    ∃ (A V : Matrix ιX ιX ℝ) (lam r w u : ιX → ℝ),
      IsUnit V.det ∧
      V * normRegMatrix S = Matrix.diagonal lam * V ∧
      V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r ∧
      (∀ i, 0 < r i) ∧
      (∀ i, lam i ∈ Set.Ioc 0 1) ∧
      A = Matrix.diagonal w * V ∧
      (∀ i, r i * w i ^ 2 = u i) ∧
      (∀ i, lam i < 1 ∧ criticalBeta (lam i) < beta →
        0 < u i ∧ beta⁻¹ = renyiModeGain q (u i) (lam i)) ∧
      (∀ i, ¬ (lam i < 1 ∧ criticalBeta (lam i) < beta) → u i = 0) ∧
      gaussianEncoderRenyiTX q A S.toBlocks₁₁ = renyiFrontierTX q beta lam u ∧
      gaussianEncoderRenyiTY q A S = renyiFrontierTY q beta lam u := by
  classical
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 2 := by
    rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rcases exists_leftEigenbasis_normRegMatrix hS with ⟨V, lam, r, hV_unit, hV_eig, hV_cov, hr, hlam⟩
  let u : ιX → ℝ := fun i ↦
    if h : lam i < 1 ∧ criticalBeta (lam i) < beta then
      Classical.choose ((existsUnique_renyiOptWeight hq_icc ⟨(hlam i).1, h.1⟩ hbeta).mpr h.2)
    else 0
  have hu_spec : ∀ i (h : lam i < 1 ∧ criticalBeta (lam i) < beta),
      0 < u i ∧ beta⁻¹ = renyiModeGain q (u i) (lam i) := by
    intro i h
    dsimp [u]
    split_ifs
    exact (Classical.choose_spec
      ((existsUnique_renyiOptWeight hq_icc ⟨(hlam i).1, h.1⟩ hbeta).mpr h.2)).1
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i
    by_cases h : lam i < 1 ∧ criticalBeta (lam i) < beta
    · exact (hu_spec i h).1.le
    · dsimp [u]; split_ifs; rfl
  have hu_zero : ∀ i, ¬ (lam i < 1 ∧ criticalBeta (lam i) < beta) → u i = 0 := fun i hnot ↦ by
    simp [u, hnot]
  let w : ιX → ℝ := fun i ↦ Real.sqrt (u i / r i)
  have hw : ∀ i, r i * w i ^ 2 = u i := by
    intro i
    dsimp [w]
    rw [Real.sq_sqrt (div_nonneg (hu_nonneg i) (hr i).le), mul_div_cancel₀ _ (hr i).ne']
  refine ⟨Matrix.diagonal w * V, V, lam, r, w, u, hV_unit, hV_eig, hV_cov, hr, hlam, rfl, hw,
    hu_spec, hu_zero, renyiFrontier_diag_eq_sum hq_icc hS hV_eig hV_cov hlam hu_nonneg hu_zero hw⟩

/-- **Chechik et al. (2005) Shannon IB limit**: at $q = 1$, for $\lambda \in (0, 1)$ and
$\beta > \beta_c(\lambda)$, $\beta^{-1} = g_1(u, \lambda) \iff u = (\beta(1 - \lambda) - 1) /
\lambda$. -/
theorem chechik_limit_one {u lam beta : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (hbeta : criticalBeta lam < beta) :
    beta⁻¹ = renyiModeGain 1 u lam ↔ u = (beta * (1 - lam) - 1) / lam := by
  have h1lam : 0 < 1 - lam := by linarith [hlam.2]
  have hbeta_pos : 0 < beta := lt_trans (inv_pos.mpr h1lam) (by rwa [criticalBeta_def] at hbeta)
  rw [renyiModeGain_one]; refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · have hden_pos : 0 < 1 + u * lam := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonneg_of_nonpos h1lam.le hle, inv_pos.mpr hbeta_pos]
    field_simp [hbeta_pos.ne', show 1 + lam * u ≠ 0 by linarith] at h
    field_simp [hlam.1.ne']; linarith
  · rw [show 1 + u * lam = beta * (1 - lam) by rw [hu]; field_simp [hlam.1.ne']; ring]
    field_simp [hbeta_pos.ne', h1lam.ne']

/-- **Shannon limit of the Rényi IB compression frontier**: as $q \to 1$ ($q \ne 1$),
`renyiFrontierTX q beta lam u` converges to
$\tfrac{1}{2}\sum_{\lambda_i < 1,\,\beta > \beta_c^{(i)}} \ln(1 + u_i)$. -/
theorem tendsto_renyiFrontierTX_one {ιX : Type*} [Fintype ιX]
    (beta : ℝ) (lam : ιX → ℝ) {u : ιX → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Tendsto (fun q : ℝ ↦ renyiFrontierTX q beta lam u) (nhdsWithin 1 {1}ᶜ)
      (nhds (2⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          Real.log (1 + u i))) := by
  let S_act := Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta)
  let F : ℝ → ℝ := fun q ↦
    ∑ i ∈ S_act, (q * Real.log (1 + u i) - Real.log (1 + (1 - (1 - q) ^ 2) * u i))
  have hF1 : F 1 = 0 := by simp [F]
  have hev : ∀ᶠ q : ℝ in nhdsWithin 1 {1}ᶜ,
      renyiFrontierTX q beta lam u = 2⁻¹ * slope F 1 q := by
    have hball : Metric.ball (1 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) {1}ᶜ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with q hq_ball hq_ne
    have hq_dist : |q - 1| < 1 := by simpa [Real.dist_eq] using hq_ball
    have hqb_sq : (1 - q) ^ 2 < 1 := by
      have h1 : -(1 : ℝ) < q - 1 := (abs_lt.mp hq_dist).1
      have h2 : q - 1 < 1 := (abs_lt.mp hq_dist).2
      nlinarith
    have hq_ne' : q ≠ 1 := by simpa using hq_ne
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne'
    have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne'.symm
    rw [renyiFrontierTX_def, slope_def_field, hF1, sub_zero]
    dsimp only [F]
    have hsum_eq :
        (∑ i ∈ S_act, Real.log (((1 + u i) ^ q) / (1 + (1 - (1 - q) ^ 2) * u i))) =
          ∑ i ∈ S_act, (q * Real.log (1 + u i) - Real.log (1 + (1 - (1 - q) ^ 2) * u i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1u : 0 < 1 + u i := by linarith [hu i]
      have hden : 0 < 1 + (1 - (1 - q) ^ 2) * u i := by nlinarith [hu i]
      rw [Real.log_div (Real.rpow_pos_of_pos h1u q).ne' hden.ne', Real.log_rpow h1u]
    rw [hsum_eq]
    field_simp [hq1_ne, h1q_ne]
    simp_rw [mul_comm (u _) (1 - (1 - q) ^ 2)]
    ring
  have hF_pi : F = ∑ i ∈ S_act,
      fun q : ℝ ↦ q * Real.log (1 + u i) - Real.log (1 + (1 - (1 - q) ^ 2) * u i) :=
    funext fun q ↦
      (Finset.sum_apply q S_act
        (fun i q ↦ q * Real.log (1 + u i) - Real.log (1 + (1 - (1 - q) ^ 2) * u i))).symm
  have hderiv : HasDerivAt F (∑ i ∈ S_act, Real.log (1 + u i)) 1 := by
    rw [hF_pi]
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hd1 : HasDerivAt (fun q : ℝ ↦ q * Real.log (1 + u i)) (Real.log (1 + u i)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log (1 + u i))).congr_deriv (one_mul _)
    have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_sub 1).congr_deriv (by norm_num)
    have hpow : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ 2) 0 1 :=
      (hsub.pow 2).congr_deriv (by norm_num)
    have hd_inner : HasDerivAt (fun q : ℝ ↦ 1 + (1 - (1 - q) ^ 2) * u i) 0 1 :=
      (((hpow.const_sub 1).mul_const (u i)).const_add 1).congr_deriv (by norm_num)
    have hpos1 : 1 + (1 - (1 - (1 : ℝ)) ^ 2) * u i ≠ 0 := by linarith [hu i]
    have hd_log : HasDerivAt (fun q : ℝ ↦ Real.log (1 + (1 - (1 - q) ^ 2) * u i)) 0 1 :=
      (hd_inner.log hpos1).congr_deriv (zero_div _)
    exact (hd1.sub hd_log).congr_deriv (sub_zero _)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  exact (tendsto_const_nhds.mul hslope).congr' (Filter.EventuallyEq.symm hev)

/-- **Shannon limit of the Rényi IB relevant frontier**: as $q \to 1$ ($q \ne 1$),
`renyiFrontierTY q beta lam u` converges to
$\tfrac{1}{2}\sum_{\lambda_i < 1,\,\beta > \beta_c^{(i)}} \ln\frac{1 + u_i}{1 + \lambda_i u_i}$. -/
theorem tendsto_renyiFrontierTY_one {ιX : Type*} [Fintype ιX]
    (beta : ℝ) {lam u : ιX → ℝ} (hlam : ∀ i, lam i ∈ Set.Ioc 0 1) (hu : ∀ i, 0 ≤ u i) :
    Tendsto (fun q : ℝ ↦ renyiFrontierTY q beta lam u) (nhdsWithin 1 {1}ᶜ)
      (nhds (2⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          Real.log ((1 + u i) / (1 + lam i * u i)))) := by
  let S_act := Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta)
  let G : ℝ → ℝ := fun q ↦
    ∑ i ∈ S_act,
      ((1 - q) * Real.log (1 + lam i * u i) + q * Real.log (1 + u i) -
        Real.log (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i))
  have hG1 : G 1 = 0 := by simp [G]
  have hev : ∀ᶠ q : ℝ in nhdsWithin 1 {1}ᶜ,
      renyiFrontierTY q beta lam u = 2⁻¹ * slope G 1 q := by
    have hball : Metric.ball (1 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) {1}ᶜ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with q hq_ball hq_ne
    have hq_dist : |q - 1| < 1 := by simpa [Real.dist_eq] using hq_ball
    have hqb_sq : (1 - q) ^ 2 < 1 := by
      have h1 : -(1 : ℝ) < q - 1 := (abs_lt.mp hq_dist).1
      have h2 : q - 1 < 1 := (abs_lt.mp hq_dist).2
      nlinarith
    have hq_ne' : q ≠ 1 := by simpa using hq_ne
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne'
    have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne'.symm
    rw [renyiFrontierTY_def, slope_def_field, hG1, sub_zero]
    dsimp only [G]
    have hsum_eq :
        (∑ i ∈ S_act,
          Real.log ((((1 + lam i * u i) ^ (1 - q)) * ((1 + u i) ^ q)) /
            (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i))) =
          ∑ i ∈ S_act,
            ((1 - q) * Real.log (1 + lam i * u i) + q * Real.log (1 + u i) -
              Real.log (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1u : 0 < 1 + u i := by linarith [hu i]
      have h1lu : 0 < 1 + lam i * u i := by have := (hlam i).1; nlinarith [hu i]
      have h1lam : 0 ≤ 1 - lam i := sub_nonneg.mpr (hlam i).2
      have h1lam1 : 1 - lam i ≤ 1 := by linarith [(hlam i).1]
      have hfac : 0 ≤ 1 - (1 - q) ^ 2 * (1 - lam i) := by nlinarith
      have hden : 0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i := by nlinarith [hu i]
      rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos h1lu _) (Real.rpow_pos_of_pos h1u _)).ne'
          hden.ne',
        Real.log_mul (Real.rpow_pos_of_pos h1lu _).ne' (Real.rpow_pos_of_pos h1u _).ne',
        Real.log_rpow h1lu, Real.log_rpow h1u]
    rw [hsum_eq]
    field_simp [hq1_ne, h1q_ne]
    ring
  have hG_pi : G = ∑ i ∈ S_act,
      fun q : ℝ ↦
        (1 - q) * Real.log (1 + lam i * u i) + q * Real.log (1 + u i) -
          Real.log (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i) :=
    funext fun q ↦
      (Finset.sum_apply q S_act
        (fun i q ↦ (1 - q) * Real.log (1 + lam i * u i) + q * Real.log (1 + u i) -
          Real.log (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i))).symm
  have hderiv : HasDerivAt G
      (∑ i ∈ S_act, Real.log ((1 + u i) / (1 + lam i * u i))) 1 := by
    rw [hG_pi]
    refine HasDerivAt.sum fun i _ ↦ ?_
    have h1u : 0 < 1 + u i := by linarith [hu i]
    have h1lu : 0 < 1 + lam i * u i := by have := (hlam i).1; nlinarith [hu i]
    have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_sub 1).congr_deriv (by norm_num)
    have hd_a : HasDerivAt (fun q : ℝ ↦ (1 - q) * Real.log (1 + lam i * u i))
        (-Real.log (1 + lam i * u i)) 1 :=
      (hsub.mul_const (Real.log (1 + lam i * u i))).congr_deriv (neg_one_mul _)
    have hd_b : HasDerivAt (fun q : ℝ ↦ q * Real.log (1 + u i)) (Real.log (1 + u i)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log (1 + u i))).congr_deriv (one_mul _)
    have hpow : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ 2) 0 1 :=
      (hsub.pow 2).congr_deriv (by norm_num)
    have hd_inner :
        HasDerivAt (fun q : ℝ ↦ 1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i) 0 1 :=
      (((hpow.mul_const (1 - lam i)).const_sub 1).mul_const (u i)).const_add 1 |>.congr_deriv
        (by norm_num)
    have hpos1 : 1 + (1 - (1 - (1 : ℝ)) ^ 2 * (1 - lam i)) * u i ≠ 0 := by linarith [hu i]
    have hd_log :
        HasDerivAt (fun q : ℝ ↦ Real.log (1 + (1 - (1 - q) ^ 2 * (1 - lam i)) * u i)) 0 1 :=
      (hd_inner.log hpos1).congr_deriv (zero_div _)
    refine ((hd_a.add hd_b).sub hd_log).congr_deriv ?_
    rw [Real.log_div h1u.ne' h1lu.ne']
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  exact (tendsto_const_nhds.mul hslope).congr' (Filter.EventuallyEq.symm hev)

end ModeAnalysis
end Papers.arxiv_2303_17762
