module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.BoundaryConditions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variational Flow Identities for $T\overline{T}$ and Root-$T\overline{T}$

This module formalizes the variational identities from Section 2.3 of Ebert, Ferko, and Sun
(`arXiv:2304.08723v3`), proving that the $T\overline{T}$ deformation generates the double-trace
variation $\delta(\sqrt{-\det\gamma^{(\lambda)}}\,\mathcal{O}_{T\overline{T}}^{(\lambda)})$ at
any nondegenerate $\lambda \in \mathbb{R}$ (via the $T\overline{T}$ semigroup composition laws)
and that the root-$T\overline{T}$ deformation leaves
$\sqrt{-\det\gamma}\,\mathrm{tr}(T \delta\gamma^{-1})$ invariant with vanishing $\mu$-derivative
along any differentiable 1-parameter variation.

## Main declarations
- `Papers.arxiv_2304_08723.ttDeformedMetric_det`,
  `Papers.arxiv_2304_08723.ttDeformedMetric_comp`,
  `Papers.arxiv_2304_08723.ttDeformedTraceRev_comp`,
  `Papers.arxiv_2304_08723.ttDeformedStress_comp`: determinant factorization and semigroup
  composition laws for the $T\overline{T}$-deformed boundary conditions.
- `Papers.arxiv_2304_08723.ttbar_variational_flow_at_zero`: variational flow identity for
  $T\overline{T}$ at $\lambda = 0$.
- `Papers.arxiv_2304_08723.ttbar_variational_flow`: general-$\lambda$ variational flow
  identity for $T\overline{T}$ (eq. (714)).
- `Papers.arxiv_2304_08723.hasDerivAt_matrix_inv`: derivative of $2 \times 2$ matrix inverse.
- `Papers.arxiv_2304_08723.rootTT_variation_trace_identity`: algebraic trace invariance under
  the root-$T\overline{T}$ boundary conditions (eq. (768) part 2).
- `Papers.arxiv_2304_08723.rootTTDeformed_variational_invariant`: full differentiable-family
  invariance of $\mathrm{tr}(T^{(\mu)} \delta((\gamma^{(\mu)})^{-1}))$ (eqs. (755) and (768)).
- `Papers.arxiv_2304_08723.rootTTDeformed_variational_deriv_zero`: vanishing $\mu$-derivative
  of $\sqrt{-\det \gamma^{(\mu)}}\,\mathrm{tr}(T^{(\mu)} \delta((\gamma^{(\mu)})^{-1}))$
  (eq. (755)).

## Source correspondence
- `arxiv_v3.tex`: equations (714)--(719) and (755)--(769).
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real

noncomputable section

private theorem fin2_sq_mul_trace_reduction (M X : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * M * X).trace =
      M.trace * (M * X).trace - (1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace) * X.trace := by
  have hch := fin2_cayleyHamilton M
  have hM2 : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hij := congrFun (congrFun hch i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linarith
  have htr : (M * M * X).trace = M.trace * (M * X).trace - M.det * X.trace := by
    nth_rw 1 [hM2]
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hdet : 2 * M.det = M.trace ^ 2 - (M * M).trace := by
    linarith [fin2_trace_sq_sub_trace_sq M]
  linarith [show M.det * X.trace = ((1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace)) * X.trace by
    rw [← hdet]; ring]

private theorem ttbar_variational_flow_alg {γ T dγ dT : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) :
    let That := traceReversed γ T
    let M := γ⁻¹ * T
    let X := γ⁻¹ * dγ
    let Y := γ⁻¹ * dT
    let dg_lam := (-2 : ℝ) • That
    let dThat_lam := -(That * γ⁻¹ * That)
    let d_eps_x1 := (Y - X * M).trace
    let d_eps_That := dT - d_eps_x1 • γ - stressTrace γ T • dγ
    let d_lam_x1That := ((γ⁻¹ * That) * (γ⁻¹ * That)).trace
    let d_lam_T := dThat_lam - d_lam_x1That • γ - stressTrace γ That • dg_lam
    let d_lam_ginv := (2 : ℝ) • (γ⁻¹ * That * γ⁻¹)
    let d_eps_ginv := -(γ⁻¹ * dγ * γ⁻¹)
    let d_lam_d_eps_ginv := -(d_lam_ginv * dγ * γ⁻¹ +
      γ⁻¹ * ((-2 : ℝ) • d_eps_That) * γ⁻¹ + γ⁻¹ * dγ * d_lam_ginv)
    let d_ott := 2 * (M * (Y - X * M)).trace - 2 * stressTrace γ T * d_eps_x1
    ((1 / 2 : ℝ) * (γ⁻¹ * dg_lam).trace) * (T * d_eps_ginv).trace +
      (d_lam_T * d_eps_ginv).trace + (T * d_lam_d_eps_ginv).trace =
      (1 / 2 : ℝ) * X.trace * ttbarOperator γ T + d_ott := by
  intro That M X Y dg_lam dThat_lam d_eps_x1 d_eps_That d_lam_x1That d_lam_T d_lam_ginv
    d_eps_ginv d_lam_d_eps_ginv d_ott
  have hThat : γ⁻¹ * That = M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [That, M]
    rw [traceReversed_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ,
      stressTrace_def]
  have hstr_That : stressTrace γ That = -M.trace := by
    dsimp [That, M]; rw [traceReversed_trace hγ, stressTrace_def]
  have hThat_sq : (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      M * M - (2 * M.trace) • M + (M.trace ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hd_lam_x1That : d_lam_x1That = (M * M).trace := by
    dsimp [d_lam_x1That]
    rw [hThat, hThat_sq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      smul_eq_mul]
    ring
  have hLHS_1 : ((1 / 2 : ℝ) * (γ⁻¹ * dg_lam).trace) * (T * d_eps_ginv).trace =
      -M.trace * (M * X).trace := by
    have ha : (γ⁻¹ * dg_lam).trace = 2 * M.trace := by
      dsimp [dg_lam]
      rw [Matrix.mul_smul, Matrix.trace_smul, hThat, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul]
      ring
    have hb : (T * d_eps_ginv).trace = -(M * X).trace := by
      calc
        (T * d_eps_ginv).trace
            = -(T * (γ⁻¹ * dγ * γ⁻¹)).trace := by
                dsimp [d_eps_ginv]; rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -(γ⁻¹ * dγ * γ⁻¹ * T).trace := by
                rw [Matrix.trace_mul_comm]
        _ = -(M * X).trace := by
                rw [Matrix.trace_mul_comm M X]
                simp only [M, X, Matrix.mul_assoc]
    rw [ha, hb]; ring
  have htr_MX2 : (M * (X * M)).trace = (M * M * X).trace := by
    rw [Matrix.trace_mul_comm M (X * M), Matrix.mul_assoc X M M, Matrix.trace_mul_comm X (M * M)]
  have htr_2 : (d_lam_T * d_eps_ginv).trace =
      (M * M * X).trace + (M * M).trace * X.trace - M.trace ^ 2 * X.trace := by
    have hK1 : (That * γ⁻¹ * That * d_eps_ginv).trace =
        -((M * M * X).trace - 2 * M.trace * (M * X).trace + M.trace ^ 2 * X.trace) := by
      dsimp [d_eps_ginv]
      rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm (That * γ⁻¹ * That)]
      have heq : γ⁻¹ * dγ * γ⁻¹ * (That * γ⁻¹ * That) =
          X * (M * M - (2 * M.trace) • M + (M.trace ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        have hassoc : γ⁻¹ * dγ * γ⁻¹ * (That * γ⁻¹ * That) =
            (γ⁻¹ * dγ) * ((γ⁻¹ * That) * (γ⁻¹ * That)) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hThat, hThat_sq]
      rw [heq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, Matrix.trace_mul_comm X (M * M), Matrix.trace_mul_comm X M]
    have hK2 : (γ * d_eps_ginv).trace = -X.trace := by
      dsimp [d_eps_ginv, X]
      rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm γ (γ⁻¹ * dγ * γ⁻¹),
        Matrix.mul_assoc (γ⁻¹ * dγ) γ⁻¹ γ, Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one]
    have hK3 : (dg_lam * d_eps_ginv).trace = 2 * ((M * X).trace - M.trace * X.trace) := by
      dsimp [dg_lam, d_eps_ginv]
      rw [Matrix.smul_mul, Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul,
        Matrix.trace_mul_comm That (γ⁻¹ * dγ * γ⁻¹)]
      have heq : γ⁻¹ * dγ * γ⁻¹ * That = X * (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [← hThat]; simp only [X, Matrix.mul_assoc]
      rw [heq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm X M]
      ring
    dsimp [d_lam_T]
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.neg_mul,
      Matrix.trace_neg, hK1, hK2, hK3, hd_lam_x1That, hstr_That]
    ring
  have htr_3 : (T * d_lam_d_eps_ginv).trace =
      -4 * (M * M * X).trace + 4 * M.trace * (M * X).trace +
        2 * (M * Y).trace - 2 * Y.trace * M.trace := by
    have hp1 : (T * (d_lam_ginv * dγ * γ⁻¹)).trace =
        2 * (M * M * X).trace - 2 * M.trace * (M * X).trace := by
      dsimp [d_lam_ginv]
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcyc : (T * (γ⁻¹ * That * γ⁻¹ * dγ * γ⁻¹)).trace =
          ((M * (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))) * X).trace := by
        have h1 : (T * (γ⁻¹ * That * γ⁻¹ * dγ * γ⁻¹)).trace =
            ((γ⁻¹ * That * γ⁻¹ * dγ * γ⁻¹) * T).trace := Matrix.trace_mul_comm _ _
        have h2 : (γ⁻¹ * That * γ⁻¹ * dγ * γ⁻¹) * T = (γ⁻¹ * That) * X * M := by
          simp only [X, M, Matrix.mul_assoc]
        rw [h1, h2, Matrix.trace_mul_comm ((γ⁻¹ * That) * X) M, hThat]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    have hp2 : (T * (γ⁻¹ * ((-2 : ℝ) • d_eps_That) * γ⁻¹)).trace =
        -2 * (M * Y).trace + 2 * M.trace * Y.trace := by
      rw [Matrix.mul_smul, smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcyc : (T * (γ⁻¹ * d_eps_That * γ⁻¹)).trace = (M * (γ⁻¹ * d_eps_That)).trace := by
        rw [← Matrix.mul_assoc T (γ⁻¹ * d_eps_That) γ⁻¹, Matrix.trace_mul_comm]
        simp only [M, Matrix.mul_assoc]
      have hY : γ⁻¹ * d_eps_That =
          Y - d_eps_x1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M.trace • X := by
        dsimp [d_eps_That, Y, X, M]
        rw [stressTrace_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.nonsing_inv_mul γ hγ]
      have hdex1 : d_eps_x1 = Y.trace - (M * X).trace := by
        dsimp [d_eps_x1]; rw [Matrix.trace_sub, Matrix.trace_mul_comm X M]
      rw [hcyc, hY, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, hdex1]
      ring
    have hp3 : (T * (γ⁻¹ * dγ * d_lam_ginv)).trace =
        2 * (M * M * X).trace - 2 * M.trace * (M * X).trace := by
      dsimp [d_lam_ginv]
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have heq2 : (T * (γ⁻¹ * dγ * (γ⁻¹ * That * γ⁻¹))).trace =
          ((M * X) * (M - M.trace • 1)).trace := by
        have hcyc : (T * (γ⁻¹ * dγ * (γ⁻¹ * That * γ⁻¹))).trace =
            (γ⁻¹ * dγ * (γ⁻¹ * That) * γ⁻¹ * T).trace := by
          rw [Matrix.trace_mul_comm T]
          simp only [Matrix.mul_assoc]
        have hid : γ⁻¹ * dγ * (γ⁻¹ * That) * γ⁻¹ * T = X * (M - M.trace • 1) * M := by
          rw [← hThat]; simp only [X, M, Matrix.mul_assoc]
        rw [hcyc, hid, Matrix.trace_mul_comm (X * (M - M.trace • 1)) M, Matrix.mul_assoc M X _]
      rw [heq2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (M * X) M, ← Matrix.mul_assoc]
      ring
    dsimp [d_lam_d_eps_ginv]
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, hp1, hp2, hp3]
    ring
  have hd_ott : d_ott = 2 * (M * Y).trace - 2 * (M * M * X).trace -
      2 * M.trace * Y.trace + 2 * M.trace * (M * X).trace := by
    dsimp [d_ott, d_eps_x1]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr_MX2, stressTrace_def,
      Matrix.trace_mul_comm X M]
    change 2 * ((M * Y).trace - (M * M * X).trace) - 2 * M.trace * (Y.trace - (M * X).trace) = _
    ring
  have htt : ttbarOperator γ T = (M * M).trace - M.trace ^ 2 := by
    rw [ttbarOperator_def, stressSqTrace_def, stressTrace_def]
  rw [hLHS_1, htr_2, htr_3, hd_ott, htt, fin2_sq_mul_trace_reduction M X]
  ring

/-- Derivative of matrix inverse along a differentiable family:
$\frac{d}{d\epsilon}(A(\epsilon)^{-1}) = - A(\epsilon)^{-1} A'(\epsilon) A(\epsilon)^{-1}$. -/
theorem hasDerivAt_matrix_inv {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hA : ∀ᶠ s in nhds t, IsUnit (A s).det)
    (hderiv : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (A s)⁻¹ i j) (-((A t)⁻¹ * A' t * (A t)⁻¹) i j) t := by
  have hAt : IsUnit (A t).det := hA.self_of_nhds
  have hadj_deriv : ∀ p q, HasDerivAt (fun s ↦ (A s).adjugate p q)
      ((Matrix.of ![ ![A' t 1 1, -A' t 0 1], ![-A' t 1 0, A' t 0 0] ]) p q) t := by
    intro p q
    match p, q with
    | 0, 0 =>
      refine ((hderiv 1 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero]
      · simp only [Matrix.of_apply, Matrix.cons_val_zero]
    | 0, 1 =>
      refine ((hderiv 0 1).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_apply]
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
    | 1, 0 =>
      refine ((hderiv 1 0).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Pi.neg_apply]
      · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero]
    | 1, 1 =>
      refine ((hderiv 0 0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet_deriv : HasDerivAt (fun s ↦ (A s).det)
      (A' t 0 0 * A t 1 1 + A t 0 0 * A' t 1 1 -
        (A' t 0 1 * A t 1 0 + A t 0 1 * A' t 1 0)) t := by
    simp only [Matrix.det_fin_two]
    exact ((hderiv 0 0).mul (hderiv 1 1)).sub ((hderiv 0 1).mul (hderiv 1 0))
  have hinv_deriv : HasDerivAt (fun s ↦ (A s)⁻¹ i j)
      (((Matrix.of ![ ![A' t 1 1, -A' t 0 1], ![-A' t 1 0, A' t 0 0] ]) i j * (A t).det -
        (A t).adjugate i j *
          (A' t 0 0 * A t 1 1 + A t 0 0 * A' t 1 1 -
            (A' t 0 1 * A t 1 0 + A t 0 1 * A' t 1 0))) / (A t).det ^ 2) t := by
    have hq := (hadj_deriv i j).div hdet_deriv hAt.ne_zero
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hA] with s _
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Pi.div_apply, div_eq_inv_mul]
  have hinv_eq : ∀ p q, (A t)⁻¹ p q = (A t).adjugate p q / (A t).det := by
    intro p q
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have halg : (((Matrix.of ![ ![A' t 1 1, -A' t 0 1], ![-A' t 1 0, A' t 0 0] ]) i j * (A t).det -
        (A t).adjugate i j *
          (A' t 0 0 * A t 1 1 + A t 0 0 * A' t 1 1 -
            (A' t 0 1 * A t 1 0 + A t 0 1 * A' t 1 0))) / (A t).det ^ 2) =
      -((A t)⁻¹ * A' t * (A t)⁻¹) i j := by
    have hd : (A t).det ≠ 0 := hAt.ne_zero
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hinv_eq, Matrix.adjugate_fin_two,
      Matrix.det_fin_two] at hd ⊢
    match i, j with
    | 0, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hd]; ring
    | 0, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hd]; ring
    | 1, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hd]; ring
    | 1, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hd]; ring
  rwa [halg] at hinv_deriv

/-- Algebraic core of the root-$T\overline{T}$ variational invariance (eq. (768) part 2):
$\mathrm{tr}(T^{(\mu)} \delta((\gamma^{(\mu)})^{-1})) = \mathrm{tr}(T \delta(\gamma^{-1}))$. -/
theorem rootTT_variation_trace_identity {γ T dγ dT : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    let R := rootTTOperator γ T
    let Tt := tracelessPart γ T
    let x1 := stressTrace γ T
    let d_x1 := (γ⁻¹ * dT - γ⁻¹ * dγ * γ⁻¹ * T).trace
    let dTt := dT - ((1 / 2 : ℝ) * d_x1) • γ - ((1 / 2 : ℝ) * x1) • dγ
    let dR := (1 / (2 * R)) * (γ⁻¹ * Tt * (γ⁻¹ * dTt - γ⁻¹ * dγ * γ⁻¹ * Tt)).trace
    let dgmu := Real.cosh mu • dγ + (Real.sinh mu / R) • dTt -
      (Real.sinh mu * dR / R ^ 2) • Tt
    let gmu := rootTTDeformedMetric γ T mu
    let Tmu := rootTTDeformedStress γ T mu;
    -(Tmu * (gmu⁻¹ * dgmu * gmu⁻¹)).trace = -(T * (γ⁻¹ * dγ * γ⁻¹)).trace := by
  intro R Tt x1 d_x1 dTt dR dgmu gmu Tmu
  have hR_pos : 0 < R := rootTTOperator_pos hR
  let M : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * Tt
  let X : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * dγ
  let Y : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * dTt
  have hMtr : M.trace = 0 := by dsimp [M, Tt]; rw [← stressTrace_def, tracelessPart_trace hγ]
  have hM2 : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rootTT_mixed_sq hγ hR
  have hYtr : Y.trace = (M * X).trace := by
    dsimp [Y, dTt, d_x1, x1, Tt]
    have hT : T = Tt + ((1 / 2 : ℝ) * stressTrace γ T) • γ := stress_eq_traceless_add_trace γ T
    have hid : (γ⁻¹ * dγ * γ⁻¹ * T).trace =
        (M * X).trace + ((1 / 2 : ℝ) * stressTrace γ T) * X.trace := by
      nth_rw 1 [hT]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_assoc (γ⁻¹ * dγ) γ⁻¹ γ, Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one,
        Matrix.mul_assoc (γ⁻¹ * dγ) γ⁻¹ Tt, Matrix.trace_mul_comm (γ⁻¹ * dγ) (γ⁻¹ * Tt)]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, hid]
    dsimp [X]
    ring
  have htr_MXM : (M * X * M).trace = R ^ 2 * X.trace := by
    calc
      (M * X * M).trace = (M * (M * X)).trace := by
          rw [Matrix.trace_mul_comm (M * X) M]
      _ = ((M * M) * X).trace := by rw [← Matrix.mul_assoc M M X]
      _ = (R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) * X).trace := by rw [hM2]
      _ = R ^ 2 * X.trace := by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (Real.sinh mu / R) • M
  have hgmu_inv : gmu⁻¹ = A * γ⁻¹ := rootTTDeformedMetric_inv hγ hR mu
  have h_gmu_inv_Tmu : gmu⁻¹ * Tmu = M + ((1 / 2 : ℝ) * x1) • 1 := by
    have hgmu_det : IsUnit gmu.det := by
      dsimp [gmu]; rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
    have hTmu : Tmu = rootTTDeformedTraceless γ T mu + ((1 / 2 : ℝ) * x1) • gmu :=
      rootTTDeformedStress_def γ T mu
    rw [hTmu, Matrix.mul_add, Matrix.mul_smul, Matrix.nonsing_inv_mul gmu hgmu_det,
      rootTT_A_mul_inv_traceless hγ hR mu]
  have h_gmu_inv_dgmu : gmu⁻¹ * dgmu =
      A * (Real.cosh mu • X + (Real.sinh mu / R) • Y - (Real.sinh mu * dR / R ^ 2) • M) := by
    rw [hgmu_inv]
    dsimp [dgmu]
    rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul]
  have hLHS : (Tmu * (gmu⁻¹ * dgmu * gmu⁻¹)).trace = ((gmu⁻¹ * Tmu) * (gmu⁻¹ * dgmu)).trace := by
    rw [← Matrix.mul_assoc Tmu (gmu⁻¹ * dgmu) gmu⁻¹, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hRHS : (T * (γ⁻¹ * dγ * γ⁻¹)).trace = ((γ⁻¹ * T) * X).trace := by
    rw [← Matrix.mul_assoc T (γ⁻¹ * dγ) γ⁻¹, Matrix.trace_mul_comm]
    simp only [X, Matrix.mul_assoc]
  have hγT : γ⁻¹ * T = M + ((1 / 2 : ℝ) * x1) • 1 := by
    have hT : T = Tt + ((1 / 2 : ℝ) * x1) • γ := stress_eq_traceless_add_trace γ T
    nth_rw 1 [hT]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ]
  rw [hLHS, hRHS, h_gmu_inv_Tmu, h_gmu_inv_dgmu, hγT]
  have hdR_expr : dR = (1 / (2 * R)) * ((M * Y).trace - R ^ 2 * X.trace) := by
    dsimp [dR]
    have h1 : (γ⁻¹ * Tt * (γ⁻¹ * dTt - γ⁻¹ * dγ * γ⁻¹ * Tt)).trace =
        (M * Y).trace - (M * X * M).trace := by
      have : γ⁻¹ * Tt * (γ⁻¹ * dTt - γ⁻¹ * dγ * γ⁻¹ * Tt) = M * Y - M * X * M := by
        simp only [M, X, Y, Matrix.mul_sub, Matrix.mul_assoc]
      rw [this, Matrix.trace_sub]
    rw [h1, htr_MXM]
  have hR0 : R ≠ 0 := hR_pos.ne'
  have hMA : (M + ((1 / 2 : ℝ) * x1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A =
      (Real.cosh mu - (1 / 2 : ℝ) * x1 * (Real.sinh mu / R)) • M +
        ((1 / 2 : ℝ) * x1 * Real.cosh mu - Real.sinh mu * R) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [A]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hM2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · have : (Real.sinh mu / R) * R ^ 2 = Real.sinh mu * R := by field_simp [hR0]
      linarith
    · ring
  rw [← Matrix.mul_assoc, hMA]
  set cM : ℝ := Real.cosh mu - (1 / 2 : ℝ) * x1 * (Real.sinh mu / R)
  set cI : ℝ := (1 / 2 : ℝ) * x1 * Real.cosh mu - Real.sinh mu * R
  have hB : (cM • M + cI • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (Real.cosh mu • X + (Real.sinh mu / R) • Y - (Real.sinh mu * dR / R ^ 2) • M) =
      (cM * Real.cosh mu) • (M * X) + (cM * (Real.sinh mu / R)) • (M * Y) -
        (cM * (Real.sinh mu * dR / R ^ 2)) • (M * M) +
        ((cI * Real.cosh mu) • X + (cI * (Real.sinh mu / R)) • Y -
          (cI * (Real.sinh mu * dR / R ^ 2)) • M) := by
    rw [add_mul]
    congr 1
    · simp only [mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hB, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, hM2, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, hMtr, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, add_mul, smul_mul_assoc, one_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, hdR_expr, hYtr]
  dsimp [cM, cI]
  field_simp [hR0]
  have hcs : Real.cosh mu ^ 2 - Real.sinh mu ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq mu
  calc
    -(2 * R * (Real.cosh mu * 2 * R - x1 * Real.sinh mu) *
          (Real.cosh mu * R * (M * X).trace + Real.sinh mu * (M * Y).trace -
            Real.sinh mu * ((M * Y).trace - R ^ 2 * X.trace)) +
        (Real.cosh mu * x1 - 2 * Real.sinh mu * R) *
          (2 * R ^ 2 * (Real.cosh mu * R * X.trace + Real.sinh mu * (M * X).trace) -
            Real.sinh mu * ((M * Y).trace - R ^ 2 * X.trace) * 0))
        = -(2 ^ 2 * R ^ 3 * (Real.cosh mu ^ 2 - Real.sinh mu ^ 2) *
            ((M * X).trace + x1 / 2 * X.trace)) := by ring
    _ = -(2 ^ 2 * R ^ 3 * ((M * X).trace + x1 / 2 * X.trace)) := by rw [hcs, mul_one]
    _ = -(2 * R ^ 3 * (2 * (M * X).trace + x1 * X.trace)) := by ring

private theorem hasDerivAt_fin2_mul_trace {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) :
    HasDerivAt (fun s ↦ (A s * B s).trace) ((A' * B t + A t * B').trace) t := by
  have hterm : ∀ i k : Fin 2, HasDerivAt (fun s ↦ A s i k * B s k i)
      (A' i k * B t k i + A t i k * B' k i) t := fun i k ↦ (hA i k).mul (hB k i)
  have hsum := ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply]
  · simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem hasDerivAt_fin2_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have h0 := (hA i 0).mul (hB 0 j)
  have h1 := (hA i 1).mul (hB 1 j)
  refine ((h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
    ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

private theorem hasDerivAt_stressTrace {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 : ℝ}
    (hγinv : ∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j)
      ((-((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹)) i j) eps0)
    (hT : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) :
    HasDerivAt (fun e ↦ stressTrace (γ e) (T e))
      ((γ eps0)⁻¹ * T' - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * T eps0).trace eps0 := by
  have hm := hasDerivAt_fin2_mul_trace (A' := -((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹)) hγinv hT
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [stressTrace_def]
  · rw [add_comm, Matrix.neg_mul, ← sub_eq_add_neg]

private theorem eventually_isUnit_det {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hA : (A t).det ≠ 0)
    (hderiv : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    ∀ᶠ s in nhds t, IsUnit (A s).det := by
  have hcont : ContinuousAt (fun s ↦ (A s).det) t := by
    simp only [Matrix.det_fin_two]
    exact ((hderiv 0 0).continuousAt.mul (hderiv 1 1).continuousAt).sub
      ((hderiv 0 1).continuousAt.mul (hderiv 1 0).continuousAt)
  exact (hcont.eventually_ne hA).mono fun _ h ↦ h.isUnit

private theorem hasDerivAt_fin2_det {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hA : IsUnit (A t).det)
    (hderiv : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    HasDerivAt (fun s ↦ (A s).det) ((A t).det * ((A t)⁻¹ * A').trace) t := by
  have hdet : HasDerivAt (fun s ↦ (A s).det)
      (A' 0 0 * A t 1 1 + A t 0 0 * A' 1 1 - (A' 0 1 * A t 1 0 + A t 0 1 * A' 1 0)) t := by
    simp only [Matrix.det_fin_two]
    exact ((hderiv 0 0).fun_mul (hderiv 1 1)).fun_sub ((hderiv 0 1).fun_mul (hderiv 1 0))
  refine hdet.congr_deriv ?_
  have hinv : ∀ p q, (A t)⁻¹ p q = (A t).adjugate p q / (A t).det := fun p q ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hinv,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hA.ne_zero]; ring

private theorem hasDerivAt_sqrt_neg_det {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hA : (A t).det < 0)
    (hderiv : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    HasDerivAt (fun s ↦ Real.sqrt (-(A s).det))
      ((1 / 2 : ℝ) * Real.sqrt (-(A t).det) * ((A t)⁻¹ * A').trace) t := by
  have hpos : 0 < -(A t).det := neg_pos.mpr hA
  refine ((hasDerivAt_fin2_det hA.ne.isUnit hderiv).fun_neg.sqrt hpos.ne').congr_deriv ?_
  set s := Real.sqrt (-(A t).det)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : s ^ 2 = -(A t).det := Real.sq_sqrt hpos.le
  rw [show (A t).det = -(s ^ 2) by linarith]; field_simp [hs_ne]

/-- $T\overline{T}$ variational flow identity (eq. (714)) at $\lambda = 0$ along any
differentiable 1-parameter variation $(\gamma(\epsilon), T(\epsilon))$ with Lorentzian
$\det \gamma(\epsilon_0) < 0$: using the genuine $T\overline{T}$-deformed metric
$\gamma^{(\lambda)} = \mathrm{ttDeformedMetric}(\gamma, T, \lambda)$ and stress tensor
$T^{(\lambda)} = \mathrm{ttDeformedStress}(\gamma, T, \lambda)$, the $\lambda$-derivative at
$\lambda = 0$ of $\sqrt{-\det \gamma^{(\lambda)}}\,
\mathrm{tr}\bigl(T^{(\lambda)} \delta((\gamma^{(\lambda)})^{-1})\bigr)$ equals the
$\epsilon$-variation $\delta\bigl(\sqrt{-\det \gamma}\,\mathcal{O}_{T\overline{T}}\bigr)$
at $\epsilon = \epsilon_0$. -/
theorem ttbar_variational_flow_at_zero
    {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 : ℝ}
    (hγ : (γ eps0).det < 0)
    (hγ_diff : ∀ i j, HasDerivAt (fun e ↦ γ e i j) (γ' i j) eps0)
    (hT_diff : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) :
    let glam : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun lam e ↦ ttDeformedMetric (γ e) (T e) lam
    let Tlam : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun lam e ↦ ttDeformedStress (γ e) (T e) lam
    ∃ (δginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ),
      (∀ᶠ lam in nhds (0 : ℝ), ∀ i j,
        HasDerivAt (fun e ↦ (glam lam e)⁻¹ i j) (δginv lam i j) eps0) ∧
      HasDerivAt (fun lam ↦ Real.sqrt (-(glam lam eps0).det) *
        (Tlam lam eps0 * δginv lam).trace) v 0 ∧
      HasDerivAt (fun e ↦ Real.sqrt (-(γ e).det) * ttbarOperator (γ e) (T e)) v eps0 := by
  intro glam Tlam
  let γ0 := γ eps0; let T0 := T eps0; let That0 := traceReversed γ0 T0
  let M := γ0⁻¹ * T0; let X := γ0⁻¹ * γ'; let Y := γ0⁻¹ * T'
  let dg_lam := (-2 : ℝ) • That0; let dThat_lam := -(That0 * γ0⁻¹ * That0)
  let d_eps_x1 := (Y - X * M).trace
  let d_eps_That := T' - d_eps_x1 • γ0 - stressTrace γ0 T0 • γ'
  let d_lam_x1That := ((γ0⁻¹ * That0) * (γ0⁻¹ * That0)).trace
  let d_lam_T := dThat_lam - d_lam_x1That • γ0 - stressTrace γ0 That0 • dg_lam
  let d_lam_ginv := (2 : ℝ) • (γ0⁻¹ * That0 * γ0⁻¹); let d_eps_ginv := -(γ0⁻¹ * γ' * γ0⁻¹)
  let d_lam_d_eps_ginv := -(d_lam_ginv * γ' * γ0⁻¹ +
    γ0⁻¹ * ((-2 : ℝ) • d_eps_That) * γ0⁻¹ + γ0⁻¹ * γ' * d_lam_ginv)
  let d_ott := 2 * (M * (Y - X * M)).trace - 2 * stressTrace γ0 T0 * d_eps_x1
  have hγinv_diff : ∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j) (d_eps_ginv i j) eps0 := fun i j ↦ by
    simpa only [d_eps_ginv, γ0, Matrix.neg_apply] using
      hasDerivAt_matrix_inv (A' := fun _ ↦ γ') (eventually_isUnit_det hγ.ne hγ_diff) hγ_diff i j
  have hx1_diff : HasDerivAt (fun e ↦ stressTrace (γ e) (T e)) d_eps_x1 eps0 := by
    refine (hasDerivAt_stressTrace hγinv_diff hT_diff).congr_deriv ?_
    simp only [d_eps_x1, Y, X, M, γ0, T0, Matrix.mul_assoc]
  have hThat_diff : ∀ i j, HasDerivAt (fun e ↦ traceReversed (γ e) (T e) i j)
      (d_eps_That i j) eps0 := fun i j ↦ by
    refine (((hT_diff i j).fun_sub (hx1_diff.fun_mul (hγ_diff i j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
    · simp only [traceReversed_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [d_eps_That, γ0, T0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let d_eps_Q := (d_eps_That * γ0⁻¹ + That0 * d_eps_ginv) * That0 + (That0 * γ0⁻¹) * d_eps_That
  have hQ_diff : ∀ i j, HasDerivAt
      (fun e ↦ (traceReversed (γ e) (T e) * (γ e)⁻¹ * traceReversed (γ e) (T e)) i j)
      (d_eps_Q i j) eps0 :=
    hasDerivAt_fin2_mul (hasDerivAt_fin2_mul hThat_diff hγinv_diff) hThat_diff
  let d_eps_glam : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun lam ↦ γ' - (2 * lam) • d_eps_That + lam ^ 2 • d_eps_Q
  have hglam_e_diff : ∀ lam i j, HasDerivAt (fun e ↦ glam lam e i j) (d_eps_glam lam i j) eps0 :=
    fun lam i j ↦ by
      refine ((((hγ_diff i j).fun_sub ((hThat_diff i j).const_mul (2 * lam))).fun_add
        ((hQ_diff i j).const_mul (lam ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
      · simp only [glam, ttDeformedMetric_def, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
      · simp only [d_eps_glam, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  let δginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun lam ↦ -((glam lam eps0)⁻¹ * d_eps_glam lam * (glam lam eps0)⁻¹)
  have hglam0 : glam 0 eps0 = γ0 := by
    simp only [glam, γ0, ttDeformedMetric_def, mul_zero, zero_smul, sub_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hThat0 : ttDeformedTraceRev γ0 T0 0 = That0 := by
    rw [ttDeformedTraceRev_def, zero_smul, sub_zero]
  have hdglam0 : d_eps_glam 0 = γ' := by
    simp only [d_eps_glam, mul_zero, zero_smul, sub_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hδginv0 : δginv 0 = d_eps_ginv := by simp only [δginv, d_eps_ginv, hglam0, hdglam0]
  have hTlam0 : Tlam 0 eps0 = T0 := by
    dsimp only [Tlam]; rw [ttDeformedStress_def]
    change ttDeformedTraceRev γ0 T0 0 -
      stressTrace (glam 0 eps0) (ttDeformedTraceRev γ0 T0 0) • glam 0 eps0 = T0
    rw [hglam0, hThat0, traceReversed_trace hγ.ne.isUnit]
    ext i j
    simp only [That0, γ0, traceReversed_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hglam_lam : ∀ i j, HasDerivAt (fun lam ↦ glam lam eps0 i j) (dg_lam i j) 0 := fun i j ↦ by
    refine (ttDeformed_ode_metric γ0 T0 0 i j).congr_deriv ?_
    rw [hThat0]; simp only [dg_lam, Matrix.smul_apply, smul_eq_mul]
  have hglam_nhds := eventually_isUnit_det (by rw [hglam0]; exact hγ.ne) hglam_lam
  have hδginv_spec : ∀ᶠ lam in nhds (0 : ℝ), ∀ i j,
      HasDerivAt (fun e ↦ (glam lam e)⁻¹ i j) (δginv lam i j) eps0 := by
    filter_upwards [hglam_nhds] with lam hlam i j
    simpa only [δginv, Matrix.neg_apply] using
      hasDerivAt_matrix_inv (A := glam lam) (A' := fun _ ↦ d_eps_glam lam)
        (eventually_isUnit_det hlam.ne_zero (hglam_e_diff lam)) (hglam_e_diff lam) i j
  have hglam_inv_lam : ∀ i j, HasDerivAt (fun lam ↦ (glam lam eps0)⁻¹ i j) (d_lam_ginv i j) 0 :=
    fun i j ↦ by
      refine (hasDerivAt_matrix_inv (A := fun lam ↦ glam lam eps0) (A' := fun _ ↦ dg_lam)
        hglam_nhds hglam_lam i j).congr_deriv ?_
      rw [hglam0]; dsimp only [dg_lam, d_lam_ginv]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]; ring
  have hdglam_lam : ∀ i j, HasDerivAt (fun lam ↦ d_eps_glam lam i j)
      (((-2 : ℝ) • d_eps_That) i j) 0 := fun i j ↦ by
    refine ((((hasDerivAt_const (0 : ℝ) (γ' i j)).fun_sub
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const (d_eps_That i j))).fun_add
      (((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))).mul_const (d_eps_Q i j)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
    · simp only [d_eps_glam, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, sq]
    · simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hδginv_lam : ∀ i j, HasDerivAt (fun lam ↦ δginv lam i j) (d_lam_d_eps_ginv i j) 0 :=
    fun i j ↦ by
      refine ((hasDerivAt_fin2_mul (hasDerivAt_fin2_mul hglam_inv_lam hdglam_lam)
        hglam_inv_lam i j).fun_neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
      · simp only [δginv, Matrix.neg_apply]
      · rw [hglam0, hdglam0, Matrix.add_mul]; dsimp only [d_lam_d_eps_ginv]; rw [Matrix.neg_apply]
  have hThat_lam : ∀ i j, HasDerivAt (fun lam ↦ ttDeformedTraceRev γ0 T0 lam i j)
      (dThat_lam i j) 0 := fun i j ↦ by
    refine (((hasDerivAt_const (0 : ℝ) (That0 i j)).fun_sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((That0 * γ0⁻¹ * That0) i j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
    · simp only [That0, ttDeformedTraceRev_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [dThat_lam, Matrix.neg_apply]; ring
  have hx1That_lam : HasDerivAt
      (fun lam ↦ stressTrace (glam lam eps0) (ttDeformedTraceRev γ0 T0 lam)) d_lam_x1That 0 := by
    refine ((hasDerivAt_fin2_mul_trace hglam_inv_lam hThat_lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
    · rw [stressTrace_def]
    · rw [hglam0, hThat0]; dsimp only [d_lam_ginv, dThat_lam, d_lam_x1That]
      rw [Matrix.smul_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_neg, smul_eq_mul]; simp only [Matrix.mul_assoc]; ring
  have hTlam_lam : ∀ i j, HasDerivAt (fun lam ↦ Tlam lam eps0 i j) (d_lam_T i j) 0 := fun i j ↦ by
    refine (((hThat_lam i j).fun_sub (hx1That_lam.fun_mul (hglam_lam i j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
    · dsimp only [Tlam, glam, γ0, T0]
      rw [ttDeformedStress_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · rw [hglam0, hThat0]
      simp only [d_lam_T, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hM_diff : ∀ i j, HasDerivAt (fun e ↦ ((γ e)⁻¹ * T e) i j) ((Y - X * M) i j) eps0 :=
    fun i j ↦ by
      refine (hasDerivAt_fin2_mul hγinv_diff hT_diff i j).congr_deriv ?_
      dsimp only [d_eps_ginv, Y, X, M, γ0, T0]
      rw [Matrix.neg_mul, add_comm, ← sub_eq_add_neg]; simp only [Matrix.mul_assoc]
  have hott_diff : HasDerivAt (fun e ↦ ttbarOperator (γ e) (T e)) d_ott eps0 := by
    refine (((hasDerivAt_fin2_mul_trace hM_diff hM_diff).fun_sub
      (hx1_diff.fun_mul hx1_diff)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
    · rw [ttbarOperator_def, stressSqTrace_def, sq]
    · change ((Y - X * M) * M + M * (Y - X * M)).trace -
          (d_eps_x1 * stressTrace γ0 T0 + stressTrace γ0 T0 * d_eps_x1) =
          2 * (M * (Y - X * M)).trace - 2 * stressTrace γ0 T0 * d_eps_x1
      rw [Matrix.trace_add, Matrix.trace_mul_comm (Y - X * M) M]; ring
  refine ⟨δginv, Real.sqrt (-γ0.det) * ((1 / 2 : ℝ) * X.trace * ttbarOperator γ0 T0 + d_ott),
    hδginv_spec, ?_, ?_⟩
  · refine ((hasDerivAt_sqrt_neg_det (by rw [hglam0]; exact hγ) hglam_lam).fun_mul
      (hasDerivAt_fin2_mul_trace hTlam_lam hδginv_lam)).congr_deriv ?_
    rw [hglam0, hTlam0, hδginv0, Matrix.trace_add]
    have halg : ((1 / 2 : ℝ) * (γ0⁻¹ * dg_lam).trace) * (T0 * d_eps_ginv).trace +
        (d_lam_T * d_eps_ginv).trace + (T0 * d_lam_d_eps_ginv).trace =
        (1 / 2 : ℝ) * X.trace * ttbarOperator γ0 T0 + d_ott :=
      ttbar_variational_flow_alg (γ := γ0) (T := T0) (dγ := γ') (dT := T') hγ.ne.isUnit
    rw [← halg]; ring
  · refine ((hasDerivAt_sqrt_neg_det hγ hγ_diff).fun_mul hott_diff).congr_deriv ?_
    change ((1 / 2 : ℝ) * Real.sqrt (-γ0.det) * X.trace) * ttbarOperator γ0 T0 +
        Real.sqrt (-γ0.det) * d_ott = _; ring

/-- Determinant factorization along the $T\overline{T}$ deformation:
$\det(\gamma^{(\lambda)}) = \det(\gamma)\,\det(I - \lambda \gamma^{-1} \widehat{T})^2$. -/
theorem ttDeformedMetric_det {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) (lam : ℝ) :
    (ttDeformedMetric γ T lam).det =
      γ.det * ((1 - lam • (γ⁻¹ * traceReversed γ T)).det) ^ 2 := by
  rw [ttDeformedMetric_eq_mul_sq hγ lam, Matrix.det_mul, Matrix.det_mul, mul_assoc, sq]

/-- Nondegenerate $T\overline{T}$ deformations preserve negative determinant. -/
theorem ttDeformedMetric_det_neg {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hγ : γ.det < 0) (hglam : (ttDeformedMetric γ T lam).det ≠ 0) :
    (ttDeformedMetric γ T lam).det < 0 := by
  rw [ttDeformedMetric_det hγ.ne.isUnit lam] at hglam ⊢
  have hd : (1 - lam • (γ⁻¹ * traceReversed γ T)).det ≠ 0 := by
    intro h0
    apply hglam
    rw [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  exact mul_neg_of_neg_of_pos hγ (sq_pos_of_ne_zero hd)

private theorem ttDeformed_inv_mul_traceRev {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam0 : ℝ}
    (hγ : IsUnit γ.det) (hg0 : IsUnit (ttDeformedMetric γ T lam0).det) :
    let A := γ⁻¹ * traceReversed γ T
    let B := 1 - lam0 • A
    IsUnit B.det ∧
      (ttDeformedMetric γ T lam0)⁻¹ * ttDeformedTraceRev γ T lam0 = B⁻¹ * A := by
  intro A B
  have hB : IsUnit B.det := by
    have hdet := ttDeformedMetric_det (T := T) hγ lam0
    have hne : B.det ≠ 0 := by
      intro h0
      apply hg0.ne_zero
      rw [hdet, h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact hne.isUnit
  refine ⟨hB, ?_⟩
  have hγA : γ * A = traceReversed γ T := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
  have hAB : A * B = B * A := by
    dsimp only [B]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hg_eq : ttDeformedMetric γ T lam0 = γ * B * B := ttDeformedMetric_eq_mul_sq hγ lam0
  have hTh_eq : ttDeformedTraceRev γ T lam0 = γ * A * B := by
    rw [ttDeformedTraceRev_eq_mul, hγA]
  have hg_inv : (ttDeformedMetric γ T lam0)⁻¹ = B⁻¹ * (B⁻¹ * γ⁻¹) := by
    rw [hg_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc
    (ttDeformedMetric γ T lam0)⁻¹ * ttDeformedTraceRev γ T lam0
        = (B⁻¹ * (B⁻¹ * γ⁻¹)) * ((γ * A) * B) := by rw [hg_inv, hTh_eq]
    _ = B⁻¹ * B⁻¹ * (γ⁻¹ * γ) * (A * B) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (B⁻¹ * B) * A := by
          rw [Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one, hAB]
          simp only [Matrix.mul_assoc]
    _ = B⁻¹ * A := by rw [Matrix.nonsing_inv_mul B hB, Matrix.mul_one]

/-- Semigroup composition law for the $T\overline{T}$-deformed metric:
$(\gamma^{(\lambda_0)})^{(s)} = \gamma^{(\lambda_0 + s)}$ whenever both $\gamma$ and
$\gamma^{(\lambda_0)}$ are invertible. -/
theorem ttDeformedMetric_comp {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam0 : ℝ}
    (hγ : IsUnit γ.det) (hg0 : IsUnit (ttDeformedMetric γ T lam0).det) (s : ℝ) :
    ttDeformedMetric (ttDeformedMetric γ T lam0) (ttDeformedStress γ T lam0) s =
      ttDeformedMetric γ T (lam0 + s) := by
  let A := γ⁻¹ * traceReversed γ T
  let B := 1 - lam0 • A
  obtain ⟨hB, hinv⟩ := ttDeformed_inv_mul_traceRev hγ hg0
  let C := 1 - s • (B⁻¹ * A)
  have hAB : A * B = B * A := by
    dsimp only [B]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hBC : B * C = 1 - (lam0 + s) • A := by
    dsimp only [C]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
    dsimp only [B]
    rw [add_smul, sub_sub]
  have hCB : C * B = 1 - (lam0 + s) • A := by
    dsimp only [C]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc B⁻¹ A B, hAB,
      ← Matrix.mul_assoc B⁻¹ B A, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    dsimp only [B]
    rw [add_smul, sub_sub]
  rw [ttDeformedMetric_eq_mul_sq hg0 s, ttDeformedStress_traceReversed hg0, hinv,
    ttDeformedMetric_eq_mul_sq hγ lam0, ttDeformedMetric_eq_mul_sq hγ (lam0 + s)]
  change γ * B * B * C * C = γ * (1 - (lam0 + s) • A) * (1 - (lam0 + s) • A)
  calc
    γ * B * B * C * C = γ * B * (B * C) * C := by simp only [Matrix.mul_assoc]
    _ = γ * B * (C * B) * C := by rw [hBC, ← hCB]
    _ = γ * (B * C) * (B * C) := by simp only [Matrix.mul_assoc]
    _ = γ * (1 - (lam0 + s) • A) * (1 - (lam0 + s) • A) := by rw [hBC]

/-- Semigroup composition law for the $T\overline{T}$-deformed trace-reversed stress tensor:
$\widehat{T}^{(\lambda_0, s)} = \widehat{T}^{(\lambda_0 + s)}$ whenever both $\gamma$ and
$\gamma^{(\lambda_0)}$ are invertible. -/
theorem ttDeformedTraceRev_comp {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam0 : ℝ}
    (hγ : IsUnit γ.det) (hg0 : IsUnit (ttDeformedMetric γ T lam0).det) (s : ℝ) :
    ttDeformedTraceRev (ttDeformedMetric γ T lam0) (ttDeformedStress γ T lam0) s =
      ttDeformedTraceRev γ T (lam0 + s) := by
  let A := γ⁻¹ * traceReversed γ T
  let B := 1 - lam0 • A
  obtain ⟨hB, hinv⟩ := ttDeformed_inv_mul_traceRev hγ hg0
  have hBC : B * (1 - s • (B⁻¹ * A)) = 1 - (lam0 + s) • A := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
    dsimp only [B]
    rw [add_smul, sub_sub]
  rw [ttDeformedTraceRev_eq_mul, ttDeformedStress_traceReversed hg0, hinv,
    ttDeformedTraceRev_eq_mul, ttDeformedTraceRev_eq_mul, Matrix.mul_assoc]
  exact congrArg (traceReversed γ T * ·) hBC

/-- Semigroup composition law for the $T\overline{T}$-deformed stress tensor:
$(T^{(\lambda_0)})^{(s)} = T^{(\lambda_0 + s)}$ whenever both $\gamma$ and
$\gamma^{(\lambda_0)}$ are invertible. -/
theorem ttDeformedStress_comp {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam0 : ℝ}
    (hγ : IsUnit γ.det) (hg0 : IsUnit (ttDeformedMetric γ T lam0).det) (s : ℝ) :
    ttDeformedStress (ttDeformedMetric γ T lam0) (ttDeformedStress γ T lam0) s =
      ttDeformedStress γ T (lam0 + s) := by
  rw [ttDeformedStress_def, ttDeformedMetric_comp hγ hg0 s, ttDeformedTraceRev_comp hγ hg0 s,
    ← ttDeformedStress_def]

private theorem hasDerivAt_ttDeformed_pair
    {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 lam0 : ℝ}
    (hγ : IsUnit (γ eps0).det)
    (hglam : IsUnit (ttDeformedMetric (γ eps0) (T eps0) lam0).det)
    (hγ_diff : ∀ i j, HasDerivAt (fun e ↦ γ e i j) (γ' i j) eps0)
    (hT_diff : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) :
    ∃ γ1' T1' : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, HasDerivAt (fun e ↦ ttDeformedMetric (γ e) (T e) lam0 i j) (γ1' i j) eps0) ∧
      (∀ i j, HasDerivAt (fun e ↦ ttDeformedStress (γ e) (T e) lam0 i j) (T1' i j) eps0) := by
  let γ0 := γ eps0; let T0 := T eps0; let That0 := traceReversed γ0 T0
  let dγinv := -(γ0⁻¹ * γ' * γ0⁻¹)
  have hγinv : ∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j) (dγinv i j) eps0 := fun i j ↦ by
    simpa only [dγinv, γ0, Matrix.neg_apply] using
      hasDerivAt_matrix_inv (A' := fun _ ↦ γ') (eventually_isUnit_det hγ.ne_zero hγ_diff)
        hγ_diff i j
  let dx1 := (γ0⁻¹ * T' - γ0⁻¹ * γ' * γ0⁻¹ * T0).trace
  have hx1 : HasDerivAt (fun e ↦ stressTrace (γ e) (T e)) dx1 eps0 :=
    hasDerivAt_stressTrace hγinv hT_diff
  let dThat := T' - dx1 • γ0 - stressTrace γ0 T0 • γ'
  have hThat : ∀ i j, HasDerivAt (fun e ↦ traceReversed (γ e) (T e) i j) (dThat i j) eps0 :=
    fun i j ↦ by
      refine (((hT_diff i j).fun_sub (hx1.fun_mul (hγ_diff i j))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
      · simp only [traceReversed_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [dThat, γ0, T0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let dQ := (dThat * γ0⁻¹ + That0 * dγinv) * That0 + (That0 * γ0⁻¹) * dThat
  have hQ : ∀ i j, HasDerivAt
      (fun e ↦ (traceReversed (γ e) (T e) * (γ e)⁻¹ * traceReversed (γ e) (T e)) i j)
      (dQ i j) eps0 :=
    hasDerivAt_fin2_mul (hasDerivAt_fin2_mul hThat hγinv) hThat
  let γ1' := γ' - (2 * lam0) • dThat + lam0 ^ 2 • dQ
  have hγ1 : ∀ i j, HasDerivAt (fun e ↦ ttDeformedMetric (γ e) (T e) lam0 i j) (γ1' i j) eps0 :=
    fun i j ↦ by
      refine ((((hγ_diff i j).fun_sub ((hThat i j).const_mul (2 * lam0))).fun_add
        ((hQ i j).const_mul (lam0 ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
      · simp only [ttDeformedMetric_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
      · simp only [γ1', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  let dThat1 := dThat - lam0 • dQ
  have hThat1 : ∀ i j, HasDerivAt (fun e ↦ ttDeformedTraceRev (γ e) (T e) lam0 i j)
      (dThat1 i j) eps0 := fun i j ↦ by
    refine (((hThat i j).fun_sub ((hQ i j).const_mul lam0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
    · simp only [ttDeformedTraceRev_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [dThat1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  let g10 := ttDeformedMetric γ0 T0 lam0
  let That10 := ttDeformedTraceRev γ0 T0 lam0
  let dg1inv := -(g10⁻¹ * γ1' * g10⁻¹)
  have hg1inv : ∀ i j, HasDerivAt (fun e ↦ (ttDeformedMetric (γ e) (T e) lam0)⁻¹ i j)
      (dg1inv i j) eps0 := fun i j ↦ by
    simpa only [dg1inv, g10, γ0, T0, Matrix.neg_apply] using
      hasDerivAt_matrix_inv (A := fun e ↦ ttDeformedMetric (γ e) (T e) lam0)
        (A' := fun _ ↦ γ1') (eventually_isUnit_det hglam.ne_zero hγ1) hγ1 i j
  let dx1_1 := (g10⁻¹ * dThat1 - g10⁻¹ * γ1' * g10⁻¹ * That10).trace
  have hx1_1 : HasDerivAt
      (fun e ↦ stressTrace (ttDeformedMetric (γ e) (T e) lam0)
        (ttDeformedTraceRev (γ e) (T e) lam0)) dx1_1 eps0 :=
    hasDerivAt_stressTrace hg1inv hThat1
  let T1' := dThat1 - dx1_1 • g10 - stressTrace g10 That10 • γ1'
  have hT1 : ∀ i j, HasDerivAt (fun e ↦ ttDeformedStress (γ e) (T e) lam0 i j) (T1' i j) eps0 :=
    fun i j ↦ by
      refine (((hThat1 i j).fun_sub (hx1_1.fun_mul (hγ1 i j))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
      · simp only [ttDeformedStress_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [T1', g10, That10, γ0, T0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  exact ⟨γ1', T1', hγ1, hT1⟩

/-- General-$\lambda$ $T\overline{T}$ variational flow identity along any differentiable
1-parameter variation $(\gamma(\epsilon), T(\epsilon))$ with Lorentzian
$\det \gamma(\epsilon_0) < 0$ and nondegenerate $\det \gamma^{(\lambda_0)}(\epsilon_0) \ne 0$:
the $\lambda$-derivative at $\lambda = \lambda_0$ of
$\sqrt{-\det \gamma^{(\lambda)}}\,
\mathrm{tr}\bigl(T^{(\lambda)} \delta((\gamma^{(\lambda)})^{-1})\bigr)$ equals the
$\epsilon$-variation
$\delta\bigl(\sqrt{-\det \gamma^{(\lambda_0)}}\,
\mathcal{O}_{T\overline{T}}(\gamma^{(\lambda_0)}, T^{(\lambda_0)})\bigr)$ at
$\epsilon = \epsilon_0$. -/
theorem ttbar_variational_flow
    {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 lam0 : ℝ}
    (hγ : (γ eps0).det < 0)
    (hglam : (ttDeformedMetric (γ eps0) (T eps0) lam0).det ≠ 0)
    (hγ_diff : ∀ i j, HasDerivAt (fun e ↦ γ e i j) (γ' i j) eps0)
    (hT_diff : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) :
    let glam : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun lam e ↦ ttDeformedMetric (γ e) (T e) lam
    let Tlam : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun lam e ↦ ttDeformedStress (γ e) (T e) lam
    ∃ (δginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ),
      (∀ᶠ lam in nhds lam0, ∀ i j,
        HasDerivAt (fun e ↦ (glam lam e)⁻¹ i j) (δginv lam i j) eps0) ∧
      HasDerivAt (fun lam ↦ Real.sqrt (-(glam lam eps0).det) *
        (Tlam lam eps0 * δginv lam).trace) v lam0 ∧
      HasDerivAt (fun e ↦ Real.sqrt (-(glam lam0 e).det) *
        ttbarOperator (glam lam0 e) (Tlam lam0 e)) v eps0 := by
  intro glam Tlam
  let γ1 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e ↦ glam lam0 e
  let T1 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e ↦ Tlam lam0 e
  have hγ1_neg : (γ1 eps0).det < 0 := ttDeformedMetric_det_neg hγ hglam
  obtain ⟨γ1', T1', hγ1_diff, hT1_diff⟩ :=
    hasDerivAt_ttDeformed_pair hγ.ne.isUnit hglam.isUnit hγ_diff hT_diff
  obtain ⟨δginv1, v, h1, h2, h3⟩ :=
    ttbar_variational_flow_at_zero hγ1_neg hγ1_diff hT1_diff
  have hγ_nhds : ∀ᶠ e in nhds eps0, IsUnit (γ e).det :=
    eventually_isUnit_det hγ.ne hγ_diff
  have hγ1_nhds : ∀ᶠ e in nhds eps0, IsUnit (γ1 e).det :=
    eventually_isUnit_det hglam hγ1_diff
  refine ⟨fun lam ↦ δginv1 (lam - lam0), v, ?_, ?_, h3⟩
  · have hcont : ContinuousAt (fun lam : ℝ ↦ lam - lam0) lam0 :=
      continuousAt_id.fun_sub continuousAt_const
    have h1' : ∀ᶠ s in nhds (lam0 - lam0), ∀ i j,
        HasDerivAt (fun e ↦ (ttDeformedMetric (γ1 e) (T1 e) s)⁻¹ i j) (δginv1 s i j) eps0 := by
      rwa [sub_self]
    have hshift := hcont.eventually h1'
    filter_upwards [hshift] with lam hlam i j
    refine (hlam i j).congr_of_eventuallyEq ?_
    filter_upwards [hγ_nhds, hγ1_nhds] with e he he1
    dsimp only [γ1, T1, glam, Tlam]
    rw [ttDeformedMetric_comp he he1 (lam - lam0), add_sub_cancel]
  · have h2' : HasDerivAt
        (fun s ↦ Real.sqrt (-(ttDeformedMetric (γ1 eps0) (T1 eps0) s).det) *
          (ttDeformedStress (γ1 eps0) (T1 eps0) s * δginv1 s).trace) v (lam0 - lam0) := by
      rwa [sub_self]
    have hcomp :=
      HasDerivAt.comp (h := fun x : ℝ ↦ x - lam0) lam0 h2' ((hasDerivAt_id' lam0).sub_const lam0)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv
      (mul_one v)
    dsimp only [Function.comp_def, γ1, T1, glam, Tlam]
    rw [ttDeformedMetric_comp hγ.ne.isUnit hglam.isUnit (lam - lam0),
      ttDeformedStress_comp hγ.ne.isUnit hglam.isUnit (lam - lam0), add_sub_cancel]

private theorem hasDerivAt_rootTTOpSq {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 : ℝ}
    (hγ_nhds : ∀ᶠ e in nhds eps0, IsUnit (γ e).det)
    (hγinv : ∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j)
      ((-((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹)) i j) eps0)
    (hTt : ∀ i j, HasDerivAt (fun e ↦ tracelessPart (γ e) (T e) i j)
      ((T' - ((1 / 2 : ℝ) * ((γ eps0)⁻¹ * T' - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * T eps0).trace) •
        γ eps0 - ((1 / 2 : ℝ) * stressTrace (γ eps0) (T eps0)) • γ') i j) eps0) :
    let dTt := T' - ((1 / 2 : ℝ) *
      ((γ eps0)⁻¹ * T' - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * T eps0).trace) • γ eps0 -
      ((1 / 2 : ℝ) * stressTrace (γ eps0) (T eps0)) • γ'
    let Tt0 := tracelessPart (γ eps0) (T eps0)
    HasDerivAt (fun e ↦ rootTTOpSq (γ e) (T e))
      ((γ eps0)⁻¹ * Tt0 * ((γ eps0)⁻¹ * dTt - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * Tt0)).trace
      eps0 := by
  intro dTt Tt0
  have hsq_eq : (fun e ↦ rootTTOpSq (γ e) (T e)) =ᶠ[nhds eps0]
      (fun e ↦ (1 / 2 : ℝ) * stressSqTrace (γ e) (tracelessPart (γ e) (T e))) := by
    filter_upwards [hγ_nhds] with e he
    exact rootTTOpSq_eq_traceless he
  have hM_deriv : ∀ i j, HasDerivAt (fun e ↦ ((γ e)⁻¹ * tracelessPart (γ e) (T e)) i j)
      (((γ eps0)⁻¹ * dTt - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * Tt0) i j) eps0 := by
    intro i j
    refine (hasDerivAt_fin2_mul (A' := -((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹)) (B' := dTt)
      hγinv hTt i j).congr_deriv ?_
    rw [Matrix.neg_mul, add_comm, ← sub_eq_add_neg]
  have hsq_deriv := (hasDerivAt_fin2_mul_trace hM_deriv hM_deriv).const_mul (1 / 2 : ℝ)
  refine (hsq_deriv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hsq_eq] with e he
    rw [he, stressSqTrace_def]
  · set M0 := (γ eps0)⁻¹ * Tt0
    set M' := (γ eps0)⁻¹ * dTt - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * Tt0
    rw [Matrix.trace_add, Matrix.trace_mul_comm M' M0]
    ring

/-- Variational form of eqs. (755) and (768) along any differentiable family
$(\gamma(\epsilon), T(\epsilon))$: $\mathrm{tr}(T^{(\mu)} \delta((\gamma^{(\mu)})^{-1})) =
\mathrm{tr}(T \delta(\gamma^{-1}))$. -/
theorem rootTTDeformed_variational_invariant
    {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 : ℝ}
    (hγ : IsUnit (γ eps0).det) (hR : 0 < rootTTOpSq (γ eps0) (T eps0))
    (hγ_diff : ∀ i j, HasDerivAt (fun e ↦ γ e i j) (γ' i j) eps0)
    (hT_diff : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) (mu : ℝ) :
    let gmu : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e ↦ rootTTDeformedMetric (γ e) (T e) mu
    let Tmu : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e ↦ rootTTDeformedStress (γ e) (T e) mu
    ∃ (dgmu_inv dγ_inv : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, HasDerivAt (fun e ↦ (gmu e)⁻¹ i j) (dgmu_inv i j) eps0) ∧
      (∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j) (dγ_inv i j) eps0) ∧
      (Tmu eps0 * dgmu_inv).trace = (T eps0 * dγ_inv).trace := by
  intro gmu Tmu
  have hγ_cont : ContinuousAt (fun e ↦ (γ e).det) eps0 := by
    simp only [Matrix.det_fin_two]
    exact ((hγ_diff 0 0).continuousAt.mul (hγ_diff 1 1).continuousAt).sub
      ((hγ_diff 0 1).continuousAt.mul (hγ_diff 1 0).continuousAt)
  have hγ_nhds : ∀ᶠ e in nhds eps0, IsUnit (γ e).det :=
    (hγ_cont.eventually_ne hγ.ne_zero).mono fun _ h ↦ h.isUnit
  have hγinv_deriv : ∀ i j, HasDerivAt (fun e ↦ (γ e)⁻¹ i j)
      ((-((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹)) i j) eps0 := by
    intro i j
    simpa only [Matrix.neg_apply] using hasDerivAt_matrix_inv (A' := fun _ ↦ γ') hγ_nhds hγ_diff i j
  have hx1_deriv := hasDerivAt_stressTrace hγinv_deriv hT_diff
  let x1' := ((γ eps0)⁻¹ * T' - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * T eps0).trace
  let dTt := T' - ((1 / 2 : ℝ) * x1') • γ eps0 - ((1 / 2 : ℝ) * stressTrace (γ eps0) (T eps0)) • γ'
  have hTt_deriv : ∀ i j, HasDerivAt (fun e ↦ tracelessPart (γ e) (T e) i j) (dTt i j) eps0 := by
    intro i j
    have hprod := (hx1_deriv.const_mul (1 / 2 : ℝ)).mul (hγ_diff i j)
    refine (((hT_diff i j).sub hprod).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
    · simp only [tracelessPart_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.mul_apply]
    · simp only [dTt, x1', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR2_deriv := hasDerivAt_rootTTOpSq hγ_nhds hγinv_deriv hTt_deriv
  let R0 := rootTTOperator (γ eps0) (T eps0)
  have hR0_pos : 0 < R0 := rootTTOperator_pos hR
  let Tt0 := tracelessPart (γ eps0) (T eps0)
  let dR := (1 / (2 * R0)) *
      ((γ eps0)⁻¹ * Tt0 * ((γ eps0)⁻¹ * dTt - (γ eps0)⁻¹ * γ' * (γ eps0)⁻¹ * Tt0)).trace
  have hR_deriv : HasDerivAt (fun e ↦ rootTTOperator (γ e) (T e)) dR eps0 := by
    refine ((hR2_deriv.sqrt hR.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv ?_
    · rw [rootTTOperator_def]
    · simp only [dR, R0, Tt0, dTt, x1', rootTTOperator_def]; ring
  let dgmu := Real.cosh mu • γ' + (Real.sinh mu / R0) • dTt - (Real.sinh mu * dR / R0 ^ 2) • Tt0
  have hgmu_deriv : ∀ i j, HasDerivAt (fun e ↦ gmu e i j) (dgmu i j) eps0 := by
    intro i j
    have h1 := (hγ_diff i j).const_mul (Real.cosh mu)
    have h2 := ((hasDerivAt_const eps0 (Real.sinh mu)).div hR_deriv hR0_pos.ne').mul
      (hTt_deriv i j)
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun e ↦ ?_)).congr_deriv
      ?_
    · dsimp [gmu]
      rw [rootTTDeformedMetric_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_comm (Real.sinh mu)]
    · have hR_ne : rootTTOperator (γ eps0) (T eps0) ≠ 0 := hR0_pos.ne'
      simp only [dgmu, R0, Tt0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.div_apply]
      field_simp [hR_ne]
      ring
  have hgmu_nhds : ∀ᶠ e in nhds eps0, IsUnit (gmu e).det := by
    have hR_nhds : ∀ᶠ e in nhds eps0, 0 < rootTTOpSq (γ e) (T e) :=
      continuousAt_const.eventually_lt hR2_deriv.continuousAt hR
    filter_upwards [hγ_nhds, hR_nhds] with e he hRe
    dsimp [gmu]
    rw [rootTTDeformedMetric_det he hRe mu]
    exact he
  have hgmu_inv_deriv := hasDerivAt_matrix_inv (A' := fun _ ↦ dgmu) hgmu_nhds hgmu_deriv
  refine ⟨-((gmu eps0)⁻¹ * dgmu * (gmu eps0)⁻¹), -((γ eps0)⁻¹ * γ' * (γ eps0)⁻¹),
    hgmu_inv_deriv, hγinv_deriv, ?_⟩
  rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_neg, Matrix.trace_neg]
  have hid := rootTT_variation_trace_identity (dγ := γ') (dT := T') hγ hR mu
  simpa only [gmu, Tmu, dgmu, dR, dTt, x1', R0, Tt0] using hid

/-- Differential form of the root-$T\overline{T}$ variational flow equation: along any
differentiable 1-parameter variation $(\gamma(\epsilon), T(\epsilon))$ with
$\det \gamma(\epsilon_0) \ne 0$ and $\mathcal{R}^2(\gamma(\epsilon_0), T(\epsilon_0)) > 0$,
the function
$\mu \mapsto \sqrt{-\det \gamma^{(\mu)}}\,
\mathrm{tr}\bigl(T^{(\mu)} \delta((\gamma^{(\mu)})^{-1})\bigr)$ is constant in $\mu$ and
hence has vanishing $\mu$-derivative at every $\mu_0 \in \mathbb{R}$. -/
theorem rootTTDeformed_variational_deriv_zero
    {γ T : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {γ' T' : Matrix (Fin 2) (Fin 2) ℝ} {eps0 : ℝ}
    (hγ : IsUnit (γ eps0).det) (hR : 0 < rootTTOpSq (γ eps0) (T eps0))
    (hγ_diff : ∀ i j, HasDerivAt (fun e ↦ γ e i j) (γ' i j) eps0)
    (hT_diff : ∀ i j, HasDerivAt (fun e ↦ T e i j) (T' i j) eps0) :
    let gmu : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun mu e ↦ rootTTDeformedMetric (γ e) (T e) mu
    let Tmu : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun mu e ↦ rootTTDeformedStress (γ e) (T e) mu
    ∃ δginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ mu i j, HasDerivAt (fun e ↦ (gmu mu e)⁻¹ i j) (δginv mu i j) eps0) ∧
      ∀ mu0 : ℝ, HasDerivAt
        (fun mu ↦ Real.sqrt (-(gmu mu eps0).det) * (Tmu mu eps0 * δginv mu).trace) 0 mu0 := by
  intro gmu Tmu
  have hinv := fun mu ↦ rootTTDeformed_variational_invariant hγ hR hγ_diff hT_diff mu
  choose δginv dγ_inv hδ_diff hdγ_diff htr_eq using hinv
  have hdγ_const : ∀ mu, dγ_inv mu = dγ_inv 0 := fun mu ↦ by
    ext i j
    exact (hdγ_diff mu i j).unique (hdγ_diff 0 i j)
  refine ⟨δginv, hδ_diff, fun mu0 ↦ ?_⟩
  have hc := hasDerivAt_const mu0
    (Real.sqrt (-(γ eps0).det) * (T eps0 * dγ_inv 0).trace)
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun mu ↦ ?_)
  dsimp only [gmu, Tmu]
  rw [htr_eq mu, hdγ_const mu, rootTTDeformedMetric_det hγ hR mu]

end

end Papers.arxiv_2304_08723
