module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Rantzer, "Linear Quadratic Dual
   Control", arXiv:2312.06014v2, https://arxiv.org/abs/2312.06014v2. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06014.Defs

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Riccati Perturbation Bound and Existence of Q-Riccati Solutions

Formalization of the two technical lemmas in the appendix of Anders Rantzer,
*Linear Quadratic Dual Control* (`arXiv:2312.06014v2`, Section `Appendix: Proofs`):

1. **Lemma 3 (`lem:Ricpert0`, lines 459–475)**: Quadratic perturbation inequality
   $\hat\Sigma^\top P \hat\Sigma \preceq \Sigma Q \Sigma + (\beta^2 \rho(\rho + 2) - 1)\Sigma^2$
   under $(\hat\Sigma - \tilde\Sigma)^\top P (\hat\Sigma - \tilde\Sigma) = \Sigma (Q - I) \Sigma$,
   $\tilde\Sigma^\top \tilde\Sigma \preceq \rho^2 \Sigma^2$, $I \preceq Q \preceq \beta^2 I$, and
   $P \preceq \beta^2 I$.
2. **Lemma 4 (`lem:Ricsol`, lines 477–510)**: Existence and uniqueness of a solution
   $I \preceq Q \preceq \bar Q$ to the Q-function Riccati equation (`eqn:Qric`) from a single
   matrix inequality for a stabilizing gain $\bar K$.

## Main declarations

- `Papers.arxiv_2312_06014.riccati_perturbation_bound`: Lemma 3 (`lem:Ricpert0`).
- `Papers.arxiv_2312_06014.tildeSigma_transpose_mul_self_le`: spectral-norm covariance bound
  $\tilde\Sigma^\top \tilde\Sigma \preceq \rho^2 \Sigma^2$ from
  $\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma \Sigma^{-1}\| \le \rho$.
- `Papers.arxiv_2312_06014.existsUnique_qRiccatiSol_of_matrix_ineq`: Lemma 4 (`lem:Ricsol`).

## Source correspondence

- `main.tex` Appendix, Lemma 3 (`lem:Ricpert0`, lines 459–475): `riccati_perturbation_bound`.
- `main.tex` Appendix, Lemma 4 (`lem:Ricsol`, lines 477–510):
  `existsUnique_qRiccatiSol_of_matrix_ineq`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06014

open Matrix Filter Topology
open scoped Matrix MatrixOrder InnerProductSpace

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-! ### Private Quadratic Cauchy–Schwarz and Continuity Helpers -/

section PrivateHelpers

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]

private lemma quadForm_transpose_mul_mul {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (z : n → ℝ) :
    quadForm (Mᵀ * S * M) z = quadForm S (M *ᵥ z) := by
  rw [quadForm_def, quadForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, ← Matrix.mulVec_mulVec]

private lemma quadForm_add {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (u v : n → ℝ) :
    quadForm P (u + v) = quadForm P u + 2 * (u ⬝ᵥ (P *ᵥ v)) + quadForm P v := by
  simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_symm hP u v]
  ring

private lemma quadForm_smul_add {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (t : ℝ) (u v : n → ℝ) :
    quadForm P (u + t • v) = quadForm P u + 2 * t * (u ⬝ᵥ (P *ᵥ v)) + t ^ 2 * quadForm P v := by
  rw [quadForm_add hP u (t • v), quadForm_def, quadForm_def, quadForm_def, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma dotProduct_mulVec_le_sqrt_mul_sqrt {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (u v : n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) ≤ Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v) := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hu : 0 ≤ quadForm P u := quadForm_nonneg hP u
  have hv : 0 ≤ quadForm P v := quadForm_nonneg hP v
  by_cases hv0 : quadForm P v = 0
  · rw [hv0, Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    let t : ℝ := -(quadForm P u + 1) / (2 * (u ⬝ᵥ (P *ᵥ v)))
    have hnonneg := quadForm_nonneg hP (u + t • v)
    rw [quadForm_smul_add hPsymm t u v, hv0, mul_zero, add_zero] at hnonneg
    have h2pos : 0 < 2 * (u ⬝ᵥ (P *ᵥ v)) := by linarith
    have hcancel : 2 * t * (u ⬝ᵥ (P *ᵥ v)) = -(quadForm P u + 1) := by
      dsimp only [t]
      field_simp [h2pos.ne']
    linarith
  · have hvpos : 0 < quadForm P v := lt_of_le_of_ne hv (Ne.symm hv0)
    let a := Real.sqrt (quadForm P u)
    let b := Real.sqrt (quadForm P v)
    have hbpos : 0 < b := Real.sqrt_pos.mpr hvpos
    have ha2 : a ^ 2 = quadForm P u := Real.sq_sqrt hu
    have hb2 : b ^ 2 = quadForm P v := Real.sq_sqrt hv
    have hnonneg := quadForm_nonneg hP (u + (-(a / b)) • v)
    rw [quadForm_smul_add hPsymm (-(a / b)) u v, ← ha2, ← hb2] at hnonneg
    have h1 : (-(a / b)) ^ 2 * b ^ 2 = a ^ 2 := by
      field_simp [hbpos.ne']
    have h2 : 2 * (-(a / b)) * (u ⬝ᵥ (P *ᵥ v)) = -(2 * a * (u ⬝ᵥ (P *ᵥ v)) / b) := by ring
    rw [h1, h2] at hnonneg
    have h3 : 2 * a * (u ⬝ᵥ (P *ᵥ v)) / b ≤ 2 * a ^ 2 := by linarith
    have h4 : 2 * a * (u ⬝ᵥ (P *ᵥ v)) ≤ 2 * a ^ 2 * b :=
      (div_le_iff₀ hbpos).mp h3
    by_cases ha0 : a = 0
    · have ha_quad : quadForm P u = 0 := by rw [← ha2, ha0]; ring
      change u ⬝ᵥ (P *ᵥ v) ≤ a * b
      rw [ha0, zero_mul]
      by_contra hlt
      push Not at hlt
      let s : ℝ := -(u ⬝ᵥ (P *ᵥ v)) / (quadForm P v + 1)
      have hnonneg3 := quadForm_nonneg hP (u + s • v)
      rw [quadForm_smul_add hPsymm s u v, ha_quad, zero_add] at hnonneg3
      have hden : 0 < quadForm P v + 1 := by linarith
      have hcalc3 : 2 * s * (u ⬝ᵥ (P *ᵥ v)) + s ^ 2 * quadForm P v =
          -((u ⬝ᵥ (P *ᵥ v)) ^ 2 * (quadForm P v + 2)) / (quadForm P v + 1) ^ 2 := by
        dsimp only [s]; field_simp [hden.ne']; ring
      rw [hcalc3] at hnonneg3
      have hnum_pos : 0 < (u ⬝ᵥ (P *ᵥ v)) ^ 2 * (quadForm P v + 2) := by positivity
      have hden_pos : 0 < (quadForm P v + 1) ^ 2 := by positivity
      have hneg : -((u ⬝ᵥ (P *ᵥ v)) ^ 2 * (quadForm P v + 2)) / (quadForm P v + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) hden_pos
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
      change u ⬝ᵥ (P *ᵥ v) ≤ a * b
      nlinarith

private lemma quadForm_add_le_sq_add {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (u v : n → ℝ) :
    quadForm P (u + v) ≤ (Real.sqrt (quadForm P u) + Real.sqrt (quadForm P v)) ^ 2 := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hu : 0 ≤ quadForm P u := quadForm_nonneg hP u
  have hv : 0 ≤ quadForm P v := quadForm_nonneg hP v
  have hcs := dotProduct_mulVec_le_sqrt_mul_sqrt hP u v
  rw [quadForm_add hPsymm u v]
  have hsq : (Real.sqrt (quadForm P u) + Real.sqrt (quadForm P v)) ^ 2 =
      quadForm P u + 2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
        quadForm P v := by
    calc (Real.sqrt (quadForm P u) + Real.sqrt (quadForm P v)) ^ 2
        = Real.sqrt (quadForm P u) ^ 2 +
            2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
            Real.sqrt (quadForm P v) ^ 2 := by ring
      _ = quadForm P u + 2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
            quadForm P v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

private lemma tendsto_matrix_inv_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {S : ℕ → Matrix m m ℝ} {Sinf : Matrix m m ℝ}
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : Sinf.PosDef) :
    Tendsto (fun k ↦ (S k)⁻¹) atTop (𝓝 Sinf⁻¹) := by
  have hdet_tendsto : Tendsto (fun k ↦ (S k).det) atTop (𝓝 Sinf.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hS
  have hadj_tendsto : Tendsto (fun k ↦ (S k).adjugate) atTop (𝓝 Sinf.adjugate) :=
    (Continuous.matrix_adjugate continuous_id).continuousAt.tendsto.comp hS
  have hinv_det : Tendsto (fun k ↦ (S k).det⁻¹) atTop (𝓝 Sinf.det⁻¹) :=
    hdet_tendsto.inv₀ hSinf.det_pos.ne'
  have heq : (fun k ↦ (S k)⁻¹) = (fun k ↦ (S k).det⁻¹ • (S k).adjugate) :=
    funext fun k ↦ by simp [Matrix.inv_def]
  rw [heq]
  simpa [Matrix.inv_def] using hinv_det.smul hadj_tendsto

private lemma tendsto_matrix_mul {p n q : Type*} [Fintype n]
    {L : ℕ → Matrix p n ℝ} {Linf : Matrix p n ℝ}
    {R : ℕ → Matrix n q ℝ} {Rinf : Matrix n q ℝ}
    (hL : Tendsto L atTop (𝓝 Linf)) (hR : Tendsto R atTop (𝓝 Rinf)) :
    Tendsto (fun k ↦ L k * R k) atTop (𝓝 (Linf * Rinf)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hL.prodMk_nhds hR)

private lemma tendsto_matrix_sandwich {p n q : Type*} [Fintype n]
    (L : Matrix p n ℝ) (R : Matrix n q ℝ)
    {P : ℕ → Matrix n n ℝ} {Pinf : Matrix n n ℝ}
    (hP : Tendsto P atTop (𝓝 Pinf)) :
    Tendsto (fun k ↦ L * P k * R) atTop (𝓝 (L * Pinf * R)) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul
    continuous_const).continuousAt.tendsto.comp hP

private lemma tendsto_riccatiStep_of_tendsto {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {P : ℕ → Matrix n n ℝ} {Pinf : Matrix n n ℝ}
    (hP : Tendsto P atTop (𝓝 Pinf)) (hPinf : Pinf.PosSemidef) :
    Tendsto (fun k ↦ Matrix.riccatiStep A B 1 1 (P k)) atTop
      (𝓝 (Matrix.riccatiStep A B 1 1 Pinf)) := by
  have hH_tendsto : Tendsto (fun k ↦ Matrix.lqrControlHessian B 1 (P k)) atTop
      (𝓝 (Matrix.lqrControlHessian B 1 Pinf)) := by
    simp only [Matrix.lqrControlHessian_def]
    exact tendsto_const_nhds.add (tendsto_matrix_sandwich Bᵀ B hP)
  have hH_pos : (Matrix.lqrControlHessian B 1 Pinf).PosDef :=
    Matrix.posDef_lqrControlHessian B Matrix.PosDef.one hPinf
  have hH_inv := tendsto_matrix_inv_of_posDef hH_tendsto hH_pos
  simp only [Matrix.riccatiStep_def]
  have ht1 : Tendsto (fun k ↦ (1 : Matrix n n ℝ) + Aᵀ * P k * A) atTop
      (𝓝 (1 + Aᵀ * Pinf * A)) :=
    tendsto_const_nhds.add (tendsto_matrix_sandwich Aᵀ A hP)
  have ht2 : Tendsto (fun k ↦ Aᵀ * P k * B) atTop (𝓝 (Aᵀ * Pinf * B)) :=
    tendsto_matrix_sandwich Aᵀ B hP
  have ht3 : Tendsto (fun k ↦ Bᵀ * P k * A) atTop (𝓝 (Bᵀ * Pinf * A)) :=
    tendsto_matrix_sandwich Bᵀ A hP
  exact ht1.sub (tendsto_matrix_mul (tendsto_matrix_mul ht2 hH_inv) ht3)

end PrivateHelpers

/-! ### Lemma 3 (`lem:Ricpert0`): Riccati Perturbation Inequality -/

section RiccatiPerturbation
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Lemma 3 (`lem:Ricpert0`, `main.tex` lines 459–475)**:
If $\beta, \rho \ge 0$, $\Sigma, P \succeq 0$ with $P \preceq \beta^2 I$ and
$I \preceq Q \preceq \beta^2 I$, $(\hat\Sigma - \tilde\Sigma)^\top P (\hat\Sigma - \tilde\Sigma) =
\Sigma (Q - I) \Sigma$, and $\tilde\Sigma^\top \tilde\Sigma \preceq \rho^2 \Sigma^2$, then
$$\hat\Sigma^\top P \hat\Sigma \preceq \Sigma Q \Sigma + (\beta^2 \rho(\rho + 2) - 1)\Sigma^2.$$ -/
theorem riccati_perturbation_bound {beta rho : ℝ} (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho)
    {hatSigma tildeSigma : Matrix n (n ⊕ m) ℝ}
    {Sigma Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} {P : Matrix n n ℝ}
    (hSigma : Sigma.PosSemidef) (hP : P.PosSemidef)
    (hPb : P ≤ (beta ^ 2) • (1 : Matrix n n ℝ))
    (hQ1 : (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ≤ Q)
    (hQb : Q ≤ (beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))
    (heq : (hatSigma - tildeSigma)ᵀ * P * (hatSigma - tildeSigma) = Sigma * (Q - 1) * Sigma)
    (htilde : tildeSigmaᵀ * tildeSigma ≤ (rho ^ 2) • (Sigma * Sigma)) :
    hatSigmaᵀ * P * hatSigma ≤
      Sigma * Q * Sigma + (beta ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma) := by
  have hQ : Q.PosSemidef := by
    have h := Matrix.PosSemidef.add (Matrix.PosDef.posSemidef Matrix.PosDef.one)
      (Matrix.le_iff.mp hQ1)
    rwa [add_sub_cancel] at h
  have hSigma_symm : Sigma.IsSymm := hSigma.isHermitian.isSymm
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have hQ_symm : Q.IsSymm := hQ.isHermitian.isSymm
  have hlhs_symm : (hatSigmaᵀ * P * hatSigma).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP_symm.eq, Matrix.mul_assoc]
  have hrhs_symm : (Sigma * Q * Sigma +
      (beta ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma)).IsSymm := by
    refine Matrix.IsSymm.add ?_ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSigma_symm.eq, hQ_symm.eq,
        Matrix.mul_assoc]
    · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, hSigma_symm.eq]
  refine le_of_isSymm_of_forall_quadForm_le hlhs_symm hrhs_symm fun z ↦ ?_
  let u : n → ℝ := (hatSigma - tildeSigma) *ᵥ z
  let v : n → ℝ := tildeSigma *ᵥ z
  let s : n ⊕ m → ℝ := Sigma *ᵥ z
  have huv : hatSigma *ᵥ z = u + v := by
    dsimp only [u, v]
    rw [Matrix.sub_mulVec, sub_add_cancel]
  have hlhs_eq : quadForm (hatSigmaᵀ * P * hatSigma) z = quadForm P (u + v) := by
    rw [quadForm_transpose_mul_mul, huv]
  have ha2 : quadForm P u = quadForm (Q - 1) s := by
    have h1 : quadForm P u = quadForm ((hatSigma - tildeSigma)ᵀ * P * (hatSigma - tildeSigma)) z :=
      (quadForm_transpose_mul_mul (hatSigma - tildeSigma) P z).symm
    have hsym : Sigma * (Q - 1) * Sigma = Sigmaᵀ * (Q - 1) * Sigma := by rw [hSigma_symm.eq]
    have h2 : quadForm (Sigma * (Q - 1) * Sigma) z = quadForm (Q - 1) s := by
      rw [hsym, quadForm_transpose_mul_mul]
    rw [h1, heq, h2]
  have hss_nonneg : 0 ≤ s ⬝ᵥ s := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg s
  have hSigma2_eq : quadForm (Sigma * Sigma) z = s ⬝ᵥ s := by
    have h1 : Sigma * Sigma = Sigmaᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * Sigma := by
      rw [hSigma_symm.eq, Matrix.mul_one]
    rw [h1, quadForm_transpose_mul_mul, quadForm_def, Matrix.one_mulVec]
  have hb2 : quadForm P v ≤ (beta * rho * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by
    have hb_le1 : quadForm P v ≤ beta ^ 2 * (v ⬝ᵥ v) := by
      calc quadForm P v ≤ quadForm ((beta ^ 2) • (1 : Matrix n n ℝ)) v := quadForm_le_of_le hPb v
        _ = beta ^ 2 * (v ⬝ᵥ v) := quadForm_smul_one (beta ^ 2) v
    have hv_eq : v ⬝ᵥ v = quadForm (tildeSigmaᵀ * tildeSigma) z := by
      have h1 : tildeSigmaᵀ * tildeSigma = tildeSigmaᵀ * (1 : Matrix n n ℝ) * tildeSigma := by
        rw [Matrix.mul_one]
      rw [h1, quadForm_transpose_mul_mul, quadForm_def, Matrix.one_mulVec]
    have hv_le2 : quadForm (tildeSigmaᵀ * tildeSigma) z ≤ rho ^ 2 * (s ⬝ᵥ s) := by
      calc quadForm (tildeSigmaᵀ * tildeSigma) z
          ≤ quadForm ((rho ^ 2) • (Sigma * Sigma)) z := quadForm_le_of_le htilde z
        _ = rho ^ 2 * quadForm (Sigma * Sigma) z := by
            rw [quadForm_def, quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = rho ^ 2 * (s ⬝ᵥ s) := by rw [hSigma2_eq]
    have hsq_s : Real.sqrt (s ⬝ᵥ s) ^ 2 = s ⬝ᵥ s := Real.sq_sqrt hss_nonneg
    calc quadForm P v ≤ beta ^ 2 * (v ⬝ᵥ v) := hb_le1
      _ = beta ^ 2 * quadForm (tildeSigmaᵀ * tildeSigma) z := by rw [hv_eq]
      _ ≤ beta ^ 2 * (rho ^ 2 * (s ⬝ᵥ s)) :=
          mul_le_mul_of_nonneg_left hv_le2 (sq_nonneg beta)
      _ = (beta * rho * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by
          calc beta ^ 2 * (rho ^ 2 * (s ⬝ᵥ s))
              = beta ^ 2 * (rho ^ 2 * Real.sqrt (s ⬝ᵥ s) ^ 2) := by rw [hsq_s]
            _ = (beta * rho * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by ring
  have ha_le_sq : quadForm (Q - 1) s ≤ (beta * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by
    have hQsub_le : Q - 1 ≤ (beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
      have h1 : Q - 1 ≤ Q := by
        rw [Matrix.le_iff, sub_sub_self]
        exact Matrix.PosDef.posSemidef Matrix.PosDef.one
      exact h1.trans hQb
    have hsq_s : Real.sqrt (s ⬝ᵥ s) ^ 2 = s ⬝ᵥ s := Real.sq_sqrt hss_nonneg
    calc quadForm (Q - 1) s
        ≤ quadForm ((beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) s :=
          quadForm_le_of_le hQsub_le s
      _ = beta ^ 2 * (s ⬝ᵥ s) := quadForm_smul_one (beta ^ 2) s
      _ = (beta * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by
          calc beta ^ 2 * (s ⬝ᵥ s)
              = beta ^ 2 * Real.sqrt (s ⬝ᵥ s) ^ 2 := by rw [hsq_s]
            _ = (beta * Real.sqrt (s ⬝ᵥ s)) ^ 2 := by ring
  have ha_sqrt : Real.sqrt (quadForm P u) ≤ beta * Real.sqrt (s ⬝ᵥ s) := by
    rw [ha2]
    have hnonneg_r : 0 ≤ beta * Real.sqrt (s ⬝ᵥ s) := by positivity
    exact (Real.sqrt_le_sqrt ha_le_sq).trans_eq (Real.sqrt_sq hnonneg_r)
  have hb_sqrt : Real.sqrt (quadForm P v) ≤ beta * rho * Real.sqrt (s ⬝ᵥ s) := by
    have hnonneg_r : 0 ≤ beta * rho * Real.sqrt (s ⬝ᵥ s) := by positivity
    exact (Real.sqrt_le_sqrt hb2).trans_eq (Real.sqrt_sq hnonneg_r)
  have hQ_expand : quadForm (Q - 1) s = quadForm Q s - (s ⬝ᵥ s) := by
    rw [quadForm_def, quadForm_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hrhs_eval : quadForm (Sigma * Q * Sigma +
      (beta ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma)) z =
      quadForm Q s + (beta ^ 2 * rho * (rho + 2) - 1) * (s ⬝ᵥ s) := by
    rw [quadForm_def, Matrix.add_mulVec, dotProduct_add]
    have h1 : z ⬝ᵥ ((Sigma * Q * Sigma) *ᵥ z) = quadForm Q s := by
      have hsym : Sigma * Q * Sigma = Sigmaᵀ * Q * Sigma := by rw [hSigma_symm.eq]
      rw [hsym, ← quadForm_def, quadForm_transpose_mul_mul]
    have h2 : z ⬝ᵥ (((beta ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma)) *ᵥ z) =
        (beta ^ 2 * rho * (rho + 2) - 1) * (s ⬝ᵥ s) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← quadForm_def, hSigma2_eq]
    rw [h1, h2]
  have hsq_s : Real.sqrt (s ⬝ᵥ s) ^ 2 = s ⬝ᵥ s := Real.sq_sqrt hss_nonneg
  have hu_nonneg : 0 ≤ quadForm P u := quadForm_nonneg hP u
  have hv_nonneg : 0 ≤ quadForm P v := quadForm_nonneg hP v
  have hcross : Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v) ≤
      beta ^ 2 * rho * (s ⬝ᵥ s) := by
    calc Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)
        ≤ (beta * Real.sqrt (s ⬝ᵥ s)) * (beta * rho * Real.sqrt (s ⬝ᵥ s)) :=
          mul_le_mul ha_sqrt hb_sqrt (Real.sqrt_nonneg _)
            (mul_nonneg hbeta (Real.sqrt_nonneg _))
      _ = beta ^ 2 * rho * Real.sqrt (s ⬝ᵥ s) ^ 2 := by ring
      _ = beta ^ 2 * rho * (s ⬝ᵥ s) := by rw [hsq_s]
  have hv_bound : quadForm P v ≤ beta ^ 2 * rho ^ 2 * (s ⬝ᵥ s) := by
    calc quadForm P v ≤ (beta * rho * Real.sqrt (s ⬝ᵥ s)) ^ 2 := hb2
      _ = beta ^ 2 * rho ^ 2 * Real.sqrt (s ⬝ᵥ s) ^ 2 := by ring
      _ = beta ^ 2 * rho ^ 2 * (s ⬝ᵥ s) := by rw [hsq_s]
  have hstep1 : quadForm (hatSigmaᵀ * P * hatSigma) z ≤
      (quadForm Q s - s ⬝ᵥ s) + 2 * (beta ^ 2 * rho * (s ⬝ᵥ s)) +
        beta ^ 2 * rho ^ 2 * (s ⬝ᵥ s) := by
    rw [hlhs_eq]
    calc quadForm P (u + v)
        ≤ (Real.sqrt (quadForm P u) + Real.sqrt (quadForm P v)) ^ 2 :=
          quadForm_add_le_sq_add hP u v
      _ = Real.sqrt (quadForm P u) ^ 2 +
            2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
            Real.sqrt (quadForm P v) ^ 2 := by ring
      _ = quadForm P u +
            2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
            quadForm P v := by rw [Real.sq_sqrt hu_nonneg, Real.sq_sqrt hv_nonneg]
      _ = (quadForm Q s - s ⬝ᵥ s) +
            2 * (Real.sqrt (quadForm P u) * Real.sqrt (quadForm P v)) +
            quadForm P v := by rw [ha2, hQ_expand]
      _ ≤ (quadForm Q s - s ⬝ᵥ s) + 2 * (beta ^ 2 * rho * (s ⬝ᵥ s)) +
            beta ^ 2 * rho ^ 2 * (s ⬝ᵥ s) := by linarith [hcross, hv_bound]
  have hid : (quadForm Q s - s ⬝ᵥ s) + 2 * (beta ^ 2 * rho * (s ⬝ᵥ s)) +
      beta ^ 2 * rho ^ 2 * (s ⬝ᵥ s) =
      quadForm Q s + (beta ^ 2 * rho * (rho + 2) - 1) * (s ⬝ᵥ s) := by ring
  rw [hrhs_eval, ← hid]
  exact hstep1

/-- Spectral-norm estimation error bound
$\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma \Sigma^{-1}\| \le \rho$ for $\Sigma \succ 0$
implies $\tilde\Sigma^\top \tilde\Sigma \preceq \rho^2 \Sigma^2$ where
$\tilde\Sigma = \hat\Sigma - \begin{bmatrix} A & B \end{bmatrix} \Sigma$. -/
theorem tildeSigma_transpose_mul_self_le {rho : ℝ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hSigma : Sigma.PosDef)
    (hatSigma : Matrix n (n ⊕ m) ℝ)
    (hnorm : ‖Matrix.fromCols A B - hatSigma * Sigma⁻¹‖ ≤ rho) :
    (hatSigma - Matrix.fromCols A B * Sigma)ᵀ * (hatSigma - Matrix.fromCols A B * Sigma) ≤
      (rho ^ 2) • (Sigma * Sigma) := by
  have hunit : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hSigma_symm : Sigma.IsSymm := hSigma.isHermitian.isSymm
  have hlhs_symm : ((hatSigma - Matrix.fromCols A B * Sigma)ᵀ *
      (hatSigma - Matrix.fromCols A B * Sigma)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrhs_symm : ((rho ^ 2) • (Sigma * Sigma)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, hSigma_symm.eq]
  refine le_of_isSymm_of_forall_quadForm_le hlhs_symm hrhs_symm fun z ↦ ?_
  let E : Matrix n (n ⊕ m) ℝ := Matrix.fromCols A B - hatSigma * Sigma⁻¹
  let s : n ⊕ m → ℝ := Sigma *ᵥ z
  have htilde_eq : (hatSigma - Matrix.fromCols A B * Sigma) *ᵥ z = -(E *ᵥ s) := by
    have hmat : hatSigma - Matrix.fromCols A B * Sigma = -(E * Sigma) := by
      dsimp only [E]
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      abel
    rw [hmat, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have hlhs : quadForm ((hatSigma - Matrix.fromCols A B * Sigma)ᵀ *
      (hatSigma - Matrix.fromCols A B * Sigma)) z = (E *ᵥ s) ⬝ᵥ (E *ᵥ s) := by
    have h1 : (hatSigma - Matrix.fromCols A B * Sigma)ᵀ *
        (hatSigma - Matrix.fromCols A B * Sigma) =
        (hatSigma - Matrix.fromCols A B * Sigma)ᵀ * (1 : Matrix n n ℝ) *
          (hatSigma - Matrix.fromCols A B * Sigma) := by rw [Matrix.mul_one]
    rw [h1, quadForm_transpose_mul_mul, quadForm_def, Matrix.one_mulVec,
      htilde_eq, neg_dotProduct, dotProduct_neg, neg_neg]
  let se : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 s
  let ese : EuclideanSpace ℝ n := WithLp.toLp 2 (E *ᵥ s)
  have hdot_es : (E *ᵥ s) ⬝ᵥ (E *ᵥ s) = ‖ese‖ ^ 2 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ese]
  have hdot_s : s ⬝ᵥ s = ‖se‖ ^ 2 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [se]
  have hnorm_es : ‖ese‖ ≤ rho * ‖se‖ :=
    (Matrix.l2_opNorm_mulVec E se).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg se))
  have hrhs : quadForm ((rho ^ 2) • (Sigma * Sigma)) z = rho ^ 2 * (s ⬝ᵥ s) := by
    have h1 : Sigma * Sigma = Sigmaᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * Sigma := by
      rw [hSigma_symm.eq, Matrix.mul_one]
    rw [quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← quadForm_def,
      h1, quadForm_transpose_mul_mul, quadForm_def, Matrix.one_mulVec]
  rw [hlhs, hrhs, hdot_es, hdot_s]
  have hsq : ‖ese‖ ^ 2 ≤ (rho * ‖se‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg ese) hnorm_es 2
  linarith [show (rho * ‖se‖) ^ 2 = rho ^ 2 * ‖se‖ ^ 2 by ring]

end RiccatiPerturbation

/-! ### Lemma 4 (`lem:Ricsol`): Existence and Uniqueness of Q-Riccati Solutions -/

section RiccatiExistence
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Lemma 4 (`lem:Ricsol`, `main.tex` lines 477–510)**:
Suppose $\bar Q \succeq I$ and
$\begin{bmatrix} A & B \end{bmatrix}^\top \begin{bmatrix} I \\ \bar K \end{bmatrix}^\top
\bar Q \begin{bmatrix} I \\ \bar K \end{bmatrix} \begin{bmatrix} A & B \end{bmatrix} \preceq
\bar Q - I$.
Then there exists a unique $Q$ with $I \preceq Q \preceq \bar Q$ solving the Q-Riccati equation
`IsQRiccatiSol A B Q`. -/
theorem existsUnique_qRiccatiSol_of_matrix_ineq
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Kbar : Matrix m n ℝ)
    {Qbar : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQbar1 : 1 ≤ Qbar)
    (hineq : (Matrix.fromCols A B)ᵀ * blockQuadGain Qbar Kbar * Matrix.fromCols A B ≤ Qbar - 1) :
    ∃! Q : Matrix (n ⊕ m) (n ⊕ m) ℝ, 1 ≤ Q ∧ Q ≤ Qbar ∧ IsQRiccatiSol A B Q := by
  let Pbar : Matrix n n ℝ := blockQuadGain Qbar Kbar
  have hPbar_ge1 : (1 : Matrix n n ℝ) ≤ Pbar := by
    have h1 : (blockGainVec Kbar)ᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * blockGainVec Kbar ≤ Pbar :=
      transpose_mul_mul_le_transpose_mul_mul hQbar1 (blockGainVec Kbar)
    have h2 : (1 : Matrix n n ℝ) ≤ (blockGainVec Kbar)ᵀ *
        (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * blockGainVec Kbar := by
      rw [Matrix.mul_one, blockGainVec_def, Matrix.transpose_fromRows, Matrix.transpose_one,
        Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.le_iff, add_sub_cancel_left]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      have hpsd := (Matrix.PosDef.posSemidef Matrix.PosDef.one).conjTranspose_mul_mul_same Kbar
      simpa using hpsd
    exact h2.trans h1
  have hPbar_psd : Pbar.PosSemidef := by
    have h := Matrix.PosSemidef.add (Matrix.PosDef.posSemidef Matrix.PosDef.one)
      (Matrix.le_iff.mp hPbar_ge1)
    rwa [add_sub_cancel] at h
  have hAB_Kbar : Matrix.fromCols A B * blockGainVec Kbar = A + B * Kbar := by
    rw [blockGainVec_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  have hPbar_lyap : (1 : Matrix n n ℝ) + (-Kbar)ᵀ * (1 : Matrix m m ℝ) * (-Kbar) +
      (A - B * (-Kbar))ᵀ * Pbar * (A - B * (-Kbar)) ≤ Pbar := by
    have hcongr := transpose_mul_mul_le_transpose_mul_mul hineq (blockGainVec Kbar)
    have hlhs : (blockGainVec Kbar)ᵀ * ((Matrix.fromCols A B)ᵀ * Pbar * Matrix.fromCols A B) *
        blockGainVec Kbar = (A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) := by
      have htr : (Matrix.fromCols A B * blockGainVec Kbar)ᵀ =
          (blockGainVec Kbar)ᵀ * (Matrix.fromCols A B)ᵀ := Matrix.transpose_mul _ _
      calc (blockGainVec Kbar)ᵀ * ((Matrix.fromCols A B)ᵀ * Pbar * Matrix.fromCols A B) *
              blockGainVec Kbar
          = ((blockGainVec Kbar)ᵀ * (Matrix.fromCols A B)ᵀ) * Pbar *
              (Matrix.fromCols A B * blockGainVec Kbar) := by simp only [Matrix.mul_assoc]
        _ = (A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) := by rw [← htr, hAB_Kbar]
    have hrhs : (blockGainVec Kbar)ᵀ * (Qbar - 1) * blockGainVec Kbar =
        Pbar - (1 + Kbarᵀ * Kbar) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← blockQuadGain_def]
      have hid : (blockGainVec Kbar)ᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * blockGainVec Kbar =
          1 + Kbarᵀ * Kbar := by
        rw [Matrix.mul_one, blockGainVec_def, Matrix.transpose_fromRows, Matrix.transpose_one,
          Matrix.fromCols_mul_fromRows, Matrix.one_mul]
      rw [hid]
    rw [hlhs, hrhs] at hcongr
    have hsub_le : (A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) + (1 + Kbarᵀ * Kbar) ≤ Pbar := by
      rw [Matrix.le_iff] at hcongr ⊢
      have heq : Pbar - ((A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) + (1 + Kbarᵀ * Kbar)) =
          Pbar - (1 + Kbarᵀ * Kbar) - (A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) := by abel
      rwa [heq]
    have heq_neg : (1 : Matrix n n ℝ) + (-Kbar)ᵀ * (1 : Matrix m m ℝ) * (-Kbar) +
        (A - B * (-Kbar))ᵀ * Pbar * (A - B * (-Kbar)) =
        (A + B * Kbar)ᵀ * Pbar * (A + B * Kbar) + (1 + Kbarᵀ * Kbar) := by
      simp only [Matrix.mul_one, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        sub_neg_eq_add]
      abel
    rwa [heq_neg]
  let Pseq : ℕ → Matrix n n ℝ := fun k ↦ Matrix.riccatiIter A B 1 1 Pbar k
  have hPseq_psd : ∀ k, (Pseq k).PosSemidef := fun k ↦
    Matrix.posSemidef_riccatiIter A B Matrix.PosSemidef.one Matrix.PosDef.one hPbar_psd k
  have hPseq_antitone : ∀ k, Pseq (k + 1) ≤ Pseq k := by
    intro k
    induction k with
    | zero =>
      dsimp only [Pseq]
      rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero]
      have hjoseph := Matrix.lqr_matrix_joseph_completion_of_squares A B
        Matrix.PosSemidef.one Matrix.PosDef.one hPbar_psd (-Kbar)
      have hstep_le : Matrix.riccatiStep A B 1 1 Pbar ≤
          (1 : Matrix n n ℝ) + (-Kbar)ᵀ * (1 : Matrix m m ℝ) * (-Kbar) +
            (A - B * (-Kbar))ᵀ * Pbar * (A - B * (-Kbar)) := by
        rw [Matrix.le_iff, hjoseph, add_sub_cancel_left,
          ← Matrix.conjTranspose_eq_transpose_of_trivial]
        have hposH := Matrix.posDef_lqrControlHessian B Matrix.PosDef.one hPbar_psd
        exact (Matrix.PosDef.posSemidef hposH).conjTranspose_mul_mul_same _
      exact hstep_le.trans hPbar_lyap
    | succ k ih =>
      dsimp only [Pseq] at ih ⊢
      rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_succ]
      exact Matrix.le_iff.mpr
        (Matrix.posSemidef_riccatiStep_sub_riccatiStep A B
          Matrix.PosSemidef.one Matrix.PosDef.one (hPseq_psd (k + 1)) (Matrix.le_iff.mp ih))
  let Dseq : ℕ → Matrix n n ℝ := fun k ↦ Pbar - Pseq k
  have hD_mono : ∀ k, (Dseq (k + 1) - Dseq k).PosSemidef := by
    intro k
    have heq : Dseq (k + 1) - Dseq k = Pseq k - Pseq (k + 1) := by
      dsimp only [Dseq]; abel
    rw [heq]
    exact Matrix.le_iff.mp (hPseq_antitone k)
  have hD_bdd : ∀ k, (Pbar - Dseq k).PosSemidef := by
    intro k
    have heq : Pbar - Dseq k = Pseq k := by dsimp only [Dseq]; abel
    rw [heq]
    exact hPseq_psd k
  have hD_tendsto : Tendsto Dseq atTop (𝓝 (Matrix.loewnerLim Dseq)) :=
    Matrix.tendsto_loewnerLim hD_mono hD_bdd
  let Pinf : Matrix n n ℝ := Pbar - Matrix.loewnerLim Dseq
  have hPinf_tendsto : Tendsto Pseq atTop (𝓝 Pinf) := by
    have heq : Pseq = fun k ↦ Pbar - Dseq k := funext fun k ↦ by dsimp only [Dseq]; abel
    rw [heq]
    exact tendsto_const_nhds.sub hD_tendsto
  have hPinf_psd : Pinf.PosSemidef :=
    Matrix.posSemidef_sub_loewnerLim hD_mono hD_bdd
  have hPinf_le_Pbar : Pinf ≤ Pbar := by
    rw [Matrix.le_iff]
    have heq : Pbar - Pinf = Matrix.loewnerLim Dseq := by dsimp only [Pinf]; abel
    rw [heq]
    refine Matrix.posSemidef_loewnerLim ?_ hD_mono hD_bdd
    dsimp only [Dseq, Pseq]
    rw [Matrix.riccatiIter_zero, sub_self]
    exact Matrix.PosSemidef.zero
  have hPinf_dare : IsStandardDARE A B Pinf := by
    rw [isStandardDARE_def]
    have h1 := tendsto_riccatiStep_of_tendsto A B hPinf_tendsto hPinf_psd
    have h2 : Tendsto (fun k ↦ Matrix.riccatiStep A B 1 1 (Pseq k)) atTop (𝓝 Pinf) := by
      have heq : (fun k ↦ Matrix.riccatiStep A B 1 1 (Pseq k)) = fun k ↦ Pseq (k + 1) :=
        funext fun k ↦ (Matrix.riccatiIter_succ A B 1 1 Pbar k).symm
      rw [heq]
      exact hPinf_tendsto.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  let Qinf : Matrix (n ⊕ m) (n ⊕ m) ℝ := liftToQ A B Pinf
  have hQinf_ge1 : 1 ≤ Qinf := by
    dsimp only [Qinf]
    rw [liftToQ_def, Matrix.le_iff, add_sub_cancel_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hPinf_psd.conjTranspose_mul_mul_same (Matrix.fromCols A B)
  have hQinf_le_Qbar : Qinf ≤ Qbar := by
    have h1 : (Matrix.fromCols A B)ᵀ * Pinf * Matrix.fromCols A B ≤
        (Matrix.fromCols A B)ᵀ * Pbar * Matrix.fromCols A B :=
      transpose_mul_mul_le_transpose_mul_mul hPinf_le_Pbar (Matrix.fromCols A B)
    have h2 : (Matrix.fromCols A B)ᵀ * Pinf * Matrix.fromCols A B ≤ Qbar - 1 :=
      h1.trans hineq
    dsimp only [Qinf]
    rw [liftToQ_def]
    exact add_le_of_le_sub_left h2
  have hQinf_ric : IsQRiccatiSol A B Qinf := isQRiccatiSol_liftToQ_of_isStandardDARE hPinf_dare
  refine ⟨Qinf, ⟨⟨hQinf_ge1, hQinf_le_Qbar, hQinf_ric⟩, ?_⟩⟩
  intro Q' ⟨hQ'1, _, hQ'ric⟩
  exact eq_of_isQRiccatiSol hQ'1 hQinf_ge1 hQ'ric hQinf_ric

end RiccatiExistence

end Papers.arxiv_2312_06014
