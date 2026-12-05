module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in
   the Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2303_17052.LaxPair
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# One-Fold Darboux Transformation for the Non-Standard Ablowitz--Ladik Lax Pair

Formalizes Section 6 (`\label{sec:5}`, Lemma `\ref{lem-one-fold}`, `\eqref{5.1}`--`\eqref{5.8}`)
of Jinbing Chen and Dmitry E. Pelinovsky, *"Rogue waves arising on the standing periodic waves in
the Ablowitz-Ladik equation"* (`arXiv:2303.17052v1`, `ALwaves.tex`):

* The one-fold Darboux transformation coefficients `darbouxA`, `darbouxB`, transformed potential
  `darbouxPotential` (`\eqref{5.1}`), and Darboux matrix `darbouxMatrix` (`M_n(\lambda)`).
* The determinant identity `det_darbouxMatrix` and uniform non-vanishing spectral parameter
  existence `exists_det_darbouxMatrix_ne_zero`.
* Spatial and temporal propagation of nontriviality (`det_laxSpaceMatrix`,
  `laxSpaceMatrix_mulVec_ne_zero`, `isLaxPairSolution_ne_zero_iff`, `isLaxPairSolution_ne_zero`).
* Spatial and temporal Darboux zero-curvature equations (`darboux_zeroCurvature_space` for
  `\eqref{5.4}` and `darboux_zeroCurvature_time` for `\eqref{5.5}`).
* Darboux potential sequence `darbouxPotentialSeq`, transformed eigenfunction
  `darbouxEigenfunction`, Lax-pair covariance `isLaxPairSolution_darboux`, and Ablowitz--Ladik
  solution invariance `isAblowitzLadikSolution_darboux`.

## Main declarations

* `Papers.arxiv_2303_17052.darbouxA`, `Papers.arxiv_2303_17052.darbouxB`,
  `Papers.arxiv_2303_17052.darbouxPotential`, `Papers.arxiv_2303_17052.darbouxMatrix`:
  one-fold Darboux transformation coefficients, potential, and matrix.
* `Papers.arxiv_2303_17052.det_darbouxMatrix`,
  `Papers.arxiv_2303_17052.exists_det_darbouxMatrix_ne_zero`: determinant formula and
  invertibility parameter selection.
* `Papers.arxiv_2303_17052.det_laxSpaceMatrix`,
  `Papers.arxiv_2303_17052.laxSpaceMatrix_mulVec_ne_zero`,
  `Papers.arxiv_2303_17052.isLaxPairSolution_ne_zero_iff`,
  `Papers.arxiv_2303_17052.isLaxPairSolution_ne_zero`: spatial and temporal propagation of
  nontriviality for the non-standard Lax pair.
* `Papers.arxiv_2303_17052.darboux_zeroCurvature_space`,
  `Papers.arxiv_2303_17052.darboux_zeroCurvature_time`: spatial and temporal Darboux
  zero-curvature identities.
* `Papers.arxiv_2303_17052.darbouxPotentialSeq`,
  `Papers.arxiv_2303_17052.darbouxEigenfunction`,
  `Papers.arxiv_2303_17052.isLaxPairSolution_darboux`,
  `Papers.arxiv_2303_17052.isAblowitzLadikSolution_darboux`: one-fold Darboux covariance for
  the non-standard Lax pair and the focusing Ablowitz--Ladik equation.

## Source correspondence

* `ALwaves.tex` Section 6 (`\label{sec:5}`, Lemma `\ref{lem-one-fold}`,
  `\eqref{5.1}`--`\eqref{5.8}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real

/-! ### One-fold Darboux transformation -/

/-- Darboux matrix diagonal coefficient
$a_n = -\frac{\lambda_1 (|\lambda_1|^2 |p_n|^2 + |q_n|^2)}
{\bar{\lambda}_1 (|p_n|^2 + |\lambda_1|^2 |q_n|^2)}$. -/
noncomputable def darbouxA (lam1 p q : ℂ) : ℂ :=
  -(lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) /
    (starRingEnd ℂ lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)))

theorem darbouxA_def (lam1 p q : ℂ) :
    darbouxA lam1 p q =
      -(lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) /
        (starRingEnd ℂ lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) := by
  rfl

/-- Darboux matrix off-diagonal coefficient
$b_n = \frac{\lambda_1 (1 - |\lambda_1|^4) p_n \bar{q}_n}
{|\lambda_1|^2 (|p_n|^2 + |\lambda_1|^2 |q_n|^2)}$. -/
noncomputable def darbouxB (lam1 p q : ℂ) : ℂ :=
  (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
    ((normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)))

theorem darbouxB_def (lam1 p q : ℂ) :
    darbouxB lam1 p q =
      (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
        ((normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) := by
  rfl

/-- One-fold Darboux transformation of the Ablowitz--Ladik potential:
$\hat{u}_n = -\frac{\lambda_1 (|p_n|^2 + |\lambda_1|^2 |q_n|^2)}
{\bar{\lambda}_1 (|\lambda_1|^2 |p_n|^2 + |q_n|^2)} u_n +
\frac{\lambda_1 (1 - |\lambda_1|^4) p_n \bar{q}_n}
{\bar{\lambda}_1^2 (|\lambda_1|^2 |p_n|^2 + |q_n|^2)}$. -/
noncomputable def darbouxPotential (u lam1 p q : ℂ) : ℂ :=
  -(lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) /
      (starRingEnd ℂ lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) * u +
    (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
      (starRingEnd ℂ lam1 ^ 2 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ)))

theorem darbouxPotential_def (u lam1 p q : ℂ) :
    darbouxPotential u lam1 p q =
      -(lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) /
          (starRingEnd ℂ lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) * u +
        (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
          (starRingEnd ℂ lam1 ^ 2 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) := by
  rfl

/-- One-fold Darboux matrix $M_n(\lambda)$ for the normalized non-standard Lax pair. -/
noncomputable def darbouxMatrix (lam1 p q lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let fac : ℂ :=
    ((Real.sqrt (normSq p + normSq lam1 * normSq q) : ℝ) : ℂ) /
      ((Real.sqrt (normSq lam1 * normSq p + normSq q) : ℝ) : ℂ)
  let a := darbouxA lam1 p q
  let b := darbouxB lam1 p q
  mat2 (fac * (lam + lam⁻¹ * a)) (fac * b)
       (fac * (-starRingEnd ℂ b)) (fac * (lam * starRingEnd ℂ a + lam⁻¹))

theorem darbouxMatrix_def (lam1 p q lam : ℂ) :
    darbouxMatrix lam1 p q lam =
      let fac : ℂ :=
        ((Real.sqrt (normSq p + normSq lam1 * normSq q) : ℝ) : ℂ) /
          ((Real.sqrt (normSq lam1 * normSq p + normSq q) : ℝ) : ℂ)
      let a := darbouxA lam1 p q
      let b := darbouxB lam1 p q
      mat2 (fac * (lam + lam⁻¹ * a)) (fac * b)
           (fac * (-starRingEnd ℂ b)) (fac * (lam * starRingEnd ℂ a + lam⁻¹)) := by
  rfl

private theorem darboux_s_pos {lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    0 < normSq p + normSq lam1 * normSq q := by
  have hl : 0 < normSq lam1 := normSq_pos.2 hlam1
  rcases hpq with hp | hq
  · have hp0 : 0 < normSq p := normSq_pos.2 hp
    have hq0 : 0 ≤ normSq lam1 * normSq q := mul_nonneg hl.le (normSq_nonneg q)
    linarith
  · have hp0 : 0 ≤ normSq p := normSq_nonneg p
    have hq0 : 0 < normSq lam1 * normSq q := mul_pos hl (normSq_pos.2 hq)
    linarith

private theorem darboux_t_pos {lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    0 < normSq lam1 * normSq p + normSq q := by
  have hl : 0 < normSq lam1 := normSq_pos.2 hlam1
  rcases hpq with hp | hq
  · have hp0 : 0 < normSq lam1 * normSq p := mul_pos hl (normSq_pos.2 hp)
    have hq0 : 0 ≤ normSq q := normSq_nonneg q
    linarith
  · have hp0 : 0 ≤ normSq lam1 * normSq p := mul_nonneg hl.le (normSq_nonneg p)
    have hq0 : 0 < normSq q := normSq_pos.2 hq
    linarith

private theorem darboux_s_ne_zero {lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)) ≠ 0 := by
  rw [← ofReal_mul, ← ofReal_add]
  exact ofReal_ne_zero.2 (darboux_s_pos hlam1 hpq).ne'

private theorem darboux_t_ne_zero {lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ)) ≠ 0 := by
  rw [← ofReal_mul, ← ofReal_add]
  exact ofReal_ne_zero.2 (darboux_t_pos hlam1 hpq).ne'

/-- Determinant of the one-fold Darboux matrix:
$\det M_n(\lambda) =
\frac{(\lambda_1^2 - \lambda^2)(\lambda^2 \bar{\lambda}_1^2 - 1)}
{\lambda^2 |\lambda_1|^2}$. -/
theorem det_darbouxMatrix {lam1 p q lam : ℂ} (hlam1 : lam1 ≠ 0) (hlam : lam ≠ 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    Matrix.det (darbouxMatrix lam1 p q lam) =
      (lam1 ^ 2 - lam ^ 2) * (lam ^ 2 * starRingEnd ℂ lam1 ^ 2 - 1) /
        (lam ^ 2 * (normSq lam1 : ℂ)) := by
  rw [darbouxMatrix_def, Matrix.det_fin_two]
  simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
  set S : ℝ := normSq p + normSq lam1 * normSq q
  set T : ℝ := normSq lam1 * normSq p + normSq q
  have hS_pos : 0 < S := darboux_s_pos hlam1 hpq
  have hT_pos : 0 < T := darboux_t_pos hlam1 hpq
  have hsqrtS : ((Real.sqrt S : ℝ) : ℂ) ^ 2 = (S : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hS_pos.le]
  have hsqrtT : ((Real.sqrt T : ℝ) : ℂ) ^ 2 = (T : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hT_pos.le]
  have hS_ne : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS_pos.ne'
  have hT_ne : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT_pos.ne'
  have hl1_conj : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hnl1 : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := by rw [mul_conj]
  have hnp : (normSq p : ℂ) = p * starRingEnd ℂ p := by rw [mul_conj]
  have hnq : (normSq q : ℂ) = q * starRingEnd ℂ q := by rw [mul_conj]
  have hfac_sq :
      (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ)) ^ 2 = (S : ℂ) / (T : ℂ) := by
    rw [div_pow, hsqrtS, hsqrtT]
  have hprod :
      (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) *
          (lam + lam⁻¹ * darbouxA lam1 p q)) *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) *
          (lam * starRingEnd ℂ (darbouxA lam1 p q) + lam⁻¹)) -
      (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) * darbouxB lam1 p q) *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) *
          (-starRingEnd ℂ (darbouxB lam1 p q))) =
      ((S : ℂ) / (T : ℂ)) * ((lam + lam⁻¹ * darbouxA lam1 p q) *
        (lam * starRingEnd ℂ (darbouxA lam1 p q) + lam⁻¹) +
        darbouxB lam1 p q * starRingEnd ℂ (darbouxB lam1 p q)) := by
    linear_combination ((lam + lam⁻¹ * darbouxA lam1 p q) *
        (lam * starRingEnd ℂ (darbouxA lam1 p q) + lam⁻¹) +
        darbouxB lam1 p q * starRingEnd ℂ (darbouxB lam1 p q)) * hfac_sq
  rw [hprod]
  simp only [darbouxA, darbouxB, map_div₀, map_neg, map_mul, map_add, map_sub, map_one, map_pow,
    conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hS_eq : (S : ℂ) = (normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ) := by
    simp only [S]; push_cast; rfl
  have hT_eq : (T : ℂ) = (normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ) := by
    simp only [T]; push_cast; rfl
  rw [← hS_eq, ← hT_eq, hnl1]
  field_simp [hlam1, hl1_conj, hlam, hS_ne, hT_ne]
  rw [hS_eq, hT_eq, hnl1, hnp, hnq]
  ring

/-- For any $\lambda_1 \neq 0$, at least one of $\lambda \in \{1, i\}$ satisfies
$\det M_n(\lambda) \neq 0$ uniformly in $(p_n, q_n) \neq (0, 0)$. -/
theorem exists_det_darbouxMatrix_ne_zero {lam1 : ℂ} (hlam1 : lam1 ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ {p q : ℂ}, (p ≠ 0 ∨ q ≠ 0) →
      Matrix.det (darbouxMatrix lam1 p q lam) ≠ 0 := by
  by_cases h1 : (lam1 ^ 2 - 1 ^ 2) * (1 ^ 2 * starRingEnd ℂ lam1 ^ 2 - 1) ≠ 0
  · refine ⟨1, one_ne_zero, fun hpq ↦ ?_⟩
    rw [det_darbouxMatrix hlam1 one_ne_zero hpq]
    exact div_ne_zero h1
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 (normSq_pos.2 hlam1).ne'))
  · refine ⟨I, I_ne_zero, fun hpq ↦ ?_⟩
    rw [det_darbouxMatrix hlam1 I_ne_zero hpq]
    have hI : (lam1 ^ 2 - I ^ 2) * (I ^ 2 * starRingEnd ℂ lam1 ^ 2 - 1) ≠ 0 := by
      push Not at h1
      have hlam1_sq : lam1 ^ 2 = 1 := by
        rcases mul_eq_zero.1 h1 with h1a | h1b
        · linear_combination h1a
        · have hconj : starRingEnd ℂ (lam1 ^ 2) = 1 := by
            rw [map_pow]
            linear_combination h1b
          have h := congrArg (starRingEnd ℂ) hconj
          simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_one] using h
      have hbar_sq : starRingEnd ℂ lam1 ^ 2 = 1 := by
        rw [← map_pow, hlam1_sq, map_one]
      rw [hlam1_sq, hbar_sq, I_sq]
      norm_num
    exact div_ne_zero hI
      (mul_ne_zero (pow_ne_zero 2 I_ne_zero) (ofReal_ne_zero.2 (normSq_pos.2 hlam1).ne'))

/-- The normalized spatial Lax matrix has unit determinant for every $\lambda \neq 0$. -/
theorem det_laxSpaceMatrix {u lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.det (laxSpaceMatrix u lam) = 1 := by
  rw [laxSpaceMatrix_def, Matrix.det_fin_two]
  simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
  set ru : ℝ := Real.sqrt (1 + normSq u)
  have hru_pos : 0 < 1 + normSq u := by positivity [normSq_nonneg u]
  have hru_ne : (ru : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hru_pos).ne'
  have hru_sq : (ru : ℂ) ^ 2 = 1 + (normSq u : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hru_pos.le]
    push_cast; rfl
  have hnu : (normSq u : ℂ) = u * starRingEnd ℂ u := by rw [mul_conj]
  field_simp [hru_ne, hlam]
  rw [hru_sq, hnu]
  ring

private theorem laxSpaceMatrix_mulVec_backward {u lam : ℂ} (hlam : lam ≠ 0) (v : Fin 2 → ℂ) :
    let v' := Matrix.mulVec (laxSpaceMatrix u lam) v
    let s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
    v 0 = s * (lam⁻¹ * v' 0 - u * v' 1) ∧
      v 1 = s * (starRingEnd ℂ u * v' 0 + lam * v' 1) := by
  intro v' s
  have hpos : 0 < 1 + normSq u := by positivity [normSq_nonneg u]
  have hru_sq : ((Real.sqrt (1 + normSq u) : ℝ) : ℂ) ^ 2 = 1 + (normSq u : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast; rfl
  have hru_ne : ((Real.sqrt (1 + normSq u) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
  have hnu : (normSq u : ℂ) = u * starRingEnd ℂ u := by rw [mul_conj]
  have hv'0 : v' 0 = s * lam * v 0 + s * u * v 1 := by
    simp only [v', s, laxSpaceMatrix_mulVec]
  have hv'1 : v' 1 = (-s * starRingEnd ℂ u) * v 0 + s * lam⁻¹ * v 1 := by
    simp only [v', s, laxSpaceMatrix_mulVec]
  constructor
  · rw [hv'0, hv'1]
    dsimp only [s]
    field_simp [hru_ne, hlam]
    rw [hru_sq, hnu]
    ring
  · rw [hv'0, hv'1]
    dsimp only [s]
    field_simp [hru_ne, hlam]
    rw [hru_sq, hnu]
    ring

/-- Non-vanishing of a vector in $\mathbb{C}^2$ is preserved under multiplication by the
spatial Lax matrix $U(u, \lambda)$ for $\lambda \neq 0$. -/
theorem laxSpaceMatrix_mulVec_ne_zero {u lam : ℂ} (hlam : lam ≠ 0) {v : Fin 2 → ℂ}
    (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    Matrix.mulVec (laxSpaceMatrix u lam) v 0 ≠ 0 ∨
      Matrix.mulVec (laxSpaceMatrix u lam) v 1 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hb0, hb1⟩ := laxSpaceMatrix_mulVec_backward hlam v
  rw [h.1, h.2] at hb0 hb1
  rcases hv with hv0 | hv1
  · exact hv0 (by linear_combination hb0)
  · exact hv1 (by linear_combination hb1)

theorem laxSpaceMatrix_mulVec_ne_zero_iff {u lam : ℂ} (hlam : lam ≠ 0) (v : Fin 2 → ℂ) :
    (Matrix.mulVec (laxSpaceMatrix u lam) v 0 ≠ 0 ∨
      Matrix.mulVec (laxSpaceMatrix u lam) v 1 ≠ 0) ↔
      (v 0 ≠ 0 ∨ v 1 ≠ 0) := by
  refine ⟨?_, laxSpaceMatrix_mulVec_ne_zero hlam⟩
  intro hv'
  by_contra hv
  push Not at hv
  simp only [laxSpaceMatrix_mulVec, hv.1, hv.2, mul_zero, add_zero, ne_eq, not_true_eq_false,
    or_self] at hv'

/-- Every classical solution of the Ablowitz--Ladik equation is continuous in time at each
lattice site. -/
theorem IsAblowitzLadikSolution.continuous {u : ℝ → ℤ → ℂ}
    (hu : IsAblowitzLadikSolution u) (n : ℤ) :
    Continuous (fun t ↦ u t n) :=
  continuous_iff_continuousAt.2 fun t ↦ (hu n t).continuousAt

private theorem fin2_ne_zero_iff (v : Fin 2 → ℂ) :
    (v 0 ≠ 0 ∨ v 1 ≠ 0) ↔ v ≠ 0 := by
  constructor
  · rintro (h | h) hv <;> simp [hv] at h
  · intro hv
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2

private theorem int_iff_of_step {P : ℤ → Prop} (hstep : ∀ k : ℤ, P (k + 1) ↔ P k) :
    ∀ m n : ℤ, P m ↔ P n := by
  have hzero : ∀ m : ℤ, P m ↔ P 0 := by
    intro m
    induction m with
    | zero => exact Iff.rfl
    | succ i ih => exact (hstep i).trans ih
    | pred i ih =>
      have hpred : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := sub_add_cancel _ _
      exact (hstep (-(i : ℤ) - 1)).symm.trans (by rwa [hpred])
  exact fun m n ↦ (hzero m).trans (hzero n).symm

private theorem isLaxPairSolution_eq_zero_of_eq_zero {u : ℝ → ℤ → ℂ} {lam : ℂ}
    {φ : ℝ → ℤ → Fin 2 → ℂ} (hu_cont : ∀ n, Continuous (fun t ↦ u t n))
    (hφ : IsLaxPairSolution u lam φ) (n₀ : ℤ) {t₁ : ℝ} (ht₁ : φ t₁ n₀ = 0) (t₀ : ℝ) :
    φ t₀ n₀ = 0 := by
  let a : ℝ := min t₁ t₀
  let b : ℝ := max t₁ t₀
  let f : ℝ → Fin 2 → ℂ := fun s ↦ φ s n₀
  let f' : ℝ → Fin 2 → ℂ := fun s ↦
    Matrix.mulVec (laxTimeMatrix (u s n₀) (u s (n₀ - 1)) lam) (φ s n₀)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s :=
    fun s ↦ hasDerivAt_pi.2 fun i ↦ hφ.2 n₀ s i
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun s ↦ (hf_deriv s).continuousAt
  let V : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun s ↦ laxTimeMatrix (u s n₀) (u s (n₀ - 1)) lam
  have hV00 : Continuous (fun s ↦ V s 0 0) := by
    simp only [V, laxTimeMatrix_def, mat2_apply_zero_zero]
    have c0 := hu_cont n₀
    have c1 := hu_cont (n₀ - 1)
    fun_prop
  have hV01 : Continuous (fun s ↦ V s 0 1) := by
    simp only [V, laxTimeMatrix_def, mat2_apply_zero_one]
    have c0 := hu_cont n₀
    have c1 := hu_cont (n₀ - 1)
    fun_prop
  have hV10 : Continuous (fun s ↦ V s 1 0) := by
    simp only [V, laxTimeMatrix_def, mat2_apply_one_zero]
    have c0 := hu_cont n₀
    have c1 := hu_cont (n₀ - 1)
    fun_prop
  have hV11 : Continuous (fun s ↦ V s 1 1) := by
    simp only [V, laxTimeMatrix_def, mat2_apply_one_one]
    have c0 := hu_cont n₀
    have c1 := hu_cont (n₀ - 1)
    fun_prop
  let g : ℝ → ℝ := fun s ↦ ‖V s 0 0‖ + ‖V s 0 1‖ + ‖V s 1 0‖ + ‖V s 1 1‖
  have hg_cont : Continuous g :=
    (((hV00.norm.add hV01.norm).add hV10.norm).add hV11.norm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b)
    hg_cont.continuousOn
  let K : ℝ := max C 0
  have hK_nonneg : 0 ≤ K := le_max_right C 0
  have hbound : ∀ s ∈ Set.Ioo a b, ‖f' s‖ ≤ K * ‖f s‖ + 0 := by
    intro s hs
    rw [add_zero]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nonneg (norm_nonneg (f s)))).2 fun i ↦ ?_
    have hgs : g s ≤ K := (le_abs_self (g s)).trans ((Real.norm_eq_abs (g s) ▸ hC s
      (Set.Ioo_subset_Icc_self hs)).trans (le_max_left C 0))
    have hf0 : ‖f s 0‖ ≤ ‖f s‖ := norm_le_pi_norm (f s) 0
    have hf1 : ‖f s 1‖ ≤ ‖f s‖ := norm_le_pi_norm (f s) 1
    have hv00 : 0 ≤ ‖V s 0 0‖ := norm_nonneg _
    have hv01 : 0 ≤ ‖V s 0 1‖ := norm_nonneg _
    have hv10 : 0 ≤ ‖V s 1 0‖ := norm_nonneg _
    have hv11 : 0 ≤ ‖V s 1 1‖ := norm_nonneg _
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · have heq : f' s 0 = V s 0 0 * f s 0 + V s 0 1 * f s 1 := by
        simp only [f', V, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      calc ‖V s 0 0 * f s 0 + V s 0 1 * f s 1‖
          ≤ ‖V s 0 0‖ * ‖f s 0‖ + ‖V s 0 1‖ * ‖f s 1‖ := by
            simpa only [norm_mul] using norm_add_le (V s 0 0 * f s 0) (V s 0 1 * f s 1)
        _ ≤ (‖V s 0 0‖ + ‖V s 0 1‖) * ‖f s‖ := by nlinarith
        _ ≤ g s * ‖f s‖ := by
            gcongr
            dsimp only [g]
            linarith
        _ ≤ K * ‖f s‖ := by gcongr
    · have heq : f' s 1 = V s 1 0 * f s 0 + V s 1 1 * f s 1 := by
        simp only [f', V, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      calc ‖V s 1 0 * f s 0 + V s 1 1 * f s 1‖
          ≤ ‖V s 1 0‖ * ‖f s 0‖ + ‖V s 1 1‖ * ‖f s 1‖ := by
            simpa only [norm_mul] using norm_add_le (V s 1 0 * f s 0) (V s 1 1 * f s 1)
        _ ≤ (‖V s 1 0‖ + ‖V s 1 1‖) * ‖f s‖ := by nlinarith
        _ ≤ g s * ‖f s‖ := by
            gcongr
            dsimp only [g]
            linarith
        _ ≤ K * ‖f s‖ := by gcongr
  have ht₁_mem : t₁ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hinit : ‖f t₁‖ ≤ 0 := by simp only [f, ht₁, norm_zero, le_refl]
  have hle := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₁_mem hf_cont.continuousOn
    (fun s _ ↦ hf_deriv s) hinit hbound t₀ ht₀_mem
  rw [gronwallBound_ε0_δ0] at hle
  exact norm_le_zero_iff.1 hle

/-- Full spacetime propagation of nontriviality for solutions of the non-standard Lax pair
with continuous potential and $\lambda \neq 0$. -/
theorem isLaxPairSolution_ne_zero_iff {u : ℝ → ℤ → ℂ} {lam : ℂ}
    {φ : ℝ → ℤ → Fin 2 → ℂ} (hu_cont : ∀ n, Continuous (fun t ↦ u t n))
    (hlam : lam ≠ 0) (hφ : IsLaxPairSolution u lam φ) (t t₀ : ℝ) (n n₀ : ℤ) :
    (φ t n 0 ≠ 0 ∨ φ t n 1 ≠ 0) ↔ (φ t₀ n₀ 0 ≠ 0 ∨ φ t₀ n₀ 1 ≠ 0) := by
  have hspace : (φ t n 0 ≠ 0 ∨ φ t n 1 ≠ 0) ↔ (φ t n₀ 0 ≠ 0 ∨ φ t n₀ 1 ≠ 0) :=
    int_iff_of_step (P := fun k ↦ φ t k 0 ≠ 0 ∨ φ t k 1 ≠ 0) (fun k ↦ by
      rw [hφ.1 k t]
      exact laxSpaceMatrix_mulVec_ne_zero_iff hlam (φ t k)) n n₀
  have htime : (φ t n₀ 0 ≠ 0 ∨ φ t n₀ 1 ≠ 0) ↔ (φ t₀ n₀ 0 ≠ 0 ∨ φ t₀ n₀ 1 ≠ 0) := by
    rw [fin2_ne_zero_iff, fin2_ne_zero_iff]
    exact not_iff_not.2 ⟨fun ht ↦ isLaxPairSolution_eq_zero_of_eq_zero hu_cont hφ n₀ ht t₀,
      fun ht₀ ↦ isLaxPairSolution_eq_zero_of_eq_zero hu_cont hφ n₀ ht₀ t⟩
  exact hspace.trans htime

/-- Any Lax-pair eigenfunction with $\lambda \neq 0$ and continuous potential that is nonzero
at one spacetime point is nonzero everywhere on $\mathbb{R} \times \mathbb{Z}$. -/
theorem isLaxPairSolution_ne_zero {u : ℝ → ℤ → ℂ} {lam : ℂ}
    {φ : ℝ → ℤ → Fin 2 → ℂ} (hu_cont : ∀ n, Continuous (fun t ↦ u t n))
    (hlam : lam ≠ 0) (hφ : IsLaxPairSolution u lam φ) (hnt : ∃ t₀ n₀, φ t₀ n₀ ≠ 0)
    (t : ℝ) (n : ℤ) :
    φ t n 0 ≠ 0 ∨ φ t n 1 ≠ 0 := by
  obtain ⟨t₀, n₀, h₀⟩ := hnt
  exact (isLaxPairSolution_ne_zero_iff hu_cont hlam hφ t t₀ n n₀).2
    ((fin2_ne_zero_iff (φ t₀ n₀)).2 h₀)

/-- Spatial zero-curvature identity for the one-fold Darboux transformation:
$U(\hat{u}_n, \lambda) M_n(\lambda) = M_{n+1}(\lambda) U(u_n, \lambda)$ whenever
$(p_{n+1}, q_{n+1})^{\mathrm{T}} = U(u_n, \lambda_1) (p_n, q_n)^{\mathrm{T}}$. -/
theorem darboux_zeroCurvature_space {u lam1 lam p q : ℂ} (hlam1 : lam1 ≠ 0) (hlam : lam ≠ 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    let pq : Fin 2 → ℂ := fun i ↦ match i with | 0 => p | 1 => q
    let p' := Matrix.mulVec (laxSpaceMatrix u lam1) pq 0
    let q' := Matrix.mulVec (laxSpaceMatrix u lam1) pq 1
    laxSpaceMatrix (darbouxPotential u lam1 p q) lam * darbouxMatrix lam1 p q lam =
      darbouxMatrix lam1 p' q' lam * laxSpaceMatrix u lam := by
  intro pq p' q'
  set ru : ℝ := Real.sqrt (1 + normSq u)
  have hru_pos : 0 < ru := Real.sqrt_pos.2 (by positivity [normSq_nonneg u])
  have hru_ne : (ru : ℂ) ≠ 0 := ofReal_ne_zero.2 hru_pos.ne'
  have hru_sq : (ru : ℂ) ^ 2 = 1 + (normSq u : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity [normSq_nonneg u])]
    push_cast; rfl
  have hp' : p' = (ru : ℂ)⁻¹ * (lam1 * p + u * q) := by
    simp only [p', pq, laxSpaceMatrix_mulVec]
    ring
  have hq' : q' = (ru : ℂ)⁻¹ * (-starRingEnd ℂ u * p + lam1⁻¹ * q) := by
    simp only [q', pq, laxSpaceMatrix_mulVec]
    ring
  have hpq' : p' ≠ 0 ∨ q' ≠ 0 := laxSpaceMatrix_mulVec_ne_zero hlam1 hpq
  set S : ℝ := normSq p + normSq lam1 * normSq q
  set T : ℝ := normSq lam1 * normSq p + normSq q
  set S' : ℝ := normSq p' + normSq lam1 * normSq q'
  set T' : ℝ := normSq lam1 * normSq p' + normSq q'
  have hS_pos : 0 < S := darboux_s_pos hlam1 hpq
  have hT_pos : 0 < T := darboux_t_pos hlam1 hpq
  have hS'_pos : 0 < S' := darboux_s_pos hlam1 hpq'
  have hT'_pos : 0 < T' := darboux_t_pos hlam1 hpq'
  have hl1_conj : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hnl1 : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := by rw [mul_conj]
  have hnp : (normSq p : ℂ) = p * starRingEnd ℂ p := by rw [mul_conj]
  have hnq : (normSq q : ℂ) = q * starRingEnd ℂ q := by rw [mul_conj]
  have hnu : (normSq u : ℂ) = u * starRingEnd ℂ u := by rw [mul_conj]
  have hS_ne : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS_pos.ne'
  have hT_ne : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT_pos.ne'
  have hS'_ne : (S' : ℂ) ≠ 0 := ofReal_ne_zero.2 hS'_pos.ne'
  have hT'_ne : (T' : ℂ) ≠ 0 := ofReal_ne_zero.2 hT'_pos.ne'
  have hS'_eq_T : (S' : ℂ) = (T : ℂ) := by
    simp only [S', T]
    push_cast
    rw [← mul_conj p', ← mul_conj q', hp', hq']
    simp only [map_mul, map_inv₀, map_add, map_neg, conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [hnl1, hnp, hnq]
    field_simp [hru_ne, hlam1, hl1_conj]
    rw [hru_sq, hnu]
    ring
  have hT'_prod : (1 + (normSq u : ℂ)) * (T' : ℂ) =
      (normSq lam1 : ℂ) * (lam1 * p + u * q) *
        (starRingEnd ℂ lam1 * starRingEnd ℂ p + starRingEnd ℂ u * starRingEnd ℂ q) +
      (-starRingEnd ℂ u * p + lam1⁻¹ * q) *
        (-u * starRingEnd ℂ p + (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ q) := by
    simp only [T']
    push_cast
    rw [← mul_conj p', ← mul_conj q', hp', hq']
    simp only [map_mul, map_inv₀, map_add, map_neg, conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    field_simp [hru_ne]
    rw [hru_sq]
  set uhat := darbouxPotential u lam1 p q
  have hruhat_pos : 0 < 1 + normSq uhat := by positivity [normSq_nonneg uhat]
  have h_uhat_norm : (T : ℂ) ^ 2 * (1 + (normSq uhat : ℂ)) =
      (S : ℂ) * ((1 + (normSq u : ℂ)) * (T' : ℂ)) := by
    rw [hT'_prod, ← mul_conj uhat]
    simp only [uhat, darbouxPotential, map_add, map_div₀, map_neg, map_mul, map_sub, map_one,
      map_pow, conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hS_eq : (S : ℂ) = (normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ) := by
      simp only [S]; push_cast; rfl
    have hT_eq : (T : ℂ) = (normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ) := by
      simp only [T]; push_cast; rfl
    rw [← hS_eq, ← hT_eq, hnl1]
    field_simp [hlam1, hl1_conj, hS_ne, hT_ne]
    rw [hS_eq, hT_eq, hnl1, hnp, hnq]
    ring
  have h_prefac :
      ((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ)) =
      (((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ)) * (ru : ℂ)⁻¹ := by
    have hLHS_pos : 0 < (Real.sqrt (1 + normSq uhat))⁻¹ * (Real.sqrt S / Real.sqrt T) := by
      positivity
    have hRHS_pos : 0 < (Real.sqrt S' / Real.sqrt T') * ru⁻¹ := by positivity
    have h_real : (Real.sqrt (1 + normSq uhat))⁻¹ * (Real.sqrt S / Real.sqrt T) =
        (Real.sqrt S' / Real.sqrt T') * ru⁻¹ := by
      rw [← sq_eq_sq₀ hLHS_pos.le hRHS_pos.le]
      rw [← ofReal_inj]
      push_cast
      rw [mul_pow, div_pow, inv_pow, ← ofReal_pow, Real.sq_sqrt hruhat_pos.le,
        ← ofReal_pow, Real.sq_sqrt hS_pos.le, ← ofReal_pow, Real.sq_sqrt hT_pos.le]
      rw [mul_pow, div_pow, inv_pow, ← ofReal_pow, Real.sq_sqrt hS'_pos.le,
        ← ofReal_pow, Real.sq_sqrt hT'_pos.le,
        ← ofReal_pow, Real.sq_sqrt (by positivity [normSq_nonneg u])]
      push_cast
      rw [hS'_eq_T]
      have h1u : (1 + (normSq u : ℂ)) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_add]
        exact ofReal_ne_zero.2 (by positivity [normSq_nonneg u] : (0 : ℝ) < 1 + normSq u).ne'
      have h1uhat : (1 + (normSq uhat : ℂ)) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_add]
        exact ofReal_ne_zero.2 hruhat_pos.ne'
      field_simp [hT_ne, hT'_ne, h1u, h1uhat]
      linear_combination -h_uhat_norm
    simpa only [ofReal_mul, ofReal_div, ofReal_inv] using congrArg ((↑) : ℝ → ℂ) h_real
  set alphaL : ℂ :=
    ((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ))
  set alphaR : ℂ :=
    (((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ)) * (ru : ℂ)⁻¹
  have ha'_eq : darbouxA lam1 p' q' =
      -(lam1 * ((1 + (normSq u : ℂ)) * (T' : ℂ))) /
        (starRingEnd ℂ lam1 * (1 + (normSq u : ℂ)) * (T : ℂ)) := by
    rw [darbouxA_def]
    have hS'_eq : (normSq p' : ℂ) + (normSq lam1 : ℂ) * (normSq q' : ℂ) = (S' : ℂ) := by
      simp only [S']; push_cast; rfl
    have hT'_eq : (normSq lam1 : ℂ) * (normSq p' : ℂ) + (normSq q' : ℂ) = (T' : ℂ) := by
      simp only [T']; push_cast; rfl
    rw [hS'_eq, hT'_eq, hS'_eq_T]
    have h1u : (1 + (normSq u : ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add]
      exact ofReal_ne_zero.2 (by positivity [normSq_nonneg u] : (0 : ℝ) < 1 + normSq u).ne'
    field_simp [hl1_conj, hT_ne, h1u]
  have hb'_eq : darbouxB lam1 p' q' =
      (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) *
        (-lam1 * u * (normSq p : ℂ) + lam1 * (starRingEnd ℂ lam1)⁻¹ * p * starRingEnd ℂ q -
          u ^ 2 * starRingEnd ℂ p * q + (starRingEnd ℂ lam1)⁻¹ * u * (normSq q : ℂ))) /
      ((normSq lam1 : ℂ) * (1 + (normSq u : ℂ)) * (T : ℂ)) := by
    rw [darbouxB_def]
    have hS'_eq : (normSq p' : ℂ) + (normSq lam1 : ℂ) * (normSq q' : ℂ) = (S' : ℂ) := by
      simp only [S']; push_cast; rfl
    rw [hS'_eq, hS'_eq_T, hp', hq']
    simp only [map_mul, map_inv₀, map_add, map_neg, conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h1u : (1 + (normSq u : ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add]
      exact ofReal_ne_zero.2 (by positivity [normSq_nonneg u] : (0 : ℝ) < 1 + normSq u).ne'
    rw [hnp, hnq]
    field_simp [hru_ne, hlam1, hl1_conj, hT_ne, h1u]
    rw [hru_sq, hnu]
    ring
  have hS_eq : (S : ℂ) = (normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ) := by
    simp only [S]; push_cast; rfl
  have hT_eq : (T : ℂ) = (normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ) := by
    simp only [T]; push_cast; rfl
  have h1u : (1 + (normSq u : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.2 (by positivity [normSq_nonneg u] : (0 : ℝ) < 1 + normSq u).ne'
  have hconj_a : starRingEnd ℂ (darbouxA lam1 p q) =
      -(starRingEnd ℂ lam1 * (T : ℂ)) / (lam1 * (S : ℂ)) := by
    rw [darbouxA_def, ← hS_eq, ← hT_eq]
    simp only [map_div₀, map_neg, map_mul, conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hconj_b : starRingEnd ℂ (darbouxB lam1 p q) =
      (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * starRingEnd ℂ p * q) /
        ((normSq lam1 : ℂ) * (S : ℂ)) := by
    rw [darbouxB_def, ← hS_eq]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_uhat : starRingEnd ℂ uhat =
      -(starRingEnd ℂ lam1 * (S : ℂ)) / (lam1 * (T : ℂ)) * starRingEnd ℂ u +
        (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * starRingEnd ℂ p * q) /
          (lam1 ^ 2 * (T : ℂ)) := by
    dsimp only [uhat]
    rw [darbouxPotential_def, ← hS_eq, ← hT_eq]
    simp only [map_add, map_div₀, map_neg, map_mul, map_sub, map_one, map_pow, conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_a' : starRingEnd ℂ (darbouxA lam1 p' q') =
      -(starRingEnd ℂ lam1 * starRingEnd ℂ ((1 + (normSq u : ℂ)) * (T' : ℂ))) /
        (lam1 * (1 + (normSq u : ℂ)) * (T : ℂ)) := by
    rw [ha'_eq]
    simp only [map_div₀, map_neg, map_mul, map_add, map_one, conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_b' : starRingEnd ℂ (darbouxB lam1 p' q') =
      (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) *
        (-starRingEnd ℂ lam1 * starRingEnd ℂ u * (normSq p : ℂ) +
          starRingEnd ℂ lam1 * lam1⁻¹ * starRingEnd ℂ p * q -
          starRingEnd ℂ u ^ 2 * p * starRingEnd ℂ q +
          lam1⁻¹ * starRingEnd ℂ u * (normSq q : ℂ))) /
      ((normSq lam1 : ℂ) * (1 + (normSq u : ℂ)) * (T : ℂ)) := by
    rw [hb'_eq]
    simp only [map_div₀, map_mul, map_sub, map_add, map_neg, map_one, map_pow, map_inv₀,
      conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_T' : starRingEnd ℂ ((1 + (normSq u : ℂ)) * (T' : ℂ)) =
      (1 + (normSq u : ℂ)) * (T' : ℂ) := by
    simp only [map_mul, map_add, map_one, conj_ofReal]
  have h_facL : ∀ x y z w : ℂ,
      ((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ * x *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) * y) +
      ((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ * z *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) * w) =
      alphaL * (x * y + z * w) := fun _ _ _ _ ↦ by dsimp only [alphaL]; ring
  have h_facL_neg : ∀ x y z w : ℂ,
      -((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ * x *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) * y) +
      ((Real.sqrt (1 + normSq uhat) : ℝ) : ℂ)⁻¹ * z *
        (((Real.sqrt S : ℝ) : ℂ) / ((Real.sqrt T : ℝ) : ℂ) * w) =
      alphaL * (-x * y + z * w) := fun _ _ _ _ ↦ by dsimp only [alphaL]; ring
  have h_facR : ∀ x y z w : ℂ,
      ((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ) * x * ((ru : ℂ)⁻¹ * y) +
      ((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ) * z * ((ru : ℂ)⁻¹ * w) =
      alphaR * (x * y + z * w) := fun _ _ _ _ ↦ by dsimp only [alphaR]; ring
  have h_facR_neg : ∀ x y z w : ℂ,
      ((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ) * x * ((ru : ℂ)⁻¹ * y) +
      ((Real.sqrt S' : ℝ) : ℂ) / ((Real.sqrt T' : ℝ) : ℂ) * z * (-(ru : ℂ)⁻¹ * w) =
      alphaR * (x * y + z * (-w)) := fun _ _ _ _ ↦ by dsimp only [alphaR]; ring
  rw [laxSpaceMatrix_def, darbouxMatrix_def, darbouxMatrix_def, laxSpaceMatrix_def]
  dsimp only
  rw [mat2_mul, mat2_mul]
  congr 1
  · rw [h_facL, h_facR_neg, h_prefac]
    congr 1
    rw [hconj_b, ha'_eq, hT'_prod, hb'_eq]
    dsimp only [uhat]
    rw [darbouxPotential_def, darbouxA_def, ← hS_eq, ← hT_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS_ne, hT_ne, h1u]
    rw [hS_eq, hT_eq, hnl1, hnp, hnq, hnu]
    ring
  · rw [h_facL, h_facR, h_prefac]
    congr 1
    rw [hconj_a, ha'_eq, hT'_prod, hb'_eq]
    dsimp only [uhat]
    rw [darbouxPotential_def, darbouxB_def, ← hS_eq, ← hT_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS_ne, hT_ne, h1u]
    rw [hS_eq, hT_eq, hnl1, hnp, hnq, hnu]
    ring
  · rw [h_facL_neg, h_facR_neg, h_prefac]
    congr 1
    rw [hconj_uhat, hconj_b, hconj_a', hconj_T', hT'_prod, hconj_b']
    rw [darbouxA_def, ← hS_eq, ← hT_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS_ne, hT_ne, h1u]
    rw [hS_eq, hT_eq, hnl1, hnp, hnq, hnu]
    ring
  · rw [h_facL_neg, h_facR, h_prefac]
    congr 1
    rw [hconj_uhat, hconj_a, hconj_a', hconj_T', hT'_prod, hconj_b']
    rw [darbouxB_def, ← hS_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS_ne, hT_ne, h1u]
    rw [hS_eq, hT_eq, hnl1, hnp, hnq, hnu]
    ring

private theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ normSq (f s)) (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hns : (fun s ↦ normSq (f s)) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 :=
    funext fun s ↦ by rw [normSq_apply, sq, sq]
  rw [hns]
  exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)

private theorem hasDerivAt_ofReal_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (normSq (f s) : ℂ))
      (f' * starRingEnd ℂ (f t) + f t * starRingEnd ℂ f') t :=
  (hasDerivAt_normSq hf).ofReal_comp.congr_deriv (by
    apply Complex.ext <;> simp <;> ring)

private theorem hasDerivAt_sqrt_div_sqrt {S T : ℝ → ℝ} {S' T' t : ℝ}
    (hS : HasDerivAt S S' t) (hT : HasDerivAt T T' t)
    (hS_pos : 0 < S t) (hT_pos : 0 < T t) :
    HasDerivAt (fun s ↦ ((Real.sqrt (S s) : ℝ) : ℂ) / ((Real.sqrt (T s) : ℝ) : ℂ))
      ((((Real.sqrt (S t) : ℝ) : ℂ) / ((Real.sqrt (T t) : ℝ) : ℂ)) *
        ((1 / 2 : ℂ) * ((S' : ℂ) / (S t : ℂ) - (T' : ℂ) / (T t : ℂ)))) t := by
  have hrS_ne : Real.sqrt (S t) ≠ 0 := Real.sqrt_ne_zero'.2 hS_pos
  have hrT_ne : Real.sqrt (T t) ≠ 0 := Real.sqrt_ne_zero'.2 hT_pos
  have hS_sq : Real.sqrt (S t) ^ 2 = S t := Real.sq_sqrt hS_pos.le
  have hT_sq : Real.sqrt (T t) ^ 2 = T t := Real.sq_sqrt hT_pos.le
  have hdiv : HasDerivAt (fun s ↦ Real.sqrt (S s) / Real.sqrt (T s))
      ((Real.sqrt (S t) / Real.sqrt (T t)) * ((1 / 2) * (S' / S t - T' / T t))) t := by
    refine ((hS.sqrt hS_pos.ne').div (hT.sqrt hT_pos.ne') hrT_ne).congr_deriv ?_
    field_simp [hrS_ne, hrT_ne, hS_pos.ne', hT_pos.ne']
    rw [hS_sq, hT_sq]
    ring
  simpa only [ofReal_div] using hdiv.ofReal_comp.congr_deriv (by push_cast; rfl)

private theorem darbouxPotential_sub_one_eq {um1 lam1 : ℂ} (hlam1 : lam1 ≠ 0) (v : Fin 2 → ℂ)
    {p0 q0 : ℂ} (hpq : p0 ≠ 0 ∨ q0 ≠ 0)
    (hp0 : Matrix.mulVec (laxSpaceMatrix um1 lam1) v 0 = p0)
    (hq0 : Matrix.mulVec (laxSpaceMatrix um1 lam1) v 1 = q0) :
    darbouxPotential um1 lam1 (v 0) (v 1) =
      darbouxA lam1 p0 q0 * um1 + darbouxB lam1 p0 q0 := by
  obtain ⟨hv0, hv1⟩ := laxSpaceMatrix_mulVec_backward hlam1 v
  rw [hp0, hq0] at hv0 hv1
  set rum1 : ℝ := Real.sqrt (1 + normSq um1)
  have hv0' : v 0 = (lam1⁻¹ * p0 - um1 * q0) / (rum1 : ℂ) := by
    rw [hv0]; ring
  have hv1' : v 1 = (starRingEnd ℂ um1 * p0 + lam1 * q0) / (rum1 : ℂ) := by
    rw [hv1]; ring
  have hpos : 0 < 1 + normSq um1 := by positivity [normSq_nonneg um1]
  have hrum1_ne : (rum1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
  have hrum1_sq : (rum1 : ℂ) ^ 2 = 1 + (normSq um1 : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast; rfl
  have hl1_conj : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hnl1 : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := by rw [mul_conj]
  have hnp0 : (normSq p0 : ℂ) = p0 * starRingEnd ℂ p0 := by rw [mul_conj]
  have hnq0 : (normSq q0 : ℂ) = q0 * starRingEnd ℂ q0 := by rw [mul_conj]
  have hnum1 : (normSq um1 : ℂ) = um1 * starRingEnd ℂ um1 := by rw [mul_conj]
  let S0 : ℂ := (normSq p0 : ℂ) + (normSq lam1 : ℂ) * (normSq q0 : ℂ)
  have hS0_def : (normSq p0 : ℂ) + (normSq lam1 : ℂ) * (normSq q0 : ℂ) = S0 := rfl
  have hS0_ne : S0 ≠ 0 := darboux_s_ne_zero hlam1 hpq
  have hTm1_eq : (normSq lam1 : ℂ) * (normSq (v 0) : ℂ) + (normSq (v 1) : ℂ) = S0 := by
    rw [← hS0_def, ← mul_conj (v 0), ← mul_conj (v 1), hv0', hv1']
    simp only [map_div₀, map_mul, map_one, map_sub, map_add, conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, inv_eq_one_div]
    rw [hnl1, hnp0, hnq0]
    field_simp [hrum1_ne, hlam1, hl1_conj]
    rw [hrum1_sq, hnum1]
    ring
  rw [darbouxPotential_def, darbouxA_def, darbouxB_def, hTm1_eq, hS0_def]
  rw [← mul_conj (v 0), ← mul_conj (v 1), hv0', hv1']
  simp only [map_div₀, map_mul, map_one, map_sub, map_add, conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply, inv_eq_one_div]
  rw [hnl1]
  field_simp [hrum1_ne, hlam1, hl1_conj, hS0_ne]
  rw [hrum1_sq, hnp0, hnq0, hnum1]
  ring

/-- Temporal zero-curvature identity for the one-fold Darboux transformation:
$\dot{M}_n(\lambda) = V(\hat{u}_n, \hat{u}_{n-1}, \lambda) M_n(\lambda) -
M_n(\lambda) V(u_n, u_{n-1}, \lambda)$ along any Lax-pair solution at a non-vanishing site. -/
theorem darboux_zeroCurvature_time {u : ℝ → ℤ → ℂ} {lam1 lam : ℂ}
    {φ1 : ℝ → ℤ → Fin 2 → ℂ} (hlam1 : lam1 ≠ 0) (hlam : lam ≠ 0)
    (hφ1 : IsLaxPairSolution u lam1 φ1) {n : ℤ} {t : ℝ}
    (hpq : φ1 t n 0 ≠ 0 ∨ φ1 t n 1 ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun s ↦ darbouxMatrix lam1 (φ1 s n 0) (φ1 s n 1) lam i j)
      ((laxTimeMatrix (darbouxPotential (u t n) lam1 (φ1 t n 0) (φ1 t n 1))
          (darbouxPotential (u t (n - 1)) lam1 (φ1 t (n - 1) 0) (φ1 t (n - 1) 1)) lam *
          darbouxMatrix lam1 (φ1 t n 0) (φ1 t n 1) lam -
        darbouxMatrix lam1 (φ1 t n 0) (φ1 t n 1) lam *
          laxTimeMatrix (u t n) (u t (n - 1)) lam) i j) t := by
  let p : ℝ → ℂ := fun s ↦ φ1 s n 0
  let q : ℝ → ℂ := fun s ↦ φ1 s n 1
  set p0 : ℂ := φ1 t n 0
  set q0 : ℂ := φ1 t n 1
  set un : ℂ := u t n
  set um1 : ℂ := u t (n - 1)
  have hstep_m1 : φ1 t n = Matrix.mulVec (laxSpaceMatrix um1 lam1) (φ1 t (n - 1)) := by
    have h := hφ1.1 (n - 1) t
    rwa [sub_add_cancel] at h
  have huhat_m1 :
      darbouxPotential um1 lam1 (φ1 t (n - 1) 0) (φ1 t (n - 1) 1) =
        darbouxA lam1 p0 q0 * um1 + darbouxB lam1 p0 q0 :=
    darbouxPotential_sub_one_eq hlam1 (φ1 t (n - 1)) hpq
      (congrFun hstep_m1 0).symm (congrFun hstep_m1 1).symm
  set w1 : ℂ := (1 / 2 : ℂ) * (lam1 ^ 2 + lam1⁻¹ ^ 2 + un * starRingEnd ℂ um1 +
    starRingEnd ℂ un * um1)
  set p' : ℂ := I * w1 * p0 + I * (lam1 * un - lam1⁻¹ * um1) * q0
  set q' : ℂ := I * (-lam1 * starRingEnd ℂ um1 + lam1⁻¹ * starRingEnd ℂ un) * p0 + (-I * w1) * q0
  have hp_d : HasDerivAt p p' t := by
    simpa only [p, p', w1, p0, q0, un, um1, laxTimeMatrix_mulVec] using hφ1.2 n t 0
  have hq_d : HasDerivAt q q' t := by
    simpa only [q, q', w1, p0, q0, un, um1, laxTimeMatrix_mulVec] using hφ1.2 n t 1
  let S : ℝ → ℝ := fun s ↦ normSq (p s) + normSq lam1 * normSq (q s)
  let T : ℝ → ℝ := fun s ↦ normSq lam1 * normSq (p s) + normSq (q s)
  let S'r : ℝ := (2 * p0.re * p'.re + 2 * p0.im * p'.im) +
    normSq lam1 * (2 * q0.re * q'.re + 2 * q0.im * q'.im)
  let T'r : ℝ := normSq lam1 * (2 * p0.re * p'.re + 2 * p0.im * p'.im) +
    (2 * q0.re * q'.re + 2 * q0.im * q'.im)
  have hS_d : HasDerivAt S S'r t :=
    (hasDerivAt_normSq hp_d).add ((hasDerivAt_normSq hq_d).const_mul (normSq lam1))
  have hT_d : HasDerivAt T T'r t :=
    ((hasDerivAt_normSq hp_d).const_mul (normSq lam1)).add (hasDerivAt_normSq hq_d)
  have hS_pos : 0 < S t := darboux_s_pos hlam1 hpq
  have hT_pos : 0 < T t := darboux_t_pos hlam1 hpq
  set S0 : ℂ := (S t : ℂ)
  set T0 : ℂ := (T t : ℂ)
  have hS0_ne : S0 ≠ 0 := ofReal_ne_zero.2 hS_pos.ne'
  have hT0_ne : T0 ≠ 0 := ofReal_ne_zero.2 hT_pos.ne'
  have hl1_conj : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hnl1_ne : (normSq lam1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (normSq_pos.2 hlam1).ne'
  have hnl1 : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := by rw [mul_conj]
  have hnp0 : (normSq p0 : ℂ) = p0 * starRingEnd ℂ p0 := by rw [mul_conj]
  have hnq0 : (normSq q0 : ℂ) = q0 * starRingEnd ℂ q0 := by rw [mul_conj]
  have hS0_eq : S0 = (normSq p0 : ℂ) + (normSq lam1 : ℂ) * (normSq q0 : ℂ) := by
    simp only [S0, S, p, q, p0, q0]; push_cast; rfl
  have hT0_eq : T0 = (normSq lam1 : ℂ) * (normSq p0 : ℂ) + (normSq q0 : ℂ) := by
    simp only [T0, T, p, q, p0, q0]; push_cast; rfl
  set S'c : ℂ := (p' * starRingEnd ℂ p0 + p0 * starRingEnd ℂ p') +
    (normSq lam1 : ℂ) * (q' * starRingEnd ℂ q0 + q0 * starRingEnd ℂ q')
  set T'c : ℂ := (normSq lam1 : ℂ) * (p' * starRingEnd ℂ p0 + p0 * starRingEnd ℂ p') +
    (q' * starRingEnd ℂ q0 + q0 * starRingEnd ℂ q')
  set pqbar' : ℂ := p' * starRingEnd ℂ q0 + p0 * starRingEnd ℂ q'
  have hS'r_eq : (S'r : ℂ) = S'c := by
    have h1 : ((2 * p0.re * p'.re + 2 * p0.im * p'.im : ℝ) : ℂ) =
        p' * starRingEnd ℂ p0 + p0 * starRingEnd ℂ p' := by
      apply Complex.ext <;> simp <;> ring
    have h2 : ((2 * q0.re * q'.re + 2 * q0.im * q'.im : ℝ) : ℂ) =
        q' * starRingEnd ℂ q0 + q0 * starRingEnd ℂ q' := by
      apply Complex.ext <;> simp <;> ring
    simp only [S'r, S'c, ofReal_add, ofReal_mul, h1, h2]
  have hT'r_eq : (T'r : ℂ) = T'c := by
    have h1 : ((2 * p0.re * p'.re + 2 * p0.im * p'.im : ℝ) : ℂ) =
        p' * starRingEnd ℂ p0 + p0 * starRingEnd ℂ p' := by
      apply Complex.ext <;> simp <;> ring
    have h2 : ((2 * q0.re * q'.re + 2 * q0.im * q'.im : ℝ) : ℂ) =
        q' * starRingEnd ℂ q0 + q0 * starRingEnd ℂ q' := by
      apply Complex.ext <;> simp <;> ring
    simp only [T'r, T'c, ofReal_add, ofReal_mul, h1, h2]
  let Sc : ℝ → ℂ := fun s ↦ (normSq (p s) : ℂ) + (normSq lam1 : ℂ) * (normSq (q s) : ℂ)
  let Tc : ℝ → ℂ := fun s ↦ (normSq lam1 : ℂ) * (normSq (p s) : ℂ) + (normSq (q s) : ℂ)
  have hSc_d : HasDerivAt Sc S'c t :=
    (hasDerivAt_ofReal_normSq hp_d).add
      ((hasDerivAt_ofReal_normSq hq_d).const_mul (normSq lam1 : ℂ))
  have hTc_d : HasDerivAt Tc T'c t :=
    ((hasDerivAt_ofReal_normSq hp_d).const_mul (normSq lam1 : ℂ)).add
      (hasDerivAt_ofReal_normSq hq_d)
  have hSc_t : Sc t = S0 := hS0_eq.symm
  have hTc_t : Tc t = T0 := hT0_eq.symm
  let fac : ℝ → ℂ := fun s ↦ ((Real.sqrt (S s) : ℝ) : ℂ) / ((Real.sqrt (T s) : ℝ) : ℂ)
  set fac0 : ℂ := fac t
  have hfac_d : HasDerivAt fac (fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0))) t := by
    have h := hasDerivAt_sqrt_div_sqrt hS_d hT_d hS_pos hT_pos
    rwa [hS'r_eq, hT'r_eq] at h
  set a' : ℂ := -(lam1 / starRingEnd ℂ lam1) * ((T'c * S0 - T0 * S'c) / S0 ^ 2)
  have ha_d : HasDerivAt (fun s ↦ darbouxA lam1 (p s) (q s)) a' t := by
    have hfun : (fun s ↦ darbouxA lam1 (p s) (q s)) =
        fun s ↦ -(lam1 * Tc s) / (starRingEnd ℂ lam1 * Sc s) :=
      funext fun s ↦ darbouxA_def _ _ _
    rw [hfun]
    refine ((hTc_d.const_mul lam1).neg.div (hSc_d.const_mul (starRingEnd ℂ lam1))
      (mul_ne_zero hl1_conj (by rwa [hSc_t]))).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [hSc_t, hTc_t]
    dsimp only [a']
    field_simp [hl1_conj, hS0_ne]
    ring
  set b' : ℂ := (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) / (normSq lam1 : ℂ)) *
    ((pqbar' * S0 - p0 * starRingEnd ℂ q0 * S'c) / S0 ^ 2)
  have hb_d : HasDerivAt (fun s ↦ darbouxB lam1 (p s) (q s)) b' t := by
    have hfun : (fun s ↦ darbouxB lam1 (p s) (q s)) =
        fun s ↦ (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * (p s * starRingEnd ℂ (q s))) /
          ((normSq lam1 : ℂ) * Sc s) := by
      ext s
      rw [darbouxB_def]
      exact congrArg (· / _) (by ring)
    rw [hfun]
    have hpq_d : HasDerivAt (fun s ↦ p s * starRingEnd ℂ (q s)) pqbar' t := hp_d.mul hq_d.star
    refine ((hpq_d.const_mul (lam1 * (1 - (normSq lam1 : ℂ) ^ 2))).div
      (hSc_d.const_mul (normSq lam1 : ℂ))
      (mul_ne_zero hnl1_ne (by rwa [hSc_t]))).congr_deriv ?_
    rw [hSc_t]
    dsimp only [b', p, q, p0, q0]
    field_simp [hnl1_ne, hS0_ne]
  have hS'c_eq : S'c = (I / 2) * (lam1 ^ 2 + lam1⁻¹ ^ 2 - starRingEnd ℂ lam1 ^ 2 -
      (starRingEnd ℂ lam1)⁻¹ ^ 2) * ((normSq p0 : ℂ) - (normSq lam1 : ℂ) * (normSq q0 : ℂ)) +
      I * ((normSq lam1 : ℂ) ^ 2 - 1) *
        (lam1⁻¹ * um1 * starRingEnd ℂ p0 * q0 -
          (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ um1 * p0 * starRingEnd ℂ q0) := by
    simp only [S'c, p', q', w1, map_add, map_mul, map_sub, map_neg, map_div₀, map_one, map_pow,
      map_inv₀, conj_I, conj_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  have hT'c_eq : T'c = (I / 2) * (lam1 ^ 2 + lam1⁻¹ ^ 2 - starRingEnd ℂ lam1 ^ 2 -
      (starRingEnd ℂ lam1)⁻¹ ^ 2) * ((normSq lam1 : ℂ) * (normSq p0 : ℂ) - (normSq q0 : ℂ)) +
      I * ((normSq lam1 : ℂ) ^ 2 - 1) *
        ((starRingEnd ℂ lam1)⁻¹ * un * starRingEnd ℂ p0 * q0 -
          lam1⁻¹ * starRingEnd ℂ un * p0 * starRingEnd ℂ q0) := by
    simp only [T'c, p', q', w1, map_add, map_mul, map_sub, map_neg, map_div₀, map_one, map_pow,
      map_inv₀, conj_I, conj_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  have hpqbar'_eq : pqbar' =
      I * (starRingEnd ℂ lam1 * um1 - (starRingEnd ℂ lam1)⁻¹ * un) * (normSq p0 : ℂ) +
      I * (lam1 * un - lam1⁻¹ * um1) * (normSq q0 : ℂ) +
      (I / 2) * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2 +
        2 * (un * starRingEnd ℂ um1 + starRingEnd ℂ un * um1)) * p0 * starRingEnd ℂ q0 := by
    simp only [pqbar', p', q', w1, map_add, map_mul, map_neg, map_div₀, map_one,
      map_pow, map_inv₀, conj_I, conj_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  have hconj_S'c : starRingEnd ℂ S'c = S'c := by rw [← hS'r_eq, conj_ofReal]
  have hconj_T'c : starRingEnd ℂ T'c = T'c := by rw [← hT'r_eq, conj_ofReal]
  have hconj_S0 : starRingEnd ℂ S0 = S0 := by simp only [S0, conj_ofReal]
  have hconj_T0 : starRingEnd ℂ T0 = T0 := by simp only [T0, conj_ofReal]
  have hconj_a' : starRingEnd ℂ a' =
      -(starRingEnd ℂ lam1 / lam1) * ((T'c * S0 - T0 * S'c) / S0 ^ 2) := by
    simp only [a', map_mul, map_neg, map_div₀, map_sub, map_pow, hconj_T'c, hconj_S'c,
      hconj_S0, hconj_T0, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_pqbar' : starRingEnd ℂ pqbar' =
      -I * (lam1 * starRingEnd ℂ um1 - lam1⁻¹ * starRingEnd ℂ un) * (normSq p0 : ℂ) -
      I * (starRingEnd ℂ lam1 * starRingEnd ℂ un - (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ um1) *
        (normSq q0 : ℂ) -
      (I / 2) * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2 +
        2 * (un * starRingEnd ℂ um1 + starRingEnd ℂ un * um1)) * starRingEnd ℂ p0 * q0 := by
    rw [hpqbar'_eq]
    simp only [map_add, map_mul, map_sub, map_div₀, map_pow, map_inv₀, conj_I, conj_ofNat,
      conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hconj_b' : starRingEnd ℂ b' =
      (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) / (normSq lam1 : ℂ)) *
        ((starRingEnd ℂ pqbar' * S0 - starRingEnd ℂ p0 * q0 * S'c) / S0 ^ 2) := by
    simp only [b', map_mul, map_div₀, map_sub, map_one, map_pow, conj_ofReal, hconj_pqbar',
      hconj_S'c, hconj_S0, RingHomCompTriple.comp_apply, RingHom.id_apply]
  set uhat0 : ℂ := darbouxPotential un lam1 p0 q0
  set a0 : ℂ := darbouxA lam1 p0 q0
  set b0 : ℂ := darbouxB lam1 p0 q0
  have ha0_eq : a0 = -(lam1 * T0) / (starRingEnd ℂ lam1 * S0) := by
    dsimp only [a0]; rw [darbouxA_def, ← hS0_eq, ← hT0_eq]
  have hb0_eq : b0 = (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p0 * starRingEnd ℂ q0) /
      ((normSq lam1 : ℂ) * S0) := by
    dsimp only [b0]; rw [darbouxB_def, ← hS0_eq]
  have huhat0_eq : uhat0 = -(lam1 * S0) / (starRingEnd ℂ lam1 * T0) * un +
      (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p0 * starRingEnd ℂ q0) /
        (starRingEnd ℂ lam1 ^ 2 * T0) := by
    dsimp only [uhat0]; rw [darbouxPotential_def, ← hS0_eq, ← hT0_eq]
  have hconj_a0 : starRingEnd ℂ a0 = -(starRingEnd ℂ lam1 * T0) / (lam1 * S0) := by
    rw [ha0_eq]
    simp only [map_div₀, map_neg, map_mul, hconj_S0, hconj_T0, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hconj_b0 : starRingEnd ℂ b0 =
      (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * starRingEnd ℂ p0 * q0) /
        ((normSq lam1 : ℂ) * S0) := by
    rw [hb0_eq]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, conj_ofReal, hconj_S0,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj_uhat0 : starRingEnd ℂ uhat0 =
      -(starRingEnd ℂ lam1 * S0) / (lam1 * T0) * starRingEnd ℂ un +
        (starRingEnd ℂ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * starRingEnd ℂ p0 * q0) /
          (lam1 ^ 2 * T0) := by
    rw [huhat0_eq]
    simp only [map_add, map_div₀, map_neg, map_mul, map_sub, map_one, map_pow, conj_ofReal,
      hconj_S0, hconj_T0, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hneg_conj_b_d :
      HasDerivAt (fun s ↦ -starRingEnd ℂ (darbouxB lam1 (p s) (q s)))
        (-starRingEnd ℂ b') t := hb_d.star.neg
  have hconj_a_d :
      HasDerivAt (fun s ↦ starRingEnd ℂ (darbouxA lam1 (p s) (q s)))
        (starRingEnd ℂ a') t := ha_d.star
  rw [huhat_m1]
  have hM0_eq : darbouxMatrix lam1 p0 q0 lam =
      mat2 (fac0 * (lam + lam⁻¹ * a0)) (fac0 * b0)
           (fac0 * (-starRingEnd ℂ b0)) (fac0 * (lam * starRingEnd ℂ a0 + lam⁻¹)) := by
    rw [darbouxMatrix_def]
  change HasDerivAt (fun s ↦ darbouxMatrix lam1 (p s) (q s) lam i j)
    ((laxTimeMatrix uhat0 (a0 * um1 + b0) lam * darbouxMatrix lam1 p0 q0 lam -
      darbouxMatrix lam1 p0 q0 lam * laxTimeMatrix un um1 lam) i j) t
  rw [hM0_eq, laxTimeMatrix_def, laxTimeMatrix_def]
  dsimp only
  rw [mat2_mul, mat2_mul, mat2_sub]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
  · have hfun : (fun s ↦ darbouxMatrix lam1 (p s) (q s) lam 0 0) =
        fun s ↦ fac s * (lam + lam⁻¹ * darbouxA lam1 (p s) (q s)) :=
      funext fun s ↦ by rw [darbouxMatrix_def]; exact mat2_apply_zero_zero _ _ _ _
    rw [hfun, mat2_apply_zero_zero]
    refine (hfac_d.mul ((ha_d.const_mul lam⁻¹).const_add lam)).congr_deriv ?_
    change fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam + lam⁻¹ * a0) +
      fac0 * (lam⁻¹ * a') = _
    have hfac_out :
        fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam + lam⁻¹ * a0) +
          fac0 * (lam⁻¹ * a') =
        fac0 * (((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam + lam⁻¹ * a0) + lam⁻¹ * a') := by
      ring
    have hrhs_out : ∀ v1 v2 v3 v4 : ℂ,
        v1 * (fac0 * (lam + lam⁻¹ * a0)) + v2 * (fac0 * (-starRingEnd ℂ b0)) -
          (fac0 * (lam + lam⁻¹ * a0) * v3 + fac0 * b0 * v4) =
        fac0 * (v1 * (lam + lam⁻¹ * a0) + v2 * (-starRingEnd ℂ b0) -
          ((lam + lam⁻¹ * a0) * v3 + b0 * v4)) := fun _ _ _ _ ↦ by ring
    rw [hfac_out, hrhs_out]
    congr 1
    simp only [map_add, map_mul]
    rw [hconj_a0, hconj_b0, hconj_uhat0, ha0_eq, hb0_eq, huhat0_eq]
    dsimp only [a']
    rw [hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS0_ne, hT0_ne]
    rw [hS'c_eq, hT'c_eq, hS0_eq, hT0_eq, hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  · have hfun : (fun s ↦ darbouxMatrix lam1 (p s) (q s) lam 0 1) =
        fun s ↦ fac s * darbouxB lam1 (p s) (q s) :=
      funext fun s ↦ by rw [darbouxMatrix_def]; exact mat2_apply_zero_one _ _ _ _
    rw [hfun, mat2_apply_zero_one]
    refine (hfac_d.mul hb_d).congr_deriv ?_
    change fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * b0 + fac0 * b' = _
    have hfac_out :
        fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * b0 + fac0 * b' =
        fac0 * (((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * b0 + b') := by ring
    have hrhs_out : ∀ v1 v2 v3 v4 : ℂ,
        v1 * (fac0 * b0) + v2 * (fac0 * (lam * starRingEnd ℂ a0 + lam⁻¹)) -
          (fac0 * (lam + lam⁻¹ * a0) * v3 + fac0 * b0 * v4) =
        fac0 * (v1 * b0 + v2 * (lam * starRingEnd ℂ a0 + lam⁻¹) -
          ((lam + lam⁻¹ * a0) * v3 + b0 * v4)) := fun _ _ _ _ ↦ by ring
    rw [hfac_out, hrhs_out]
    congr 1
    simp only [map_add, map_mul]
    rw [hconj_a0, hconj_b0, hconj_uhat0, ha0_eq, hb0_eq, huhat0_eq]
    dsimp only [b']
    rw [hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS0_ne, hT0_ne]
    rw [hS'c_eq, hT'c_eq, hpqbar'_eq, hS0_eq, hT0_eq, hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  · have hfun : (fun s ↦ darbouxMatrix lam1 (p s) (q s) lam 1 0) =
        fun s ↦ fac s * (-starRingEnd ℂ (darbouxB lam1 (p s) (q s))) :=
      funext fun s ↦ by rw [darbouxMatrix_def]; exact mat2_apply_one_zero _ _ _ _
    rw [hfun, mat2_apply_one_zero]
    refine (hfac_d.mul hneg_conj_b_d).congr_deriv ?_
    change fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (-starRingEnd ℂ b0) +
      fac0 * (-starRingEnd ℂ b') = _
    have hfac_out :
        fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (-starRingEnd ℂ b0) +
          fac0 * (-starRingEnd ℂ b') =
        fac0 * (((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (-starRingEnd ℂ b0) +
          (-starRingEnd ℂ b')) := by ring
    have hrhs_out : ∀ v1 v2 v3 v4 : ℂ,
        v1 * (fac0 * (lam + lam⁻¹ * a0)) + v2 * (fac0 * (-starRingEnd ℂ b0)) -
          (fac0 * (-starRingEnd ℂ b0) * v3 + fac0 * (lam * starRingEnd ℂ a0 + lam⁻¹) * v4) =
        fac0 * (v1 * (lam + lam⁻¹ * a0) + v2 * (-starRingEnd ℂ b0) -
          ((-starRingEnd ℂ b0) * v3 + (lam * starRingEnd ℂ a0 + lam⁻¹) * v4)) :=
      fun _ _ _ _ ↦ by ring
    rw [hfac_out, hrhs_out]
    congr 1
    simp only [map_add, map_mul]
    rw [hconj_b', hconj_a0, hconj_b0, hconj_uhat0, ha0_eq, hb0_eq, huhat0_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS0_ne, hT0_ne]
    rw [hS'c_eq, hT'c_eq, hconj_pqbar', hS0_eq, hT0_eq, hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring
  · have hfun : (fun s ↦ darbouxMatrix lam1 (p s) (q s) lam 1 1) =
        fun s ↦ fac s * (lam * starRingEnd ℂ (darbouxA lam1 (p s) (q s)) + lam⁻¹) :=
      funext fun s ↦ by rw [darbouxMatrix_def]; exact mat2_apply_one_one _ _ _ _
    rw [hfun, mat2_apply_one_one]
    refine (hfac_d.mul ((hconj_a_d.const_mul lam).add_const lam⁻¹)).congr_deriv ?_
    change fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam * starRingEnd ℂ a0 + lam⁻¹) +
      fac0 * (lam * starRingEnd ℂ a') = _
    have hfac_out :
        fac0 * ((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam * starRingEnd ℂ a0 + lam⁻¹) +
          fac0 * (lam * starRingEnd ℂ a') =
        fac0 * (((1 / 2 : ℂ) * (S'c / S0 - T'c / T0)) * (lam * starRingEnd ℂ a0 + lam⁻¹) +
          lam * starRingEnd ℂ a') := by ring
    have hrhs_out : ∀ v1 v2 v3 v4 : ℂ,
        v1 * (fac0 * b0) + v2 * (fac0 * (lam * starRingEnd ℂ a0 + lam⁻¹)) -
          (fac0 * (-starRingEnd ℂ b0) * v3 + fac0 * (lam * starRingEnd ℂ a0 + lam⁻¹) * v4) =
        fac0 * (v1 * b0 + v2 * (lam * starRingEnd ℂ a0 + lam⁻¹) -
          ((-starRingEnd ℂ b0) * v3 + (lam * starRingEnd ℂ a0 + lam⁻¹) * v4)) :=
      fun _ _ _ _ ↦ by ring
    rw [hfac_out, hrhs_out]
    congr 1
    simp only [map_add, map_mul]
    rw [hconj_a', hconj_a0, hconj_b0, hconj_uhat0, ha0_eq, hb0_eq, huhat0_eq, hnl1]
    field_simp [hlam1, hl1_conj, hlam, hS0_ne, hT0_ne]
    rw [hS'c_eq, hT'c_eq, hS0_eq, hT0_eq, hnl1, hnp0, hnq0]
    field_simp [hlam1, hl1_conj]
    ring

/-- Spacetime sequence of one-fold Darboux transformed potentials $\hat{u}_n(t)$. -/
noncomputable def darbouxPotentialSeq (u : ℝ → ℤ → ℂ) (lam1 : ℂ)
    (φ1 : ℝ → ℤ → Fin 2 → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  darbouxPotential (u t n) lam1 (φ1 t n 0) (φ1 t n 1)

theorem darbouxPotentialSeq_def (u : ℝ → ℤ → ℂ) (lam1 : ℂ)
    (φ1 : ℝ → ℤ → Fin 2 → ℂ) :
    darbouxPotentialSeq u lam1 φ1 =
      fun t n ↦ darbouxPotential (u t n) lam1 (φ1 t n 0) (φ1 t n 1) := by
  rfl

@[simp]
theorem darbouxPotentialSeq_apply (u : ℝ → ℤ → ℂ) (lam1 : ℂ)
    (φ1 : ℝ → ℤ → Fin 2 → ℂ) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq u lam1 φ1 t n =
      darbouxPotential (u t n) lam1 (φ1 t n 0) (φ1 t n 1) := by
  rfl

/-- One-fold Darboux transformed Lax eigenfunction
$\hat{\varphi}_n(t) = M_n(\lambda) \varphi_n(t)$. -/
noncomputable def darbouxEigenfunction (lam1 : ℂ) (φ1 : ℝ → ℤ → Fin 2 → ℂ)
    (lam : ℂ) (φ : ℝ → ℤ → Fin 2 → ℂ) (t : ℝ) (n : ℤ) : Fin 2 → ℂ :=
  Matrix.mulVec (darbouxMatrix lam1 (φ1 t n 0) (φ1 t n 1) lam) (φ t n)

theorem darbouxEigenfunction_def (lam1 : ℂ) (φ1 : ℝ → ℤ → Fin 2 → ℂ)
    (lam : ℂ) (φ : ℝ → ℤ → Fin 2 → ℂ) :
    darbouxEigenfunction lam1 φ1 lam φ =
      fun t n ↦ Matrix.mulVec (darbouxMatrix lam1 (φ1 t n 0) (φ1 t n 1) lam) (φ t n) := by
  rfl

@[simp]
theorem darbouxEigenfunction_apply (lam1 : ℂ) (φ1 : ℝ → ℤ → Fin 2 → ℂ)
    (lam : ℂ) (φ : ℝ → ℤ → Fin 2 → ℂ) (t : ℝ) (n : ℤ) :
    darbouxEigenfunction lam1 φ1 lam φ t n =
      Matrix.mulVec (darbouxMatrix lam1 (φ1 t n 0) (φ1 t n 1) lam) (φ t n) := by
  rfl

/-- One-fold Darboux covariance for the non-standard Ablowitz--Ladik Lax pair: if $u$ solves
the Ablowitz--Ladik equation, $\varphi_1$ is a nontrivial Lax-pair eigenfunction at
$\lambda_1 \neq 0$, and $\varphi$ is any Lax-pair solution at $\lambda \neq 0$, then
$\hat{\varphi}_n = M_n(\lambda) \varphi_n$ solves the Lax pair for $\hat{u}_n$. -/
theorem isLaxPairSolution_darboux {u : ℝ → ℤ → ℂ} {lam1 lam : ℂ}
    {φ1 φ : ℝ → ℤ → Fin 2 → ℂ} (hu : IsAblowitzLadikSolution u) (hlam1 : lam1 ≠ 0)
    (hφ1 : IsLaxPairSolution u lam1 φ1) (hnt : ∃ t₀ n₀, φ1 t₀ n₀ ≠ 0)
    (hlam : lam ≠ 0) (hφ : IsLaxPairSolution u lam φ) :
    IsLaxPairSolution (darbouxPotentialSeq u lam1 φ1) lam
      (darbouxEigenfunction lam1 φ1 lam φ) := by
  refine ⟨fun n t ↦ ?_, fun n t i ↦ ?_⟩
  · have hpq := isLaxPairSolution_ne_zero hu.continuous hlam1 hφ1 hnt t n
    have hvec : (fun k : Fin 2 ↦ match k with | 0 => φ1 t n 0 | 1 => φ1 t n 1) = φ1 t n := by
      ext k; rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;> rfl
    have hz := darboux_zeroCurvature_space (u := u t n) hlam1 hlam hpq
    dsimp only at hz
    rw [hvec, ← hφ1.1 n t] at hz
    rw [darbouxEigenfunction_apply, darbouxEigenfunction_apply, darbouxPotentialSeq_apply,
      hφ.1 n t, Matrix.mulVec_mulVec, ← hz, ← Matrix.mulVec_mulVec]
  · have hpq := isLaxPairSolution_ne_zero hu.continuous hlam1 hφ1 hnt t n
    have hM0 := darboux_zeroCurvature_time hlam1 hlam hφ1 hpq i 0
    have hM1 := darboux_zeroCurvature_time hlam1 hlam hφ1 hpq i 1
    have hφ0 := hφ.2 n t 0
    have hφ1_d := hφ.2 n t 1
    have hfun : (fun s ↦ darbouxEigenfunction lam1 φ1 lam φ s n i) =
        fun s ↦ darbouxMatrix lam1 (φ1 s n 0) (φ1 s n 1) lam i 0 * φ s n 0 +
          darbouxMatrix lam1 (φ1 s n 0) (φ1 s n 1) lam i 1 * φ s n 1 :=
      funext fun s ↦ by
        rw [darbouxEigenfunction_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfun]
    refine ((hM0.mul hφ0).add (hM1.mul hφ1_d)).congr_deriv ?_
    simp only [darbouxPotentialSeq_apply, darbouxEigenfunction_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private theorem differentiableAt_laxSpaceMatrix {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (lam : ℂ) (i j : Fin 2) :
    DifferentiableAt ℝ (fun s ↦ laxSpaceMatrix (f s) lam i j) t := by
  have hpos : 0 < 1 + normSq (f t) := by positivity [normSq_nonneg (f t)]
  have hns : HasDerivAt (fun s ↦ 1 + normSq (f s))
      (2 * (f t).re * (deriv f t).re + 2 * (f t).im * (deriv f t).im) t :=
    ((hasDerivAt_normSq hf.hasDerivAt).const_add 1).congr_deriv (by ring)
  have hinv : DifferentiableAt ℝ
      (fun s ↦ ((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹) t := by
    have hr := ((hns.sqrt hpos.ne').inv (Real.sqrt_ne_zero'.2 hpos)).ofReal_comp
    simpa only [ofReal_inv, Pi.inv_apply] using hr.differentiableAt
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
  · have hfun : (fun s ↦ laxSpaceMatrix (f s) lam 0 0) =
        fun s ↦ ((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹ * lam :=
      funext fun s ↦ by rw [laxSpaceMatrix_def]; exact mat2_apply_zero_zero _ _ _ _
    rw [hfun]; exact hinv.mul_const lam
  · have hfun : (fun s ↦ laxSpaceMatrix (f s) lam 0 1) =
        fun s ↦ ((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹ * f s :=
      funext fun s ↦ by rw [laxSpaceMatrix_def]; exact mat2_apply_zero_one _ _ _ _
    rw [hfun]; exact hinv.mul hf
  · have hfun : (fun s ↦ laxSpaceMatrix (f s) lam 1 0) =
        fun s ↦ -((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (f s) :=
      funext fun s ↦ by rw [laxSpaceMatrix_def]; exact mat2_apply_one_zero _ _ _ _
    rw [hfun]; exact hinv.neg.mul hf.hasDerivAt.star.differentiableAt
  · have hfun : (fun s ↦ laxSpaceMatrix (f s) lam 1 1) =
        fun s ↦ ((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹ * lam⁻¹ :=
      funext fun s ↦ by rw [laxSpaceMatrix_def]; exact mat2_apply_one_one _ _ _ _
    rw [hfun]; exact hinv.mul_const lam⁻¹

private theorem hasDerivAt_matrix_mul_fin2 {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have hfun : (fun s ↦ (A s * B s) i j) =
      fun s ↦ A s i 0 * B s 0 j + A s i 1 * B s 1 j :=
    funext fun s ↦ by simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  refine (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- One-fold Darboux invariance of the focusing Ablowitz--Ladik equation: if $u$ solves the
Ablowitz--Ladik equation and $\varphi_1$ is a nontrivial Lax-pair eigenfunction at
$\lambda_1 \neq 0$, then the transformed potential sequence $\hat{u}_n(t)$ also solves the
Ablowitz--Ladik equation. -/
theorem isAblowitzLadikSolution_darboux {u : ℝ → ℤ → ℂ} {lam1 : ℂ}
    {φ1 : ℝ → ℤ → Fin 2 → ℂ} (hu : IsAblowitzLadikSolution u) (hlam1 : lam1 ≠ 0)
    (hφ1 : IsLaxPairSolution u lam1 φ1) (hnt : ∃ t₀ n₀, φ1 t₀ n₀ ≠ 0) :
    IsAblowitzLadikSolution (darbouxPotentialSeq u lam1 φ1) := by
  obtain ⟨lam, hlam, hdet_ne⟩ := exists_det_darbouxMatrix_ne_zero hlam1
  rw [isAblowitzLadikSolution_iff_laxCompatibility hlam]
  intro n t i j
  let uhat := darbouxPotentialSeq u lam1 φ1
  have hl1_conj : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hpq_n : ∀ s m, φ1 s m 0 ≠ 0 ∨ φ1 s m 1 ≠ 0 :=
    fun s m ↦ isLaxPairSolution_ne_zero hu.continuous hlam1 hφ1 hnt s m
  have huhat_diff : DifferentiableAt ℝ (fun s ↦ uhat s n) t := by
    have hfun : (fun s ↦ uhat s n) = fun s ↦
        -(lam1 * ((normSq (φ1 s n 0) : ℂ) + (normSq lam1 : ℂ) * (normSq (φ1 s n 1) : ℂ))) /
            (starRingEnd ℂ lam1 *
              ((normSq lam1 : ℂ) * (normSq (φ1 s n 0) : ℂ) + (normSq (φ1 s n 1) : ℂ))) * u s n +
          (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * φ1 s n 0 * starRingEnd ℂ (φ1 s n 1)) /
            (starRingEnd ℂ lam1 ^ 2 *
              ((normSq lam1 : ℂ) * (normSq (φ1 s n 0) : ℂ) + (normSq (φ1 s n 1) : ℂ))) :=
      funext fun s ↦ by dsimp only [uhat]; rw [darbouxPotentialSeq_apply, darbouxPotential_def]
    rw [hfun]
    have hdp := (hasDerivAt_ofReal_normSq (hφ1.2 n t 0)).differentiableAt
    have hdq := (hasDerivAt_ofReal_normSq (hφ1.2 n t 1)).differentiableAt
    have hS_d : DifferentiableAt ℝ
        (fun s ↦ (normSq (φ1 s n 0) : ℂ) + (normSq lam1 : ℂ) * (normSq (φ1 s n 1) : ℂ)) t :=
      hdp.add (hdq.const_mul _)
    have hT_d : DifferentiableAt ℝ
        (fun s ↦ (normSq lam1 : ℂ) * (normSq (φ1 s n 0) : ℂ) + (normSq (φ1 s n 1) : ℂ)) t :=
      (hdp.const_mul _).add hdq
    have hT_ne : ((normSq lam1 : ℂ) * (normSq (φ1 t n 0) : ℂ) + (normSq (φ1 t n 1) : ℂ)) ≠ 0 :=
      darboux_t_ne_zero hlam1 (hpq_n t n)
    have hnum1 : DifferentiableAt ℝ
        (fun s ↦ -(lam1 * ((normSq (φ1 s n 0) : ℂ) +
          (normSq lam1 : ℂ) * (normSq (φ1 s n 1) : ℂ)))) t :=
      (hS_d.const_mul lam1).neg
    have hden1 := hT_d.const_mul (starRingEnd ℂ lam1)
    have hnum2 : DifferentiableAt ℝ
        (fun s ↦ lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * φ1 s n 0 *
          starRingEnd ℂ (φ1 s n 1)) t :=
      (((hφ1.2 n t 0).differentiableAt.const_mul _).mul (hφ1.2 n t 1).star.differentiableAt)
    have hden2 := hT_d.const_mul (starRingEnd ℂ lam1 ^ 2)
    exact ((hnum1.div hden1 (mul_ne_zero hl1_conj hT_ne)).mul (hu n t).differentiableAt).add
      (hnum2.div hden2 (mul_ne_zero (pow_ne_zero 2 hl1_conj) hT_ne))
  let Uhat : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ laxSpaceMatrix (uhat s n) lam
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ laxSpaceMatrix (u s n) lam
  let M : ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun m s ↦ darbouxMatrix lam1 (φ1 s m 0) (φ1 s m 1) lam
  let Uhat' : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦ deriv (fun s ↦ Uhat s r c) t
  have hUhat_d : ∀ r c, HasDerivAt (fun s ↦ Uhat s r c) (Uhat' r c) t :=
    fun r c ↦ (differentiableAt_laxSpaceMatrix huhat_diff lam r c).hasDerivAt
  have hU_d := (isAblowitzLadikSolution_iff_laxCompatibility hlam).1 hu n t
  have hMn_d : ∀ r c, HasDerivAt (fun s ↦ M n s r c)
      ((laxTimeMatrix (uhat t n) (uhat t (n - 1)) lam * M n t -
        M n t * laxTimeMatrix (u t n) (u t (n - 1)) lam) r c) t :=
    fun r c ↦ darboux_zeroCurvature_time hlam1 hlam hφ1 (hpq_n t n) r c
  have hMnp1_d : ∀ r c, HasDerivAt (fun s ↦ M (n + 1) s r c)
      ((laxTimeMatrix (uhat t (n + 1)) (uhat t n) lam * M (n + 1) t -
        M (n + 1) t * laxTimeMatrix (u t (n + 1)) (u t n) lam) r c) t := by
    intro r c
    have hd := darboux_zeroCurvature_time hlam1 hlam hφ1 (hpq_n t (n + 1)) r c
    rw [add_sub_cancel_right] at hd
    exact hd
  have hspace_all : ∀ s, Uhat s * M n s = M (n + 1) s * U s := by
    intro s
    have hvec : (fun k : Fin 2 ↦ match k with | 0 => φ1 s n 0 | 1 => φ1 s n 1) = φ1 s n := by
      ext k; rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;> rfl
    have hz := darboux_zeroCurvature_space (u := u s n) hlam1 hlam (hpq_n s n)
    dsimp only at hz
    rw [hvec, ← hφ1.1 n s] at hz
    exact hz
  have hderiv_eq :
      Uhat' * M n t + Uhat t *
          (laxTimeMatrix (uhat t n) (uhat t (n - 1)) lam * M n t -
            M n t * laxTimeMatrix (u t n) (u t (n - 1)) lam) =
        (laxTimeMatrix (uhat t (n + 1)) (uhat t n) lam * M (n + 1) t -
          M (n + 1) t * laxTimeMatrix (u t (n + 1)) (u t n) lam) * U t +
          M (n + 1) t *
            (laxTimeMatrix (u t (n + 1)) (u t n) lam * U t -
              U t * laxTimeMatrix (u t n) (u t (n - 1)) lam) := by
    ext r c
    have hL := hasDerivAt_matrix_mul_fin2 hUhat_d hMn_d r c
    have hR := hasDerivAt_matrix_mul_fin2 hMnp1_d hU_d r c
    have heq : (fun s ↦ (Uhat s * M n s) r c) = fun s ↦ (M (n + 1) s * U s) r c :=
      funext fun s ↦ congrArg (fun X ↦ X r c) (hspace_all s)
    rw [heq] at hL
    exact hL.unique hR
  set M0 := M n t
  set M1 := M (n + 1) t
  set U0 := U t
  set Uhat0 := Uhat t
  set Vhat0 := laxTimeMatrix (uhat t n) (uhat t (n - 1)) lam
  set Vhat1 := laxTimeMatrix (uhat t (n + 1)) (uhat t n) lam
  set V0 := laxTimeMatrix (u t n) (u t (n - 1)) lam
  set V1 := laxTimeMatrix (u t (n + 1)) (u t n) lam
  have hspace0 : Uhat0 * M0 = M1 * U0 := hspace_all t
  have hprod_eq : Uhat' * M0 = (Vhat1 * Uhat0 - Uhat0 * Vhat0) * M0 := by
    have hrhs : (Vhat1 * M1 - M1 * V1) * U0 + M1 * (V1 * U0 - U0 * V0) =
        Vhat1 * (M1 * U0) - (M1 * U0) * V0 := by
      simp only [sub_mul, mul_sub, mul_assoc]
      exact sub_add_sub_cancel _ _ _
    rw [hrhs, ← hspace0] at hderiv_eq
    calc Uhat' * M0
        = (Vhat1 * (Uhat0 * M0) - (Uhat0 * M0) * V0) -
            Uhat0 * (Vhat0 * M0 - M0 * V0) := eq_sub_of_add_eq hderiv_eq
      _ = (Vhat1 * Uhat0 * M0 - Uhat0 * M0 * V0) -
            (Uhat0 * Vhat0 * M0 - Uhat0 * M0 * V0) := by
            simp only [mul_sub, mul_assoc]
      _ = Vhat1 * Uhat0 * M0 - Uhat0 * Vhat0 * M0 := sub_sub_sub_cancel_right _ _ _
      _ = (Vhat1 * Uhat0 - Uhat0 * Vhat0) * M0 := (sub_mul _ _ _).symm
  have hinv : M0 * M0⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M0 (Ne.isUnit (hdet_ne (hpq_n t n)))
  have hUhat'_eq : Uhat' = Vhat1 * Uhat0 - Uhat0 * Vhat0 := by
    calc Uhat' = Uhat' * (M0 * M0⁻¹) := by rw [hinv, mul_one]
      _ = (Uhat' * M0) * M0⁻¹ := (mul_assoc _ _ _).symm
      _ = ((Vhat1 * Uhat0 - Uhat0 * Vhat0) * M0) * M0⁻¹ := by rw [hprod_eq]
      _ = (Vhat1 * Uhat0 - Uhat0 * Vhat0) * (M0 * M0⁻¹) := mul_assoc _ _ _
      _ = Vhat1 * Uhat0 - Uhat0 * Vhat0 := by rw [hinv, mul_one]
  exact (hUhat_d i j).congr_deriv (congrArg (fun X ↦ X i j) hUhat'_eq)

end Papers.arxiv_2303_17052

end

