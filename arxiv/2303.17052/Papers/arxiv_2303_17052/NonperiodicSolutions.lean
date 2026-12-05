module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Rogue
   waves arising on the standing periodic waves in the Ablowitz-Ladik equation",
   arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.SpectralStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonperiodic Second Solutions of the Separated Lax System

Formalizes Section 5 (`\label{sec:6}`, Lemma `\ref{lem-second-solution}` and Remark
`\ref{rem-reduction}`) of Jinbing Chen and Dmitry E. Pelinovsky, *"Rogue waves arising on the
standing periodic waves in the Ablowitz-Ladik equation"* (`arXiv:2303.17052v1`,
`ALwaves.tex`):

* The second-solution ansatz (`secondLaxAnsatzP`, `secondLaxAnsatzQ`), its unit Wronskian
  (`wronskian_secondLaxAnsatz`), and pointwise linear independence over $\mathbb{C}$
  (`linearIndependent_secondLaxAnsatz`).
* The auxiliary quantities $\Delta_n$, $\Sigma_n$, spatial step, and temporal derivative
  (`thetaDelta`, `thetaSigma`, `thetaSpatialStep`, `thetaTimeDeriv`), positivity of $\Delta_n$
  (`thetaDelta_eq_normSq_step`, `thetaDelta_re_pos`, `thetaDelta_ne_zero`), and the squared-norm
  derivative identity (`hasDerivAt_normSq_add`).
* Full characterization of the second solution for any nontrivial separated Lax solution without
  requiring spectral-curve relations (`isSeparatedLaxSolution_secondLaxAnsatz_iff`).
* Zero-curvature compatibility of the $\theta$-system (`hasDerivAt_thetaSpatialStep`) and global
  existence of $\theta_n(t)$ from arbitrary initial datum (`exists_theta_secondLaxAnsatz`).
* Temporal unboundedness of the second solution when $\theta_n(t) = \Theta_n + i t$
  (`tendsto_norm_secondLaxAnsatz_atTop`, `tendsto_norm_secondLaxAnsatz_atBot`).

## Main declarations

* `Papers.arxiv_2303_17052.secondLaxAnsatzP`, `Papers.arxiv_2303_17052.secondLaxAnsatzQ`:
  second-solution ansatz.
* `Papers.arxiv_2303_17052.wronskian_secondLaxAnsatz`,
  `Papers.arxiv_2303_17052.linearIndependent_secondLaxAnsatz`: Wronskian and independence.
* `Papers.arxiv_2303_17052.thetaDelta`, `Papers.arxiv_2303_17052.thetaSigma`,
  `Papers.arxiv_2303_17052.thetaSpatialStep`, `Papers.arxiv_2303_17052.thetaTimeDeriv`:
  coefficients of the $\theta$-system.
* `Papers.arxiv_2303_17052.thetaDelta_eq_normSq_step`,
  `Papers.arxiv_2303_17052.thetaDelta_re_pos`, `Papers.arxiv_2303_17052.thetaDelta_ne_zero`,
  `Papers.arxiv_2303_17052.hasDerivAt_normSq_add`: norm identities.
* `Papers.arxiv_2303_17052.isSeparatedLaxSolution_secondLaxAnsatz_iff`: Lemma and Remark
  characterizing the second solution.
* `Papers.arxiv_2303_17052.hasDerivAt_thetaSpatialStep`,
  `Papers.arxiv_2303_17052.exists_theta_secondLaxAnsatz`: compatibility and global existence.
* `Papers.arxiv_2303_17052.tendsto_norm_secondLaxAnsatz_atTop`,
  `Papers.arxiv_2303_17052.tendsto_norm_secondLaxAnsatz_atBot`: temporal unboundedness.

## Source correspondence

* `ALwaves.tex` Section 5 (`\label{sec:6}`, `\eqref{eigenfunction-second}`--`\eqref{tech-eq-2}`,
  Lemma `\ref{lem-second-solution}`, Remark `\ref{rem-reduction}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Filter

/-! ### Second-solution ansatz and linear independence -/

/-- First component $\hat{P}_n(t) = P_n(t)\theta_n(t) - \bar{Q}_n(t) / (|P_n(t)|^2 + |Q_n(t)|^2)$
of the second solution of the separated Lax system. -/
noncomputable def secondLaxAnsatzP (P Q θ : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  P t n * θ t n - starRingEnd ℂ (Q t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ))

theorem secondLaxAnsatzP_def :
    secondLaxAnsatzP = fun P Q θ t n ↦
      P t n * θ t n - starRingEnd ℂ (Q t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ)) := by
  rfl

@[simp]
theorem secondLaxAnsatzP_apply (P Q θ : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    secondLaxAnsatzP P Q θ t n =
      P t n * θ t n - starRingEnd ℂ (Q t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ)) := by
  rfl

/-- Second component $\hat{Q}_n(t) = Q_n(t)\theta_n(t) + \bar{P}_n(t) / (|P_n(t)|^2 + |Q_n(t)|^2)$
of the second solution of the separated Lax system. -/
noncomputable def secondLaxAnsatzQ (P Q θ : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  Q t n * θ t n + starRingEnd ℂ (P t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ))

theorem secondLaxAnsatzQ_def :
    secondLaxAnsatzQ = fun P Q θ t n ↦
      Q t n * θ t n + starRingEnd ℂ (P t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ)) := by
  rfl

@[simp]
theorem secondLaxAnsatzQ_apply (P Q θ : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    secondLaxAnsatzQ P Q θ t n =
      Q t n * θ t n + starRingEnd ℂ (P t n) / ((normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ)) := by
  rfl

private theorem normSq_add_pos {p q : ℂ} (hnt : p ≠ 0 ∨ q ≠ 0) :
    0 < normSq p + normSq q := by
  rcases hnt with hp | hq
  · linarith [normSq_pos.2 hp, normSq_nonneg q]
  · linarith [normSq_nonneg p, normSq_pos.2 hq]

private theorem ofReal_normSq_add_ne_zero {p q : ℂ} (hnt : p ≠ 0 ∨ q ≠ 0) :
    (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < normSq p + normSq q := normSq_add_pos hnt
  exact_mod_cast hpos.ne'

/-- Unit Wronskian identity $P_n \hat{Q}_n - Q_n \hat{P}_n = 1$ for the second-solution ansatz. -/
theorem wronskian_secondLaxAnsatz {P Q θ : ℝ → ℤ → ℂ} {t : ℝ} {n : ℤ}
    (hnt : P t n ≠ 0 ∨ Q t n ≠ 0) :
    P t n * secondLaxAnsatzQ P Q θ t n - Q t n * secondLaxAnsatzP P Q θ t n = 1 := by
  have hD : (normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ) ≠ 0 := ofReal_normSq_add_ne_zero hnt
  simp only [secondLaxAnsatzP_apply, secondLaxAnsatzQ_apply]
  have hP : P t n * starRingEnd ℂ (P t n) = (normSq (P t n) : ℂ) := mul_conj (P t n)
  have hQ : Q t n * starRingEnd ℂ (Q t n) = (normSq (Q t n) : ℂ) := mul_conj (Q t n)
  field_simp [hD]
  linear_combination hP + hQ

/-- At every $(t, n)$ where $(P_n(t), Q_n(t)) \neq (0, 0)$, the vectors $(P_n, Q_n)$ and
$(\hat{P}_n, \hat{Q}_n)$ are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_secondLaxAnsatz {P Q θ : ℝ → ℤ → ℂ} {t : ℝ} {n : ℤ}
    (hnt : P t n ≠ 0 ∨ Q t n ≠ 0) :
    LinearIndependent ℂ
      (![![P t n, Q t n], ![secondLaxAnsatzP P Q θ t n, secondLaxAnsatzQ P Q θ t n]] :
        Fin 2 → Fin 2 → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 * P t n + g 1 * secondLaxAnsatzP P Q θ t n = 0 := by
    have := congrFun hg 0
    simpa [Fin.sum_univ_two] using this
  have h1 : g 0 * Q t n + g 1 * secondLaxAnsatzQ P Q θ t n = 0 := by
    have := congrFun hg 1
    simpa [Fin.sum_univ_two] using this
  have hW : P t n * secondLaxAnsatzQ P Q θ t n - Q t n * secondLaxAnsatzP P Q θ t n = 1 :=
    wronskian_secondLaxAnsatz hnt
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · linear_combination secondLaxAnsatzQ P Q θ t n * h0 - secondLaxAnsatzP P Q θ t n * h1 -
      g 0 * hW
  · linear_combination -Q t n * h0 + P t n * h1 - g 1 * hW

/-! ### Auxiliary quantities $\Delta_n$, $\Sigma_n$, and norm identities -/

/-- Auxiliary denominator quantity $\Delta_n$ for the spatial difference equation of $\theta_n$. -/
noncomputable def thetaDelta (u lam1 p q : ℂ) : ℂ :=
  (normSq lam1 : ℂ) ^ 2 * (normSq p : ℂ) + (normSq q : ℂ) +
    (normSq lam1 : ℂ) * (normSq u : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) +
    ((normSq lam1 : ℂ) - 1) *
      (starRingEnd ℂ lam1 * u * starRingEnd ℂ p * q +
        lam1 * starRingEnd ℂ u * p * starRingEnd ℂ q)

theorem thetaDelta_def (u lam1 p q : ℂ) :
    thetaDelta u lam1 p q =
      (normSq lam1 : ℂ) ^ 2 * (normSq p : ℂ) + (normSq q : ℂ) +
        (normSq lam1 : ℂ) * (normSq u : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) +
        ((normSq lam1 : ℂ) - 1) *
          (starRingEnd ℂ lam1 * u * starRingEnd ℂ p * q +
            lam1 * starRingEnd ℂ u * p * starRingEnd ℂ q) := by
  rfl

/-- Auxiliary numerator quantity $\Sigma_n$ for the temporal differential equation of $\theta_n$. -/
noncomputable def thetaSigma (u um1 lam1 p q : ℂ) : ℂ :=
  (lam1 * u + starRingEnd ℂ lam1 * um1) * starRingEnd ℂ p ^ 2 +
    (starRingEnd ℂ lam1 * starRingEnd ℂ u + lam1 * starRingEnd ℂ um1) * starRingEnd ℂ q ^ 2 -
    (1 + (normSq lam1 : ℂ)⁻¹) * (lam1 ^ 2 - starRingEnd ℂ lam1 ^ 2) *
      starRingEnd ℂ p * starRingEnd ℂ q

theorem thetaSigma_def (u um1 lam1 p q : ℂ) :
    thetaSigma u um1 lam1 p q =
      (lam1 * u + starRingEnd ℂ lam1 * um1) * starRingEnd ℂ p ^ 2 +
        (starRingEnd ℂ lam1 * starRingEnd ℂ u + lam1 * starRingEnd ℂ um1) * starRingEnd ℂ q ^ 2 -
        (1 + (normSq lam1 : ℂ)⁻¹) * (lam1 ^ 2 - starRingEnd ℂ lam1 ^ 2) *
          starRingEnd ℂ p * starRingEnd ℂ q := by
  rfl

/-- Right-hand side of the spatial difference equation for $\theta_{n+1} - \theta_n$ in the
second-solution ansatz. -/
noncomputable def thetaSpatialStep (u lam1 p q : ℂ) : ℂ :=
  (((normSq lam1 : ℂ) - 1) *
    (starRingEnd ℂ lam1 * u * starRingEnd ℂ p ^ 2 -
      lam1 * starRingEnd ℂ u * starRingEnd ℂ q ^ 2 -
      (1 + (normSq lam1 : ℂ)) * starRingEnd ℂ p * starRingEnd ℂ q)) /
    (((normSq p : ℂ) + (normSq q : ℂ)) * thetaDelta u lam1 p q)

theorem thetaSpatialStep_def (u lam1 p q : ℂ) :
    thetaSpatialStep u lam1 p q =
      (((normSq lam1 : ℂ) - 1) *
        (starRingEnd ℂ lam1 * u * starRingEnd ℂ p ^ 2 -
          lam1 * starRingEnd ℂ u * starRingEnd ℂ q ^ 2 -
          (1 + (normSq lam1 : ℂ)) * starRingEnd ℂ p * starRingEnd ℂ q)) /
        (((normSq p : ℂ) + (normSq q : ℂ)) * thetaDelta u lam1 p q) := by
  rfl

/-- Right-hand side of the temporal differential equation for $\dot{\theta}_n$ in the
second-solution ansatz. -/
noncomputable def thetaTimeDeriv (u um1 lam1 p q : ℂ) : ℂ :=
  (I * ((normSq lam1 : ℂ) - 1) * thetaSigma u um1 lam1 p q) /
    ((normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2)

theorem thetaTimeDeriv_def (u um1 lam1 p q : ℂ) :
    thetaTimeDeriv u um1 lam1 p q =
      (I * ((normSq lam1 : ℂ) - 1) * thetaSigma u um1 lam1 p q) /
        ((normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2) := by
  rfl

private theorem inv_sqrt_sq (u : ℂ) :
    (((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹) ^ 2 * (1 + (normSq u : ℂ)) = 1 := by
  have hpos : 0 < 1 + normSq u := by positivity [normSq_nonneg u]
  have hne : ((Real.sqrt (1 + normSq u) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  have hsq : ((Real.sqrt (1 + normSq u) : ℝ) : ℂ) ^ 2 = 1 + (normSq u : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast
    rfl
  rw [inv_pow, ← hsq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hne)

/-- Identity expressing $\Delta_n$ as $|\lambda_1|^2 (1 + |u|^2)(|p'|^2 + |q'|^2)$ after one
spatial Lax step. -/
theorem thetaDelta_eq_normSq_step {u lam1 p q p' q' : ℂ} (hlam1 : lam1 ≠ 0)
    (hp' : p' = ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹ * (lam1 * p + u * q))
    (hq' : q' = ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹ * (-starRingEnd ℂ u * p + lam1⁻¹ * q)) :
    thetaDelta u lam1 p q =
      (normSq lam1 : ℂ) * (1 + (normSq u : ℂ)) * ((normSq p' : ℂ) + (normSq q' : ℂ)) := by
  set s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
  have hs_conj : starRingEnd ℂ s = s := by
    simp only [s, map_inv₀, conj_ofReal]
  have hs_sq : s ^ 2 * (1 + (normSq u : ℂ)) = 1 := inv_sqrt_sq u
  have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero _).2 hlam1
  rw [thetaDelta_def]
  have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ (mul_conj z).symm
  rw [hp', hq', hns (s * (lam1 * p + u * q)), hns (s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)),
    hns lam1, hns p, hns q, hns u]
  simp only [map_mul, map_add, map_neg, map_inv₀, starRingEnd_self_apply, hs_conj]
  have hfac : (lam1 * starRingEnd ℂ lam1) * (1 + u * starRingEnd ℂ u) *
      (s * (lam1 * p + u * q) * (s * (starRingEnd ℂ lam1 * starRingEnd ℂ p +
          starRingEnd ℂ u * starRingEnd ℂ q)) +
        s * (-starRingEnd ℂ u * p + lam1⁻¹ * q) *
          (s * (-u * starRingEnd ℂ p + (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ q))) =
      (s ^ 2 * (1 + u * starRingEnd ℂ u)) *
        ((lam1 * starRingEnd ℂ lam1) *
          ((lam1 * p + u * q) * (starRingEnd ℂ lam1 * starRingEnd ℂ p +
              starRingEnd ℂ u * starRingEnd ℂ q) +
            (-starRingEnd ℂ u * p + lam1⁻¹ * q) *
              (-u * starRingEnd ℂ p + (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ q))) := by ring
  rw [hfac, ← hns u, hs_sq, one_mul, hns u]
  field_simp [hlam1, hcl]
  ring

/-- Positivity of $\mathrm{Re}(\Delta_n)$ whenever $\lambda_1 \neq 0$ and
$(p, q) \neq (0, 0)$. -/
theorem thetaDelta_re_pos {u lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hnt : p ≠ 0 ∨ q ≠ 0) :
    0 < (thetaDelta u lam1 p q).re := by
  set s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
  set p' : ℂ := s * (lam1 * p + u * q)
  set q' : ℂ := s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)
  have hnt' : p' ≠ 0 ∨ q' ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hp0, hq0⟩ := hboth
    have hs_sq : s ^ 2 * (1 + (normSq u : ℂ)) = 1 := inv_sqrt_sq u
    have hns_u : (normSq u : ℂ) = u * starRingEnd ℂ u := (mul_conj u).symm
    have hp_zero : p = 0 := by
      have h1 : s * (lam1⁻¹ * p' - u * q') = p := by
        dsimp only [p', q']
        calc s * (lam1⁻¹ * (s * (lam1 * p + u * q)) -
                u * (s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)))
            = s ^ 2 * (lam1 * lam1⁻¹ + u * starRingEnd ℂ u) * p := by ring
          _ = s ^ 2 * (1 + (normSq u : ℂ)) * p := by rw [mul_inv_cancel₀ hlam1, hns_u]
          _ = p := by rw [hs_sq, one_mul]
      rw [← h1, hp0, hq0]
      ring
    have hq_zero : q = 0 := by
      have h2 : s * (starRingEnd ℂ u * p' + lam1 * q') = q := by
        dsimp only [p', q']
        calc s * (starRingEnd ℂ u * (s * (lam1 * p + u * q)) +
                lam1 * (s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)))
            = s ^ 2 * (lam1 * lam1⁻¹ + u * starRingEnd ℂ u) * q := by ring
          _ = s ^ 2 * (1 + (normSq u : ℂ)) * q := by rw [mul_inv_cancel₀ hlam1, hns_u]
          _ = q := by rw [hs_sq, one_mul]
      rw [← h2, hp0, hq0]
      ring
    exact hnt.elim (· hp_zero) (· hq_zero)
  rw [thetaDelta_eq_normSq_step hlam1 rfl rfl]
  have hr : ((normSq lam1 * (1 + normSq u) * (normSq p' + normSq q') : ℝ) : ℂ) =
      (normSq lam1 : ℂ) * (1 + (normSq u : ℂ)) * ((normSq p' : ℂ) + (normSq q' : ℂ)) := by
    push_cast
    rfl
  rw [← hr, ofReal_re]
  have h1 : 0 < normSq lam1 := normSq_pos.2 hlam1
  have h2 : 0 < 1 + normSq u := by positivity [normSq_nonneg u]
  have h3 : 0 < normSq p' + normSq q' := normSq_add_pos hnt'
  positivity

/-- Nonvanishing of $\Delta_n$ whenever $\lambda_1 \neq 0$ and $(p, q) \neq (0, 0)$. -/
theorem thetaDelta_ne_zero {u lam1 p q : ℂ} (hlam1 : lam1 ≠ 0) (hnt : p ≠ 0 ∨ q ≠ 0) :
    thetaDelta u lam1 p q ≠ 0 := by
  intro h0
  have hpos := thetaDelta_re_pos (u := u) hlam1 hnt
  rw [h0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Time derivative of $|P_n(t)|^2 + |Q_n(t)|^2$ for any separated Lax solution. -/
theorem hasDerivAt_normSq_add {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℝ → ℤ → ℂ}
    (hPQ : IsSeparatedLaxSolution U ω lam1 P Q) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ (normSq (P s n) : ℂ) + (normSq (Q s n) : ℂ))
      (I * (separatedLaxW U lam1 n - starRingEnd ℂ (separatedLaxW U lam1 n)) *
          ((normSq (P t n) : ℂ) - (normSq (Q t n) : ℂ)) +
        I * ((lam1 - (starRingEnd ℂ lam1)⁻¹) * U n +
          (starRingEnd ℂ lam1 - lam1⁻¹) * U (n - 1)) *
          starRingEnd ℂ (P t n) * Q t n -
        I * ((starRingEnd ℂ lam1 - lam1⁻¹) * starRingEnd ℂ (U n) +
          (lam1 - (starRingEnd ℂ lam1)⁻¹) * starRingEnd ℂ (U (n - 1))) *
          P t n * starRingEnd ℂ (Q t n)) t := by
  obtain ⟨hdP, hdQ⟩ := ((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).2 n t
  have hfun : (fun s ↦ (normSq (P s n) : ℂ) + (normSq (Q s n) : ℂ)) =
      fun s ↦ P s n * starRingEnd ℂ (P s n) + Q s n * starRingEnd ℂ (Q s n) :=
    funext fun s ↦ by rw [mul_conj, mul_conj]
  rw [hfun]
  refine ((hdP.mul hdP.star).add (hdQ.mul hdQ.star)).congr_deriv ?_
  have hP : (normSq (P t n) : ℂ) = P t n * starRingEnd ℂ (P t n) := (mul_conj _).symm
  have hQ : (normSq (Q t n) : ℂ) = Q t n * starRingEnd ℂ (Q t n) := (mul_conj _).symm
  rw [hP, hQ]
  simp only [Complex.star_def, map_mul, map_add, map_sub, map_neg, map_inv₀, conj_I, conj_ofReal,
    starRingEnd_self_apply]
  ring

/-! ### Matrix-frame reduction for the second-solution equations -/

private noncomputable def frameB (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let D : ℂ := (normSq p : ℂ) + (normSq q : ℂ)
  mat2 p (-starRingEnd ℂ q / D) q (starRingEnd ℂ p / D)

private noncomputable def frameBInv (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let D : ℂ := (normSq p : ℂ) + (normSq q : ℂ)
  mat2 (starRingEnd ℂ p / D) (starRingEnd ℂ q / D) (-q) p

private noncomputable def sepTimeMat (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (I * (separatedLaxW U lam1 n - (ω : ℂ)))
       (I * (lam1 * U n - lam1⁻¹ * U (n - 1)))
       (I * (-lam1 * starRingEnd ℂ (U (n - 1)) + lam1⁻¹ * starRingEnd ℂ (U n)))
       (I * ((ω : ℂ) - separatedLaxW U lam1 n))

private def HasMatDerivAt (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (A' : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Prop :=
  ∀ i j : Fin 2, HasDerivAt (fun s ↦ A s i j) (A' i j) t

private theorem HasMatDerivAt.mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) (hB : HasMatDerivAt B B' t) :
    HasMatDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  intro i j
  have hfun : (fun s ↦ (A s * B s) i j) =
      fun s ↦ A s i 0 * B s 0 j + A s i 1 * B s 1 j :=
    funext fun s ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  refine (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem frameBInv_mul_frameB {p q : ℂ} (hnt : p ≠ 0 ∨ q ≠ 0) :
    frameBInv p q * frameB p q = 1 := by
  have hD : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := ofReal_normSq_add_ne_zero hnt
  have hP : p * starRingEnd ℂ p = (normSq p : ℂ) := mul_conj p
  have hQ : q * starRingEnd ℂ q = (normSq q : ℂ) := mul_conj q
  ext i j
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [frameBInv, frameB, mat2_mul, mat2_apply_zero_zero, mat2_apply_zero_one,
      mat2_apply_one_zero, mat2_apply_one_one, Matrix.one_apply_eq]
  · field_simp [hD]; linear_combination hP + hQ
  · rw [Matrix.one_apply_ne (by decide)]; field_simp [hD]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · field_simp [hD]; linear_combination hP + hQ

private theorem frameB_mul_frameBInv {p q : ℂ} (hnt : p ≠ 0 ∨ q ≠ 0) :
    frameB p q * frameBInv p q = 1 := by
  have hD : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := ofReal_normSq_add_ne_zero hnt
  have hP : p * starRingEnd ℂ p = (normSq p : ℂ) := mul_conj p
  have hQ : q * starRingEnd ℂ q = (normSq q : ℂ) := mul_conj q
  ext i j
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [frameBInv, frameB, mat2_mul, mat2_apply_zero_zero, mat2_apply_zero_one,
      mat2_apply_one_zero, mat2_apply_one_one, Matrix.one_apply_eq]
  · field_simp [hD]; linear_combination hP + hQ
  · rw [Matrix.one_apply_ne (by decide)]; field_simp [hD]; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp [hD]; ring
  · field_simp [hD]; linear_combination hP + hQ

private theorem frameB_mulVec_ansatz (P Q θ : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    Matrix.mulVec (frameB (P t n) (Q t n)) ![θ t n, 1] =
      ![secondLaxAnsatzP P Q θ t n, secondLaxAnsatzQ P Q θ t n] := by
  ext i
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · simp [frameB, mat2_mulVec, secondLaxAnsatzP_apply, sub_eq_add_neg, neg_div]
  · simp [frameB, mat2_mulVec, secondLaxAnsatzQ_apply]

private theorem frameBInv_mul_laxSpace_mul_frameB
    {u lam1 p q p' q' : ℂ} (hlam1 : lam1 ≠ 0) (hnt : p ≠ 0 ∨ q ≠ 0) (hnt' : p' ≠ 0 ∨ q' ≠ 0)
    (hp' : p' = ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹ * (lam1 * p + u * q))
    (hq' : q' = ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹ * (-starRingEnd ℂ u * p + lam1⁻¹ * q)) :
    frameBInv p' q' * laxSpaceMatrix u lam1 * frameB p q =
      mat2 1 (thetaSpatialStep u lam1 p q) 0 1 := by
  set s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
  have hs_conj : starRingEnd ℂ s = s := by simp only [s, map_inv₀, conj_ofReal]
  have hs_sq : s ^ 2 * (1 + (normSq u : ℂ)) = 1 := inv_sqrt_sq u
  have hD : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := ofReal_normSq_add_ne_zero hnt
  have hD' : (normSq p' : ℂ) + (normSq q' : ℂ) ≠ 0 := ofReal_normSq_add_ne_zero hnt'
  have hDelta_eq : thetaDelta u lam1 p q =
      (normSq lam1 : ℂ) * (1 + (normSq u : ℂ)) * ((normSq p' : ℂ) + (normSq q' : ℂ)) :=
    thetaDelta_eq_normSq_step hlam1 hp' hq'
  have hDelta_ne : thetaDelta u lam1 p q ≠ 0 := thetaDelta_ne_zero hlam1 hnt
  have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero _).2 hlam1
  have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ (mul_conj z).symm
  have h1u : (1 + (normSq u : ℂ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + normSq u := by positivity [normSq_nonneg u]
    exact_mod_cast hpos.ne'
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hs_sq
    exact zero_ne_one hs_sq
  have hs2_eq : s ^ 2 = (1 + (normSq u : ℂ))⁻¹ := by
    apply mul_right_cancel₀ h1u
    rw [hs_sq, inv_mul_cancel₀ h1u]
  ext i j
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [frameBInv, frameB, laxSpaceMatrix_def, mat2_mul, mat2_apply_zero_zero,
      mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
  · change (starRingEnd ℂ p' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * lam1) +
        starRingEnd ℂ q' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (-s * starRingEnd ℂ u)) * p +
      (starRingEnd ℂ p' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * u) +
        starRingEnd ℂ q' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * lam1⁻¹)) * q = 1
    have hnum : starRingEnd ℂ p' * (s * (lam1 * p + u * q)) +
        starRingEnd ℂ q' * (s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)) =
        (normSq p' : ℂ) + (normSq q' : ℂ) := by
      rw [← hp', ← hq', mul_comm (starRingEnd ℂ p'), mul_comm (starRingEnd ℂ q'),
        mul_conj, mul_conj]
    field_simp [hD', hlam1] at hnum ⊢
    linear_combination hnum
  · change (starRingEnd ℂ p' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * lam1) +
        starRingEnd ℂ q' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (-s * starRingEnd ℂ u)) *
        (-starRingEnd ℂ q / ((normSq p : ℂ) + (normSq q : ℂ))) +
      (starRingEnd ℂ p' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * u) +
        starRingEnd ℂ q' / ((normSq p' : ℂ) + (normSq q' : ℂ)) * (s * lam1⁻¹)) *
        (starRingEnd ℂ p / ((normSq p : ℂ) + (normSq q : ℂ))) = thetaSpatialStep u lam1 p q
    rw [thetaSpatialStep_def, hDelta_eq]
    have hlm_ne : (normSq lam1 : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hlam1).ne'
    have hcp' : starRingEnd ℂ p' =
        s * (starRingEnd ℂ lam1 * starRingEnd ℂ p + starRingEnd ℂ u * starRingEnd ℂ q) := by
      rw [hp']
      simp only [map_mul, map_add, hs_conj]
    have hcq' : starRingEnd ℂ q' =
        s * (-u * starRingEnd ℂ p + (starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ q) := by
      rw [hq']
      simp only [map_mul, map_add, map_neg, map_inv₀, starRingEnd_self_apply, hs_conj]
    rw [hcp', hcq', hns lam1]
    field_simp [hD, hD', h1u, hlam1, hcl]
    ring_nf
    rw [hs2_eq]
    field_simp [h1u]
    ring
  · change (-q' * (s * lam1) + p' * (-s * starRingEnd ℂ u)) * p +
      (-q' * (s * u) + p' * (s * lam1⁻¹)) * q = 0
    have h0 : -q' * (s * (lam1 * p + u * q)) + p' * (s * (-starRingEnd ℂ u * p + lam1⁻¹ * q)) =
        0 := by
      rw [← hp', ← hq']
      ring
    linear_combination h0
  · change (-q' * (s * lam1) + p' * (-s * starRingEnd ℂ u)) *
        (-starRingEnd ℂ q / ((normSq p : ℂ) + (normSq q : ℂ))) +
      (-q' * (s * u) + p' * (s * lam1⁻¹)) *
        (starRingEnd ℂ p / ((normSq p : ℂ) + (normSq q : ℂ))) = 1
    rw [hp', hq']
    ring_nf
    rw [hs2_eq]
    field_simp [hD, h1u, hlam1]
    rw [← mul_conj u, ← mul_conj p, ← mul_conj q]
    ring

private theorem hasMatDerivAt_frameB_of_separated
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℝ → ℤ → ℂ}
    (hlam1 : lam1 ≠ 0) (hPQ : IsSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ t n, P t n ≠ 0 ∨ Q t n ≠ 0) (n : ℤ) (t : ℝ) :
    HasMatDerivAt (fun s ↦ frameB (P s n) (Q s n))
      (sepTimeMat U ω lam1 n * frameB (P t n) (Q t n) -
        frameB (P t n) (Q t n) *
          mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0) t := by
  obtain ⟨hdP, hdQ⟩ := ((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).2 n t
  set p := P t n
  set q := Q t n
  set V := sepTimeMat U ω lam1 n
  set D : ℂ := (normSq p : ℂ) + (normSq q : ℂ)
  have hD : D ≠ 0 := ofReal_normSq_add_ne_zero (hnt t n)
  have hdD : HasDerivAt (fun s ↦ (normSq (P s n) : ℂ) + (normSq (Q s n) : ℂ))
      ((V 0 0 * p + V 0 1 * q) * starRingEnd ℂ p +
        p * starRingEnd ℂ (V 0 0 * p + V 0 1 * q) +
        ((V 1 0 * p + V 1 1 * q) * starRingEnd ℂ q +
          q * starRingEnd ℂ (V 1 0 * p + V 1 1 * q))) t := by
    have hfun : (fun s ↦ (normSq (P s n) : ℂ) + (normSq (Q s n) : ℂ)) =
        fun s ↦ P s n * starRingEnd ℂ (P s n) + Q s n * starRingEnd ℂ (Q s n) :=
      funext fun s ↦ by rw [mul_conj, mul_conj]
    rw [hfun]
    have hdP' : HasDerivAt (fun s ↦ P s n) (V 0 0 * p + V 0 1 * q) t :=
      hdP.congr_deriv (by simp [V, sepTimeMat]; ring)
    have hdQ' : HasDerivAt (fun s ↦ Q s n) (V 1 0 * p + V 1 1 * q) t :=
      hdQ.congr_deriv (by simp [V, sepTimeMat]; ring)
    exact (hdP'.mul hdP'.star).add (hdQ'.mul hdQ'.star)
  set D' := (V 0 0 * p + V 0 1 * q) * starRingEnd ℂ p +
      p * starRingEnd ℂ (V 0 0 * p + V 0 1 * q) +
      ((V 1 0 * p + V 1 1 * q) * starRingEnd ℂ q +
        q * starRingEnd ℂ (V 1 0 * p + V 1 1 * q))
  have hdP' : HasDerivAt (fun s ↦ P s n) (V 0 0 * p + V 0 1 * q) t :=
    hdP.congr_deriv (by simp [V, sepTimeMat]; ring)
  have hdQ' : HasDerivAt (fun s ↦ Q s n) (V 1 0 * p + V 1 1 * q) t :=
    hdQ.congr_deriv (by simp [V, sepTimeMat]; ring)
  set B' := mat2 (V 0 0 * p + V 0 1 * q)
      ((-starRingEnd ℂ (V 1 0 * p + V 1 1 * q) * D - (-starRingEnd ℂ q) * D') / D ^ 2)
      (V 1 0 * p + V 1 1 * q)
      ((starRingEnd ℂ (V 0 0 * p + V 0 1 * q) * D - starRingEnd ℂ p * D') / D ^ 2)
  have hB' : HasMatDerivAt (fun s ↦ frameB (P s n) (Q s n)) B' t := by
    intro i j
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [frameB, B', mat2_apply_zero_zero, mat2_apply_zero_one,
        mat2_apply_one_zero, mat2_apply_one_one]
    · exact hdP'
    · exact hdQ'.star.neg.div hdD hD
    · exact hdQ'
    · exact hdP'.star.div hdD hD
  have hN : frameBInv p q * (V * frameB p q - B') =
      mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 p q) 0 0 := by
    have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero _).2 hlam1
    have hlm_ne : (normSq lam1 : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hlam1).ne'
    have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ (mul_conj z).symm
    have hV11 : V 1 1 = -V 0 0 := by simp [V, sepTimeMat]; ring
    have hD_def : (normSq p : ℂ) + (normSq q : ℂ) = D := rfl
    ext i j
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · simp only [frameBInv, frameB, B', Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, hD_def]
      ring
    · simp only [frameBInv, frameB, B', Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_one, hD_def]
      have hsimp : starRingEnd ℂ p / D *
            (V 0 0 * (-starRingEnd ℂ q / D) + V 0 1 * (starRingEnd ℂ p / D) -
              (-starRingEnd ℂ (V 1 0 * p + V 1 1 * q) * D - -starRingEnd ℂ q * D') / D ^ 2) +
          starRingEnd ℂ q / D *
            (V 1 0 * (-starRingEnd ℂ q / D) + V 1 1 * (starRingEnd ℂ p / D) -
              (starRingEnd ℂ (V 0 0 * p + V 0 1 * q) * D - starRingEnd ℂ p * D') / D ^ 2) =
          ((V 0 1 + starRingEnd ℂ (V 1 0)) * starRingEnd ℂ p ^ 2 -
            (V 1 0 + starRingEnd ℂ (V 0 1)) * starRingEnd ℂ q ^ 2 -
            2 * (V 0 0 + starRingEnd ℂ (V 0 0)) * starRingEnd ℂ p * starRingEnd ℂ q) / D ^ 2 := by
        rw [hV11]
        simp only [map_add, map_mul, map_neg]
        field_simp [hD]
        ring
      rw [hsimp, thetaTimeDeriv_def, thetaSigma_def]
      change _ = (I * ((normSq lam1 : ℂ) - 1) * _) / ((normSq lam1 : ℂ) * D ^ 2)
      simp only [V, sepTimeMat, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
        separatedLaxW_def, map_mul, map_add, map_sub, map_neg, map_inv₀, map_div₀, map_one,
        map_ofNat, map_pow, conj_I, conj_ofReal, starRingEnd_self_apply]
      rw [hns lam1]
      field_simp [hD, hlam1, hcl]
      ring
    · simp only [frameBInv, frameB, B', Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        mat2_apply_zero_zero, mat2_apply_one_zero, mat2_apply_one_one, hD_def]
      ring
    · simp only [frameBInv, frameB, B', Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one, hD_def]
      rw [hV11]
      dsimp only [D', D]
      rw [hV11]
      simp only [map_add, map_mul, map_neg]
      field_simp [hD]
      rw [← mul_conj p, ← mul_conj q]
      ring
  have hB'_eq : B' = V * frameB p q -
      frameB p q * mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 p q) 0 0 := by
    have hm := congrArg (frameB p q * ·) hN
    rw [← Matrix.mul_assoc, frameB_mul_frameBInv (hnt t n), Matrix.one_mul] at hm
    rw [← hm]
    simp only [sub_sub_cancel]
  rw [← hB'_eq]
  exact hB'

private theorem hasMatDerivAt_frameBInv_of_separated
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℝ → ℤ → ℂ}
    (hlam1 : lam1 ≠ 0) (hPQ : IsSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ t n, P t n ≠ 0 ∨ Q t n ≠ 0) (n : ℤ) (t : ℝ) :
    HasMatDerivAt (fun s ↦ frameBInv (P s n) (Q s n))
      (mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0 *
          frameBInv (P t n) (Q t n) -
        frameBInv (P t n) (Q t n) * sepTimeMat U ω lam1 n) t := by
  obtain ⟨hdP, hdQ⟩ := ((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).2 n t
  have hD : (normSq (P t n) : ℂ) + (normSq (Q t n) : ℂ) ≠ 0 :=
    ofReal_normSq_add_ne_zero (hnt t n)
  have hdD : DifferentiableAt ℝ (fun s ↦ (normSq (P s n) : ℂ) + (normSq (Q s n) : ℂ)) t :=
    (hasDerivAt_normSq_add hPQ n t).differentiableAt
  have hdiff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun s ↦ frameBInv (P s n) (Q s n) i j) t := by
    intro i j
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [frameBInv, mat2_apply_zero_zero, mat2_apply_zero_one,
        mat2_apply_one_zero, mat2_apply_one_one]
    · exact hdP.star.differentiableAt.div hdD hD
    · exact hdQ.star.differentiableAt.div hdD hD
    · exact hdQ.differentiableAt.neg
    · exact hdP.differentiableAt
  let Bi' : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ deriv (fun s ↦ frameBInv (P s n) (Q s n) i j) t
  have hBi' : HasMatDerivAt (fun s ↦ frameBInv (P s n) (Q s n)) Bi' t :=
    fun i j ↦ (hdiff i j).hasDerivAt
  have hB' := hasMatDerivAt_frameB_of_separated hlam1 hPQ hnt n t
  have hprod := hBi'.mul hB'
  have hconst : (fun s ↦ frameBInv (P s n) (Q s n) * frameB (P s n) (Q s n)) = fun _ ↦ 1 :=
    funext fun s ↦ frameBInv_mul_frameB (hnt s n)
  have hzero : Bi' * frameB (P t n) (Q t n) + frameBInv (P t n) (Q t n) *
      (sepTimeMat U ω lam1 n * frameB (P t n) (Q t n) -
        frameB (P t n) (Q t n) *
          mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0) = 0 := by
    ext i j
    have h1 := hprod i j
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
  have hBi'_eq : Bi' =
      mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0 *
          frameBInv (P t n) (Q t n) -
        frameBInv (P t n) (Q t n) * sepTimeMat U ω lam1 n := by
    have hm := congrArg (· * frameBInv (P t n) (Q t n)) hzero
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      frameB_mul_frameBInv (hnt t n), Matrix.mul_one, Matrix.zero_mul] at hm
    rw [← Matrix.mul_assoc (frameBInv (P t n) (Q t n)) (frameB (P t n) (Q t n)),
      frameBInv_mul_frameB (hnt t n), Matrix.one_mul] at hm
    exact eq_of_sub_eq_zero (by rw [← hm]; abel)
  rw [← hBi'_eq]
  exact hBi'

/-- For any nontrivial separated Lax solution $(P, Q)$ with $\lambda_1 \neq 0$ (without requiring
spectral-curve relations), the second-solution ansatz $(\hat{P}, \hat{Q})$ solves the separated Lax
system if and only if $\theta$ solves the spatial difference equation (`thetaSpatialStep`) and
temporal ODE (`thetaTimeDeriv`). -/
theorem isSeparatedLaxSolution_secondLaxAnsatz_iff
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q θ : ℝ → ℤ → ℂ}
    (hlam1 : lam1 ≠ 0) (hPQ : IsSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ t n, P t n ≠ 0 ∨ Q t n ≠ 0) :
    IsSeparatedLaxSolution U ω lam1 (secondLaxAnsatzP P Q θ) (secondLaxAnsatzQ P Q θ) ↔
      (∀ (n : ℤ) (t : ℝ),
        θ t (n + 1) - θ t n = thetaSpatialStep (U n) lam1 (P t n) (Q t n)) ∧
      (∀ (n : ℤ) (t : ℝ),
        HasDerivAt (fun s ↦ θ s n)
          (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) t) := by
  have hsp_PQ := ((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).1
  constructor
  · intro hhat
    obtain ⟨hsp_hat, htm_hat⟩ := (isSeparatedLaxSolution_iff U ω lam1 _ _).1 hhat
    refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
    · obtain ⟨hp', hq'⟩ := hsp_PQ n t
      have hM := frameBInv_mul_laxSpace_mul_frameB hlam1 (hnt t n) (hnt t (n + 1)) hp' hq'
      have hvec : Matrix.mulVec (frameB (P t (n + 1)) (Q t (n + 1))) ![θ t (n + 1), 1] =
          Matrix.mulVec (laxSpaceMatrix (U n) lam1 * frameB (P t n) (Q t n)) ![θ t n, 1] := by
        rw [← Matrix.mulVec_mulVec, frameB_mulVec_ansatz, frameB_mulVec_ansatz]
        ext i
        obtain ⟨hPhat, hQhat⟩ := hsp_hat n t
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, laxSpaceMatrix_mulVec]
          rw [hPhat]
          ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            laxSpaceMatrix_mulVec]
          rw [hQhat]
          ring
      have hmul := congrArg (Matrix.mulVec (frameBInv (P t (n + 1)) (Q t (n + 1)))) hvec
      rw [Matrix.mulVec_mulVec, frameBInv_mul_frameB (hnt t (n + 1)), Matrix.one_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hM, mat2_mulVec] at hmul
      have h0 := congrFun hmul 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one] at h0
      linear_combination h0
    · obtain ⟨hdPhat, hdQhat⟩ := htm_hat n t
      have hBi' := hasMatDerivAt_frameBInv_of_separated hlam1 hPQ hnt n t
      have hθ_eq : (fun s ↦ θ s n) = fun s ↦
          frameBInv (P s n) (Q s n) 0 0 * secondLaxAnsatzP P Q θ s n +
          frameBInv (P s n) (Q s n) 0 1 * secondLaxAnsatzQ P Q θ s n := by
        ext s
        have hv : Matrix.mulVec (frameBInv (P s n) (Q s n))
            ![secondLaxAnsatzP P Q θ s n, secondLaxAnsatzQ P Q θ s n] = ![θ s n, 1] := by
          rw [← frameB_mulVec_ansatz, Matrix.mulVec_mulVec,
            frameBInv_mul_frameB (hnt s n), Matrix.one_mulVec]
        have h0 := congrFun hv 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
      rw [hθ_eq]
      have hd := ((hBi' 0 0).mul hdPhat).add ((hBi' 0 1).mul hdQhat)
      refine hd.congr_deriv ?_
      set V := sepTimeMat U ω lam1 n
      set N := mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0
      set B := frameB (P t n) (Q t n)
      set Bi := frameBInv (P t n) (Q t n)
      have hv_hat : ![secondLaxAnsatzP P Q θ t n, secondLaxAnsatzQ P Q θ t n] =
          Matrix.mulVec B ![θ t n, 1] := (frameB_mulVec_ansatz P Q θ t n).symm
      have hcomp : Matrix.mulVec ((N * Bi - Bi * V) + Bi * V)
          ![secondLaxAnsatzP P Q θ t n, secondLaxAnsatzQ P Q θ t n] 0 =
          thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n) := by
        rw [sub_add_cancel, hv_hat, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          frameBInv_mul_frameB (hnt t n), Matrix.mul_one]
        simp [N, mat2_mulVec]
      rw [← hcomp]
      simp only [V, N, Bi, sepTimeMat, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_apply_zero_zero, mat2_apply_zero_one,
        mat2_apply_one_zero, mat2_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · rintro ⟨hsp_θ, htm_θ⟩
    rw [isSeparatedLaxSolution_iff]
    refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
    · obtain ⟨hp', hq'⟩ := hsp_PQ n t
      have hM := frameBInv_mul_laxSpace_mul_frameB hlam1 (hnt t n) (hnt t (n + 1)) hp' hq'
      have hstep : Matrix.mulVec (mat2 1 (thetaSpatialStep (U n) lam1 (P t n) (Q t n)) 0 1)
          ![θ t n, 1] = ![θ t (n + 1), 1] := by
        ext i
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · simp only [mat2_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
          linear_combination -(hsp_θ n t)
        · simp [mat2_mulVec]
      have hv : ![secondLaxAnsatzP P Q θ t (n + 1), secondLaxAnsatzQ P Q θ t (n + 1)] =
          Matrix.mulVec (laxSpaceMatrix (U n) lam1)
            ![secondLaxAnsatzP P Q θ t n, secondLaxAnsatzQ P Q θ t n] := by
        rw [← frameB_mulVec_ansatz, ← frameB_mulVec_ansatz, ← hstep, ← hM,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          frameB_mul_frameBInv (hnt t (n + 1)), Matrix.one_mul]
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp only [laxSpaceMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨by rw [h0]; ring, by rw [h1]; ring⟩
    · have hB' := hasMatDerivAt_frameB_of_separated hlam1 hPQ hnt n t
      have hdθ := htm_θ n t
      have hP_eq : (fun s ↦ secondLaxAnsatzP P Q θ s n) =
          fun s ↦ frameB (P s n) (Q s n) 0 0 * θ s n + frameB (P s n) (Q s n) 0 1 := by
        ext s; simp [frameB, secondLaxAnsatzP_apply, sub_eq_add_neg, neg_div]
      have hQ_eq : (fun s ↦ secondLaxAnsatzQ P Q θ s n) =
          fun s ↦ frameB (P s n) (Q s n) 1 0 * θ s n + frameB (P s n) (Q s n) 1 1 := by
        ext s; simp [frameB, secondLaxAnsatzQ_apply]
      rw [hP_eq, hQ_eq]
      refine ⟨(((hB' 0 0).mul hdθ).add (hB' 0 1)).congr_deriv ?_,
        (((hB' 1 0).mul hdθ).add (hB' 1 1)).congr_deriv ?_⟩ <;>
      · simp only [sepTimeMat, frameB, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
          mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one,
          secondLaxAnsatzP_apply, secondLaxAnsatzQ_apply]
        ring

/-! ### Compatibility and global existence of $\theta_n(t)$ -/

private theorem sepTimeMat_laxSpace_comm {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ}
    (hU : IsStandingWaveProfile U ω) (hlam1 : lam1 ≠ 0) (n : ℤ) :
    sepTimeMat U ω lam1 (n + 1) * laxSpaceMatrix (U n) lam1 =
      laxSpaceMatrix (U n) lam1 * sepTimeMat U ω lam1 n := by
  have h1 : (1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1)) = 2 * (ω : ℂ) * U n := hU n
  have h2 : (1 + (normSq (U n) : ℂ)) *
      (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) =
      2 * (ω : ℂ) * starRingEnd ℂ (U n) := by
    simpa [map_mul, map_add, map_one, conj_ofReal, conj_ofNat] using congrArg (starRingEnd ℂ) h1
  have hpos : (1 + (normSq (U n) : ℂ)) ≠ 0 := by
    have hr : (0 : ℝ) < 1 + normSq (U n) := by positivity [normSq_nonneg (U n)]
    exact_mod_cast hr.ne'
  have hreal : (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) * U n =
      (U (n + 1) + U (n - 1)) * starRingEnd ℂ (U n) := by
    have hdiff : (1 + (normSq (U n) : ℂ)) *
        ((starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) * U n -
          (U (n + 1) + U (n - 1)) * starRingEnd ℂ (U n)) = 0 := by
      linear_combination U n * h2 - starRingEnd ℂ (U n) * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hpos)
  have hns : (normSq (U n) : ℂ) = U n * starRingEnd ℂ (U n) := (mul_conj (U n)).symm
  rw [hns] at h1 h2
  have hli : lam1 * lam1⁻¹ = 1 := mul_inv_cancel₀ hlam1
  set s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
  ext i j
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [sepTimeMat, laxSpaceMatrix_def, separatedLaxW_def, add_sub_cancel_right,
      mat2_mul, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
      mat2_apply_one_one]
  · linear_combination (1 / 2 : ℂ) * I * s * lam1 * hreal
  · linear_combination I * s * h1 + (1 / 2 : ℂ) * I * s * U n * hreal +
      I * s * (U (n + 1) + U (n - 1)) * hli
  · linear_combination I * s * h2 - (1 / 2 : ℂ) * I * s * starRingEnd ℂ (U n) * hreal +
      I * s * (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) * hli
  · linear_combination (1 / 2 : ℂ) * I * s * lam1⁻¹ * hreal

/-- Compatibility identity $\frac{d}{dt}(\theta_{n+1} - \theta_n) = \dot{\theta}_{n+1} -
\dot{\theta}_n$ for any standing-wave profile $U$ and nontrivial separated Lax solution $(P, Q)$. -/
theorem hasDerivAt_thetaSpatialStep
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℝ → ℤ → ℂ}
    (hU : IsStandingWaveProfile U ω) (hlam1 : lam1 ≠ 0)
    (hPQ : IsSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ t n, P t n ≠ 0 ∨ Q t n ≠ 0) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ thetaSpatialStep (U n) lam1 (P s n) (Q s n))
      (thetaTimeDeriv (U (n + 1)) (U n) lam1 (P t (n + 1)) (Q t (n + 1)) -
        thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) t := by
  have hsp := ((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).1
  set Un := laxSpaceMatrix (U n) lam1
  set Vn := sepTimeMat U ω lam1 n
  set Vnp1 := sepTimeMat U ω lam1 (n + 1)
  set Nn := mat2 0 (thetaTimeDeriv (U n) (U (n - 1)) lam1 (P t n) (Q t n)) 0 0
  set Nnp1 := mat2 0 (thetaTimeDeriv (U (n + 1)) (U n) lam1 (P t (n + 1)) (Q t (n + 1))) 0 0
  have hBi' := hasMatDerivAt_frameBInv_of_separated hlam1 hPQ hnt (n + 1) t
  have hsub : (n + 1 - 1 : ℤ) = n := by omega
  rw [hsub] at hBi'
  have hB' := hasMatDerivAt_frameB_of_separated hlam1 hPQ hnt n t
  have hconst : HasMatDerivAt (fun _ : ℝ ↦ Un) 0 t := fun i j ↦ hasDerivAt_const t (Un i j)
  have hM' := (hBi'.mul hconst).mul hB'
  have hM_eq : ∀ s : ℝ, frameBInv (P s (n + 1)) (Q s (n + 1)) * Un * frameB (P s n) (Q s n) =
      mat2 1 (thetaSpatialStep (U n) lam1 (P s n) (Q s n)) 0 1 := fun s ↦
    frameBInv_mul_laxSpace_mul_frameB hlam1 (hnt s n) (hnt s (n + 1))
      (hsp n s).1 (hsp n s).2
  have h01 : HasDerivAt (fun s ↦ thetaSpatialStep (U n) lam1 (P s n) (Q s n))
      ((((Nnp1 * frameBInv (P t (n + 1)) (Q t (n + 1)) -
          frameBInv (P t (n + 1)) (Q t (n + 1)) * Vnp1) * Un +
          frameBInv (P t (n + 1)) (Q t (n + 1)) * (0 : Matrix (Fin 2) (Fin 2) ℂ)) *
          frameB (P t n) (Q t n) +
        frameBInv (P t (n + 1)) (Q t (n + 1)) * Un *
          (Vn * frameB (P t n) (Q t n) - frameB (P t n) (Q t n) * Nn)) 0 1) t := by
    have h := hM' 0 1
    simpa only [hM_eq, mat2_apply_zero_one] using h
  refine h01.congr_deriv ?_
  have hcomm : Vnp1 * Un = Un * Vn := sepTimeMat_laxSpace_comm hU hlam1 n
  have halg : ((Nnp1 * frameBInv (P t (n + 1)) (Q t (n + 1)) -
        frameBInv (P t (n + 1)) (Q t (n + 1)) * Vnp1) * Un +
        frameBInv (P t (n + 1)) (Q t (n + 1)) * (0 : Matrix (Fin 2) (Fin 2) ℂ)) *
        frameB (P t n) (Q t n) +
      frameBInv (P t (n + 1)) (Q t (n + 1)) * Un *
        (Vn * frameB (P t n) (Q t n) - frameB (P t n) (Q t n) * Nn) =
      Nnp1 * mat2 1 (thetaSpatialStep (U n) lam1 (P t n) (Q t n)) 0 1 -
        mat2 1 (thetaSpatialStep (U n) lam1 (P t n) (Q t n)) 0 1 * Nn := by
    set Bi := frameBInv (P t (n + 1)) (Q t (n + 1))
    set B := frameB (P t n) (Q t n)
    have hM0 : Bi * Un * B = mat2 1 (thetaSpatialStep (U n) lam1 (P t n) (Q t n)) 0 1 := hM_eq t
    have ht1 : Nnp1 * Bi * Un * B = Nnp1 * (Bi * Un * B) := by simp only [Matrix.mul_assoc]
    have ht2 : Bi * Vnp1 * Un * B = Bi * Un * (Vn * B) := by
      calc Bi * Vnp1 * Un * B = Bi * (Vnp1 * Un) * B := by simp only [Matrix.mul_assoc]
        _ = Bi * (Un * Vn) * B := by rw [hcomm]
        _ = Bi * Un * (Vn * B) := by simp only [Matrix.mul_assoc]
    have ht3 : Bi * Un * (B * Nn) = (Bi * Un * B) * Nn := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
      ht1, ht2, ht3, hM0]
    abel
  rw [halg]
  simp only [Nnp1, Nn, mat2_mul, mat2_sub, mat2_apply_zero_one]
  ring

private noncomputable def extendByStep (base : ℝ → ℂ) (step : ℝ → ℤ → ℂ) (t : ℝ) : ℤ → ℂ
  | Int.ofNat k => base t + ∑ j ∈ Finset.range k, step t (j : ℤ)
  | Int.negSucc k => base t - ∑ j ∈ Finset.range (k + 1), step t (-(j + 1 : ℤ))

private theorem extendByStep_zero (base : ℝ → ℂ) (step : ℝ → ℤ → ℂ) (t : ℝ) :
    extendByStep base step t 0 = base t := by
  simp [extendByStep]

private theorem extendByStep_step (base : ℝ → ℂ) (step : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    extendByStep base step t (n + 1) - extendByStep base step t n = step t n := by
  cases n with
  | ofNat k =>
    change (base t + ∑ j ∈ Finset.range (k + 1), step t (j : ℤ)) -
      (base t + ∑ j ∈ Finset.range k, step t (j : ℤ)) = step t (k : ℤ)
    rw [Finset.sum_range_succ]
    ring
  | negSucc k =>
    cases k with
    | zero =>
      rw [show (Int.negSucc 0 : ℤ) + 1 = 0 by omega, extendByStep_zero]
      change base t - (base t - ∑ j ∈ Finset.range 1, step t (-(j + 1 : ℤ))) = step t (-1)
      simp
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      change (base t - ∑ j ∈ Finset.range (m + 1), step t (-(j + 1 : ℤ))) -
        (base t - ∑ j ∈ Finset.range (m + 2), step t (-(j + 1 : ℤ))) =
        step t (Int.negSucc (m + 1))
      rw [Finset.sum_range_succ (n := m + 1)]
      have hidx : -(((m + 1 : ℕ) : ℤ) + 1) = Int.negSucc (m + 1) := by omega
      rw [hidx]
      ring

/-- Global existence of $\theta_n(t)$ with prescribed initial value $\theta_0(0) = \theta_0$,
producing a linearly independent second solution of the separated Lax system on $\mathbb{R} \times
\mathbb{Z}$. -/
theorem exists_theta_secondLaxAnsatz
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℝ → ℤ → ℂ}
    (hU : IsStandingWaveProfile U ω) (hlam1 : lam1 ≠ 0)
    (hPQ : IsSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ t n, P t n ≠ 0 ∨ Q t n ≠ 0) (θ₀ : ℂ) :
    ∃ θ : ℝ → ℤ → ℂ, θ 0 0 = θ₀ ∧
      IsSeparatedLaxSolution U ω lam1 (secondLaxAnsatzP P Q θ) (secondLaxAnsatzQ P Q θ) := by
  let g : ℝ → ℂ := fun s ↦ thetaTimeDeriv (U 0) (U (-1)) lam1 (P s 0) (Q s 0)
  have hP0_cont : Continuous (fun s ↦ P s 0) :=
    continuous_iff_continuousAt.2 fun s ↦
      (((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).2 0 s).1.continuousAt
  have hQ0_cont : Continuous (fun s ↦ Q s 0) :=
    continuous_iff_continuousAt.2 fun s ↦
      (((isSeparatedLaxSolution_iff U ω lam1 P Q).1 hPQ).2 0 s).2.continuousAt
  have hg_cont : Continuous g := by
    have hD_cont : Continuous (fun s ↦ (normSq (P s 0) : ℂ) + (normSq (Q s 0) : ℂ)) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hP0_cont)).add
        (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hQ0_cont))
    have hP0_bar : Continuous (fun s ↦ starRingEnd ℂ (P s 0)) :=
      Complex.continuous_conj.comp hP0_cont
    have hQ0_bar : Continuous (fun s ↦ starRingEnd ℂ (Q s 0)) :=
      Complex.continuous_conj.comp hQ0_cont
    have hsig_cont : Continuous (fun s ↦ thetaSigma (U 0) (U (-1)) lam1 (P s 0) (Q s 0)) := by
      simp only [thetaSigma_def]
      fun_prop
    have hnum_cont : Continuous (fun s ↦
        I * ((normSq lam1 : ℂ) - 1) * thetaSigma (U 0) (U (-1)) lam1 (P s 0) (Q s 0)) :=
      continuous_const.mul hsig_cont
    have hden_cont : Continuous (fun s ↦
        (normSq lam1 : ℂ) * ((normSq (P s 0) : ℂ) + (normSq (Q s 0) : ℂ)) ^ 2) :=
      continuous_const.mul (hD_cont.pow 2)
    have hden_ne : ∀ s : ℝ,
        (normSq lam1 : ℂ) * ((normSq (P s 0) : ℂ) + (normSq (Q s 0) : ℂ)) ^ 2 ≠ 0 := by
      intro s
      have h1 : (normSq lam1 : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hlam1).ne'
      exact mul_ne_zero h1 (pow_ne_zero 2 (ofReal_normSq_add_ne_zero (hnt s 0)))
    have hg_eq : g = fun s ↦
        (I * ((normSq lam1 : ℂ) - 1) * thetaSigma (U 0) (U (-1)) lam1 (P s 0) (Q s 0)) /
          ((normSq lam1 : ℂ) * ((normSq (P s 0) : ℂ) + (normSq (Q s 0) : ℂ)) ^ 2) :=
      funext fun s ↦ thetaTimeDeriv_def _ _ _ _ _
    rw [hg_eq]
    exact hnum_cont.div hden_cont hden_ne
  let base : ℝ → ℂ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, g s
  let step : ℝ → ℤ → ℂ := fun t n ↦ thetaSpatialStep (U n) lam1 (P t n) (Q t n)
  let θ : ℝ → ℤ → ℂ := extendByStep base step
  refine ⟨θ, ?_, (isSeparatedLaxSolution_secondLaxAnsatz_iff hlam1 hPQ hnt).2 ⟨?_, ?_⟩⟩
  · simp [θ, extendByStep_zero, base]
  · intro n t
    exact extendByStep_step base step t n
  · intro n t
    have hbase : HasDerivAt base (g t) t := by
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
      exact hint.const_add θ₀
    induction n using Int.induction_on with
    | zero =>
      simpa only [θ, extendByStep_zero, zero_sub] using hbase
    | succ k ih =>
      have hfun : (fun s ↦ θ s ((k : ℤ) + 1)) = fun s ↦ θ s (k : ℤ) + step s (k : ℤ) :=
        funext fun s ↦ eq_add_of_sub_eq' (extendByStep_step base step s (k : ℤ))
      rw [hfun]
      rw [add_sub_cancel_right]
      have hstep := hasDerivAt_thetaSpatialStep hU hlam1 hPQ hnt (k : ℤ) t
      exact (ih.add hstep).congr_deriv (by ring)
    | pred k ih =>
      have hfun : (fun s ↦ θ s (-(k : ℤ) - 1)) =
          fun s ↦ θ s (-(k : ℤ)) - step s (-(k : ℤ) - 1) := by
        ext s
        have hs := extendByStep_step base step s (-(k : ℤ) - 1)
        rw [sub_add_cancel] at hs
        linear_combination -hs
      rw [hfun]
      have hstep := hasDerivAt_thetaSpatialStep hU hlam1 hPQ hnt (-(k : ℤ) - 1) t
      rw [sub_add_cancel] at hstep
      exact (ih.sub hstep).congr_deriv (by ring)

/-! ### Temporal unboundedness for $\theta_n(t) = \Theta_n + i t$ -/

private theorem tendsto_norm_affine_atTop {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖a * (I * (t : ℂ)) + b‖) atTop atTop := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hlin : Tendsto (fun t : ℝ ↦ ‖a‖ * t - ‖b‖) atTop atTop :=
    (tendsto_id.const_mul_atTop ha_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hnorm : ‖a * (I * (t : ℂ))‖ = ‖a‖ * t := by
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have htri := norm_add_le (a * (I * (t : ℂ)) + b) (-b)
  rw [add_neg_cancel_right, norm_neg, hnorm] at htri
  linarith

private theorem tendsto_norm_affine_atBot {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖a * (I * (t : ℂ)) + b‖) atBot atTop := by
  have h := (tendsto_norm_affine_atTop (a := -a) (b := b) (neg_ne_zero.2 ha)).comp
    tendsto_neg_atBot_atTop
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_def, ofReal_neg]
  congr 1
  ring

/-- When $\theta_n(t) = \Theta_n + i t$ and $(P_n, Q_n) \neq (0, 0)$, the norm of the second
solution grows without bound as $t \to +\infty$. -/
theorem tendsto_norm_secondLaxAnsatz_atTop {P Q Θ : ℤ → ℂ} {n : ℤ} (hnt : P n ≠ 0 ∨ Q n ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        max ‖secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (fun s m ↦ Θ m + I * (s : ℂ)) t n‖
            ‖secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (fun s m ↦ Θ m + I * (s : ℂ)) t n‖)
      atTop atTop := by
  rcases hnt with hP | hQ
  · refine tendsto_atTop_mono (fun t ↦ le_max_left _ _) ?_
    have h := tendsto_norm_affine_atTop (a := P n)
      (b := P n * Θ n - starRingEnd ℂ (Q n) / ((normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) hP
    refine h.congr fun t ↦ ?_
    simp only [secondLaxAnsatzP_apply]
    congr 1
    ring
  · refine tendsto_atTop_mono (fun t ↦ le_max_right _ _) ?_
    have h := tendsto_norm_affine_atTop (a := Q n)
      (b := Q n * Θ n + starRingEnd ℂ (P n) / ((normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) hQ
    refine h.congr fun t ↦ ?_
    simp only [secondLaxAnsatzQ_apply]
    congr 1
    ring

/-- When $\theta_n(t) = \Theta_n + i t$ and $(P_n, Q_n) \neq (0, 0)$, the norm of the second
solution grows without bound as $t \to -\infty$. -/
theorem tendsto_norm_secondLaxAnsatz_atBot {P Q Θ : ℤ → ℂ} {n : ℤ} (hnt : P n ≠ 0 ∨ Q n ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        max ‖secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (fun s m ↦ Θ m + I * (s : ℂ)) t n‖
            ‖secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (fun s m ↦ Θ m + I * (s : ℂ)) t n‖)
      atBot atTop := by
  rcases hnt with hP | hQ
  · refine tendsto_atTop_mono (fun t ↦ le_max_left _ _) ?_
    have h := tendsto_norm_affine_atBot (a := P n)
      (b := P n * Θ n - starRingEnd ℂ (Q n) / ((normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) hP
    refine h.congr fun t ↦ ?_
    simp only [secondLaxAnsatzP_apply]
    congr 1
    ring
  · refine tendsto_atTop_mono (fun t ↦ le_max_right _ _) ?_
    have h := tendsto_norm_affine_atBot (a := Q n)
      (b := Q n * Θ n + starRingEnd ℂ (P n) / ((normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) hQ
    refine h.congr fun t ↦ ?_
    simp only [secondLaxAnsatzQ_apply]
    congr 1
    ring

end Papers.arxiv_2303_17052

end
