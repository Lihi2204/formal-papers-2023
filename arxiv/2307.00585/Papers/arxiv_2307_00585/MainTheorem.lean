module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Devine, Paschalis Karageorgis,
   "Monotonic convergence of positive radial solutions for general quasilinear elliptic
   systems", arXiv:2307.00585, https://arxiv.org/abs/2307.00585, DOI:
   https://doi.org/10.1088/1361-6544/ad2633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00585.Asymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Power-Law Asymptotic Profiles and Main Theorem (Theorem 1.1)

Formalization of Section 5 and Theorem 1.1 of Devine and
Karageorgis (`arXiv:2307.00585v1`): explicit construction and uniqueness of the power-law profile
$(u_0(r), v_0(r)) = (C_\lambda r^\lambda, C_\mu r^\mu)$ solving the limiting system `\eqref{sys|2}`,
monotone convergence on balls $B_R$ (Theorem 1.1(a)), and asymptotic convergence on $\mathbb{R}^n$
(Theorem 1.1(b)).

## Main declarations

- `powerLawLambda`, `powerLawMu`: the explicit exponents $\lambda, \mu > 1$ in Section 5.
- `powerLawC₁`, `powerLawC₂`: the explicit positive scaling constants $C_\lambda, C_\mu > 0$.
- `powerLawProfile_isRadialSysSolution`, `powerLawProfile_pde_solution`, `powerLawProfile_unique`:
  existence, $n$-dimensional $p$-Laplace PDE verification, and uniqueness of $(C_\lambda r^\lambda,
  C_\mu r^\mu)$ as a positive power-law solution of `\eqref{sys|2}`.
- `main_theorem_ball`: Theorem 1.1(a) (`\label{MainThm}`(a)) on $B_R$.
- `main_theorem_entire`: Theorem 1.1(b) (`\label{MainThm}`(b)) on $\mathbb{R}^n$.
- `intended_domain_nonvacuous`: concrete inhabited witness verifying joint consistency of all
  hypotheses on a genuine non-constant power-law solution in $\mathbb{R}^3$.
- `erratum_flat_u_counterexample`: counterexample showing necessity of the non-constancy condition
  $u(0) < u(r)$ when $\alpha > 0$ and $g_3(0) > 0$.

## Source correspondence

- `main.tex`: Theorem 1.1, Section 5, and equations `\eqref{sys|1}`, `\eqref{sys|2}`,
  `\eqref{excon}`, `\eqref{asym}`,
  `\eqref{uv}`, and `\eqref{expl}` (`arXiv:2307.00585v1`).
-/

@[expose] public section

namespace Papers.arxiv_2307_00585

open Filter Set Topology

/-- Coupling determinant $D = (p - 1 - \alpha)(p - 1 - k_2) - k_1 k_3 > 0$ from `\eqref{excon}`. -/
def couplingDet (p α k₁ k₂ k₃ : ℝ) : ℝ :=
  (p - 1 - α) * (p - 1 - k₂) - k₁ * k₃

lemma couplingDet_def (p α k₁ k₂ k₃ : ℝ) :
    couplingDet p α k₁ k₂ k₃ = (p - 1 - α) * (p - 1 - k₂) - k₁ * k₃ :=
  rfl

lemma couplingDet_pos {p α k₁ k₂ k₃ : ℝ} (hex : ExistenceCond p α k₁ k₂ k₃) :
    0 < couplingDet p α k₁ k₂ k₃ :=
  sub_pos.mpr hex.coupling_gt

/-- Exponent $\lambda > 1$ in the power-law profile $u_0(r) = C_\lambda r^\lambda$ (Section 5). -/
noncomputable def powerLawLambda (p α m₁ m₂ k₁ k₂ k₃ : ℝ) : ℝ :=
  ((p - α + m₁) * (p - 1 - k₂) + k₁ * (p - k₃ + m₂)) / couplingDet p α k₁ k₂ k₃

/-- Exponent $\mu > 1$ in the power-law profile $v_0(r) = C_\mu r^\mu$ (Section 5). -/
noncomputable def powerLawMu (p α m₁ m₂ k₁ k₂ k₃ : ℝ) : ℝ :=
  ((p - 1 - α) * (p + m₂) + k₃ * (1 + m₁)) / couplingDet p α k₁ k₂ k₃

lemma one_lt_powerLawLambda {p α m₁ m₂ k₁ k₂ k₃ : ℝ} (hp : 1 < p)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    1 < powerLawLambda p α m₁ m₂ k₁ k₂ k₃ := by
  have hD : 0 < couplingDet p α k₁ k₂ k₃ := couplingDet_pos hex
  have hpa : 0 < p - 1 - α := sub_pos.mpr hex.alpha_lt
  have hpk₂ : 0 < p - 1 - k₂ := by
    have hmul : 0 < (p - 1 - α) * (p - 1 - k₂) :=
      lt_of_le_of_lt (mul_nonneg hk₁ hk₃) hex.coupling_gt
    exact pos_of_mul_pos_right hmul hpa.le
  rw [powerLawLambda, one_lt_div hD]
  have hnum : (p - α + m₁) * (p - 1 - k₂) + k₁ * (p - k₃ + m₂) - couplingDet p α k₁ k₂ k₃ =
      (1 + m₁) * (p - 1 - k₂) + k₁ * (p + m₂) := by
    dsimp only [couplingDet]; ring
  have hpos : 0 < (1 + m₁) * (p - 1 - k₂) + k₁ * (p + m₂) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hpk₂) (mul_nonneg hk₁ (by linarith))
  linarith

lemma one_lt_powerLawMu {p α m₁ m₂ k₁ k₂ k₃ : ℝ} (_hp : 1 < p)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    1 < powerLawMu p α m₁ m₂ k₁ k₂ k₃ := by
  have hD : 0 < couplingDet p α k₁ k₂ k₃ := couplingDet_pos hex
  have hpa : 0 < p - 1 - α := sub_pos.mpr hex.alpha_lt
  rw [powerLawMu, one_lt_div hD]
  have hnum : (p - 1 - α) * (p + m₂) + k₃ * (1 + m₁) - couplingDet p α k₁ k₂ k₃ =
      (p - 1 - α) * (1 + k₂ + m₂) + k₃ * (1 + m₁) + k₁ * k₃ := by
    dsimp only [couplingDet]; ring
  have hpos : 0 < (p - 1 - α) * (1 + k₂ + m₂) + k₃ * (1 + m₁) + k₁ * k₃ :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hpa (by linarith)) (mul_nonneg hk₃ (by linarith)))
      (mul_nonneg hk₁ hk₃)
  linarith

lemma powerLaw_exp_eq₁ {p α m₁ m₂ k₁ k₂ k₃ : ℝ} (hex : ExistenceCond p α k₁ k₂ k₃) :
    (p - 1 - α) * powerLawLambda p α m₁ m₂ k₁ k₂ k₃ -
      k₁ * powerLawMu p α m₁ m₂ k₁ k₂ k₃ = p - α + m₁ := by
  have hD : couplingDet p α k₁ k₂ k₃ ≠ 0 := (couplingDet_pos hex).ne'
  dsimp only [powerLawLambda, powerLawMu]
  rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]
  dsimp only [couplingDet]
  ring

lemma powerLaw_exp_eq₂ {p α m₁ m₂ k₁ k₂ k₃ : ℝ} (hex : ExistenceCond p α k₁ k₂ k₃) :
    (p - 1 - k₂) * powerLawMu p α m₁ m₂ k₁ k₂ k₃ -
      k₃ * powerLawLambda p α m₁ m₂ k₁ k₂ k₃ = p - k₃ + m₂ := by
  have hD : couplingDet p α k₁ k₂ k₃ ≠ 0 := (couplingDet_pos hex).ne'
  dsimp only [powerLawLambda, powerLawMu]
  rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]
  dsimp only [couplingDet]
  ring

/-- Radial $p$-Laplace multiplier $B_\gamma = \gamma(p - 1) + n - p$ in `\eqref{expl}`. -/
def powerLawB (p : ℝ) (n : ℕ) (γ : ℝ) : ℝ :=
  γ * (p - 1) + (n : ℝ) - p

lemma powerLawB_pos {p γ : ℝ} {n : ℕ} (hp : 1 < p) (hn : 2 ≤ n) (hγ : 1 < γ) :
    0 < powerLawB p n γ := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : 0 < (γ - 1) * (p - 1) := mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hp)
  dsimp only [powerLawB]
  linarith

/-- Positive coefficient $C_\lambda > 0$ in $u_0(r) = C_\lambda r^\lambda$ (Section 5). -/
noncomputable def powerLawC₁ (p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ) (n : ℕ) : ℝ :=
  let lam := powerLawLambda p α m₁ m₂ k₁ k₂ k₃
  let mu := powerLawMu p α m₁ m₂ k₁ k₂ k₃
  let D := couplingDet p α k₁ k₂ k₃
  let Alam := c₁ / (mu ^ k₁ * powerLawB p n lam)
  let Amu := c₂ / (mu ^ k₂ * powerLawB p n mu)
  (Alam ^ (p - 1 - k₂) * Amu ^ k₁) ^ (1 / D) / lam

/-- Positive coefficient $C_\mu > 0$ in $v_0(r) = C_\mu r^\mu$ (Section 5). -/
noncomputable def powerLawC₂ (p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ) (n : ℕ) : ℝ :=
  let lam := powerLawLambda p α m₁ m₂ k₁ k₂ k₃
  let mu := powerLawMu p α m₁ m₂ k₁ k₂ k₃
  let D := couplingDet p α k₁ k₂ k₃
  let Alam := c₁ / (mu ^ k₁ * powerLawB p n lam)
  let Amu := c₂ / (mu ^ k₂ * powerLawB p n mu)
  (Amu ^ (p - 1 - α) * Alam ^ k₃) ^ (1 / D) / mu

lemma powerLawC₁_pos {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    0 < powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n := by
  have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
  have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
  have hAlam : 0 < c₁ / (powerLawMu p α m₁ m₂ k₁ k₂ k₃ ^ k₁ *
      powerLawB p n (powerLawLambda p α m₁ m₂ k₁ k₂ k₃)) :=
    div_pos hc₁ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _)
      (powerLawB_pos hp hn hlam))
  have hAmu : 0 < c₂ / (powerLawMu p α m₁ m₂ k₁ k₂ k₃ ^ k₂ *
      powerLawB p n (powerLawMu p α m₁ m₂ k₁ k₂ k₃)) :=
    div_pos hc₂ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _)
      (powerLawB_pos hp hn hmu))
  dsimp only [powerLawC₁]
  exact div_pos (Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hAlam _) (Real.rpow_pos_of_pos hAmu _)) _)
    (lt_trans zero_lt_one hlam)

lemma powerLawC₂_pos {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    0 < powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n := by
  have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
  have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
  have hAlam : 0 < c₁ / (powerLawMu p α m₁ m₂ k₁ k₂ k₃ ^ k₁ *
      powerLawB p n (powerLawLambda p α m₁ m₂ k₁ k₂ k₃)) :=
    div_pos hc₁ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _)
      (powerLawB_pos hp hn hlam))
  have hAmu : 0 < c₂ / (powerLawMu p α m₁ m₂ k₁ k₂ k₃ ^ k₂ *
      powerLawB p n (powerLawMu p α m₁ m₂ k₁ k₂ k₃)) :=
    div_pos hc₂ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _)
      (powerLawB_pos hp hn hmu))
  dsimp only [powerLawC₂]
  exact div_pos (Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hAmu _) (Real.rpow_pos_of_pos hAlam _)) _)
    (lt_trans zero_lt_one hmu)

lemma powerLaw_coeff_eq₁ {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    let lam := powerLawLambda p α m₁ m₂ k₁ k₂ k₃
    let C₁ := powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    let C₂ := powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    (lam * C₁) ^ (p - 1) * powerLawB p n lam =
      c₁ * C₂ ^ k₁ * (lam * C₁) ^ α := by
  intro lam C₁ C₂
  set mu := powerLawMu p α m₁ m₂ k₁ k₂ k₃
  have hD : 0 < couplingDet p α k₁ k₂ k₃ := couplingDet_pos hex
  have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
  have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
  have hBlam := powerLawB_pos hp hn hlam
  have hBmu := powerLawB_pos hp hn hmu
  set Alam := c₁ / (mu ^ k₁ * powerLawB p n lam)
  set Amu := c₂ / (mu ^ k₂ * powerLawB p n mu)
  have hAlam : 0 < Alam :=
    div_pos hc₁ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _) hBlam)
  have hAmu : 0 < Amu :=
    div_pos hc₂ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _) hBmu)
  have hC₁_prod : lam * C₁ = (Alam ^ (p - 1 - k₂) * Amu ^ k₁) ^ (1 / couplingDet p α k₁ k₂ k₃) := by
    dsimp only [C₁, powerLawC₁]
    exact mul_div_cancel₀ _ (lt_trans zero_lt_one hlam).ne'
  have hC₂_prod : mu * C₂ = (Amu ^ (p - 1 - α) * Alam ^ k₃) ^ (1 / couplingDet p α k₁ k₂ k₃) := by
    dsimp only [C₂, powerLawC₂]
    exact mul_div_cancel₀ _ (lt_trans zero_lt_one hmu).ne'
  have h_red : (lam * C₁) ^ (p - 1 - α) = Alam * (mu * C₂) ^ k₁ := by
    rw [hC₁_prod, hC₂_prod,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hAlam.le _) (Real.rpow_nonneg hAmu.le _)),
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hAmu.le _) (Real.rpow_nonneg hAlam.le _)),
      Real.mul_rpow (Real.rpow_nonneg hAlam.le _) (Real.rpow_nonneg hAmu.le _),
      Real.mul_rpow (Real.rpow_nonneg hAmu.le _) (Real.rpow_nonneg hAlam.le _),
      ← Real.rpow_mul hAlam.le, ← Real.rpow_mul hAmu.le,
      ← Real.rpow_mul hAmu.le, ← Real.rpow_mul hAlam.le]
    have h_a : Alam ^ ((p - 1 - k₂) * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - α))) =
        Alam * Alam ^ (k₃ * (1 / couplingDet p α k₁ k₂ k₃ * k₁)) := by
      nth_rw 2 [← Real.rpow_one Alam]
      rw [← Real.rpow_add hAlam]
      congr 1
      have hD_ne : couplingDet p α k₁ k₂ k₃ ≠ 0 := hD.ne'
      have hexp_id : (p - 1 - k₂) * (p - 1 - α) =
          couplingDet p α k₁ k₂ k₃ + k₃ * k₁ := by
        dsimp only [couplingDet]; ring
      calc (p - 1 - k₂) * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - α))
          = ((p - 1 - k₂) * (p - 1 - α)) / couplingDet p α k₁ k₂ k₃ := by ring
        _ = (couplingDet p α k₁ k₂ k₃ + k₃ * k₁) / couplingDet p α k₁ k₂ k₃ := by rw [hexp_id]
        _ = 1 + k₃ * (1 / couplingDet p α k₁ k₂ k₃ * k₁) := by
            rw [add_div, div_self hD_ne]; ring
    have h_b : Amu ^ (k₁ * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - α))) =
        Amu ^ ((p - 1 - α) * (1 / couplingDet p α k₁ k₂ k₃ * k₁)) := by
      congr 1; ring
    rw [h_a, h_b]
    ring
  have hlamC₁_pos : 0 < lam * C₁ := by
    rw [hC₁_prod]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hAlam _) (Real.rpow_pos_of_pos hAmu _)) _
  have hmuC₂_pos : 0 < mu * C₂ := by
    rw [hC₂_prod]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hAmu _) (Real.rpow_pos_of_pos hAlam _)) _
  have hC₂_pos : 0 < C₂ := pos_of_mul_pos_right hmuC₂_pos (lt_trans zero_lt_one hmu).le
  have hsplit1 : (lam * C₁) ^ (p - 1) = (lam * C₁) ^ (p - 1 - α) * (lam * C₁) ^ α := by
    rw [← Real.rpow_add hlamC₁_pos]
    congr 1; ring
  rw [hsplit1, h_red, Real.mul_rpow (lt_trans zero_lt_one hmu).le hC₂_pos.le]
  dsimp only [Alam, lam, mu]
  field_simp [(Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _).ne', hBlam.ne']

lemma powerLaw_coeff_eq₂ {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    let lam := powerLawLambda p α m₁ m₂ k₁ k₂ k₃
    let mu := powerLawMu p α m₁ m₂ k₁ k₂ k₃
    let C₁ := powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    let C₂ := powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    (mu * C₂) ^ (p - 1) * powerLawB p n mu =
      c₂ * C₂ ^ k₂ * (lam * C₁) ^ k₃ := by
  intro lam mu C₁ C₂
  have hD : 0 < couplingDet p α k₁ k₂ k₃ := couplingDet_pos hex
  have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
  have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
  have hBlam := powerLawB_pos hp hn hlam
  have hBmu := powerLawB_pos hp hn hmu
  set Alam := c₁ / (mu ^ k₁ * powerLawB p n lam)
  set Amu := c₂ / (mu ^ k₂ * powerLawB p n mu)
  have hAlam : 0 < Alam :=
    div_pos hc₁ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _) hBlam)
  have hAmu : 0 < Amu :=
    div_pos hc₂ (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _) hBmu)
  have hC₁_prod : lam * C₁ = (Alam ^ (p - 1 - k₂) * Amu ^ k₁) ^ (1 / couplingDet p α k₁ k₂ k₃) := by
    dsimp only [C₁, powerLawC₁]
    exact mul_div_cancel₀ _ (lt_trans zero_lt_one hlam).ne'
  have hC₂_prod : mu * C₂ = (Amu ^ (p - 1 - α) * Alam ^ k₃) ^ (1 / couplingDet p α k₁ k₂ k₃) := by
    dsimp only [C₂, powerLawC₂]
    exact mul_div_cancel₀ _ (lt_trans zero_lt_one hmu).ne'
  have h_red : (mu * C₂) ^ (p - 1 - k₂) = Amu * (lam * C₁) ^ k₃ := by
    rw [hC₁_prod, hC₂_prod,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hAmu.le _) (Real.rpow_nonneg hAlam.le _)),
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hAlam.le _) (Real.rpow_nonneg hAmu.le _)),
      Real.mul_rpow (Real.rpow_nonneg hAmu.le _) (Real.rpow_nonneg hAlam.le _),
      Real.mul_rpow (Real.rpow_nonneg hAlam.le _) (Real.rpow_nonneg hAmu.le _),
      ← Real.rpow_mul hAmu.le, ← Real.rpow_mul hAlam.le,
      ← Real.rpow_mul hAlam.le, ← Real.rpow_mul hAmu.le]
    have h_a : Amu ^ ((p - 1 - α) * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - k₂))) =
        Amu * Amu ^ (k₁ * (1 / couplingDet p α k₁ k₂ k₃ * k₃)) := by
      nth_rw 2 [← Real.rpow_one Amu]
      rw [← Real.rpow_add hAmu]
      congr 1
      have hD_ne : couplingDet p α k₁ k₂ k₃ ≠ 0 := hD.ne'
      have hexp_id : (p - 1 - α) * (p - 1 - k₂) =
          couplingDet p α k₁ k₂ k₃ + k₁ * k₃ := by
        dsimp only [couplingDet]; ring
      calc (p - 1 - α) * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - k₂))
          = ((p - 1 - α) * (p - 1 - k₂)) / couplingDet p α k₁ k₂ k₃ := by ring
        _ = (couplingDet p α k₁ k₂ k₃ + k₁ * k₃) / couplingDet p α k₁ k₂ k₃ := by rw [hexp_id]
        _ = 1 + k₁ * (1 / couplingDet p α k₁ k₂ k₃ * k₃) := by
            rw [add_div, div_self hD_ne]; ring
    have h_b : Alam ^ (k₃ * (1 / couplingDet p α k₁ k₂ k₃ * (p - 1 - k₂))) =
        Alam ^ ((p - 1 - k₂) * (1 / couplingDet p α k₁ k₂ k₃ * k₃)) := by
      congr 1; ring
    rw [h_a, h_b]
    ring
  have hmuC₂_pos : 0 < mu * C₂ := by
    rw [hC₂_prod]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hAmu _) (Real.rpow_pos_of_pos hAlam _)) _
  have hC₂_pos : 0 < C₂ := pos_of_mul_pos_right hmuC₂_pos (lt_trans zero_lt_one hmu).le
  have hsplit2 : (mu * C₂) ^ (p - 1) = (mu * C₂) ^ (p - 1 - k₂) * (mu * C₂) ^ k₂ := by
    rw [← Real.rpow_add hmuC₂_pos]
    congr 1; ring
  rw [hsplit2, h_red, Real.mul_rpow (lt_trans zero_lt_one hmu).le hC₂_pos.le]
  dsimp only [Amu, lam, mu]
  field_simp [(Real.rpow_pos_of_pos (lt_trans zero_lt_one hmu) _).ne', hBmu.ne']

/-- The first component $u_0(r) = C_\lambda r^\lambda$ of the power-law profile `\eqref{uv}`. -/
noncomputable def powerLawU₀ (p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n * r ^ powerLawLambda p α m₁ m₂ k₁ k₂ k₃

/-- The second component $v_0(r) = C_\mu r^\mu$ of the power-law profile `\eqref{uv}`. -/
noncomputable def powerLawV₀ (p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n * r ^ powerLawMu p α m₁ m₂ k₁ k₂ k₃

private lemma deriv_const_mul_rpow_zero {C γ : ℝ} (hγ : 1 < γ) :
    deriv (fun r : ℝ ↦ C * r ^ γ) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun r : ℝ ↦ C * r ^ γ) 0
  · have hslope := hd.hasDerivAt.tendsto_slope_zero_right
    have h0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow (lt_trans zero_lt_one hγ).ne'
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (γ - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ C * t ^ (γ - 1)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (γ - 1))) :=
        tendsto_const_nhds.mul ((Real.continuous_rpow_const (sub_pos.mpr hγ).le).tendsto 0)
      rw [Real.zero_rpow (sub_pos.mpr hγ).ne', mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hcongr : (fun t : ℝ ↦ t⁻¹ • ((fun r : ℝ ↦ C * r ^ γ) (0 + t) -
        (fun r : ℝ ↦ C * r ^ γ) 0)) =ᶠ[𝓝[>] 0] (fun t : ℝ ↦ C * t ^ (γ - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, smul_eq_mul, h0, mul_zero, sub_zero, inv_mul_eq_div]
      have hsplit : t ^ γ = t * t ^ (γ - 1) := by
        conv_lhs => rw [← sub_add_cancel γ 1]
        rw [Real.rpow_add_one ht.ne', mul_comm]
      rw [hsplit]
      field_simp [ht.ne']
    exact tendsto_nhds_unique (hslope.congr' hcongr) hlim
  · exact deriv_zero_of_not_differentiableAt hd

/-- Radial $p$-Laplacian identity `\eqref{expl}` for a power-law function $w(r) = C r^\gamma$
with $\gamma > 1$ and $C > 0$ on $(0, \infty)$. -/
lemma hasDerivAt_powerLaw_flux {p C γ : ℝ} {n : ℕ} (_hp : 1 < p) (hn : 1 ≤ n)
    (hC : 0 < C) (hγ : 1 < γ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ s ^ (n - 1) * deriv (fun t ↦ C * t ^ γ) s *
        |deriv (fun t ↦ C * t ^ γ) s| ^ (p - 2))
      ((γ * C) ^ (p - 1) * powerLawB p n γ * r ^ ((p - 1) * γ - p + (n - 1 : ℕ))) r := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hd_eq : ∀ s > 0, deriv (fun t ↦ C * t ^ γ) s = γ * C * s ^ (γ - 1) := by
    intro s hs
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := γ)).const_mul C).deriv
    rw [hd]; ring
  have hflux_ev : (fun s ↦ s ^ (n - 1) * deriv (fun t ↦ C * t ^ γ) s *
      |deriv (fun t ↦ C * t ^ γ) s| ^ (p - 2)) =ᶠ[𝓝 r]
      (fun s ↦ (γ * C) ^ (p - 1) * s ^ ((p - 1) * (γ - 1) + (n - 1 : ℕ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hsplit : (γ * C) ^ (p - 1) = (γ * C) * (γ * C) ^ (p - 2) := by
      nth_rw 2 [← Real.rpow_one (γ * C)]
      rw [← Real.rpow_add (mul_pos hγ_pos hC)]
      congr 1; ring
    rw [hd_eq s hs, abs_of_pos (mul_pos (mul_pos hγ_pos hC) (Real.rpow_pos_of_pos hs _)),
      Real.mul_rpow (mul_pos hγ_pos hC).le (Real.rpow_pos_of_pos hs _).le,
      ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (n - 1), hsplit]
    calc
      s ^ ((n - 1 : ℕ) : ℝ) * (γ * C * s ^ (γ - 1)) *
          ((γ * C) ^ (p - 2) * s ^ ((γ - 1) * (p - 2))) =
        (γ * C * (γ * C) ^ (p - 2)) *
          (s ^ ((γ - 1) + (γ - 1) * (p - 2)) * s ^ ((n - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_add hs]; ring
      _ = (γ * C * (γ * C) ^ (p - 2)) * s ^ ((p - 1) * (γ - 1) + (n - 1 : ℕ)) := by
        rw [← Real.rpow_add hs]; congr 2; ring
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (γ * C) ^ (p - 1) * s ^ ((p - 1) * (γ - 1) + (n - 1 : ℕ)))
      ((γ * C) ^ (p - 1) * (((p - 1) * (γ - 1) + (n - 1 : ℕ)) *
        r ^ ((p - 1) * (γ - 1) + (n - 1 : ℕ) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul _
  refine (hd_pow.congr_of_eventuallyEq hflux_ev).congr_deriv ?_
  have hexp1 : (p - 1) * (γ - 1) + (n - 1 : ℕ) - 1 = (p - 1) * γ - p + (n - 1 : ℕ) := by ring
  have hcoeff : (p - 1) * (γ - 1) + (n - 1 : ℕ) = powerLawB p n γ := by
    dsimp only [powerLawB]
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hexp1, hcoeff]
  ring

/-- The explicit power-law profile $(C_\lambda r^\lambda, C_\mu r^\mu)$ solves the limiting
radial ODE system `\eqref{sys|2}` on $(0, \infty)$ (Section 5). -/
theorem powerLawProfile_isRadialSysSolution {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    IsRadialSysSolution p n α
      (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂)
      (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) (Ioi 0)
      (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)
      (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) where
  u_cont := ((Real.continuous_rpow_const
    (by linarith [one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex])).continuousOn).const_mul _
  v_cont := ((Real.continuous_rpow_const
    (by linarith [one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex])).continuousOn).const_mul _
  u_deriv_cont := by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    have h_eq : ∀ r ∈ insert (0 : ℝ) (Ioi 0),
        deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r =
          powerLawLambda p α m₁ m₂ k₁ k₂ k₃ * powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n *
            r ^ (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) := by
      intro r hr
      rcases mem_insert_iff.mp hr with rfl | hrpos
      · have h0 : (0 : ℝ) ^ (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) = 0 :=
          Real.zero_rpow (sub_pos.mpr hlam).ne'
        rw [h0, mul_zero]
        exact deriv_const_mul_rpow_zero hlam
      · have hd := ((Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
            (p := powerLawLambda p α m₁ m₂ k₁ k₂ k₃)).const_mul
            (powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
        change deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at hd
        rw [hd]; ring
    exact (((Real.continuous_rpow_const (sub_pos.mpr hlam).le).continuousOn).const_mul _).congr h_eq
  v_deriv_cont := by
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have h_eq : ∀ r ∈ insert (0 : ℝ) (Ioi 0),
        deriv (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r =
          powerLawMu p α m₁ m₂ k₁ k₂ k₃ * powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n *
            r ^ (powerLawMu p α m₁ m₂ k₁ k₂ k₃ - 1) := by
      intro r hr
      rcases mem_insert_iff.mp hr with rfl | hrpos
      · have h0 : (0 : ℝ) ^ (powerLawMu p α m₁ m₂ k₁ k₂ k₃ - 1) = 0 :=
          Real.zero_rpow (sub_pos.mpr hmu).ne'
        rw [h0, mul_zero]
        exact deriv_const_mul_rpow_zero hmu
      · have hd := ((Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
            (p := powerLawMu p α m₁ m₂ k₁ k₂ k₃)).const_mul
            (powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
        change deriv (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at hd
        rw [hd]; ring
    exact (((Real.continuous_rpow_const (sub_pos.mpr hmu).le).continuousOn).const_mul _).congr h_eq
  u_diff := fun r hr ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul
      _).differentiableAt.differentiableWithinAt
  v_diff := fun r hr ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul
      _).differentiableAt.differentiableWithinAt
  u_deriv_zero :=
    deriv_const_mul_rpow_zero (one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex)
  v_deriv_zero :=
    deriv_const_mul_rpow_zero (one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex)
  u_pos := fun r hr ↦ mul_pos (powerLawC₁_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex)
    (Real.rpow_pos_of_pos hr _)
  v_pos := fun r hr ↦ mul_pos (powerLawC₂_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex)
    (Real.rpow_pos_of_pos hr _)
  u_nontriv := fun r hr ↦ by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    have hC₁ := powerLawC₁_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    dsimp only [powerLawU₀]
    rw [Real.zero_rpow (lt_trans zero_lt_one hlam).ne', mul_zero]
    exact mul_pos hC₁ (Real.rpow_pos_of_pos hr _)
  v_nontriv := fun r hr ↦ by
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₂ := powerLawC₂_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    dsimp only [powerLawV₀]
    rw [Real.zero_rpow (lt_trans zero_lt_one hmu).ne', mul_zero]
    exact mul_pos hC₂ (Real.rpow_pos_of_pos hr _)
  eq₁ := fun r hr ↦ by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₁ := powerLawC₁_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₂ := powerLawC₂_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hn1 : 1 ≤ n := le_trans one_le_two hn
    have hd := hasDerivAt_powerLaw_flux hp hn1 hC₁ hlam hr
    refine hd.congr_deriv ?_
    have hdu : deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r =
        powerLawLambda p α m₁ m₂ k₁ k₂ k₃ * powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n *
          r ^ (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) := by
      have h1 := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
        (p := powerLawLambda p α m₁ m₂ k₁ k₂ k₃)).const_mul
        (powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
      change deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at h1
      rw [h1]; ring
    rw [hdu, abs_of_pos (mul_pos (mul_pos (lt_trans zero_lt_one hlam) hC₁)
      (Real.rpow_pos_of_pos hr _))]
    dsimp only [powerLawV₀]
    rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (mul_pos (lt_trans zero_lt_one hlam) hC₁).le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (n - 1),
      powerLaw_coeff_eq₁ hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex]
    have hexp : (p - 1) * powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - p + (n - 1 : ℕ) =
        (n - 1 : ℕ) + m₁ + powerLawMu p α m₁ m₂ k₁ k₂ k₃ * k₁ +
          (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) * α := by
      have he1 := powerLaw_exp_eq₁ (m₁ := m₁) (m₂ := m₂) hex
      linarith
    rw [hexp, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
    ring
  eq₂ := fun r hr ↦ by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₁ := powerLawC₁_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₂ := powerLawC₂_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hn1 : 1 ≤ n := le_trans one_le_two hn
    have hd := hasDerivAt_powerLaw_flux hp hn1 hC₂ hmu hr
    refine hd.congr_deriv ?_
    have hdu : deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r =
        powerLawLambda p α m₁ m₂ k₁ k₂ k₃ * powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n *
          r ^ (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) := by
      have h1 := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
        (p := powerLawLambda p α m₁ m₂ k₁ k₂ k₃)).const_mul
        (powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
      change deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at h1
      rw [h1]; ring
    rw [hdu, abs_of_pos (mul_pos (mul_pos (lt_trans zero_lt_one hlam) hC₁)
      (Real.rpow_pos_of_pos hr _))]
    dsimp only [powerLawV₀]
    rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (mul_pos (lt_trans zero_lt_one hlam) hC₁).le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (n - 1),
      powerLaw_coeff_eq₂ hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex]
    have hexp : (p - 1) * powerLawMu p α m₁ m₂ k₁ k₂ k₃ - p + (n - 1 : ℕ) =
        (n - 1 : ℕ) + m₂ + powerLawMu p α m₁ m₂ k₁ k₂ k₃ * k₂ +
          (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) * k₃ := by
      have he2 := powerLaw_exp_eq₂ (m₁ := m₁) (m₂ := m₂) hex
      linarith
    rw [hexp, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
    ring

/-- The radial power-law functions $x \mapsto u_0(\|x\|)$ and $x \mapsto v_0(\|x\|)$ solve the
$n$-dimensional $p$-Laplace PDE system `\eqref{sys|2}` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem powerLawProfile_pde_solution {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let u₀ := powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    let v₀ := powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    pLaplace p (fun y ↦ u₀ ‖y‖) x =
      c₁ * ‖x‖ ^ m₁ * (v₀ ‖x‖) ^ k₁ * ‖gradVec (fun y ↦ u₀ ‖y‖) x‖ ^ α ∧
    pLaplace p (fun y ↦ v₀ ‖y‖) x =
      c₂ * ‖x‖ ^ m₂ * (v₀ ‖x‖) ^ k₂ * ‖gradVec (fun y ↦ u₀ ‖y‖) x‖ ^ k₃ := by
  intro u₀ v₀
  have hsol₀ := powerLawProfile_isRadialSysSolution hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hgrad_norm : ‖gradVec (fun y ↦ u₀ ‖y‖) x‖ = |deriv u₀ ‖x‖| := by
    have hu_at : DifferentiableAt ℝ u₀ ‖x‖ :=
      hsol₀.u_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u₀ ‖y‖)
        (deriv u₀ ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      hu_at.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
    have hg : gradVec (fun y ↦ u₀ ‖y‖) x = (deriv u₀ ‖x‖ / ‖x‖) • x := by
      ext i
      rw [gradVec_apply, hf.fderiv]
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, div_eq_inv_mul,
        mul_comm, mul_left_comm]
    rw [hg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
  have hu_ev : ∀ᶠ r in 𝓝 ‖x‖, DifferentiableAt ℝ u₀ r := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r hr'
    exact hsol₀.u_diff.differentiableAt (isOpen_Ioi.mem_nhds hr')
  have hv_ev : ∀ᶠ r in 𝓝 ‖x‖, DifferentiableAt ℝ v₀ r := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r hr'
    exact hsol₀.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr')
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans one_le_two hn), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have hpde := pLaplace_radial (by omega) hx hu_ev (hsol₀.eq₁ ‖x‖ hr)
    rw [hpde, hgrad_norm, ← Real.rpow_intCast ‖x‖, ← Real.rpow_natCast ‖x‖ (n - 1),
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr]
    push_cast
    rw [hn1_cast]
    simp only [neg_sub, sub_add_sub_cancel', sub_self, Real.rpow_zero, one_mul]
    rfl
  · have hpde := pLaplace_radial (by omega) hx hv_ev (hsol₀.eq₂ ‖x‖ hr)
    rw [hpde, hgrad_norm, ← Real.rpow_intCast ‖x‖, ← Real.rpow_natCast ‖x‖ (n - 1),
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr]
    push_cast
    rw [hn1_cast]
    simp only [neg_sub, sub_add_sub_cancel', sub_self, Real.rpow_zero, one_mul]
    rfl

/-- The power-law profile satisfies the origin decay condition `\eqref{origin}`. -/
lemma powerLawProfile_originDecay {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃) :
    OriginDecayCond
      (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)
      (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) where
  u₀_zero := by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    dsimp only [powerLawU₀]
    rw [Real.zero_rpow (lt_trans zero_lt_one hlam).ne', mul_zero]
  v₀_zero := by
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    dsimp only [powerLawV₀]
    rw [Real.zero_rpow (lt_trans zero_lt_one hmu).ne', mul_zero]
  u₀_ratio_tendsto := by
    have hlam := one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex
    have hC₁ := powerLawC₁_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    refine ⟨0, ?_⟩
    have h_id : Tendsto (fun r : ℝ ↦ r / powerLawLambda p α m₁ m₂ k₁ k₂ k₃) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const
        (powerLawLambda p α m₁ m₂ k₁ k₂ k₃)
    refine h_id.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      (p := powerLawLambda p α m₁ m₂ k₁ k₂ k₃)).const_mul
      (powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
    change deriv (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at hd
    rw [hd]
    dsimp only [powerLawU₀]
    have hr_pow : r ^ powerLawLambda p α m₁ m₂ k₁ k₂ k₃ =
        r ^ (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1) * r := by
      conv_lhs => rw [← sub_add_cancel (powerLawLambda p α m₁ m₂ k₁ k₂ k₃) 1]
      exact Real.rpow_add_one hr.ne' _
    rw [hr_pow]
    field_simp [(lt_trans zero_lt_one hlam).ne', hC₁.ne',
      (Real.rpow_pos_of_pos hr (powerLawLambda p α m₁ m₂ k₁ k₂ k₃ - 1)).ne']
  v₀_ratio_tendsto := by
    have hmu := one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex
    have hC₂ := powerLawC₂_pos hp hn hc₁ hc₂ hm₁ hm₂ hk₁ hk₂ hk₃ hex
    refine ⟨0, ?_⟩
    have h_id : Tendsto (fun r : ℝ ↦ r / powerLawMu p α m₁ m₂ k₁ k₂ k₃) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const
        (powerLawMu p α m₁ m₂ k₁ k₂ k₃)
    refine h_id.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      (p := powerLawMu p α m₁ m₂ k₁ k₂ k₃)).const_mul
      (powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)).deriv
    change deriv (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) r = _ at hd
    rw [hd]
    dsimp only [powerLawV₀]
    have hr_pow : r ^ powerLawMu p α m₁ m₂ k₁ k₂ k₃ =
        r ^ (powerLawMu p α m₁ m₂ k₁ k₂ k₃ - 1) * r := by
      conv_lhs => rw [← sub_add_cancel (powerLawMu p α m₁ m₂ k₁ k₂ k₃) 1]
      exact Real.rpow_add_one hr.ne' _
    rw [hr_pow]
    field_simp [(lt_trans zero_lt_one hmu).ne', hC₂.ne',
      (Real.rpow_pos_of_pos hr (powerLawMu p α m₁ m₂ k₁ k₂ k₃ - 1)).ne']

/-- Uniqueness of the positive power-law profile $(C_\lambda r^\lambda, C_\mu r^\mu)$ solving
`\eqref{sys|2}` (Theorem 1.1, first assertion). -/
theorem powerLawProfile_unique {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ lam mu C₁ C₂ : ℝ} {n : ℕ}
    (hp : 1 < p) (hn : 2 ≤ n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃)
    (hlam : 0 < lam) (hmu : 0 < mu) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hsol : IsRadialSysSolution p n α
      (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂)
      (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) (Ioi 0)
      (fun r ↦ C₁ * r ^ lam) (fun r ↦ C₂ * r ^ mu)) :
    lam = powerLawLambda p α m₁ m₂ k₁ k₂ k₃ ∧
      mu = powerLawMu p α m₁ m₂ k₁ k₂ k₃ ∧
      C₁ = powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n ∧
      C₂ = powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have eval_eq₁ : ∀ r > 0, (lam * C₁) ^ (p - 1) * powerLawB p n lam *
      r ^ ((p - 1) * lam - p + (n - 1 : ℕ)) =
      c₁ * C₂ ^ k₁ * (lam * C₁) ^ α * r ^ ((n - 1 : ℕ) + m₁ + mu * k₁ + (lam - 1) * α) := by
    intro r hr
    have hd_u : ∀ s > 0, deriv (fun t ↦ C₁ * t ^ lam) s = lam * C₁ * s ^ (lam - 1) := by
      intro s hs
      have h := ((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := lam)).const_mul C₁).deriv
      rw [h]; ring
    have hflux_ev : (fun s ↦ s ^ (n - 1) * deriv (fun t ↦ C₁ * t ^ lam) s *
        |deriv (fun t ↦ C₁ * t ^ lam) s| ^ (p - 2)) =ᶠ[𝓝 r]
        (fun s ↦ (lam * C₁) ^ (p - 1) * s ^ ((p - 1) * (lam - 1) + (n - 1 : ℕ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      have hexp_s : (p - 1) * (lam - 1) + (n - 1 : ℕ) =
          (n - 1 : ℕ) + (lam - 1) + (lam - 1) * (p - 2) := by ring
      have hsplit : (lam * C₁) ^ (p - 1) = (lam * C₁) * (lam * C₁) ^ (p - 2) := by
        nth_rw 2 [← Real.rpow_one (lam * C₁)]
        rw [← Real.rpow_add (mul_pos hlam hC₁)]
        congr 1; ring
      rw [hd_u s hs, abs_of_pos (mul_pos (mul_pos hlam hC₁) (Real.rpow_pos_of_pos hs _)),
        Real.mul_rpow (mul_pos hlam hC₁).le (Real.rpow_pos_of_pos hs _).le,
        ← Real.rpow_mul hs.le, hexp_s, Real.rpow_add hs, Real.rpow_add hs,
        Real.rpow_natCast s (n - 1), hsplit]
      ring
    have hd1 := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      (p := (p - 1) * (lam - 1) + (n - 1 : ℕ))).const_mul
        ((lam * C₁) ^ (p - 1))).congr_of_eventuallyEq hflux_ev
    have heq := hd1.unique (hsol.eq₁ r hr)
    rw [hd_u r hr, abs_of_pos (mul_pos (mul_pos hlam hC₁) (Real.rpow_pos_of_pos hr _)),
      Real.mul_rpow hC₂.le (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (mul_pos hlam hC₁).le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le] at heq
    have hexp : (p - 1) * (lam - 1) + (n - 1 : ℕ) - 1 = (p - 1) * lam - p + (n - 1 : ℕ) := by ring
    have hcoeff : (p - 1) * (lam - 1) + (n - 1 : ℕ) = powerLawB p n lam := by
      dsimp only [powerLawB]; rw [hn1]; ring
    have hr_rhs : r ^ (n - 1 : ℕ) * (c₁ * r ^ m₁) * (C₂ ^ k₁ * r ^ (mu * k₁)) *
        ((lam * C₁) ^ α * r ^ ((lam - 1) * α)) =
        c₁ * C₂ ^ k₁ * (lam * C₁) ^ α * r ^ ((n - 1 : ℕ) + m₁ + mu * k₁ + (lam - 1) * α) := by
      rw [← Real.rpow_natCast r (n - 1), Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
      ring
    rw [hexp, hcoeff, hr_rhs] at heq
    linarith [show (lam * C₁) ^ (p - 1) *
        (powerLawB p n lam * r ^ ((p - 1) * lam - p + (n - 1 : ℕ))) =
        (lam * C₁) ^ (p - 1) * powerLawB p n lam * r ^ ((p - 1) * lam - p + (n - 1 : ℕ)) by ring]
  have eval_eq₂ : ∀ r > 0, (mu * C₂) ^ (p - 1) * powerLawB p n mu *
      r ^ ((p - 1) * mu - p + (n - 1 : ℕ)) =
      c₂ * C₂ ^ k₂ * (lam * C₁) ^ k₃ * r ^ ((n - 1 : ℕ) + m₂ + mu * k₂ + (lam - 1) * k₃) := by
    intro r hr
    have hd_u : ∀ s > 0, deriv (fun t ↦ C₁ * t ^ lam) s = lam * C₁ * s ^ (lam - 1) := by
      intro s hs
      have h := ((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := lam)).const_mul C₁).deriv
      rw [h]; ring
    have hd_v : ∀ s > 0, deriv (fun t ↦ C₂ * t ^ mu) s = mu * C₂ * s ^ (mu - 1) := by
      intro s hs
      have h := ((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := mu)).const_mul C₂).deriv
      rw [h]; ring
    have hflux_ev : (fun s ↦ s ^ (n - 1) * deriv (fun t ↦ C₂ * t ^ mu) s *
        |deriv (fun t ↦ C₂ * t ^ mu) s| ^ (p - 2)) =ᶠ[𝓝 r]
        (fun s ↦ (mu * C₂) ^ (p - 1) * s ^ ((p - 1) * (mu - 1) + (n - 1 : ℕ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      have hexp_s : (p - 1) * (mu - 1) + (n - 1 : ℕ) =
          (n - 1 : ℕ) + (mu - 1) + (mu - 1) * (p - 2) := by ring
      have hsplit : (mu * C₂) ^ (p - 1) = (mu * C₂) * (mu * C₂) ^ (p - 2) := by
        nth_rw 2 [← Real.rpow_one (mu * C₂)]
        rw [← Real.rpow_add (mul_pos hmu hC₂)]
        congr 1; ring
      rw [hd_v s hs, abs_of_pos (mul_pos (mul_pos hmu hC₂) (Real.rpow_pos_of_pos hs _)),
        Real.mul_rpow (mul_pos hmu hC₂).le (Real.rpow_pos_of_pos hs _).le,
        ← Real.rpow_mul hs.le, hexp_s, Real.rpow_add hs, Real.rpow_add hs,
        Real.rpow_natCast s (n - 1), hsplit]
      ring
    have hd2 := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      (p := (p - 1) * (mu - 1) + (n - 1 : ℕ))).const_mul
        ((mu * C₂) ^ (p - 1))).congr_of_eventuallyEq hflux_ev
    have heq := hd2.unique (hsol.eq₂ r hr)
    rw [hd_u r hr, abs_of_pos (mul_pos (mul_pos hlam hC₁) (Real.rpow_pos_of_pos hr _)),
      Real.mul_rpow hC₂.le (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (mul_pos hlam hC₁).le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le] at heq
    have hexp : (p - 1) * (mu - 1) + (n - 1 : ℕ) - 1 = (p - 1) * mu - p + (n - 1 : ℕ) := by ring
    have hcoeff : (p - 1) * (mu - 1) + (n - 1 : ℕ) = powerLawB p n mu := by
      dsimp only [powerLawB]; rw [hn1]; ring
    have hr_rhs : r ^ (n - 1 : ℕ) * (c₂ * r ^ m₂) * (C₂ ^ k₂ * r ^ (mu * k₂)) *
        ((lam * C₁) ^ k₃ * r ^ ((lam - 1) * k₃)) =
        c₂ * C₂ ^ k₂ * (lam * C₁) ^ k₃ * r ^ ((n - 1 : ℕ) + m₂ + mu * k₂ + (lam - 1) * k₃) := by
      rw [← Real.rpow_natCast r (n - 1), Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
      ring
    rw [hexp, hcoeff, hr_rhs] at heq
    linarith [show (mu * C₂) ^ (p - 1) * (powerLawB p n mu * r ^ ((p - 1) * mu - p + (n - 1 : ℕ))) =
        (mu * C₂) ^ (p - 1) * powerLawB p n mu * r ^ ((p - 1) * mu - p + (n - 1 : ℕ)) by ring]
  have hc_eq₁ : (lam * C₁) ^ (p - 1) * powerLawB p n lam = c₁ * C₂ ^ k₁ * (lam * C₁) ^ α := by
    simpa using eval_eq₁ 1 zero_lt_one
  have hc_eq₂ : (mu * C₂) ^ (p - 1) * powerLawB p n mu = c₂ * C₂ ^ k₂ * (lam * C₁) ^ k₃ := by
    simpa using eval_eq₂ 1 zero_lt_one
  have hc_pos₁ : 0 < c₁ * C₂ ^ k₁ * (lam * C₁) ^ α :=
    mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hC₂ _))
      (Real.rpow_pos_of_pos (mul_pos hlam hC₁) _)
  have hc_pos₂ : 0 < c₂ * C₂ ^ k₂ * (lam * C₁) ^ k₃ :=
    mul_pos (mul_pos hc₂ (Real.rpow_pos_of_pos hC₂ _))
      (Real.rpow_pos_of_pos (mul_pos hlam hC₁) _)
  have hexp_sys₁ : (p - 1 - α) * lam - k₁ * mu = p - α + m₁ := by
    have h2 := eval_eq₁ 2 zero_lt_two
    rw [hc_eq₁] at h2
    have hpow := mul_left_cancel₀ hc_pos₁.ne' h2
    have he := (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp hpow
    linarith
  have hexp_sys₂ : (p - 1 - k₂) * mu - k₃ * lam = p - k₃ + m₂ := by
    have h2 := eval_eq₂ 2 zero_lt_two
    rw [hc_eq₂] at h2
    have hpow := mul_left_cancel₀ hc_pos₂.ne' h2
    have he := (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp hpow
    linarith
  have hD_ne : couplingDet p α k₁ k₂ k₃ ≠ 0 := (couplingDet_pos hex).ne'
  have hlam_eq : lam = powerLawLambda p α m₁ m₂ k₁ k₂ k₃ := by
    dsimp only [powerLawLambda]
    rw [eq_div_iff hD_ne]
    dsimp only [couplingDet]
    linear_combination (p - 1 - k₂) * hexp_sys₁ + k₁ * hexp_sys₂
  have hmu_eq : mu = powerLawMu p α m₁ m₂ k₁ k₂ k₃ := by
    dsimp only [powerLawMu]
    rw [eq_div_iff hD_ne]
    dsimp only [couplingDet]
    linear_combination k₃ * hexp_sys₁ + (p - 1 - α) * hexp_sys₂
  refine ⟨hlam_eq, hmu_eq, ?_⟩
  subst hlam_eq hmu_eq
  set lam := powerLawLambda p α m₁ m₂ k₁ k₂ k₃
  set mu := powerLawMu p α m₁ m₂ k₁ k₂ k₃
  have hBlam := powerLawB_pos hp hn (one_lt_powerLawLambda hp hm₁ hm₂ hk₁ hk₃ hex)
  have hBmu := powerLawB_pos hp hn (one_lt_powerLawMu hp hm₁ hm₂ hk₁ hk₂ hk₃ hex)
  set Alam := c₁ / (mu ^ k₁ * powerLawB p n lam)
  set Amu := c₂ / (mu ^ k₂ * powerLawB p n mu)
  have hAlam : 0 < Alam :=
    div_pos hc₁ (mul_pos (Real.rpow_pos_of_pos hmu _) hBlam)
  have hAmu : 0 < Amu :=
    div_pos hc₂ (mul_pos (Real.rpow_pos_of_pos hmu _) hBmu)
  have hX_pos : 0 < lam * C₁ := mul_pos hlam hC₁
  have hY_pos : 0 < mu * C₂ := mul_pos hmu hC₂
  have hX_rel : (lam * C₁) ^ (p - 1 - α) = Alam * (mu * C₂) ^ k₁ := by
    have hsplit : (lam * C₁) ^ (p - 1) = (lam * C₁) ^ (p - 1 - α) * (lam * C₁) ^ α := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [hsplit] at hc_eq₁
    have h1 := mul_right_cancel₀ (Real.rpow_pos_of_pos hX_pos α).ne'
      (show (lam * C₁) ^ (p - 1 - α) * powerLawB p n lam * (lam * C₁) ^ α =
        (c₁ * C₂ ^ k₁) * (lam * C₁) ^ α by linarith)
    calc (lam * C₁) ^ (p - 1 - α)
        = ((lam * C₁) ^ (p - 1 - α) * powerLawB p n lam) / powerLawB p n lam :=
          (mul_div_cancel_right₀ _ hBlam.ne').symm
      _ = (c₁ * C₂ ^ k₁) / powerLawB p n lam := by rw [h1]
      _ = Alam * (mu * C₂) ^ k₁ := by
          dsimp only [Alam]
          rw [Real.mul_rpow hmu.le hC₂.le]
          field_simp [(Real.rpow_pos_of_pos hmu _).ne', hBlam.ne']
  have hY_rel : (mu * C₂) ^ (p - 1 - k₂) = Amu * (lam * C₁) ^ k₃ := by
    have hsplit : (mu * C₂) ^ (p - 1) = (mu * C₂) ^ (p - 1 - k₂) * (mu * C₂) ^ k₂ := by
      rw [← Real.rpow_add hY_pos]; congr 1; ring
    rw [hsplit] at hc_eq₂
    nth_rw 2 [Real.mul_rpow hmu.le hC₂.le] at hc_eq₂
    have h2 := mul_right_cancel₀ (Real.rpow_pos_of_pos hC₂ k₂).ne'
      (show ((mu * C₂) ^ (p - 1 - k₂) * (mu ^ k₂ * powerLawB p n mu)) * C₂ ^ k₂ =
        (c₂ * (lam * C₁) ^ k₃) * C₂ ^ k₂ by linarith)
    calc (mu * C₂) ^ (p - 1 - k₂)
        = ((mu * C₂) ^ (p - 1 - k₂) * (mu ^ k₂ * powerLawB p n mu)) /
            (mu ^ k₂ * powerLawB p n mu) :=
          (mul_div_cancel_right₀ _
            (mul_pos (Real.rpow_pos_of_pos hmu _) hBmu).ne').symm
      _ = (c₂ * (lam * C₁) ^ k₃) / (mu ^ k₂ * powerLawB p n mu) := by rw [h2]
      _ = Amu * (lam * C₁) ^ k₃ := by
          dsimp only [Amu]
          ring
  have hX_pow : (lam * C₁) ^ couplingDet p α k₁ k₂ k₃ = Alam ^ (p - 1 - k₂) * Amu ^ k₁ := by
    have h1 := congrArg (· ^ (p - 1 - k₂)) hX_rel
    rw [← Real.rpow_mul hX_pos.le,
      Real.mul_rpow hAlam.le (Real.rpow_nonneg hY_pos.le _),
      ← Real.rpow_mul hY_pos.le, mul_comm k₁ (p - 1 - k₂),
      Real.rpow_mul hY_pos.le, hY_rel,
      Real.mul_rpow hAmu.le (Real.rpow_nonneg hX_pos.le _),
      ← Real.rpow_mul hX_pos.le] at h1
    have hsplit : (lam * C₁) ^ ((p - 1 - α) * (p - 1 - k₂)) =
        (lam * C₁) ^ couplingDet p α k₁ k₂ k₃ * (lam * C₁) ^ (k₃ * k₁) := by
      rw [← Real.rpow_add hX_pos]
      congr 1; dsimp only [couplingDet]; ring
    rw [hsplit, ← mul_assoc] at h1
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos hX_pos _).ne' h1
  have hY_pow : (mu * C₂) ^ couplingDet p α k₁ k₂ k₃ = Amu ^ (p - 1 - α) * Alam ^ k₃ := by
    have h2 := congrArg (· ^ (p - 1 - α)) hY_rel
    rw [← Real.rpow_mul hY_pos.le,
      Real.mul_rpow hAmu.le (Real.rpow_nonneg hX_pos.le _),
      ← Real.rpow_mul hX_pos.le, mul_comm k₃ (p - 1 - α),
      Real.rpow_mul hX_pos.le, hX_rel,
      Real.mul_rpow hAlam.le (Real.rpow_nonneg hY_pos.le _),
      ← Real.rpow_mul hY_pos.le] at h2
    have hsplit : (mu * C₂) ^ ((p - 1 - k₂) * (p - 1 - α)) =
        (mu * C₂) ^ couplingDet p α k₁ k₂ k₃ * (mu * C₂) ^ (k₁ * k₃) := by
      rw [← Real.rpow_add hY_pos]
      congr 1; dsimp only [couplingDet]; ring
    rw [hsplit, ← mul_assoc] at h2
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos hY_pos _).ne' h2
  have hC₁_eq : C₁ = powerLawC₁ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n := by
    have h := congrArg (· ^ (1 / couplingDet p α k₁ k₂ k₃)) hX_pow
    rw [← Real.rpow_mul hX_pos.le, mul_one_div_cancel hD_ne, Real.rpow_one] at h
    dsimp only [powerLawC₁]
    rw [← h, mul_div_cancel_left₀ _ hlam.ne']
  have hC₂_eq : C₂ = powerLawC₂ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n := by
    have h := congrArg (· ^ (1 / couplingDet p α k₁ k₂ k₃)) hY_pow
    rw [← Real.rpow_mul hY_pos.le, mul_one_div_cancel hD_ne, Real.rpow_one] at h
    dsimp only [powerLawC₂]
    rw [← h, mul_div_cancel_left₀ _ hmu.ne']
  exact ⟨hC₁_eq, hC₂_eq⟩

/-- **Theorem 1.1(a)** (`\label{MainThm}`(a)): for any non-constant positive radial solution
$(u, v)$ of `\eqref{sys|1}` on the ball $B_R$ (`Ioo 0 R`), the four quotients
$u(r)/u_0(r)$, $v(r)/v_0(r)$, $u'(r)/u_0'(r)$, and $v'(r)/v_0'(r)$ are all strictly decreasing
on $(0, R)$, where $(u_0, v_0) = (C_\lambda r^\lambda, C_\mu r^\mu)$ is the unique power-law
solution of `\eqref{sys|2}`. -/
theorem main_theorem_ball {p α R c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    {g₁ g₂ g₃ u v : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (ha1 : HypA1 g₁ g₂ g₃) (ha2 : HypA2 g₁ g₂ g₃)
    (ha3 : HypA3 g₁ g₂ g₃ k₁ k₂ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃)
    (hsol : IsRadialSysSolution p n α
      (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂) g₁ g₂ g₃ (Ioo 0 R) u v)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0) :
    let u₀ := powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    let v₀ := powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    StrictAntiOn (quotientU u u₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientV v v₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientW u u₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientY v v₀) (Ioo 0 R) := by
  intro u₀ v₀
  obtain ⟨hb1, hb2, hb3, _, hb5⟩ := hypB_of_hypA hc₁ hc₂ hm₁ hm₂ ha1 ha2 ha3
  have hsol₀_global := powerLawProfile_isRadialSysSolution hp hn hc₁ hc₂ hm₁ hm₂
    ha3.k₁_nonneg ha3.k₂_nonneg ha3.k₃_nonneg hex
  have hsol₀ : IsRadialSysSolution p n α
      (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂)
      (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) (Ioo 0 R) u₀ v₀ :=
    { u_cont := hsol₀_global.u_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
        (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
      v_cont := hsol₀_global.v_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
        (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
      u_deriv_cont := hsol₀_global.u_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
        (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
      v_deriv_cont := hsol₀_global.v_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
        (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
      u_diff := hsol₀_global.u_diff.mono Ioo_subset_Ioi_self
      v_diff := hsol₀_global.v_diff.mono Ioo_subset_Ioi_self
      u_deriv_zero := hsol₀_global.u_deriv_zero
      v_deriv_zero := hsol₀_global.v_deriv_zero
      u_pos := fun s hs ↦ hsol₀_global.u_pos s hs.1
      v_pos := fun s hs ↦ hsol₀_global.v_pos s hs.1
      u_nontriv := fun s hs ↦ hsol₀_global.u_nontriv s hs.1
      v_nontriv := fun s hs ↦ hsol₀_global.v_nontriv s hs.1
      eq₁ := fun s hs ↦ hsol₀_global.eq₁ s hs.1
      eq₂ := fun s hs ↦ hsol₀_global.eq₂ s hs.1 }
  have horig := powerLawProfile_originDecay hp hn hc₁ hc₂ hm₁ hm₂
    ha3.k₁_nonneg ha3.k₂_nonneg ha3.k₃_nonneg hex
  exact monotonic_comparison hp hn hex.alpha_nonneg hR hb1 hb2 hb3 hb5 hsol hsol₀ hu0 hv0 horig

/-- **Theorem 1.1(b)** (`\label{MainThm}`(b)): for any non-constant positive global radial
solution $(u, v)$ of `\eqref{sys|1}` on $\mathbb{R}^n$ (`Ioi 0`),
$\lim_{r \to \infty} u(r)/u_0(r) = \lim_{r \to \infty} v(r)/v_0(r) =
\lim_{r \to \infty} u'(r)/u_0'(r) = \lim_{r \to \infty} v'(r)/v_0'(r) = 1$, where
$(u_0, v_0) = (C_\lambda r^\lambda, C_\mu r^\mu)$ is the unique power-law solution of
`\eqref{sys|2}`. -/
theorem main_theorem_entire {p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {n : ℕ}
    {g₁ g₂ g₃ u v : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (ha1 : HypA1 g₁ g₂ g₃) (ha2 : HypA2 g₁ g₂ g₃)
    (ha3 : HypA3 g₁ g₂ g₃ k₁ k₂ k₃)
    (hex : ExistenceCond p α k₁ k₂ k₃)
    (hsol : IsRadialSysSolution p n α
      (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂) g₁ g₂ g₃ (Ioi 0) u v)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0) :
    let u₀ := powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    let v₀ := powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n
    Tendsto (quotientU u u₀) atTop (𝓝 1) ∧
      Tendsto (quotientV v v₀) atTop (𝓝 1) ∧
      Tendsto (quotientW u u₀) atTop (𝓝 1) ∧
      Tendsto (quotientY v v₀) atTop (𝓝 1) := by
  intro u₀ v₀
  obtain ⟨hb1, hb2, hb3, hb4, _⟩ := hypB_of_hypA hc₁ hc₂ hm₁ hm₂ ha1 ha2 ha3
  have hsol₀ := powerLawProfile_isRadialSysSolution hp hn hc₁ hc₂ hm₁ hm₂
    ha3.k₁_nonneg ha3.k₂_nonneg ha3.k₃_nonneg hex
  have horig := powerLawProfile_originDecay hp hn hc₁ hc₂ hm₁ hm₂
    ha3.k₁_nonneg ha3.k₂_nonneg ha3.k₃_nonneg hex
  exact asymptotic_comparison hp hn hex.alpha_nonneg hb1 hb2 hb3 hb4 hsol hsol₀ hu0 hv0 horig

/-- Non-vacuity witness on the intended domain: for $p = 3, n = 3, \alpha = 0, c_1 = c_2 = 1,
m_1 = m_2 = 0, k_1 = k_2 = k_3 = 1$, the power-law profile $(u_0, v_0)$ is a genuine
non-constant global radial solution satisfying every hypothesis of Theorem 1.1. -/
theorem intended_domain_nonvacuous :
    let p : ℝ := 3
    let n : ℕ := 3
    let α : ℝ := 0
    let c₁ : ℝ := 1
    let c₂ : ℝ := 1
    let m₁ : ℝ := 0
    let m₂ : ℝ := 0
    let k₁ : ℝ := 1
    let k₂ : ℝ := 1
    let k₃ : ℝ := 1
    let g₁ : ℝ → ℝ := fun s ↦ s ^ k₁
    let g₂ : ℝ → ℝ := fun s ↦ s ^ k₂
    let g₃ : ℝ → ℝ := fun s ↦ s ^ k₃
    HypA1 g₁ g₂ g₃ ∧ HypA2 g₁ g₂ g₃ ∧ HypA3 g₁ g₂ g₃ k₁ k₂ k₃ ∧
      ExistenceCond p α k₁ k₂ k₃ ∧
      IsRadialSysSolution p n α
        (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂) g₁ g₂ g₃ (Ioi 0)
        (powerLawU₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n)
        (powerLawV₀ p α c₁ c₂ m₁ m₂ k₁ k₂ k₃ n) := by
  dsimp only
  have hex : ExistenceCond 3 0 1 1 1 := ⟨le_rfl, by norm_num, by norm_num⟩
  have hdiff1 : DifferentiableOn ℝ (fun s : ℝ ↦ s ^ (1 : ℝ)) (Ioi 0) := fun _ hs ↦
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).differentiableAt.differentiableWithinAt
  have ha1 : HypA1 (fun s : ℝ ↦ s ^ (1 : ℝ)) (fun s : ℝ ↦ s ^ (1 : ℝ))
      (fun s : ℝ ↦ s ^ (1 : ℝ)) :=
    { g₁_cont := (Real.continuous_rpow_const zero_le_one).continuousOn
      g₂_cont := (Real.continuous_rpow_const zero_le_one).continuousOn
      g₃_cont := (Real.continuous_rpow_const zero_le_one).continuousOn
      g₁_diff := hdiff1
      g₂_diff := hdiff1
      g₃_diff := hdiff1
      g₁_mono := fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy zero_le_one
      g₂_mono := fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy zero_le_one
      g₃_mono := fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy zero_le_one }
  have ha2 : HypA2 (fun s : ℝ ↦ s ^ (1 : ℝ)) (fun s : ℝ ↦ s ^ (1 : ℝ))
      (fun s : ℝ ↦ s ^ (1 : ℝ)) :=
    { g₁_pos := fun _ hs ↦ Real.rpow_pos_of_pos hs _
      g₂_pos := fun _ hs ↦ Real.rpow_pos_of_pos hs _
      g₃_pos := fun _ hs ↦ Real.rpow_pos_of_pos hs _
      g₁_strictMono := fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx.le hxy zero_lt_one
      g₂_strictMono := fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx.le hxy zero_lt_one }
  have ha3 : HypA3 (fun s : ℝ ↦ s ^ (1 : ℝ)) (fun s : ℝ ↦ s ^ (1 : ℝ))
      (fun s : ℝ ↦ s ^ (1 : ℝ)) 1 1 1 :=
    { k₁_nonneg := zero_le_one
      k₂_nonneg := zero_le_one
      k₃_nonneg := zero_le_one
      ratio₁_anti := fun _ hx _ hy _ ↦ by
        dsimp only; rw [div_self (Real.rpow_pos_of_pos hy _).ne',
          div_self (Real.rpow_pos_of_pos hx _).ne']
      ratio₂_anti := fun _ hx _ hy _ ↦ by
        dsimp only; rw [div_self (Real.rpow_pos_of_pos hy _).ne',
          div_self (Real.rpow_pos_of_pos hx _).ne']
      ratio₃_anti := fun _ hx _ hy _ ↦ by
        dsimp only; rw [div_self (Real.rpow_pos_of_pos hy _).ne',
          div_self (Real.rpow_pos_of_pos hx _).ne']
      ratio₁_tendsto := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [div_self (Real.rpow_pos_of_pos hs _).ne'])
      ratio₂_tendsto := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [div_self (Real.rpow_pos_of_pos hs _).ne'])
      ratio₃_tendsto := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [div_self (Real.rpow_pos_of_pos hs _).ne']) }
  exact ⟨ha1, ha2, ha3, hex,
    powerLawProfile_isRadialSysSolution (by norm_num) (by omega)
      zero_lt_one zero_lt_one le_rfl le_rfl zero_le_one zero_le_one zero_le_one hex⟩

/-- Counterexample illustrating why non-constancy of the individual component $u$ ($u(0) < u(r)$)
is essential when $\alpha > 0$ and $g_3(0) > 0$: for $p = 2, n = 2, \alpha = 1, f_1(r) = 1,
f_2(r) = 4, g_1(s) = s + 1, g_2(s) = 1, g_3(s) = s + 1$, the pair $(u(r), v(r)) = (1, r^2 + 1)$
satisfies the radial ODE system `\eqref{sysrad1}` on $(0, R)$ with $u > 0, v > 0$, $(u, v)$
non-constant as a pair, and $u'(0) = v'(0) = 0$, yet $u'(r) = 0$ identically on $(0, R)$ so $u$
is not strictly increasing and $u'(r)/u_0'(r) = 0$ does not converge to $1$. -/
theorem erratum_flat_u_counterexample {R : ℝ} (_hR : 0 < R) :
    let p : ℝ := 2
    let n : ℕ := 2
    let α : ℝ := 1
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let f₂ : ℝ → ℝ := fun _ ↦ 4
    let g₁ : ℝ → ℝ := fun s ↦ s + 1
    let g₂ : ℝ → ℝ := fun _ ↦ 1
    let g₃ : ℝ → ℝ := fun s ↦ s + 1
    let u : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun r ↦ r ^ 2 + 1
    HypB1 f₁ f₂ g₁ g₂ g₃ g₁ g₂ g₃ ∧
      (∀ r ∈ Ioo 0 R, 0 < u r ∧ 0 < v r) ∧
      deriv u 0 = 0 ∧ deriv v 0 = 0 ∧
      (∀ r ∈ Ioo 0 R,
        HasDerivAt (fun s ↦ s ^ (n - 1) * deriv u s * |deriv u s| ^ (p - 2))
          (r ^ (n - 1) * f₁ r * g₁ (v r) * |deriv u r| ^ α) r) ∧
      (∀ r ∈ Ioo 0 R,
        HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v s * |deriv v s| ^ (p - 2))
          (r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ |deriv u r|) r) ∧
      (∀ r ∈ Ioo 0 R, deriv u r = 0) := by
  dsimp only
  have hb1 : HypB1 (fun _ : ℝ ↦ 1) (fun _ : ℝ ↦ 4) (fun s : ℝ ↦ s + 1) (fun _ : ℝ ↦ 1)
      (fun s : ℝ ↦ s + 1) (fun s : ℝ ↦ s + 1) (fun _ : ℝ ↦ 1) (fun s : ℝ ↦ s + 1) :=
    { f₁_cont := continuousOn_const
      f₂_cont := continuousOn_const
      g₁_cont := (continuous_id.add continuous_const).continuousOn
      g₂_cont := continuousOn_const
      g₃_cont := (continuous_id.add continuous_const).continuousOn
      h₁_cont := (continuous_id.add continuous_const).continuousOn
      h₂_cont := continuousOn_const
      h₃_cont := (continuous_id.add continuous_const).continuousOn
      f₁_mono := fun _ _ _ _ _ ↦ le_rfl
      f₂_mono := fun _ _ _ _ _ ↦ le_rfl
      g₁_mono := fun _ _ _ _ hxy ↦ add_le_add_left hxy 1
      g₂_mono := fun _ _ _ _ _ ↦ le_rfl
      g₃_mono := fun _ _ _ _ hxy ↦ add_le_add_left hxy 1
      h₁_mono := fun _ _ _ _ hxy ↦ add_le_add_left hxy 1
      h₂_mono := fun _ _ _ _ _ ↦ le_rfl
      h₃_mono := fun _ _ _ _ hxy ↦ add_le_add_left hxy 1
      f₁_pos := fun _ _ ↦ zero_lt_one
      f₂_pos := fun _ _ ↦ by norm_num
      g₁_pos := fun _ hs ↦ by linarith [mem_Ioi.mp hs]
      g₂_pos := fun _ _ ↦ zero_lt_one
      g₃_pos := fun _ hs ↦ by linarith [mem_Ioi.mp hs]
      h₁_pos := fun _ hs ↦ by linarith [mem_Ioi.mp hs]
      h₂_pos := fun _ _ ↦ zero_lt_one
      h₃_pos := fun _ hs ↦ by linarith [mem_Ioi.mp hs] }
  have hdu : ∀ r : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) r = 0 := fun r ↦ deriv_const r 1
  have hdv : ∀ r : ℝ, deriv (fun s : ℝ ↦ s ^ 2 + 1) r = 2 * r := fun r ↦ by
    rw [((hasDerivAt_pow 2 r).add_const (1 : ℝ)).deriv]
    simp
  refine ⟨hb1, fun r hr ↦ ⟨zero_lt_one, by nlinarith [hr.1]⟩, hdu 0, ?_, ?_, ?_, fun r _ ↦ hdu r⟩
  · simp [hdv 0]
  · intro r _
    have h_eq : (fun s : ℝ ↦ s ^ (2 - 1) * deriv (fun _ : ℝ ↦ (1 : ℝ)) s *
        |deriv (fun _ : ℝ ↦ (1 : ℝ)) s| ^ ((2 : ℝ) - 2)) = fun _ ↦ 0 := by
      ext s; simp [hdu s]
    rw [h_eq]
    simpa [hdu r] using hasDerivAt_const r (0 : ℝ)
  · intro r _
    have h_eq : (fun s : ℝ ↦ s ^ (2 - 1) * deriv (fun t : ℝ ↦ t ^ 2 + 1) s *
        |deriv (fun t : ℝ ↦ t ^ 2 + 1) s| ^ ((2 : ℝ) - 2)) = fun s ↦ 2 * s ^ 2 := by
      ext s; simp [hdv s]; ring
    rw [h_eq]
    rw [hdu r, abs_zero, zero_add]
    exact ((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).congr_deriv (by simp; ring)

end Papers.arxiv_2307_00585

end
