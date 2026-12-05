module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive Parameters, Energy Coercivity, and Stability Numbers

This module formalizes the physical parameters, positive-definiteness conditions, energy
quadratic-form coercivity, and stability numbers $\chi_0, \chi_1$ for the one-dimensional
double-porous elastic system with visco-porous dampings studied by Keddi, Nemsi, and Fareh
(`arXiv:2307.12690`).

## Main declarations

* `DoublePorousParams`: bundled constitutive, inertial, coupling, and damping parameters
  satisfying all standing hypotheses of Section 1–2 (`ρ, κ₁, κ₂ > 0`, Sylvester positive
  definiteness of the $5 \times 5$ constitutive matrix `A`, nonzero coupling `(b, d) ≠ (0, 0)`,
  and positive definite damping `τ₁ > 0`, `4 τ₁ τ₄ > (τ₂ + τ₃)²`).
* `DoublePorousParams.exists_eps_coercive`: Remark `Rk1` — existence of a positive constant
  `ε > 0` yielding coercive lower bounds for both the potential energy quadratic form and the
  visco-porous damping quadratic form.
* `DoublePorousParams.chi0`, `DoublePorousParams.chi1`, `DoublePorousParams.IsStableRegime`,
  `DoublePorousParams.IsEqualWaveSpeedUncoupled`: the stability numbers $\chi_0$ and $\chi_1$
  of Section 3 and the exact algebraic characterization of wave-speed matching.
* `DoublePorousParams.standardWitness` and `DoublePorousParams.equalWaveSpeedWitness`: concrete
  non-degenerate parameter sets witnessing the stable regime and the degenerate equal-wave-speed
  regime (`χ₀ = χ₁ = 0` with `β = 0`, `μ κ₁ / ρ = α`, `μ κ₂ / ρ = γ`).

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 1 — `DoublePorousParams`,
    `DoublePorousParams.exists_eps_coercive`, `DoublePorousParams.damping_quad_lower_bound`.
  - Section 2 — `DoublePorousParams.tau1_pos`, `DoublePorousParams.damping_det_pos`.
  - Section 3 — `DoublePorousParams.chi0`, `DoublePorousParams.chi1`,
    `DoublePorousParams.isStableRegime_or_equalWaveSpeed_iff_exists_multipliers`.
  - Section 4 (Case 2 classification) — `DoublePorousParams.case_zero_zero_branch`.

## Formalization Notes

* In Remark 3 (`\label{H'}`, lines 879–905), the paper states that `χ₀ = 0 ∧ χ₁ ≠ 0` is
  equivalent to the existence of nonzero multipliers `σ, ω ∈ ℝ*` satisfying the wave-speed
  ratios; in fact, for `β ≠ 0` (covering `0 < β` from line 270) one also needs `b σ + d ω ≠ 0`
  (to exclude `χ₀ = χ₁ = 0`), while at `β = 0` (allowed in line 265 and Remark 3 line 898) when
  `μ κ₁ / ρ = α` and `μ κ₂ / ρ = γ`, `χ₀ = χ₁ = 0` yet exponential decay still holds with
  `(σ, ω) = (b, d)`. `isStableRegime_or_equalWaveSpeed_iff_exists_multipliers` records the exact
  equivalence.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

/-- Physical parameters for the 1D double-porous elastic system with visco-porous dampings,
satisfying all standing positivity, Sylvester positive-definiteness, coupling (`(b, d) ≠ (0,
0)`), and damping hypotheses. -/
@[ext]
structure DoublePorousParams where
  /-- Mass density `ρ > 0`. -/
  rho : ℝ
  /-- First equilibrated inertia `κ₁ > 0`. -/
  kappa1 : ℝ
  /-- Second equilibrated inertia `κ₂ > 0`. -/
  kappa2 : ℝ
  /-- Elastic stiffness `μ > 0`. -/
  mu : ℝ
  /-- First porous gradient stiffness `α > 0`. -/
  alpha : ℝ
  /-- Cross porous gradient stiffness `β ∈ ℝ`. -/
  beta : ℝ
  /-- Second porous gradient stiffness `γ > 0`. -/
  gamma : ℝ
  /-- First porous zero-order stiffness `α₁ > 0`. -/
  alpha1 : ℝ
  /-- Second porous zero-order stiffness `α₂ > 0`. -/
  alpha2 : ℝ
  /-- Cross porous zero-order stiffness `α₃ ∈ ℝ`. -/
  alpha3 : ℝ
  /-- First elastic-porous coupling `b ∈ ℝ`. -/
  b : ℝ
  /-- Second elastic-porous coupling `d ∈ ℝ`. -/
  d : ℝ
  /-- Direct damping on first porous equation `τ₁ > 0`. -/
  tau1 : ℝ
  /-- Cross damping of `ψ_t` in first porous equation `τ₂ ∈ ℝ`. -/
  tau2 : ℝ
  /-- Cross damping of `φ_t` in second porous equation `τ₃ ∈ ℝ`. -/
  tau3 : ℝ
  /-- Direct damping on second porous equation `τ₄ > 0`. -/
  tau4 : ℝ
  /-- Positivity of mass density `ρ`. -/
  rho_pos : 0 < rho
  /-- Positivity of first equilibrated inertia `κ₁`. -/
  kappa1_pos : 0 < kappa1
  /-- Positivity of second equilibrated inertia `κ₂`. -/
  kappa2_pos : 0 < kappa2
  /-- Positivity of elastic stiffness `μ`. -/
  mu_pos : 0 < mu
  /-- Positivity of `α`. -/
  alpha_pos : 0 < alpha
  /-- Positivity of `γ`. -/
  gamma_pos : 0 < gamma
  /-- Positivity of `α₁`. -/
  alpha1_pos : 0 < alpha1
  /-- Positivity of `α₂`. -/
  alpha2_pos : 0 < alpha2
  /-- Sylvester `2 × 2` minor condition `α₁ μ - b² > 0`. -/
  minor_alpha1_mu : 0 < alpha1 * mu - b ^ 2
  /-- Sylvester `3 × 3` Schur minor condition. -/
  minor_schur_pos :
    0 < (alpha1 - b ^ 2 / mu) * (alpha2 - d ^ 2 / mu) - (alpha3 - b * d / mu) ^ 2
  /-- Sylvester `2 × 2` minor condition `α γ - β² > 0`. -/
  minor_alpha_gamma : 0 < alpha * gamma - beta ^ 2
  /-- Non-degeneracy of elastic-porous coupling `(b, d) ≠ (0, 0)`. -/
  coupling_ne_zero : b ≠ 0 ∨ d ≠ 0
  /-- Positivity of primary porous damping `τ₁ > 0`. -/
  tau1_pos : 0 < tau1
  /-- Positive definiteness of the symmetric damping matrix `4 τ₁ τ₄ > (τ₂ + τ₃)²`. -/
  damping_det_pos : (tau2 + tau3) ^ 2 < 4 * tau1 * tau4

namespace DoublePorousParams

variable (p : DoublePorousParams)

/-- Positivity of `τ₄`, deduced from `τ₁ > 0` and `4 τ₁ τ₄ > (τ₂ + τ₃)² ≥ 0`. -/
theorem tau4_pos : 0 < p.tau4 := by
  have h1 : 0 < 4 * p.tau1 * p.tau4 := lt_of_le_of_lt (sq_nonneg _) p.damping_det_pos
  have h2 : 0 < 4 * p.tau1 := by linarith [p.tau1_pos]
  nlinarith

/-- Positivity of the Schur complement `α₁ - b² / μ > 0`. -/
theorem schur1_pos : 0 < p.alpha1 - p.b ^ 2 / p.mu := by
  have hmu := p.mu_pos
  rw [sub_pos, div_lt_iff₀ hmu]
  linarith [p.minor_alpha1_mu]

/-- Positivity of the Schur complement `α₂ - d² / μ > 0`. -/
theorem schur2_pos : 0 < p.alpha2 - p.d ^ 2 / p.mu := by
  have h1 := p.schur1_pos
  have h2 : 0 < (p.alpha1 - p.b ^ 2 / p.mu) * (p.alpha2 - p.d ^ 2 / p.mu) := by
    linarith [p.minor_schur_pos, sq_nonneg (p.alpha3 - p.b * p.d / p.mu)]
  nlinarith

/-- Sylvester minor `α₂ μ - d² > 0`. -/
theorem minor_alpha2_mu : 0 < p.alpha2 * p.mu - p.d ^ 2 := by
  have h := p.schur2_pos
  rw [sub_pos, div_lt_iff₀ p.mu_pos] at h
  linarith

/-- Sylvester minor `α₁ α₂ - α₃² > 0`. -/
theorem minor_alpha1_alpha2 : 0 < p.alpha1 * p.alpha2 - p.alpha3 ^ 2 := by
  have hmu := p.mu_pos
  have hschur := p.minor_schur_pos
  have hid : p.mu * ((p.alpha1 - p.b ^ 2 / p.mu) * (p.alpha2 - p.d ^ 2 / p.mu) -
      (p.alpha3 - p.b * p.d / p.mu) ^ 2) =
      (p.alpha1 * p.alpha2 - p.alpha3 ^ 2) * p.mu -
        (p.alpha1 * p.d ^ 2 - 2 * p.alpha3 * p.b * p.d + p.alpha2 * p.b ^ 2) := by
    field_simp
    ring
  have hsplit : (p.alpha1 * p.mu - p.b ^ 2) *
      (p.alpha1 * p.d ^ 2 - 2 * p.alpha3 * p.b * p.d + p.alpha2 * p.b ^ 2) =
      p.mu * (p.alpha1 * p.d - p.alpha3 * p.b) ^ 2 +
        p.b ^ 2 * p.mu * ((p.alpha1 - p.b ^ 2 / p.mu) * (p.alpha2 - p.d ^ 2 / p.mu) -
          (p.alpha3 - p.b * p.d / p.mu) ^ 2) := by
    field_simp
    ring
  have hquad : 0 ≤ p.alpha1 * p.d ^ 2 - 2 * p.alpha3 * p.b * p.d + p.alpha2 * p.b ^ 2 := by
    have h1 : 0 < p.alpha1 * p.mu - p.b ^ 2 := p.minor_alpha1_mu
    have h2 : 0 ≤ p.mu * (p.alpha1 * p.d - p.alpha3 * p.b) ^ 2 := by positivity
    have h3 : 0 ≤ p.b ^ 2 * p.mu * ((p.alpha1 - p.b ^ 2 / p.mu) * (p.alpha2 - p.d ^ 2 / p.mu) -
        (p.alpha3 - p.b * p.d / p.mu) ^ 2) := by positivity
    nlinarith
  have hpos : 0 < p.mu * ((p.alpha1 - p.b ^ 2 / p.mu) * (p.alpha2 - p.d ^ 2 / p.mu) -
      (p.alpha3 - p.b * p.d / p.mu) ^ 2) := mul_pos hmu hschur
  nlinarith

/-- Exact gradient-part potential decomposition from Remark `Rk1`:
`α x² + γ y² + 2 β x y ≥ (1/2) (α - β²/γ) x² + (1/2) (γ - β²/α) y²`. -/
theorem grad_potential_lower_bound (x y : ℝ) :
    (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) * x ^ 2 +
      (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) * y ^ 2 ≤
      p.alpha * x ^ 2 + p.gamma * y ^ 2 + 2 * p.beta * x * y := by
  have ha := p.alpha_pos
  have hg := p.gamma_pos
  have hid : p.alpha * x ^ 2 + p.gamma * y ^ 2 + 2 * p.beta * x * y -
      ((1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) * x ^ 2 +
        (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) * y ^ 2) =
      (p.alpha / 2) * (x + (p.beta / p.alpha) * y) ^ 2 +
        (p.gamma / 2) * (y + (p.beta / p.gamma) * x) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (p.alpha / 2) * (x + (p.beta / p.alpha) * y) ^ 2 +
      (p.gamma / 2) * (y + (p.beta / p.gamma) * x) ^ 2 := by
    positivity
  linarith

private lemma schur2_shift_nonneg {s1 s2 s3 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hdet : 0 < s1 * s2 - s3 ^ 2) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ phi psi : ℝ,
      eta * (phi ^ 2 + psi ^ 2) ≤ s1 * phi ^ 2 + 2 * s3 * phi * psi + s2 * psi ^ 2 := by
  set eta : ℝ := min (s1 / 2) ((s1 * s2 - s3 ^ 2) / (2 * (s1 + s2 + 1)))
  have heta : 0 < eta := lt_min (by positivity) (by positivity)
  have heta_s1 : eta ≤ s1 / 2 := min_le_left _ _
  have heta_det : eta ≤ (s1 * s2 - s3 ^ 2) / (2 * (s1 + s2 + 1)) := min_le_right _ _
  have hs1' : 0 < s1 - eta := by linarith
  have hdet' : 0 < (s1 - eta) * (s2 - eta) - s3 ^ 2 := by
    have hmul : eta * (s1 + s2 + 1) ≤ (s1 * s2 - s3 ^ 2) / 2 := by
      have hpos : 0 < 2 * (s1 + s2 + 1) := by positivity
      rw [le_div_iff₀ hpos] at heta_det
      linarith
    have hsq : 0 ≤ eta ^ 2 := sq_nonneg eta
    nlinarith
  refine ⟨eta, heta, fun phi psi ↦ ?_⟩
  have hquad2 : 0 ≤ (s1 - eta) * phi ^ 2 + 2 * s3 * phi * psi + (s2 - eta) * psi ^ 2 := by
    have hid2 : (s1 - eta) * ((s1 - eta) * phi ^ 2 + 2 * s3 * phi * psi + (s2 - eta) * psi ^ 2) =
        ((s1 - eta) * phi + s3 * psi) ^ 2 + ((s1 - eta) * (s2 - eta) - s3 ^ 2) * psi ^ 2 := by
      ring
    nlinarith [sq_nonneg ((s1 - eta) * phi + s3 * psi), sq_nonneg psi]
  linarith

private lemma schur3_shift_bound {mu b d eta delta : ℝ} (hmu : 0 < mu)
    (hdelta : 0 < delta) (hdelta_mu : delta ≤ mu / 2)
    (hK : delta * (2 * (b ^ 2 + d ^ 2) / mu ^ 2) ≤ eta / 2) (phi psi : ℝ) :
    (b ^ 2 / (mu - delta) - b ^ 2 / mu) * phi ^ 2 +
      (d ^ 2 / (mu - delta) - d ^ 2 / mu) * psi ^ 2 +
      (2 * b * d / (mu - delta) - 2 * b * d / mu) * phi * psi ≤
      (eta / 2) * (phi ^ 2 + psi ^ 2) := by
  have hsub : 0 < mu - delta := by linarith
  have hsub_ne : mu - delta ≠ 0 := hsub.ne'
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hident :
      (b ^ 2 / (mu - delta) - b ^ 2 / mu) * phi ^ 2 +
        (d ^ 2 / (mu - delta) - d ^ 2 / mu) * psi ^ 2 +
        (2 * b * d / (mu - delta) - 2 * b * d / mu) * phi * psi =
      (delta * (b ^ 2 * phi ^ 2 + d ^ 2 * psi ^ 2 + 2 * b * d * phi * psi)) /
        ((mu - delta) * mu) := by
    field_simp
    ring
  rw [hident]
  have hnum : delta * (b ^ 2 * phi ^ 2 + d ^ 2 * psi ^ 2 + 2 * b * d * phi * psi) ≤
      delta * (b ^ 2 + d ^ 2) * (phi ^ 2 + psi ^ 2) := by
    have hdiff : delta * (b ^ 2 + d ^ 2) * (phi ^ 2 + psi ^ 2) -
        delta * (b ^ 2 * phi ^ 2 + d ^ 2 * psi ^ 2 + 2 * b * d * phi * psi) =
        delta * (b * psi - d * phi) ^ 2 := by ring
    have hnn : 0 ≤ delta * (b * psi - d * phi) ^ 2 := by positivity
    linarith
  have hden : mu ^ 2 / 2 ≤ (mu - delta) * mu := by nlinarith
  have hdiv1 : (delta * (b ^ 2 * phi ^ 2 + d ^ 2 * psi ^ 2 + 2 * b * d * phi * psi)) /
      ((mu - delta) * mu) ≤
      (delta * (b ^ 2 + d ^ 2) * (phi ^ 2 + psi ^ 2)) / (mu ^ 2 / 2) :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hdiv2 : (delta * (b ^ 2 + d ^ 2) * (phi ^ 2 + psi ^ 2)) / (mu ^ 2 / 2) =
      (delta * (2 * (b ^ 2 + d ^ 2) / mu ^ 2)) * (phi ^ 2 + psi ^ 2) := by
    have hmu2 : mu ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hdiv2] at hdiv1
  exact hdiv1.trans (mul_le_mul_of_nonneg_right hK (by positivity))

/-- Pointwise lower bound on the $3 \times 3$ zero-order/coupling quadratic form.
There exists `ε > 0` such that
`ε (u_x² + φ² + ψ²) ≤ μ u_x² + α₁ φ² + α₂ ψ² + 2 b u_x φ + 2 d u_x ψ + 2 α₃ φ ψ`. -/
theorem exists_eps_coercive :
    ∃ eps : ℝ, 0 < eps ∧ ∀ ux phi psi : ℝ,
      eps * (ux ^ 2 + phi ^ 2 + psi ^ 2) ≤
        p.mu * ux ^ 2 + p.alpha1 * phi ^ 2 + p.alpha2 * psi ^ 2 +
          2 * p.b * ux * phi + 2 * p.d * ux * psi + 2 * p.alpha3 * phi * psi := by
  obtain ⟨eta, heta, hquad⟩ :=
    schur2_shift_nonneg p.schur1_pos p.schur2_pos p.minor_schur_pos
  have hmu := p.mu_pos
  let K : ℝ := 2 * (2 * (p.b ^ 2 + p.d ^ 2) / p.mu ^ 2 + 1)
  let delta : ℝ := min (p.mu / 2) (eta / K)
  have hdelta : 0 < delta := lt_min (by positivity) (by positivity)
  have hdelta_mu : delta ≤ p.mu / 2 := min_le_left _ _
  have hdelta_eta : delta ≤ eta / K := min_le_right _ _
  have hK_pos : 0 < K := by positivity
  have hdK : delta * K ≤ eta := (le_div_iff₀ hK_pos).mp hdelta_eta
  have hK_bound : delta * (2 * (p.b ^ 2 + p.d ^ 2) / p.mu ^ 2) ≤ eta / 2 := by
    have hK_exp : delta * K =
        2 * (delta * (2 * (p.b ^ 2 + p.d ^ 2) / p.mu ^ 2)) + 2 * delta := by
      dsimp only [K]; ring
    linarith [hdelta]
  have hmu_sub_pos : 0 < p.mu - delta := by linarith
  refine ⟨min delta (eta / 2), lt_min hdelta (by positivity), fun ux phi psi ↦ ?_⟩
  have hshift := schur3_shift_bound hmu hdelta hdelta_mu hK_bound phi psi
  have hquad_pp := hquad phi psi
  have hid3 : p.mu * ux ^ 2 + p.alpha1 * phi ^ 2 + p.alpha2 * psi ^ 2 +
      2 * p.b * ux * phi + 2 * p.d * ux * psi + 2 * p.alpha3 * phi * psi =
      delta * ux ^ 2 +
        (p.mu - delta) * (ux + (p.b / (p.mu - delta)) * phi + (p.d / (p.mu - delta)) * psi) ^ 2 +
        ((p.alpha1 - p.b ^ 2 / p.mu) * phi ^ 2 +
          2 * (p.alpha3 - p.b * p.d / p.mu) * phi * psi +
          (p.alpha2 - p.d ^ 2 / p.mu) * psi ^ 2) -
        ((p.b ^ 2 / (p.mu - delta) - p.b ^ 2 / p.mu) * phi ^ 2 +
          (p.d ^ 2 / (p.mu - delta) - p.d ^ 2 / p.mu) * psi ^ 2 +
          (2 * p.b * p.d / (p.mu - delta) - 2 * p.b * p.d / p.mu) * phi * psi) := by
    have hne : p.mu - delta ≠ 0 := hmu_sub_pos.ne'
    field_simp
    ring
  have hsq_term : 0 ≤ (p.mu - delta) *
      (ux + (p.b / (p.mu - delta)) * phi + (p.d / (p.mu - delta)) * psi) ^ 2 := by
    positivity
  have hmin1 : min delta (eta / 2) * ux ^ 2 ≤ delta * ux ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ux)
  have hmin2 : min delta (eta / 2) * (phi ^ 2 + psi ^ 2) ≤ (eta / 2) * (phi ^ 2 + psi ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  linarith

/-- Coercivity of the visco-porous damping quadratic form:
there exists `c_τ > 0` such that `c_τ (x² + y²) ≤ τ₁ x² + (τ₂ + τ₃) x y + τ₄ y²`. -/
theorem damping_quad_lower_bound :
    ∃ cTau : ℝ, 0 < cTau ∧ ∀ x y : ℝ,
      cTau * (x ^ 2 + y ^ 2) ≤ p.tau1 * x ^ 2 + (p.tau2 + p.tau3) * x * y + p.tau4 * y ^ 2 := by
  have ht1 := p.tau1_pos
  have ht4 := p.tau4_pos
  have hdet := p.damping_det_pos
  set c1 : ℝ := (1 / 2) * (p.tau1 - (p.tau2 + p.tau3) ^ 2 / (4 * p.tau4))
  set c2 : ℝ := (1 / 2) * (p.tau4 - (p.tau2 + p.tau3) ^ 2 / (4 * p.tau1))
  have hc1 : 0 < c1 := by
    dsimp only [c1]
    have h4t4 : 0 < 4 * p.tau4 := by positivity
    rw [mul_pos_iff_of_pos_left (by norm_num), sub_pos, div_lt_iff₀ h4t4]
    linarith
  have hc2 : 0 < c2 := by
    dsimp only [c2]
    have h4t1 : 0 < 4 * p.tau1 := by positivity
    rw [mul_pos_iff_of_pos_left (by norm_num), sub_pos, div_lt_iff₀ h4t1]
    linarith
  refine ⟨min c1 c2, lt_min hc1 hc2, fun x y ↦ ?_⟩
  have hid : p.tau1 * x ^ 2 + (p.tau2 + p.tau3) * x * y + p.tau4 * y ^ 2 -
      (c1 * x ^ 2 + c2 * y ^ 2) =
      (p.tau1 / 2) * (x + ((p.tau2 + p.tau3) / (2 * p.tau1)) * y) ^ 2 +
        (p.tau4 / 2) * (y + ((p.tau2 + p.tau3) / (2 * p.tau4)) * x) ^ 2 := by
    dsimp only [c1, c2]
    field_simp
    ring
  have hnn : 0 ≤ (p.tau1 / 2) * (x + ((p.tau2 + p.tau3) / (2 * p.tau1)) * y) ^ 2 +
      (p.tau4 / 2) * (y + ((p.tau2 + p.tau3) / (2 * p.tau4)) * x) ^ 2 := by
    positivity
  nlinarith [min_le_left c1 c2, min_le_right c1 c2, sq_nonneg x, sq_nonneg y]

/-- First stability number `χ₀ = (μ κ₁ / ρ - α) (μ κ₂ / ρ - γ) - β²` (Section 3). -/
def chi0 : ℝ :=
  (p.mu * p.kappa1 / p.rho - p.alpha) * (p.mu * p.kappa2 / p.rho - p.gamma) - p.beta ^ 2

/-- Second stability number
`χ₁ = d² (μ κ₁ / ρ - α) + b² (μ κ₂ / ρ - γ) + 2 b d β` (Section 3). -/
def chi1 : ℝ :=
  p.d ^ 2 * (p.mu * p.kappa1 / p.rho - p.alpha) +
    p.b ^ 2 * (p.mu * p.kappa2 / p.rho - p.gamma) + 2 * p.b * p.d * p.beta

/-- The paper's primary exponential stability regime `χ₀ = 0 ∧ χ₁ ≠ 0`. -/
def IsStableRegime : Prop :=
  p.chi0 = 0 ∧ p.chi1 ≠ 0

/-- The degenerate equal-wave-speed uncoupled-second-derivative regime
`β = 0 ∧ μ κ₁ / ρ = α ∧ μ κ₂ / ρ = γ`, where `χ₀ = 0` and `χ₁ = 0` simultaneously yet
exponential stability still holds. -/
def IsEqualWaveSpeedUncoupled : Prop :=
  p.beta = 0 ∧ p.mu * p.kappa1 / p.rho = p.alpha ∧ p.mu * p.kappa2 / p.rho = p.gamma

/-- Defining formula for `chi0`. -/
theorem chi0_def :
    p.chi0 = (p.mu * p.kappa1 / p.rho - p.alpha) * (p.mu * p.kappa2 / p.rho - p.gamma) -
      p.beta ^ 2 := by
  rfl

/-- Defining formula for `chi1`. -/
theorem chi1_def :
    p.chi1 = p.d ^ 2 * (p.mu * p.kappa1 / p.rho - p.alpha) +
      p.b ^ 2 * (p.mu * p.kappa2 / p.rho - p.gamma) + 2 * p.b * p.d * p.beta := by
  rfl

/-- Characterization of `IsStableRegime` as `chi0 = 0 ∧ chi1 ≠ 0`. -/
theorem isStableRegime_iff : p.IsStableRegime ↔ p.chi0 = 0 ∧ p.chi1 ≠ 0 := by
  rfl

/-- Characterization of `IsEqualWaveSpeedUncoupled`. -/
theorem isEqualWaveSpeedUncoupled_iff :
    p.IsEqualWaveSpeedUncoupled ↔
      p.beta = 0 ∧ p.mu * p.kappa1 / p.rho = p.alpha ∧ p.mu * p.kappa2 / p.rho = p.gamma := by
  rfl

/-- In the degenerate equal-wave-speed regime, both `χ₀ = 0` and `χ₁ = 0`. -/
theorem IsEqualWaveSpeedUncoupled.chi0_eq_zero_and_chi1_eq_zero
    (h : p.IsEqualWaveSpeedUncoupled) : p.chi0 = 0 ∧ p.chi1 = 0 := by
  rcases h with ⟨hb, h1, h2⟩
  simp [chi0, chi1, hb, h1, h2]

/-- Exact characterization of the wave-speed matching multipliers `(σ, ω)`:
there exist `σ, ω ∈ ℝ` with `b σ + d ω ≠ 0`, `μ σ κ₁ / ρ = σ α + ω β`, and
`μ ω κ₂ / ρ = σ β + ω γ` if and only if either `IsStableRegime` (`χ₀ = 0 ∧ χ₁ ≠ 0`) or
`IsEqualWaveSpeedUncoupled` (`β = 0 ∧ μ κ₁ / ρ = α ∧ μ κ₂ / ρ = γ`). -/
theorem isStableRegime_or_equalWaveSpeed_iff_exists_multipliers :
    (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled) ↔
      ∃ sigma omega : ℝ, p.b * sigma + p.d * omega ≠ 0 ∧
        p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta ∧
        p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma := by
  set p1 : ℝ := p.mu * p.kappa1 / p.rho - p.alpha
  set p2 : ℝ := p.mu * p.kappa2 / p.rho - p.gamma
  have hrho : p.rho ≠ 0 := p.rho_pos.ne'
  have hmatch1 : ∀ sigma omega : ℝ,
      p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta ↔
        p1 * sigma = omega * p.beta := by
    intro sigma omega
    dsimp only [p1]
    constructor <;> intro h
    · have h' : p.mu * sigma * p.kappa1 = (sigma * p.alpha + omega * p.beta) * p.rho :=
        (div_eq_iff hrho).mp h
      calc
        (p.mu * p.kappa1 / p.rho - p.alpha) * sigma
            = (p.mu * sigma * p.kappa1) / p.rho - sigma * p.alpha := by ring
        _ = ((sigma * p.alpha + omega * p.beta) * p.rho) / p.rho - sigma * p.alpha := by rw [h']
        _ = omega * p.beta := by field_simp; ring
    · rw [div_eq_iff hrho]
      have h' : p.mu * p.kappa1 - p.alpha * p.rho = p1 * p.rho := by
        dsimp only [p1]; field_simp
      calc
        p.mu * sigma * p.kappa1 = (p.mu * p.kappa1 - p.alpha * p.rho) * sigma +
            sigma * p.alpha * p.rho := by ring
        _ = (p1 * sigma) * p.rho + sigma * p.alpha * p.rho := by rw [h']; ring
        _ = (omega * p.beta) * p.rho + sigma * p.alpha * p.rho := by rw [h]
        _ = (sigma * p.alpha + omega * p.beta) * p.rho := by ring
  have hmatch2 : ∀ sigma omega : ℝ,
      p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma ↔
        p2 * omega = sigma * p.beta := by
    intro sigma omega
    dsimp only [p2]
    constructor <;> intro h
    · have h' : p.mu * omega * p.kappa2 = (sigma * p.beta + omega * p.gamma) * p.rho :=
        (div_eq_iff hrho).mp h
      calc
        (p.mu * p.kappa2 / p.rho - p.gamma) * omega
            = (p.mu * omega * p.kappa2) / p.rho - omega * p.gamma := by ring
        _ = ((sigma * p.beta + omega * p.gamma) * p.rho) / p.rho - omega * p.gamma := by rw [h']
        _ = sigma * p.beta := by field_simp; ring
    · rw [div_eq_iff hrho]
      have h' : p.mu * p.kappa2 - p.gamma * p.rho = p2 * p.rho := by
        dsimp only [p2]; field_simp
      calc
        p.mu * omega * p.kappa2 = (p.mu * p.kappa2 - p.gamma * p.rho) * omega +
            omega * p.gamma * p.rho := by ring
        _ = (p2 * omega) * p.rho + omega * p.gamma * p.rho := by rw [h']; ring
        _ = (sigma * p.beta) * p.rho + omega * p.gamma * p.rho := by rw [h]
        _ = (sigma * p.beta + omega * p.gamma) * p.rho := by ring
  constructor
  · rintro (⟨hchi0, hchi1⟩ | ⟨hb0, hp1_0, hp2_0⟩)
    · have hchi0' : p1 * p2 = p.beta ^ 2 := sub_eq_zero.mp hchi0
      by_cases hbeta : p.beta = 0
      · have hp12 : p1 * p2 = 0 := by simpa [hbeta] using hchi0'
        rcases mul_eq_zero.mp hp12 with hp1 | hp2
        · have hb_ne : p.b ≠ 0 := by
            intro hb
            apply hchi1
            simp only [chi1, p1] at hp1 ⊢
            rw [hp1, hb]
            ring
          refine ⟨1, 0, by simp [hb_ne], (hmatch1 1 0).mpr ?_, (hmatch2 1 0).mpr ?_⟩
          · simp [hp1, hbeta]
          · simp [hbeta]
        · have hd_ne : p.d ≠ 0 := by
            intro hd
            apply hchi1
            simp only [chi1, p2] at hp2 ⊢
            rw [hp2, hd]
            ring
          refine ⟨0, 1, by simp [hd_ne], (hmatch1 0 1).mpr ?_, (hmatch2 0 1).mpr ?_⟩
          · simp [hbeta]
          · simp [hp2, hbeta]
      · have hp1_ne : p1 ≠ 0 := by
          intro hp1
          apply hbeta
          have : p.beta ^ 2 = 0 := by simpa [hp1] using hchi0'.symm
          exact sq_eq_zero_iff.mp this
        refine ⟨p.beta, p1, ?_, (hmatch1 p.beta p1).mpr (by ring),
          (hmatch2 p.beta p1).mpr ?_⟩
        · intro hlin
          have hsq : p1 * p.chi1 = (p.b * p.beta + p.d * p1) ^ 2 := by
            dsimp only [chi1, p1, p2] at hchi0' ⊢
            calc
              p1 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta)
                  = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * (p1 * p2) + 2 * p.b * p.d * p.beta * p1 := by ring
              _ = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * p.beta ^ 2 + 2 * p.b * p.d * p.beta * p1 := by
                rw [hchi0']
              _ = (p.b * p.beta + p.d * p1) ^ 2 := by ring
          rw [hlin, zero_pow two_ne_zero] at hsq
          rcases mul_eq_zero.mp hsq with h1 | h2
          · exact hp1_ne h1
          · exact hchi1 h2
        · dsimp only [p1, p2] at hchi0' ⊢
          calc
            p2 * p1 = p1 * p2 := by ring
            _ = p.beta ^ 2 := hchi0'
            _ = p.beta * p.beta := by ring
    · refine ⟨p.b, p.d, ?_, (hmatch1 p.b p.d).mpr ?_, (hmatch2 p.b p.d).mpr ?_⟩
      · rcases p.coupling_ne_zero with hb | hd
        · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg p.d]
        · nlinarith [sq_nonneg p.b, sq_pos_of_ne_zero hd]
      · have hp1 : p1 = 0 := sub_eq_zero.mpr hp1_0
        simp [hp1, hb0]
      · have hp2 : p2 = 0 := sub_eq_zero.mpr hp2_0
        simp [hp2, hb0]
  · rintro ⟨sigma, omega, hlin, hm1, hm2⟩
    have h1 := (hmatch1 sigma omega).mp hm1
    have h2 := (hmatch2 sigma omega).mp hm2
    have hsw : sigma ≠ 0 ∨ omega ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hlin
      simp [hboth.1, hboth.2]
    have hchi0 : p.chi0 = 0 := by
      dsimp only [chi0, p1, p2] at h1 h2 ⊢
      rcases hsw with hs | ho
      · apply mul_left_cancel₀ hs
        calc
          sigma * (p1 * p2 - p.beta ^ 2) = (p1 * sigma) * p2 - sigma * p.beta ^ 2 := by ring
          _ = (omega * p.beta) * p2 - sigma * p.beta ^ 2 := by rw [h1]
          _ = (p2 * omega) * p.beta - sigma * p.beta ^ 2 := by ring
          _ = (sigma * p.beta) * p.beta - sigma * p.beta ^ 2 := by rw [h2]
          _ = sigma * 0 := by ring
      · apply mul_left_cancel₀ ho
        calc
          omega * (p1 * p2 - p.beta ^ 2) = p1 * (p2 * omega) - omega * p.beta ^ 2 := by ring
          _ = p1 * (sigma * p.beta) - omega * p.beta ^ 2 := by rw [h2]
          _ = (p1 * sigma) * p.beta - omega * p.beta ^ 2 := by ring
          _ = (omega * p.beta) * p.beta - omega * p.beta ^ 2 := by rw [h1]
          _ = omega * 0 := by ring
    by_cases hchi1 : p.chi1 = 0
    · right
      have hchi0' : p1 * p2 = p.beta ^ 2 := sub_eq_zero.mp hchi0
      have hbeta0 : p.beta = 0 := by
        by_contra hb
        have hsq : p1 * p.chi1 = (p.b * p.beta + p.d * p1) ^ 2 := by
          dsimp only [chi1, p1, p2] at hchi0' ⊢
          calc
            p1 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta)
                = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * (p1 * p2) + 2 * p.b * p.d * p.beta * p1 := by ring
            _ = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * p.beta ^ 2 + 2 * p.b * p.d * p.beta * p1 := by
              rw [hchi0']
            _ = (p.b * p.beta + p.d * p1) ^ 2 := by ring
        rw [hchi1, mul_zero] at hsq
        have hrel : p.b * p.beta + p.d * p1 = 0 := sq_eq_zero_iff.mp hsq.symm
        rcases hsw with hs | ho
        · apply hlin
          apply mul_left_cancel₀ hb
          calc
            p.beta * (p.b * sigma + p.d * omega)
                = p.b * p.beta * sigma + p.d * (omega * p.beta) := by ring
            _ = p.b * p.beta * sigma + p.d * (p1 * sigma) := by rw [← h1]
            _ = (p.b * p.beta + p.d * p1) * sigma := by ring
            _ = p.beta * 0 := by rw [hrel]; ring
        · have hp2_ne : p2 ≠ 0 := by
            intro hp2
            apply hb
            have : p.beta ^ 2 = 0 := by simpa [hp2] using hchi0'.symm
            exact sq_eq_zero_iff.mp this
          have hsq2 : p2 * p.chi1 = (p.d * p.beta + p.b * p2) ^ 2 := by
            dsimp only [chi1, p1, p2] at hchi0' ⊢
            calc
              p2 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta)
                  = p.d ^ 2 * (p1 * p2) + p.b ^ 2 * p2 ^ 2 + 2 * p.b * p.d * p.beta * p2 := by ring
              _ = p.d ^ 2 * p.beta ^ 2 + p.b ^ 2 * p2 ^ 2 + 2 * p.b * p.d * p.beta * p2 := by
                rw [hchi0']
              _ = (p.d * p.beta + p.b * p2) ^ 2 := by ring
          rw [hchi1, mul_zero] at hsq2
          have hrel2 : p.d * p.beta + p.b * p2 = 0 := sq_eq_zero_iff.mp hsq2.symm
          apply hlin
          apply mul_left_cancel₀ hb
          calc
            p.beta * (p.b * sigma + p.d * omega)
                = p.b * (sigma * p.beta) + p.d * p.beta * omega := by ring
            _ = p.b * (p2 * omega) + p.d * p.beta * omega := by rw [← h2]
            _ = (p.d * p.beta + p.b * p2) * omega := by ring
            _ = p.beta * 0 := by rw [hrel2]; ring
      have hp12 : p1 * p2 = 0 := by simpa [hbeta0] using hchi0'
      have hp1_0 : p1 = 0 := by
        rcases mul_eq_zero.mp hp12 with h | hp2_0
        · exact h
        · have hd_chi : p.d ^ 2 * p1 = 0 := by
            dsimp only [chi1, p1, p2] at hchi1 hp2_0 ⊢
            rw [hp2_0, hbeta0] at hchi1
            linarith
          rcases mul_eq_zero.mp hd_chi with hd2 | h
          · have hd0 : p.d = 0 := sq_eq_zero_iff.mp hd2
            have hb_ne : p.b ≠ 0 := p.coupling_ne_zero.resolve_right (not_not.mpr hd0)
            have hs_ne : sigma ≠ 0 := by
              intro hs
              apply hlin
              simp [hs, hd0]
            have : p1 * sigma = 0 := by simpa [hbeta0] using h1
            exact (mul_eq_zero.mp this).resolve_right hs_ne
          · exact h
      have hp2_0 : p2 = 0 := by
        have hb_chi : p.b ^ 2 * p2 = 0 := by
          dsimp only [chi1, p1, p2] at hchi1 hp1_0 ⊢
          rw [hp1_0, hbeta0] at hchi1
          linarith
        rcases mul_eq_zero.mp hb_chi with hb2 | h
        · have hb0 : p.b = 0 := sq_eq_zero_iff.mp hb2
          have hd_ne : p.d ≠ 0 := p.coupling_ne_zero.resolve_left (not_not.mpr hb0)
          have ho_ne : omega ≠ 0 := by
            intro ho
            apply hlin
            simp [ho, hb0]
          have : p2 * omega = 0 := by simpa [hbeta0] using h2
          exact (mul_eq_zero.mp this).resolve_right ho_ne
        · exact h
      exact ⟨hbeta0, sub_eq_zero.mp hp1_0, sub_eq_zero.mp hp2_0⟩
    · exact Or.inl ⟨hchi0, hchi1⟩

/-- Exact algebraic classification of the degenerate branch `χ₀ = 0 ∧ χ₁ = 0` (Section 4, Case 2):
either `IsEqualWaveSpeedUncoupled` (`β = 0 ∧ μ κ₁ / ρ = α ∧ μ κ₂ / ρ = γ`), or BOTH
leading `λ³` coefficients in `K₁(λ)` and `K₂(λ)` are nonzero:
`(μ κ₁ / ρ - α) τ₄ + (μ κ₂ / ρ - γ) τ₁ + β (τ₂ + τ₃) ≠ 0` and
`b d (τ₂ + τ₃) - b² τ₄ - d² τ₁ ≠ 0`. -/
theorem case_zero_zero_branch (hchi0 : p.chi0 = 0) (hchi1 : p.chi1 = 0) :
    p.IsEqualWaveSpeedUncoupled ∨
      (((p.mu * p.kappa1 / p.rho - p.alpha) * p.tau4 +
          (p.mu * p.kappa2 / p.rho - p.gamma) * p.tau1 +
          p.beta * (p.tau2 + p.tau3) ≠ 0) ∧
        (p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1 ≠ 0)) := by
  set p1 : ℝ := p.mu * p.kappa1 / p.rho - p.alpha
  set p2 : ℝ := p.mu * p.kappa2 / p.rho - p.gamma
  have hchi0' : p1 * p2 = p.beta ^ 2 := sub_eq_zero.mp hchi0
  have hchi1' : p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta = 0 := hchi1
  have hrel1 : p.d * p1 + p.b * p.beta = 0 := by
    have hsq : (p.d * p1 + p.b * p.beta) ^ 2 = p1 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 +
        2 * p.b * p.d * p.beta) := by
      calc
        (p.d * p1 + p.b * p.beta) ^ 2
            = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * p.beta ^ 2 + 2 * p.b * p.d * p.beta * p1 := by ring
        _ = p.d ^ 2 * p1 ^ 2 + p.b ^ 2 * (p1 * p2) + 2 * p.b * p.d * p.beta * p1 := by rw [hchi0']
        _ = p1 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta) := by ring
    rw [hchi1', mul_zero] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hrel2 : p.b * p2 + p.d * p.beta = 0 := by
    have hsq : (p.b * p2 + p.d * p.beta) ^ 2 = p2 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 +
        2 * p.b * p.d * p.beta) := by
      calc
        (p.b * p2 + p.d * p.beta) ^ 2
            = p.b ^ 2 * p2 ^ 2 + p.d ^ 2 * p.beta ^ 2 + 2 * p.b * p.d * p.beta * p2 := by ring
        _ = p.b ^ 2 * p2 ^ 2 + p.d ^ 2 * (p1 * p2) + 2 * p.b * p.d * p.beta * p2 := by rw [hchi0']
        _ = p2 * (p.d ^ 2 * p1 + p.b ^ 2 * p2 + 2 * p.b * p.d * p.beta) := by ring
    rw [hchi1', mul_zero] at hsq
    exact sq_eq_zero_iff.mp hsq
  by_cases hdeg : p.beta = 0 ∧ p1 = 0 ∧ p2 = 0
  · exact Or.inl ⟨hdeg.1, sub_eq_zero.mp hdeg.2.1, sub_eq_zero.mp hdeg.2.2⟩
  · right
    obtain ⟨cTau, hcTau, hquad⟩ := p.damping_quad_lower_bound
    have hK2_ne : p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1 ≠ 0 := by
      intro h0
      have hq := hquad (-p.d) p.b
      have hid : p.tau1 * (-p.d) ^ 2 + (p.tau2 + p.tau3) * (-p.d) * p.b + p.tau4 * p.b ^ 2 =
          -(p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1) := by ring
      rw [hid, h0, neg_zero] at hq
      rcases p.coupling_ne_zero with hb | hd
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (-p.d)]
      · nlinarith [sq_nonneg p.b, sq_pos_of_ne_zero hd]
    refine ⟨?_, hK2_ne⟩
    by_cases hb0 : p.beta = 0
    · have hp12 : p1 * p2 = 0 := by simpa [hb0] using hchi0'
      rcases mul_eq_zero.mp hp12 with hp1 | hp2
      · have hp2_ne : p2 ≠ 0 := fun hp2 ↦ hdeg ⟨hb0, hp1, hp2⟩
        have hb_zero : p.b = 0 := by
          have : p.b * p2 = 0 := by simpa [hb0] using hrel2
          exact (mul_eq_zero.mp this).resolve_right hp2_ne
        have ht1 := p.tau1_pos
        dsimp only [p1, p2] at hp1 hp2_ne ⊢
        rw [hp1, hb0]
        simp [hp2_ne, ht1.ne']
      · have hp1_ne : p1 ≠ 0 := fun hp1 ↦ hdeg ⟨hb0, hp1, hp2⟩
        have ht4 := p.tau4_pos
        dsimp only [p1, p2] at hp1_ne hp2 ⊢
        rw [hp2, hb0]
        simp [hp1_ne, ht4.ne']
    · have hb_ne : p.b ≠ 0 := by
        intro hb
        have : p.d * p1 = 0 := by simpa [hb] using hrel1
        rcases mul_eq_zero.mp this with hd | hp1
        · exact p.coupling_ne_zero.elim (fun h ↦ h hb) (fun h ↦ h hd)
        · have : p.beta ^ 2 = 0 := by simpa [hp1] using hchi0'.symm
          exact hb0 (sq_eq_zero_iff.mp this)
      have hd_ne : p.d ≠ 0 := by
        intro hd
        have : p.b * p.beta = 0 := by simpa [hd] using hrel1
        rcases mul_eq_zero.mp this with hb | hb'
        · exact hb_ne hb
        · exact hb0 hb'
      intro hK1_0
      have hid : (p.b * p.d) * (p1 * p.tau4 + p2 * p.tau1 + p.beta * (p.tau2 + p.tau3)) =
          p.beta * (p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1) +
            p.b * p.tau4 * (p.d * p1 + p.b * p.beta) +
            p.d * p.tau1 * (p.b * p2 + p.d * p.beta) := by ring
      dsimp only [p1, p2] at hrel1 hrel2 hid
      rw [hK1_0, hrel1, hrel2] at hid
      simp only [mul_zero, add_zero] at hid
      rcases mul_eq_zero.mp hid.symm with hb' | hK2'
      · exact hb0 hb'
      · exact hK2_ne hK2'

/-- Concrete non-degenerate parameter witness in the exponentially stable regime (`χ₀ = 0`,
`χ₁ = 1 ≠ 0`). -/
def standardWitness : DoublePorousParams where
  rho := 1
  kappa1 := 1
  kappa2 := 2
  mu := 2
  alpha := 1
  beta := 1
  gamma := 3
  alpha1 := 2
  alpha2 := 2
  alpha3 := 0
  b := 1
  d := 0
  tau1 := 1
  tau2 := 0
  tau3 := 0
  tau4 := 1
  rho_pos := by norm_num
  kappa1_pos := by norm_num
  kappa2_pos := by norm_num
  mu_pos := by norm_num
  alpha_pos := by norm_num
  gamma_pos := by norm_num
  alpha1_pos := by norm_num
  alpha2_pos := by norm_num
  minor_alpha1_mu := by norm_num
  minor_schur_pos := by norm_num
  minor_alpha_gamma := by norm_num
  coupling_ne_zero := Or.inl one_ne_zero
  tau1_pos := by norm_num
  damping_det_pos := by norm_num

/-- `standardWitness` satisfies `IsStableRegime` (`χ₀ = 0` and `χ₁ = 1 ≠ 0`). -/
theorem standardWitness_isStableRegime : standardWitness.IsStableRegime := by
  refine ⟨?_, ?_⟩
  · norm_num [chi0, standardWitness]
  · norm_num [chi1, standardWitness]

/-- Concrete non-degenerate parameter witness in the equal-wave-speed uncoupled regime
(`β = 0`, `μ κ₁ / ρ = α = 2`, `μ κ₂ / ρ = γ = 2`, `b = 1`, `d = 0`), where `χ₀ = 0` and `χ₁ = 0`
yet exponential decay still holds. -/
def equalWaveSpeedWitness : DoublePorousParams where
  rho := 1
  kappa1 := 1
  kappa2 := 1
  mu := 2
  alpha := 2
  beta := 0
  gamma := 2
  alpha1 := 2
  alpha2 := 2
  alpha3 := 0
  b := 1
  d := 0
  tau1 := 1
  tau2 := 0
  tau3 := 0
  tau4 := 1
  rho_pos := by norm_num
  kappa1_pos := by norm_num
  kappa2_pos := by norm_num
  mu_pos := by norm_num
  alpha_pos := by norm_num
  gamma_pos := by norm_num
  alpha1_pos := by norm_num
  alpha2_pos := by norm_num
  minor_alpha1_mu := by norm_num
  minor_schur_pos := by norm_num
  minor_alpha_gamma := by norm_num
  coupling_ne_zero := Or.inl one_ne_zero
  tau1_pos := by norm_num
  damping_det_pos := by norm_num

/-- `equalWaveSpeedWitness` satisfies `IsEqualWaveSpeedUncoupled` and has `χ₀ = 0` and `χ₁ = 0`. -/
theorem equalWaveSpeedWitness_properties :
    equalWaveSpeedWitness.IsEqualWaveSpeedUncoupled ∧
      equalWaveSpeedWitness.chi0 = 0 ∧ equalWaveSpeedWitness.chi1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [IsEqualWaveSpeedUncoupled, equalWaveSpeedWitness]
  · norm_num [chi0, equalWaveSpeedWitness]
  · norm_num [chi1, equalWaveSpeedWitness]

/-- Explicit parameter values of `standardWitness`. -/
theorem standardWitness_fields :
    standardWitness.rho = 1 ∧ standardWitness.kappa1 = 1 ∧ standardWitness.kappa2 = 2 ∧
      standardWitness.mu = 2 ∧ standardWitness.alpha = 1 ∧ standardWitness.beta = 1 ∧
      standardWitness.gamma = 3 ∧ standardWitness.alpha1 = 2 ∧ standardWitness.alpha2 = 2 ∧
      standardWitness.alpha3 = 0 ∧ standardWitness.b = 1 ∧ standardWitness.d = 0 ∧
      standardWitness.tau1 = 1 ∧ standardWitness.tau2 = 0 ∧ standardWitness.tau3 = 0 ∧
      standardWitness.tau4 = 1 := by
  simp [standardWitness]

/-- Explicit parameter values of `equalWaveSpeedWitness`. -/
theorem equalWaveSpeedWitness_fields :
    equalWaveSpeedWitness.rho = 1 ∧ equalWaveSpeedWitness.kappa1 = 1 ∧
      equalWaveSpeedWitness.kappa2 = 1 ∧ equalWaveSpeedWitness.mu = 2 ∧
      equalWaveSpeedWitness.alpha = 2 ∧ equalWaveSpeedWitness.beta = 0 ∧
      equalWaveSpeedWitness.gamma = 2 ∧ equalWaveSpeedWitness.alpha1 = 2 ∧
      equalWaveSpeedWitness.alpha2 = 2 ∧ equalWaveSpeedWitness.alpha3 = 0 ∧
      equalWaveSpeedWitness.b = 1 ∧ equalWaveSpeedWitness.d = 0 ∧
      equalWaveSpeedWitness.tau1 = 1 ∧ equalWaveSpeedWitness.tau2 = 0 ∧
      equalWaveSpeedWitness.tau3 = 0 ∧ equalWaveSpeedWitness.tau4 = 1 := by
  simp [equalWaveSpeedWitness]

end DoublePorousParams

end Papers.arxiv_2307_12690

end
