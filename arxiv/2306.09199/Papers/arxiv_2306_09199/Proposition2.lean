module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.GibbsLowerBound

/-!
# Proposition 2: Well-Preparedness Lower Bound and Laplace Principle (Section 4.2)

This module completes Section 4.2 of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Partition differential inequality and well-preparedness bound
   (`(\ref{eq:assumption_mu})`–`(\ref{eq:M_alpha4})`)**: defines the explicit initial
   well-preparedness threshold `prop2WellPreparedThreshold`, integrates the weak-form differential
   inequality for `M_α(t)^2` (`gibbsPartition_sq_deriv_lower`) using Corollary 1's exponential
   decay (`corollary1_exponential_decay_explicit`), and deduces `M_α(T) ≥ (1/2) M_α(0)` for all
   `T ≥ 0` (`gibbsPartition_ge_half_initial`).
2. **End-to-end Proposition 2 (`\label{prop:2}`, `prop2_convergence_to_global_minimizer`)**:
   combines `prop2_tendsto_totalFirstMoment`, `gibbsPartition_ge_half_initial`,
   `tendsto_gibbsPartition_of_tendsto_mean_variance`, and `prop2_energy_limit_le` to establish
   both `m(t) → xTilde` and `E(xTilde) ≤ eMin + gibbsModulus E g₀ eMin α + log 2 / α`.
3. **Remark 6 (`AFT_arxiv.tex:810–816`)**: establishes that for fixed Hurwitz parameters and
   strictly positive initial Gibbs partition value `M₀ > 0`, the ratio
   `prop2WellPreparedThreshold ... V₀ W₀ / M₀ ^ 2` vanishes as `(V₀, W₀) → (0, 0)` within
   `[0, ∞) × [0, ∞)` (`tendsto_prop2WellPreparedThreshold_zero`,
   `exists_prop2WellPreparedThreshold_le_of_small_init`), and that under `.anisotropic` diffusion
   the effective diffusion coefficient, Hurwitz stability condition, and well-preparedness threshold
   are dimension-independent (`remark6_anisotropic_dim_independent`).
4. **Laplace principle (`(\ref{eq:laplace})` and Proposition 2 `α → ∞` limit)**: proves
   `laplace_principle_gibbsModulus_tendsto_zero`, showing `r(α) → 0` as `α → ∞` whenever `eMin`
   is attained at a point in the support of the initial density.

## Main declarations

- `Papers.arxiv_2306_09199.prop2WellPreparedThreshold`: initial well-preparedness threshold `μ`.
- `Papers.arxiv_2306_09199.gibbsPartition_ge_half_initial`: uniform lower bound
  `M_α(T) ≥ (1/2) M_α(0)` for all `T ≥ 0` (`(\ref{eq:M_alpha4})`).
- `Papers.arxiv_2306_09199.prop2_energy_limit_le`,
  `Papers.arxiv_2306_09199.prop2_convergence_to_global_minimizer`: end-to-end Proposition 2
  convergence and energy upper bound.
- `Papers.arxiv_2306_09199.tendsto_prop2WellPreparedThreshold_zero`,
  `Papers.arxiv_2306_09199.exists_prop2WellPreparedThreshold_le_of_small_init`: Remark 6,
  bullet 1 (`AFT_arxiv.tex:812`) vanishing of `μ / M₀ ^ 2` for small initial `(V₀, W₀)`.
- `Papers.arxiv_2306_09199.remark6_anisotropic_dim_independent`: Remark 6, bullet 2
  (`AFT_arxiv.tex:813–815`) dimension-independence under `.anisotropic` diffusion.
- `Papers.arxiv_2306_09199.laplace_principle_gibbsModulus_tendsto_zero`: Laplace principle
  asymptotic limit `r(α) → 0` as `α → ∞`.

## Source correspondence

- Proposition 2 (`\label{prop:2}`, Equations `(\ref{eq:constants})`–`(\ref{eq:M_alpha5})`),
  Remark 6 (`AFT_arxiv.tex:810–816`), and Equation `(\ref{eq:laplace})`
  (`AFT_arxiv.tex`, Sections 2.1 and 4.2).

## Formalization notes

- In Proposition 2 (`AFT_arxiv.tex:659, 740`), Eq. `(\ref{eq:constants})` assumes a uniform
  Laplacian bound `sup |ΔE| ≤ c₂` (and prints `ℝ²` in place of `ℝ^d`), whereas under anisotropic
  diffusion `D(x) = diag(|(xHat - x)_i|)` integrating the diffusive term `I₂` by parts
  (`AFT_arxiv.tex:740`) produces the weighted diagonal Hessian trace
  `∑ i, (xHat - x)_i² ∂_{ii} E(x)` rather than `ΔE(x) ‖xHat - x‖²`, which cannot be controlled by
  `|ΔE|` alone (e.g., for harmonic functions with `ΔE = 0`). Accordingly,
  `gibbsPartition_ge_half_initial` and `prop2_convergence_to_global_minimizer` assume the uniform
  Hessian operator-norm bound `∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂`, covering both `.isotropic`
  and `.anisotropic` diffusion uniformly.
- In Equation `(\ref{eq:laplace})` (`AFT_arxiv.tex`,
  Section 2.1), `\log` is omitted before the partition integral; the Laplace principle applies
  to `-α⁻¹ log M_α(0)`.
- In Proposition 2 (`\label{prop:2}`, `AFT_arxiv.tex:683–685`), `AFT_arxiv.tex` writes equality
  `E(xTilde) = eMin + r(α) + log 2 / α`, whereas `AFT_arxiv.tex:806` establishes the upper bound
  `E(xTilde) ≤ eMin + r(α) + log 2 / α`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Laplace modulus algebraic identity and energy upper bound -/

/-- Algebraic identity `-α⁻¹ log M_α(0) = eMin + gibbsModulus E g₀ eMin α`. -/
theorem neg_inv_alpha_log_gibbsPartition_eq {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) (eMin α : ℝ) :
    -(1 / α) * Real.log (gibbsPartition E α g₀) = eMin + gibbsModulus E g₀ eMin α := by
  rw [gibbsModulus_def]
  ring

/-- **Proposition 2 (`\label{prop:2}`, energy upper bound from `M_α(t) ≥ (1/2) M_α(0)`)**:
if `α > 0`, `M_α(0) > 0`, and `exp(-α E(xTilde)) ≥ (1/2) M_α(0)`, then
`E(xTilde) ≤ eMin + gibbsModulus E g₀ eMin α + log 2 / α`. -/
theorem prop2_energy_limit_le {d : ℕ} {E : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin d) → ℝ} {eMin α : ℝ}
    (hα : 0 < α) (hM₀_pos : 0 < gibbsPartition E α g₀)
    {xTilde : EuclideanSpace ℝ (Fin d)}
    (hlim_ge : (1 / 2 : ℝ) * gibbsPartition E α g₀ ≤ Real.exp (-α * E xTilde)) :
    E xTilde ≤ eMin + gibbsModulus E g₀ eMin α + Real.log 2 / α := by
  have hhalf_pos : 0 < (1 / 2 : ℝ) * gibbsPartition E α g₀ := by linarith
  have hlog := Real.log_le_log hhalf_pos hlim_ge
  rw [Real.log_exp, Real.log_mul (by norm_num) hM₀_pos.ne',
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  have hdiv : E xTilde ≤ -(1 / α) * Real.log (gibbsPartition E α g₀) + Real.log 2 / α := by
    rw [le_iff_lt_or_eq] at hlog
    have hmul : -Real.log 2 + Real.log (gibbsPartition E α g₀) ≤ -α * E xTilde := by
      rcases hlog with hlt | heq
      · exact hlt.le
      · exact heq.le
    have hstep : α * E xTilde ≤ Real.log 2 - Real.log (gibbsPartition E α g₀) := by linarith
    have hstep2 : E xTilde ≤ (Real.log 2 - Real.log (gibbsPartition E α g₀)) / α := by
      rw [le_div_iff₀ hα]
      linarith [mul_comm (E xTilde) α]
    calc
      E xTilde ≤ (Real.log 2 - Real.log (gibbsPartition E α g₀)) / α := hstep2
      _ = -(1 / α) * Real.log (gibbsPartition E α g₀) + Real.log 2 / α := by ring
  linarith [neg_inv_alpha_log_gibbsPartition_eq E g₀ eMin α]

/-! ### Well-preparedness lower bound `M_α(T) ≥ (1/2) M_α(0)` -/

/-- Explicit initial well-preparedness threshold `μ ≥ 0` (`(\ref{eq:mu})`) governing the total
decay of `M_α(t)^2` in Proposition 2. -/
noncomputable def prop2WellPreparedThreshold (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ : ℝ) : ℝ :=
  let ρ₀ := stationaryFollowerFraction π_LF π_FL
  let ρ₁ := stationaryLeaderFraction π_LF π_FL
  let κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  let μ₀ := hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax
  let C_VW := (1 / κ + ρ₀ * ρ₁) * (κ * V₀ + W₀)
  2 * α * Real.exp (-2 * α * eMin) *
    (c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁) * (2 * Real.sqrt C_VW / μ₀) +
      c₂ * σ_F ^ 2 * diffusionDimFactor kind d * (C_VW / μ₀))

/-- **Equations `(\ref{eq:M_alpha2})`–`(\ref{eq:M_alpha4})`**: under `IsMeanFieldGCBOSolution`,
$E \in C^2(\mathbb{R}^d)$ with derivative bounds `c₁, c₂ ≥ 0`, `IsHurwitzMomentParams`, and initial
well-preparedness `μ / M_α(0)^2 ≤ 3/4`, the Gibbs partition function satisfies
`M_α(T) ≥ (1 / 2) * M_α(0)` for all `T ≥ 0`. -/
theorem gibbsPartition_ge_half_initial {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hE_diff2 : ContDiff ℝ 2 E)
    (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hE_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax)
    (hwell :
      prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax
          (totalSubpopVariance (stationaryFollowerFraction π_LF π_FL)
            (stationaryLeaderFraction π_LF π_FL) (f₀ 0) (f₁ 0))
          (‖normFirstMoment (stationaryFollowerFraction π_LF π_FL) (f₀ 0) -
            normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ 0)‖ ^ 2) /
        (gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0))) ^ 2 ≤ 3 / 4)
    {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0)) ≤
      gibbsPartition E α (totalDensity (f₀ T) (f₁ T)) := by
  have hevol := hsol.hasGibbsPartitionWeakEvolution hE_diff2 hE_low hc₁ hc₂ hE_grad hE_hess
  have hM₀_pos : 0 < gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0)) :=
    gibbsPartition_pos hsol.α_pos.le hsol.measurable_E
      (hsol.normalized 0 le_rfl).totalDensity_nonneg
      (hsol.normalized 0 le_rfl).integrable_totalDensity
      (hsol.normalized 0 le_rfl).mass_totalDensity_eq_one hE_low hE_high
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  have hρ₀_pos : 0 < ρ₀ := stationaryFollowerFraction_pos hsol.π_LF_pos hsol.π_FL_pos
  have hρ₁_pos : 0 < ρ₁ := stationaryLeaderFraction_pos hsol.π_LF_pos hsol.π_FL_pos
  set κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  set μ₀ := hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax
  obtain ⟨hκ_pos, hμ₀_pos, hL_decay, _, _⟩ :=
    corollary1_exponential_decay_explicit hsol hE_low hE_high hhur
  set L₀ := κ * totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0) +
    ‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2
  set C_VW := (1 / κ + ρ₀ * ρ₁) * L₀
  have hV0_nn : 0 ≤ totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0) :=
    totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized 0 le_rfl).f₀_nonneg
      (hsol.normalized 0 le_rfl).f₁_nonneg
  have hL₀_nn : 0 ≤ L₀ := add_nonneg (mul_nonneg hκ_pos.le hV0_nn) (sq_nonneg _)
  have hCVW_nn : 0 ≤ C_VW :=
    mul_nonneg (add_nonneg (one_div_nonneg.mpr hκ_pos.le) (mul_nonneg hρ₀_pos.le hρ₁_pos.le)) hL₀_nn
  let V : ℝ → ℝ := fun t ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)
  let W : ℝ → ℝ := fun t ↦ ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2
  let VW : ℝ → ℝ := fun t ↦ V t + ρ₀ * ρ₁ * W t
  have hVW_bound (t : ℝ) (ht : 0 ≤ t) : VW t ≤ C_VW * Real.exp (-μ₀ * t) := by
    have hL_t := hL_decay t ht
    have hV_nn : 0 ≤ V t :=
      totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized t ht).f₀_nonneg
        (hsol.normalized t ht).f₁_nonneg
    have hW_nn : 0 ≤ W t := sq_nonneg _
    have hV_le : V t ≤ (1 / κ) * (L₀ * Real.exp (-μ₀ * t)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ_pos]
      dsimp only [V, W, L₀] at hL_t ⊢
      nlinarith
    have hW_le : W t ≤ L₀ * Real.exp (-μ₀ * t) := by
      dsimp only [V, W, L₀] at hL_t ⊢
      nlinarith
    calc
      VW t = V t + ρ₀ * ρ₁ * W t := rfl
      _ ≤ (1 / κ) * (L₀ * Real.exp (-μ₀ * t)) + ρ₀ * ρ₁ * (L₀ * Real.exp (-μ₀ * t)) :=
            add_le_add hV_le (mul_le_mul_of_nonneg_left hW_le (mul_nonneg hρ₀_pos.le hρ₁_pos.le))
      _ = C_VW * Real.exp (-μ₀ * t) := by dsimp only [C_VW]; ring
  let M : ℝ → ℝ := fun t ↦ gibbsPartition E α (totalDensity (f₀ t) (f₁ t))
  have hM_pos (t : ℝ) (ht : 0 ≤ t) : 0 < M t :=
    gibbsPartition_pos hsol.α_pos.le hsol.measurable_E (hsol.normalized t ht).totalDensity_nonneg
      (hsol.normalized t ht).integrable_totalDensity
      (hsol.normalized t ht).mass_totalDensity_eq_one hE_low hE_high
  set A₁ := 2 * α * Real.exp (-2 * α * eMin) * (c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁))
  set A₂ := 2 * α * Real.exp (-2 * α * eMin) * (c₂ * σ_F ^ 2 * diffusionDimFactor kind d)
  have hA₁_nn : 0 ≤ A₁ := by
    dsimp only [A₁]
    have h1 : 0 ≤ 2 * α * Real.exp (-2 * α * eMin) :=
      mul_nonneg (mul_nonneg zero_le_two hsol.α_pos.le) (Real.exp_nonneg _)
    have h2 : 0 ≤ c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁) :=
      mul_nonneg (mul_nonneg hc₁ (Real.sqrt_nonneg 2))
        (div_nonneg (mul_nonneg zero_le_two hsol.ν_F_nonneg) hρ₁_pos.le)
    exact mul_nonneg h1 h2
  have hA₂_nn : 0 ≤ A₂ := by
    dsimp only [A₂]
    have h1 : 0 ≤ 2 * α * Real.exp (-2 * α * eMin) :=
      mul_nonneg (mul_nonneg zero_le_two hsol.α_pos.le) (Real.exp_nonneg _)
    have h2 : 0 ≤ c₂ * σ_F ^ 2 * diffusionDimFactor kind d :=
      mul_nonneg (mul_nonneg hc₂ (sq_nonneg _)) (diffusionDimFactor_nonneg kind d)
    exact mul_nonneg h1 h2
  let hderiv_sq := fun (t : ℝ) (ht : 0 ≤ t) ↦
    gibbsPartition_sq_deriv_lower hsol hevol hE_low hE_high hc₁ hc₂ hE_grad hE_hess ht
  let dM2_fn : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then (hderiv_sq t ht).choose else 0
  have hdM2_hasDerivWithin (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s ↦ (M s) ^ 2) (dM2_fn t) (Ici 0) t := by
    dsimp only [dM2_fn]
    rw [dite_eq_left ht]
    exact (hderiv_sq t ht).choose_spec.1
  have hdM2_lower (t : ℝ) (ht : 0 ≤ t) :
      -(A₁ * Real.sqrt C_VW * Real.exp (-(μ₀ / 2) * t) + A₂ * C_VW * Real.exp (-μ₀ * t)) ≤
        dM2_fn t := by
    dsimp only [dM2_fn]
    rw [dite_eq_left ht]
    have hb1 := (hderiv_sq t ht).choose_spec.2
    have hVW_t := hVW_bound t ht
    have hsqrt_le : Real.sqrt (VW t) ≤ Real.sqrt C_VW * Real.exp (-(μ₀ / 2) * t) := by
      have h1 : Real.sqrt (VW t) ≤ Real.sqrt (C_VW * Real.exp (-μ₀ * t)) :=
        Real.sqrt_le_sqrt hVW_t
      rw [Real.sqrt_mul hCVW_nn, ← Real.exp_half] at h1
      have hexp_eq : -μ₀ * t / 2 = -(μ₀ / 2) * t := by ring
      rwa [hexp_eq] at h1
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hA₁_nn
    have h2 := mul_le_mul_of_nonneg_left hVW_t hA₂_nn
    linarith
  let Φ : ℝ → ℝ := fun t ↦
    -(M t) ^ 2 -
      (A₁ * Real.sqrt C_VW * ((1 - Real.exp (-(μ₀ / 2) * t)) / (μ₀ / 2)) +
        A₂ * C_VW * ((1 - Real.exp (-μ₀ * t)) / μ₀))
  have hΦ_derivWithin (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt Φ
        (-dM2_fn t -
          (A₁ * Real.sqrt C_VW * Real.exp (-(μ₀ / 2) * t) +
            A₂ * C_VW * Real.exp (-μ₀ * t))) (Ici 0) t := by
    have hM2 : HasDerivWithinAt (fun s ↦ -(M s) ^ 2) (-dM2_fn t) (Ici 0) t :=
      (hdM2_hasDerivWithin t ht).neg
    have hhalf_pos : 0 < μ₀ / 2 := half_pos hμ₀_pos
    have hE1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-(μ₀ / 2) * s)) / (μ₀ / 2))
        (Real.exp (-(μ₀ / 2) * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(μ₀ / 2) * s) (-(μ₀ / 2)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(μ₀ / 2))
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(μ₀ / 2) * s))
          (-(Real.exp (-(μ₀ / 2) * t) * -(μ₀ / 2))) t :=
        (h1.exp).const_sub 1
      have h3 := h2.div_const (μ₀ / 2)
      refine h3.congr_deriv ?_
      field_simp [hhalf_pos.ne', hμ₀_pos.ne']
      exact div_self hμ₀_pos.ne'
    have hE2 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-μ₀ * s)) / μ₀)
        (Real.exp (-μ₀ * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -μ₀ * s) (-μ₀) t := by
        simpa using (hasDerivAt_id t).const_mul (-μ₀)
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-μ₀ * s))
          (-(Real.exp (-μ₀ * t) * -μ₀)) t :=
        (h1.exp).const_sub 1
      have h3 := h2.div_const μ₀
      refine h3.congr_deriv ?_
      field_simp [hμ₀_pos.ne']
      exact div_self hμ₀_pos.ne'
    exact hM2.sub
      ((hE1.hasDerivWithinAt.const_mul (A₁ * Real.sqrt C_VW)).add
        (hE2.hasDerivWithinAt.const_mul (A₂ * C_VW)))
  have hΦ_anti : AntitoneOn Φ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hΦ_derivWithin t ht).continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hΦ_derivWithin t ht.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht)
          Ioi_subset_Ici_self)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have hΦ_at := (hΦ_derivWithin t ht.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
      rw [hΦ_at.deriv]
      have hb := hdM2_lower t ht.le
      linarith
  have hΦ_le := hΦ_anti (le_rfl : (0 : ℝ) ∈ Ici 0) hT hT
  dsimp only [Φ] at hΦ_le
  rw [mul_zero, mul_zero, Real.exp_zero, sub_self, zero_div, zero_div, mul_zero, mul_zero,
    add_zero, sub_zero] at hΦ_le
  have hterm1_le :
      A₁ * Real.sqrt C_VW * ((1 - Real.exp (-(μ₀ / 2) * T)) / (μ₀ / 2)) ≤
        A₁ * Real.sqrt C_VW * (2 / μ₀) := by
    have hhalf_pos : 0 < μ₀ / 2 := half_pos hμ₀_pos
    have h1 : (1 - Real.exp (-(μ₀ / 2) * T)) / (μ₀ / 2) ≤ 2 / μ₀ := by
      have hnum : 1 - Real.exp (-(μ₀ / 2) * T) ≤ 1 := by linarith [Real.exp_pos (-(μ₀ / 2) * T)]
      calc
        (1 - Real.exp (-(μ₀ / 2) * T)) / (μ₀ / 2) ≤ 1 / (μ₀ / 2) :=
          div_le_div_of_nonneg_right hnum hhalf_pos.le
        _ = 2 / μ₀ := by field_simp [hhalf_pos.ne', hμ₀_pos.ne']
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hA₁_nn (Real.sqrt_nonneg _))
  have hterm2_le :
      A₂ * C_VW * ((1 - Real.exp (-μ₀ * T)) / μ₀) ≤ A₂ * C_VW * (1 / μ₀) := by
    have h1 : (1 - Real.exp (-μ₀ * T)) / μ₀ ≤ 1 / μ₀ := by
      have hnum : 1 - Real.exp (-μ₀ * T) ≤ 1 := by linarith [Real.exp_pos (-μ₀ * T)]
      exact div_le_div_of_nonneg_right hnum hμ₀_pos.le
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hA₂_nn hCVW_nn)
  have hthresh_eq :
      A₁ * Real.sqrt C_VW * (2 / μ₀) + A₂ * C_VW * (1 / μ₀) =
        prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax
          (totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0))
          (‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2) := by
    dsimp only [prop2WellPreparedThreshold, A₁, A₂, C_VW, L₀, κ, μ₀, ρ₀, ρ₁]
    ring
  have hM2_ge :
      (M 0) ^ 2 -
        prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax
          (totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0))
          (‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2) ≤
      (M T) ^ 2 := by
    linarith
  have hwell_mul :
      prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax
          (totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0))
          (‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2) ≤
        (3 / 4 : ℝ) * (M 0) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hM₀_pos)).mp hwell
  have hM2_quarter : ((1 / 2 : ℝ) * M 0) ^ 2 ≤ (M T) ^ 2 := by
    nlinarith
  have hMT_nn : 0 ≤ M T := (hM_pos T hT).le
  have hM0_nn : 0 ≤ M 0 := hM₀_pos.le
  by_contra hlt
  push Not at hlt
  have hstrict : (M T) ^ 2 < ((1 / 2 : ℝ) * M 0) ^ 2 := by nlinarith
  linarith

/-! ### End-to-end Proposition 2 and asymptotic Laplace principle (`α → ∞`) -/

/-- **Proposition 2 (`\label{prop:2}`, end-to-end convergence to the global minimum)**:
under `IsMeanFieldGCBOSolution` (`ν_L = ν_F > 0`), $E \in C^2(\mathbb{R}^d)$ with derivative
bounds `c₁, c₂ ≥ 0` (`sup ‖∇E‖ ≤ c₁`, `sup ‖∇^2 E‖ ≤ c₂`), `IsHurwitzMomentParams`, and the
well-preparedness condition `μ / M_α(0)^2 ≤ 3/4` (`(\ref{eq:assumption_mu})`), there exists a
consensus point `xTilde ∈ ℝ^d` such that `m(t) → xTilde` as `t → ∞` and
`E(xTilde) ≤ eMin + gibbsModulus E g₀ eMin α + log 2 / α`. -/
theorem prop2_convergence_to_global_minimizer {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hν_pos : 0 < ν_F)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hE_diff2 : ContDiff ℝ 2 E)
    (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hE_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax)
    (hwell :
      prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax
          (totalSubpopVariance (stationaryFollowerFraction π_LF π_FL)
            (stationaryLeaderFraction π_LF π_FL) (f₀ 0) (f₁ 0))
          (‖normFirstMoment (stationaryFollowerFraction π_LF π_FL) (f₀ 0) -
            normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ 0)‖ ^ 2) /
        (gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0))) ^ 2 ≤ 3 / 4) :
    ∃ xTilde : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ totalFirstMoment (f₀ t) (f₁ t)) atTop (𝓝 xTilde) ∧
      E xTilde ≤
        eMin + gibbsModulus E (totalDensity (f₀ 0) (f₁ 0)) eMin α + Real.log 2 / α := by
  have hM₀_pos : 0 < gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0)) :=
    gibbsPartition_pos hsol.α_pos.le hsol.measurable_E
      (hsol.normalized 0 le_rfl).totalDensity_nonneg
      (hsol.normalized 0 le_rfl).integrable_totalDensity
      (hsol.normalized 0 le_rfl).mass_totalDensity_eq_one hE_low hE_high
  obtain ⟨xTilde, hm_lim⟩ := prop2_tendsto_totalFirstMoment hsol hν_pos hE_low hE_high hhur
  obtain ⟨_, _, _, hW_lim, hV_lim⟩ :=
    corollary1_exponential_decay_explicit hsol hE_low hE_high hhur
  have hE_diff : Differentiable ℝ E := hE_diff2.differentiable (by norm_num)
  have hE_lip : ∀ x y, |E x - E y| ≤ c₁ * ‖x - y‖ := by
    intro x y
    have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hE_diff z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hE_grad z) convex_univ (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs] at h1
  have hM_lim :
      Tendsto (fun t : ℝ ↦ gibbsPartition E α (totalDensity (f₀ t) (f₁ t)))
        atTop (𝓝 (Real.exp (-α * E xTilde))) :=
    tendsto_gibbsPartition_of_tendsto_mean_variance hsol.α_pos.le hc₁ hE_low hE_lip
      hsol.normalized
      (fun t ht ↦
        ⟨by simpa only [pow_one] using hsol.integrable_poly_f₀ t ht 1 (by omega),
          by simpa only [pow_one] using hsol.integrable_poly_f₁ t ht 1 (by omega)⟩)
      (fun t ht ↦
        ⟨hsol.integrable_poly_f₀ t ht 2 (by omega),
          hsol.integrable_poly_f₁ t ht 2 (by omega)⟩)
      hm_lim hV_lim hW_lim
  have hlim_ge :
      (1 / 2 : ℝ) * gibbsPartition E α (totalDensity (f₀ 0) (f₁ 0)) ≤
        Real.exp (-α * E xTilde) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hM_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact gibbsPartition_ge_half_initial hsol hE_low hE_high hc₁ hc₂ hE_diff2 hE_grad hE_hess
      hhur hwell hT
  exact ⟨xTilde, hm_lim, prop2_energy_limit_le hsol.α_pos hM₀_pos hlim_ge⟩

private lemma hurwitz_weight_decay_pos {kind : DiffusionKind} {d : ℕ}
    {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    (hα : 0 ≤ α) (hπ_LF : 0 < π_LF) (hπ_FL : 0 < π_FL) (he : eMin ≤ eMax)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    0 < hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax ∧
      0 < hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  set bHigh := gibbsUpperFactor α eMin eMax
  set a₁₁ := 2 * ν_F - σTilde
  set a₁₂ := σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀
  set a₂₁ := ν_F ^ 2 * (bHigh - 1) / ((π_FL + π_LF + ν_F) * ρ₁ ^ 2)
  set a₂₂ := π_FL + π_LF + ν_F
  have ha₁₁ : 0 < a₁₁ := hhur.diag_variance_pos
  have ha₂₂ : 0 < a₂₂ := hhur.diag_mean_pos
  have hdet : a₁₂ * a₂₁ < a₁₁ * a₂₂ := hhur.det_pos
  have hρ₀_pos : 0 < ρ₀ := stationaryFollowerFraction_pos hπ_LF hπ_FL
  have hρ₁_pos : 0 < ρ₁ := stationaryLeaderFraction_pos hπ_LF hπ_FL
  have ha₁₂_pos : 0 < a₁₂ := by
    have h1 : 0 ≤ σTilde * ρ₀ * ρ₁ :=
      mul_nonneg
        (mul_nonneg (effectiveDiffusionCoeff_nonneg kind d σ_F α eMin eMax) hρ₀_pos.le)
        hρ₁_pos.le
    have h2 : 0 < π_LF * ρ₁ := mul_pos hπ_LF hρ₁_pos
    have h3 : 0 < π_FL * ρ₀ := mul_pos hπ_FL hρ₀_pos
    dsimp only [a₁₂]; linarith
  have hbHigh_ge_one : 1 ≤ bHigh := by
    rw [show bHigh = gibbsUpperFactor α eMin eMax from rfl, gibbsUpperFactor_def, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hα (sub_nonneg.mpr he))
  have ha₂₁_nn : 0 ≤ a₂₁ :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbHigh_ge_one))
      (mul_nonneg ha₂₂.le (sq_nonneg _))
  set κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  have hκ_eq : κ = (a₂₁ / a₁₁ + a₂₂ / a₁₂) / 2 := rfl
  have hκ_pos : 0 < κ := by
    have h1 : 0 ≤ a₂₁ / a₁₁ := div_nonneg ha₂₁_nn ha₁₁.le
    have h2 : 0 < a₂₂ / a₁₂ := div_pos ha₂₂ ha₁₂_pos
    rw [hκ_eq]; linarith
  have hlt : a₂₁ / a₁₁ < a₂₂ / a₁₂ := by
    rw [div_lt_div_iff₀ ha₁₁ ha₁₂_pos]
    linarith [mul_comm a₂₁ a₁₂]
  have hcV : 0 < κ * a₁₁ - a₂₁ := by
    have hκ_low : a₂₁ / a₁₁ < κ := by rw [hκ_eq]; linarith
    have := (div_lt_iff₀ ha₁₁).mp hκ_low
    linarith
  have hcW : 0 < a₂₂ - κ * a₁₂ := by
    have hκ_high : κ < a₂₂ / a₁₂ := by rw [hκ_eq]; linarith
    have := (lt_div_iff₀ ha₁₂_pos).mp hκ_high
    linarith
  exact ⟨hκ_pos, lt_min (div_pos hcV hκ_pos) hcW⟩

/-- **Remark 6, bullet 1 (`AFT_arxiv.tex:812`, vanishing of `μ / M₀ ^ 2` for small initial
moments)**: for fixed Hurwitz parameters (`α ≥ 0`, `π_LF, π_FL > 0`, `eMin ≤ eMax`,
`IsHurwitzMomentParams`) and strictly positive initial Gibbs partition value `M₀ > 0`, the
well-preparedness ratio `prop2WellPreparedThreshold ... V₀ W₀ / M₀ ^ 2` tends to `0` as
`(V₀, W₀) → (0, 0)` within `[0, ∞) × [0, ∞)`. -/
theorem tendsto_prop2WellPreparedThreshold_zero (kind : DiffusionKind) (d : ℕ)
    {α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax M₀ : ℝ}
    (hα : 0 ≤ α) (hπ_LF : 0 < π_LF) (hπ_FL : 0 < π_FL) (he : eMin ≤ eMax)
    (hM₀ : 0 < M₀)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax p.1 p.2 / M₀ ^ 2)
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
  have hμ₀_pos : 0 < hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax :=
    (hurwitz_weight_decay_pos hα hπ_LF hπ_FL he hhur).2
  have hM₀_sq_pos : 0 < M₀ ^ 2 := sq_pos_of_pos hM₀
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  set μ₀ := hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax
  let f : ℝ × ℝ → ℝ := fun p ↦ (1 / κ + ρ₀ * ρ₁) * (κ * p.1 + p.2)
  have hf : Tendsto f (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
    have hV : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) :=
      (continuous_fst.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
    have hW : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) :=
      (continuous_snd.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
    simpa [f] using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hV).add hW)
  have hsqrt : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (f p))
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at h1
    exact h1
  have hterm1 :
      Tendsto
        (fun p : ℝ × ℝ ↦
          c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁) * (2 * Real.sqrt (f p) / μ₀))
        (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
    have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt).div
      (tendsto_const_nhds (x := μ₀)) hμ₀_pos.ne'
    have hmul := (tendsto_const_nhds (x := c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁))).mul hdiv
    rw [mul_zero, zero_div, mul_zero] at hmul
    exact hmul
  have hterm2 :
      Tendsto
        (fun p : ℝ × ℝ ↦ c₂ * σ_F ^ 2 * diffusionDimFactor kind d * (f p / μ₀))
        (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
    have hdiv := hf.div (tendsto_const_nhds (x := μ₀)) hμ₀_pos.ne'
    have hmul := (tendsto_const_nhds (x := c₂ * σ_F ^ 2 * diffusionDimFactor kind d)).mul hdiv
    rw [zero_div, mul_zero] at hmul
    exact hmul
  have hnum :
      Tendsto
        (fun p : ℝ × ℝ ↦
          prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax p.1 p.2)
        (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) (𝓝 0) := by
    have hmul :=
      (tendsto_const_nhds (x := 2 * α * Real.exp (-2 * α * eMin))).mul (hterm1.add hterm2)
    rw [add_zero, mul_zero] at hmul
    exact hmul
  have hdiv := hnum.div (tendsto_const_nhds (x := M₀ ^ 2)) hM₀_sq_pos.ne'
  rw [zero_div] at hdiv
  exact hdiv

/-- **Remark 6, bullet 1 (`AFT_arxiv.tex:812`, satisfaction of `(\ref{eq:assumption_mu})` for small
initial moments)**: under the hypotheses of `tendsto_prop2WellPreparedThreshold_zero`, there exists
`δ > 0` such that whenever `0 ≤ V₀ ≤ δ` and `0 ≤ W₀ ≤ δ`, the initial well-preparedness condition
`μ / M₀ ^ 2 ≤ 3 / 4` (`(\ref{eq:assumption_mu})`) holds. -/
theorem exists_prop2WellPreparedThreshold_le_of_small_init (kind : DiffusionKind) (d : ℕ)
    {α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax M₀ : ℝ}
    (hα : 0 ≤ α) (hπ_LF : 0 < π_LF) (hπ_FL : 0 < π_FL) (he : eMin ≤ eMax)
    (hM₀ : 0 < M₀)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ V₀ W₀ : ℝ, 0 ≤ V₀ → V₀ ≤ δ → 0 ≤ W₀ → W₀ ≤ δ →
        prop2WellPreparedThreshold kind d α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ / M₀ ^ 2 ≤
          3 / 4 := by
  have ht := tendsto_prop2WellPreparedThreshold_zero kind d (ν_F := ν_F) (σ_F := σ_F)
    (c₁ := c₁) (c₂ := c₂) hα hπ_LF hπ_FL he hM₀ hhur
  rw [Metric.tendsto_nhdsWithin_nhds] at ht
  obtain ⟨δ, hδ_pos, hδ⟩ := ht (3 / 4) (by norm_num)
  refine ⟨δ / 2, half_pos hδ_pos, fun V₀ W₀ hV₀ hV₀_le hW₀ hW₀_le ↦ ?_⟩
  have hmem : (V₀, W₀) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨hV₀, hW₀⟩
  have hdist : dist (V₀, W₀) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hV₀, abs_of_nonneg hW₀]
    exact max_lt (lt_of_le_of_lt hV₀_le (half_lt_self hδ_pos))
      (lt_of_le_of_lt hW₀_le (half_lt_self hδ_pos))
  have hval := hδ hmem hdist
  rw [Real.dist_eq, sub_zero] at hval
  exact (le_abs_self _).trans hval.le

/-- **Remark 6, bullet 2 (`AFT_arxiv.tex:810–816`, dimension-independence under anisotropic
diffusion)**: for `.anisotropic` diffusion, the effective diffusion coefficient `σTilde`, the
Hurwitz moment stability predicate `IsHurwitzMomentParams`, and the initial well-preparedness
threshold `prop2WellPreparedThreshold` are completely independent of the ambient dimension `d`. -/
theorem remark6_anisotropic_dim_independent (d₁ d₂ : ℕ)
    (α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ : ℝ) :
    effectiveDiffusionCoeff .anisotropic d₁ σ_F α eMin eMax =
        effectiveDiffusionCoeff .anisotropic d₂ σ_F α eMin eMax ∧
      (IsHurwitzMomentParams .anisotropic d₁ α π_LF π_FL ν_F σ_F eMin eMax ↔
        IsHurwitzMomentParams .anisotropic d₂ α π_LF π_FL ν_F σ_F eMin eMax) ∧
      prop2WellPreparedThreshold .anisotropic d₁ α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ =
        prop2WellPreparedThreshold .anisotropic d₂ α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ :=
  ⟨rfl, ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩, rfl⟩

/-- **Laplace Principle (`(\ref{eq:laplace})` and Proposition 2 `α → ∞` limit)**: if `E` is
continuous with global lower bound `eMin` attained at some point `xMin` where every open ball
around `xMin` carries strictly positive initial density integral `∫_{ball xMin r} g₀ > 0`, then
`gibbsModulus E g₀ eMin α → 0` as `α → ∞`, and hence the Proposition 2 upper bound converges to
`eMin` as `α → ∞`. -/
theorem laplace_principle_gibbsModulus_tendsto_zero {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {g₀ : EuclideanSpace ℝ (Fin d) → ℝ} {eMin : ℝ}
    (hE_cont : Continuous E) (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hg₀_int : Integrable g₀ volume) (hg₀_mass : ∫ x, g₀ x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x)
    {xMin : EuclideanSpace ℝ (Fin d)} (hxMin_eq : E xMin = eMin)
    (hxMin_supp : ∀ r : ℝ, 0 < r → 0 < ∫ x in Metric.ball xMin r, g₀ x ∂volume) :
    Tendsto (gibbsModulus E g₀ eMin) atTop (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ eMin + gibbsModulus E g₀ eMin α + Real.log 2 / α)
        atTop (𝓝 eMin) := by
  have hmod : Tendsto (gibbsModulus E g₀ eMin) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_at : ContinuousAt E xMin := hE_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨r, hr_pos, hr_ball⟩ := hcont_at (ε / 2) (half_pos hε)
    set m_ball := ∫ x in Metric.ball xMin r, g₀ x ∂volume
    have hm_ball_pos : 0 < m_ball := hxMin_supp r hr_pos
    refine ⟨max 1 (2 * |Real.log m_ball| / ε + 1), fun α hα ↦ ?_⟩
    have hα_ge1 : 1 ≤ α := (le_max_left _ _).trans hα
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
    have hw_int := integrable_gibbsWeight hα_pos.le hE_cont.measurable hg₀_nonneg hg₀_int hE_low
    have hM_upper : gibbsPartition E α g₀ ≤ Real.exp (-α * eMin) := by
      calc
        gibbsPartition E α g₀ ≤ ∫ x, Real.exp (-α * eMin) * g₀ x ∂volume := by
              refine integral_mono hw_int (hg₀_int.const_mul _) fun x ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (hg₀_nonneg x)
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hα_pos.le))
        _ = Real.exp (-α * eMin) * ∫ x, g₀ x ∂volume := integral_const_mul _ _
        _ = Real.exp (-α * eMin) := by rw [hg₀_mass, mul_one]
    have hM_lower : Real.exp (-α * (eMin + ε / 2)) * m_ball ≤ gibbsPartition E α g₀ := by
      have hset :
          ∫ x in Metric.ball xMin r, Real.exp (-α * E x) * g₀ x ∂volume ≤
            gibbsPartition E α g₀ :=
        setIntegral_le_integral hw_int (ae_of_all _ fun x ↦
          mul_nonneg (Real.exp_nonneg _) (hg₀_nonneg x))
      have hball_lb :
          Real.exp (-α * (eMin + ε / 2)) * m_ball ≤
            ∫ x in Metric.ball xMin r, Real.exp (-α * E x) * g₀ x ∂volume := by
        calc
          Real.exp (-α * (eMin + ε / 2)) * m_ball
            = ∫ x in Metric.ball xMin r, Real.exp (-α * (eMin + ε / 2)) * g₀ x ∂volume := by
                rw [integral_const_mul]
          _ ≤ ∫ x in Metric.ball xMin r, Real.exp (-α * E x) * g₀ x ∂volume := by
                refine setIntegral_mono_on (hg₀_int.integrableOn.const_mul _) hw_int.integrableOn
                  measurableSet_ball fun x hx ↦ ?_
                refine mul_le_mul_of_nonneg_right ?_ (hg₀_nonneg x)
                have hdist := hr_ball hx
                rw [Real.dist_eq, hxMin_eq] at hdist
                have hEx_le : E x ≤ eMin + ε / 2 := by
                  linarith [(abs_lt.mp hdist).2]
                exact Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonpos_left hEx_le (neg_nonpos.mpr hα_pos.le))
      exact hball_lb.trans hset
    have hM_pos : 0 < gibbsPartition E α g₀ :=
      (mul_pos (Real.exp_pos _) hm_ball_pos).trans_le hM_lower
    have hmod_nonneg : 0 ≤ gibbsModulus E g₀ eMin α := by
      have hlog_u := Real.log_le_log hM_pos hM_upper
      rw [Real.log_exp] at hlog_u
      rw [gibbsModulus_def]
      have h1 : eMin ≤ -(1 / α) * Real.log (gibbsPartition E α g₀) := by
        have hmul : α * eMin ≤ -Real.log (gibbsPartition E α g₀) := by linarith
        calc
          eMin = (α * eMin) / α := by field_simp [hα_pos.ne']
          _ ≤ (-Real.log (gibbsPartition E α g₀)) / α :=
                div_le_div_of_nonneg_right hmul hα_pos.le
          _ = -(1 / α) * Real.log (gibbsPartition E α g₀) := by ring
      linarith
    have hmod_upper : gibbsModulus E g₀ eMin α ≤ ε / 2 - (1 / α) * Real.log m_ball := by
      have hlog_l := Real.log_le_log (mul_pos (Real.exp_pos _) hm_ball_pos) hM_lower
      rw [Real.log_mul (Real.exp_pos _).ne' hm_ball_pos.ne', Real.log_exp] at hlog_l
      rw [gibbsModulus_def]
      have h1 : -(1 / α) * Real.log (gibbsPartition E α g₀) ≤
          eMin + ε / 2 - (1 / α) * Real.log m_ball := by
        have hmul : -Real.log (gibbsPartition E α g₀) ≤ α * (eMin + ε / 2) - Real.log m_ball := by
          linarith
        calc
          -(1 / α) * Real.log (gibbsPartition E α g₀)
            = (-Real.log (gibbsPartition E α g₀)) / α := by ring
          _ ≤ (α * (eMin + ε / 2) - Real.log m_ball) / α :=
                div_le_div_of_nonneg_right hmul hα_pos.le
          _ = eMin + ε / 2 - (1 / α) * Real.log m_ball := by
                field_simp [hα_pos.ne']
      linarith
    have hlog_small : -(1 / α) * Real.log m_ball < ε / 2 := by
      have hα_ge2 : 2 * |Real.log m_ball| / ε + 1 ≤ α := (le_max_right _ _).trans hα
      have h1 : 2 * |Real.log m_ball| / ε < α := by linarith
      have h2 : 2 * |Real.log m_ball| < α * ε := (div_lt_iff₀ hε).mp h1
      have h3 : -Real.log m_ball ≤ |Real.log m_ball| := neg_le_abs _
      calc
        -(1 / α) * Real.log m_ball = (-Real.log m_ball) / α := by ring
        _ ≤ |Real.log m_ball| / α := div_le_div_of_nonneg_right h3 hα_pos.le
        _ < ε / 2 := by
              rw [div_lt_div_iff₀ hα_pos zero_lt_two]
              linarith [mul_comm α ε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmod_nonneg]
    linarith
  refine ⟨hmod, ?_⟩
  have hlog2_tendsto : Tendsto (fun α : ℝ ↦ Real.log 2 / α) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (|Real.log 2| / ε + 1), fun α hα ↦ ?_⟩
    have hα_pos : 0 < α := zero_lt_one.trans_le ((le_max_left _ _).trans hα)
    have h1 : |Real.log 2| / ε < α := by linarith [(le_max_right _ _).trans hα]
    have h2 : |Real.log 2| < α * ε := (div_lt_iff₀ hε).mp h1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
    linarith [mul_comm α ε]
  simpa using (tendsto_const_nhds.add hmod).add hlog2_tendsto

end Papers.arxiv_2306_09199
