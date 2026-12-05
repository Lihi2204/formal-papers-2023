module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.PathwiseUniqueness

import PaperLib.Probability.StochasticCalculus.LipschitzSDE

/-!
# Stopped Lyapunov Expectation Bounds for the Stochastic SIR Model

This module proves the stopped reciprocal Lyapunov expectation bound for the truncated stochastic
SIR system on `Γ_k` (Section 2.1 of Li and Xiao, `arXiv:2309.08126v1`):
`𝔼[V(X_k(T ∧ τ_k))] ≤ V(S₀, I₀, R₀) e^{C T}`,
where `V(S, I, R) = 1 / S + 1 / I + 1 / R`, `τ_k = inf {t ≥ 0 | X_k(t) ∉ Γ_k}`, and
`C = β B₀ + 2 μ + γ + σ² B₀²` with `B₀ = max (S₀ + I₀ + R₀) (Λ / μ)`.

## Main declarations

* `Papers.arxiv_2309_08126.stopped_lyapunov_expectation_le`

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Section 2.1):
  * Theorem 2.1, equations `\label{EV}` and `\label{gronwall}`:
    `stopped_lyapunov_expectation_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

section StoppedLyapunovExpectation

private lemma lyapunovV_nonneg_of_pos {s i r : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) (hr : 0 ≤ r) :
    0 ≤ lyapunovV s i r := by
  rw [lyapunovV_apply]
  positivity

private lemma term_abs_inv_sq_mul_le {R x prod : ℝ} (hR : 0 < R) (hx0 : 0 < x)
    (hx_inv : x⁻¹ ≤ R) (hprod : prod ≤ R ^ 2) (hprod_nn : 0 ≤ prod) (c : ℝ) (hc : 0 < c) :
    |-(x ^ 2)⁻¹ * (c * prod)| ≤ R ^ 2 * (c * R ^ 2) := by
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hx0)]
  have h1 : (x ^ 2)⁻¹ ≤ R ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) hx_inv 2
  have h2 : |c * prod| ≤ c * R ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hc.le hprod_nn)]
    exact mul_le_mul_of_nonneg_left hprod hc.le
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

private lemma lyapunovGenerator_abs_le (p : StochasticSIRParams) {R s i r : ℝ}
    (hR : 0 < R) (hs0 : 0 < s) (hi0 : 0 < i) (hr0 : 0 < r)
    (hsR : s ≤ R) (hiR : i ≤ R) (hrR : r ≤ R)
    (hs_inv : s⁻¹ ≤ R) (hi_inv : i⁻¹ ≤ R) (hr_inv : r⁻¹ ≤ R) :
    |lyapunovGenerator p s i r| ≤
      (p.Λ + p.β * R ^ 2 + p.μ * R) * R ^ 2 +
      (1 / 2) * (2 * R ^ 3) * (p.σ * R ^ 2) ^ 2 +
      (p.β * R ^ 2 + (p.μ + p.γ) * R) * R ^ 2 +
      (1 / 2) * (2 * R ^ 3) * (p.σ * R ^ 2) ^ 2 +
      (p.γ * R + p.μ * R) * R ^ 2 := by
  have hexp : Real.exp (-p.α * i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hα.le) hi0.le)
  have hinc_nn : 0 ≤ Real.exp (-p.α * i) * s * i :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hs0.le) hi0.le
  have hinc : Real.exp (-p.α * i) * s * i ≤ R ^ 2 := by
    have h1 : Real.exp (-p.α * i) * s ≤ R := by
      simpa using mul_le_mul hexp hsR hs0.le zero_le_one
    calc Real.exp (-p.α * i) * s * i ≤ R * R := mul_le_mul h1 hiR hi0.le hR.le
      _ = R ^ 2 := (sq R).symm
  have hσinc : (p.σ * (Real.exp (-p.α * i) * s * i)) ^ 2 ≤ (p.σ * R ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg p.hσ.le hinc_nn) (mul_le_mul_of_nonneg_left hinc p.hσ.le) 2
  rw [lyapunovGenerator_apply]
  have b1 : |-(s ^ 2)⁻¹ * (p.Λ - p.β * Real.exp (-p.α * i) * s * i - p.μ * s)| ≤
      (p.Λ + p.β * R ^ 2 + p.μ * R) * R ^ 2 := by
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hs0), mul_comm]
    have h1 : (s ^ 2)⁻¹ ≤ R ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hs_inv 2
    have h2 : |p.Λ - p.β * Real.exp (-p.α * i) * s * i - p.μ * s| ≤
        p.Λ + p.β * R ^ 2 + p.μ * R := by
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_of_pos p.hΛ]
      · rw [abs_of_nonneg (by have := p.hβ; positivity),
          show p.β * Real.exp (-p.α * i) * s * i = p.β * (Real.exp (-p.α * i) * s * i) by ring]
        exact mul_le_mul_of_nonneg_left hinc p.hβ.le
      · rw [abs_of_nonneg (mul_nonneg p.hμ.le hs0.le)]
        exact mul_le_mul_of_nonneg_left hsR p.hμ.le
    exact mul_le_mul h2 h1 (inv_nonneg.mpr (sq_nonneg _))
      (by have := p.hΛ; have := p.hβ; have := p.hμ; positivity)
  have b2 : |(1 / 2) * (2 * (s ^ 3)⁻¹) * (-p.σ * Real.exp (-p.α * i) * s * i) ^ 2| ≤
      (1 / 2) * (2 * R ^ 3) * (p.σ * R ^ 2) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (s ^ 3)⁻¹ ≤ R ^ 3 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hs_inv 3
    have h2 : (-p.σ * Real.exp (-p.α * i) * s * i) ^ 2 ≤ (p.σ * R ^ 2) ^ 2 := by
      rw [show -p.σ * Real.exp (-p.α * i) * s * i =
        -(p.σ * (Real.exp (-p.α * i) * s * i)) by ring, neg_sq]
      exact hσinc
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)) h2 (sq_nonneg _) (by have := p.hσ; positivity)
  have b3 : |-(i ^ 2)⁻¹ * (p.β * Real.exp (-p.α * i) * s * i - (p.μ + p.γ) * i)| ≤
      (p.β * R ^ 2 + (p.μ + p.γ) * R) * R ^ 2 := by
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hi0), mul_comm]
    have h1 : (i ^ 2)⁻¹ ≤ R ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hi0.le) hi_inv 2
    have h2 : |p.β * Real.exp (-p.α * i) * s * i - (p.μ + p.γ) * i| ≤
        p.β * R ^ 2 + (p.μ + p.γ) * R := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by have := p.hβ; positivity),
          show p.β * Real.exp (-p.α * i) * s * i = p.β * (Real.exp (-p.α * i) * s * i) by ring]
        exact mul_le_mul_of_nonneg_left hinc p.hβ.le
      · rw [abs_of_nonneg (mul_nonneg p.add_pos_rates.le hi0.le)]
        exact mul_le_mul_of_nonneg_left hiR p.add_pos_rates.le
    exact mul_le_mul h2 h1 (inv_nonneg.mpr (sq_nonneg _))
      (by have := p.hβ; have := p.hμ; have := p.hγ; positivity)
  have b4 : |(1 / 2) * (2 * (i ^ 3)⁻¹) * (p.σ * Real.exp (-p.α * i) * s * i) ^ 2| ≤
      (1 / 2) * (2 * R ^ 3) * (p.σ * R ^ 2) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (i ^ 3)⁻¹ ≤ R ^ 3 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hi0.le) hi_inv 3
    have h2 : (p.σ * Real.exp (-p.α * i) * s * i) ^ 2 ≤ (p.σ * R ^ 2) ^ 2 := by
      rw [show p.σ * Real.exp (-p.α * i) * s * i = p.σ * (Real.exp (-p.α * i) * s * i) by ring]
      exact hσinc
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)) h2 (sq_nonneg _) (by have := p.hσ; positivity)
  have b5 : |-(r ^ 2)⁻¹ * (p.γ * i - p.μ * r)| ≤ (p.γ * R + p.μ * R) * R ^ 2 := by
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hr0), mul_comm]
    have h1 : (r ^ 2)⁻¹ ≤ R ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hr_inv 2
    have h2 : |p.γ * i - p.μ * r| ≤ p.γ * R + p.μ * R := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg p.hγ.le hi0.le)]
        exact mul_le_mul_of_nonneg_left hiR p.hγ.le
      · rw [abs_of_nonneg (mul_nonneg p.hμ.le hr0.le)]
        exact mul_le_mul_of_nonneg_left hrR p.hμ.le
    exact mul_le_mul h2 h1 (inv_nonneg.mpr (sq_nonneg _))
      (by have := p.hγ; have := p.hμ; positivity)
  have h12 := (abs_add_le _ _).trans (add_le_add b1 b2)
  have h34 := (abs_add_le _ _).trans (add_le_add b3 b4)
  have h1234 := (abs_add_le _ _).trans (add_le_add h12 h34)
  exact ((abs_add_le _ _).trans (add_le_add h1234 b5)).trans_eq (by ring)

theorem stopped_lyapunov_expectation_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B P}
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (p : StochasticSIRParams) {S₀ I₀ R₀ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_sol : IsBrownianSDESystemSolution hB (fun _ ↦ ![S₀, I₀, R₀])
      (truncDrift p ((k : ℝ) + 1)) (truncDiff p ((k : ℝ) + 1)) X)
    (hX0 : ∀ (i : Fin 3) (ω : Ω), X i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i)
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω))
    (hX_sa : ∀ i : Fin 3, StronglyAdapted ℱ (X i))
    (h0_box : (![S₀, I₀, R₀] : Fin 3 → ℝ) ∈ gammaBox3 k) (T : ℝ≥0) :
    let B₀ : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ)
    let C : ℝ := p.β * B₀ + 2 * p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2
    ∫ ω, MeasureTheory.stoppedProcess
        (fun t ω ↦ lyapunovV (X 0 t ω) (X 1 t ω) (X 2 t ω)) (exitTimeGammaBox X k) T ω ∂P ≤
      lyapunovV S₀ I₀ R₀ * Real.exp (C * T) := by
  intro B₀ C
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τ := exitTimeGammaBox X k
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTimeGammaBox hX_sa hX_cont k
  have hX_pred (i : Fin 3) : IsStronglyPredictable ℱ (X i) :=
    (hX_sa i).isStronglyPredictable_of_continuous (hX_cont i)
  have hX_ito (i : Fin 3) :=
    ((isBrownianSDESystemSolution_iff.mp hX_sol) i).isItoProcess hcB (hX_pred i)
  have hX_mem_box (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
      (fun i ↦ X i t ω) ∈ gammaBox3 (k + 1) :=
    closure_gammaBox3_subset hk (Nat.lt_succ_self k)
      (mem_closure_gammaBox3_of_le_exitTime hX_cont
        (by convert h0_box using 1; ext i; exact hX0 i ω) ht)
  let Rk : ℝ := (k : ℝ) + 1
  have hRk_pos : 0 < Rk := by dsimp [Rk]; positivity
  have hX_pos_le (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
      (1 : ℝ) / Rk < X 0 t ω ∧ X 0 t ω < Rk ∧
      (1 : ℝ) / Rk < X 1 t ω ∧ X 1 t ω < Rk ∧
      (1 : ℝ) / Rk < X 2 t ω ∧ X 2 t ω < Rk := by
    have hm := hX_mem_box t ω ht
    rw [mem_gammaBox3_iff, mem_gammaBox_iff, Nat.cast_add, Nat.cast_one] at hm
    exact hm
  have hinv_contDiff : ContDiffOn ℝ 2 Inv.inv (Set.Ioi (0 : ℝ)) :=
    (contDiffOn_inv (𝕜 := ℝ)).mono fun _ hx ↦ ne_of_gt hx
  have hderiv_inv {x : ℝ} (hx : 0 < x) : deriv Inv.inv x = -(x ^ 2)⁻¹ :=
    (hasDerivAt_inv hx.ne').deriv
  have hderiv2_inv {x : ℝ} (hx : 0 < x) : deriv (deriv Inv.inv) x = 2 * (x ^ 3)⁻¹ := by
    have hfun : EqOn (deriv Inv.inv) (fun y : ℝ ↦ -(y ^ 2)⁻¹) (Set.Ioi 0) :=
      fun y hy ↦ hderiv_inv hy
    rw [hfun.deriv isOpen_Ioi hx]
    have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)⁻¹) (-(-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2)) x :=
      ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).neg
    rw [hd.deriv]
    have hxne : x ≠ 0 := hx.ne'
    field_simp; ring
  have hcomp (i : Fin 3) := (hX_ito i).stoppedProcess_comp_contDiffOn hτ isOpen_Ioi
    hinv_contDiff measurable_inv (.of_forall fun ω t ht ↦ by
      have hp := hX_pos_le t ω ht
      have hk1 : (0 : ℝ) < 1 / Rk := by positivity
      fin_cases i
      · exact lt_trans hk1 hp.1
      · exact lt_trans hk1 hp.2.2.1
      · exact lt_trans hk1 hp.2.2.2.2.1)
  have hV_ito := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  let V_stop : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess
    (fun t ω ↦ lyapunovV (X 0 t ω) (X 1 t ω) (X 2 t ω)) τ
  have hV_eq : ((MeasureTheory.stoppedProcess (fun t ω ↦ (X 0 t ω)⁻¹) τ +
      MeasureTheory.stoppedProcess (fun t ω ↦ (X 1 t ω)⁻¹) τ) +
      MeasureTheory.stoppedProcess (fun t ω ↦ (X 2 t ω)⁻¹) τ) = V_stop := by
    ext t ω
    simp only [Pi.add_apply, MeasureTheory.stoppedProcess, V_stop, lyapunovV_apply, one_div]
  rw [hV_eq] at hV_ito
  let μ_V : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if (t : WithTop ℝ≥0) ≤ τ ω then lyapunovGenerator p (X 0 t ω) (X 1 t ω) (X 2 t ω) else 0
  have hμV_eq :
      (((fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          deriv Inv.inv (X 0 t ω) * truncDrift p Rk (fun j ↦ X j t ω) 0 +
          (1 / 2) * deriv (deriv Inv.inv) (X 0 t ω) *
            (truncDiff p Rk (fun j ↦ X j t ω) 0) ^ 2 else 0) +
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          deriv Inv.inv (X 1 t ω) * truncDrift p Rk (fun j ↦ X j t ω) 1 +
          (1 / 2) * deriv (deriv Inv.inv) (X 1 t ω) *
            (truncDiff p Rk (fun j ↦ X j t ω) 1) ^ 2 else 0) +
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          deriv Inv.inv (X 2 t ω) * truncDrift p Rk (fun j ↦ X j t ω) 2 +
          (1 / 2) * deriv (deriv Inv.inv) (X 2 t ω) *
            (truncDiff p Rk (fun j ↦ X j t ω) 2) ^ 2 else 0) = μ_V := by
    ext t ω
    dsimp only [Pi.add_apply, μ_V]
    by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [ht, ↓reduceIte]
      have hp := hX_pos_le t ω ht
      have hk1 : (0 : ℝ) < 1 / Rk := by positivity
      have hs0 : 0 < X 0 t ω := lt_trans hk1 hp.1
      have hi0 : 0 < X 1 t ω := lt_trans hk1 hp.2.2.1
      have hr0 : 0 < X 2 t ω := lt_trans hk1 hp.2.2.2.2.1
      have hmem := hX_mem_box t ω ht
      have htr := (trunc_eqOn_gammaBox3_succ p k).1 hmem
      have hdf := (trunc_eqOn_gammaBox3_succ p k).2 hmem
      dsimp only [Rk]
      rw [htr, hdf,
        hderiv_inv hs0, hderiv2_inv hs0, hderiv_inv hi0, hderiv2_inv hi0,
        hderiv_inv hr0, hderiv2_inv hr0,
        sirDrift_zero, sirDrift_one, sirDrift_two,
        sirDiff_zero, sirDiff_one, sirDiff_two, lyapunovGenerator_apply]
      ring
    · simp only [ht, ↓reduceIte, add_zero]
  rw [hμV_eq] at hV_ito
  let σ_V : ℝ≥0 → Ω → ℝ :=
    (((fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv Inv.inv (X 0 t ω) * truncDiff p Rk (fun j ↦ X j t ω) 0 else 0) +
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv Inv.inv (X 1 t ω) * truncDiff p Rk (fun j ↦ X j t ω) 1 else 0) +
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv Inv.inv (X 2 t ω) * truncDiff p Rk (fun j ↦ X j t ω) 2 else 0)
  have hσV_bdd : ∀ s ω, |σ_V s ω| ≤ 2 * (Rk ^ 2 * (p.σ * Rk ^ 2)) := by
    intro s ω
    dsimp only [Pi.add_apply, σ_V]
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · simp only [hs, ↓reduceIte]
      have hp := hX_pos_le s ω hs
      have hk1 : (0 : ℝ) < 1 / Rk := by positivity
      have hs0 : 0 < X 0 s ω := lt_trans hk1 hp.1
      have hi0 : 0 < X 1 s ω := lt_trans hk1 hp.2.2.1
      have hmem := hX_mem_box s ω hs
      have hdf := (trunc_eqOn_gammaBox3_succ p k).2 hmem
      dsimp only [Rk]
      rw [hdf, hderiv_inv hs0, hderiv_inv hi0,
        sirDiff_zero, sirDiff_one, sirDiff_two, mul_zero, add_zero]
      have hexp_le1 : Real.exp (-p.α * X 1 s ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [p.hα])
      have hs_inv : (X 0 s ω)⁻¹ ≤ Rk := by
        rw [inv_le_comm₀ hs0 hRk_pos]; simpa only [one_div] using hp.1.le
      have hi_inv : (X 1 s ω)⁻¹ ≤ Rk := by
        rw [inv_le_comm₀ hi0 hRk_pos]; simpa only [one_div] using hp.2.2.1.le
      have hprod_le : Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω ≤ Rk ^ 2 := by
        have h1 : Real.exp (-p.α * X 1 s ω) * X 0 s ω ≤ Rk := by
          simpa using mul_le_mul hexp_le1 hp.2.1.le hs0.le zero_le_one
        calc Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω ≤ Rk * Rk :=
            mul_le_mul h1 hp.2.2.2.1.le hi0.le hRk_pos.le
          _ = Rk ^ 2 := (sq Rk).symm
      have hprod_nn : 0 ≤ Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω := by positivity
      have hterm0 : |-(X 0 s ω ^ 2)⁻¹ * (-p.σ * Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω)| ≤
          Rk ^ 2 * (p.σ * Rk ^ 2) := by
        have hrew : -(X 0 s ω ^ 2)⁻¹ * (-p.σ * Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω) =
            -(-(X 0 s ω ^ 2)⁻¹ * (p.σ * (Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω))) := by
          ring
        rw [hrew, abs_neg]
        exact term_abs_inv_sq_mul_le hRk_pos hs0 hs_inv hprod_le hprod_nn p.σ p.hσ
      have hterm1 : |-(X 1 s ω ^ 2)⁻¹ * (p.σ * Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω)| ≤
          Rk ^ 2 * (p.σ * Rk ^ 2) := by
        rw [show -(X 1 s ω ^ 2)⁻¹ * (p.σ * Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω) =
          -(X 1 s ω ^ 2)⁻¹ * (p.σ * (Real.exp (-p.α * X 1 s ω) * X 0 s ω * X 1 s ω)) by ring]
        exact term_abs_inv_sq_mul_le hRk_pos hi0 hi_inv hprod_le hprod_nn p.σ p.hσ
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [hs, ite_false, add_zero, abs_zero]
      have := p.hσ; have := hRk_pos; positivity
  have hσV_bi : BrownianIntegrable ℱ P σ_V :=
    brownianIntegrable_of_isStronglyPredictable_bdd
      hV_ito.locallyBrownianIntegrable_diff.isStronglyPredictable
      (by have := p.hσ; have := hRk_pos; positivity) hσV_bdd
  have hV_bound (t : ℝ≥0) (ω : Ω) : 0 ≤ V_stop t ω ∧ V_stop t ω ≤ 3 * Rk := by
    have hpt (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) ≤ τ ω) :
        0 ≤ lyapunovV (X 0 u ω) (X 1 u ω) (X 2 u ω) ∧
          lyapunovV (X 0 u ω) (X 1 u ω) (X 2 u ω) ≤ 3 * Rk := by
      have hp := hX_pos_le u ω hu
      have hk1 : (0 : ℝ) < 1 / Rk := by positivity
      have hs0 : 0 < X 0 u ω := lt_trans hk1 hp.1
      have hi0 : 0 < X 1 u ω := lt_trans hk1 hp.2.2.1
      have hr0 : 0 < X 2 u ω := lt_trans hk1 hp.2.2.2.2.1
      rw [lyapunovV_apply]
      have h1 : 1 / X 0 u ω ≤ Rk := by
        rw [div_le_iff₀ hs0]
        have h1' := (div_lt_iff₀ hRk_pos).mp hp.1
        linarith
      have h2 : 1 / X 1 u ω ≤ Rk := by
        rw [div_le_iff₀ hi0]
        have h2' := (div_lt_iff₀ hRk_pos).mp hp.2.2.1
        linarith
      have h3 : 1 / X 2 u ω ≤ Rk := by
        rw [div_le_iff₀ hr0]
        have h3' := (div_lt_iff₀ hRk_pos).mp hp.2.2.2.2.1
        linarith
      exact ⟨by positivity, by linarith⟩
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · dsimp [V_stop]; rw [MeasureTheory.stoppedProcess_eq_of_le hle]; exact hpt t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [hτw, WithTop.coe_le_coe] at hle
        have hut : u ≤ t := (lt_of_not_ge hle).le
        dsimp [V_stop]
        rw [MeasureTheory.stoppedProcess_eq_of_ge (hτw ▸ WithTop.coe_le_coe.mpr hut),
          show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hpt u (hτw ▸ le_rfl)
  have hV_int (t : ℝ≥0) : Integrable (V_stop t) P :=
    Integrable.of_bound
      ((hV_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (3 * Rk) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV_bound t ω).1]; exact (hV_bound t ω).2)
  have hV0 (ω : Ω) : V_stop 0 ω = lyapunovV S₀ I₀ R₀ := by
    dsimp [V_stop]
    rw [MeasureTheory.stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
    simp [hX0 0 ω, hX0 1 ω, hX0 2 ω]
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (div_pos p.hΛ p.hμ) (le_max_right _ _)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; have := p.hβ; have := p.hμ; have := p.hγ; have := p.hσ; positivity
  have hpop_bound := ae_population_bound_up_to_exitTime hcB p hk hX_sol hX0 hX_cont hX_sa h0_box
  let M_gen : ℝ :=
    (p.Λ + p.β * Rk ^ 2 + p.μ * Rk) * Rk ^ 2 +
    (1 / 2) * (2 * Rk ^ 3) * (p.σ * Rk ^ 2) ^ 2 +
    (p.β * Rk ^ 2 + (p.μ + p.γ) * Rk) * Rk ^ 2 +
    (1 / 2) * (2 * Rk ^ 3) * (p.σ * Rk ^ 2) ^ 2 +
    (p.γ * Rk + p.μ * Rk) * Rk ^ 2
  have hM_gen_nn : 0 ≤ M_gen := by
    dsimp only [M_gen]
    have := p.hΛ; have := p.hβ; have := p.hμ; have := p.hγ; have := p.hσ; positivity
  have hμV_bdd (s : ℝ≥0) (ω : Ω) : |μ_V s ω| ≤ M_gen := by
    dsimp only [μ_V]
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · simp only [hs, ↓reduceIte]
      have hp := hX_pos_le s ω hs
      have hk1 : (0 : ℝ) < 1 / Rk := by positivity
      have hs0 : 0 < X 0 s ω := lt_trans hk1 hp.1
      have hi0 : 0 < X 1 s ω := lt_trans hk1 hp.2.2.1
      have hr0 : 0 < X 2 s ω := lt_trans hk1 hp.2.2.2.2.1
      have hs_inv : (X 0 s ω)⁻¹ ≤ Rk := by
        rw [inv_le_comm₀ hs0 hRk_pos]; simpa only [one_div] using hp.1.le
      have hi_inv : (X 1 s ω)⁻¹ ≤ Rk := by
        rw [inv_le_comm₀ hi0 hRk_pos]; simpa only [one_div] using hp.2.2.1.le
      have hr_inv : (X 2 s ω)⁻¹ ≤ Rk := by
        rw [inv_le_comm₀ hr0 hRk_pos]; simpa only [one_div] using hp.2.2.2.2.1.le
      exact lyapunovGenerator_abs_le p hRk_pos hs0 hi0 hr0
        hp.2.1.le hp.2.2.2.1.le hp.2.2.2.2.2.le hs_inv hi_inv hr_inv
    · simp only [hs, ite_false, abs_zero]; exact hM_gen_nn
  let f : ℝ → ℝ := fun t ↦ ∫ ω, V_stop t.toNNReal ω ∂P
  have hf_bdd : ∀ t : ℝ, f t ≤ 3 * Rk := fun t ↦
    (integral_mono (hV_int t.toNNReal) (integrable_const _) fun ω ↦ (hV_bound t.toNNReal ω).2).trans
      (by simp)
  have hf_int : ∀ t, 0 ≤ t → IntegrableOn f (Set.Ioc 0 t) := by
    intro t _
    have hmeas_V : Measurable (Function.uncurry V_stop) :=
      (hV_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    have hf_smeas : StronglyMeasurable f :=
      (hmeas_V.stronglyMeasurable.comp_measurable
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).integral_prod_right'
    refine Integrable.of_bound hf_smeas.aestronglyMeasurable (3 * Rk) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ (hV_bound s.toNNReal ω).1)]
    exact hf_bdd s
  have hf_le : ∀ t, 0 ≤ t → f t ≤ lyapunovV S₀ I₀ R₀ + C * ∫ s in Set.Ioc 0 t, f s := by
    intro t ht
    let t_nn : ℝ≥0 := t.toNNReal
    have ht_eq : (t_nn : ℝ) = t := Real.coe_toNNReal t ht
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t_nn)) := ⟨by simp⟩
    have hmart0 : ∫ ω, hB.localItoIntegral σ_V t_nn ω ∂P = 0 := by
      rw [integral_congr_ae
        ((hB.localItoIntegral_eq_itoIntegral_indist hcB hσV_bi).ae_eq_eval t_nn)]
      exact hB.integral_itoIntegral_eq_zero hcB hσV_bi t_nn
    have hdrift_int (ω : Ω) : IntegrableOn (fun s ↦ μ_V s ω) (Set.Ioc 0 t_nn) nnvolume :=
      Integrable.of_bound
        (((hV_ito.stronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        M_gen (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hμV_bdd s ω)
    have hV_int_Ioc (ω : Ω) : IntegrableOn (fun s ↦ V_stop s ω) (Set.Ioc 0 t_nn) nnvolume :=
      Integrable.of_bound
        (((hV_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (3 * Rk) (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hV_bound s ω).1]; exact (hV_bound s ω).2)
    have hpt_ae : ∀ᵐ ω ∂P, V_stop t_nn ω ≤
        lyapunovV S₀ I₀ R₀ + C * (∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) +
          hB.localItoIntegral σ_V t_nn ω := by
      filter_upwards [hV_ito.eq_indist, hpop_bound] with ω hVeq hpopω
      have h1 := hVeq t_nn
      rw [h1, hV0 ω]
      have hmono : ∫ s in Set.Ioc 0 t_nn, μ_V s ω ∂nnvolume ≤
          ∫ s in Set.Ioc 0 t_nn, C * V_stop s ω ∂nnvolume := by
        refine setIntegral_mono_on (hdrift_int ω) ((hV_int_Ioc ω).const_mul C)
          measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [μ_V]
        by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
        · simp only [hs, ↓reduceIte]
          have hp := hX_pos_le s ω hs
          have hk1 : (0 : ℝ) < 1 / Rk := by positivity
          have hs0 : 0 < X 0 s ω := lt_trans hk1 hp.1
          have hi0 : 0 < X 1 s ω := lt_trans hk1 hp.2.2.1
          have hr0 : 0 < X 2 s ω := lt_trans hk1 hp.2.2.2.2.1
          have hB_s := hpopω s hs
          dsimp only [V_stop]
          rw [MeasureTheory.stoppedProcess_eq_of_le hs]
          exact lyapunovGenerator_le p hB₀_pos hs0 hi0 hr0 hB_s.1 hB_s.2.1 hB_s.2.2
        · simp only [hs, ite_false]
          exact mul_nonneg hC_nn (hV_bound s ω).1
      rw [integral_const_mul] at hmono
      linarith
    have hmeas_V : Measurable (Function.uncurry V_stop) :=
      (hV_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    have hint_V_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) P := by
      refine Integrable.of_bound
        (hmeas_V.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
        ((3 * Rk) * (t_nn : ℝ)) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s ↦ (hV_bound s ω).1)]
      exact (integral_mono (hV_int_Ioc ω) (integrableOn_const (by simp))
        fun s ↦ (hV_bound s ω).2).trans (by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm])
    have hloc_int : Integrable (fun ω ↦ hB.localItoIntegral σ_V t_nn ω) P :=
      ((hB.memLp_itoIntegral hcB hσV_bi t_nn).integrable one_le_two).congr
        (((hB.localItoIntegral_eq_itoIntegral_indist hcB hσV_bi).ae_eq_eval t_nn).symm)
    have hRHS_int : Integrable (fun ω ↦
        lyapunovV S₀ I₀ R₀ + C * (∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) +
          hB.localItoIntegral σ_V t_nn ω) P :=
      ((integrable_const _).add (hint_V_int.const_mul C)).add hloc_int
    have hint_le : f t ≤ ∫ ω,
        (lyapunovV S₀ I₀ R₀ + C * (∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) +
          hB.localItoIntegral σ_V t_nn ω) ∂P :=
      integral_mono_ae (hV_int t_nn) hRHS_int hpt_ae
    have hint_eval : ∫ ω,
        (lyapunovV S₀ I₀ R₀ + C * (∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) +
          hB.localItoIntegral σ_V t_nn ω) ∂P =
        lyapunovV S₀ I₀ R₀ + C * ∫ s in Set.Ioc 0 t, f s := by
      have ha1 : Integrable (fun _ : Ω ↦ lyapunovV S₀ I₀ R₀) P := integrable_const _
      have ha2 : Integrable (fun ω ↦ C * ∫ s in Set.Ioc 0 t_nn, V_stop s ω ∂nnvolume) P :=
        hint_V_int.const_mul C
      have ha12 := integral_add ha1 ha2
      have ha123 := integral_add (ha1.add ha2) hloc_int
      dsimp only [Pi.add_apply] at ha12 ha123
      rw [ha123, ha12, integral_const, probReal_univ, one_smul, integral_const_mul,
        hmart0, add_zero]
      congr 2
      have hprod_int : Integrable (Function.uncurry V_stop)
          ((nnvolume.restrict (Set.Ioc 0 t_nn)).prod P) := by
        refine Integrable.of_bound hmeas_V.aestronglyMeasurable (3 * Rk) ?_
        filter_upwards with q
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (hV_bound q.1 q.2).1]; exact (hV_bound q.1 q.2).2
      have hprod_swap : Integrable (Function.uncurry (flip V_stop))
          (P.prod (nnvolume.restrict (Set.Ioc 0 t_nn))) := hprod_int.swap
      have hswap := integral_integral_swap hprod_swap
      dsimp only [flip] at hswap
      rw [hswap, ← ht_eq,
        ← integral_timeMeasure_eq_setIntegral t_nn (fun y : ℝ≥0 ↦ ∫ x : Ω, V_stop y x ∂P),
        timeMeasure_def, nnvolume_def]
    linarith
  have h0_pos : (0 : ℝ) < 1 / (k : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk))
  rw [mem_gammaBox3_iff, mem_gammaBox_iff] at h0_box
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0_box
  have hV₀_nn : 0 ≤ lyapunovV S₀ I₀ R₀ :=
    lyapunovV_nonneg_of_pos (lt_trans h0_pos h0_box.1).le
      (lt_trans h0_pos h0_box.2.2.1).le (lt_trans h0_pos h0_box.2.2.2.2.1).le
  have hgron := gronwall_integral_le hC_nn hV₀_nn (by positivity) T.coe_nonneg
    (fun t _ ↦ hf_bdd t) hf_int hf_le
  dsimp [f] at hgron
  rwa [Real.toNNReal_coe] at hgron

end StoppedLyapunovExpectation

end Papers.arxiv_2309_08126

end
