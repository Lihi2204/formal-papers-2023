module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Krishnaswami, T. R. Vishnu,
   "Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model",
   arXiv:2312.13122 (v1), https://arxiv.org/abs/2312.13122, DOI:
   https://doi.org/10.1016/j.physd.2024.134170. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_13122.Model

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Variational Approximation and First-Order Perturbation Theory for Quantum Screwons

Formalizes Sections 2 and 3 (`s:variational-principle` and `s:First-order-perturbation-theory`,
Eqs. 10–18) of Krishnaswami and Vishnu (`arXiv:2312.13122v1`):
1. The variational trial wavefunction $\varrho_{\mathrm{try}}(r)$ (Eq. 11), its positivity on
   $(0, \infty)$, asymptotics as $r \to 0^+$ and $r \to \infty$ (Eq. 10), and square
   integrability on $(0, \infty)$.
2. The Rayleigh–Ritz variational ground-state upper bound (Eq. 13).
3. Exact weak-coupling ($\lambda = 0$) generalized Laguerre radial eigenfunctions (Eq. 12) and
   energies $E_{p,l}^{(0)}$ (Eq. 15).
4. Perturbative splitting $H = H_0 + \lambda H_1 + \lambda^2 H_2$ (Eq. 14), $n = 0$ radial
   normalization and eigenvalue equation (Eq. 16), first-order energy correction $E_{0,l}^{(1)}$
   (Eq. 17), and unit-parameter evaluation at $l = 0$ (Eq. 18).

## Main declarations
- `trialWavefunction`, `trialWavefunction_pos`, `trialWavefunction_tendsto_zero`,
  `trialWavefunction_tendsto_atTop`, `trialWavefunction_sq_integrable`: variational ansatz.
- `rayleigh_ritz_ground_state_bound`: Rayleigh–Ritz variational lower bound.
- `weakCouplingLaguerreRadial`, `weakCouplingEnergy`, `weakCouplingLaguerreRadial_eigen`: exact
  $\lambda = 0$ generalized Laguerre eigenfunctions and energy levels.
- `radialOpH0`, `radialOpH1`, `radialOpH2`, `radialOp_eq_perturbative_split`: perturbative split.
- `unperturbedGroundRadial`, `unperturbedGroundRadial_norm_sq_eq_one`,
  `unperturbedGroundRadial_eigen`, `firstOrderEnergy`, `firstOrderEnergy_integral_eq`,
  `groundState_firstOrder_unit_params`: unperturbed ground states and first-order shifts.

## Source correspondence
- `Screwon-Spectrum.tex` (`s:variational-principle`, lines 221–255,
  Eqs. 10–13; `s:First-order-perturbation-theory`, lines 257–286, Eqs. 14–18).

## Formalization notes
- Eq. 12 (line 238) writes $L_p^{|l|}(-\sqrt{\mu} k r^2 / \hbar)$; the radial ODE requires the
  positive argument $L_p^{|l|}(\sqrt{\mu} |k| r^2 / \hbar)$.
- Eq. 15 (line 269) indexes radial nodes by $n = p \in \mathbb{N}$ (vs. $p = (n - |l|)/2$ at
  line 239).
- Line 281 states $l = 1$ before evaluating $E_{0,0} = 2 - \lambda/2 + \mathcal{O}(\lambda^2)$
  in Eq. 18 (line 283).
-/

namespace Papers.arxiv_2312_13122

open Filter MeasureTheory Polynomial Set
open scoped Topology InnerProductSpace Nat

public noncomputable section

/-! ### Section 2: Variational Trial Wavefunction and Rayleigh–Ritz Bound -/

/-- Variational trial radial wavefunction `ϱ_try(r)` in sector `l` with parameter `ζ ≥ 0` (Eq. 11).
-/
def trialWavefunction (hbar mu k m lam pz zeta : ℝ) (l : ℤ) (r : ℝ) : ℝ :=
  r ^ ((|l| : ℝ) + 1 / 2) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) *
    Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
      (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam)))

/-- Definitional expansion of `trialWavefunction`. -/
theorem trialWavefunction_def (hbar mu k m lam pz zeta : ℝ) (l : ℤ) (r : ℝ) :
    trialWavefunction hbar mu k m lam pz zeta l r =
      r ^ ((|l| : ℝ) + 1 / 2) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) *
        Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
          (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) := by
  dsimp only [trialWavefunction]

/-- Pointwise evaluation of `trialWavefunction`. -/
@[simp]
theorem trialWavefunction_apply (hbar mu k m lam pz zeta : ℝ) (l : ℤ) (r : ℝ) :
    trialWavefunction hbar mu k m lam pz zeta l r =
      r ^ ((|l| : ℝ) + 1 / 2) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) *
        Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
          (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) := by
  dsimp only [trialWavefunction]

/-- `trialWavefunction` is strictly positive on `(0, ∞)` whenever `ζ ≥ 0`. -/
theorem trialWavefunction_pos (hbar mu k m lam pz : ℝ) {zeta : ℝ} (hzeta : 0 ≤ zeta)
    (l : ℤ) {r : ℝ} (hr : 0 < r) :
    0 < trialWavefunction hbar mu k m lam pz zeta l r := by
  rw [trialWavefunction_def]
  have hnum : 0 < r ^ ((|l| : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hr _
  have hpow : 0 ≤ r ^ ((|l| : ℝ) + 3 / 2) := (Real.rpow_pos_of_pos hr _).le
  have hden : 0 < 1 + zeta * r ^ ((|l| : ℝ) + 3 / 2) := by positivity
  exact mul_pos (div_pos hnum hden) (Real.exp_pos _)

/-- Short-distance asymptotic `ϱ_try(r) / r^(|l| + 1/2) → 1` as `r → 0⁺` (Eq. 10). -/
theorem trialWavefunction_tendsto_zero (hbar mu k m lam pz zeta : ℝ) (l : ℤ) :
    Tendsto (fun r ↦ trialWavefunction hbar mu k m lam pz zeta l r / r ^ ((|l| : ℝ) + 1 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hexp_pos : 0 < (|l| : ℝ) + 3 / 2 := by
    have : (0 : ℝ) ≤ (|l| : ℝ) := by positivity
    linarith
  have heq :
      (fun r ↦ trialWavefunction hbar mu k m lam pz zeta l r / r ^ ((|l| : ℝ) + 1 / 2)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun r ↦ (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2))⁻¹ *
        Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
          (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hne : r ^ ((|l| : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    rw [trialWavefunction_def, div_eq_mul_inv]
    field_simp [hne]
  refine Tendsto.congr' heq.symm ?_
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ ((|l| : ℝ) + 3 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    ((Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans
      (by simp [Real.zero_rpow hexp_pos.ne'])
  have hden : Tendsto (fun r : ℝ ↦ 1 + zeta * r ^ ((|l| : ℝ) + 3 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hrpow.const_mul zeta)
  have harg : Tendsto
      (fun r : ℝ ↦ -(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
        (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ -(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
        (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) := by
      fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
    have h0 : -(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
        ((0 : ℝ) ^ 3 / 3 + alphaCoeff mu k m lam pz * (0 : ℝ) / (2 * betaCoeff mu k lam)) = 0 := by
      ring
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  simpa using (hden.inv₀ one_ne_zero).mul (Real.continuous_exp.continuousAt.tendsto.comp harg)

/-- At `ζ = 0`, `trialWavefunction` equals `r^(|l| + 1/2) exp(...)`. -/
theorem trialWavefunction_zeta_zero (hbar mu k m lam pz : ℝ) (l : ℤ) (r : ℝ) :
    trialWavefunction hbar mu k m lam pz 0 l r =
      r ^ ((|l| : ℝ) + 1 / 2) *
        Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
          (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) := by
  simp

/-- Large-distance asymptotic for `ζ > 0`: ratio of `trialWavefunction` to
`ζ⁻¹ r⁻¹ exp(...)` tends to `1` as `r → ∞` (Eq. 10). -/
theorem trialWavefunction_tendsto_atTop (hbar mu k m lam pz : ℝ) {zeta : ℝ} (hzeta : 0 < zeta)
    (l : ℤ) :
    Tendsto
      (fun r ↦
        trialWavefunction hbar mu k m lam pz zeta l r /
          (zeta⁻¹ * r⁻¹ *
            Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
              (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam)))))
      atTop (𝓝 1) := by
  have hexp_pos : 0 < (|l| : ℝ) + 3 / 2 := by
    have : (0 : ℝ) ≤ (|l| : ℝ) := by positivity
    linarith
  have heq :
      (fun r ↦
        trialWavefunction hbar mu k m lam pz zeta l r /
          (zeta⁻¹ * r⁻¹ *
            Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
              (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))))) =ᶠ[atTop]
      fun r ↦ ((zeta * r ^ ((|l| : ℝ) + 3 / 2))⁻¹ + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hexp_ne : Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
        (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hpow_split : r ^ ((|l| : ℝ) + 1 / 2) * r = r ^ ((|l| : ℝ) + 3 / 2) := by
      calc r ^ ((|l| : ℝ) + 1 / 2) * r
          = r ^ ((|l| : ℝ) + 1 / 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((|l| : ℝ) + 1 / 2 + 1) := (Real.rpow_add hr _ _).symm
        _ = r ^ ((|l| : ℝ) + 3 / 2) := by ring_nf
    have hzr_ne : zeta * r ^ ((|l| : ℝ) + 3 / 2) ≠ 0 :=
      (mul_pos hzeta (Real.rpow_pos_of_pos hr _)).ne'
    have hden_ne : 1 + zeta * r ^ ((|l| : ℝ) + 3 / 2) ≠ 0 := by
      have : 0 < zeta * r ^ ((|l| : ℝ) + 3 / 2) := mul_pos hzeta (Real.rpow_pos_of_pos hr _)
      linarith
    have hinv_sum : ((zeta * r ^ ((|l| : ℝ) + 3 / 2))⁻¹ + 1)⁻¹ =
        (zeta * r ^ ((|l| : ℝ) + 3 / 2)) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) := by
      field_simp [hzr_ne, hden_ne]
    rw [trialWavefunction_def, mul_div_mul_right _ _ hexp_ne, hinv_sum]
    calc (r ^ ((|l| : ℝ) + 1 / 2) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2))) / (zeta⁻¹ * r⁻¹)
        = (zeta * (r ^ ((|l| : ℝ) + 1 / 2) * r)) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) := by
          field_simp [hzeta.ne', hr.ne', hden_ne]
      _ = (zeta * r ^ ((|l| : ℝ) + 3 / 2)) / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) := by
          rw [hpow_split]
  refine Tendsto.congr' heq.symm ?_
  have htop : Tendsto (fun r : ℝ ↦ zeta * r ^ ((|l| : ℝ) + 3 / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).const_mul_atTop hzeta
  have hinv : Tendsto (fun r : ℝ ↦ (zeta * r ^ ((|l| : ℝ) + 3 / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hsum : Tendsto (fun r : ℝ ↦ (zeta * r ^ ((|l| : ℝ) + 3 / 2))⁻¹ + 1) atTop (𝓝 1) := by
    simpa using hinv.add tendsto_const_nhds
  simpa using hsum.inv₀ one_ne_zero

private lemma linear_le_cubic_add_const {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → b * r ≤ a * r ^ 3 + K := by
  by_cases hb : b ≤ 0
  · refine ⟨0, fun r hr ↦ ?_⟩
    have h1 : b * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hr
    have h2 : 0 ≤ a * r ^ 3 + 0 := by positivity
    exact h1.trans h2
  · push Not at hb
    set R : ℝ := Real.sqrt (b / a)
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
    refine ⟨b * R, fun r hr ↦ ?_⟩
    rcases le_total r R with hrR | hRr
    · have h1 : b * r ≤ b * R := mul_le_mul_of_nonneg_left hrR hb.le
      have h2 : 0 ≤ a * r ^ 3 := by positivity
      linarith
    · have hsq : b / a ≤ r ^ 2 := by
        rw [← hR_sq]
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hR_nonneg, abs_of_nonneg hr])
      have hmul : b ≤ a * r ^ 2 := by
        have h := (div_le_iff₀ ha).mp hsq
        linarith
      have hcub : b * r ≤ a * r ^ 3 := by nlinarith
      have hK : 0 ≤ b * R := mul_nonneg hb.le hR_nonneg
      linarith

/-- Square integrability of `trialWavefunction` on `(0, ∞)` for `ℏ > 0`, `μ > 0`, `β > 0`,
`ζ ≥ 0`. -/
theorem trialWavefunction_sq_integrable {hbar mu k lam zeta : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hbeta : 0 < betaCoeff mu k lam) (hzeta : 0 ≤ zeta)
    (m pz : ℝ) (l : ℤ) :
    IntegrableOn (fun r ↦ (trialWavefunction hbar mu k m lam pz zeta l r) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr (by positivity)) hhbar
  set d : ℝ := c * (alphaCoeff mu k m lam pz / (2 * betaCoeff mu k lam))
  obtain ⟨K, hK⟩ := linear_le_cubic_add_const (show 0 < c / 3 by positivity) (-2 * d)
  set s : ℝ := 2 * (|l| : ℝ) + 1
  have hs : -1 < s := by
    have : (0 : ℝ) ≤ (|l| : ℝ) := by positivity
    linarith
  have hdom : IntegrableOn
      (fun r : ℝ ↦ Real.exp K * (r ^ s * Real.exp (-(c / 3) * r ^ (3 : ℝ)))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs (by norm_num : (0 : ℝ) < 3)
      (by positivity : 0 < c / 3)).const_mul (Real.exp K)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun r ↦ (trialWavefunction hbar mu k m lam pz zeta l r) ^ 2)
        (Set.Ioi 0) := by
      intro r hr
      have hr' : 0 < r := hr
      have hpow1 : ContinuousAt (fun x : ℝ ↦ x ^ ((|l| : ℝ) + 1 / 2)) r :=
        continuousAt_id.rpow_const (Or.inl hr'.ne')
      have hpow2 : ContinuousAt (fun x : ℝ ↦ x ^ ((|l| : ℝ) + 3 / 2)) r :=
        continuousAt_id.rpow_const (Or.inl hr'.ne')
      have hden : 1 + zeta * r ^ ((|l| : ℝ) + 3 / 2) ≠ 0 := by
        have : 0 ≤ r ^ ((|l| : ℝ) + 3 / 2) := (Real.rpow_pos_of_pos hr' _).le
        positivity
      have hnum_cont : ContinuousAt
          (fun x : ℝ ↦ x ^ ((|l| : ℝ) + 1 / 2) / (1 + zeta * x ^ ((|l| : ℝ) + 3 / 2))) r :=
        hpow1.div (continuousAt_const.add (continuousAt_const.mul hpow2)) hden
      have hexp_cont : ContinuousAt
          (fun x : ℝ ↦ Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
            (x ^ 3 / 3 + alphaCoeff mu k m lam pz * x / (2 * betaCoeff mu k lam)))) r := by
        fun_prop
      exact ((hnum_cont.mul hexp_cont).pow 2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), trialWavefunction_def, mul_pow, div_pow]
    have hden_ge : 1 ≤ 1 + zeta * r ^ ((|l| : ℝ) + 3 / 2) := by
      have : 0 ≤ r ^ ((|l| : ℝ) + 3 / 2) := (Real.rpow_pos_of_pos hr _).le
      linarith [mul_nonneg hzeta this]
    have hden_sq_ge : 1 ≤ (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) ^ 2 := by nlinarith
    have hrat_le : (r ^ ((|l| : ℝ) + 1 / 2)) ^ 2 / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) ^ 2 ≤
        r ^ s := by
      have hsq_eq : (r ^ ((|l| : ℝ) + 1 / 2)) ^ 2 = r ^ s := by
        rw [← Real.rpow_natCast (r ^ ((|l| : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hr.le]
        congr 1; simp [s]; ring
      rw [hsq_eq]
      exact div_le_self (Real.rpow_pos_of_pos hr _).le hden_sq_ge
    have hexp_le : (Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
        (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam)))) ^ 2 ≤
        Real.exp K * Real.exp (-(c / 3) * r ^ (3 : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have harg_eq : ((2 : ℕ) : ℝ) * (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
          (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam))) =
          -(2 * c / 3) * r ^ 3 + (-2 * d) * r := by
        dsimp only [c, d]; push_cast; ring
      have hlin := hK r hr.le
      have hc_nonneg : 0 ≤ c * r ^ 3 / 3 := by positivity
      rw [harg_eq, Real.rpow_ofNat]
      linarith
    calc (r ^ ((|l| : ℝ) + 1 / 2)) ^ 2 / (1 + zeta * r ^ ((|l| : ℝ) + 3 / 2)) ^ 2 *
          (Real.exp (-(Real.sqrt (2 * mu * betaCoeff mu k lam) / hbar) *
            (r ^ 3 / 3 + alphaCoeff mu k m lam pz * r / (2 * betaCoeff mu k lam)))) ^ 2
        ≤ r ^ s * (Real.exp K * Real.exp (-(c / 3) * r ^ (3 : ℝ))) :=
          mul_le_mul hrat_le hexp_le (sq_nonneg _) (Real.rpow_pos_of_pos hr _).le
      _ = Real.exp K * (r ^ s * Real.exp (-(c / 3) * r ^ (3 : ℝ))) := by ring

/-- **Rayleigh–Ritz ground-state upper bound** (Eq. 13): if `H` is bounded below by `E₀` in
quadratic form on a real inner product space `E`, then for every nonzero trial state `ψ`,
`⟪ψ, H ψ⟫ / ⟪ψ, ψ⟫ ≥ E₀`. -/
theorem rayleigh_ritz_ground_state_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E →ₗ[ℝ] E) {E₀ : ℝ}
    (hE₀ : ∀ phi : E, E₀ * ⟪phi, phi⟫_ℝ ≤ ⟪phi, H phi⟫_ℝ)
    {ψ : E} (hψ : ψ ≠ 0) :
    E₀ ≤ ⟪ψ, H ψ⟫_ℝ / ⟪ψ, ψ⟫_ℝ :=
  (le_div_iff₀ (real_inner_self_pos.mpr hψ)).mpr (hE₀ ψ)

/-! ### Weak-Coupling (`λ = 0`) Generalized Laguerre Radial Eigenfunctions -/

private lemma natAbs_cast_eq (l : ℤ) : ((|l|.natAbs : ℕ) : ℝ) = (|l| : ℝ) := by
  have h : ((|l|.natAbs : ℤ) : ℝ) = ((|l| : ℤ) : ℝ) :=
    congrArg Int.cast (Int.natAbs_of_nonneg (abs_nonneg l))
  simp only [Int.cast_abs] at h
  exact h

/-- Exact normalized radial eigenfunction at `λ = 0` in terms of `Polynomial.genLaguerre`
(Eq. 12). -/
def weakCouplingLaguerreRadial (hbar mu k : ℝ) (p : ℕ) (l : ℤ) (r : ℝ) : ℝ :=
  let a : ℝ := Real.sqrt mu * |k| / hbar
  let nAbs : ℕ := |l|.natAbs
  Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ)) *
    r ^ ((|l| : ℝ) + 1 / 2) *
    Real.exp (-(a * r ^ 2 / 2)) *
    (Polynomial.genLaguerre ℝ nAbs p).eval (a * r ^ 2)

/-- Definitional expansion of `weakCouplingLaguerreRadial`. -/
theorem weakCouplingLaguerreRadial_def (hbar mu k : ℝ) (p : ℕ) (l : ℤ) (r : ℝ) :
    weakCouplingLaguerreRadial hbar mu k p l r =
      let a : ℝ := Real.sqrt mu * |k| / hbar
      let nAbs : ℕ := |l|.natAbs
      Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ)) *
        r ^ ((|l| : ℝ) + 1 / 2) *
        Real.exp (-(a * r ^ 2 / 2)) *
        (Polynomial.genLaguerre ℝ nAbs p).eval (a * r ^ 2) := by
  dsimp only [weakCouplingLaguerreRadial]

/-- Pointwise evaluation of `weakCouplingLaguerreRadial`. -/
@[simp]
theorem weakCouplingLaguerreRadial_apply (hbar mu k : ℝ) (p : ℕ) (l : ℤ) (r : ℝ) :
    weakCouplingLaguerreRadial hbar mu k p l r =
      let a : ℝ := Real.sqrt mu * |k| / hbar
      let nAbs : ℕ := |l|.natAbs
      Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ)) *
        r ^ ((|l| : ℝ) + 1 / 2) *
        Real.exp (-(a * r ^ 2 / 2)) *
        (Polynomial.genLaguerre ℝ nAbs p).eval (a * r ^ 2) := by
  dsimp only [weakCouplingLaguerreRadial]

/-- Exact unperturbed energy spectrum `E_{p,l}^{(0)}` at `λ = 0` (Eq. 15). -/
def weakCouplingEnergy (hbar mu k m pz : ℝ) (p : ℕ) (l : ℤ) : ℝ :=
  (2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
    pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2

/-- Definitional expansion of `weakCouplingEnergy`. -/
theorem weakCouplingEnergy_def (hbar mu k m pz : ℝ) (p : ℕ) (l : ℤ) :
    weakCouplingEnergy hbar mu k m pz p l =
      (2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
        pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2 := by
  dsimp only [weakCouplingEnergy]

/-- Pointwise evaluation of `weakCouplingEnergy`. -/
@[simp]
theorem weakCouplingEnergy_apply (hbar mu k m pz : ℝ) (p : ℕ) (l : ℤ) :
    weakCouplingEnergy hbar mu k m pz p l =
      (2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
        pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2 := by
  dsimp only [weakCouplingEnergy]

/-- Closed-form first radial derivative of `weakCouplingLaguerreRadial` for `r > 0`. -/
def weakCouplingLaguerreRadialDeriv (hbar mu k : ℝ) (p : ℕ) (l : ℤ) (r : ℝ) : ℝ :=
  let a : ℝ := Real.sqrt mu * |k| / hbar
  let nAbs : ℕ := |l|.natAbs
  let C : ℝ := Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ))
  let P : ℝ[X] := Polynomial.genLaguerre ℝ nAbs p
  C * r ^ ((|l| : ℝ) - 1 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
    (((|l| : ℝ) + 1 / 2 - a * r ^ 2) * P.eval (a * r ^ 2) +
      2 * a * r ^ 2 * P.derivative.eval (a * r ^ 2))

/-- Closed-form second radial derivative of `weakCouplingLaguerreRadial` for `r > 0`. -/
def weakCouplingLaguerreRadialDeriv2 (hbar mu k : ℝ) (p : ℕ) (l : ℤ) (r : ℝ) : ℝ :=
  let a : ℝ := Real.sqrt mu * |k| / hbar
  let nAbs : ℕ := |l|.natAbs
  let C : ℝ := Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ))
  let P : ℝ[X] := Polynomial.genLaguerre ℝ nAbs p
  C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
    ((((|l| : ℝ) - 1 / 2 - a * r ^ 2) *
        (((|l| : ℝ) + 1 / 2 - a * r ^ 2) * P.eval (a * r ^ 2) +
          2 * a * r ^ 2 * P.derivative.eval (a * r ^ 2))) +
      (-2 * a * r ^ 2 * P.eval (a * r ^ 2) +
        2 * a * r ^ 2 * ((|l| : ℝ) + 5 / 2 - a * r ^ 2) * P.derivative.eval (a * r ^ 2) +
        4 * a ^ 2 * r ^ 4 * P.derivative.derivative.eval (a * r ^ 2)))

private lemma hasDerivAt_weakCouplingLaguerreRadial (hbar mu k : ℝ) (p : ℕ) (l : ℤ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (weakCouplingLaguerreRadial hbar mu k p l)
      (weakCouplingLaguerreRadialDeriv hbar mu k p l r) r := by
  set a : ℝ := Real.sqrt mu * |k| / hbar
  set nAbs : ℕ := |l|.natAbs
  set C : ℝ := Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ))
  set P : ℝ[X] := Polynomial.genLaguerre ℝ nAbs p
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ ((|l| : ℝ) + 1 / 2))
      (((|l| : ℝ) + 1 / 2) * r ^ ((|l| : ℝ) - 1 / 2)) r := by
    have hd := Real.hasDerivAt_rpow_const (p := (|l| : ℝ) + 1 / 2) (Or.inl hr.ne')
    have hpow : ((|l| : ℝ) + 1 / 2) - 1 = (|l| : ℝ) - 1 / 2 := by ring
    rwa [hpow] at hd
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t ^ 2 / 2)))
      (-(a * r) * Real.exp (-(a * r ^ 2 / 2))) r := by
    have harg : HasDerivAt (fun t : ℝ ↦ -(a * t ^ 2 / 2)) (-(a * r)) r := by
      convert (((hasDerivAt_pow 2 r).const_mul a).div_const 2).neg using 1
      push_cast; ring
    simpa [mul_comm] using harg.exp
  have h3 : HasDerivAt (fun t : ℝ ↦ P.eval (a * t ^ 2))
      (P.derivative.eval (a * r ^ 2) * (2 * a * r)) r := by
    have harg : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul a using 1
      push_cast; ring
    simpa [Function.comp_def] using (P.hasDerivAt (a * r ^ 2)).comp r harg
  refine (((h1.const_mul C).mul h2).mul h3).congr_deriv ?_
  have hrpow : r ^ ((|l| : ℝ) + 1 / 2) = r ^ ((|l| : ℝ) - 1 / 2) * r := by
    calc r ^ ((|l| : ℝ) + 1 / 2)
        = r ^ ((|l| : ℝ) - 1 / 2 + 1) := by congr 1; ring
      _ = r ^ ((|l| : ℝ) - 1 / 2) * r ^ (1 : ℝ) := Real.rpow_add hr _ _
      _ = r ^ ((|l| : ℝ) - 1 / 2) * r := by rw [Real.rpow_one]
  dsimp only [weakCouplingLaguerreRadialDeriv, Pi.mul_apply, a, nAbs, C, P]
  rw [hrpow]
  ring

private lemma hasDerivAt_weakCouplingLaguerreRadialDeriv (hbar mu k : ℝ) (p : ℕ) (l : ℤ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (weakCouplingLaguerreRadialDeriv hbar mu k p l)
      (weakCouplingLaguerreRadialDeriv2 hbar mu k p l r) r := by
  set a : ℝ := Real.sqrt mu * |k| / hbar
  set nAbs : ℕ := |l|.natAbs
  set C : ℝ := Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ))
  set P : ℝ[X] := Polynomial.genLaguerre ℝ nAbs p
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ ((|l| : ℝ) - 1 / 2))
      (((|l| : ℝ) - 1 / 2) * r ^ ((|l| : ℝ) - 3 / 2)) r := by
    have hd := Real.hasDerivAt_rpow_const (p := (|l| : ℝ) - 1 / 2) (Or.inl hr.ne')
    have hpow : ((|l| : ℝ) - 1 / 2) - 1 = (|l| : ℝ) - 3 / 2 := by ring
    rwa [hpow] at hd
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t ^ 2 / 2)))
      (-(a * r) * Real.exp (-(a * r ^ 2 / 2))) r := by
    have harg : HasDerivAt (fun t : ℝ ↦ -(a * t ^ 2 / 2)) (-(a * r)) r := by
      convert (((hasDerivAt_pow 2 r).const_mul a).div_const 2).neg using 1
      push_cast; ring
    simpa [mul_comm] using harg.exp
  have harg : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * r) r := by
    convert (hasDerivAt_pow 2 r).const_mul a using 1
    push_cast; ring
  have hP0 : HasDerivAt (fun t : ℝ ↦ P.eval (a * t ^ 2))
      (P.derivative.eval (a * r ^ 2) * (2 * a * r)) r := by
    simpa [Function.comp_def] using (P.hasDerivAt (a * r ^ 2)).comp r harg
  have hP1 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (a * t ^ 2))
      (P.derivative.derivative.eval (a * r ^ 2) * (2 * a * r)) r := by
    simpa [Function.comp_def] using (P.derivative.hasDerivAt (a * r ^ 2)).comp r harg
  have h3a : HasDerivAt (fun t : ℝ ↦ ((|l| : ℝ) + 1 / 2 - a * t ^ 2) * P.eval (a * t ^ 2))
      ((-2 * a * r) * P.eval (a * r ^ 2) +
        ((|l| : ℝ) + 1 / 2 - a * r ^ 2) * (P.derivative.eval (a * r ^ 2) * (2 * a * r))) r := by
    have hcoeff : HasDerivAt (fun t : ℝ ↦ (|l| : ℝ) + 1 / 2 - a * t ^ 2) (-2 * a * r) r := by
      convert harg.const_sub ((|l| : ℝ) + 1 / 2) using 1; ring
    exact hcoeff.mul hP0
  have h3b : HasDerivAt (fun t : ℝ ↦ 2 * a * t ^ 2 * P.derivative.eval (a * t ^ 2))
      ((4 * a * r) * P.derivative.eval (a * r ^ 2) +
        (2 * a * r ^ 2) * (P.derivative.derivative.eval (a * r ^ 2) * (2 * a * r))) r := by
    have hcoeff : HasDerivAt (fun t : ℝ ↦ 2 * a * t ^ 2) (4 * a * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (2 * a) using 1
      push_cast; ring
    exact hcoeff.mul hP1
  refine (((h1.const_mul C).mul h2).mul (h3a.add h3b)).congr_deriv ?_
  have hrpow : r ^ ((|l| : ℝ) - 1 / 2) = r ^ ((|l| : ℝ) - 3 / 2) * r := by
    calc r ^ ((|l| : ℝ) - 1 / 2)
        = r ^ ((|l| : ℝ) - 3 / 2 + 1) := by congr 1; ring
      _ = r ^ ((|l| : ℝ) - 3 / 2) * r ^ (1 : ℝ) := Real.rpow_add hr _ _
      _ = r ^ ((|l| : ℝ) - 3 / 2) * r := by rw [Real.rpow_one]
  dsimp only [weakCouplingLaguerreRadialDeriv2, Pi.mul_apply, Pi.add_apply, a, nAbs, C, P]
  rw [hrpow]
  ring

/-- **Exact weak-coupling radial eigenvalue equation** (Eqs. 12 and 15). -/
theorem weakCouplingLaguerreRadial_eigen_explicit {hbar mu k r : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : k ≠ 0) (hr : 0 < r)
    (m pz : ℝ) (p : ℕ) (l : ℤ) :
    radialOp hbar mu k m 0 pz l r
      (weakCouplingLaguerreRadial hbar mu k p l r)
      (weakCouplingLaguerreRadialDeriv2 hbar mu k p l r) =
    weakCouplingEnergy hbar mu k m pz p l * weakCouplingLaguerreRadial hbar mu k p l r := by
  set a : ℝ := Real.sqrt mu * |k| / hbar
  set nAbs : ℕ := |l|.natAbs
  set C : ℝ := Real.sqrt (2 * a ^ (nAbs + 1) * (p ! : ℝ) / ((p + nAbs)! : ℝ))
  set P : ℝ[X] := Polynomial.genLaguerre ℝ nAbs p
  have hnAbs : (nAbs : ℝ) = (|l| : ℝ) := natAbs_cast_eq l
  have hode := congrArg (Polynomial.eval (a * r ^ 2)) (Polynomial.genLaguerre_ode ℝ nAbs p)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hrpow : r ^ ((|l| : ℝ) + 1 / 2) = r ^ ((|l| : ℝ) - 3 / 2) * r ^ 2 := by
    calc r ^ ((|l| : ℝ) + 1 / 2)
        = r ^ ((|l| : ℝ) - 3 / 2 + (2 : ℝ)) := by congr 1; ring
      _ = r ^ ((|l| : ℝ) - 3 / 2) * r ^ (2 : ℝ) := Real.rpow_add hr _ _
      _ = r ^ ((|l| : ℝ) - 3 / 2) * r ^ 2 := by rw [Real.rpow_two]
  have hd2 : weakCouplingLaguerreRadialDeriv2 hbar mu k p l r =
      C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
        (((l : ℝ) ^ 2 - 1 / 4 - 2 * a * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 +
          a ^ 2 * r ^ 4) * P.eval (a * r ^ 2)) := by
    dsimp only [weakCouplingLaguerreRadialDeriv2]
    congr 1
    have hode' : a * r ^ 2 * P.derivative.derivative.eval (a * r ^ 2) +
        ((|l| : ℝ) + 1 - a * r ^ 2) * P.derivative.eval (a * r ^ 2) +
        (p : ℝ) * P.eval (a * r ^ 2) = 0 := by
      rw [← hnAbs]
      exact hode
    have hsq_abs : (|l| : ℝ) ^ 2 = (l : ℝ) ^ 2 := sq_abs (l : ℝ)
    linear_combination 4 * a * r ^ 2 * hode' + P.eval (a * r ^ 2) * hsq_abs
  have ha_sq : hbar ^ 2 * a ^ 2 = mu * k ^ 2 := by
    dsimp only [a]
    rw [div_pow, mul_pow, Real.sq_sqrt hmu.le, sq_abs]
    field_simp [hhbar.ne']
  have hwf : weakCouplingLaguerreRadial hbar mu k p l r =
      C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
        (r ^ 2 * P.eval (a * r ^ 2)) := by
    dsimp only [weakCouplingLaguerreRadial]; rw [hrpow]; ring
  have _ := hk
  rw [hwf, hd2, weakCouplingEnergy_def, radialOp_def, radialPotential_def, alphaCoeff_def,
    betaCoeff_def]
  set W : ℝ := C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) * P.eval (a * r ^ 2)
  have hL :
      -(hbar ^ 2 / (2 * mu)) *
          (W * ((l : ℝ) ^ 2 - 1 / 4 - 2 * a * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 +
            a ^ 2 * r ^ 4)) +
        ((0 ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - 0 * k * pz / (2 * mu) + k ^ 2 / 2) * r ^ 2 +
            0 ^ 2 * k ^ 2 / (8 * mu) * r ^ 4 +
            hbar ^ 2 / (2 * mu * r ^ 2) * ((l : ℝ) ^ 2 - 1 / 4) +
            hbar * (l : ℝ) * 0 * k * m / (2 * mu) +
            pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * (W * r ^ 2) =
      W * (hbar * (hbar * a) * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 / mu -
        ((hbar ^ 2 * a ^ 2 - mu * k ^ 2) / (2 * mu)) * r ^ 4 +
        (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * r ^ 2) := by
    field_simp [hmu.ne', hr.ne']
    ring
  have hha : hbar * a = Real.sqrt mu * |k| := by
    dsimp only [a]; field_simp [hhbar.ne']
  have hR :
      ((2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * (W * r ^ 2) =
      W * (hbar * (Real.sqrt mu * |k|) * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 / mu +
        (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * r ^ 2) := by
    have hsqrt_ne : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
    have hsqrt_inv : (Real.sqrt mu)⁻¹ = Real.sqrt mu / mu := by
      field_simp [hmu.ne', hsqrt_ne]
      exact (Real.sq_sqrt hmu.le).symm
    rw [div_eq_mul_inv (hbar * |k|), hsqrt_inv]
    ring
  have hW_lhs :
      -(hbar ^ 2 / (2 * mu)) *
          (C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
            (((l : ℝ) ^ 2 - 1 / 4 - 2 * a * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 +
              a ^ 2 * r ^ 4) * P.eval (a * r ^ 2))) +
        ((0 ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - 0 * k * pz / (2 * mu) + k ^ 2 / 2) * r ^ 2 +
            0 ^ 2 * k ^ 2 / (8 * mu) * r ^ 4 +
            hbar ^ 2 / (2 * mu * r ^ 2) * ((l : ℝ) ^ 2 - 1 / 4) +
            hbar * (l : ℝ) * 0 * k * m / (2 * mu) +
            pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) *
          (C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
            (r ^ 2 * P.eval (a * r ^ 2))) =
      -(hbar ^ 2 / (2 * mu)) *
          (W * ((l : ℝ) ^ 2 - 1 / 4 - 2 * a * (2 * (p : ℝ) + (|l| : ℝ) + 1) * r ^ 2 +
            a ^ 2 * r ^ 4)) +
        ((0 ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - 0 * k * pz / (2 * mu) + k ^ 2 / 2) * r ^ 2 +
            0 ^ 2 * k ^ 2 / (8 * mu) * r ^ 4 +
            hbar ^ 2 / (2 * mu * r ^ 2) * ((l : ℝ) ^ 2 - 1 / 4) +
            hbar * (l : ℝ) * 0 * k * m / (2 * mu) +
            pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * (W * r ^ 2) := by
    dsimp only [W]; ring
  have hW_rhs :
      ((2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) *
        (C * r ^ ((|l| : ℝ) - 3 / 2) * Real.exp (-(a * r ^ 2 / 2)) *
          (r ^ 2 * P.eval (a * r ^ 2))) =
      ((2 * (p : ℝ) + (|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * (W * r ^ 2) := by
    dsimp only [W]; ring
  rw [hW_lhs, hW_rhs, hL, hR, ha_sq, hha]
  ring

/-- General derivative-witnessed form of `weakCouplingLaguerreRadial_eigen_explicit`. -/
theorem weakCouplingLaguerreRadial_eigen {hbar mu k r : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : k ≠ 0) (hr : 0 < r)
    (m pz : ℝ) (p : ℕ) (l : ℤ) {rho' rho'' : ℝ → ℝ}
    (h1 : ∀ t > 0, HasDerivAt (weakCouplingLaguerreRadial hbar mu k p l) (rho' t) t)
    (h2 : ∀ t > 0, HasDerivAt rho' (rho'' t) t) :
    radialOp hbar mu k m 0 pz l r
      (weakCouplingLaguerreRadial hbar mu k p l r) (rho'' r) =
    weakCouplingEnergy hbar mu k m pz p l * weakCouplingLaguerreRadial hbar mu k p l r := by
  have hr'_eq : rho' =ᶠ[𝓝 r] weakCouplingLaguerreRadialDeriv hbar mu k p l := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (h1 t ht).unique (hasDerivAt_weakCouplingLaguerreRadial hbar mu k p l ht)
  have hr''_eq : rho'' r = weakCouplingLaguerreRadialDeriv2 hbar mu k p l r :=
    ((h2 r hr).congr_of_eventuallyEq hr'_eq.symm).unique
      (hasDerivAt_weakCouplingLaguerreRadialDeriv hbar mu k p l hr)
  rw [hr''_eq]
  exact weakCouplingLaguerreRadial_eigen_explicit hhbar hmu hk hr m pz p l

/-! ### Section 3: First-Order Perturbation Theory -/

/-- Unperturbed `O(λ⁰)` radial Hamiltonian operator `H₀` (Eq. 14). -/
def radialOpH0 (hbar mu k m pz : ℝ) (l : ℤ) (r rho rho'' : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * mu)) * rho'' +
    ((k ^ 2 / 2) * r ^ 2 +
      (hbar ^ 2 / (2 * mu * r ^ 2)) * ((l : ℝ) ^ 2 - 1 / 4) +
      pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho

/-- First-order `O(λ¹)` perturbation radial operator `H₁` (Eq. 14). -/
def radialOpH1 (hbar mu k m pz : ℝ) (l : ℤ) (r rho : ℝ) : ℝ :=
  (hbar * (l : ℝ) * k * m / (2 * mu) - (k * pz / (2 * mu)) * r ^ 2) * rho

/-- Second-order `O(λ²)` perturbation radial operator `H₂` (Eq. 14). -/
def radialOpH2 (mu k m : ℝ) (r rho : ℝ) : ℝ :=
  ((k ^ 2 * m ^ 2 / (8 * mu)) * r ^ 2 + (k ^ 2 / (8 * mu)) * r ^ 4) * rho

/-- Perturbative splitting `H = H₀ + λ H₁ + λ² H₂` of the radial Schrödinger operator (Eq. 14). -/
theorem radialOp_eq_perturbative_split (hbar mu k m lam pz : ℝ) (l : ℤ) (r rho rho'' : ℝ) :
    radialOp hbar mu k m lam pz l r rho rho'' =
      radialOpH0 hbar mu k m pz l r rho rho'' +
        lam * radialOpH1 hbar mu k m pz l r rho +
        lam ^ 2 * radialOpH2 mu k m r rho := by
  rw [radialOp_def, radialPotential_def, alphaCoeff_def, betaCoeff_def]
  simp only [radialOpH0, radialOpH1, radialOpH2]
  ring

/-- Normalized `n = 0` radial eigenfunction `ϱ_{0,l}^{(0)}(r)` of `H₀` (Eq. 16). -/
def unperturbedGroundRadial (hbar mu k : ℝ) (l : ℤ) (r : ℝ) : ℝ :=
  Real.sqrt (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / ((|l|.natAbs)! : ℝ)) *
    r ^ ((|l| : ℝ) + 1 / 2) *
    Real.exp (-(Real.sqrt mu * k / (2 * hbar)) * r ^ 2)

/-- Definitional expansion of `unperturbedGroundRadial`. -/
theorem unperturbedGroundRadial_def (hbar mu k : ℝ) (l : ℤ) (r : ℝ) :
    unperturbedGroundRadial hbar mu k l r =
      Real.sqrt (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / ((|l|.natAbs)! : ℝ)) *
        r ^ ((|l| : ℝ) + 1 / 2) *
        Real.exp (-(Real.sqrt mu * k / (2 * hbar)) * r ^ 2) := by
  dsimp only [unperturbedGroundRadial]

/-- Pointwise evaluation of `unperturbedGroundRadial`. -/
@[simp]
theorem unperturbedGroundRadial_apply (hbar mu k : ℝ) (l : ℤ) (r : ℝ) :
    unperturbedGroundRadial hbar mu k l r =
      Real.sqrt (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / ((|l|.natAbs)! : ℝ)) *
        r ^ ((|l| : ℝ) + 1 / 2) *
        Real.exp (-(Real.sqrt mu * k / (2 * hbar)) * r ^ 2) := by
  dsimp only [unperturbedGroundRadial]

/-- Unperturbed `n = 0` ground-state energy `E_{0,l}^{(0)}` in sector `l` (Eq. 15). -/
def unperturbedGroundEnergy (hbar mu k m pz : ℝ) (l : ℤ) : ℝ :=
  ((|l| : ℝ) + 1) * (hbar * |k| / Real.sqrt mu) + pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2

/-- For `k > 0`, `unperturbedGroundRadial` equals `weakCouplingLaguerreRadial` at `p = 0`. -/
theorem unperturbedGroundRadial_eq_weakCouplingLaguerreRadial_zero (hbar mu : ℝ)
    {k : ℝ} (hk : 0 < k) (l : ℤ) (r : ℝ) :
    unperturbedGroundRadial hbar mu k l r = weakCouplingLaguerreRadial hbar mu k 0 l r := by
  simp only [unperturbedGroundRadial_def, weakCouplingLaguerreRadial_def, abs_of_pos hk,
    Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, Polynomial.genLaguerre_zero,
    Polynomial.eval_one]
  ring_nf

private lemma unperturbedGroundRadial_sq {hbar mu k : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : 0 < k) (l : ℤ) {r : ℝ} (hr : 0 < r) :
    (unperturbedGroundRadial hbar mu k l r) ^ 2 =
      (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / ((|l|.natAbs)! : ℝ)) *
        (r ^ (2 * ((|l|.natAbs : ℕ) : ℝ) + 1) *
          Real.exp (-(Real.sqrt mu * k / hbar) * r ^ 2)) := by
  have ha : 0 < Real.sqrt mu * k / hbar := by positivity
  have hC_sq : (Real.sqrt (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) /
      ((|l|.natAbs)! : ℝ))) ^ 2 =
      2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / ((|l|.natAbs)! : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [unperturbedGroundRadial_def, mul_pow, mul_pow, hC_sq,
    ← Real.rpow_natCast (r ^ ((|l| : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hr.le, ← Real.exp_nat_mul]
  have h1 : ((|l| : ℝ) + 1 / 2) * (2 : ℕ) = 2 * ((|l|.natAbs : ℕ) : ℝ) + 1 := by
    rw [natAbs_cast_eq]; push_cast; ring
  have h2 : (2 : ℕ) * (-(Real.sqrt mu * k / (2 * hbar)) * r ^ 2) =
      -(Real.sqrt mu * k / hbar) * r ^ 2 := by
    push_cast; ring
  rw [h1, h2]
  ring

private lemma integral_rpow_two_mul_add_one_mul_exp_neg_mul_sq (M : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * (M : ℝ) + 1) * Real.exp (-a * r ^ 2) =
      (M ! : ℝ) / (2 * a ^ (M + 1)) := by
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ (M : ℝ) * Real.exp (-a * y)) (p := 2) zero_lt_two
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (M : ℝ) + 1) (r := a) (by positivity) ha
  have hgam' : ∫ t in Set.Ioi (0 : ℝ), t ^ (M : ℝ) * Real.exp (-a * t) =
      (1 / a) ^ ((M : ℝ) + 1) * Real.Gamma ((M : ℝ) + 1) := by
    simpa only [add_sub_cancel_right, neg_mul] using hgam
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • ((x ^ (2 : ℝ)) ^ (M : ℝ) * Real.exp (-a * x ^ (2 : ℝ)))) =
      2 * ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * (M : ℝ) + 1) * Real.exp (-a * r ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp only [smul_eq_mul, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hp : (r ^ 2) ^ (M : ℝ) = r ^ (2 * (M : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    have hp2 : r * r ^ (2 * (M : ℝ)) = r ^ (2 * (M : ℝ) + 1) := by
      calc r * r ^ (2 * (M : ℝ))
          = r ^ (1 : ℝ) * r ^ (2 * (M : ℝ)) := by rw [Real.rpow_one]
        _ = r ^ (2 * (M : ℝ) + 1) := by rw [← Real.rpow_add hr]; ring_nf
    rw [hp]
    calc 2 * r * (r ^ (2 * (M : ℝ)) * Real.exp (-a * r ^ 2))
        = 2 * ((r * r ^ (2 * (M : ℝ))) * Real.exp (-a * r ^ 2)) := by ring
      _ = 2 * (r ^ (2 * (M : ℝ) + 1) * Real.exp (-a * r ^ 2)) := by rw [hp2]
  rw [hcongr, hgam', Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow ha.le,
    show (a ^ ((M : ℝ) + 1))⁻¹ * (M ! : ℝ) = (M ! : ℝ) / a ^ (M + 1) by
      rw [← Real.rpow_natCast a (M + 1), Nat.cast_add, Nat.cast_one, inv_mul_eq_div]] at hcomp
  linarith [show (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * (M : ℝ) + 1) * Real.exp (-a * r ^ 2)) =
      ((M ! : ℝ) / a ^ (M + 1)) / 2 by linarith,
    show ((M ! : ℝ) / a ^ (M + 1)) / 2 = (M ! : ℝ) / (2 * a ^ (M + 1)) by ring]

/-- Normalization `∫₀^∞ |ϱ_{0,l}^{(0)}(r)|² dr = 1` for `ℏ > 0`, `μ > 0`, `k > 0` (Eq. 16). -/
theorem unperturbedGroundRadial_norm_sq_eq_one {hbar mu k : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : 0 < k) (l : ℤ) :
    ∫ r in Set.Ioi (0 : ℝ), (unperturbedGroundRadial hbar mu k l r) ^ 2 = 1 := by
  set a : ℝ := Real.sqrt mu * k / hbar
  have ha : 0 < a := by positivity
  set nAbs : ℕ := |l|.natAbs
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun _ hr ↦ unperturbedGroundRadial_sq hhbar hmu hk l hr),
    MeasureTheory.integral_const_mul, integral_rpow_two_mul_add_one_mul_exp_neg_mul_sq nAbs ha]
  have hfac : (nAbs ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nAbs.factorial_ne_zero
  dsimp only [a, nAbs]
  field_simp [hfac, ha.ne']

/-- Exact `H₀` eigenvalue equation for `unperturbedGroundRadial` (Eqs. 14–16). -/
theorem unperturbedGroundRadial_eigen {hbar mu k r : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : 0 < k) (hr : 0 < r)
    (m pz : ℝ) (l : ℤ) {rho' rho'' : ℝ → ℝ}
    (h1 : ∀ t > 0, HasDerivAt (unperturbedGroundRadial hbar mu k l) (rho' t) t)
    (h2 : ∀ t > 0, HasDerivAt rho' (rho'' t) t) :
    radialOpH0 hbar mu k m pz l r (unperturbedGroundRadial hbar mu k l r) (rho'' r) =
      (((|l| : ℝ) + 1) * (hbar * k / Real.sqrt mu) + pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) *
        unperturbedGroundRadial hbar mu k l r := by
  have heq_fn : unperturbedGroundRadial hbar mu k l = weakCouplingLaguerreRadial hbar mu k 0 l :=
    funext fun t ↦ unperturbedGroundRadial_eq_weakCouplingLaguerreRadial_zero hbar mu hk l t
  rw [heq_fn] at h1 ⊢
  have heig := weakCouplingLaguerreRadial_eigen hhbar hmu hk.ne' hr m pz 0 l h1 h2
  have hop : radialOp hbar mu k m 0 pz l r
      (weakCouplingLaguerreRadial hbar mu k 0 l r) (rho'' r) =
      radialOpH0 hbar mu k m pz l r
        (weakCouplingLaguerreRadial hbar mu k 0 l r) (rho'' r) := by
    rw [radialOp_def, radialPotential_def, alphaCoeff_def, betaCoeff_def]
    dsimp only [radialOpH0]
    ring
  rw [← hop, heig]
  simp [abs_of_pos hk]

/-- First-order perturbative energy correction
`E_{0,l}^{(1)} = ⟨ψ_{0,l}^{(0)} | H₁ | ψ_{0,l}^{(0)}⟩` (Eq. 17). -/
def firstOrderEnergy (hbar mu k m pz : ℝ) (l : ℤ) : ℝ :=
  k * m * (l : ℝ) * hbar / (2 * mu) -
    (k * pz / (2 * mu)) * ((|l| : ℝ) + 1) * (hbar / (Real.sqrt mu * k))

/-- Definitional expansion of `firstOrderEnergy`. -/
theorem firstOrderEnergy_def (hbar mu k m pz : ℝ) (l : ℤ) :
    firstOrderEnergy hbar mu k m pz l =
      k * m * (l : ℝ) * hbar / (2 * mu) -
        (k * pz / (2 * mu)) * ((|l| : ℝ) + 1) * (hbar / (Real.sqrt mu * k)) := by
  dsimp only [firstOrderEnergy]

/-- Pointwise evaluation of `firstOrderEnergy`. -/
@[simp]
theorem firstOrderEnergy_apply (hbar mu k m pz : ℝ) (l : ℤ) :
    firstOrderEnergy hbar mu k m pz l =
      k * m * (l : ℝ) * hbar / (2 * mu) -
        (k * pz / (2 * mu)) * ((|l| : ℝ) + 1) * (hbar / (Real.sqrt mu * k)) := by
  dsimp only [firstOrderEnergy]

/-- **First-order perturbation energy expectation** (Eq. 17):
`∫₀^∞ ϱ_{0,l}^{(0)}(r) (H₁ ϱ_{0,l}^{(0)})(r) dr = E_{0,l}^{(1)}`. -/
theorem firstOrderEnergy_integral_eq {hbar mu k : ℝ}
    (hhbar : 0 < hbar) (hmu : 0 < mu) (hk : 0 < k) (m pz : ℝ) (l : ℤ) :
    ∫ r in Set.Ioi (0 : ℝ),
      unperturbedGroundRadial hbar mu k l r *
        radialOpH1 hbar mu k m pz l r (unperturbedGroundRadial hbar mu k l r) =
    firstOrderEnergy hbar mu k m pz l := by
  set a : ℝ := Real.sqrt mu * k / hbar
  have ha : 0 < a := by positivity
  set nAbs : ℕ := |l|.natAbs
  set C2 : ℝ := 2 * a ^ (nAbs + 1) / (nAbs ! : ℝ)
  set c0 : ℝ := hbar * (l : ℝ) * k * m / (2 * mu)
  set c2 : ℝ := k * pz / (2 * mu)
  set f0 : ℝ → ℝ := fun r ↦ (c0 * C2) * (r ^ (2 * (nAbs : ℝ) + 1) * Real.exp (-a * r ^ 2))
  set f2 : ℝ → ℝ := fun r ↦
    (c2 * C2) * (r ^ (2 * ((nAbs + 1 : ℕ) : ℝ) + 1) * Real.exp (-a * r ^ 2))
  have hs0 : (-1 : ℝ) < 2 * (nAbs : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (nAbs : ℝ) := Nat.cast_nonneg nAbs; linarith
  have hs2 : (-1 : ℝ) < 2 * ((nAbs + 1 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((nAbs + 1 : ℕ) : ℝ) := Nat.cast_nonneg (nAbs + 1); linarith
  have hint0 : IntegrableOn f0 (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha hs0).const_mul (c0 * C2)
  have hint2 : IntegrableOn f2 (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha hs2).const_mul (c2 * C2)
  have hfun : EqOn
      (fun r ↦ unperturbedGroundRadial hbar mu k l r *
        radialOpH1 hbar mu k m pz l r (unperturbedGroundRadial hbar mu k l r))
      (fun r ↦ f0 r - f2 r) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    have hsq := unperturbedGroundRadial_sq hhbar hmu hk l hr
    have hr2 : r ^ 2 * r ^ (2 * (nAbs : ℝ) + 1) = r ^ (2 * ((nAbs + 1 : ℕ) : ℝ) + 1) := by
      calc r ^ 2 * r ^ (2 * (nAbs : ℝ) + 1)
          = r ^ (2 : ℝ) * r ^ (2 * (nAbs : ℝ) + 1) := by rw [Real.rpow_two]
        _ = r ^ (2 * ((nAbs + 1 : ℕ) : ℝ) + 1) := by
            rw [← Real.rpow_add hr]; congr 1; push_cast; ring
    dsimp only [radialOpH1, f0, f2, c0, c2]
    have hprod : unperturbedGroundRadial hbar mu k l r *
        ((hbar * (l : ℝ) * k * m / (2 * mu) - k * pz / (2 * mu) * r ^ 2) *
          unperturbedGroundRadial hbar mu k l r) =
        (hbar * (l : ℝ) * k * m / (2 * mu)) * (unperturbedGroundRadial hbar mu k l r) ^ 2 -
          (k * pz / (2 * mu)) * (r ^ 2 * (unperturbedGroundRadial hbar mu k l r) ^ 2) := by ring
    rw [hprod, hsq]
    dsimp only [C2, a, nAbs]
    calc (hbar * (l : ℝ) * k * m / (2 * mu)) *
          (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / (|l|.natAbs ! : ℝ) *
            (r ^ (2 * ((|l|.natAbs : ℕ) : ℝ) + 1) *
              Real.exp (-(Real.sqrt mu * k / hbar) * r ^ 2))) -
        (k * pz / (2 * mu)) *
          (r ^ 2 * (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / (|l|.natAbs ! : ℝ) *
            (r ^ (2 * ((|l|.natAbs : ℕ) : ℝ) + 1) *
              Real.exp (-(Real.sqrt mu * k / hbar) * r ^ 2))))
        = (hbar * (l : ℝ) * k * m / (2 * mu) *
            (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / (|l|.natAbs ! : ℝ))) *
            (r ^ (2 * ((|l|.natAbs : ℕ) : ℝ) + 1) *
              Real.exp (-(Real.sqrt mu * k / hbar) * r ^ 2)) -
          (k * pz / (2 * mu) *
            (2 * (Real.sqrt mu * k / hbar) ^ (|l|.natAbs + 1) / (|l|.natAbs ! : ℝ))) *
            ((r ^ 2 * r ^ (2 * ((|l|.natAbs : ℕ) : ℝ) + 1)) *
              Real.exp (-(Real.sqrt mu * k / hbar) * r ^ 2)) := by ring
      _ = _ := by rw [hr2]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
    MeasureTheory.integral_sub hint0 hint2]
  dsimp only [f0, f2]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_rpow_two_mul_add_one_mul_exp_neg_mul_sq nAbs ha,
    integral_rpow_two_mul_add_one_mul_exp_neg_mul_sq (nAbs + 1) ha]
  have hfac : (nAbs ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nAbs.factorial_ne_zero
  have hfac_succ : (((nAbs + 1)! : ℕ) : ℝ) = ((nAbs : ℝ) + 1) * (nAbs ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hha : hbar * a = Real.sqrt mu * k := by
    dsimp only [a]; field_simp [hhbar.ne']
  dsimp only [C2, c0, c2, firstOrderEnergy]
  rw [hfac_succ, ← natAbs_cast_eq l, pow_succ a (nAbs + 1)]
  dsimp only [nAbs]
  field_simp [hfac, ha.ne', hmu.ne', hk.ne', (Real.sqrt_pos.mpr hmu).ne']
  linear_combination pz * ((|l|.natAbs : ℝ) + 1) * hha

/-- Unit-parameter ground-state expansion `E_{0,0}^{(0)} + λ E_{0,0}^{(1)} = 2 - λ / 2` and values
`1.995, 1.975, 1.96` at `λ = 0.01, 0.05, 0.08` for `ℏ = μ = k = m = p_z = 1`, `l = 0` (Eq. 18). -/
theorem groundState_firstOrder_unit_params (lam : ℝ) :
    unperturbedGroundEnergy 1 1 1 1 1 0 + lam * firstOrderEnergy 1 1 1 1 1 0 = 2 - lam / 2 ∧
    unperturbedGroundEnergy 1 1 1 1 1 0 + (0.01 : ℝ) * firstOrderEnergy 1 1 1 1 1 0 = 1.995 ∧
    unperturbedGroundEnergy 1 1 1 1 1 0 + (0.05 : ℝ) * firstOrderEnergy 1 1 1 1 1 0 = 1.975 ∧
    unperturbedGroundEnergy 1 1 1 1 1 0 + (0.08 : ℝ) * firstOrderEnergy 1 1 1 1 1 0 = 1.96 := by
  simp only [unperturbedGroundEnergy, firstOrderEnergy, Int.cast_zero, abs_zero, abs_one,
    Real.sqrt_one]
  refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample witnessing the sign discrepancy in the generalized Laguerre argument of
`Screwon-Spectrum.tex` line 238 (`p = 1`, `l = 0`, unit parameters at `r = 1`): substituting
`-1` instead of `+1` into `L_1^0` fails the `λ = 0` radial eigenvalue equation at `E_{1,0}^{(0)}`.
-/
theorem erratum_laguerre_negative_arg_counterexample :
    ∃ rhoNeg rhoNeg' rhoNeg'' : ℝ → ℝ,
      (∀ r > 0, rhoNeg r = Real.sqrt 2 * r ^ (1 / 2 : ℝ) *
        Real.exp (-(r ^ 2 / 2)) * (Polynomial.genLaguerre ℝ 0 1).eval (-r ^ 2)) ∧
      (∀ r > 0, HasDerivAt rhoNeg (rhoNeg' r) r) ∧
      (∀ r > 0, HasDerivAt rhoNeg' (rhoNeg'' r) r) ∧
      radialOp 1 1 1 1 0 1 0 1 (rhoNeg 1) (rhoNeg'' 1) ≠
        weakCouplingEnergy 1 1 1 1 1 1 0 * rhoNeg 1 := by
  let P : ℝ[X] := Polynomial.genLaguerre ℝ 0 1
  let C : ℝ := Real.sqrt 2
  let rhoNeg : ℝ → ℝ := fun r ↦ C * r ^ (1 / 2 : ℝ) * Real.exp (-(r ^ 2 / 2)) * (1 + r ^ 2)
  let rhoNeg' : ℝ → ℝ := fun r ↦
    C * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(r ^ 2 / 2)) * ((1 / 2 - r ^ 2) * (1 + r ^ 2) + 2 * r ^ 2)
  let rhoNeg'' : ℝ → ℝ := fun r ↦
    C * r ^ (-(3 / 2 : ℝ)) * Real.exp (-(r ^ 2 / 2)) *
      (-(1 / 4 : ℝ) + (7 / 4 : ℝ) * r ^ 2 - (5 : ℝ) * r ^ 4 + r ^ 6)
  refine ⟨rhoNeg, rhoNeg', rhoNeg'', ?_, ?_, ?_, ?_⟩
  · intro r _
    simp only [rhoNeg, C, Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, zero_add]
    ring
  · intro r (hr : 0 < r)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) r := by
      have hd := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr.ne')
      convert hd using 2
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        (-r * Real.exp (-(r ^ 2 / 2))) r := by
      have harg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-r) r := by
        convert ((hasDerivAt_pow 2 r).div_const 2).neg using 1
        push_cast; ring
      simpa [mul_comm] using harg.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t ^ 2) (2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_add 1 using 1
      push_cast; ring
    refine (((h1.const_mul C).mul h2).mul h3).congr_deriv ?_
    have hrpow : r ^ (1 / 2 : ℝ) = r ^ (-(1 / 2 : ℝ)) * r := by
      calc r ^ (1 / 2 : ℝ)
          = r ^ (-(1 / 2 : ℝ) + 1) := by congr 1; ring
        _ = r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ) := Real.rpow_add hr _ _
        _ = r ^ (-(1 / 2 : ℝ)) * r := by rw [Real.rpow_one]
    dsimp only [rhoNeg', Pi.mul_apply]
    rw [hrpow]
    ring
  · intro r (hr : 0 < r)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) r := by
      have hd := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr.ne')
      convert hd using 2
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        (-r * Real.exp (-(r ^ 2 / 2))) r := by
      have harg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-r) r := by
        convert ((hasDerivAt_pow 2 r).div_const 2).neg using 1
        push_cast; ring
      simpa [mul_comm] using harg.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - t ^ 2) * (1 + t ^ 2) + 2 * t ^ 2)
        (3 * r - 4 * r ^ 3) r := by
      have hpoly : (fun t : ℝ ↦ (1 / 2 - t ^ 2) * (1 + t ^ 2) + 2 * t ^ 2) =
          (fun t : ℝ ↦ (1 / 2 : ℝ) + (3 / 2 : ℝ) * t ^ 2 - t ^ 4) := by
        ext t; ring
      rw [hpoly]
      have hd2 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t ^ 2) (3 * r) r := by
        convert (hasDerivAt_pow 2 r).const_mul (3 / 2 : ℝ) using 1
        push_cast; ring
      have hd4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * r ^ 3) r := by
        convert hasDerivAt_pow 4 r using 1
      convert (hd2.const_add (1 / 2 : ℝ)).sub hd4 using 1
    refine (((h1.const_mul C).mul h2).mul h3).congr_deriv ?_
    have hrpow : r ^ (-(1 / 2 : ℝ)) = r ^ (-(3 / 2 : ℝ)) * r := by
      calc r ^ (-(1 / 2 : ℝ))
          = r ^ (-(3 / 2 : ℝ) + 1) := by congr 1; ring
        _ = r ^ (-(3 / 2 : ℝ)) * r ^ (1 : ℝ) := Real.rpow_add hr _ _
        _ = r ^ (-(3 / 2 : ℝ)) * r := by rw [Real.rpow_one]
    dsimp only [rhoNeg'', Pi.mul_apply]
    rw [hrpow]
    ring
  · dsimp only [rhoNeg, rhoNeg'', C]
    rw [radialOp_def, radialPotential_def, alphaCoeff_def, betaCoeff_def, weakCouplingEnergy_def]
    simp only [Int.cast_zero, abs_zero, abs_one, Real.sqrt_one, Real.one_rpow]
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    intro h
    have h0 : Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ)) * (-4) = 0 := by
      have hdiff :
          -(1 ^ 2 / (2 * 1)) * (Real.sqrt 2 * 1 * Real.exp (-(1 ^ 2 / 2)) *
            (-(1 / 4 : ℝ) + (7 / 4 : ℝ) * 1 ^ 2 - 5 * 1 ^ 4 + 1 ^ 6)) +
            ((0 ^ 2 * 1 ^ 2 * 1 ^ 2 / (8 * 1) - 0 * 1 * 1 / (2 * 1) + 1 ^ 2 / 2) * 1 ^ 2 +
                0 ^ 2 * 1 ^ 2 / (8 * 1) * 1 ^ 4 +
                1 ^ 2 / (2 * 1 * 1 ^ 2) * (0 ^ 2 - 1 / 4) +
                1 * 0 * 0 * 1 * 1 / (2 * 1) + 1 ^ 2 / (2 * 1) + 1 ^ 2 * 1 ^ 2 / 2) *
              (Real.sqrt 2 * 1 * Real.exp (-(1 ^ 2 / 2)) * (1 + 1 ^ 2)) -
            ((2 * (1 : ℝ) + 0 + 1) * (1 * 1 / 1) + 1 ^ 2 / (2 * 1) + 1 ^ 2 * 1 ^ 2 / 2) *
              (Real.sqrt 2 * 1 * Real.exp (-(1 ^ 2 / 2)) * (1 + 1 ^ 2)) =
          Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ)) * (-4) := by
        have he : Real.exp (-(1 ^ 2 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) := by norm_num
        rw [he]
        ring
      linarith [h, hdiff]
    rcases mul_eq_zero.mp h0 with hmul | hnum
    · rcases mul_eq_zero.mp hmul with hs | he
      · exact hsqrt2 hs
      · exact hexp he
    · norm_num at hnum

/-- Counterexample witnessing line 281 (`l = 1` vs `l = 0`): for `l = 1` and unit parameters,
`E_{0,1}^{(0)} + λ E_{0,1}^{(1)} = 3 - λ/2`, which differs from `2 - λ/2` in Eq. (18)
(line 283) for all `λ`. -/
theorem erratum_unit_params_l_one_counterexample (lam : ℝ) :
    unperturbedGroundEnergy 1 1 1 1 1 1 + lam * firstOrderEnergy 1 1 1 1 1 1 = 3 - lam / 2 ∧
    unperturbedGroundEnergy 1 1 1 1 1 1 + lam * firstOrderEnergy 1 1 1 1 1 1 ≠ 2 - lam / 2 := by
  simp only [unperturbedGroundEnergy, firstOrderEnergy, Int.cast_one, abs_one, Real.sqrt_one]
  refine ⟨by ring, ?_⟩
  intro h
  linarith

end

end Papers.arxiv_2312_13122
