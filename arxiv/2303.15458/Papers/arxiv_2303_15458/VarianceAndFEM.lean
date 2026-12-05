module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
public import Papers.arxiv_2303_15458.Defs
public import Papers.arxiv_2303_15458.DiffusionSpectrum
public import Papers.arxiv_2303_15458.RenewalTheorem
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Poisson Mean Jump Count, Variance Asymptotics, and 3D FEM System

Formalizes Sections 4.2 and 4.3 of Guidotti, Acebrón, and Monteiro, *A Stochastic Method for
Solving Time-Fractional Differential Equations* (`arXiv:2303.15458`, `sections/results.tex:97-226`):

1. **Fractional Poisson jump-count mean** (`\label{eq:mean_num_states}`,
   `sections/results.tex:103-107, 147`): `jumpCountProb`, `expectedJumpCount`, state-independence
   and Laplace transform for constant negative diagonal generators, $\bar{n} = \lambda t^\alpha /
   \Gamma(\alpha + 1)$ (`expectedJumpCount_eq_const_diag`), and specialization to
   `diffusionMatrix m 1` (`expectedJumpCount_diffusionMatrix`).
2. **2D return probability, digamma `xiApprox`, and Bernoulli variance**
   (`\label{eq:variance_poisson}`, `sections/results.tex:97-128`): Stirling asymptotic for
   `walkReturnProb2D`, asymptotic of `noEventProb`, digamma sums, sharp logarithmic asymptotics
   and divergence witnesses for `xiApproxRepaired` and `xiApproxLiteral`, and concrete Bernoulli
   variance asymptotics for both `xiApproxRepaired` and `noEventProb`.
3. **3D lumped-mass FEM system and Mittag-Leffler derivatives** (`\label{eq:fem}`,
   `sections/results.tex:178-226`): mass inversion, Laplace-domain Caputo ODE for
   `repairedFemSolution` with discrepancy witness against `literalFemSolution`, and Prabhakar /
   falling-factorial derivative series for $E_\alpha$.

## Main declarations

- `jumpCountProb`, `expectedJumpCount`, `jumpCountProb_const_diag_indep`,
  `realLaplaceTransform_jumpCountProb`, `expectedJumpCount_eq_const_diag`,
  `expectedJumpCount_diffusionMatrix`.
- `walkReturnProb2D`, `literalReturnFormula`, `tendsto_walkReturnProb2D_asymptotic`, `noEventProb`,
  `tendsto_noEventProb_asymptotic`, `sum_inv_add_eq_digamma_sub`, `sum_asympReturnProb_eq_digamma`,
  `xiApproxRepaired`, `xiApproxLiteral`, `tendsto_xiApproxRepaired_log_asymptotic`,
  `tendsto_xiApproxLiteral_log_asymptotic`, `tendsto_xiApproxRepaired_mul_scale_atTop`,
  `not_tendsto_xiApproxRepaired_mul_scale_one`, `tendsto_xiApproxLiteral_mul_scale_atTop`,
  `not_tendsto_xiApproxLiteral_mul_scale_one`, `bernoulliOutcomeVariance`,
  `tendsto_bernoulliOutcomeVariance_xiApprox_asymptotic`,
  `tendsto_bernoulliOutcomeVariance_noEventProb_asymptotic`.
- `fem_lumped_system_iff`, `fem_diagonal_mass_system_iff`, `repairedFemSolution`,
  `literalFemSolution`, `realLaplaceTransform_repairedFemSolution`,
  `literalFemSolution_ne_repairedFemSolution_witness`.
- `iteratedDeriv_complex_mittagLefflerOne`, `hasSum_iteratedDeriv_complex_mittagLefflerOne`,
  `iteratedDeriv_real_mittagLefflerOne`, `hasSum_iteratedDeriv_real_mittagLefflerOne`.

## Formalization Notes

- `sections/results.tex:100`: prints $2n$ for $2^n$ (`literalReturnFormula_four_ne`,
  `one_lt_literalReturnFormula_six`).
- `sections/results.tex:109`: prints $E_\alpha(m^2 t^\alpha) > 1$ without the minus sign
  (`one_lt_mittagLefflerOne_pos_arg`).
- `sections/results.tex:122`: prints lower endpoint $\psi(5/2)$ instead of $\psi(3/2)$
  (`digamma_five_halves_sub_three_halves`).
- `sections/results.tex:124-128`: states $\xi \sim [m^2 t^\alpha \Gamma(1 - \alpha)]^{-1}$ from
  the digamma formula (36), omitting the $\frac{2}{\pi}\log m$ factor from
  $\psi(3/2 + P_0^{-1}) \sim 2\log m$ (`not_tendsto_xiApproxRepaired_mul_scale_one`,
  `not_tendsto_xiApproxLiteral_mul_scale_one`, `tendsto_xiApproxRepaired_log_asymptotic`,
  `tendsto_bernoulliOutcomeVariance_xiApprox_asymptotic`); the leading $P_0$ term obeys Eq. (37)
  (`tendsto_bernoulliOutcomeVariance_noEventProb_asymptotic`).
- `sections/results.tex:186`: prints $E_\alpha$ instead of
  $E_{\alpha,\alpha}$ (`literalFemSolution_ne_repairedFemSolution_witness`).
-/

public section

open Filter LaplaceTransform Matrix MeasureTheory Set
open scoped ContDiff ENNReal Matrix Nat Real Topology

namespace Papers.arxiv_2303_15458

/-! ### Section 4.2: Fractional Poisson Jump-Count Mean -/

section FractionalPoissonMean

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Probability $P_\eta(t) = \sum_j p_{ij}^{(\eta)}(t)$ that exactly $\eta$ jumps occur in
$[0, t]$ starting from state $i$ (`sections/results.tex:103-107`). -/
noncomputable def jumpCountProb (α : ℝ) (A : Matrix n n ℝ) (η : ℕ) (t : ℝ) (i : n) : ℝ :=
  ∑ j : n, etaStepTransProb α A η t i j

lemma jumpCountProb_def (α : ℝ) (A : Matrix n n ℝ) (η : ℕ) (t : ℝ) (i : n) :
    jumpCountProb α A η t i = ∑ j : n, etaStepTransProb α A η t i j := by rfl

/-- Zero-jump probability $P_0(t) = E_\alpha(a_{ii} t^\alpha)$ (`sections/results.tex:109`). -/
@[simp]
theorem jumpCountProb_zero (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i : n) :
    jumpCountProb α A 0 t i = mlSurvival α (A i i) t := by
  simp [jumpCountProb_def, etaStepTransProb_zero]

/-- Expected number of jump events $\bar{n}(t) = \sum_{\eta=0}^\infty \eta P_\eta(t)$ in
$[0, t]$ starting from state $i$ (`\label{eq:mean_num_states}`,
`sections/results.tex:103-107`). -/
noncomputable def expectedJumpCount (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i : n) : ℝ :=
  ∑' η : ℕ, (η : ℝ) * jumpCountProb α A η t i

lemma expectedJumpCount_def (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i : n) :
    expectedJumpCount α A t i = ∑' η : ℕ, (η : ℝ) * jumpCountProb α A η t i := by rfl

/-- For a generator $\mat{A}$ with constant negative diagonal $a_{kk} = -\lambda < 0$ and
non-zero off-diagonal rows, $P_\eta(t)$ is independent of the initial state $i$ and obeys the
fractional Poisson convolution recursion $P_0(t) = E_\alpha(-\lambda t^\alpha)$ and
$P_{\eta+1}(t) = \int_0^t f(s) P_\eta(t - s)\,ds$ (`sections/results.tex:103-107`). -/
theorem jumpCountProb_const_diag_indep {α lam : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam)
    {A : Matrix n n ℝ} (hdiag : ∀ k : n, A k k = -lam) (hM : HasNonzeroOffDiag A) :
    (∀ η t (i₁ i₂ : n), jumpCountProb α A η t i₁ = jumpCountProb α A η t i₂) ∧
    (∀ t (i : n), jumpCountProb α A 0 t i = mlSurvival α (-lam) t) ∧
    (∀ η t (i : n), jumpCountProb α A (η + 1) t i =
      ∫ s in Ioc 0 t, mlDensity α (-lam) s * jumpCountProb α A η (t - s) i) := by
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun k ↦ by rw [hdiag k]; linarith
  have hstep : ∀ η, (∀ t (i₁ i₂ : n), jumpCountProb α A η t i₁ = jumpCountProb α A η t i₂) →
      ∀ t (i : n), jumpCountProb α A (η + 1) t i =
        ∫ s in Ioc 0 t, mlDensity α (-lam) s * jumpCountProb α A η (t - s) i := by
    intro η ih t i
    rw [jumpCountProb_def]
    simp_rw [etaStepTransProb_succ]
    rw [← integral_sum_finset Finset.univ]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [hdiag i, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      calc ∑ l : n, ∑ j : n, transitionMatrix A i l * etaStepTransProb α A η (t - s) l j
          = ∑ l : n, transitionMatrix A i l * jumpCountProb α A η (t - s) i :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [← Finset.mul_sum, ← jumpCountProb_def, ih (t - s) l i]
        _ = jumpCountProb α A η (t - s) i := by
            rw [← Finset.sum_mul, sum_transitionMatrix_row hM i, one_mul]
    · intro j _
      exact integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA i)
        (continuousOn_sum_finset Finset.univ fun l _ ↦
          continuousOn_const.mul (continuousOn_etaStepTransProb hα hA η l j))
  have hindep : ∀ η t (i₁ i₂ : n), jumpCountProb α A η t i₁ = jumpCountProb α A η t i₂ := by
    intro η
    induction η with
    | zero => intro t i₁ i₂; rw [jumpCountProb_zero, jumpCountProb_zero, hdiag i₁, hdiag i₂]
    | succ η ih =>
      intro t i₁ i₂
      rw [hstep η ih t i₁, hstep η ih t i₂]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [ih (t - s) i₁ i₂]
  exact ⟨hindep, fun t i ↦ by rw [jumpCountProb_zero, hdiag i], fun η ↦ hstep η (hindep η)⟩

private lemma realLaplaceTransform_mlSurvival_uncond {α lam s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hlam : 0 < lam) (hs : 0 < s) :
    realLaplaceTransform (mlSurvival α (-lam)) s = s ^ (α - 1) / (s ^ α + lam) := by
  have hd : -lam < 0 := neg_lt_zero.mpr hlam
  have hconv := realLaplaceTransform_mlConv hα hd (f := fun _ : ℝ ↦ (1 : ℝ))
    continuousOn_const (le_refl 0) (C := 1) (fun _ _ ↦ by simp) hs
  have hlap1 : realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s = s⁻¹ := by
    rw [realLaplaceTransform_def]; simpa using integral_exp_mul_Ioi (a := -s) (by linarith) 0
  have hint_one : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (1 : ℝ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hint_surv : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * mlSurvival α (-lam) t) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_exp_bound (continuous_mlSurvival hα.1 (-lam)).continuousOn
      (C := 1) (s₀ := 0) (fun u hu ↦ by
        rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (mlSurvival_nonneg hα hd hu)]
        exact mlSurvival_le_one hα hd hu) hs
  have hsub : realLaplaceTransform (fun t : ℝ ↦ ∫ τ in Ioc 0 t, mlDensity α (-lam) τ * 1) s =
      realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s -
        realLaplaceTransform (mlSurvival α (-lam)) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
      ← integral_sub hint_one hint_surv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp_rw [mul_one]; rw [integral_mlDensity_Ioc_zero hα hd (mem_Ioi.mp ht).le]; ring
  rw [hsub, hlap1, realLaplaceTransform_mlDensity_uncond hα hd hs.le, neg_neg] at hconv
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hsurv_eq : realLaplaceTransform (mlSurvival α (-lam)) s =
      s⁻¹ - lam / (lam + s ^ α) * s⁻¹ := by linarith
  rw [hsurv_eq, Real.rpow_sub hs, Real.rpow_one]
  field_simp [hs.ne', (by linarith : s ^ α + lam ≠ 0), (by linarith : lam + s ^ α ≠ 0)]; ring

private lemma jumpCountProb_nonneg_le_one {α lam : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam)
    {A : Matrix n n ℝ} (hdiag : ∀ k : n, A k k = -lam) (hM : HasNonzeroOffDiag A) (η : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 ≤ jumpCountProb α A η t i ∧ jumpCountProb α A η t i ≤ 1 := by
  have hd : -lam < 0 := neg_lt_zero.mpr hlam
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun k ↦ by rw [hdiag k]; linarith
  obtain ⟨_, h0, hrec⟩ := jumpCountProb_const_diag_indep hα hlam hdiag hM
  refine ⟨Finset.sum_nonneg fun j _ ↦ etaStepTransProb_nonneg hα hA η ht i j, ?_⟩
  induction η generalizing t with
  | zero => rw [h0 t i]; exact mlSurvival_le_one hα hd ht
  | succ η ih =>
    rw [hrec η t i]
    have hcont : ContinuousOn (fun u ↦ jumpCountProb α A η u i) (Ici 0) :=
      continuousOn_sum_finset Finset.univ fun j _ ↦ continuousOn_etaStepTransProb hα hA η i j
    calc ∫ s in Ioc 0 t, mlDensity α (-lam) s * jumpCountProb α A η (t - s) i
        ≤ ∫ s in Ioc 0 t, mlDensity α (-lam) s * 1 :=
          setIntegral_mono_on (integrableOn_mlDensity_mul_comp_sub hα hd hcont)
            (integrableOn_mlDensity_mul_comp_sub hα hd continuousOn_const) measurableSet_Ioc
            fun s hs ↦
              mul_le_mul_of_nonneg_left (ih (sub_nonneg.mpr hs.2)) (mlDensity_nonneg hα hd hs.1)
      _ = 1 - mlSurvival α (-lam) t := by
          simp_rw [mul_one]; exact integral_mlDensity_Ioc_zero hα hd ht
      _ ≤ 1 := by linarith [mlSurvival_nonneg hα hd ht]

/-- Laplace transform of the $\eta$-jump probability for a constant-diagonal generator:
$\mathscr{L}\{P_\eta\}(s) = \frac{s^{\alpha - 1}}{s^\alpha + \lambda}
\left(\frac{\lambda}{s^\alpha + \lambda}\right)^\eta$ for all $s > 0$
(`sections/results.tex:103-107`). -/
theorem realLaplaceTransform_jumpCountProb {α lam s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam)
    {A : Matrix n n ℝ} (hdiag : ∀ k : n, A k k = -lam) (hM : HasNonzeroOffDiag A) (hs : 0 < s)
    (η : ℕ) (i : n) :
    realLaplaceTransform (fun t ↦ jumpCountProb α A η t i) s =
      (s ^ (α - 1) / (s ^ α + lam)) * (lam / (s ^ α + lam)) ^ η := by
  have hd : -lam < 0 := neg_lt_zero.mpr hlam
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun k ↦ by rw [hdiag k]; linarith
  obtain ⟨_, h0, hrec⟩ := jumpCountProb_const_diag_indep hα hlam hdiag hM
  induction η with
  | zero => simp_rw [h0, pow_zero, mul_one]; exact realLaplaceTransform_mlSurvival_uncond hα hlam hs
  | succ η ih =>
    have hcont : ContinuousOn (fun u ↦ jumpCountProb α A η u i) (Ici 0) :=
      continuousOn_sum_finset Finset.univ fun j _ ↦ continuousOn_etaStepTransProb hα hA η i j
    have hbound : ∀ u ≥ 0, |jumpCountProb α A η u i| ≤ 1 * Real.exp (0 * u) := fun u hu ↦ by
      obtain ⟨hnn, hle⟩ := jumpCountProb_nonneg_le_one hα hlam hdiag hM η hu i
      rwa [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg hnn]
    have hfun : (fun t ↦ jumpCountProb α A (η + 1) t i) =
        fun t ↦ ∫ τ in Ioc 0 t, mlDensity α (-lam) τ * jumpCountProb α A η (t - τ) i :=
      funext fun t ↦ hrec η t i
    rw [hfun, realLaplaceTransform_mlConv hα hd hcont (le_refl 0) hbound hs,
      realLaplaceTransform_mlDensity_uncond hα hd hs.le, neg_neg, ih, add_comm lam (s ^ α),
      pow_succ]; ring

private lemma jumpCountProb_le_geometric_exp {α lam : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam)
    {A : Matrix n n ℝ} (hdiag : ∀ k : n, A k k = -lam) (hM : HasNonzeroOffDiag A) (η : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    jumpCountProb α A η t i ≤ (1 / 2 : ℝ) ^ η * Real.exp (lam ^ (1 / α) * t) := by
  have hd : -lam < 0 := neg_lt_zero.mpr hlam
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun k ↦ by rw [hdiag k]; linarith
  set s₀ : ℝ := lam ^ (1 / α)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hlam (1 / α)
  have hs₀α : s₀ ^ α = lam := by
    dsimp only [s₀]; rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  obtain ⟨_, h0, hrec⟩ := jumpCountProb_const_diag_indep hα hlam hdiag hM
  induction η generalizing t with
  | zero =>
    rw [h0 t i, pow_zero, one_mul]
    exact (mlSurvival_le_one hα hd ht).trans (Real.one_le_exp (mul_nonneg hs₀.le ht))
  | succ η ih =>
    have hcont : ContinuousOn (fun u ↦ jumpCountProb α A η u i) (Ici 0) :=
      continuousOn_sum_finset Finset.univ fun j _ ↦ continuousOn_etaStepTransProb hα hA η i j
    have habs := abs_mlConv_le hα hd t hcont (C := (1 / 2 : ℝ) ^ η) (by positivity) hs₀.le
      (fun u hu ↦ by
        rw [abs_of_nonneg (jumpCountProb_nonneg_le_one hα hlam hdiag hM η hu i).1]; exact ih hu)
    rw [← hrec η t i, abs_of_nonneg (jumpCountProb_nonneg_le_one hα hlam hdiag hM (η + 1) ht i).1,
      neg_neg, hs₀α, show lam / (lam + lam) = (1 / 2 : ℝ) by field_simp [hlam.ne']; ring] at habs
    simpa only [pow_succ, mul_assoc, mul_comm (Real.exp (s₀ * t))] using habs

/-- Exact fractional Poisson mean jump count $\bar{n}(t) = \frac{\lambda t^\alpha}{\Gamma(\alpha +
1)}$ for any generator $\mat{A}$ with constant negative diagonal $a_{kk} = -\lambda < 0$ and
non-zero off-diagonal rows (`\label{eq:mean_num_states}`, `sections/results.tex:103-107`). -/
theorem expectedJumpCount_eq_const_diag {α lam : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam)
    {A : Matrix n n ℝ} (hdiag : ∀ k : n, A k k = -lam) (hM : HasNonzeroOffDiag A)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    expectedJumpCount α A t i = lam * t ^ α / Real.Gamma (α + 1) := by
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun k ↦ by rw [hdiag k]; linarith
  by_cases ht0 : t = 0
  · subst ht0
    rw [expectedJumpCount_def, Real.zero_rpow hα.1.ne', mul_zero, zero_div,
      show (fun η : ℕ ↦ (η : ℝ) * jumpCountProb α A η 0 i) = fun _ ↦ 0 from funext fun η ↦ by
        cases η with
        | zero => simp
        | succ η => simp [jumpCountProb_def, etaStepTransProb_succ_zero], tsum_zero]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  set s₀ : ℝ := lam ^ (1 / α)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hlam (1 / α)
  have hhalf_sum : HasSum (fun η : ℕ ↦ (η : ℝ) * (1 / 2 : ℝ) ^ η) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h; exact h
  have hcont_exp : ContinuousOn (fun u ↦ expectedJumpCount α A u i) (Ici 0) := by
    intro t₀ ht₀
    have hcont_Icc : ContinuousOn (fun u ↦ expectedJumpCount α A u i) (Icc 0 (t₀ + 1)) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      change Continuous fun u : Icc (0 : ℝ) (t₀ + 1) ↦ ∑' η : ℕ, (η : ℝ) * jumpCountProb α A η u.1 i
      refine continuous_tsum
        (u := fun η : ℕ ↦ (η : ℝ) * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * (t₀ + 1))) (fun η ↦ ?_)
        (hhalf_sum.summable.mul_right _) fun η u ↦ ?_
      · exact continuous_const.mul ((continuousOn_sum_finset Finset.univ fun j _ ↦
          continuousOn_etaStepTransProb hα hA η i j).comp_continuous continuous_subtype_val
            fun u ↦ u.2.1)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg η),
          abs_of_nonneg (jumpCountProb_nonneg_le_one hα hlam hdiag hM η u.2.1 i).1, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((jumpCountProb_le_geometric_exp hα hlam hdiag hM η u.2.1 i).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u.2.2 hs₀.le)) (by positivity)))
          (Nat.cast_nonneg η)
    have hnhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1))] with u hu1 hu2
      exact ⟨hu1, hu2.le⟩
    exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hexp_bound : ∀ u ≥ 0, |expectedJumpCount α A u i| ≤ 2 * Real.exp (s₀ * u) := fun u hu ↦ by
    have hnn : ∀ η : ℕ, 0 ≤ (η : ℝ) * jumpCountProb α A η u i := fun η ↦
      mul_nonneg (Nat.cast_nonneg η) (jumpCountProb_nonneg_le_one hα hlam hdiag hM η hu i).1
    have hle : ∀ η : ℕ, (η : ℝ) * jumpCountProb α A η u i ≤
        (η : ℝ) * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * u) := fun η ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (jumpCountProb_le_geometric_exp hα hlam hdiag hM η hu i)
        (Nat.cast_nonneg η)
    have hdom : HasSum (fun η : ℕ ↦ (η : ℝ) * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * u))
        (2 * Real.exp (s₀ * u)) := hhalf_sum.mul_right _
    rw [expectedJumpCount_def, abs_of_nonneg (tsum_nonneg hnn)]
    exact ((Summable.of_nonneg_of_le hnn hle hdom.summable).tsum_le_tsum hle
      hdom.summable).trans_eq hdom.tsum_eq
  let s₁ : ℝ := s₀ + 1
  have hs₁_pos : 0 < s₁ := by linarith
  have hint_lhs : IntegrableOn (fun u ↦ Real.exp (-(s₁ * u)) * expectedJumpCount α A u i)
      (Ioi 0) :=
    (integrableOn_exp_neg_mul_of_exp_bound hcont_exp hexp_bound
      (by linarith : s₀ < s₁)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  have hint_rhs : IntegrableOn
      (fun u ↦ Real.exp (-(s₁ * u)) * (lam * u ^ α / Real.Gamma (α + 1))) (Ioi 0) := by
    have hpos : 0 < α + 1 := by linarith [hα.1]
    have hscale : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₁ * u)) * (s₁ * u) ^ (α + 1 - 1))
        (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun w : ℝ ↦ Real.exp (-w) * w ^ (α + 1 - 1)) 0
        hs₁_pos).mpr (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)
    refine IntegrableOn.congr_fun (hscale.const_mul (lam / (Real.Gamma (α + 1) * s₁ ^ α)))
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [add_sub_cancel_right, Real.mul_rpow hs₁_pos.le (mem_Ioi.mp hu).le]
    field_simp [hG_pos.ne', (Real.rpow_pos_of_pos hs₁_pos α).ne']
  have hlap_eq : ∀ s ≥ s₁,
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * expectedJumpCount α A u i =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (lam * u ^ α / Real.Gamma (α + 1)) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
    have hden_pos : 0 < s ^ α + lam := by linarith
    set r : ℝ := lam / (s ^ α + lam)
    let F : ℕ → ℝ → ℝ := fun η u ↦ Real.exp (-s * u) * ((η : ℝ) * jumpCountProb α A η u i)
    have hF_int : ∀ η : ℕ, IntegrableOn (F η) (Ioi 0) := fun η ↦
      integrableOn_exp_neg_mul_of_exp_bound (continuousOn_const.mul
        (continuousOn_sum_finset Finset.univ fun j _ ↦
          continuousOn_etaStepTransProb hα hA η i j)) (C := (η : ℝ)) (s₀ := 0) (fun u hu ↦ by
        obtain ⟨hnn, hle⟩ := jumpCountProb_nonneg_le_one hα hlam hdiag hM η hu i
        rw [zero_mul, Real.exp_zero, mul_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg η),
          abs_of_nonneg hnn]
        exact mul_le_of_le_one_right (Nat.cast_nonneg η) hle) hs_pos
    have hF_eval : ∀ η : ℕ,
        ∫ u in Ioi (0 : ℝ), F η u = (s ^ (α - 1) / (s ^ α + lam)) * ((η : ℝ) * r ^ η) := fun η ↦ by
      rw [show (fun u ↦ F η u) = fun u ↦ (η : ℝ) * (Real.exp (-s * u) * jumpCountProb α A η u i)
          from funext fun u ↦ by dsimp only [F]; ring,
        integral_const_mul, ← realLaplaceTransform_def,
        realLaplaceTransform_jumpCountProb hα hlam hdiag hM hs_pos η i]
      dsimp only [r]; ring
    have hgeom : HasSum (fun η : ℕ ↦ (η : ℝ) * r ^ η) (r / (1 - r) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlam.le hden_pos.le)]
        exact (div_lt_one hden_pos).mpr (by linarith))
    have hsum_norm : Summable fun η : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖F η u‖ := by
      have heq : (fun η : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖F η u‖) =
          fun η : ℕ ↦ (s ^ (α - 1) / (s ^ α + lam)) * ((η : ℝ) * r ^ η) := by
        ext η; rw [← hF_eval η]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hnn := (jumpCountProb_nonneg_le_one hα hlam hdiag hM η (mem_Ioi.mp hu).le i).1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Nat.cast_nonneg η) hnn))]
      rw [heq]; exact hgeom.summable.mul_left _
    have hhasSum_lhs := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
    simp_rw [hF_eval] at hhasSum_lhs
    have hlhs_val : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * expectedJumpCount α A u i =
        (s ^ (α - 1) / (s ^ α + lam)) * (r / (1 - r) ^ 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ ∑' η : ℕ, F η u) fun u _ ↦ by
        dsimp only [F]; rw [expectedJumpCount_def, ← tsum_mul_left, neg_mul]]
      exact hhasSum_lhs.unique (hgeom.mul_left (s ^ (α - 1) / (s ^ α + lam)))
    have hrhs_val : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (lam * u ^ α / Real.Gamma (α + 1)) =
        lam / s ^ (α + 1) := by
      rw [show ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (lam * u ^ α / Real.Gamma (α + 1)) =
          (lam / Real.Gamma (α + 1)) *
            ∫ u in Ioi (0 : ℝ), u ^ (α + 1 - 1) * Real.exp (-(s * u)) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
            rw [add_sub_cancel_right]; ring,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith [hα.1]) hs_pos,
        one_div, Real.inv_rpow hs_pos.le]
      field_simp [hG_pos.ne', (Real.rpow_pos_of_pos hs_pos (α + 1)).ne']
    rw [hlhs_val, hrhs_val,
      show 1 - r = s ^ α / (s ^ α + lam) by dsimp only [r]; field_simp [hden_pos.ne']; ring,
      Real.rpow_sub hs_pos, Real.rpow_add hs_pos, Real.rpow_one]
    dsimp only [r]
    field_simp [hs_pos.ne', hsα_pos.ne', hden_pos.ne']
  exact eq_of_laplace_eq_of_continuousOn (hcont_exp.mono Ioi_subset_Ici_self)
    ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).div_const _)
    hint_lhs hint_rhs hlap_eq ht_pos

/-- Exact fractional Poisson mean jump count $\bar{n} = \frac{m^2 t^\alpha}{\Gamma(\alpha + 1)}$
for the 2D unit-domain diffusion generator $\mat{A} = \frac{m^2}{4}\hat{\mat{L}}$ with $m \ge 2$
(`\label{eq:mean_num_states}`, `sections/results.tex:105, 147`). -/
theorem expectedJumpCount_diffusionMatrix {α t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    expectedJumpCount α (diffusionMatrix m 1) t p = (m : ℝ) ^ 2 * t ^ α / Real.Gamma (α + 1) :=
  expectedJumpCount_eq_const_diag hα (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
    diffusionMatrix_diag_unit (hasNonzeroOffDiag_diffusionMatrix hm one_ne_zero) ht p

end FractionalPoissonMean

/-! ### Section 4.2: 2D Random Walk Return Probability, Digamma Sums & Variance Asymptotics -/

section ReturnProbabilityAndVariance

/-- Exact return probability $h_{2k} = \left(\binom{2k}{k} / 4^k\right)^2$ of a simple symmetric
2D random walk after $2k$ steps (repaired form of `sections/results.tex:100`). -/
noncomputable def walkReturnProb2D (k : ℕ) : ℝ :=
  ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2

lemma walkReturnProb2D_def (k : ℕ) :
    walkReturnProb2D k = ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by rfl

/-- Literal display formula $\left(\binom{n}{n/2} / (2n)\right)^2$ from `sections/results.tex:100`,
which prints $2n$ in place of $2^n$. -/
noncomputable def literalReturnFormula (n : ℕ) : ℝ :=
  ((Nat.choose n (n / 2) : ℝ) / (2 * (n : ℝ))) ^ 2

lemma literalReturnFormula_def (n : ℕ) :
    literalReturnFormula n = ((Nat.choose n (n / 2) : ℝ) / (2 * (n : ℝ))) ^ 2 := by rfl

/-- Discrepancy witness at $n = 4$ ($k = 2$): the literal formula gives $9/16$ while the true 2D
random-walk return probability is $h_4 = 9/64$ (`sections/results.tex:100`). -/
theorem literalReturnFormula_four_ne :
    literalReturnFormula 4 = 9 / 16 ∧ walkReturnProb2D 2 = 9 / 64 ∧
      literalReturnFormula 4 ≠ walkReturnProb2D 2 := by
  have h1 : literalReturnFormula 4 = 9 / 16 := by
    rw [literalReturnFormula_def]; norm_num [Nat.choose]
  have h2 : walkReturnProb2D 2 = 9 / 64 := by rw [walkReturnProb2D_def]; norm_num [Nat.choose]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- At $n = 6$, the literal formula evaluates to $25/9 > 1$, so it cannot be a probability
(`sections/results.tex:100`). -/
theorem one_lt_literalReturnFormula_six : 1 < literalReturnFormula 6 := by
  rw [literalReturnFormula_def]; norm_num [Nat.choose]

/-- Stirling asymptotic $h_{2k} \sim \frac{2}{\pi (2k + 1)}$ for the 2D simple symmetric random
walk return probability (`sections/results.tex:103`). -/
theorem tendsto_walkReturnProb2D_asymptotic :
    Tendsto (fun k : ℕ ↦ walkReturnProb2D k / (2 / (Real.pi * (2 * (k : ℝ) + 1))))
      atTop (𝓝 1) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 := hst.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < (2 : ℕ)))
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Tendsto (fun k : ℕ ↦ (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) ^ 2)
      atTop (𝓝 (Real.pi⁻¹)) := by
    have h := (hst2.div (hst.pow 2) (pow_ne_zero 2 hsqpi_ne)).pow 2
    have hlim : (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2) ^ 2 = Real.pi⁻¹ := by
      field_simp [hsqpi_ne]; rw [Real.sq_sqrt Real.pi_nonneg]
    rwa [hlim] at h
  have hlin : Tendsto (fun k : ℕ ↦ Real.pi * (2 * (k : ℝ) + 1) / (2 * (k : ℝ)))
      atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.pi * (1 + 1 / (2 * (k : ℝ)))) atTop (𝓝 Real.pi) := by
      simpa only [add_zero, mul_one] using (tendsto_const_nhds (x := Real.pi)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0)]
  have hprod : Tendsto (fun k : ℕ ↦
      (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) ^ 2 *
        (Real.pi * (2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) atTop (𝓝 1) := by
    simpa only [inv_mul_cancel₀ Real.pi_ne_zero] using hsq.mul hlin
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hst_rel : Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 =
      ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) * Real.sqrt (k : ℝ) := by
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq]
    have hchoose : (Nat.choose (2 * k) k : ℝ) * ((k.factorial : ℝ) ^ 2) =
        ((2 * k).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
      rw [show 2 * k - k = k by omega] at hnat
      have hcast : ((Nat.choose (2 * k) k * k.factorial * k.factorial : ℕ) : ℝ) =
          ((2 * k).factorial : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    have hsqrt4k : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) = 2 * Real.sqrt (k : ℝ) := by
      push_cast; rw [show (2 : ℝ) * (2 * (k : ℝ)) = 2 ^ 2 * (k : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hpow2k : (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) =
        (4 : ℝ) ^ k * (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
      push_cast
      rw [show (2 * (k : ℝ)) / Real.exp 1 = 2 * ((k : ℝ) / Real.exp 1) by ring, mul_pow,
        pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm 2 k,
        pow_mul ((k : ℝ) / Real.exp 1) k 2]
    rw [hsqrt4k, hpow2k, div_pow (k.factorial : ℝ), mul_pow (Real.sqrt (2 * (k : ℝ))),
      Real.sq_sqrt (by positivity), ← hchoose]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0),
      (Real.sqrt_pos.mpr hk_pos).ne',
      pow_ne_zero k (div_ne_zero hk_pos.ne' (Real.exp_ne_zero 1))]
    rw [Real.sq_sqrt hk_pos.le]
  rw [hst_rel, mul_pow, Real.sq_sqrt hk_pos.le, walkReturnProb2D_def]
  field_simp [hk_pos.ne', Real.pi_ne_zero, (by positivity : 2 * (k : ℝ) + 1 ≠ 0)]

/-- No-event probability $P_0 = E_\alpha(-m^2 t^\alpha)$ for the 2D unit-domain diffusion generator
(repaired sign of `sections/results.tex:109`). -/
noncomputable def noEventProb (α t : ℝ) (m : ℕ) : ℝ :=
  Real.mittagLefflerOne α (-((m : ℝ) ^ 2 * t ^ α))

lemma noEventProb_def (α t : ℝ) (m : ℕ) :
    noEventProb α t m = Real.mittagLefflerOne α (-((m : ℝ) ^ 2 * t ^ α)) := by rfl

/-- Asymptotic decay $P_0 = E_\alpha(-m^2 t^\alpha) \sim (m^2 t^\alpha \Gamma(1 - \alpha))^{-1}$
of the Mittag-Leffler no-event probability as $m \to \infty$ (`sections/results.tex:124`). -/
theorem tendsto_noEventProb_asymptotic {α t : ℝ} (hα : α ∈ Ioo 0 1) (ht : 0 < t) :
    Tendsto
      (fun m : ℕ ↦ noEventProb α t m * ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop (𝓝 1) := by
  simp_rw [noEventProb_def]
  obtain ⟨C, hC_pos, hbound⟩ :=
    Real.exists_abs_mittagLeffler_one_neg_sub_le hα.1 (by linarith [hα.2])
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hzero : Tendsto (fun m : ℕ ↦ C * Real.Gamma (1 - α) / (1 + (m : ℝ) ^ 2 * t ^ α))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        htα_pos))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < (m : ℝ) ^ 2 * t ^ α := by positivity
  have hprod_pos : 0 < (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α) := mul_pos hη_pos hG_pos
  have hdist : |Real.mittagLefflerOne α (-((m : ℝ) ^ 2 * t ^ α)) *
      ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)) - 1| ≤
      C * Real.Gamma (1 - α) / (1 + (m : ℝ) ^ 2 * t ^ α) := by
    rw [Real.mittagLefflerOne_def,
      show Real.mittagLeffler α 1 (-((m : ℝ) ^ 2 * t ^ α)) *
          ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)) - 1 =
          (Real.mittagLeffler α 1 (-((m : ℝ) ^ 2 * t ^ α)) -
            (Real.Gamma (1 - α))⁻¹ / ((m : ℝ) ^ 2 * t ^ α)) *
          ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)) by
        field_simp [hm_pos.ne', htα_pos.ne', hG_pos.ne'],
      abs_mul, abs_of_pos hprod_pos]
    refine (mul_le_mul_of_nonneg_right (hbound _ hη_pos) hprod_pos.le).trans_eq ?_
    field_simp [hm_pos.ne', htα_pos.ne']
  have hN_bound := hN m (le_of_max_le_left hm)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN_bound
  rw [Real.dist_eq]; exact lt_of_le_of_lt hdist hN_bound

/-- Discrepancy witness for the positive-sign no-event expression $P_0 = E_\alpha(m^2 t^\alpha)$
at `sections/results.tex:109`: for $\alpha > 0$, $m \ge 1$, and $t > 0$, $E_\alpha(m^2 t^\alpha) >
1$, so it cannot represent a probability. -/
theorem one_lt_mittagLefflerOne_pos_arg {α t : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t) :
    1 < Real.mittagLefflerOne α ((m : ℝ) ^ 2 * t ^ α) := by
  set x : ℝ := (m : ℝ) ^ 2 * t ^ α
  have hx_pos : 0 < x :=
    mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (Real.rpow_pos_of_pos ht α)
  have hsum := Real.hasSum_mittagLeffler hα 1 x
  have hle := hsum.summable.sum_le_tsum (Finset.range 2) fun k _ ↦
    div_nonneg (pow_nonneg hx_pos.le k) (Real.Gamma_pos_of_pos (by positivity)).le
  rw [hsum.tsum_eq, ← Real.mittagLefflerOne_def, Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, Real.Gamma_one, div_one, Nat.cast_one,
    mul_one, pow_one] at hle
  linarith [div_pos hx_pos (Real.Gamma_pos_of_pos (by positivity : 0 < α + 1))]

/-- Digamma difference equation $\sum_{k=0}^{N-1} (k + x)^{-1} = \psi(x + N) - \psi(x)$ for
$x > 0$ (`sections/results.tex:120`). -/
theorem sum_inv_add_eq_digamma_sub {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + x)⁻¹ = Real.digamma (x + N) - Real.digamma x := by
  have h := Real.digamma_apply_add_nat
    (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) N
  have hcomm : ∑ k ∈ Finset.range N, ((k : ℝ) + x)⁻¹ = ∑ k ∈ Finset.range N, (x + (k : ℝ))⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
  linarith

/-- Exact harmonic sum of the asymptotic return probabilities in terms of the digamma function
(`sections/results.tex:120-122`). -/
theorem sum_asympReturnProb_eq_digamma (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (2 / (Real.pi * (2 * (k : ℝ) + 1))) =
      (Real.digamma (3 / 2 + N) - Real.digamma (3 / 2)) / Real.pi := by
  have hshift : ∑ k ∈ Finset.Icc 1 N, (2 / (Real.pi * (2 * (k : ℝ) + 1))) =
      (∑ j ∈ Finset.range N, ((j : ℝ) + 3 / 2)⁻¹) / Real.pi := by
    rw [Finset.sum_div]
    refine Finset.sum_nbij (· - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨by omega, by rw [Finset.mem_coe, Finset.mem_range] at hj; omega⟩),
        Nat.add_sub_cancel j 1⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
    rw [show 2 * (k : ℝ) + 1 = 2 * (((k - 1 : ℕ) : ℝ) + 3 / 2) by linarith, inv_eq_one_div,
      div_div, mul_comm (((k - 1 : ℕ) : ℝ) + 3 / 2)]
    field_simp [Real.pi_ne_zero, (by positivity : (((k - 1 : ℕ) : ℝ) + 3 / 2) ≠ 0)]
  rw [hshift, sum_inv_add_eq_digamma_sub (by norm_num : (0 : ℝ) < 3 / 2) N]

/-- Exact shift $\psi(5/2) - \psi(3/2) = 2/3$ relative to the lower endpoint $\psi(5/2)$ printed
in `sections/results.tex:122`. -/
theorem digamma_five_halves_sub_three_halves :
    Real.digamma (5 / 2) - Real.digamma (3 / 2) = 2 / 3 := by
  have h := Real.digamma_apply_add_one
    (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m] : ∀ m : ℕ, (3 / 2 : ℝ) ≠ -(m : ℝ))
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h; linarith

/-- Repaired digamma return-probability approximation
$\xi_{\mathrm{rep}} = P_0 + \frac{P_0}{\pi}\bigl[\psi(3/2 + P_0^{-1}) - \psi(3/2)\bigr]$
(`sections/results.tex:122`). -/
noncomputable def xiApproxRepaired (α t : ℝ) (m : ℕ) : ℝ :=
  noEventProb α t m +
    (noEventProb α t m / Real.pi) *
      (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - Real.digamma (3 / 2))

lemma xiApproxRepaired_def (α t : ℝ) (m : ℕ) :
    xiApproxRepaired α t m =
      noEventProb α t m +
        (noEventProb α t m / Real.pi) *
          (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - Real.digamma (3 / 2)) := by rfl

/-- Literal digamma return-probability approximation
$\xi_{\mathrm{lit}} = P_0 + \frac{P_0}{\pi}\bigl[\psi(3/2 + P_0^{-1}) - \psi(5/2)\bigr]$
as printed in `sections/results.tex:122`. -/
noncomputable def xiApproxLiteral (α t : ℝ) (m : ℕ) : ℝ :=
  noEventProb α t m +
    (noEventProb α t m / Real.pi) *
      (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - Real.digamma (5 / 2))

lemma xiApproxLiteral_def (α t : ℝ) (m : ℕ) :
    xiApproxLiteral α t m =
      noEventProb α t m +
        (noEventProb α t m / Real.pi) *
          (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - Real.digamma (5 / 2)) := by rfl

private lemma tendsto_xiGeneral_log_asymptotic {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t)
    (c₀ : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        (noEventProb α t m + (noEventProb α t m / Real.pi) *
            (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - c₀)) /
          (2 * Real.log (m : ℝ) / (Real.pi * (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α))))
      atTop (𝓝 1) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hc_pos : 0 < t ^ α * Real.Gamma (1 - α) := mul_pos htα_pos hG_pos
  let S : ℕ → ℝ := fun m ↦ (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)
  let x : ℕ → ℝ := fun m ↦ 3 / 2 + (noEventProb α t m)⁻¹
  have hP_scale : Tendsto (fun m : ℕ ↦ noEventProb α t m * S m) atTop (𝓝 1) :=
    tendsto_noEventProb_asymptotic hα ht
  have hS_top : Tendsto S atTop atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      htα_pos).atTop_mul_const hG_pos
  have h2logm_top : Tendsto (fun m : ℕ ↦ 2 * Real.log (m : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two
  have hP_pos : ∀ᶠ m : ℕ in atTop, 0 < noEventProb α t m := by
    filter_upwards [eventually_ge_atTop 1,
      hP_scale.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm hPS
    exact pos_of_mul_pos_left hPS
      (mul_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) htα_pos) hG_pos).le
  have hx_div_S : Tendsto (fun m : ℕ ↦ x m / S m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) / S m + (noEventProb α t m * S m)⁻¹)
        atTop (𝓝 1) := by
      simpa only [zero_add, inv_one] using
        ((tendsto_const_nhds (x := (3 / 2 : ℝ))).div_atTop hS_top).add (hP_scale.inv₀ one_ne_zero)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hP_pos] with m hm hPm
    have hS_ne : S m ≠ 0 :=
      (mul_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) htα_pos) hG_pos).ne'
    dsimp only [x]; field_simp [hPm.ne', hS_ne]
  have hx_top : Tendsto x atTop atTop := by
    refine (hx_div_S.pos_mul_atTop zero_lt_one hS_top).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_mul_cancel₀ (x m)
      (mul_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) htα_pos) hG_pos).ne'
  have hlogx_div : Tendsto (fun m : ℕ ↦ Real.log (x m) / (2 * Real.log (m : ℝ))) atTop (𝓝 1) := by
    have hlog_ratio : Tendsto (fun m : ℕ ↦ Real.log (x m / S m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hx_div_S
    have hsum : Tendsto (fun m : ℕ ↦ Real.log (x m / S m) / (2 * Real.log (m : ℝ)) + 1 +
        Real.log (t ^ α * Real.Gamma (1 - α)) / (2 * Real.log (m : ℝ))) atTop (𝓝 1) := by
      simpa only [zero_add, add_zero] using
        ((hlog_ratio.div_atTop h2logm_top).add tendsto_const_nhds).add
          (tendsto_const_nhds.div_atTop h2logm_top)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hP_pos] with m hm hPm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hS_pos : 0 < S m := mul_pos (mul_pos (sq_pos_of_pos hm_pos) htα_pos) hG_pos
    have hx_pos : 0 < x m := by dsimp only [x]; positivity
    have hlog_eq : Real.log (x m) =
        Real.log (x m / S m) + 2 * Real.log (m : ℝ) + Real.log (t ^ α * Real.Gamma (1 - α)) := by
      have hx_eq : x m = (x m / S m) * ((m : ℝ) ^ 2 * (t ^ α * Real.Gamma (1 - α))) := by
        dsimp only [S]; field_simp [hm_pos.ne', htα_pos.ne', hG_pos.ne']
      conv_lhs => rw [hx_eq]
      rw [Real.log_mul (div_pos hx_pos hS_pos).ne' (mul_pos (sq_pos_of_pos hm_pos) hc_pos).ne',
        Real.log_mul (sq_pos_of_pos hm_pos).ne' hc_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
    rw [hlog_eq]; field_simp [hlogm_pos.ne']
  have hdigamma_diff : Tendsto (fun m : ℕ ↦ Real.digamma (x m) - Real.log (x m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hx_top)
    filter_upwards [hx_top.eventually (eventually_gt_atTop 0)] with m hxm
    rw [Real.norm_eq_abs]; exact Real.abs_digamma_sub_log_le hxm
  have hprod : Tendsto (fun m : ℕ ↦ (noEventProb α t m * S m) *
      (Real.pi / (2 * Real.log (m : ℝ)) +
        (Real.digamma (x m) - Real.log (x m)) / (2 * Real.log (m : ℝ)) +
        Real.log (x m) / (2 * Real.log (m : ℝ)) - c₀ / (2 * Real.log (m : ℝ))))
      atTop (𝓝 1) := by
    simpa only [zero_add, sub_zero, mul_one] using hP_scale.mul
      ((((tendsto_const_nhds.div_atTop h2logm_top).add
        (hdigamma_diff.div_atTop h2logm_top)).add hlogx_div).sub
        (tendsto_const_nhds.div_atTop h2logm_top))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  dsimp only [S, x]
  field_simp [Real.pi_ne_zero, hm_ne, htα_pos.ne', hG_pos.ne', hlogm_ne]; ring

private lemma tendsto_xiGeneral_mul_scale_atTop {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t)
    (c₀ : ℝ) :
    Tendsto
      (fun m : ℕ ↦ (noEventProb α t m + (noEventProb α t m / Real.pi) *
            (Real.digamma (3 / 2 + (noEventProb α t m)⁻¹) - c₀)) *
          ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop atTop := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hlog_top : Tendsto (fun m : ℕ ↦ 2 * Real.log (m : ℝ) / Real.pi) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      zero_lt_two).atTop_div_const Real.pi_pos
  refine ((tendsto_xiGeneral_log_asymptotic hα ht c₀).pos_mul_atTop zero_lt_one hlog_top).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  field_simp [Real.pi_ne_zero, hm_ne, htα_pos.ne', hG_pos.ne', hlogm_ne]

private lemma not_tendsto_nhds_one_of_tendsto_atTop {f : ℕ → ℝ} (htop : Tendsto f atTop atTop) :
    ¬ Tendsto f atTop (𝓝 1) := fun h1 ↦ by
  obtain ⟨m, hm1, hm2⟩ :=
    ((h1.eventually (Iio_mem_nhds one_lt_two)).and (htop.eventually (eventually_gt_atTop 2))).exists
  linarith

/-- Sharp logarithmic asymptotic
$\xi_{\mathrm{rep}}(m) \sim \frac{2 \log m}{\pi m^2 t^\alpha \Gamma(1 - \alpha)}$ of the repaired
digamma formula (`sections/results.tex:122-124`). -/
theorem tendsto_xiApproxRepaired_log_asymptotic {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ xiApproxRepaired α t m /
        (2 * Real.log (m : ℝ) / (Real.pi * (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α))))
      atTop (𝓝 1) :=
  tendsto_xiGeneral_log_asymptotic hα ht (Real.digamma (3 / 2))

/-- Sharp logarithmic asymptotic
$\xi_{\mathrm{lit}}(m) \sim \frac{2 \log m}{\pi m^2 t^\alpha \Gamma(1 - \alpha)}$ of the literal
digamma formula from `sections/results.tex:122`. -/
theorem tendsto_xiApproxLiteral_log_asymptotic {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ xiApproxLiteral α t m /
        (2 * Real.log (m : ℝ) / (Real.pi * (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α))))
      atTop (𝓝 1) :=
  tendsto_xiGeneral_log_asymptotic hα ht (Real.digamma (5 / 2))

/-- Divergence of $\xi_{\mathrm{rep}}(m) \cdot m^2 t^\alpha \Gamma(1 - \alpha) \to +\infty$ due to
the $\frac{2}{\pi} \log m$ factor from $\psi(3/2 + P_0^{-1})$ (`sections/results.tex:124`). -/
theorem tendsto_xiApproxRepaired_mul_scale_atTop {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ xiApproxRepaired α t m * ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop atTop :=
  tendsto_xiGeneral_mul_scale_atTop hα ht (Real.digamma (3 / 2))

/-- Discrepancy witness for `sections/results.tex:124`: `xiApproxRepaired` does not satisfy
$\xi \sim [m^2 t^\alpha \Gamma(1 - \alpha)]^{-1}$. -/
theorem not_tendsto_xiApproxRepaired_mul_scale_one {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) :
    ¬ Tendsto (fun m : ℕ ↦ xiApproxRepaired α t m * ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop (𝓝 1) :=
  not_tendsto_nhds_one_of_tendsto_atTop (tendsto_xiApproxRepaired_mul_scale_atTop hα ht)

/-- Divergence of $\xi_{\mathrm{lit}}(m) \cdot m^2 t^\alpha \Gamma(1 - \alpha) \to +\infty$ due to
the $\frac{2}{\pi} \log m$ factor from $\psi(3/2 + P_0^{-1})$ (`sections/results.tex:124`). -/
theorem tendsto_xiApproxLiteral_mul_scale_atTop {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ xiApproxLiteral α t m * ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop atTop :=
  tendsto_xiGeneral_mul_scale_atTop hα ht (Real.digamma (5 / 2))

/-- Discrepancy witness for `sections/results.tex:124`: `xiApproxLiteral` does not satisfy
$\xi \sim [m^2 t^\alpha \Gamma(1 - \alpha)]^{-1}$. -/
theorem not_tendsto_xiApproxLiteral_mul_scale_one {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) :
    ¬ Tendsto (fun m : ℕ ↦ xiApproxLiteral α t m * ((m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
      atTop (𝓝 1) :=
  not_tendsto_nhds_one_of_tendsto_atTop (tendsto_xiApproxLiteral_mul_scale_atTop hα ht)

/-- Variance $\sigma^2 = (c m^2)^2 \xi (1 - \xi)$ of the two-valued Monte Carlo outcome taking
value $c m^2$ with probability $\xi$ and $0$ with probability $1 - \xi$
(`sections/results.tex:97, 126`). -/
def bernoulliOutcomeVariance (c : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  (c * (m : ℝ) ^ 2) ^ 2 * ξ * (1 - ξ)

lemma bernoulliOutcomeVariance_def (c : ℝ) (m : ℕ) (ξ : ℝ) :
    bernoulliOutcomeVariance c m ξ = (c * (m : ℝ) ^ 2) ^ 2 * ξ * (1 - ξ) := by rfl

/-- Elementary identity $\mathbb{E}[X^2] - (\mathbb{E}[X])^2 = (c m^2)^2 \xi (1 - \xi)$ for the
two-point outcome (`sections/results.tex:97`). -/
theorem bernoulliOutcomeVariance_eq_secondMoment_sub_sq_mean (c : ℝ) (m : ℕ) (ξ : ℝ) :
    ξ * (c * (m : ℝ) ^ 2) ^ 2 - (ξ * (c * (m : ℝ) ^ 2)) ^ 2 =
      bernoulliOutcomeVariance c m ξ := by
  rw [bernoulliOutcomeVariance_def]; ring

/-- Sharp asymptotic variance scaling
$\sigma^2 \sim \frac{2 c^2 m^2 \log m}{\pi t^\alpha \Gamma(1 - \alpha)}$ for the explicit digamma
return-probability formula `xiApproxRepaired` (`sections/results.tex:122-128`). -/
theorem tendsto_bernoulliOutcomeVariance_xiApprox_asymptotic {α t c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) (hc : c ≠ 0) :
    Tendsto (fun m : ℕ ↦ bernoulliOutcomeVariance c m (xiApproxRepaired α t m) /
        (2 * c ^ 2 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (Real.pi * t ^ α * Real.Gamma (1 - α))))
      atTop (𝓝 1) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hxi_asymp := tendsto_xiApproxRepaired_log_asymptotic hα ht
  have hlog_div_sq : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      calc Real.log (m : ℝ) / (m : ℝ) ^ 2
          ≤ (m : ℝ) / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hm_pos])
              (sq_nonneg _)
        _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
  have hxi_zero : Tendsto (fun m : ℕ ↦ xiApproxRepaired α t m) atTop (𝓝 0) := by
    have hscale_zero : Tendsto (fun m : ℕ ↦
        2 * Real.log (m : ℝ) / (Real.pi * (m : ℝ) ^ 2 * t ^ α * Real.Gamma (1 - α)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hlog_div_sq.const_mul (2 / (Real.pi * t ^ α * Real.Gamma (1 - α)))).congr fun _ ↦ by ring
    have hmul := hxi_asymp.mul hscale_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    exact div_mul_cancel₀ _ (div_ne_zero (mul_ne_zero two_ne_zero hlogm_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hm_ne)) htα_pos.ne')
        hG_pos.ne'))
  have hprod := hxi_asymp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hxi_zero)
  simp only [sub_zero, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  rw [bernoulliOutcomeVariance_def]
  field_simp [hc, Real.pi_ne_zero, hm_ne, htα_pos.ne', hG_pos.ne', hlogm_ne]

/-- Asymptotic variance scaling $\sigma^2 \sim c^2 m^2 \frac{t^{-\alpha}}{\Gamma(1 - \alpha)}$ of
`\label{eq:variance_poisson}` (`sections/results.tex:126`) for the leading no-event probability
$P_0 = E_\alpha(-m^2 t^\alpha)$. -/
theorem tendsto_bernoulliOutcomeVariance_noEventProb_asymptotic {α t c : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) (hc : c ≠ 0) :
    Tendsto (fun m : ℕ ↦ bernoulliOutcomeVariance c m (noEventProb α t m) /
        (c ^ 2 * (m : ℝ) ^ 2 * (t ^ (-α) / Real.Gamma (1 - α))))
      atTop (𝓝 1) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hP := tendsto_noEventProb_asymptotic hα ht
  have hP_zero : Tendsto (noEventProb α t) atTop (𝓝 0) := by
    have hmul := hP.mul (tendsto_inv_atTop_zero.comp
      ((((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        htα_pos).atTop_mul_const hG_pos))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact mul_inv_cancel_right₀
      (mul_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) htα_pos) hG_pos).ne'
      (noEventProb α t m)
  have hprod := hP.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hP_zero)
  simp only [sub_zero, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [bernoulliOutcomeVariance_def, Real.rpow_neg ht.le]
  field_simp [hc, (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0), htα_pos.ne', hG_pos.ne']

end ReturnProbabilityAndVariance

/-! ### Section 4.3: FEM Fractional System & Higher-Order Mittag-Leffler Derivatives -/

section FemFractionalSystem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equivalence of the lumped-mass FEM system $\mat{B} D_t^\alpha \vec{u} = \mat{K} \vec{u} +
\vec{h}$ with $D_t^\alpha \vec{u} = (\mat{B}^{-1}\mat{K})\vec{u} + \mat{B}^{-1}\vec{h}$ for any
invertible mass matrix $\mat{B}$ (`\label{eq:fem}`, `sections/results.tex:178-188`). -/
theorem fem_lumped_system_iff {B : Matrix n n ℝ} (hB : IsUnit B.det) (K : Matrix n n ℝ)
    (du u h : n → ℝ) :
    B.mulVec du = K.mulVec u + h ↔ du = (B⁻¹ * K).mulVec u + B⁻¹.mulVec h := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := congrArg (B⁻¹.mulVec ·) heq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec] at h1
  · rw [heq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hB, Matrix.one_mul, Matrix.one_mulVec]

/-- Specialization of `fem_lumped_system_iff` to a lumped diagonal mass matrix
$\mat{B} = \mathrm{diag}(b_1, \dots, b_n)$ with $b_i \ne 0$ (`sections/results.tex:178-180`). -/
theorem fem_diagonal_mass_system_iff {b : n → ℝ} (hb : ∀ i, b i ≠ 0) (K : Matrix n n ℝ)
    (du u h : n → ℝ) :
    (Matrix.diagonal b).mulVec du = K.mulVec u + h ↔
      du = ((Matrix.diagonal b)⁻¹ * K).mulVec u + (Matrix.diagonal b)⁻¹.mulVec h :=
  fem_lumped_system_iff
    (by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i)
    K du u h

/-- Repaired inhomogeneous FEM Duhamel formula using the two-parameter Mittag-Leffler matrix
kernel $E_{\alpha,\alpha}(\mat{A}(t - s)^\alpha)$ (repaired form of `\label{eq:fem_solution}`,
`sections/results.tex:186`). -/
noncomputable def repairedFemSolution (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) :
    n → ℝ :=
  (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ +
    fun i ↦ ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
      ((NormedSpace.mittagLeffler α α ((t - s) ^ α • A)).mulVec v i)

lemma repairedFemSolution_def (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) :
    repairedFemSolution α A u₀ v t =
      (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ +
        fun i ↦ ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
          ((NormedSpace.mittagLeffler α α ((t - s) ^ α • A)).mulVec v i) := by rfl

@[simp]
lemma repairedFemSolution_apply (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) (i : n) :
    repairedFemSolution α A u₀ v t i =
      ((NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀) i +
        ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
          ((NormedSpace.mittagLeffler α α ((t - s) ^ α • A)).mulVec v i) := by rfl

/-- Literal inhomogeneous FEM formula from `\label{eq:fem_solution}` (`sections/results.tex:186`),
which prints the one-parameter kernel $E_\alpha$ instead of $E_{\alpha,\alpha}$. -/
noncomputable def literalFemSolution (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) :
    n → ℝ :=
  (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ +
    fun i ↦ ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
      ((NormedSpace.mittagLefflerOne α ((t - s) ^ α • A)).mulVec v i)

lemma literalFemSolution_def (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) :
    literalFemSolution α A u₀ v t =
      (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ +
        fun i ↦ ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
          ((NormedSpace.mittagLefflerOne α ((t - s) ^ α • A)).mulVec v i) := by rfl

@[simp]
lemma literalFemSolution_apply (α : ℝ) (A : Matrix n n ℝ) (u₀ v : n → ℝ) (t : ℝ) (i : n) :
    literalFemSolution α A u₀ v t i =
      ((NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀) i +
        ∫ s in Ioc 0 t, (t - s) ^ (α - 1) *
          ((NormedSpace.mittagLefflerOne α ((t - s) ^ α • A)).mulVec v i) := by rfl

/-- Under zero forcing $\vec{v} = 0$ ($\vec{h} = 0$), the FEM Duhamel formula reduces to the
homogeneous Mittag-Leffler solution (`sections/results.tex:188`). -/
theorem repairedFemSolution_zero_forcing (α : ℝ) (A : Matrix n n ℝ) (u₀ : n → ℝ) (t : ℝ) :
    repairedFemSolution α A u₀ 0 t = fractionalRateSolution α A u₀ t := by
  ext i; simp [repairedFemSolution_apply, fractionalRateSolution_apply]

omit [DecidableEq n] in
private lemma matrixEntryBound_pos (A : Matrix n n ℝ) :
    0 < 1 + ∑ p : n, ∑ q : n, |A p q| :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma matrix_mittagLeffler_entry_hasSum {α : ℝ} (hα : 0 < α) (β : ℝ)
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * (k : ℝ) + β))⁻¹ * (t ^ α) ^ k * (A ^ k) i j)
      (NormedSpace.mittagLeffler α β (t ^ α • A) i j) := by
  have h0 := (Matrix.hasSum_mittagLeffler hα β (t ^ α • A)).map
    (⟨⟨fun B : Matrix n n ℝ ↦ B i j, rfl⟩, fun _ _ ↦ rfl⟩ : Matrix n n ℝ →+ ℝ)
    ((continuous_apply j).comp (continuous_apply i))
  refine h0.congr_fun fun k ↦ ?_
  change _ = ((Real.Gamma (α * (k : ℝ) + β))⁻¹ • (t ^ α • A) ^ k) i j
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma matrix_mittagLeffler_entry_abs_le {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 < β)
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    |NormedSpace.mittagLeffler α β (t ^ α • A) i j| ≤
      Real.mittagLeffler α β ((1 + ∑ p : n, ∑ q : n, |A p q|) * t ^ α) := by
  set M : ℝ := 1 + ∑ p : n, ∑ q : n, |A p q|
  have hA := matrix_mittagLeffler_entry_hasSum hα β A t i j
  have hR := Real.hasSum_mittagLeffler hα β (M * t ^ α)
  have hterm_le : ∀ k : ℕ,
      ‖(Real.Gamma (α * (k : ℝ) + β))⁻¹ * (t ^ α) ^ k * (A ^ k) i j‖ ≤
        (M * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + β) := fun k ↦ by
    have hG_pos : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht α
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hG_pos, abs_pow,
      abs_of_nonneg htα, mul_pow, div_eq_inv_mul]
    linarith [mul_le_mul_of_nonneg_left (Matrix.mittagLeffler_entry_pow_le A k i j)
      (mul_nonneg (inv_nonneg.mpr hG_pos.le) (pow_nonneg htα k))]
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖(Real.Gamma (α * (k : ℝ) + β))⁻¹ * (t ^ α) ^ k * (A ^ k) i j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hR.summable
  rw [← hA.tsum_eq, ← Real.norm_eq_abs, ← hR.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hR.summable)

private lemma integrableOn_exp_neg_mul_rpow_mul_matrix_mittagLeffler {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (A : Matrix n n ℝ)
    (hMs : 1 + ∑ p : n, ∑ q : n, |A p q| < s ^ α) (i j : n) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (β - 1) * NormedSpace.mittagLeffler α β (t ^ α • A) i j))
      (Ioi 0) := by
  have hM_pos := matrixEntryBound_pos A
  have hdom := Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα hβ hs
    (by rwa [abs_of_pos hM_pos])
  refine hdom.mono' ?_ ?_
  · have hmat_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ NormedSpace.mittagLeffler α β (t ^ α • A) i j) (volume.restrict (Ioi 0)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t ↦ ∑ k ∈ Finset.range N,
        (Real.Gamma (α * (k : ℝ) + β))⁻¹ * (t ^ α) ^ k * (A ^ k) i j) (fun N ↦ ?_)
        (ae_of_all _ fun t ↦ (matrix_mittagLeffler_entry_hasSum hα β A t i j).tendsto_sum_nat)
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (aestronglyMeasurable_const.mul
          ((ContinuousOn.rpow_const continuousOn_id
            fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').pow k |>.aestronglyMeasurable
              measurableSet_Ioi)).mul aestronglyMeasurable_const
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (((ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').aestronglyMeasurable measurableSet_Ioi).mul
          hmat_meas)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (matrix_mittagLeffler_entry_abs_le hα hβ A ht0.le i j)
        (Real.rpow_pos_of_pos ht0 _).le)
      (Real.exp_pos _).le

private lemma hasSum_realLaplaceTransform_matrix_mittagLeffler {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (A : Matrix n n ℝ)
    (hMs : 1 + ∑ p : n, ∑ q : n, |A p q| < s ^ α) (i j : n) :
    HasSum (fun k : ℕ ↦ s ^ (-β) * ((s ^ (-α) • A) ^ k) i j)
      (realLaplaceTransform
        (fun t : ℝ ↦ t ^ (β - 1) * NormedSpace.mittagLeffler α β (t ^ α • A) i j) s) := by
  have hM_pos := matrixEntryBound_pos A
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hspow_div : ∀ k : ℕ, (1 / s) ^ (α * (k : ℝ) + β) = s ^ (-β) / (s ^ α) ^ k := fun k ↦ by
    rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
      Real.rpow_neg hs.le]; field_simp [(pow_pos hsα_pos k).ne']
  let F : ℕ → ℝ → ℝ := fun k t ↦ Real.exp (-s * t) * (t ^ (β - 1) *
    ((Real.Gamma (α * (k : ℝ) + β))⁻¹ * (t ^ α) ^ k * (A ^ k) i j))
  have hF_eq : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ),
      F k t = ((Real.Gamma (α * (k : ℝ) + β))⁻¹ * (A ^ k) i j) *
        (t ^ (α * (k : ℝ) + β - 1) * Real.exp (-(s * t))) := fun k t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [F]
    rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le, neg_mul,
      show t ^ (α * (k : ℝ) + β - 1) = t ^ (β - 1) * t ^ (α * (k : ℝ)) by
        rw [← Real.rpow_add ht0]; congr 1; ring]; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k ↦ by
    have hpos : 0 < α * (k : ℝ) + β := by positivity
    have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (α * k + β - 1))
        (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ ↦ Real.exp (-u) * u ^ (α * k + β - 1)) 0 hs).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (α * k + β - 1) * Real.exp (-(s * t))) (Ioi 0) := by
      refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(α * k + β - 1)))) (fun t ht ↦ ?_)
        measurableSet_Ioi
      have hs_c : s ^ (-(α * k + β - 1)) * s ^ (α * k + β - 1) = 1 := by
        rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
      rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
      linear_combination t ^ (α * k + β - 1) * Real.exp (-(s * t)) * hs_c
    exact IntegrableOn.congr_fun (hbase.const_mul _)
      (fun t ht ↦ (hF_eq k t ht).symm) measurableSet_Ioi
  have hF_integral : ∀ k : ℕ,
      ∫ t in Ioi (0 : ℝ), F k t = s ^ (-β) * ((s ^ (-α) • A) ^ k) i j := fun k ↦ by
    have hpos : 0 < α * (k : ℝ) + β := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi (hF_eq k), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs, smul_pow, Matrix.smul_apply, smul_eq_mul,
      hspow_div k, Real.rpow_neg hs.le, Real.rpow_neg hs.le, inv_pow]
    field_simp [(Real.Gamma_pos_of_pos hpos).ne', (pow_pos hsα_pos k).ne']
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg hM_pos.le hsα_pos.le)
        ((div_lt_one hsα_pos).mpr hMs)).mul_left (s ^ (-β)))
    have hpos : 0 < α * (k : ℝ) + β := by positivity
    have hG_pos : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos hpos
    have hnorm_eq : ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
        (Real.Gamma (α * (k : ℝ) + β))⁻¹ * |(A ^ k) i j| *
          ((1 / s) ^ (α * (k : ℝ) + β) * Real.Gamma (α * (k : ℝ) + β)) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hF_eq k t ht, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hG_pos,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _), abs_of_pos (Real.exp_pos _)]
    rw [hnorm_eq, hspow_div k, div_pow,
      show (Real.Gamma (α * (k : ℝ) + β))⁻¹ * |(A ^ k) i j| *
          (s ^ (-β) / (s ^ α) ^ k * Real.Gamma (α * (k : ℝ) + β)) =
          s ^ (-β) * (|(A ^ k) i j| / (s ^ α) ^ k) by
        field_simp [hG_pos.ne', (pow_pos hsα_pos k).ne']]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Matrix.mittagLeffler_entry_pow_le A k i j)
        (pow_pos hsα_pos k).le)
      (Real.rpow_pos_of_pos hs (-β)).le
  have hint_eq : realLaplaceTransform
      (fun t : ℝ ↦ t ^ (β - 1) * NormedSpace.mittagLeffler α β (t ^ α • A) i j) s =
      ∫ t in Ioi (0 : ℝ), ∑' k : ℕ, F k t := by
    rw [realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    rw [← (matrix_mittagLeffler_entry_hasSum hα β A t i j).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
  rw [hint_eq]
  simpa only [hF_integral] using hasSum_integral_of_summable_integral_norm hF_int hsum_norm

private lemma integral_ite_le_Ioi {u : ℝ} (hu0 : 0 < u) (f : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), if u ≤ t then f t else 0) = ∫ t in Ioi u, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ u} = 0)] with t ht
  by_cases htu : u < t
  · simp [Set.indicator, htu, htu.le, hu0.trans htu]
  · simp [Set.indicator, htu, show ¬u ≤ t from fun hle ↦ htu (lt_of_le_of_ne hle ht.symm)]

private lemma integrable_duhamel_prod {s : ℝ} (hs : 0 < s) {K : ℝ → ℝ}
    (hK_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * K u) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then Real.exp (-s * p.1) * K p.2 else 0)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then Real.exp (-s * p.1) * K p.2 else 0
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) := by
    have hK_meas : AEStronglyMeasurable K μ := by
      have hmul : (fun u : ℝ ↦ Real.exp (s * u) * (Real.exp (-s * u) * K u)) = K := by
        ext u; rw [← mul_assoc, ← Real.exp_add]; simp
      rw [← hmul]; exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hK_int.1
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hK_meas.comp_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)
  rw [integrable_prod_iff' hG_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hfun : (fun t : ℝ ↦ G (t, u)) =
        Set.indicator (Ici u) (fun t : ℝ ↦ Real.exp (-s * t) * K u) := by
      ext t; simp [G, Set.indicator]
    rw [hfun]
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * K u) (Ici u) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) u).congr_set_ae
        Ioi_ae_eq_Ici.symm).mul_const (K u)
    exact (hexp_int.integrable_indicator measurableSet_Ici).mono_measure Measure.restrict_le_self
  · refine Integrable.congr (hK_int.norm.const_mul s⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 : (∫ t in Ioi (0 : ℝ), ‖G (t, u)‖) = ∫ t in Ioi u, Real.exp (-s * t) * |K u| := by
      rw [← integral_ite_le_Ioi (mem_Ioi.mp hu)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      by_cases hut : u ≤ t <;>
        simp [G, hut, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h1, integral_mul_const, integral_exp_mul_Ioi (by linarith : -s < 0) u,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    field_simp [hs.ne']

private lemma realLaplaceTransform_duhamel_of_integrable {s : ℝ} (hs : 0 < s) {K : ℝ → ℝ}
    (hK_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * K u) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ r in Ioc 0 t, K (t - r)) (Ioi 0) ∧
      realLaplaceTransform (fun t : ℝ ↦ ∫ r in Ioc 0 t, K (t - r)) s =
        s⁻¹ * realLaplaceTransform K s := by
  have hG_int := integrable_duhamel_prod hs hK_int
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-s * t) * (∫ r in Ioc 0 t, K (t - r)) =
        ∫ u in Ioi (0 : ℝ), if u ≤ t then Real.exp (-s * t) * K u else 0 := fun t ht ↦ by
    have hsub := intervalIntegral.integral_comp_sub_left (f := K) (a := (0 : ℝ)) (b := t) t
    rw [sub_self, sub_zero, intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
      intervalIntegral.integral_of_le (mem_Ioi.mp ht).le] at hsub
    rw [hsub, ← integral_const_mul, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu0 : 0 < u <;> by_cases hut : u ≤ t <;> simp [Set.indicator, hu0, hut]
  refine ⟨Integrable.congr hG_int.integral_prod_left
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hslice t ht).symm), ?_⟩
  rw [realLaplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi hslice,
    MeasureTheory.integral_integral_swap hG_int, realLaplaceTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [integral_ite_le_Ioi (mem_Ioi.mp hu), integral_mul_const,
    integral_exp_mul_Ioi (by linarith : -s < 0) u]
  field_simp [hs.ne']

/-- Exact Laplace-domain Caputo ODE identity
$(s^\alpha \mat{I} - \mat{A}) \hat{\vec{u}}(s) = s^{\alpha - 1} \vec{u}_0 + s^{-1} \vec{v}$
verified for `repairedFemSolution` at all sufficiently large $s > 0$
(`\label{eq:fem_solution}`, `sections/results.tex:178-188`). -/
theorem realLaplaceTransform_repairedFemSolution {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (A : Matrix n n ℝ) (hMs : 1 + ∑ p : n, ∑ q : n, |A p q| < s ^ α) (u₀ v : n → ℝ) :
    ((s ^ α • (1 : Matrix n n ℝ) - A).mulVec
        fun i ↦ realLaplaceTransform (fun t ↦ repairedFemSolution α A u₀ v t i) s) =
      s ^ (α - 1) • u₀ + s⁻¹ • v := by
  have hM_pos := matrixEntryBound_pos A
  set M : ℝ := 1 + ∑ p : n, ∑ q : n, |A p q|
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hN_sum : ∀ i j : n, Summable (fun k : ℕ ↦ ((s ^ (-α) • A) ^ k) i j) := fun i j ↦ by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (div_nonneg hM_pos.le hsα_pos.le)
      ((div_lt_one hsα_pos).mpr hMs)) fun k ↦ ?_
    rw [Real.norm_eq_abs, smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos hs (-α)), Real.rpow_neg hs.le, inv_pow, div_pow,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Matrix.mittagLeffler_entry_pow_le A k i j)
      (inv_nonneg.mpr (pow_pos hsα_pos k).le)
  let N : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, ((s ^ (-α) • A) ^ k) i j
  have hN_inv : (s ^ α • (1 : Matrix n n ℝ) - A) * (s ^ (-α) • N) = 1 := by
    have hN_eq : (1 - s ^ (-α) • A) * N = 1 := by
      ext i j
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
      have htsum_shift : (∑' k : ℕ, ((s ^ (-α) • A) ^ k) i j) =
          (1 : Matrix n n ℝ) i j + ∑' k : ℕ, ((s ^ (-α) • A) ^ (k + 1)) i j := by
        simpa only [pow_zero] using (hN_sum i j).tsum_eq_zero_add
      have hmul_eq : ∑ l : n, (s ^ (-α) • A) i l * N l j =
          ∑' k : ℕ, ((s ^ (-α) • A) ^ (k + 1)) i j := by
        simp_rw [show ∀ l : n, (s ^ (-α) • A) i l * N l j =
            ∑' k : ℕ, (s ^ (-α) • A) i l * ((s ^ (-α) • A) ^ k) l j from fun l ↦ by
          dsimp only [N]; rw [Matrix.of_apply, tsum_mul_left]]
        rw [← Summable.tsum_finsetSum (fun l _ ↦ (hN_sum l j).mul_left _)]
        congr 1; ext k; rw [pow_succ', Matrix.mul_apply]
      dsimp only [N]; rw [Matrix.of_apply, htsum_shift, hmul_eq]; ring
    rw [show s ^ α • (1 : Matrix n n ℝ) - A = s ^ α • (1 - s ^ (-α) • A) by
        rw [smul_sub, smul_smul, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_smul],
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.rpow_add hs, add_neg_cancel,
      Real.rpow_zero, one_smul, hN_eq]
  have hvec_lap : ∀ {β : ℝ} (hβ : 0 < β) (w : n → ℝ) (i : n),
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (β - 1) * ((NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec w i))) (Ioi 0) ∧
      realLaplaceTransform
        (fun t : ℝ ↦ t ^ (β - 1) * ((NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec w i)) s =
        s ^ (-β) * (N.mulVec w i) := fun {β} hβ w i ↦ by
    have hrew : (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (β - 1) * ((NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec w i))) =
        fun t ↦ ∑ j : n, (Real.exp (-s * t) *
          (t ^ (β - 1) * NormedSpace.mittagLeffler α β (t ^ α • A) i j)) * w j := by
      ext t; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_j : ∀ j ∈ (Finset.univ : Finset n), IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-s * t) *
          (t ^ (β - 1) * NormedSpace.mittagLeffler α β (t ^ α • A) i j)) * w j) (Ioi 0) :=
      fun j _ ↦
        (integrableOn_exp_neg_mul_rpow_mul_matrix_mittagLeffler hα hβ hs A hMs i j).mul_const (w j)
    refine ⟨by rw [hrew]; exact integrable_finsetSum Finset.univ hint_j, ?_⟩
    rw [realLaplaceTransform_def, hrew, integral_finsetSum Finset.univ hint_j]
    simp only [integral_mul_const, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL := (hasSum_realLaplaceTransform_matrix_mittagLeffler hα hβ hs A hMs i j).tsum_eq
    rw [← realLaplaceTransform_def, ← hL, tsum_mul_left]; dsimp only [N]; rw [Matrix.of_apply]; ring
  have hU_eq : (fun i ↦ realLaplaceTransform (fun t ↦ repairedFemSolution α A u₀ v t i) s) =
      (s ^ (α - 1) • (s ^ (-α) • N)).mulVec u₀ + s⁻¹ • ((s ^ (-α) • N).mulVec v) := by
    ext i
    obtain ⟨hhom_int', hhom_lap'⟩ := hvec_lap zero_lt_one u₀ i
    obtain ⟨hK_int, hK_lap⟩ := hvec_lap hα v i
    obtain ⟨hduh_int, hduh_lap⟩ := realLaplaceTransform_duhamel_of_integrable hs hK_int
    have hhom_fun : (fun t : ℝ ↦ (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ i) =
        fun t ↦ t ^ ((1 : ℝ) - 1) * ((NormedSpace.mittagLeffler α 1 (t ^ α • A)).mulVec u₀ i) := by
      ext t; simp [NormedSpace.mittagLefflerOne_def]
    have hhom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
        ((NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ i)) (Ioi 0) :=
      hhom_int'.congr (ae_of_all _ fun t ↦ by simp [NormedSpace.mittagLefflerOne_def])
    rw [show realLaplaceTransform (fun t ↦ repairedFemSolution α A u₀ v t i) s =
        realLaplaceTransform (fun t ↦ (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec u₀ i) s +
        realLaplaceTransform (fun t ↦ ∫ r in Ioc 0 t, (t - r) ^ (α - 1) *
          ((NormedSpace.mittagLeffler α α ((t - r) ^ α • A)).mulVec v i)) s by
        simp only [realLaplaceTransform_def, repairedFemSolution_apply, mul_add]
        exact integral_add hhom_int hduh_int, hhom_fun, hhom_lap', hduh_lap, hK_lap]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul]
    rw [show s ^ (-(1 : ℝ)) = s ^ (α - 1) * s ^ (-α) by rw [← Real.rpow_add hs]; congr 1; ring]
    ring
  rw [hU_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_smul, hN_inv, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Concrete discrepancy witness for `\label{eq:fem_solution}` (`sections/results.tex:186`):
for $n = 1$, $\alpha = 1/2$, $\mat{A} = 0$, $\vec{u}_0 = 0$, $\vec{v} = (1)$, and $t = 1$, the
literal $E_\alpha$ kernel evaluates to $2$, whereas the repaired $E_{\alpha,\alpha}$ kernel
evaluates to $2 / \sqrt{\pi} \ne 2$. -/
theorem literalFemSolution_ne_repairedFemSolution_witness :
    literalFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 = 2 ∧
      repairedFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 =
        2 / Real.sqrt Real.pi ∧
      literalFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 ≠
        repairedFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 := by
  have hint_rpow : ∫ s in Ioc (0 : ℝ) 1, (1 - s) ^ ((1 / 2 : ℝ) - 1) = 2 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1)) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 2 : ℝ) - 1))]; norm_num
  have hlit : literalFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 = 2 := by
    simpa [literalFemSolution_apply, NormedSpace.mittagLefflerOne_zero] using hint_rpow
  have hrep : repairedFemSolution (1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ ↦ 1) 1 0 =
      2 / Real.sqrt Real.pi := by
    simp only [repairedFemSolution_apply, smul_zero, NormedSpace.mittagLefflerOne_zero,
      NormedSpace.mittagLeffler_zero, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add, mul_one]
    rw [integral_mul_const, hint_rpow, Real.Gamma_one_half_eq, div_eq_mul_inv]
  refine ⟨hlit, hrep, ?_⟩
  rw [hlit, hrep]; intro heq
  have hsq1 : Real.sqrt Real.pi = 1 := by
    linarith [(eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mp heq]
  have hpi1 := congrArg (· ^ 2) hsq1
  rw [Real.sq_sqrt Real.pi_nonneg, one_pow] at hpi1; linarith [Real.two_le_pi]

end FemFractionalSystem

/-! ### Section 4.3: Higher-Order Mittag-Leffler Derivatives -/

section HigherOrderDerivatives

private lemma ascPochhammer_eval_succ_mul_factorial (m k : ℕ) :
    (ascPochhammer ℕ m).eval (k + 1) * k.factorial = (m + k).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih,
      show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
    simp only [Nat.cast_id]; ring

private lemma descFactorial_add_mul_factorial (m k : ℕ) :
    Nat.descFactorial (m + k) k * m.factorial = (m + k).factorial := by
  have h := Nat.factorial_mul_descFactorial (n := m + k) (k := k) (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at h; linarith

private lemma ascPochhammer_cast_mul_factorial {R : Type*} [CommSemiring R] (m k : ℕ) :
    (ascPochhammer R m).eval ((k : R) + 1) * (k.factorial : R) =
      (Nat.descFactorial (m + k) k : R) * (m.factorial : R) := by
  have hcast : (((ascPochhammer ℕ m).eval (k + 1 : ℕ) : ℕ) : R) =
      (ascPochhammer R m).eval ((k : R) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ascPochhammer_eval_cast (S := R) (k := k + 1) m
  have hnat : (ascPochhammer ℕ m).eval (k + 1) * k.factorial =
      Nat.descFactorial (m + k) k * m.factorial := by
    rw [ascPochhammer_eval_succ_mul_factorial, descFactorial_add_mul_factorial]
  have hR := congrArg (Nat.cast (R := R)) hnat
  simpa only [Nat.cast_mul, hcast] using hR

/-- Closed form $\frac{d^k}{dz^k} E_\alpha(z) = k! \, E_{\alpha, \alpha k + 1}^{k + 1}(z)$ in
terms of the complex Prabhakar function (`sections/results.tex:224`). -/
theorem iteratedDeriv_complex_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (Complex.mittagLefflerOne α) z =
      (k.factorial : ℂ) * Complex.prabhakar α (α * (k : ℂ) + 1) ((k : ℂ) + 1) z := by
  induction k generalizing z with
  | zero => simp [Complex.mittagLefflerOne_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (Complex.mittagLefflerOne α) =
        fun w : ℂ ↦ (k.factorial : ℂ) * Complex.prabhakar α (α * (k : ℂ) + 1) ((k : ℂ) + 1) w
      from funext ih, ((Complex.hasDerivAt_prabhakar hα (α * (k : ℂ) + 1) ((k : ℂ) + 1) z).const_mul
      (k.factorial : ℂ)).deriv]
    push_cast [Nat.factorial_succ]
    rw [show α + (α * (k : ℂ) + 1) = α * ((k : ℂ) + 1) + 1 by ring]; ring

/-- Power-series expansion
$\frac{d^k}{dz^k} E_\alpha(z) = \sum_{m=0}^\infty \frac{(m + k)_k}{\Gamma(\alpha(m + k) + 1)} z^m$
of the $k$-th complex derivative of $E_\alpha$ (`\label{eq:ml_derivative}`,
`sections/results.tex:224`). -/
theorem hasSum_iteratedDeriv_complex_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) (k : ℕ) (z : ℂ) :
    HasSum
      (fun m : ℕ ↦
        ((Nat.descFactorial (m + k) k : ℂ) / Complex.Gamma (α * ((m + k : ℕ) : ℂ) + 1)) * z ^ m)
      (iteratedDeriv k (Complex.mittagLefflerOne α) z) := by
  rw [iteratedDeriv_complex_mittagLefflerOne hα k z]
  refine ((Complex.hasSum_prabhakar hα (α * (k : ℂ) + 1) ((k : ℂ) + 1) z).mul_left
    (k.factorial : ℂ)).congr_fun fun m ↦ ?_
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show α * (m : ℂ) + (α * (k : ℂ) + 1) = α * ((m + k : ℕ) : ℂ) + 1 by push_cast; ring]
  have h1 : (k.factorial : ℂ) *
      ((ascPochhammer ℂ m).eval ((k : ℂ) + 1) /
        ((m.factorial : ℂ) * Complex.Gamma (α * ((m + k : ℕ) : ℂ) + 1)) * z ^ m) =
      ((ascPochhammer ℂ m).eval ((k : ℂ) + 1) * (k.factorial : ℂ)) /
        (Complex.Gamma (α * ((m + k : ℕ) : ℂ) + 1) * (m.factorial : ℂ)) * z ^ m := by ring
  rw [h1, ascPochhammer_cast_mul_factorial, mul_div_mul_right _ _ hm_ne]

/-- Closed form $\frac{d^k}{dx^k} E_\alpha(x) = k! \, E_{\alpha, \alpha k + 1}^{k + 1}(x)$ in
terms of the real Prabhakar function (`sections/results.tex:224`). -/
theorem iteratedDeriv_real_mittagLefflerOne {α : ℝ} (hα : 0 < α) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (Real.mittagLefflerOne α) x =
      (k.factorial : ℝ) * Real.prabhakar α (α * (k : ℝ) + 1) ((k : ℝ) + 1) x := by
  induction k generalizing x with
  | zero => simp [Real.mittagLefflerOne_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (Real.mittagLefflerOne α) =
        fun w : ℝ ↦ (k.factorial : ℝ) * Real.prabhakar α (α * (k : ℝ) + 1) ((k : ℝ) + 1) w
      from funext ih, ((Real.hasDerivAt_prabhakar hα (α * (k : ℝ) + 1) ((k : ℝ) + 1) x).const_mul
      (k.factorial : ℝ)).deriv]
    push_cast [Nat.factorial_succ]
    rw [show α + (α * (k : ℝ) + 1) = α * ((k : ℝ) + 1) + 1 by ring]; ring

/-- Power-series expansion
$\frac{d^k}{dx^k} E_\alpha(x) = \sum_{m=0}^\infty \frac{(m + k)_k}{\Gamma(\alpha(m + k) + 1)} x^m$
of the $k$-th real derivative of $E_\alpha$ (`\label{eq:ml_derivative}`,
`sections/results.tex:224`). -/
theorem hasSum_iteratedDeriv_real_mittagLefflerOne {α : ℝ} (hα : 0 < α) (k : ℕ) (x : ℝ) :
    HasSum
      (fun m : ℕ ↦
        ((Nat.descFactorial (m + k) k : ℝ) / Real.Gamma (α * ((m + k : ℕ) : ℝ) + 1)) * x ^ m)
      (iteratedDeriv k (Real.mittagLefflerOne α) x) := by
  rw [iteratedDeriv_real_mittagLefflerOne hα k x]
  refine ((Real.hasSum_prabhakar hα (α * (k : ℝ) + 1) ((k : ℝ) + 1) x).mul_left
    (k.factorial : ℝ)).congr_fun fun m ↦ ?_
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show α * (m : ℝ) + (α * (k : ℝ) + 1) = α * ((m + k : ℕ) : ℝ) + 1 by push_cast; ring]
  have h1 : (k.factorial : ℝ) *
      ((ascPochhammer ℝ m).eval ((k : ℝ) + 1) /
        ((m.factorial : ℝ) * Real.Gamma (α * ((m + k : ℕ) : ℝ) + 1)) * x ^ m) =
      ((ascPochhammer ℝ m).eval ((k : ℝ) + 1) * (k.factorial : ℝ)) /
        (Real.Gamma (α * ((m + k : ℕ) : ℝ) + 1) * (m.factorial : ℝ)) * x ^ m := by ring
  rw [h1, ascPochhammer_cast_mul_factorial, mul_div_mul_right _ _ hm_ne]

end HigherOrderDerivatives

end Papers.arxiv_2303_15458
