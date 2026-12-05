module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.MBEVariational
public import Papers.arxiv_2310_00824.PeriodicScheme

/-!
# Molecular Beam Epitaxy TDSR Uniqueness, Fully Discrete Scheme, and Picard Solvability

This module formalizes the continuous Time-Dependent Spectral Renormalization (TDSR) uniqueness
analysis, linearly stabilized Fourier spectral TDSR-ETD discretization, energy dissipation and
coercivity bounds, mass conservation, Picard decoupling solvability, and 2D periodic numerical
configurations for the Molecular Beam Epitaxy (MBE) model from Section 3.1 and Example 4.2 of
Dianming Hou, Lili Ju, and Zhonghua Qiao, *Energy-Dissipative Spectral Renormalization Exponential
Integrator Method for Gradient Flow Problems* (`arXiv:2310.00824`,
`ETD-TDSR.tex`, lines 472--516 and 659--675).

## Main declarations

* **Callback-free continuous MBE TDSR uniqueness ($\theta \ne 0$)**:
  `IsContinuousMBETDSRSolution`, `isContinuousMBETDSRSolution_const_one`,
  `mbe_hasDerivAt_sq_factor_zero_of_tdsr`, `mbe_factor_eq_of_tdsr`,
  `mbe_tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz`, `mbeSlope_factor_eq_of_tdsr`,
  `mbeSlope_tdsr_unique_of_theta_ne_zero`, `mbeNoSlope_factor_eq_of_tdsr`,
  `mbeNoSlope_tdsr_unique_of_theta_ne_zero`, `mbe_tdsr_theta_zero_gauge`.
* **Stabilized MBE Fourier symbol and operator splitting**:
  `mbeSymbol`, `mbeSymbol_def`, `mbeSymbol_zero_mode`, `mbeSymbol_neg_k`, `mbeSymbol_nonpos`,
  `mbeStabilizedTerm`, `mbeStabilizedTerm_def`, `mbeStabilizedTerm_zero_s`,
  `mbe_periodicMean_stabilizedTerm`, `mbeStabilization_splitting`,
  `mbe_torusCosCoeff_linearPart`, `mbe_torusSinCoeff_linearPart`.
* **Fully discrete MBE TDSR-ETD scheme, dissipation, coercivity, and mass conservation**:
  `IsMBETDSRETDStep`, `isMBETDSRETDStep_def`, `isMBETDSRETDStep_iff`, `IsMBESlopeTDSRETDStep`,
  `IsMBENoSlopeTDSRETDStep`, `mbe_energy_le_of_isMBETDSRETDStep_zero`,
  `mbe_modifiedEnergy_le_of_isMBETDSRETDStep`, `mbeSlope_modifiedEnergy_le_of_step`,
  `mbeNoSlope_modifiedEnergy_le_of_step`, `mbe_modifiedEnergy_antitone_of_steps`,
  `mbe_factor_sq_le_of_dissipative_slope`, `mbe_factor_sq_le_of_dissipative_noSlope`,
  `mbe_periodicMean_eq_of_isMBETDSRETDStep`, `mbe_integral_eq_of_isMBETDSRETDStep`,
  `mbeSlope_periodicMean_eq_of_step`, `mbeSlope_integral_eq_of_step`,
  `mbeNoSlope_periodicMean_eq_of_step`, `mbeNoSlope_integral_eq_of_step`.
* **Algorithm 1 Picard decoupling and solvability**:
  `IsMBESlopePicardScalarStep`, `IsMBENoSlopePicardScalarStep`, `IsMBEPicardModeStep`,
  `IsMBESlopePicardStep`, `IsMBENoSlopePicardStep`, `isMBESlopePicardStep_self_iff_step`,
  `isMBENoSlopePicardStep_self_iff_step`, `exists_nonneg_mbeSlopePicardScalarRoot_of_theta_pos`,
  `exists_nonneg_mbeNoSlopePicardScalarRoot_of_theta_pos`,
  `existsUnique_mbePicardModeStep_of_ne_zero`.
* **2D periodic initial data and concrete non-vacuity / separation witnesses on `[0, 2π]²`**:
  `mbeInitMode`, `mbeInitMode_ne_zero`, `mbeExample42InitMode`, `mbeExample42InitMode_ne_zero`,
  `periodicMean_mbeExample42InitMode`, `exists_isMBETDSRETDStep_and_not_witness`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 3.1, `\label{prob12-1}` (lines 472--488):
    `IsContinuousMBETDSRSolution`, `isContinuousMBETDSRSolution_const_one`,
    `mbe_hasDerivAt_sq_factor_zero_of_tdsr`, `mbe_factor_eq_of_tdsr`,
    `mbe_tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz`,
    `mbeSlope_tdsr_unique_of_theta_ne_zero`, `mbeNoSlope_tdsr_unique_of_theta_ne_zero`,
    `mbeStabilizedTerm`, `mbeStabilization_splitting`.
  * Section 3.1, `\label{full-ds-mbe2}`
    (lines 489--516):
    `mbeSymbol`, `IsMBETDSRETDStep`, `IsMBESlopeTDSRETDStep`, `IsMBENoSlopeTDSRETDStep`,
    `mbe_energy_le_of_isMBETDSRETDStep_zero`, `mbe_modifiedEnergy_le_of_isMBETDSRETDStep`,
    `mbe_modifiedEnergy_antitone_of_steps`, `mbe_factor_sq_le_of_dissipative_slope`,
    `mbe_factor_sq_le_of_dissipative_noSlope`, `mbe_periodicMean_eq_of_isMBETDSRETDStep`,
    `mbe_integral_eq_of_isMBETDSRETDStep`.
  * Example 4.2, `\label{ex3}` (lines 659--675):
    `mbeExample42InitMode`, `mbeExample42InitMode_ne_zero`, `periodicMean_mbeExample42InitMode`,
    `exists_isMBETDSRETDStep_and_not_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_00824

open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Callback-Free Continuous MBE TDSR Factor Conservation and Uniqueness (`θ ≠ 0`) -/

/-- Continuous Molecular Beam Epitaxy Time-Dependent Spectral Renormalization (TDSR) coupled
PDE-ODE solution predicate (`\eqref{prob12-1}`, lines 474--481): a pair `(R, ψ)` solves the
continuous MBE TDSR system on `(0, T)` with initial data `(R₀, R₀⁻¹ • φ₀)` when `R 0 = R₀`,
`ψ 0 = R₀⁻¹ • φ₀`, `(R · • ψ ·)'(t) = -μ_M(R(t) • ψ(t))` in $L^2$, and
`d/dt (E_M[R(t) • ψ(t)] + θ R(t)²) = -‖μ_M(R(t) • ψ(t))‖²` on `(0, T)`. -/
def IsContinuousMBETDSRSolution (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (F_M : EuclideanSpace ℝ (Fin d) → ℝ)
    (mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ : ℝ) (φ₀ : PeriodicSobolev d L 4) (R₀ T : ℝ)
    (R : ℝ → ℝ) (ψ : ℝ → PeriodicSobolev d L 4) : Prop :=
  R 0 = R₀ ∧
    ψ 0 = R₀⁻¹ • φ₀ ∧
    (∀ t ∈ Set.Ioo 0 T, ∃ v : PeriodicSobolev d L 4,
      HasDerivAt (fun s ↦ R s • ψ s) v t ∧
        PeriodicSobolev.toL2 v = -mu (R t • ψ t)) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun s ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R s • ψ s)) +
          θ * (R s) ^ 2)
        (-‖mu (R t • ψ t)‖ ^ 2) t)

section ContinuousMBETDSR

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Definitional unfolding of `IsContinuousMBETDSRSolution`. -/
theorem isContinuousMBETDSRSolution_def {ε : ℝ}
    (F_M : EuclideanSpace ℝ (Fin d) → ℝ)
    (mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ : ℝ) (φ₀ : PeriodicSobolev d L 4) (R₀ T : ℝ)
    (R : ℝ → ℝ) (ψ : ℝ → PeriodicSobolev d L 4) :
    IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ R₀ T R ψ =
      (R 0 = R₀ ∧
        ψ 0 = R₀⁻¹ • φ₀ ∧
        (∀ t ∈ Set.Ioo 0 T, ∃ v : PeriodicSobolev d L 4,
          HasDerivAt (fun s ↦ R s • ψ s) v t ∧
            PeriodicSobolev.toL2 v = -mu (R t • ψ t)) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt
            (fun s ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R s • ψ s)) +
              θ * (R s) ^ 2)
            (-‖mu (R t • ψ t)‖ ^ 2) t)) := by rfl

@[simp, grind =]
theorem isContinuousMBETDSRSolution_iff {ε : ℝ}
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    {θ : ℝ} {φ₀ : PeriodicSobolev d L 4} {R₀ T : ℝ}
    {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4} :
    IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ R₀ T R ψ ↔
      R 0 = R₀ ∧
        ψ 0 = R₀⁻¹ • φ₀ ∧
        (∀ t ∈ Set.Ioo 0 T, ∃ v : PeriodicSobolev d L 4,
          HasDerivAt (fun s ↦ R s • ψ s) v t ∧
            PeriodicSobolev.toL2 v = -mu (R t • ψ t)) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt
            (fun s ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R s • ψ s)) +
              θ * (R s) ^ 2)
            (-‖mu (R t • ψ t)‖ ^ 2) t) := by rfl

/-- Canonical `(1, φ)` solution of `IsContinuousMBETDSRSolution` for every `θ : ℝ` along any
smooth MBE gradient-flow trajectory `φ : ℝ → PeriodicSobolev d L 4`. -/
theorem isContinuousMBETDSRSolution_const_one {ε θ T : ℝ}
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hFDeriv : ∀ u : PeriodicSobolev d L 4,
      HasFDerivAt (fun w : PeriodicSobolev d L 4 ↦
          mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) w))
        ((innerSL ℝ (mu u)).comp PeriodicSobolev.toL2) u)
    {φ₀ : PeriodicSobolev d L 4} {φ : ℝ → PeriodicSobolev d L 4}
    (hφ0 : φ 0 = φ₀)
    (hφ_deriv : ∀ t ∈ Set.Ioo 0 T, ∃ v : PeriodicSobolev d L 4,
      HasDerivAt φ v t ∧ PeriodicSobolev.toL2 v = -mu (φ t)) :
    IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ 1 T (fun _ ↦ 1) φ := by
  rw [isContinuousMBETDSRSolution_iff]
  refine ⟨rfl, by simp [hφ0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv, hflow⟩ := hφ_deriv t ht
    exact ⟨v, by simpa [one_smul] using hv, by simpa [one_smul] using hflow⟩
  · obtain ⟨v, hv, hflow⟩ := hφ_deriv t ht
    have hE := (hFDeriv (φ t)).comp_hasDerivAt t hv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hflow,
      inner_neg_right, real_inner_self_eq_norm_sq] at hE
    simpa [one_smul] using hE.add_const (θ * (1 : ℝ) ^ 2)

/-- **Callback-free `(R²)'(t) = 0` conservation for the continuous MBE TDSR system (`θ ≠ 0`)**:
whenever $E_M$ has Fréchet Riesz derivative $\mu_M$ on `PeriodicSobolev d L 4` and $\theta \ne 0$,
every solution `(R, ψ)` of `IsContinuousMBETDSRSolution` on `(0, T)` satisfies
`HasDerivAt (fun s ↦ (R s) ^ 2) 0 t` at every `t ∈ (0, T)`. -/
theorem mbe_hasDerivAt_sq_factor_zero_of_tdsr {ε θ T : ℝ} (hθ : θ ≠ 0)
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hFDeriv : ∀ u : PeriodicSobolev d L 4,
      HasFDerivAt (fun w : PeriodicSobolev d L 4 ↦
          mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) w))
        ((innerSL ℝ (mu u)).comp PeriodicSobolev.toL2) u)
    {φ₀ : PeriodicSobolev d L 4} {R₀ : ℝ} {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hsol : IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ (R s) ^ 2) 0 t := by
  rw [isContinuousMBETDSRSolution_iff] at hsol
  obtain ⟨-, -, hODE, hED_theta⟩ := hsol
  obtain ⟨v, hv, hv_eq⟩ := hODE t ht
  have hED_base : HasDerivAt
      (fun s ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R s • ψ s)))
      (-‖mu (R t • ψ t)‖ ^ 2) t := by
    have hcomp := (hFDeriv (R t • ψ t)).comp_hasDerivAt t hv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv_eq,
      inner_neg_right, real_inner_self_eq_norm_sq] using hcomp
  have hdiff := (hED_theta t ht).sub hED_base
  have hfun : ((fun s ↦ mbeFreeEnergy d L ε F_M
      (PeriodicSobolev.toLower (by omega) (R s • ψ s)) + θ * (R s) ^ 2) -
      fun r ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R r • ψ r))) =
      fun s ↦ θ * (R s) ^ 2 := by ext s; simp
  rw [hfun, sub_self] at hdiff
  have hscaled := hdiff.const_mul θ⁻¹
  have hfun2 : (fun s ↦ θ⁻¹ * (θ * (R s) ^ 2)) = fun s ↦ (R s) ^ 2 := by
    funext s; exact inv_mul_cancel_left₀ hθ ((R s) ^ 2)
  rwa [hfun2, mul_zero] at hscaled

/-- **Callback-free `R ≡ R₀` conservation for the continuous MBE TDSR system (`θ ≠ 0`)**:
whenever $E_M$ has Fréchet Riesz derivative $\mu_M$ on `PeriodicSobolev d L 4`, $\theta \ne 0$, and
$R$ is continuous on `[0, T]`, every solution `(R, ψ)` satisfies `R t = R₀` for all `t ∈ [0, T]`. -/
theorem mbe_factor_eq_of_tdsr {ε θ T : ℝ} (hθ : θ ≠ 0)
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hFDeriv : ∀ u : PeriodicSobolev d L 4,
      HasFDerivAt (fun w : PeriodicSobolev d L 4 ↦
          mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) w))
        ((innerSL ℝ (mu u)).comp PeriodicSobolev.toL2) u)
    {φ₀ : PeriodicSobolev d L 4} {R₀ : ℝ} {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ := by
  have hR0 : R 0 = R₀ := (isContinuousMBETDSRSolution_iff.1 hsol).1
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have hsq_cont : ContinuousOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) := hR_cont.pow 2
  have hsq_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ (R r) ^ 2) 0 s :=
    fun _ hs ↦ mbe_hasDerivAt_sq_factor_zero_of_tdsr hθ hFDeriv hsol hs
  have hant : AntitoneOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hsq_cont
      (fun s hs ↦ (hsq_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hsq_cont
      (fun s hs ↦ (hsq_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hsq_eq : ∀ s ∈ Set.Icc 0 T, (R s) ^ 2 = R₀ ^ 2 := fun s hs ↦ by
    have h1 := hant (Set.left_mem_Icc.2 h0T) hs hs.1
    have h2 := hmono (Set.left_mem_Icc.2 h0T) hs hs.1
    dsimp only at h1 h2; rw [hR0] at h1 h2; linarith
  rcases eq_or_ne R₀ 0 with rfl | hR₀_ne
  · exact sq_eq_zero_iff.1 (by simpa using hsq_eq t ht)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq_eq t ht) with hpos | hneg
    · exact hpos
    · exfalso
      have hcont_sub : ContinuousOn R (Set.Icc 0 t) := hR_cont.mono (Set.Icc_subset_Icc_right ht.2)
      rcases lt_trichotomy R₀ 0 with hlt | rfl | hgt
      · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hcont_sub
          (show (0 : ℝ) ∈ Set.Icc (R 0) (R t) by rw [hR0, hneg]; exact ⟨hlt.le, by linarith⟩)
        have hs_sq := hsq_eq s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hs0, zero_pow two_ne_zero] at hs_sq; exact hR₀_ne (sq_eq_zero_iff.1 hs_sq.symm)
      · exact hR₀_ne rfl
      · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hcont_sub
          (show (0 : ℝ) ∈ Set.Icc (R t) (R 0) by rw [hR0, hneg]; exact ⟨by linarith, hgt.le⟩)
        have hs_sq := hsq_eq s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hs0, zero_pow two_ne_zero] at hs_sq; exact hR₀_ne (sq_eq_zero_iff.1 hs_sq.symm)

/-- **Callback-free uniqueness for the continuous MBE TDSR coupled system (`θ ≠ 0`)**:
given a reference MBE gradient-flow trajectory $\varphi : [0, T] \to H^4_{\mathrm{per}}([0, L]^d)$
and a one-sided Lipschitz chemical potential $\mu_M$ on $H^4_{\mathrm{per}}([0, L]^d)$, any
solution `(R, ψ)` with `R 0 = 1` satisfies `(R²)' = 0` on `(0, T)`, `R t = 1` on `[0, T]`, and
`ψ t = φ t` on `[0, T]`. -/
theorem mbe_tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz {ε K θ T : ℝ} (hθ : θ ≠ 0)
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hFDeriv : ∀ u : PeriodicSobolev d L 4,
      HasFDerivAt (fun w : PeriodicSobolev d L 4 ↦
          mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) w))
        ((innerSL ℝ (mu u)).comp PeriodicSobolev.toL2) u)
    (hLip : ∀ u v : PeriodicSobolev d L 4,
      -K * ‖PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v‖ ^ 2 ≤
        ⟪mu u - mu v, PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v⟫_ℝ)
    {φ₀ : PeriodicSobolev d L 4} {φ : ℝ → PeriodicSobolev d L 4}
    (hφ0 : φ 0 = φ₀)
    (hφ_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (φ t)) (Set.Icc 0 T))
    (hφ_flow : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (φ s)) (-mu (φ t)) t)
    {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hw_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (R t • ψ t)) (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε F_M mu θ φ₀ 1 T R ψ) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ψ t = φ t) := by
  have hR_one : ∀ t ∈ Set.Icc 0 T, R t = 1 :=
    fun _ ht ↦ mbe_factor_eq_of_tdsr hθ hFDeriv hR_cont hsol ht
  refine ⟨fun _ ht ↦ mbe_hasDerivAt_sq_factor_zero_of_tdsr hθ hFDeriv hsol ht, hR_one,
    fun t ht ↦ ?_⟩
  have hsol' := isContinuousMBETDSRSolution_iff.1 hsol
  have h0T : 0 ≤ T := ht.1.trans ht.2
  let z : ℝ → Lp ℝ 2 (periodicBoxMeasure d L) :=
    fun s ↦ PeriodicSobolev.toL2 (R s • ψ s) - PeriodicSobolev.toL2 (φ s)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * K * s) * ((1 / 2 : ℝ) * ‖z s‖ ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.mul ((hw_cont.sub hφ_cont).norm.pow 2))
  have hg_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt g (Real.exp (-2 * K * s) *
        (-K * ‖z s‖ ^ 2 - ⟪mu (R s • ψ s) - mu (φ s), z s⟫_ℝ)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * K * r))
        (Real.exp (-2 * K * s) * (-2 * K)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-2 * K)).exp
    obtain ⟨v, hv, hv_eq⟩ := hsol'.2.2.1 s hs
    have hw_s : HasDerivAt (fun r ↦ PeriodicSobolev.toL2 (R r • ψ r)) (-mu (R s • ψ s)) s :=
      hv_eq ▸ PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivAt s hv
    have hz : HasDerivAt z (-(mu (R s • ψ s) - mu (φ s))) s :=
      (hw_s.sub (hφ_flow s hs)).congr_deriv (by abel)
    have hnorm := hasDerivAt_half_norm_sq hz
    rw [inner_neg_right, real_inner_comm] at hnorm
    exact (hexp.mul hnorm).congr_deriv (by ring)
  have hant : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
      (fun s hs ↦ (hg_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun s _ ↦ by
        have h1 : -K * ‖z s‖ ^ 2 - ⟪mu (R s • ψ s) - mu (φ s), z s⟫_ℝ ≤ 0 := by
          linarith [hLip (R s • ψ s) (φ s)]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1)
  have hg0 : g 0 = 0 := by
    have hz0 : z 0 = 0 := by
      dsimp only [z]
      rw [hsol'.1, one_smul, hsol'.2.1, inv_one, one_smul, hφ0, sub_self]
    simp [g, hz0]
  have hgt_le : g t ≤ 0 := hg0 ▸ hant (Set.left_mem_Icc.2 h0T) ht ht.1
  have hgt_ge : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hnorm0 : ‖z t‖ = 0 := by
    have hmul0 : (1 / 2 : ℝ) * ‖z t‖ ^ 2 = 0 :=
      (mul_eq_zero.1 (le_antisymm hgt_le hgt_ge)).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.1 (by linarith)
  have htoL2_eq : PeriodicSobolev.toL2 (ψ t) = PeriodicSobolev.toL2 (φ t) := by
    have hsub0 : z t = 0 := norm_eq_zero.1 hnorm0
    have hprod_eq : PeriodicSobolev.toL2 (R t • ψ t) = PeriodicSobolev.toL2 (φ t) :=
      sub_eq_zero.1 hsub0
    rwa [hR_one t ht, one_smul] at hprod_eq
  exact PeriodicSobolev.toL2_injective htoL2_eq

/-- Concrete parameter-free `R ≡ R₀` conservation for the continuous slope-selection MBE TDSR
system (`d ≤ 3`, `θ ≠ 0`). -/
theorem mbeSlope_factor_eq_of_tdsr (hd : d ≤ 3) {ε θ T : ℝ} (hθ : θ ≠ 0)
    {φ₀ : PeriodicSobolev d L 4} {R₀ : ℝ} {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε mbeSlopePotential
      (mbeSlopeChemPotL2 (d := d) (L := L) hd ε) θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ :=
  mbe_factor_eq_of_tdsr hθ (hasFDerivAt_mbeSlopeFreeEnergy hd ε) hR_cont hsol ht

/-- Concrete parameter-free uniqueness for the continuous slope-selection MBE TDSR coupled system
(`d ≤ 3`, `ε ≠ 0`, `θ ≠ 0`). -/
theorem mbeSlope_tdsr_unique_of_theta_ne_zero (hd : d ≤ 3) {ε θ T : ℝ} (hε : ε ≠ 0) (hθ : θ ≠ 0)
    {φ₀ : PeriodicSobolev d L 4} {φ : ℝ → PeriodicSobolev d L 4}
    (hφ0 : φ 0 = φ₀)
    (hφ_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (φ t)) (Set.Icc 0 T))
    (hφ_flow : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (φ s))
        (-mbeSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)) t)
    {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hw_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (R t • ψ t)) (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε mbeSlopePotential
      (mbeSlopeChemPotL2 (d := d) (L := L) hd ε) θ φ₀ 1 T R ψ) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ψ t = φ t) :=
  mbe_tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz hθ
    (hasFDerivAt_mbeSlopeFreeEnergy hd ε) (mbeSlopeChemPotL2_oneSidedLipschitz hd hε)
    hφ0 hφ_cont hφ_flow hR_cont hw_cont hsol

/-- Concrete parameter-free `R ≡ R₀` conservation for the continuous without-slope-selection MBE
TDSR system (`d ≤ 3`, `θ ≠ 0`). -/
theorem mbeNoSlope_factor_eq_of_tdsr (hd : d ≤ 3) {ε θ T : ℝ} (hθ : θ ≠ 0)
    {φ₀ : PeriodicSobolev d L 4} {R₀ : ℝ} {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε mbeNoSlopePotential
      (mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε) θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ :=
  mbe_factor_eq_of_tdsr hθ (hasFDerivAt_mbeNoSlopeFreeEnergy hd ε) hR_cont hsol ht

/-- Concrete parameter-free uniqueness for the continuous without-slope-selection MBE TDSR coupled
system (`d ≤ 3`, `ε ≠ 0`, `θ ≠ 0`). -/
theorem mbeNoSlope_tdsr_unique_of_theta_ne_zero (hd : d ≤ 3) {ε θ T : ℝ} (hε : ε ≠ 0)
    (hθ : θ ≠ 0) {φ₀ : PeriodicSobolev d L 4} {φ : ℝ → PeriodicSobolev d L 4}
    (hφ0 : φ 0 = φ₀)
    (hφ_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (φ t)) (Set.Icc 0 T))
    (hφ_flow : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (φ s))
        (-mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)) t)
    {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hw_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toL2 (R t • ψ t)) (Set.Icc 0 T))
    (hsol : IsContinuousMBETDSRSolution d L ε mbeNoSlopePotential
      (mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε) θ φ₀ 1 T R ψ) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ψ t = φ t) :=
  mbe_tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz hθ
    (hasFDerivAt_mbeNoSlopeFreeEnergy hd ε) (mbeNoSlopeChemPotL2_oneSidedLipschitz hd hε)
    hφ0 hφ_cont hφ_flow hR_cont hw_cont hsol

/-- **Unenforced (`θ = 0`) continuous MBE TDSR scalar gauge freedom**: when `θ = 0`, any
nowhere-vanishing scalar profile `R : ℝ → ℝ` with `R 0 = 1` rescales a slope-selection MBE
trajectory `φ` into a continuous TDSR solution `(R, t ↦ (R t)⁻¹ • φ t)`. -/
theorem mbe_tdsr_theta_zero_gauge (hd : d ≤ 3) {ε T : ℝ}
    {φ₀ : PeriodicSobolev d L 4} {φ : ℝ → PeriodicSobolev d L 4}
    (hφ0 : φ 0 = φ₀)
    (hφ_deriv : ∀ t ∈ Set.Ioo 0 T,
      ∃ v : PeriodicSobolev d L 4,
        HasDerivAt φ v t ∧
          PeriodicSobolev.toL2 v = -mbeSlopeChemPotL2 (d := d) (L := L) hd ε (φ t))
    {R : ℝ → ℝ} (hR0 : R 0 = 1) (hR_ne : ∀ t, R t ≠ 0) :
    IsContinuousMBETDSRSolution d L ε mbeSlopePotential
      (mbeSlopeChemPotL2 (d := d) (L := L) hd ε) 0 φ₀ 1 T R (fun t ↦ (R t)⁻¹ • φ t) := by
  have hprod_sob : ∀ s, R s • ((R s)⁻¹ • φ s) = φ s :=
    fun s ↦ by rw [smul_smul, mul_inv_cancel₀ (hR_ne s), one_smul]
  rw [isContinuousMBETDSRSolution_iff]
  refine ⟨hR0, by simp [hR0, hφ0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv, hflow⟩ := hφ_deriv t ht
    exact ⟨v, by simpa only [hprod_sob] using hv, by simpa only [hprod_sob] using hflow⟩
  · obtain ⟨v, hv, hflow⟩ := hφ_deriv t ht
    have hfun : (fun s ↦ mbeFreeEnergy d L ε mbeSlopePotential
        (PeriodicSobolev.toLower (by omega) (R s • ((R s)⁻¹ • φ s))) + 0 * (R s) ^ 2) =
        fun s ↦ mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) (φ s)) :=
      funext fun s ↦ by simp [hprod_sob s]
    rw [hfun, hprod_sob t]
    exact mbe_hasDerivAt_slopeFreeEnergy_of_flow hd hv hflow

end ContinuousMBETDSR

/-! ### 2. Stabilized MBE Fourier Symbol and Operator Splitting -/

/-- Linearly stabilized MBE Fourier symbol
$(\mathcal{L}_M)_k = -\varepsilon^2 |2\pi k / L|^4 - s |2\pi k / L|^2$. -/
def mbeSymbol {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) : ℝ :=
  -ε ^ 2 * (periodicFreqSq L k) ^ 2 - s * periodicFreqSq L k

/-- Definitional unfolding of `mbeSymbol`. -/
theorem mbeSymbol_def {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    mbeSymbol L ε s k = -ε ^ 2 * (periodicFreqSq L k) ^ 2 - s * periodicFreqSq L k := by rfl

@[simp]
theorem mbeSymbol_zero_mode {d : ℕ} (L ε s : ℝ) :
    mbeSymbol L ε s (0 : Fin d → ℤ) = 0 := by simp [mbeSymbol_def]

@[simp]
theorem mbeSymbol_neg_k {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    mbeSymbol L ε s (-k) = mbeSymbol L ε s k := by simp [mbeSymbol_def]

/-- Nonpositivity $(\mathcal{L}_M)_k \le 0$ for all wavevectors `k` whenever `0 ≤ s`. -/
theorem mbeSymbol_nonpos {d : ℕ} (L ε : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    mbeSymbol L ε s k ≤ 0 := by
  rw [mbeSymbol_def]
  linarith [show 0 ≤ ε ^ 2 * (periodicFreqSq L k) ^ 2 by positivity,
    mul_nonneg hs (periodicFreqSq_nonneg L k)]

/-- Linearly stabilized MBE nonlinear term $\mathcal{N}_M(\phi) = f_M + s \Delta\phi$. -/
def mbeStabilizedTerm (d : ℕ) (L s : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (fM : Lp ℝ 2 (periodicBoxMeasure d L)) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  fM + s • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)

section StabilizedSplitting

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Definitional unfolding of `mbeStabilizedTerm`. -/
theorem mbeStabilizedTerm_def (s : ℝ) (φ : PeriodicSobolev d L 2)
    (fM : Lp ℝ 2 (periodicBoxMeasure d L)) :
    mbeStabilizedTerm d L s φ fM =
      fM + s • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ) := by rfl

@[simp, grind =]
theorem mbeStabilizedTerm_zero_s (φ : PeriodicSobolev d L 2)
    (fM : Lp ℝ 2 (periodicBoxMeasure d L)) : mbeStabilizedTerm d L 0 φ fM = fM := by
  simp [mbeStabilizedTerm_def]

/-- Whenever `periodicMean fM = 0`, `mbeStabilizedTerm d L s φ fM` has zero spatial mean. -/
theorem mbe_periodicMean_stabilizedTerm {s : ℝ} (φ : PeriodicSobolev d L 2)
    {fM : Lp ℝ 2 (periodicBoxMeasure d L)} (hfM : periodicMean fM = 0) :
    periodicMean (mbeStabilizedTerm d L s φ fM) = 0 := by
  rw [mbeStabilizedTerm_def, periodicMean_def, torusCosCoeff_add_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.toL2_apply, ← periodicMean_def, hfM,
    ← periodicMean_def, periodicMean_val_periodicLaplacianL, mul_zero, add_zero]

/-- MBE linear stabilization splitting:
$(-\varepsilon^2 \Delta^2 \phi + s \Delta \phi) - \mathcal{N}_M(\phi) = -\mu_M(\phi)$. -/
theorem mbeStabilization_splitting (ε s : ℝ) (φ : PeriodicSobolev d L 4)
    (fM : Lp ℝ 2 (periodicBoxMeasure d L)) :
    (-(ε ^ 2) • PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 φ) +
        s • PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ))) -
      mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) φ) fM =
      -mbeChemicalPotentialL2 d L ε φ fM := by
  rw [mbeStabilizedTerm_def, mbeChemicalPotentialL2_def, neg_smul]; abel

/-- Cosine Fourier mode bridge for $-\varepsilon^2 \Delta^2 \phi + s \Delta \phi$. -/
theorem mbe_torusCosCoeff_linearPart (ε s : ℝ) (φ : PeriodicSobolev d L 4) (k : Fin d → ℤ) :
    torusCosCoeff (-(ε ^ 2) • PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 φ) +
        s • PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ))) k =
      mbeSymbol L ε s k * torusCosCoeff φ.val k := by
  rw [torusCosCoeff_add_periodic hL.out, neg_smul, torusCosCoeff_neg_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out, torusCosCoeff_smul_periodic hL.out,
    PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicBiharmonicL,
    torusCosCoeff_periodicLaplacianL, PeriodicSobolev.val_toLower, mbeSymbol_def]; ring

/-- Sine Fourier mode bridge for $-\varepsilon^2 \Delta^2 \phi + s \Delta \phi$. -/
theorem mbe_torusSinCoeff_linearPart (ε s : ℝ) (φ : PeriodicSobolev d L 4) (k : Fin d → ℤ) :
    torusSinCoeff (-(ε ^ 2) • PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 φ) +
        s • PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ))) k =
      mbeSymbol L ε s k * torusSinCoeff φ.val k := by
  rw [torusSinCoeff_add_periodic hL.out, neg_smul, torusSinCoeff_neg_periodic hL.out,
    torusSinCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out,
    PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusSinCoeff_periodicBiharmonicL,
    torusSinCoeff_periodicLaplacianL, PeriodicSobolev.val_toLower, mbeSymbol_def]; ring

end StabilizedSplitting

/-! ### 3. Fully Discrete MBE TDSR-ETD Scheme, Dissipation, Coercivity, and Mass Conservation -/

/-- Fully discrete $(r + 1)$-th order Fourier spectral MBE TDSR-ETD step predicate. -/
def IsMBETDSRETDStep (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s : ℝ) (F_M : EuclideanSpace ℝ (Fin d) → ℝ)
    (fMOp : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 4) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 4) : Prop :=
  IsPeriodicTDSRETDStep d L 4 N (mbeSymbol L ε s)
    (fun φ ↦ mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) φ) (fMOp φ))
    (fun φ ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) φ))
    (fun φ ↦ ‖mbeChemicalPotentialL2 d L ε φ (fMOp φ)‖ ^ 2)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Concrete parameter-free Fourier spectral MBE TDSR-ETD step predicate with slope selection
($d \le 3$). -/
def IsMBESlopeTDSRETDStep {d : ℕ} (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 4) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 4) : Prop :=
  IsMBETDSRETDStep d L N ε s mbeSlopePotential (mbeSlopeVarDerivL2 hd)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Concrete parameter-free Fourier spectral MBE TDSR-ETD step predicate without slope selection
($d \le 3$). -/
def IsMBENoSlopeTDSRETDStep {d : ℕ} (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 4) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 4) : Prop :=
  IsMBETDSRETDStep d L N ε s mbeNoSlopePotential (mbeNoSlopeVarDerivL2 hd)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

section StepLaws

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {N r : ℕ} {ε s : ℝ}
  {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
  {fMOp : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
  {θ tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ} {R_prev R_next : ℝ}
  {ψ_prev ψ_next : PeriodicSobolev d L 4} {R_past : Fin r → ℝ}
  {ψ_past : Fin r → PeriodicSobolev d L 4}

/-- Definitional unfolding of `IsMBETDSRETDStep`. -/
theorem isMBETDSRETDStep_def :
    IsMBETDSRETDStep d L N ε s F_M fMOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past =
      IsPeriodicTDSRETDStep d L 4 N (mbeSymbol L ε s)
        (fun φ ↦ mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) φ) (fMOp φ))
        (fun φ ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) φ))
        (fun φ ↦ ‖mbeChemicalPotentialL2 d L ε φ (fMOp φ)‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

@[simp, grind =]
theorem isMBETDSRETDStep_iff :
    IsMBETDSRETDStep d L N ε s F_M fMOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past ↔
      IsPeriodicTDSRETDStep d L 4 N (mbeSymbol L ε s)
        (fun φ ↦ mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) φ) (fMOp φ))
        (fun φ ↦ mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) φ))
        (fun φ ↦ ‖mbeChemicalPotentialL2 d L ε φ (fMOp φ)‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

/-- Unenforced ($\theta = 0$) discrete MBE energy dissipation law. -/
theorem mbe_energy_le_of_isMBETDSRETDStep_zero
    (hstep : IsMBETDSRETDStep d L N ε s F_M fMOp 0 tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R_next • ψ_next)) ≤
      mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) :=
  energy_le_of_isPeriodicTDSRETDStep_zero hstep

/-- Modified discrete MBE energy dissipation law for every $\theta \in \mathbb{R}$. -/
theorem mbe_modifiedEnergy_le_of_isMBETDSRETDStep
    (hstep : IsMBETDSRETDStep d L N ε s F_M fMOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R_next • ψ_next)) +
        θ * (R_next ^ 2 - 1) ≤
      mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) +
        θ * (R_prev ^ 2 - 1) := by
  simpa only [modifiedTDSREnergy_def] using modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep hstep

/-- Modified discrete energy dissipation law for `IsMBESlopeTDSRETDStep`. -/
theorem mbeSlope_modifiedEnergy_le_of_step {hd : d ≤ 3}
    (hstep : IsMBESlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) (R_next • ψ_next)) +
        θ * (R_next ^ 2 - 1) ≤
      mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) +
        θ * (R_prev ^ 2 - 1) :=
  mbe_modifiedEnergy_le_of_isMBETDSRETDStep hstep

/-- Modified discrete energy dissipation law for `IsMBENoSlopeTDSRETDStep`. -/
theorem mbeNoSlope_modifiedEnergy_le_of_step {hd : d ≤ 3}
    (hstep : IsMBENoSlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    mbeFreeEnergy d L ε mbeNoSlopePotential
        (PeriodicSobolev.toLower (by omega) (R_next • ψ_next)) + θ * (R_next ^ 2 - 1) ≤
      mbeFreeEnergy d L ε mbeNoSlopePotential
        (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) + θ * (R_prev ^ 2 - 1) :=
  mbe_modifiedEnergy_le_of_isMBETDSRETDStep hstep

/-- Exact discrete spatial-mean conservation for `IsMBETDSRETDStep`. -/
theorem mbe_periodicMean_eq_of_isMBETDSRETDStep (hfM : ∀ φ, periodicMean (fMOp φ) = 0)
    (hstep : IsMBETDSRETDStep d L N ε s F_M fMOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    periodicMean (PeriodicSobolev.toL2 (R_next • ψ_next)) =
      periodicMean (PeriodicSobolev.toL2 (R_prev • ψ_prev)) := by
  rw [isMBETDSRETDStep_iff, isPeriodicTDSRETDStep_iff] at hstep
  have hcos0 := (hstep.2.1 0 (zero_mem_fourierBoxModes d N)).1
  let uHist : Fin (r + 1) → PeriodicSobolev d L 4 := fun j ↦
    ((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
      ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)
  have hquad0 : etdModeQuad tₙ (tₙ + τ₁) (mbeSymbol L ε s (0 : Fin d → ℤ)) nodes (fun j ↦
      torusCosCoeff (mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) (uHist j))
        (fMOp (uHist j))) 0) = 0 := by
    rw [show (fun j : Fin (r + 1) ↦ torusCosCoeff (mbeStabilizedTerm d L s
        (PeriodicSobolev.toLower (by omega) (uHist j)) (fMOp (uHist j))) 0) = fun _ ↦ 0 from
      funext fun _ ↦ by rw [← periodicMean_def]; exact mbe_periodicMean_stabilizedTerm _ (hfM _),
      etdModeQuad_def]; simp
  rw [hquad0, mbeSymbol_zero_mode, mul_zero, Real.exp_zero, one_mul, sub_zero] at hcos0
  rw [periodicMean_def, periodicMean_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
    PeriodicSobolev.val_smul, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out, hcos0]

/-- Exact discrete total mass conservation for `IsMBETDSRETDStep`. -/
theorem mbe_integral_eq_of_isMBETDSRETDStep (hfM : ∀ φ, periodicMean (fMOp φ) = 0)
    (hstep : IsMBETDSRETDStep d L N ε s F_M fMOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) := by
  have hm := mbe_periodicMean_eq_of_isMBETDSRETDStep hfM hstep
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
    periodicMean_eq_inv_mul_integral hL.out, periodicMean_eq_inv_mul_integral hL.out] at hm
  exact mul_left_cancel₀ (inv_ne_zero (pow_pos hL.out d).ne') hm

/-- Unconditional discrete spatial-mean conservation for `IsMBESlopeTDSRETDStep`. -/
theorem mbeSlope_periodicMean_eq_of_step {hd : d ≤ 3}
    (hstep : IsMBESlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    periodicMean (PeriodicSobolev.toL2 (R_next • ψ_next)) =
      periodicMean (PeriodicSobolev.toL2 (R_prev • ψ_prev)) :=
  mbe_periodicMean_eq_of_isMBETDSRETDStep (periodicMean_mbeSlopeVarDerivL2 hd) hstep

/-- Unconditional discrete total mass conservation for `IsMBESlopeTDSRETDStep`. -/
theorem mbeSlope_integral_eq_of_step {hd : d ≤ 3}
    (hstep : IsMBESlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) :=
  mbe_integral_eq_of_isMBETDSRETDStep (periodicMean_mbeSlopeVarDerivL2 hd) hstep

/-- Unconditional discrete spatial-mean conservation for `IsMBENoSlopeTDSRETDStep`. -/
theorem mbeNoSlope_periodicMean_eq_of_step {hd : d ≤ 3}
    (hstep : IsMBENoSlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    periodicMean (PeriodicSobolev.toL2 (R_next • ψ_next)) =
      periodicMean (PeriodicSobolev.toL2 (R_prev • ψ_prev)) :=
  mbe_periodicMean_eq_of_isMBETDSRETDStep (periodicMean_mbeNoSlopeVarDerivL2 hd) hstep

/-- Unconditional discrete total mass conservation for `IsMBENoSlopeTDSRETDStep`. -/
theorem mbeNoSlope_integral_eq_of_step {hd : d ≤ 3}
    (hstep : IsMBENoSlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) :=
  mbe_integral_eq_of_isMBETDSRETDStep (periodicMean_mbeNoSlopeVarDerivL2 hd) hstep

end StepLaws

/-- Multi-step antitonicity of the modified MBE discrete energy. -/
theorem mbe_modifiedEnergy_antitone_of_steps {d : ℕ} {L ε θ : ℝ} [Fact (0 < L)]
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℕ → ℝ} {φ : ℕ → PeriodicSobolev d L 2}
    (hdiss : ∀ n,
      modifiedTDSREnergy (mbeFreeEnergy d L ε F_M) θ (R (n + 1)) (φ (n + 1)) ≤
        modifiedTDSREnergy (mbeFreeEnergy d L ε F_M) θ (R n) (φ n)) :
    Antitone (fun n ↦ modifiedTDSREnergy (mbeFreeEnergy d L ε F_M) θ (R n) (φ n)) :=
  modifiedTDSREnergy_antitone_of_step hdiss

/-- Uniform coercivity bound on $(R^n)^2$ for the MBE model with slope selection ($d \le 3$). -/
theorem mbe_factor_sq_le_of_dissipative_slope {d : ℕ} (hd : d ≤ 3) {L ε θ : ℝ} [Fact (0 < L)]
    (hθ : 0 < θ) {R : ℕ → ℝ} {φ : ℕ → PeriodicSobolev d L 2}
    (hdiss : ∀ n,
      modifiedTDSREnergy (mbeFreeEnergy d L ε mbeSlopePotential) θ (R (n + 1)) (φ (n + 1)) ≤
        modifiedTDSREnergy (mbeFreeEnergy d L ε mbeSlopePotential) θ (R n) (φ n)) (n : ℕ) :
    (R n) ^ 2 ≤
      1 + modifiedTDSREnergy (mbeFreeEnergy d L ε mbeSlopePotential) θ (R 0) (φ 0) / θ := by
  simpa only [sub_zero] using
    factor_sq_le_of_dissipative hθ (mbeFreeEnergy_slope_nonneg hd ε) hdiss n

/-- Uniform coercivity bound on $(R^n)^2$ for the MBE model without slope selection. -/
theorem mbe_factor_sq_le_of_dissipative_noSlope {d : ℕ} {L ε θ : ℝ} [Fact (0 < L)]
    (hε : ε ≠ 0) (hθ : 0 < θ) {R : ℕ → ℝ} {φ : ℕ → PeriodicSobolev d L 2}
    (hdiss : ∀ n,
      modifiedTDSREnergy (mbeFreeEnergy d L ε mbeNoSlopePotential) θ (R (n + 1)) (φ (n + 1)) ≤
        modifiedTDSREnergy (mbeFreeEnergy d L ε mbeNoSlopePotential) θ (R n) (φ n)) (n : ℕ) :
    (R n) ^ 2 ≤ 1 + (modifiedTDSREnergy (mbeFreeEnergy d L ε mbeNoSlopePotential) θ (R 0) (φ 0) -
      (L ^ d / 2) * Real.log (min 1 (ε ^ 2 * (2 * Real.pi / L) ^ 2))) / θ :=
  factor_sq_le_of_dissipative hθ (mbeFreeEnergy_noSlope_lower_bound hε) hdiss n

/-! ### 4. Algorithm 1 Picard Decoupling and Solvability for the MBE Model -/

section MBEPicard

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Algorithm 1 Step (i) scalar equation for the slope-selection MBE scheme ($d \le 3$). -/
def IsMBESlopePicardScalarStep (hd : d ≤ 3) {r : ℕ} (ε θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) : Prop :=
  IsPicardScalarStep
    (fun φ : PeriodicSobolev d L 4 ↦
      mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) φ))
    (fun φ : PeriodicSobolev d L 4 ↦ ‖mbeSlopeChemPotL2 (d := d) (L := L) hd ε φ‖ ^ 2)
    θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1

/-- Algorithm 1 Step (i) scalar equation for the without-slope-selection MBE scheme ($d \le 3$). -/
def IsMBENoSlopePicardScalarStep (hd : d ≤ 3) {r : ℕ} (ε θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) : Prop :=
  IsPicardScalarStep
    (fun φ : PeriodicSobolev d L 4 ↦
      mbeFreeEnergy d L ε mbeNoSlopePotential (PeriodicSobolev.toLower (by omega) φ))
    (fun φ : PeriodicSobolev d L 4 ↦ ‖mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε φ‖ ^ 2)
    θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1

/-- Algorithm 1 Step (ii) decoupled Fourier-mode update for the MBE scheme. -/
def IsMBEPicardModeStep (N : ℕ) {r : ℕ} (ε s : ℝ)
    (fMOp : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L))
    (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L 4) : Prop :=
  IsPicardModeStep d L 4 N (mbeSymbol L ε s)
    (fun φ ↦ mbeStabilizedTerm d L s (PeriodicSobolev.toLower (by omega) φ) (fMOp φ))
    tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1

/-- Combined Algorithm 1 Picard iteration step for the slope-selection MBE scheme ($d \le 3$). -/
def IsMBESlopePicardStep (hd : d ≤ 3) (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L 4) : Prop :=
  IsMBESlopePicardScalarStep hd ε θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ∧
    IsMBEPicardModeStep N ε s (mbeSlopeVarDerivL2 hd) tₙ τ₁ nodes R_prev ψ_prev
      R_past ψ_past ψ_m R_m1 ψ_m1

/-- Combined Algorithm 1 Picard iteration step for the without-slope-selection MBE scheme
($d \le 3$). -/
def IsMBENoSlopePicardStep (hd : d ≤ 3) (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L 4) : Prop :=
  IsMBENoSlopePicardScalarStep hd ε θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ∧
    IsMBEPicardModeStep N ε s (mbeNoSlopeVarDerivL2 hd) tₙ τ₁ nodes R_prev ψ_prev
      R_past ψ_past ψ_m R_m1 ψ_m1

/-- Fixed-point characterization of `IsMBESlopePicardStep` as `IsMBESlopeTDSRETDStep`. -/
theorem isMBESlopePicardStep_self_iff_step (hd : d ≤ 3) (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_star : ℝ) (ψ_star : PeriodicSobolev d L 4) :
    IsMBESlopePicardStep hd N ε s θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        R_star ψ_star R_star ψ_star ↔
      IsMBESlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_star ψ_prev ψ_star R_past ψ_past := by
  dsimp only [IsMBESlopePicardStep, IsMBESlopePicardScalarStep, IsMBEPicardModeStep,
    IsMBESlopeTDSRETDStep]
  rw [isMBETDSRETDStep_iff, isPicardScalarStep_iff, isPicardModeStep_iff, isPeriodicTDSRETDStep_iff]
  simp_rw [mbeSlopeChemPotL2_def]
  exact ⟨fun ⟨hsc, hproj, hmodes⟩ ↦ ⟨hproj, hmodes, by linarith⟩,
    fun ⟨hproj, hmodes, hbal⟩ ↦ ⟨by linarith, hproj, hmodes⟩⟩

/-- Fixed-point characterization of `IsMBENoSlopePicardStep` as `IsMBENoSlopeTDSRETDStep`. -/
theorem isMBENoSlopePicardStep_self_iff_step (hd : d ≤ 3) (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_star : ℝ) (ψ_star : PeriodicSobolev d L 4) :
    IsMBENoSlopePicardStep hd N ε s θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        R_star ψ_star R_star ψ_star ↔
      IsMBENoSlopeTDSRETDStep hd L N ε s θ tₙ τ₁ nodes R_prev R_star ψ_prev ψ_star
        R_past ψ_past := by
  dsimp only [IsMBENoSlopePicardStep, IsMBENoSlopePicardScalarStep, IsMBEPicardModeStep,
    IsMBENoSlopeTDSRETDStep]
  rw [isMBETDSRETDStep_iff, isPicardScalarStep_iff, isPicardModeStep_iff, isPeriodicTDSRETDStep_iff]
  simp_rw [mbeNoSlopeChemPotL2_def]
  exact ⟨fun ⟨hsc, hproj, hmodes⟩ ↦ ⟨hproj, hmodes, by linarith⟩,
    fun ⟨hproj, hmodes, hbal⟩ ↦ ⟨by linarith, hproj, hmodes⟩⟩

/-- **Existence of a nonnegative scalar root in MBE slope-selection Picard Step (i) (`θ > 0`)**. -/
theorem exists_nonneg_mbeSlopePicardScalarRoot_of_theta_pos (hd : d ≤ 3) {r : ℕ} {ε θ tₙ τ₁ : ℝ}
    (hθ : 0 < θ) {nodes : Fin (r + 1) → ℝ} {R_prev : ℝ} {ψ_prev : PeriodicSobolev d L 4}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    {R_m : ℝ} {ψ_m : PeriodicSobolev d L 4}
    (h0 : mbeFreeEnergy d L ε mbeSlopePotential 0 ≤
      mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) +
        θ * R_prev ^ 2 -
        max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦
          ‖mbeSlopeChemPotL2 (d := d) (L := L) hd ε
            (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → PeriodicSobolev d L 4) j))‖ ^ 2)) 0) :
    ∃ R_m1 ≥ 0, IsMBESlopePicardScalarStep hd ε θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
      R_m ψ_m R_m1 := by
  have hcont : ContinuousOn
      (fun R : ℝ ↦ mbeFreeEnergy d L ε mbeSlopePotential
        (PeriodicSobolev.toLower (by omega) (R • ψ_m))) (Set.Ici 0) :=
    ((continuous_iff_continuousAt.2 fun R ↦
      ((hasFDerivAt_mbeSlopeFreeEnergy hd ε (R • ψ_m)).comp_hasDerivAt R
        ((hasDerivAt_id R).smul_const ψ_m)).continuousAt)).continuousOn
  exact exists_nonneg_picardScalarRoot_of_theta_pos (c_min := 0) hθ hcont
    (fun R _ ↦ mbeFreeEnergy_slope_nonneg hd ε _) (by simpa using h0)

/-- **Existence of a nonnegative scalar root in MBE without-slope-selection Picard Step (i)
(`ε ≠ 0`, `θ > 0`)**. -/
theorem exists_nonneg_mbeNoSlopePicardScalarRoot_of_theta_pos (hd : d ≤ 3) {r : ℕ} {ε θ tₙ τ₁ : ℝ}
    (hε : ε ≠ 0) (hθ : 0 < θ) {nodes : Fin (r + 1) → ℝ} {R_prev : ℝ}
    {ψ_prev : PeriodicSobolev d L 4} {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    {R_m : ℝ} {ψ_m : PeriodicSobolev d L 4}
    (h0 : mbeFreeEnergy d L ε mbeNoSlopePotential 0 ≤
      mbeFreeEnergy d L ε mbeNoSlopePotential
          (PeriodicSobolev.toLower (by omega) (R_prev • ψ_prev)) + θ * R_prev ^ 2 -
        max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦
          ‖mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε
            (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → PeriodicSobolev d L 4) j))‖ ^ 2)) 0) :
    ∃ R_m1 ≥ 0, IsMBENoSlopePicardScalarStep hd ε θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
      R_m ψ_m R_m1 := by
  have hcont : ContinuousOn
      (fun R : ℝ ↦ mbeFreeEnergy d L ε mbeNoSlopePotential
        (PeriodicSobolev.toLower (by omega) (R • ψ_m))) (Set.Ici 0) :=
    ((continuous_iff_continuousAt.2 fun R ↦
      ((hasFDerivAt_mbeNoSlopeFreeEnergy hd ε (R • ψ_m)).comp_hasDerivAt R
        ((hasDerivAt_id R).smul_const ψ_m)).continuousAt)).continuousOn
  exact exists_nonneg_picardScalarRoot_of_theta_pos hθ hcont
    (fun R _ ↦ mbeFreeEnergy_noSlope_lower_bound hε _) (by simpa using h0)

/-- **Unique linear solvability of MBE Picard Step (ii) whenever $R_{m+1} \ne 0$**. -/
theorem existsUnique_mbePicardModeStep_of_ne_zero (N : ℕ) {r : ℕ} (ε s : ℝ)
    (fMOp : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L))
    (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (ψ_m : PeriodicSobolev d L 4) {R_m1 : ℝ} (hR : R_m1 ≠ 0) :
    ∃! ψ_m1 : PeriodicSobolev d L 4,
      IsMBEPicardModeStep N ε s fMOp tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        ψ_m R_m1 ψ_m1 := by
  dsimp only [IsMBEPicardModeStep]
  exact existsUnique_picardModeStep_of_ne_zero d L 4 N
    (fun k _ ↦ mbeSymbol_neg_k L ε s k) _ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m hR

end MBEPicard

/-! ### 5. 2D Periodic Initial Data and Non-Vacuity / Separation Witnesses on `[0, 2π]²` -/

/-- Nonzero smooth first-mode cosine datum in `PeriodicSobolev 2 (2 * Real.pi) 4` on `[0, 2π]²`. -/
def mbeInitMode : PeriodicSobolev 2 (2 * Real.pi) 4 :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = allenCahnWavevec ∨ k = -allenCahnWavevec then (1 : ℝ) else 0) (fun _ ↦ 0)
    (fun k ↦ by
      by_cases h1 : k = allenCahnWavevec
      · subst h1; simp
      · by_cases h2 : k = -allenCahnWavevec
        · subst h2; simp
        · simp [h1, h2, show -k ≠ allenCahnWavevec from fun h ↦ h2 (by rw [← h, neg_neg]),
            show -k ≠ -allenCahnWavevec from fun h ↦ h1 (neg_inj.1 h)])
    (fun _ ↦ neg_zero.symm)
    (summable_of_ne_finset_zero (s := {allenCahnWavevec, -allenCahnWavevec}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2])

private theorem torusCosCoeff_mbeInitMode (k : Fin 2 → ℤ) :
    torusCosCoeff mbeInitMode.val k =
      if k = allenCahnWavevec ∨ k = -allenCahnWavevec then 1 else 0 := by
  unfold mbeInitMode; exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_mbeInitMode (k : Fin 2 → ℤ) :
    torusSinCoeff mbeInitMode.val k = 0 := by
  unfold mbeInitMode; exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `mbeInitMode` is nonzero in `PeriodicSobolev 2 (2 * Real.pi) 4`. -/
theorem mbeInitMode_ne_zero : mbeInitMode ≠ 0 := fun h0 ↦ by
  have hc := congrArg
    (fun w : PeriodicSobolev 2 (2 * Real.pi) 4 ↦ torusCosCoeff w.val allenCahnWavevec) h0
  rw [torusCosCoeff_mbeInitMode, PeriodicSobolev.val_zero,
    torusCosCoeff_zero_periodic Real.two_pi_pos] at hc; simp at hc

private def ex42Wave1 : Fin 2 → ℤ := ![3, -2]
private def ex42Wave2 : Fin 2 → ℤ := ![3, 2]
private def ex42Wave3 : Fin 2 → ℤ := ![5, -5]
private def ex42Wave4 : Fin 2 → ℤ := ![5, 5]

private def ex42MatchPos (k : Fin 2 → ℤ) : Prop :=
  (k = ex42Wave1 ∨ k = -ex42Wave1) ∨ (k = ex42Wave3 ∨ k = -ex42Wave3)

private def ex42MatchNeg (k : Fin 2 → ℤ) : Prop :=
  (k = ex42Wave2 ∨ k = -ex42Wave2) ∨ (k = ex42Wave4 ∨ k = -ex42Wave4)

private theorem neg_eq_or_neg_iff {α : Type*} [InvolutiveNeg α] (k w : α) :
    (-k = w ∨ -k = -w) ↔ (k = w ∨ k = -w) :=
  ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (neg_eq_iff_eq_neg.1 h1)) (fun h2 ↦ Or.inl (neg_inj.1 h2)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1])) (fun h2 ↦ Or.inl (by rw [h2, neg_neg]))⟩

private theorem ex42_disjoint {k : Fin 2 → ℤ} (hp : ex42MatchPos k) (hn : ex42MatchNeg k) :
    False := by
  have hmul_neg : k 0 * k 1 < 0 := by rcases hp with (rfl | rfl) | (rfl | rfl) <;> decide
  have hmul_pos : 0 < k 0 * k 1 := by rcases hn with (rfl | rfl) | (rfl | rfl) <;> decide
  omega

private def ex42CosCoeff (k : Fin 2 → ℤ) : ℝ := by
  classical exact if ex42MatchPos k then 1 / 40 else if ex42MatchNeg k then -(1 / 40) else 0

private theorem ex42CosCoeff_even (k : Fin 2 → ℤ) : ex42CosCoeff (-k) = ex42CosCoeff k := by
  classical
  have h1 : ex42MatchPos (-k) ↔ ex42MatchPos k :=
    or_congr (neg_eq_or_neg_iff k ex42Wave1) (neg_eq_or_neg_iff k ex42Wave3)
  have h2 : ex42MatchNeg (-k) ↔ ex42MatchNeg k :=
    or_congr (neg_eq_or_neg_iff k ex42Wave2) (neg_eq_or_neg_iff k ex42Wave4)
  unfold ex42CosCoeff
  exact if_congr h1 rfl (if_congr h2 rfl rfl)

/-- Initial datum $\phi_0(x, y) = 0.1(\sin 3x \sin 2y + \sin 5x \sin 5y) =
\frac{1}{20}(\cos(3x - 2y) - \cos(3x + 2y) + \cos(5x - 5y) - \cos(5x + 5y))$ in
`PeriodicSobolev 2 (2 * Real.pi) 4` on `[0, 2π]²` (each opposite wavevector pair
$\{\mathbf{w}, -\mathbf{w}\}$ with $c(-\mathbf{w}) = c(\mathbf{w}) = \pm 1/40$ represents
$2 c(\mathbf{w}) \cos(\mathbf{w} \cdot \mathbf{x}) = \pm \frac{1}{20}\cos(\mathbf{w} \cdot
\mathbf{x})$). -/
def mbeExample42InitMode : PeriodicSobolev 2 (2 * Real.pi) 4 :=
  PeriodicSobolev.ofRealFourierCoeffs ex42CosCoeff (fun _ ↦ 0) ex42CosCoeff_even
    (fun _ ↦ neg_zero.symm)
    (summable_of_ne_finset_zero
      (s := {ex42Wave1, -ex42Wave1, ex42Wave2, -ex42Wave2,
        ex42Wave3, -ex42Wave3, ex42Wave4, -ex42Wave4}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
        have hpos : ¬ ex42MatchPos k := by unfold ex42MatchPos; tauto
        have hneg : ¬ ex42MatchNeg k := by unfold ex42MatchNeg; tauto
        unfold ex42CosCoeff; simp [hpos, hneg])

/-- `mbeExample42InitMode` is nonzero in `PeriodicSobolev 2 (2 * Real.pi) 4`. -/
theorem mbeExample42InitMode_ne_zero : mbeExample42InitMode ≠ 0 := fun h0 ↦ by
  have hc := congrArg
    (fun w : PeriodicSobolev 2 (2 * Real.pi) 4 ↦ torusCosCoeff w.val ex42Wave1) h0
  rw [mbeExample42InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos] at hc
  have hpos : ex42MatchPos ex42Wave1 := Or.inl (Or.inl rfl)
  unfold ex42CosCoeff at hc; simp [hpos] at hc

/-- `mbeExample42InitMode` has zero spatial mean on `[0, 2π]²`. -/
@[simp]
theorem periodicMean_mbeExample42InitMode :
    periodicMean mbeExample42InitMode.val = 0 := by
  rw [periodicMean_def, mbeExample42InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  have h1 : (0 : Fin 2 → ℤ) ≠ ex42Wave1 := by decide
  have h2 : (0 : Fin 2 → ℤ) ≠ -ex42Wave1 := by decide
  have h3 : (0 : Fin 2 → ℤ) ≠ ex42Wave2 := by decide
  have h4 : (0 : Fin 2 → ℤ) ≠ -ex42Wave2 := by decide
  have h5 : (0 : Fin 2 → ℤ) ≠ ex42Wave3 := by decide
  have h6 : (0 : Fin 2 → ℤ) ≠ -ex42Wave3 := by decide
  have h7 : (0 : Fin 2 → ℤ) ≠ ex42Wave4 := by decide
  have h8 : (0 : Fin 2 → ℤ) ≠ -ex42Wave4 := by decide
  have hpos : ¬ ex42MatchPos 0 := by unfold ex42MatchPos; tauto
  have hneg : ¬ ex42MatchNeg 0 := by unfold ex42MatchNeg; tauto
  unfold ex42CosCoeff; simp [hpos, hneg]

/-- Exact $L^2((0, 2\pi)^2)$ norm-squared identity
$\|0.1(\sin 3x \sin 2y + \sin 5x \sin 5y)\|_{L^2((0, 2\pi)^2)}^2 = \frac{1}{50}\pi^2$ for
`mbeExample42InitMode`. -/
theorem norm_sq_mbeExample42InitMode_val :
    ‖mbeExample42InitMode.val‖ ^ 2 = (1 / 50 : ℝ) * Real.pi ^ 2 := by
  rw [← (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos mbeExample42InitMode.val).tsum_eq]
  rw [tsum_eq_sum (s := {ex42Wave1, -ex42Wave1, ex42Wave2, -ex42Wave2,
      ex42Wave3, -ex42Wave3, ex42Wave4, -ex42Wave4}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
    have hpos : ¬ ex42MatchPos k := by unfold ex42MatchPos; tauto
    have hneg : ¬ ex42MatchNeg k := by unfold ex42MatchNeg; tauto
    rw [mbeExample42InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    unfold ex42CosCoeff; simp [hpos, hneg]]
  have hd1 : ex42Wave1 ∉ ({-ex42Wave1, ex42Wave2, -ex42Wave2,
      ex42Wave3, -ex42Wave3, ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) := by decide
  have hd2 : -ex42Wave1 ∉ ({ex42Wave2, -ex42Wave2,
      ex42Wave3, -ex42Wave3, ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) := by decide
  have hd3 : ex42Wave2 ∉ ({-ex42Wave2, ex42Wave3, -ex42Wave3,
      ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) := by decide
  have hd4 : -ex42Wave2 ∉ ({ex42Wave3, -ex42Wave3, ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) :=
    by decide
  have hd5 : ex42Wave3 ∉ ({-ex42Wave3, ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) := by decide
  have hd6 : -ex42Wave3 ∉ ({ex42Wave4, -ex42Wave4} : Finset (Fin 2 → ℤ)) := by decide
  have hd7 : ex42Wave4 ≠ -ex42Wave4 := by decide
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_insert hd4,
    Finset.sum_insert hd5, Finset.sum_insert hd6, Finset.sum_pair hd7]
  simp only [mbeExample42InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
  have hw1 : ex42CosCoeff ex42Wave1 = 1 / 40 := by
    unfold ex42CosCoeff; simp [show ex42MatchPos ex42Wave1 from Or.inl (Or.inl rfl)]
  have hw1n : ex42CosCoeff (-ex42Wave1) = 1 / 40 := (ex42CosCoeff_even _).trans hw1
  have hw2 : ex42CosCoeff ex42Wave2 = -(1 / 40) := by
    have hn : ex42MatchNeg ex42Wave2 := Or.inl (Or.inl rfl)
    have hp : ¬ ex42MatchPos ex42Wave2 := fun h ↦ ex42_disjoint h hn
    unfold ex42CosCoeff; simp [hp, hn]
  have hw2n : ex42CosCoeff (-ex42Wave2) = -(1 / 40) := (ex42CosCoeff_even _).trans hw2
  have hw3 : ex42CosCoeff ex42Wave3 = 1 / 40 := by
    unfold ex42CosCoeff; simp [show ex42MatchPos ex42Wave3 from Or.inr (Or.inl rfl)]
  have hw3n : ex42CosCoeff (-ex42Wave3) = 1 / 40 := (ex42CosCoeff_even _).trans hw3
  have hw4 : ex42CosCoeff ex42Wave4 = -(1 / 40) := by
    have hn : ex42MatchNeg ex42Wave4 := Or.inr (Or.inl rfl)
    have hp : ¬ ex42MatchPos ex42Wave4 := fun h ↦ ex42_disjoint h hn
    unfold ex42CosCoeff; simp [hp, hn]
  have hw4n : ex42CosCoeff (-ex42Wave4) = -(1 / 40) := (ex42CosCoeff_even _).trans hw4
  rw [hw1, hw1n, hw2, hw2n, hw3, hw3n, hw4, hw4n]; ring

private theorem fourierBoxProj_mbeInitMode :
    fourierBoxProj 2 (2 * Real.pi) 4 1 mbeInitMode = mbeInitMode := by
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  refine PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_)
    (fun _ ↦ by rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_mbeInitMode]; simp)
  rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_mbeInitMode]
  by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
  · simp [hk, hk.elim (fun h ↦ h ▸ hw_mem) (fun h ↦ h ▸ neg_mem_fourierBoxModes.2 hw_mem)]
  · simp [hk]

/-- **Concrete non-vacuity and separation witness for `IsMBETDSRETDStep` on `[0, 2π]²`** with
`ε = 1 / 10`, `s = 2`, `mbeSlopePotential`, and `mbeInitMode`. -/
theorem exists_isMBETDSRETDStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4),
      0 < θ ∧ ψPos ≠ 0 ∧
      IsMBETDSRETDStep 2 (2 * Real.pi) 1 (1 / 10) 2 mbeSlopePotential 0 θ 0 1
        (etdAMNodes0 0 1) 1 RPos mbeInitMode ψPos ![] ![] ∧
      ψNeg ≠ 0 ∧
      ¬ IsMBETDSRETDStep 2 (2 * Real.pi) 1 (1 / 10) 2 mbeSlopePotential 0 θ 0 1
        (etdAMNodes0 0 1) 1 RNeg mbeInitMode ψNeg ![] ![] := by
  let lam1 : ℝ := mbeSymbol (2 * Real.pi) (1 / 10) 2 allenCahnWavevec
  have hlam1_eq : lam1 = -201 / 100 := by
    dsimp only [lam1]; rw [mbeSymbol_def, periodicFreqSq_allenCahnWavevec]; norm_num
  let denom : ℝ := 1 - 2 * etdMoment 0 1 lam1
  have hdenom_pos : 0 < denom := by
    rw [show denom = 1 - 2 * etdMoment 0 1 lam1 from rfl,
      etdMoment_zero_of_ne_zero (by rw [hlam1_eq]; norm_num : lam1 ≠ 0), hlam1_eq]
    linarith [Real.exp_pos (-201 / 100 * 1)]
  let α : ℝ := Real.exp lam1 / denom
  have hα_pos : 0 < α := div_pos (Real.exp_pos _) hdenom_pos
  let φ₁ : PeriodicSobolev 2 (2 * Real.pi) 4 := α • mbeInitMode
  let E₀ : ℝ := mbeFreeEnergy 2 (2 * Real.pi) (1 / 10) mbeSlopePotential
    (PeriodicSobolev.toLower (by omega) mbeInitMode)
  let E₁ : ℝ := mbeFreeEnergy 2 (2 * Real.pi) (1 / 10) mbeSlopePotential
    (PeriodicSobolev.toLower (by omega) φ₁)
  let D₁ : ℝ := ‖mbeChemicalPotentialL2 2 (2 * Real.pi) (1 / 10) φ₁ 0‖ ^ 2
  let θ : ℝ := E₁ + D₁ + 1
  have hE₀_pos : 0 < E₀ + 1 :=
    add_pos_of_nonneg_of_pos (mbeFreeEnergy_slope_nonneg (by omega) _ _) zero_lt_one
  have hθ_pos : 0 < θ := add_pos_of_nonneg_of_pos
    (add_nonneg (mbeFreeEnergy_slope_nonneg (by omega) _ _) (sq_nonneg _)) zero_lt_one
  let RPos : ℝ := Real.sqrt ((E₀ + 1) / θ)
  have hRPos_pos : 0 < RPos := Real.sqrt_pos.2 (div_pos hE₀_pos hθ_pos)
  have hRPos_sq : RPos ^ 2 = (E₀ + 1) / θ := Real.sq_sqrt (div_nonneg hE₀_pos.le hθ_pos.le)
  let ψPos : PeriodicSobolev 2 (2 * Real.pi) 4 := RPos⁻¹ • φ₁
  have hψPos_ne : ψPos ≠ 0 :=
    smul_ne_zero (inv_ne_zero hRPos_pos.ne') (smul_ne_zero hα_pos.ne' mbeInitMode_ne_zero)
  have hprod : RPos • ψPos = φ₁ := by
    dsimp only [ψPos]; rw [smul_smul, mul_inv_cancel₀ hRPos_pos.ne', one_smul]
  have hc_smul (β : ℝ) (k : Fin 2 → ℤ) : torusCosCoeff (β • mbeInitMode).val k =
      if k = allenCahnWavevec ∨ k = -allenCahnWavevec then β else 0 := by
    rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
      torusCosCoeff_mbeInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec <;> simp [hk]
  have hstab_cos (β : ℝ) (k : Fin 2 → ℤ) :
      torusCosCoeff (mbeStabilizedTerm 2 (2 * Real.pi) 2
        (PeriodicSobolev.toLower (by omega) (β • mbeInitMode)) 0) k =
        if k = allenCahnWavevec ∨ k = -allenCahnWavevec then -2 * β else 0 := by
    rw [mbeStabilizedTerm_def, zero_add, torusCosCoeff_smul_periodic Real.two_pi_pos,
      PeriodicSobolev.toL2_apply, torusCosCoeff_periodicLaplacianL, PeriodicSobolev.val_toLower,
      hc_smul]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · simp only [hk, ↓reduceIte, show periodicFreqSq (2 * Real.pi) k = 1 by
        rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec]]; ring
    · simp [hk]
  have hstab_sin (β : ℝ) (k : Fin 2 → ℤ) :
      torusSinCoeff (mbeStabilizedTerm 2 (2 * Real.pi) 2
        (PeriodicSobolev.toLower (by omega) (β • mbeInitMode)) 0) k = 0 := by
    rw [mbeStabilizedTerm_def, zero_add, torusSinCoeff_smul_periodic Real.two_pi_pos,
      PeriodicSobolev.toL2_apply, torusSinCoeff_periodicLaplacianL, PeriodicSobolev.val_toLower,
      PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
      torusSinCoeff_mbeInitMode]; simp
  have hstep : IsMBETDSRETDStep 2 (2 * Real.pi) 1 (1 / 10) 2 mbeSlopePotential 0 θ 0 1
      (etdAMNodes0 0 1) 1 RPos mbeInitMode ψPos ![] ![] := by
    rw [isMBETDSRETDStep_iff, isPeriodicTDSRETDStep_iff]
    refine ⟨by dsimp only [ψPos, φ₁]; rw [map_smul, map_smul, fourierBoxProj_mbeInitMode],
      fun k _ ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, Pi.zero_apply,
        hstab_cos α k, ← torusCosCoeff_smul_periodic Real.two_pi_pos, ← PeriodicSobolev.val_smul,
        hprod, hc_smul α k, torusCosCoeff_mbeInitMode]
      by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
      · simp only [hk, ↓reduceIte, show mbeSymbol (2 * Real.pi) (1 / 10) 2 k = lam1 by
          rcases hk with rfl | rfl <;> simp [lam1], one_mul, mul_one]
        have hrel : denom * α = Real.exp lam1 := mul_div_cancel₀ _ hdenom_pos.ne'
        dsimp only [denom] at hrel; linarith
      · simp [hk]
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, Pi.zero_apply,
        hstab_sin α k]
      dsimp only [ψPos, φ₁]; rw [PeriodicSobolev.val_smul, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_mbeInitMode]; simp
    · rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, Pi.zero_apply, one_smul,
        one_mul, max_eq_left (sq_nonneg _)]
      have hθR : θ * (RPos ^ 2 - 1 ^ 2) = E₀ - E₁ - D₁ := by
        rw [hRPos_sq, one_pow, mul_sub, mul_div_cancel₀ _ hθ_pos.ne']; dsimp only [θ]; ring
      dsimp only [E₀, E₁, D₁] at hθR ⊢; linarith
  refine ⟨θ, RPos, RPos + 1, ψPos, ψPos, hθ_pos, hψPos_ne, hstep, hψPos_ne, fun hbad ↦ ?_⟩
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  rw [isMBETDSRETDStep_iff, isPeriodicTDSRETDStep_iff] at hstep hbad
  have h1 := (hstep.2.1 allenCahnWavevec hw_mem).1
  have h2 := (hbad.2.1 allenCahnWavevec hw_mem).1
  have hprod_bad : (RPos + 1) • ψPos = ((RPos + 1) * RPos⁻¹ * α) • mbeInitMode := by
    dsimp only [ψPos, φ₁]; rw [smul_smul, smul_smul, mul_assoc]
  rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, Pi.zero_apply,
    hstab_cos α allenCahnWavevec] at h1
  rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod_bad, Pi.zero_apply,
    hstab_cos ((RPos + 1) * RPos⁻¹ * α) allenCahnWavevec] at h2
  have hc_val : torusCosCoeff ψPos.val allenCahnWavevec = RPos⁻¹ * α := by
    dsimp only [ψPos, φ₁]; rw [smul_smul, hc_smul]; simp
  have hbad_c : (RPos + 1) * RPos⁻¹ * α = α + RPos⁻¹ * α := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hRPos_pos.ne', add_mul, one_mul]
  simp only [true_or, ↓reduceIte, one_mul, torusCosCoeff_mbeInitMode, mul_one] at h1 h2
  rw [hc_val, mul_inv_cancel_left₀ hRPos_pos.ne'] at h1
  rw [hc_val, ← mul_assoc, hbad_c] at h2
  exact (mul_pos hdenom_pos (mul_pos (inv_pos.2 hRPos_pos) hα_pos)).ne'
    (by dsimp only [denom, lam1]; linarith)

/-- **Spatially non-constant nonlinear witnesses for `IsMBESlopeTDSRETDStep`** on `[0, 2π]²`
with `mbeSlopeVarDerivL2`, `ε = 1 / 10`, `s = 2`, `N = 1`, and oscillatory zero-mean target
`mbeInitMode`. -/
theorem exists_isMBESlopeTDSRETDStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4),
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      RPos • ψPos = mbeInitMode ∧ periodicMean ψPos.val = 0 ∧
      IsMBESlopeTDSRETDStep (by decide : 2 ≤ 3) (2 * Real.pi) 1 (1 / 10) 2 θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsMBESlopeTDSRETDStep (by decide : 2 ≤ 3) (2 * Real.pi) 1 (1 / 10) 2 θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 RNeg ψPrev ψNeg ![] ![] := by
  have hzm : torusCosCoeff mbeInitMode.val 0 = 0 := by
    rw [torusCosCoeff_mbeInitMode]
    have h0a : (0 : Fin 2 → ℤ) ≠ allenCahnWavevec := fun h ↦ by
      have := congrFun h 0; simp [allenCahnWavevec_def] at this
    have h0b : (0 : Fin 2 → ℤ) ≠ -allenCahnWavevec := fun h ↦
      h0a (by simpa using congrArg Neg.neg h)
    simp [h0a, h0b]
  obtain ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, hstep, hnstep⟩ :=
    exists_isPeriodicTDSRETDStep_backward_of_mode (d := 2) (L := 2 * Real.pi) (m := 4) (N := 1)
      (mbeSymbol_neg_k (2 * Real.pi) (1 / 10) 2)
      (fun φ ↦ mbeStabilizedTerm 2 (2 * Real.pi) 2 (PeriodicSobolev.toLower (by omega) φ)
        (mbeSlopeVarDerivL2 (by decide : 2 ≤ 3) φ))
      (fun φ ↦ mbeFreeEnergy 2 (2 * Real.pi) (1 / 10) mbeSlopePotential
        (PeriodicSobolev.toLower (by omega) φ))
      (fun φ ↦ ‖mbeChemicalPotentialL2 2 (2 * Real.pi) (1 / 10) φ
        (mbeSlopeVarDerivL2 (by decide : 2 ≤ 3) φ)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) 0 (by norm_num : (0 : ℝ) < 1 / 10)
      mbeInitMode_ne_zero fourierBoxProj_mbeInitMode hzm
  refine ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, ?_, ?_⟩
  · dsimp only [IsMBESlopeTDSRETDStep]; rwa [isMBETDSRETDStep_iff]
  · dsimp only [IsMBESlopeTDSRETDStep]; rwa [isMBETDSRETDStep_iff]

/-- **Spatially non-constant nonlinear witnesses for `IsMBENoSlopeTDSRETDStep`** on `[0, 2π]²`
with `mbeNoSlopeVarDerivL2`, `ε = 1 / 10`, `s = 2`, `N = 1`, and oscillatory zero-mean target
`mbeInitMode`. -/
theorem exists_isMBENoSlopeTDSRETDStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4),
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      RPos • ψPos = mbeInitMode ∧ periodicMean ψPos.val = 0 ∧
      IsMBENoSlopeTDSRETDStep (by decide : 2 ≤ 3) (2 * Real.pi) 1 (1 / 10) 2 θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsMBENoSlopeTDSRETDStep (by decide : 2 ≤ 3) (2 * Real.pi) 1 (1 / 10) 2 θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 RNeg ψPrev ψNeg ![] ![] := by
  have hzm : torusCosCoeff mbeInitMode.val 0 = 0 := by
    rw [torusCosCoeff_mbeInitMode]
    have h0a : (0 : Fin 2 → ℤ) ≠ allenCahnWavevec := fun h ↦ by
      have := congrFun h 0; simp [allenCahnWavevec_def] at this
    have h0b : (0 : Fin 2 → ℤ) ≠ -allenCahnWavevec := fun h ↦
      h0a (by simpa using congrArg Neg.neg h)
    simp [h0a, h0b]
  obtain ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, hstep, hnstep⟩ :=
    exists_isPeriodicTDSRETDStep_backward_of_mode (d := 2) (L := 2 * Real.pi) (m := 4) (N := 1)
      (mbeSymbol_neg_k (2 * Real.pi) (1 / 10) 2)
      (fun φ ↦ mbeStabilizedTerm 2 (2 * Real.pi) 2 (PeriodicSobolev.toLower (by omega) φ)
        (mbeNoSlopeVarDerivL2 (by decide : 2 ≤ 3) φ))
      (fun φ ↦ mbeFreeEnergy 2 (2 * Real.pi) (1 / 10) mbeNoSlopePotential
        (PeriodicSobolev.toLower (by omega) φ))
      (fun φ ↦ ‖mbeChemicalPotentialL2 2 (2 * Real.pi) (1 / 10) φ
        (mbeNoSlopeVarDerivL2 (by decide : 2 ≤ 3) φ)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) 0 (by norm_num : (0 : ℝ) < 1 / 10)
      mbeInitMode_ne_zero fourierBoxProj_mbeInitMode hzm
  refine ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, ?_, ?_⟩
  · dsimp only [IsMBENoSlopeTDSRETDStep]; rwa [isMBETDSRETDStep_iff]
  · dsimp only [IsMBENoSlopeTDSRETDStep]; rwa [isMBETDSRETDStep_iff]

end Papers.arxiv_2310_00824
