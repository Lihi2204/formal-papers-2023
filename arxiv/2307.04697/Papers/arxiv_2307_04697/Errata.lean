module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Formalization Notes and Counterexamples for Statement Discrepancies

Compiling witnesses on genuine canonical phase-space, Sobolev, and weighted-history carriers
(`PorousMedium`, `MemoryKernel`, `stableMedium`, `expMemoryKernel`, `DirichletH1`, `H1ZeroMean`,
`L2ZeroMean`, `HistorySpace`, `(systemOperator P K).domain`, and `solutionSemigroup P K`)
illustrating the five statement discrepancies documented in `README.md#formalization-notes`
for Ahmima and Fareh (`arXiv:2307.04697`), formalized under standard Lean axioms.

## Main declarations

* Item 1 (`\eqref{e}` vs `\eqref{e1}` and `\eqref{e2}`): `expMemoryKernel_cKappa`,
  `errataHistoryEta0`, `errataHistoryEta0_mem_domain`, `errataPaperEnergyInit`,
  `errataPaperEnergyInit_mem_domain`, `errata_paperEnergy_deriv_counterexample`.
* Item 2 (`\eqref{FF}` in Lemma `\ref{L1}`):
  `integral_expMemoryKernel_κ'_grad_sq_errataHistoryEta0`,
  `errata_historyShiftOp_sign_counterexample`.
* Item 3 (fourth component $L_*^2(0, \pi)$ in $\mathcal{H}$, spatial derivatives $\theta_x,
  \psi_x$ in `\eqref{8}`, and Neumann boundary condition $\phi_x(0) = \phi_x(\pi) = 0$ in
  $D(\mathcal{A})$): `errata_resolvent_psi_zero_mean_obstruction`,
  `errata_undifferentiated_theta_not_zeroMean`, `errataAffinePhiH2`, `errataAffinePhi`,
  `errata_neumann_bc_monotonicity_counterexample`.
* Item 4 (equality `=` vs inequality `≤` in Lemma `\ref{30}`): `errataMultiplierF2Init`,
  `errataMultiplierF2Init_mem_domain`, `errataMultiplierF2Rhs`,
  `errata_multiplierF2_equality_counterexample`.
* Item 5 (spatial-mean normalization by $1 / \pi$ in `\eqref{A2}`):
  `errata_spatialMean_unnormalized_counterexample`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 1, lines 500–524 (`\eqref{A2}`): `errata_spatialMean_unnormalized_counterexample`.
* Section 2, lines 595–605, 636–642 (`\eqref{e}`, `\eqref{e1}`) and Section 3, lines 798–804
  (`\eqref{e2}`): `errata_paperEnergy_deriv_counterexample`,
  `errata_resolvent_psi_zero_mean_obstruction`.
* Section 3, lines 674–693, 744, 792, 806–829, 955 (`\eqref{8}`, Lemma `\ref{L1}` `\eqref{FF}`,
  Lemma `\ref{L2}`): `errata_historyShiftOp_sign_counterexample`,
  `errata_undifferentiated_theta_not_zeroMean`, `errata_neumann_bc_monotonicity_counterexample`.
* Section 4, lines 1101–1118 (Lemma `\ref{30}`, `\eqref{30}`):
  `errata_multiplierF2_equality_counterexample`.

## Formalization Notes

* Formalizes compiling counterexamples for the five statement discrepancies recorded in
  `README.md#formalization-notes` (`arXiv:2307.04697`): (1) omission of the $1/2$ prefactor on
  the past-history integral in `\eqref{e}`; (2) extra leading minus sign in `\eqref{FF}`; (3)
  zero-mean fourth component $L_*^2(0, \pi)$, spatial derivatives $\theta_x, \psi_x$ in
  `\eqref{8}`, and Neumann boundary trace $\phi_x(0) = \phi_x(\pi) = 0$ in $D(\mathcal{A})$; (4)
  equality `=` printed instead of inequality `\le` in `\eqref{30}`; and (5) missing $1 / \pi$
  normalization factor in `\eqref{A2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: History Shift Sign and Unhalved History Energy Witnesses (Items 1 and 2) -/

/-- Exact resolvent ellipticity constant $c_\kappa = 1 / 2$ for the exponential memory kernel
$\kappa(s) = e^{-s}$. -/
theorem expMemoryKernel_cKappa : expMemoryKernel.cKappa = 1 / 2 := by
  rw [MemoryKernel.cKappa_def]
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t) + Real.exp (-(2 * t)) / 2
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    dsimp [F]
    fun_prop
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt F (expMemoryKernel.κ s * (1 - Real.exp (-s))) s := by
    intro s _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp.fun_neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2 * t)) / 2) (-Real.exp (-(2 * s))) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).fun_neg
      convert hlin.exp.div_const 2 using 1
      ring
    convert hd1.fun_add hd2 using 1
    rw [expMemoryKernel_κ]
    have h2s : -(2 * s) = -s + -s := by ring
    rw [h2s, Real.exp_add]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atBot_iff.2 (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    simpa [F] using hexp1.neg.add (hexp2.div_const 2)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    expMemoryKernel.integrableOn_κ_mul_one_sub_exp hlim
  rw [hi]
  simp only [F, neg_zero, mul_zero, Real.exp_zero]
  norm_num

/-- Past-history profile $\eta_0(x, s) = (1 - e^{-s}) \sin x$ in `HistorySpace expMemoryKernel`. -/
def errataHistoryEta0 : HistorySpace expMemoryKernel :=
  WeightedHistory.weightedHistoryOneSubExpL DirichletH1
    expMemoryKernel.toIsWeightedHistoryKernel (sinMode 1)

/-- Definitional formula for `errataHistoryEta0`. -/
theorem errataHistoryEta0_def :
    errataHistoryEta0 =
      WeightedHistory.weightedHistoryOneSubExpL DirichletH1
        expMemoryKernel.toIsWeightedHistoryKernel (sinMode 1) := by
  rfl

/-- Membership of `errataHistoryEta0` in the domain of `historyShiftOp expMemoryKernel`. -/
theorem errataHistoryEta0_mem_domain :
    errataHistoryEta0 ∈ (historyShiftOp expMemoryKernel).domain := by
  let hκ := expMemoryKernel.toIsWeightedHistoryKernel
  have hres := (WeightedHistory.historyShiftOp_resolvent hκ (sinMode 1) 0).1
  have heq : WeightedHistory.historyShiftResolventElem hκ (sinMode 1) 0 = errataHistoryEta0 := by
    rw [WeightedHistory.historyShiftResolventElem_def, map_zero, add_zero, errataHistoryEta0_def]
  rwa [heq] at hres

/-- Weighted history integral of `errataHistoryEta0` equals `cKappa • sinMode 1`. -/
theorem historyIntegralL_errataHistoryEta0 :
    historyIntegralL expMemoryKernel errataHistoryEta0 =
      expMemoryKernel.cKappa • sinMode 1 := by
  rw [historyIntegralL_def, errataHistoryEta0_def,
    WeightedHistory.weightedHistoryIntegralL_oneSubExp, ← MemoryKernel.cKappa_def]

/-- Exact value $\int_0^\infty \kappa'(s) \|\eta_{0,x}(s)\|_{L^2(0, \pi)}^2\,ds = -\pi / 6$ for
`errataHistoryEta0` under `expMemoryKernel`. -/
theorem integral_expMemoryKernel_κ'_grad_sq_errataHistoryEta0 :
    (∫ s in Ioi 0,
        expMemoryKernel.κ' s * ‖DirichletH1.gradientL (errataHistoryEta0 s)‖ ^ 2) =
      -Real.pi / 6 := by
  have hnorm_sin : ‖DirichletH1.gradientL (sinMode 1)‖ ^ 2 = Real.pi / 2 := by
    rw [← DirichletH1.norm_sq_eq, norm_sinMode_sq le_rfl]
    ring
  have hcongr :
      (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (errataHistoryEta0 s)‖ ^ 2) =
        ∫ s in Ioi 0, (-Real.exp (-s) * (1 - Real.exp (-s)) ^ 2) * (Real.pi / 2) := by
    refine integral_congr_ae ?_
    filter_upwards [WeightedHistory.coeFn_weightedHistoryOneSubExpL_Ioi
      expMemoryKernel.toIsWeightedHistoryKernel (sinMode 1)] with s hs
    rw [errataHistoryEta0_def, hs, expMemoryKernel_κ', map_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hnorm_sin]
    ring
  rw [hcongr, integral_mul_const]
  let F : ℝ → ℝ := fun t ↦ -(1 - Real.exp (-t)) ^ 3 / 3
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
    dsimp [F]
    fun_prop
  have hd : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt F (-Real.exp (-s) * (1 - Real.exp (-s)) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
      have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 s := hasDerivAt_const s (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      simpa using h0.fun_sub h2
    convert ((h1.pow 3).fun_neg).div_const 3 using 1
    ring
  have hlim : Tendsto F atTop (𝓝 (-1 / 3)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have ht1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have ht2 : Tendsto F atTop (𝓝 (-(1 - 0) ^ 3 / 3)) := ((ht1.pow 3).neg).div_const 3
    simpa using ht2
  have hnonpos : ∀ s ∈ Ioi (0 : ℝ), -Real.exp (-s) * (1 - Real.exp (-s)) ^ 2 ≤ 0 := fun s _ ↦
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le) (sq_nonneg _)
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos hcont0 hd hnonpos hlim
  simp only [F, neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at hi
  rw [hi]
  ring

/-- Counterexample for the leading minus sign in the past-history shift pairing: for
$\eta_0(s) = (1 - e^{-s}) \sin x \in D(T)$, $\langle T \eta_0, \eta_0 \rangle_{\mathcal{V}} =
-\pi / 12 < 0$, whereas $-\frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_{0,x}(s)\|_{L^2}^2\,ds =
\pi / 12 > 0$. -/
theorem errata_historyShiftOp_sign_counterexample :
    let η₀ : HistorySpace expMemoryKernel :=
      WeightedHistory.weightedHistoryOneSubExpL DirichletH1
        expMemoryKernel.toIsWeightedHistoryKernel (sinMode 1)
    ∃ hη₀ : η₀ ∈ (historyShiftOp expMemoryKernel).domain,
      ⟪historyShiftOp expMemoryKernel ⟨η₀, hη₀⟩, η₀⟫_ℝ = -Real.pi / 12 ∧
      ⟪historyShiftOp expMemoryKernel ⟨η₀, hη₀⟩, η₀⟫_ℝ < 0 ∧
      -(1 / 2 : ℝ) *
          (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (η₀ s)‖ ^ 2) =
        Real.pi / 12 ∧
      0 < -(1 / 2 : ℝ) *
          (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (η₀ s)‖ ^ 2) ∧
      ⟪historyShiftOp expMemoryKernel ⟨η₀, hη₀⟩, η₀⟫_ℝ ≠
        -(1 / 2 : ℝ) *
          (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (η₀ s)‖ ^ 2) := by
  intro η₀
  have hη₀ : η₀ ∈ (historyShiftOp expMemoryKernel).domain := errataHistoryEta0_mem_domain
  have hint :
      (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (η₀ s)‖ ^ 2) =
        -Real.pi / 6 :=
    integral_expMemoryKernel_κ'_grad_sq_errataHistoryEta0
  have hinner : ⟪historyShiftOp expMemoryKernel ⟨η₀, hη₀⟩, η₀⟫_ℝ = -Real.pi / 12 := by
    rw [inner_historyShiftOp_self expMemoryKernel ⟨η₀, hη₀⟩]
    dsimp only
    rw [hint]
    ring
  have hneg_half :
      -(1 / 2 : ℝ) *
          (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (η₀ s)‖ ^ 2) =
        Real.pi / 12 := by
    rw [hint]
    ring
  refine ⟨hη₀, hinner, ?_, hneg_half, ?_, ?_⟩
  · rw [hinner]; linarith [Real.pi_pos]
  · rw [hneg_half]; linarith [Real.pi_pos]
  · rw [hinner, hneg_half]; linarith [Real.pi_pos]

/-- Initial domain state $U_0 = (0, 0, 0, 0, 2 \sin x, (1 - e^{-s}) \sin x)$ in
`EnergySpace stableMedium expMemoryKernel` for the unhalved-history energy counterexample. -/
def errataPaperEnergyInit : EnergySpace stableMedium expMemoryKernel where
  u := 0
  v := 0
  phi := 0
  psi := 0
  theta := DirichletH1.valueL ((2 : ℝ) • sinMode 1)
  eta := errataHistoryEta0

/-- Definitional formula for `errataPaperEnergyInit`. -/
theorem errataPaperEnergyInit_def :
    errataPaperEnergyInit =
      { u := 0
        v := 0
        phi := 0
        psi := 0
        theta := DirichletH1.valueL ((2 : ℝ) • sinMode 1)
        eta := errataHistoryEta0 } := by
  rfl

/-- Membership of `errataPaperEnergyInit` in `(systemOperator stableMedium expMemoryKernel).domain`.
-/
theorem errataPaperEnergyInit_mem_domain :
    errataPaperEnergyInit ∈ (systemOperator stableMedium expMemoryKernel).domain := by
  refine mem_systemDomain_of_witnesses
    0 (by rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero, errataPaperEnergyInit_def,
      map_zero])
    0 (by rw [errataPaperEnergyInit_def, map_zero])
    0 (by rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero, errataPaperEnergyInit_def,
      map_zero])
    (by rw [map_zero, map_zero])
    0 (by rw [errataPaperEnergyInit_def, map_zero])
    ((2 : ℝ) • sinMode 1) rfl
    errataHistoryEta0_mem_domain
    (expMemoryKernel.cKappa • sinModeH2 1) ?_
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_smul, Wkp.firstOrderL_apply 1,
    Wkp.firstOrder_one, sinModeH2_lowerOrder 1, errataPaperEnergyInit_def,
    historyIntegralL_errataHistoryEta0, map_smul]

/-- Counterexample for the unhalved past-history term in `paperEnergy`: along the classical
semigroup trajectory starting at `errataPaperEnergyInit`, `t ↦ paperEnergy (U t)` has strictly
positive right derivative $\pi / 3 > 0$ at $t = 0$, whereas
$\langle T \eta_0, \eta_0 \rangle_{\mathcal{V}} = -\pi / 12 < 0$ (which equals the right
derivative of the $1/2$-normalized `energy`). -/
theorem errata_paperEnergy_deriv_counterexample :
    let U₀ : EnergySpace stableMedium expMemoryKernel :=
      ⟨0, 0, 0, 0, DirichletH1.valueL ((2 : ℝ) • sinMode 1),
        WeightedHistory.weightedHistoryOneSubExpL DirichletH1
          expMemoryKernel.toIsWeightedHistoryKernel (sinMode 1)⟩
    U₀ ∈ (systemOperator stableMedium expMemoryKernel).domain ∧
    ∃ hη₀ : U₀.eta ∈ (historyShiftOp expMemoryKernel).domain,
      let U := fun t ↦
        (solutionSemigroup stableMedium expMemoryKernel).toStronglyContinuousSemigroup.realOperator
          t U₀
      HasDerivWithinAt (fun t ↦ paperEnergy (U t)) (Real.pi / 3) (Ici 0) 0 ∧
      0 < Real.pi / 3 ∧
      ¬ (Real.pi / 3 ≤ 0) ∧
      ⟪historyShiftOp expMemoryKernel ⟨U₀.eta, hη₀⟩, U₀.eta⟫_ℝ = -Real.pi / 12 ∧
      Real.pi / 3 ≠ ⟪historyShiftOp expMemoryKernel ⟨U₀.eta, hη₀⟩, U₀.eta⟫_ℝ ∧
      HasDerivWithinAt (fun t ↦ energy (U t)) (-Real.pi / 12) (Ici 0) 0 := by
  intro U₀
  have hU₀_eq : U₀ = errataPaperEnergyInit := rfl
  have hU₀ : U₀ ∈ (systemOperator stableMedium expMemoryKernel).domain :=
    hU₀_eq ▸ errataPaperEnergyInit_mem_domain
  have hη₀ : U₀.eta ∈ (historyShiftOp expMemoryKernel).domain := errataHistoryEta0_mem_domain
  refine ⟨hU₀, hη₀, ?_⟩
  intro U
  have hU0_apply : U 0 = U₀ :=
    (well_posedness_classical stableMedium expMemoryKernel hU₀).2.1
  have hDom0 : solutionDomainElem stableMedium expMemoryKernel hU₀ 0 = ⟨U₀, hU₀⟩ :=
    Subtype.ext ((coe_solutionDomainElem stableMedium expMemoryKernel hU₀ 0).trans hU0_apply)
  have hTheta0 :
      domTheta1 stableMedium expMemoryKernel
        (solutionDomainElem stableMedium expMemoryKernel hU₀ 0) = (2 : ℝ) • sinMode 1 := by
    rw [hDom0]
    exact domTheta1_eq_of_valueL stableMedium expMemoryKernel rfl
  have hEta0 :
      domEta stableMedium expMemoryKernel
        (solutionDomainElem stableMedium expMemoryKernel hU₀ 0) = ⟨U₀.eta, hη₀⟩ :=
    Subtype.ext (by
      rw [domEta_coe, coe_solutionDomainElem]
      exact congrArg EnergySpace.eta hU0_apply)
  have hT_inner : ⟪historyShiftOp expMemoryKernel ⟨U₀.eta, hη₀⟩, U₀.eta⟫_ℝ = -Real.pi / 12 := by
    rw [inner_historyShiftOp_self expMemoryKernel ⟨U₀.eta, hη₀⟩]
    change (1 / 2 : ℝ) *
      (∫ s in Ioi 0, expMemoryKernel.κ' s * ‖DirichletH1.gradientL (errataHistoryEta0 s)‖ ^ 2) = _
    rw [integral_expMemoryKernel_κ'_grad_sq_errataHistoryEta0]
    ring
  have hd_energy : HasDerivWithinAt (fun t ↦ energy (U t)) (-Real.pi / 12) (Ici 0) 0 := by
    have hd := hasDerivWithinAt_energy_solution stableMedium expMemoryKernel hU₀
      (le_rfl : (0 : ℝ) ≤ 0)
    change HasDerivWithinAt (fun t ↦ energy (U t))
      ⟪historyShiftOp expMemoryKernel (domEta stableMedium expMemoryKernel
        (solutionDomainElem stableMedium expMemoryKernel hU₀ 0)), (U 0).eta⟫_ℝ (Ici 0) 0 at hd
    rwa [hEta0, hU0_apply, hT_inner] at hd
  have hconst_inner :
      ⟪U₀.eta, historyConstL expMemoryKernel ((2 : ℝ) • sinMode 1)⟫_ℝ = Real.pi / 2 := by
    rw [← inner_historyIntegralL]
    change ⟪historyIntegralL expMemoryKernel errataHistoryEta0, (2 : ℝ) • sinMode 1⟫_ℝ =
      Real.pi / 2
    rw [historyIntegralL_errataHistoryEta0, expMemoryKernel_cKappa, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sinMode_sq le_rfl]
    ring
  have hd_eta_norm :
      HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ‖(U t).eta‖ ^ 2)
        (Real.pi / 2 + -Real.pi / 12) (Ici 0) 0 := by
    have hd_eta := hasDerivWithinAt_solution_eta stableMedium expMemoryKernel hU₀
      (le_rfl : (0 : ℝ) ≤ 0)
    change HasDerivWithinAt (fun t ↦ (U t).eta)
      (historyConstL expMemoryKernel (domTheta1 stableMedium expMemoryKernel
          (solutionDomainElem stableMedium expMemoryKernel hU₀ 0)) +
        historyShiftOp expMemoryKernel (domEta stableMedium expMemoryKernel
          (solutionDomainElem stableMedium expMemoryKernel hU₀ 0))) (Ici 0) 0 at hd_eta
    rw [hTheta0, hEta0] at hd_eta
    have hd_sq := (hd_eta.norm_sq).const_mul (1 / 2 : ℝ)
    have hval :
        (1 / 2 : ℝ) * (2 * ⟪(U 0).eta, historyConstL expMemoryKernel ((2 : ℝ) • sinMode 1) +
            historyShiftOp expMemoryKernel ⟨U₀.eta, hη₀⟩⟫_ℝ) =
          Real.pi / 2 + -Real.pi / 12 := by
      rw [hU0_apply, inner_add_right, hconst_inner,
        real_inner_comm (historyShiftOp expMemoryKernel ⟨U₀.eta, hη₀⟩) U₀.eta, hT_inner]
      ring
    rwa [hval] at hd_sq
  have hd_paper : HasDerivWithinAt (fun t ↦ paperEnergy (U t)) (Real.pi / 3) (Ici 0) 0 := by
    have hsum := hd_energy.fun_add hd_eta_norm
    have hval : -Real.pi / 12 + (Real.pi / 2 + -Real.pi / 12) = Real.pi / 3 := by ring
    rw [hval] at hsum
    exact hsum.congr (fun t _ ↦ paperEnergy_def (U t)) (paperEnergy_def (U 0))
  refine ⟨hd_paper, by linarith [Real.pi_pos], by linarith [Real.pi_pos], hT_inner, ?_,
    hd_energy⟩
  rw [hT_inner]
  linarith [Real.pi_pos]

/-! ### Section 2: Zero-Mean Phase Space, Spatial Derivatives, and Neumann Trace (Item 3) -/

private lemma integral_lpConst_one_Ioo_pi :
    (∫ x in Ioo 0 Real.pi, (Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)) x) =
      Real.pi := by
  have hcongr :
      (∫ x in Ioo 0 Real.pi, (Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)) x) =
        ∫ _ in Ioo 0 Real.pi, (1 : ℝ) :=
    integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ))
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Zero-mean range invariant on the fourth phase-space component: for every
$U \in D(\mathcal{A})$, the fourth component of $(I + \mathcal{A}) U$ has spatial integral $0$ on
$(0, \pi)$, whereas the constant function $1 \in L^2(0, \pi)$ has integral $\pi \neq 0$. -/
theorem errata_resolvent_psi_zero_mean_obstruction (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (∫ x in Ioo 0 Real.pi, (((U : EnergySpace P K) + systemOperator P K U).psi : L2ZeroPi) x) =
        0 ∧
      (∫ x in Ioo 0 Real.pi, (Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)) x) =
        Real.pi ∧
      (0 : ℝ) ≠ Real.pi ∧
      (((U : EnergySpace P K) + systemOperator P K U).psi : L2ZeroPi) ≠
        Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ) := by
  have hzero :
      (∫ x in Ioo 0 Real.pi, (((U : EnergySpace P K) + systemOperator P K U).psi : L2ZeroPi) x) =
        0 :=
    L2ZeroMean.integral_eq_zero (((U : EnergySpace P K) + systemOperator P K U).psi)
  have hpi :
      (∫ x in Ioo 0 Real.pi, (Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)) x) =
        Real.pi :=
    integral_lpConst_one_Ioo_pi
  refine ⟨hzero, hpi, Real.pi_pos.ne, fun heq ↦ ?_⟩
  rw [heq, hpi] at hzero
  exact Real.pi_pos.ne' hzero

/-- Undifferentiated temperature term leaves $L_*^2(0, \pi)$: for $\theta_1 = \sin x \in
H_0^1(0, \pi)$, $(\beta / J) \theta_1$ has nonzero spatial integral $2 \beta / J \neq 0$ and hence
does not lie in $L_*^2(0, \pi)$, whereas $(\beta / J) \theta_{1,x} \in L_*^2(0, \pi)$. -/
theorem errata_undifferentiated_theta_not_zeroMean (P : PorousMedium) :
    (∫ x in Ioo 0 Real.pi, ((P.β / P.J) • DirichletH1.valueL (sinMode 1)) x) =
        2 * P.β / P.J ∧
      2 * P.β / P.J ≠ 0 ∧
      (P.β / P.J) • DirichletH1.valueL (sinMode 1) ∉ L2ZeroMean ∧
      (P.β / P.J) • DirichletH1.gradientL (sinMode 1) ∈ L2ZeroMean := by
  have hsin_int : (∫ x in Ioo 0 Real.pi, sinL2 1 x) = 2 := by
    rw [integral_congr_ae (sinL2_ae 1), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ -Real.cos t) (Real.sin (((1 : ℕ) : ℝ) * x)) x := by
      intro x _
      simpa using (Real.hasDerivAt_cos x).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rw [Real.cos_pi, Real.cos_zero]
    norm_num
  have hint :
      (∫ x in Ioo 0 Real.pi, ((P.β / P.J) • DirichletH1.valueL (sinMode 1)) x) =
        2 * P.β / P.J := by
    rw [sinMode_valueL, integral_congr_ae (Lp.coeFn_smul (P.β / P.J) (sinL2 1))]
    change (∫ x in Ioo 0 Real.pi, (P.β / P.J) * sinL2 1 x) = 2 * P.β / P.J
    rw [integral_const_mul, hsin_int]
    ring
  have hne : 2 * P.β / P.J ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero P.hβ) P.hJ.ne'
  have hnot_mem : (P.β / P.J) • DirichletH1.valueL (sinMode 1) ∉ L2ZeroMean := by
    rw [IntervalSobolev.mem_zeroMeanL2Submodule_iff, hint]
    exact hne
  have hgrad_mem : (P.β / P.J) • DirichletH1.gradientL (sinMode 1) ∈ L2ZeroMean := by
    rw [← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.smul_mem _ (P.β / P.J)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (DirichletH1.gradient_mem_zeroMeanL2 (sinMode 1)))
  exact ⟨hint, hne, hnot_mem, hgrad_mem⟩

private lemma affineFun_memLp :
    MemLp (fun x : ℝ ↦ x - Real.pi / 2) 2 (volume.restrict (Ioo 0 Real.pi)) := by
  refine MemLp.of_bound (continuous_id.sub continuous_const).aestronglyMeasurable Real.pi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, Real.pi_pos]

private lemma exists_errataAffinePhiH2_spec :
    ∃ Φ : Wkp volume domainZeroPi 2 2,
      Wkp.value 2 Φ =ᵐ[volume.restrict (Ioo 0 Real.pi)] (fun x : ℝ ↦ x - Real.pi / 2) ∧
      (W1p.gradient (Wkp.firstOrder 1 Φ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 Φ x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hf_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ x - Real.pi / 2) (Ioo 0 Real.pi) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hd1 : deriv (fun x : ℝ ↦ x - Real.pi / 2) = fun _ : ℝ ↦ (1 : ℝ) := funext fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y - Real.pi / 2) 1 x :=
      (hasDerivAt_id x).sub_const (Real.pi / 2)
    exact hd.deriv
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x - Real.pi / 2) = fun _ : ℝ ↦ (0 : ℝ) :=
    funext fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hm0 : MemLp (fun x : ℝ ↦ x - Real.pi / 2) 2 (volume.restrict (Ioo 0 Real.pi)) :=
    affineFun_memLp
  have hm1 : MemLp (deriv fun x : ℝ ↦ x - Real.pi / 2) 2 (volume.restrict (Ioo 0 Real.pi)) :=
    hd1 ▸ memLp_const (1 : ℝ)
  have hm2 : MemLp (iteratedDeriv 2 fun x : ℝ ↦ x - Real.pi / 2) 2
      (volume.restrict (Ioo 0 Real.pi)) :=
    hd2 ▸ memLp_const (0 : ℝ)
  obtain ⟨Φ, h0, h1, h2⟩ := Wkp.exists_two_of_contDiffOn hf_cd hm0 hm1 hm2
  rw [hd1, ← Wkp.firstOrder_one Φ] at h1
  rw [hd2] at h2
  exact ⟨Φ, h0, h1, h2⟩

/-- Affine function $\varphi(x) = x - \pi / 2$ in $H^2(0, \pi)$ with $\varphi_x \equiv 1 \neq 0$
and $\varphi_{xx} \equiv 0$, violating the homogeneous Neumann boundary condition at $0, \pi$. -/
def errataAffinePhiH2 : Wkp volume domainZeroPi 2 2 := exists_errataAffinePhiH2_spec.choose

private lemma errataAffinePhiH2_value_ae :
    Wkp.value 2 errataAffinePhiH2 =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x : ℝ ↦ x - Real.pi / 2 :=
  exists_errataAffinePhiH2_spec.choose_spec.1

private lemma errataAffinePhiH2_gradient_ae :
    (W1p.gradient (Wkp.firstOrder 1 errataAffinePhiH2) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] fun _ : ℝ ↦ (1 : ℝ) :=
  exists_errataAffinePhiH2_spec.choose_spec.2.1

private lemma errataAffinePhiH2_secondDeriv_ae :
    (fun x ↦ Wkp.iteratedGradient 1 errataAffinePhiH2 x 1) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] fun _ : ℝ ↦ (0 : ℝ) :=
  exists_errataAffinePhiH2_spec.choose_spec.2.2

/-- Weak second derivative of `errataAffinePhiH2` vanishes identically in $L^2(0, \pi)$. -/
theorem secondDerivL_errataAffinePhiH2 : secondDerivL errataAffinePhiH2 = 0 := by
  apply secondDerivL_eq_of_iteratedGradient_ae
  exact errataAffinePhiH2_secondDeriv_ae.trans (Lp.coeFn_zero ℝ 2 _).symm

/-- Endpoint derivative trace of `errataAffinePhiH2` equals $(1, 1) \neq (0, 0)$. -/
theorem trace_deriv_errataAffinePhiH2 :
    W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 errataAffinePhiH2) = (1, 1) := by
  have hrep : W1p.intervalRepresentativeL Real.pi_pos
      (Wkp.derivW1pL 0 Real.pi 2 errataAffinePhiH2) =
      ⟨fun _ : Icc (0 : ℝ) Real.pi ↦ (1 : ℝ), continuous_const⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ _).2
    have hval : (W1p.value (Wkp.derivW1pL 0 Real.pi 2 errataAffinePhiH2) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] fun _ : ℝ ↦ (1 : ℝ) := by
      rw [Wkp.value_derivW1pL, ← Wkp.firstOrder_one]
      exact errataAffinePhiH2_gradient_ae
    filter_upwards [hval] with x hx
    exact hx
  rw [W1p.intervalTraceL_apply, hrep]
  rfl

private theorem errataAffinePhiH2_firstOrder_mem_zeroMean :
    Wkp.firstOrder 1 errataAffinePhiH2 ∈ H1ZeroMean := by
  rw [IntervalSobolev.mem_zeroMeanH1Submodule_iff, Wkp.value_firstOrder 1,
    integral_congr_ae errataAffinePhiH2_value_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ (t - Real.pi / 2) ^ 2 / 2) (x - Real.pi / 2) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ t - Real.pi / 2) 1 x :=
      (hasDerivAt_id x).sub_const (Real.pi / 2)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - Real.pi / 2) ^ 2 / 2)
        (((2 : ℕ) : ℝ) * (x - Real.pi / 2) ^ (2 - 1) * 1 / 2) x :=
      (hlin.pow 2).div_const 2
    have hval : ((2 : ℕ) : ℝ) * (x - Real.pi / 2) ^ (2 - 1) * 1 / 2 = x - Real.pi / 2 := by
      norm_num
    rwa [hval] at hsq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
  ring

/-- Zero-mean affine porosity profile $\varphi(x) = x - \pi / 2$ in $H_*^1(0, \pi)$. -/
def errataAffinePhi : H1ZeroMean :=
  ⟨Wkp.firstOrder 1 errataAffinePhiH2, errataAffinePhiH2_firstOrder_mem_zeroMean⟩

/-- Lower-order Sobolev inclusion of `errataAffinePhiH2` agrees with `errataAffinePhi`. -/
theorem errataAffinePhiH2_lowerOrder :
    Wkp.lowerOrder 1 errataAffinePhiH2 = H1ZeroMean.toW1pL errataAffinePhi := by
  rw [H1ZeroMean.toW1pL_apply]
  exact (Wkp.firstOrder_one errataAffinePhiH2).symm

/-- Weak spatial gradient of `errataAffinePhi` is the constant function $1 \in L^2(0, \pi)$. -/
theorem errataAffinePhi_gradientL :
    H1ZeroMean.gradientL errataAffinePhi =
      Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ) := by
  rw [H1ZeroMean.gradientL_apply]
  change W1p.gradient (Wkp.firstOrder 1 errataAffinePhiH2) = _
  exact Lp.ext (errataAffinePhiH2_gradient_ae.trans
    (Lp.coeFn_const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)).symm)

/-- Squared $L^2(0, \pi)$ norm of `H1ZeroMean.gradientL errataAffinePhi` equals $\pi$. -/
theorem norm_sq_gradientL_errataAffinePhi :
    ‖H1ZeroMean.gradientL errataAffinePhi‖ ^ 2 = Real.pi := by
  rw [errataAffinePhi_gradientL, ← real_inner_self_eq_norm_sq,
    IntervalSobolev.inner_lpConst_left, one_mul, integral_lpConst_one_Ioo_pi]

/-- Zero-mean membership of the fourth component of the unguarded operator image at
`errataAffinePhi`. -/
theorem errataAffine_psiRhs_mem (P : PorousMedium) :
    (-(P.α / P.J)) • secondDerivL errataAffinePhiH2 +
        (P.ξ / P.J) • H1ZeroMean.valueL errataAffinePhi ∈ L2ZeroMean := by
  rw [secondDerivL_errataAffinePhiH2, smul_zero, zero_add, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact Submodule.smul_mem _ (P.ξ / P.J)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (H1ZeroMean.value_mem_zeroMeanL2 errataAffinePhi))

private lemma errata_affine_inner_calc {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (P : PorousMedium)
    {v₁ v₂ u₁ u₂ pv₁ pv₂ pg₁ pg₂ ps₁ ps₂ th₁ th₂ : E₁} {et₁ et₂ : E₂}
    (hv₂ : v₂ = 0) (hu₁ : u₁ = 0) (hpv₁ : pv₁ = -pv₂) (hpg₁ : pg₁ = -pg₂)
    (hpg₂ : ‖pg₂‖ ^ 2 = Real.pi) (hps₁ : ps₁ = (P.ξ / P.J) • pv₂) (hps₂ : ps₂ = pv₂)
    (hu₂ : u₂ = 0) (hth₂ : th₂ = 0) (het₁ : et₁ = 0) :
    P.ρ * ⟪v₁, v₂⟫_ℝ + P.μ * ⟪u₁, u₂⟫_ℝ +
        P.ξ * ⟪pv₁, pv₂⟫_ℝ + P.α * ⟪pg₁, pg₂⟫_ℝ + P.J * ⟪ps₁, ps₂⟫_ℝ +
        P.b * ⟪pv₁, u₂⟫_ℝ + P.b * ⟪u₁, pv₂⟫_ℝ +
        P.c * ⟪th₁, th₂⟫_ℝ + ⟪et₁, et₂⟫_ℝ =
      -P.α * Real.pi := by
  subst hv₂ hu₁ hpv₁ hpg₁ hps₁ hps₂ hu₂ hth₂ het₁
  simp only [inner_zero_right, inner_zero_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hpg₂]
  have hJ : P.J ≠ 0 := P.hJ.ne'
  field_simp [hJ]
  ring

/-- Necessity of the homogeneous Neumann boundary condition $\varphi_x(0) = \varphi_x(\pi) = 0$
for monotonicity of the porous thermoelastic operator: for $\varphi(x) = x - \pi / 2 \in
H^2(0, \pi) \cap H_*^1(0, \pi)$ (which has $\varphi_x(0) = \varphi_x(\pi) = 1 \neq 0$ and
$\varphi_{xx} = 0$) and $\psi = \varphi \in H_*^1(0, \pi)$ (so $U = (0, 0, \varphi, \psi, 0, 0)$
satisfies every domain condition except the Neumann trace), the unguarded operator image
$\mathcal{A}_{\mathrm{ung}} U$ satisfies
$\langle \mathcal{A}_{\mathrm{ung}} U, U \rangle_{\mathcal{H}} = -\alpha \pi < 0$. -/
theorem errata_neumann_bc_monotonicity_counterexample (P : PorousMedium) (K : MemoryKernel) :
    let Φ₂ := errataAffinePhiH2
    let φ := errataAffinePhi
    let U : EnergySpace P K := ⟨0, 0, φ, H1ZeroMean.valueZeroMeanL φ, 0, 0⟩
    let AU : EnergySpace P K :=
      ⟨0, -(P.b / P.ρ) • H1ZeroMean.gradientL φ, -φ,
        ⟨(-(P.α / P.J)) • secondDerivL Φ₂ + (P.ξ / P.J) • H1ZeroMean.valueL φ,
          errataAffine_psiRhs_mem P⟩,
        (P.β / P.c) • H1ZeroMean.gradientL φ, 0⟩
    Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL φ ∧
      W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) = (1, 1) ∧
      W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) ≠ 0 ∧
      secondDerivL Φ₂ = 0 ∧
      ⟪AU, U⟫_ℝ = -P.α * Real.pi ∧
      ⟪AU, U⟫_ℝ < 0 ∧
      ¬ (0 ≤ ⟪AU, U⟫_ℝ) := by
  intro Φ₂ φ U AU
  have htr : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) = (1, 1) :=
    trace_deriv_errataAffinePhiH2
  have htr_ne : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) ≠ 0 := by
    rw [htr]
    intro h0
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h0
    norm_num at h1
  have hpsi_coe : (AU.psi : L2ZeroPi) = (P.ξ / P.J) • H1ZeroMean.valueL φ := by
    change (-(P.α / P.J)) • secondDerivL Φ₂ + (P.ξ / P.J) • H1ZeroMean.valueL φ = _
    rw [secondDerivL_errataAffinePhiH2, smul_zero, zero_add]
  have hinner : ⟪AU, U⟫_ℝ = -P.α * Real.pi :=
    (EnergySpace.inner_eq AU U).trans
      (errata_affine_inner_calc P rfl DirichletH1.gradientL.map_zero
        (H1ZeroMean.valueL.map_neg φ) (H1ZeroMean.gradientL.map_neg φ)
        norm_sq_gradientL_errataAffinePhi hpsi_coe (H1ZeroMean.coe_valueZeroMeanL φ)
        DirichletH1.gradientL.map_zero rfl rfl)
  have hneg : ⟪AU, U⟫_ℝ < 0 := by
    rw [hinner]
    nlinarith [P.hα, Real.pi_pos]
  exact ⟨errataAffinePhiH2_lowerOrder, htr, htr_ne, secondDerivL_errataAffinePhiH2, hinner,
    hneg, not_le.2 hneg⟩

/-! ### Section 3: Strict Inequality in the Second Multiplier Estimate (Item 4) -/

/-- Initial domain state $U_0 = (0, 0, 0, \cos x, 0, 0)$ in `EnergySpace P K` for the strict
inequality witness in the second multiplier estimate. -/
def errataMultiplierF2Init (P : PorousMedium) (K : MemoryKernel) : EnergySpace P K where
  u := 0
  v := 0
  phi := 0
  psi := H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl)
  theta := 0
  eta := 0

/-- Definitional formula for `errataMultiplierF2Init`. -/
theorem errataMultiplierF2Init_def (P : PorousMedium) (K : MemoryKernel) :
    errataMultiplierF2Init P K =
      { u := 0
        v := 0
        phi := 0
        psi := H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl)
        theta := 0
        eta := 0 } := by
  rfl

/-- Membership of `errataMultiplierF2Init P K` in `(systemOperator P K).domain`. -/
theorem errataMultiplierF2Init_mem_domain (P : PorousMedium) (K : MemoryKernel) :
    errataMultiplierF2Init P K ∈ (systemOperator P K).domain := by
  refine mem_systemDomain_of_witnesses
    0 (by rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero,
      errataMultiplierF2Init_def, map_zero])
    0 (by rw [errataMultiplierF2Init_def, map_zero])
    0 (by rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero,
      errataMultiplierF2Init_def, map_zero])
    (by rw [map_zero, map_zero])
    (cosMode 1 le_rfl) rfl
    0 (by rw [errataMultiplierF2Init_def, map_zero])
    (historyShiftOp K).domain.zero_mem
    0 (by rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero,
      errataMultiplierF2Init_def, map_zero, map_zero])

/-- Right-hand side expression of the second multiplier estimate evaluated at a phase-space state
`U` with arbitrary real parameters `M` and `ε₂`. -/
def errataMultiplierF2Rhs (P : PorousMedium) (K : MemoryKernel) (M ε₂ : ℝ)
    (U : EnergySpace P K) : ℝ :=
  -(P.J / 2) * ‖(U.psi : L2ZeroPi)‖ ^ 2 -
    M * (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL (U.eta s)‖ ^ 2) +
    M * (1 + 1 / ε₂) * ‖U.theta‖ ^ 2 +
    ε₂ * ‖Real.sqrt P.μ • DirichletH1.gradientL U.u +
        (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi‖ ^ 2 +
    ε₂ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
    ε₂ * ‖H1ZeroMean.gradientL U.phi‖ ^ 2

/-- Definitional formula for `errataMultiplierF2Rhs`. -/
theorem errataMultiplierF2Rhs_def (P : PorousMedium) (K : MemoryKernel) (M ε₂ : ℝ)
    (U : EnergySpace P K) :
    errataMultiplierF2Rhs P K M ε₂ U =
      -(P.J / 2) * ‖(U.psi : L2ZeroPi)‖ ^ 2 -
        M * (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL (U.eta s)‖ ^ 2) +
        M * (1 + 1 / ε₂) * ‖U.theta‖ ^ 2 +
        ε₂ * ‖Real.sqrt P.μ • DirichletH1.gradientL U.u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi‖ ^ 2 +
        ε₂ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
        ε₂ * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 := by
  rfl

/-- Evaluation of `errataMultiplierF2Rhs` at `errataMultiplierF2Init P K`: all spatial and
past-history terms vanish except `-(J / 2) * ‖cosL2 1‖ ^ 2 = -J * π / 4`. -/
theorem errataMultiplierF2Rhs_init (P : PorousMedium) (K : MemoryKernel) (M ε₂ : ℝ) :
    errataMultiplierF2Rhs P K M ε₂ (errataMultiplierF2Init P K) = -P.J * Real.pi / 4 := by
  let U₀ := errataMultiplierF2Init P K
  have heta_int :
      (∫ s in Ioi (0 : ℝ), K.κ' s * ‖DirichletH1.gradientL (U₀.eta s)‖ ^ 2) = 0 := by
    have hzero_ae :
        ((U₀.eta : HistorySpace K) : ℝ → DirichletH1) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun _ ↦ (0 : DirichletH1) :=
      K.toIsWeightedHistoryKernel.ae_iff.mp (Lp.coeFn_zero DirichletH1 2 _)
    have hcongr :
        (∫ s in Ioi (0 : ℝ), K.κ' s * ‖DirichletH1.gradientL (U₀.eta s)‖ ^ 2) =
          ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hzero_ae] with s hs
      rw [hs, DirichletH1.gradientL.map_zero, norm_zero (E := L2ZeroPi),
        zero_pow two_ne_zero, mul_zero]
    rw [hcongr, integral_zero]
  have hpsi_sq : ‖(U₀.psi : L2ZeroPi)‖ ^ 2 = Real.pi / 2 := by
    change ‖(H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl) : L2ZeroPi)‖ ^ 2 = Real.pi / 2
    rw [H1ZeroMean.coe_valueZeroMeanL, cosMode_valueL, norm_cosL2_sq le_rfl]
  have hth_sq : ‖U₀.theta‖ ^ 2 = 0 := by
    change ‖(0 : L2ZeroPi)‖ ^ 2 = 0
    rw [norm_zero, zero_pow two_ne_zero]
  have hpv_sq : ‖H1ZeroMean.valueL U₀.phi‖ ^ 2 = 0 := by
    change ‖H1ZeroMean.valueL 0‖ ^ 2 = 0
    rw [H1ZeroMean.valueL.map_zero, norm_zero, zero_pow two_ne_zero]
  have hpg_sq : ‖H1ZeroMean.gradientL U₀.phi‖ ^ 2 = 0 := by
    change ‖H1ZeroMean.gradientL 0‖ ^ 2 = 0
    rw [H1ZeroMean.gradientL.map_zero, norm_zero, zero_pow two_ne_zero]
  have hcomb_sq :
      ‖Real.sqrt P.μ • DirichletH1.gradientL U₀.u +
          (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U₀.phi‖ ^ 2 = 0 := by
    have hcomb0 :
        Real.sqrt P.μ • DirichletH1.gradientL U₀.u +
          (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U₀.phi = 0 := by
      change Real.sqrt P.μ • DirichletH1.gradientL 0 +
          (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL 0 = 0
      rw [DirichletH1.gradientL.map_zero, H1ZeroMean.valueL.map_zero, smul_zero, smul_zero,
        add_zero]
    rw [hcomb0, norm_zero, zero_pow two_ne_zero]
  have hlin : ∀ {a b c d e f : ℝ},
      a = Real.pi / 2 → b = 0 → c = 0 → d = 0 → e = 0 → f = 0 →
      -(P.J / 2) * a - M * b + M * (1 + 1 / ε₂) * c + ε₂ * d + ε₂ * e + ε₂ * f =
        -P.J * Real.pi / 4 := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    ring
  exact (errataMultiplierF2Rhs_def P K M ε₂ U₀).trans
    (hlin hpsi_sq heta_int hth_sq hcomb_sq hpv_sq hpg_sq)

private lemma errata_f2_deriv_val (P : PorousMedium) {th0 dprim g y0 : L2ZeroPi}
    (hth0 : th0 = 0) (hy0 : y0 = DirichletH1.valueL (zeroMeanPrimitiveL
      (H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl))))
    (hgp : ⟪g, DirichletH1.valueL (zeroMeanPrimitiveL
      (H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl)))⟫_ℝ = -(Real.pi / 2)) :
    -(P.c * P.J / P.β) * (⟪th0, dprim⟫_ℝ + ⟪-(P.β / P.c) • g, y0⟫_ℝ) = -P.J * Real.pi / 2 := by
  rw [hth0, hy0, inner_zero_left, zero_add, real_inner_smul_left, hgp]
  have hc : P.c ≠ 0 := P.hc.ne'
  have hβ : P.β ≠ 0 := P.hβ
  field_simp [hc, hβ]

/-- Counterexample for the equality sign in the second multiplier estimate: along the classical
trajectory starting at $U_0 = (0, 0, 0, \cos x, 0, 0) \in D(\mathcal{A})$, the functional
$F_2(t) = -(c J / \beta) \langle \theta(t), \int_0^x \psi(t, y)\,dy \rangle_{L^2}$ has right
derivative $-J \pi / 2$ at $t = 0$, whereas for every $M, \varepsilon_2 \in \mathbb{R}$ the
right-hand side `errataMultiplierF2Rhs P K M ε₂ U₀` equals $-J \pi / 4 > -J \pi / 2$. -/
theorem errata_multiplierF2_equality_counterexample (P : PorousMedium) (K : MemoryKernel) :
    let U₀ : EnergySpace P K := ⟨0, 0, 0, H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl), 0, 0⟩
    U₀ ∈ (systemOperator P K).domain ∧
      let U := fun t ↦
        (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀
      HasDerivWithinAt
          (fun t ↦ -(P.c * P.J / P.β) *
            ⟪(U t).theta, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ)
          (-P.J * Real.pi / 2) (Ici 0) 0 ∧
      ∀ M ε₂ : ℝ,
        errataMultiplierF2Rhs P K M ε₂ U₀ = -P.J * Real.pi / 4 ∧
        -P.J * Real.pi / 2 < errataMultiplierF2Rhs P K M ε₂ U₀ ∧
        -P.J * Real.pi / 2 ≠ errataMultiplierF2Rhs P K M ε₂ U₀ := by
  intro U₀
  have hU₀_eq : U₀ = errataMultiplierF2Init P K := rfl
  have hU₀ : U₀ ∈ (systemOperator P K).domain :=
    hU₀_eq ▸ errataMultiplierF2Init_mem_domain P K
  refine ⟨hU₀, ?_⟩
  intro U
  have hU0_apply : U 0 = U₀ := (well_posedness_classical P K hU₀).2.1
  have hDom0 : solutionDomainElem P K hU₀ 0 = ⟨U₀, hU₀⟩ :=
    Subtype.ext ((coe_solutionDomainElem P K hU₀ 0).trans hU0_apply)
  have hPsi0 : domPsi1 P K (solutionDomainElem P K hU₀ 0) = cosMode 1 le_rfl := by
    rw [hDom0]
    exact domPsi1_eq_of_valueZeroMeanL P K rfl
  have hW20 : domW2 P K (solutionDomainElem P K hU₀ 0) = 0 := by
    rw [hDom0]
    refine domW2_eq_of_lowerOrder P K ?_
    change Wkp.lowerOrder 1 (0 : Wkp volume domainZeroPi 2 2) =
      DirichletH1.toW1pL (historyIntegralL K 0)
    rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero, map_zero, map_zero]
  have hWxx0 : domWxx P K (solutionDomainElem P K hU₀ 0) = 0 := by
    rw [domWxx_def, hW20, map_zero]
  have hd_theta :
      HasDerivWithinAt (fun t ↦ (U t).theta)
        (-(P.β / P.c) • H1ZeroMean.gradientL (cosMode 1 le_rfl)) (Ici 0) 0 := by
    have hd := hasDerivWithinAt_solution_theta P K hU₀ (le_rfl : (0 : ℝ) ≤ 0)
    change HasDerivWithinAt (fun t ↦ (U t).theta)
      (-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K (solutionDomainElem P K hU₀ 0)) +
        (1 / P.c) • domWxx P K (solutionDomainElem P K hU₀ 0)) (Ici 0) 0 at hd
    rwa [hPsi0, hWxx0, smul_zero, add_zero] at hd
  have hd_prim := hasDerivWithinAt_solution_primitive_psi_valueL P K hU₀ (le_rfl : (0 : ℝ) ≤ 0)
  have hd_inner := (HasDerivWithinAt.inner ℝ hd_theta hd_prim).const_mul (-(P.c * P.J / P.β))
  have hgrad_prim :
      ⟪H1ZeroMean.gradientL (cosMode 1 le_rfl),
          DirichletH1.valueL
            (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl)))⟫_ℝ =
        -(Real.pi / 2) := by
    rw [H1ZeroMean.gradientL_apply, inner_gradient_valueL_zeroMeanPrimitiveL,
      H1ZeroMean.coe_valueZeroMeanL, ← H1ZeroMean.valueL_apply, cosMode_valueL,
      real_inner_self_eq_norm_sq, norm_cosL2_sq le_rfl]
  have hth0 : (U 0).theta = 0 := congrArg EnergySpace.theta hU0_apply
  have hy0 :
      DirichletH1.valueL (zeroMeanPrimitiveL (U 0).psi) =
        DirichletH1.valueL (zeroMeanPrimitiveL
          (H1ZeroMean.valueZeroMeanL (cosMode 1 le_rfl))) :=
    congrArg (fun V : EnergySpace P K ↦ DirichletH1.valueL (zeroMeanPrimitiveL V.psi)) hU0_apply
  have hval : ∀ dprim : L2ZeroPi,
      -(P.c * P.J / P.β) *
          (⟪(U 0).theta, dprim⟫_ℝ +
            ⟪-(P.β / P.c) • H1ZeroMean.gradientL (cosMode 1 le_rfl),
              DirichletH1.valueL (zeroMeanPrimitiveL (U 0).psi)⟫_ℝ) =
        -P.J * Real.pi / 2 :=
    fun dprim ↦ errata_f2_deriv_val P (dprim := dprim) hth0 hy0 hgrad_prim
  refine ⟨by rwa [hval] at hd_inner, fun M ε₂ ↦ ?_⟩
  have hrhs : errataMultiplierF2Rhs P K M ε₂ U₀ = -P.J * Real.pi / 4 :=
    hU₀_eq ▸ errataMultiplierF2Rhs_init P K M ε₂
  have hlt : -P.J * Real.pi / 2 < errataMultiplierF2Rhs P K M ε₂ U₀ := by
    rw [hrhs]
    nlinarith [P.hJ, Real.pi_pos]
  exact ⟨hrhs, hlt, hlt.ne⟩

/-! ### Section 4: Spatial-Mean Normalization Factor $1 / \pi$ (Item 5) -/

/-- Counterexample for the unnormalized spatial-mean subtraction: for the constant initial profile
$\varphi_0 = 1 \in L^2(0, \pi)$, subtracting the unnormalized integral $\int_0^\pi \varphi_0(x)\,dx
= \pi$ yields spatial integral $\pi (1 - \pi) < 0$ (hence $\neq 0$), whereas subtracting
`spatialMeanMode P (∫ x in Ioo 0 Real.pi, φ₀ x) 0 0` ($= \frac{1}{\pi} \int_0^\pi \varphi_0$)
produces spatial integral $0$. -/
theorem errata_spatialMean_unnormalized_counterexample (P : PorousMedium) :
    let φ₀ : L2ZeroPi := Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)
    (∫ x in Ioo 0 Real.pi, (φ₀ x - ∫ y in Ioo 0 Real.pi, φ₀ y)) = Real.pi * (1 - Real.pi) ∧
      Real.pi * (1 - Real.pi) ≠ 0 ∧
      (∫ x in Ioo 0 Real.pi,
          (φ₀ x - spatialMeanMode P (∫ y in Ioo 0 Real.pi, φ₀ y) 0 0)) = 0 := by
  intro φ₀
  have hfin : volume (Ioo (0 : ℝ) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hint_φ₀ : IntegrableOn (φ₀ : ℝ → ℝ) (Ioo 0 Real.pi) volume :=
    (Lp.memLp φ₀).integrable one_le_two
  have hval_φ₀ : (∫ y in Ioo 0 Real.pi, φ₀ y) = Real.pi := integral_lpConst_one_Ioo_pi
  have hunnorm :
      (∫ x in Ioo 0 Real.pi, (φ₀ x - ∫ y in Ioo 0 Real.pi, φ₀ y)) = Real.pi * (1 - Real.pi) := by
    rw [integral_sub hint_φ₀ (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, hval_φ₀]
    ring
  have hne : Real.pi * (1 - Real.pi) ≠ 0 := by
    have hlt : Real.pi * (1 - Real.pi) < 0 := by nlinarith [Real.pi_gt_three]
    exact hlt.ne
  have hnorm :
      (∫ x in Ioo 0 Real.pi,
          (φ₀ x - spatialMeanMode P (∫ y in Ioo 0 Real.pi, φ₀ y) 0 0)) = 0 :=
    integral_sub_spatialMeanMode_zero P hint_φ₀ 0
  exact ⟨hunnorm, hne, hnorm⟩

end Papers.arxiv_2307_04697

end
