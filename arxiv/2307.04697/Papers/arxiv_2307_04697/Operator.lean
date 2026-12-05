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

public import PaperLib.Analysis.Semigroups.WeightedHistory.Shift
public import Papers.arxiv_2307_04697.EnergySpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# History Shift Operator, Porous Thermoelastic Generator, Monotonicity, and Eigenmodes

Unbounded history shift-dissipation operator $T \eta = -\eta_s$ on $\mathcal{V}$, weak second
derivative operator on $H^2(0, \pi)$, domain $D(\mathcal{A})$ and unbounded porous thermoelastic
evolution operator $\mathcal{A}$ on $\mathcal{H}$, monotonicity identity $\langle \mathcal{A} U, U
\rangle_{\mathcal{H}} = -\langle T \eta, \eta \rangle_{\mathcal{V}} \ge 0$, and Dirichlet/Neumann
trigonometric eigenmodes on $(0, \pi)$ for Ahmima and Fareh (`arXiv:2307.04697`, Section 3),
formalized under standard Lean axioms.

## Main declarations

* History shift operator $T$ and Lemma `\ref{L1}` (`\eqref{FF}`, `\eqref{F}`): `historyShiftOp`,
  `integrableOn_κ'_norm_gradient_sq`, `inner_historyShiftOp_self`,
  `inner_historyShiftOp_self_nonpos`, `historyShiftOp_coercive`, `historyIntegralL_historyShiftOp`,
  `norm_gradient_integral_κ'_sq_le`, `norm_value_integral_κ'_sq_le`.
* Second-order spatial derivative on $(0, \pi)$: `secondDerivL`, `inner_secondDerivL_dirichlet`,
  `inner_secondDerivL_of_trace_deriv_eq_zero`,
  `secondDerivL_mem_zeroMeanL2_of_trace_deriv_eq_zero`.
* Generator domain $D(\mathcal{A})$ and canonical regularity extractors: `InSystemDomain`,
  `systemDomain`, `domU2`, `domV1`, `domPhi2`, `domPsi1`, `domTheta1`, `domEta`, `domW2`,
  `domUxx`, `domPhixx`, `domWxx`, `inner_domUxx_dirichlet`, `inner_domPhixx_h1`,
  `inner_domPhixx_zeroMean`, `inner_domPhixx_dirichlet`, `inner_domWxx_dirichlet`,
  `mem_systemDomain_of_witnesses`.
* Porous thermoelastic operator $\mathcal{A}$ (`\eqref{8}`) and Lemma `\ref{L2}`:
  `systemOperator`, component `@[simp]` lemmas, `systemOperator_apply_of_witnesses`,
  `inner_systemOperator_self`, `systemOperator_monotone`.
* Dirichlet and Neumann Fourier modes on $(0, \pi)$: `sinL2`, `cosL2`, `cosZeroMeanL2`, `sinMode`,
  `sinModeH2`, `cosMode`, `cosModeH2`, and exact $L^2(0, \pi)$ norm-square formulas.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 3, `\eqref{7}`–`\eqref{8}`: `InSystemDomain`, `systemDomain`, `systemOperator`.
* Section 3, Lemma `\ref{L1}` (`\eqref{FF}`, `\eqref{F}`): `historyShiftOp`,
  `inner_historyShiftOp_self`, `historyShiftOp_coercive`.
* Section 3, Lemma `\ref{L2}`: `inner_systemOperator_self`, `systemOperator_monotone`.

## Formalization Notes

* In Section 3 (`\eqref{8}`), the fourth and fifth rows omit the spatial-derivative subscript $x$
  on $\frac{\beta}{J} \theta_x$ and $\frac{\beta}{c} \psi_x$ from `\eqref{1}`, and the display of
  $D(\mathcal{A})$ omits the homogeneous Neumann boundary condition $\phi_x(0) = \phi_x(\pi) = 0$
  from `\eqref{3}`; `InSystemDomain` and `systemOperator` include both the Neumann trace condition
  on $\phi \in H^2(0, \pi) \cap H_*^1(0, \pi)$ and the spatial derivatives $\theta_x, \psi_x$
  required for zero-mean compatibility and anti-symmetric thermal–porous cancellation in Lemma
  `\ref{L2}`.
* In Lemma `\ref{L1}` (`\eqref{FF}`), the statement prints a leading minus sign $-\frac{1}{2}
  \int_0^\infty \kappa'(s) \|\eta_x(s)\|^2\,ds$ (which would make $\langle T \eta, \eta
  \rangle_{\mathcal{V}} \ge 0$ since $\kappa' \le 0$), whereas the proof of Lemma `\ref{L1}` and
  Remark `\ref{e2}` derive $+\frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_x(s)\|^2\,ds \le 0$;
  `inner_historyShiftOp_self` proves the exact identity with $+\frac{1}{2}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: History Shift Operator $T \eta = -\eta_s$ and Lemma `\ref{L1}` -/

/-- Unbounded linear shift-dissipation operator $T \eta = -\eta_s$ on the past-history space
$\mathcal{V} = L^2_\kappa((0, \infty); H_0^1(0, \pi))$ with vanishing trace at $s = 0$. -/
abbrev historyShiftOp (K : MemoryKernel) : HistorySpace K →ₗ.[ℝ] HistorySpace K :=
  WeightedHistory.historyShiftOp DirichletH1 K.toIsWeightedHistoryKernel

/-- Definitional formula for `historyShiftOp`. -/
theorem historyShiftOp_def (K : MemoryKernel) :
    historyShiftOp K = WeightedHistory.historyShiftOp DirichletH1 K.toIsWeightedHistoryKernel := by
  rfl

/-- Domain of `historyShiftOp K` as `WeightedHistory.historyShiftDomain`. -/
@[simp]
theorem historyShiftOp_domain (K : MemoryKernel) :
    (historyShiftOp K).domain =
      WeightedHistory.historyShiftDomain DirichletH1 K.toIsWeightedHistoryKernel := by
  rfl

/-- Characterization of membership in `(historyShiftOp K).domain` via `HasHistoryShiftDeriv`. -/
theorem mem_historyShiftOp_domain_iff (K : MemoryKernel) (η : HistorySpace K) :
    η ∈ (historyShiftOp K).domain ↔
      ∃ η', WeightedHistory.HasHistoryShiftDeriv K.toIsWeightedHistoryKernel η η' := by
  rfl

/-- Evaluation of `historyShiftOp K` on an explicit `HasHistoryShiftDeriv` witness. -/
theorem historyShiftOp_apply_of_hasHistoryShiftDeriv (K : MemoryKernel)
    {η η' : HistorySpace K}
    (h : WeightedHistory.HasHistoryShiftDeriv K.toIsWeightedHistoryKernel η η') :
    historyShiftOp K ⟨η, ⟨η', h⟩⟩ = -η' :=
  WeightedHistory.historyShiftOp_apply_of_hasHistoryShiftDeriv K.toIsWeightedHistoryKernel h

/-- Integrability of $s \mapsto \kappa'(s) \|\eta_x(s)\|_{L^2(0, \pi)}^2$ on $(0, \infty)$ for
$\eta \in D(T)$. -/
theorem integrableOn_κ'_norm_gradient_sq (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    IntegrableOn (fun s ↦ K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2)
      (Ioi 0) volume := by
  have hint := (WeightedHistory.inner_historyShiftOp_self K.toIsExponentialDampingKernel η).1
  refine hint.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [DirichletH1.norm_sq_eq]

/-- Integrability of $s \mapsto (-\kappa'(s)) \|\eta_x(s)\|_{L^2(0, \pi)}^2$ on $(0, \infty)$ for
$\eta \in D(T)$. -/
theorem integrableOn_neg_κ'_norm_gradient_sq (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    IntegrableOn (fun s ↦ (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2)
      (Ioi 0) volume :=
  (integrableOn_κ'_norm_gradient_sq K η).neg.congr_fun
    (fun s _ ↦ (neg_mul (K.κ' s) _).symm) measurableSet_Ioi

/-- **Lemma `\ref{L1}` (`\eqref{FF}`, sign-corrected):** for every $\eta \in D(T)$,
$\langle T \eta, \eta \rangle_{\mathcal{V}} =
\frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_x(s)\|_{L^2(0, \pi)}^2\,ds$. -/
theorem inner_historyShiftOp_self (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    ⟪historyShiftOp K η, (η : HistorySpace K)⟫_ℝ =
      (1 / 2 : ℝ) *
        ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  rw [(WeightedHistory.inner_historyShiftOp_self K.toIsExponentialDampingKernel η).2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.norm_sq_eq]

/-- **Lemma `\ref{L1}` (`\eqref{F}`):** coercivity of the kernel-derivative dissipation integral,
$\delta \|\eta\|_{\mathcal{V}}^2 \le -\int_0^\infty \kappa'(s) \|\eta_x(s)\|_{L^2(0, \pi)}^2\,ds$.
-/
theorem historyShiftOp_coercive (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    K.δ * ‖(η : HistorySpace K)‖ ^ 2 ≤
      -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  have h := WeightedHistory.historyShiftOp_dissipative_bound K.toIsExponentialDampingKernel η
  refine h.trans_eq ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.norm_sq_eq]

/-- Nonpositivity $\langle T \eta, \eta \rangle_{\mathcal{V}} \le 0$ for every $\eta \in D(T)$. -/
theorem inner_historyShiftOp_self_nonpos (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    ⟪historyShiftOp K η, (η : HistorySpace K)⟫_ℝ ≤ 0 := by
  rw [inner_historyShiftOp_self]
  have hle := historyShiftOp_coercive K η
  have hnn : 0 ≤ K.δ * ‖(η : HistorySpace K)‖ ^ 2 := mul_nonneg K.hδ.le (sq_nonneg _)
  linarith

/-- Bochner integrability of $s \mapsto \kappa'(s) \cdot \eta(s)$ in `DirichletH1` on $(0, \infty)$
for $\eta \in D(T)$. -/
theorem integrableOn_κ'_smul_of_mem_historyShiftOp (K : MemoryKernel)
    (η : (historyShiftOp K).domain) :
    IntegrableOn (fun s ↦ K.κ' s • ((η : HistorySpace K) s)) (Ioi 0) volume :=
  WeightedHistory.integrableOn_κ'_smul_of_mem_historyShiftDomain
    K.toIsExponentialDampingKernel η

/-- Bochner integrability of $s \mapsto \kappa'(s) \cdot \eta_x(s)$ in $L^2(0, \pi)$ on
$(0, \infty)$ for $\eta \in D(T)$. -/
theorem integrableOn_κ'_smul_gradient_of_mem_historyShiftOp (K : MemoryKernel)
    (η : (historyShiftOp K).domain) :
    IntegrableOn (fun s ↦ K.κ' s • DirichletH1.gradientL ((η : HistorySpace K) s))
      (Ioi 0) volume := by
  have h : IntegrableOn (fun s ↦ DirichletH1.gradientL (K.κ' s • ((η : HistorySpace K) s)))
      (Ioi 0) volume :=
    DirichletH1.gradientL.integrable_comp (integrableOn_κ'_smul_of_mem_historyShiftOp K η)
  refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  exact map_smul DirichletH1.gradientL (K.κ' s) ((η : HistorySpace K) s)

/-- Integration by parts in $s$ on $D(T)$:
$\int_0^\infty \kappa(s) (T \eta)(s)\,ds = \int_0^\infty \kappa'(s) \eta(s)\,ds$ in `DirichletH1`.
-/
theorem historyIntegralL_historyShiftOp (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    historyIntegralL K (historyShiftOp K η) =
      ∫ s in Ioi 0, K.κ' s • ((η : HistorySpace K) s) := by
  rw [historyIntegralL_def]
  exact WeightedHistory.weightedHistoryIntegralL_historyShiftOp
    K.toIsExponentialDampingKernel η

/-- Spatial weak gradient of `historyIntegralL K (historyShiftOp K η)` as an $L^2(0, \pi)$ Bochner
integral $\int_0^\infty \kappa'(s) \eta_x(s)\,ds$. -/
theorem gradientL_historyIntegralL_historyShiftOp (K : MemoryKernel)
    (η : (historyShiftOp K).domain) :
    DirichletH1.gradientL (historyIntegralL K (historyShiftOp K η)) =
      ∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((η : HistorySpace K) s) := by
  rw [historyIntegralL_historyShiftOp]
  have hint := integrableOn_κ'_smul_of_mem_historyShiftOp K η
  rw [← DirichletH1.gradientL.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact map_smul DirichletH1.gradientL (K.κ' s) ((η : HistorySpace K) s)

/-- Cauchy–Schwarz bound in `DirichletH1` for $\int_0^\infty \kappa'(s) \eta(s)\,ds$:
$\|\int_0^\infty \kappa'(s) \eta(s)\,ds\|_{H_0^1}^2 \le \kappa(0) \int_0^\infty (-\kappa'(s))
\|\eta_x(s)\|_{L^2}^2\,ds$. -/
theorem norm_integral_κ'_smul_sq_le (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    ‖∫ s in Ioi 0, K.κ' s • ((η : HistorySpace K) s)‖ ^ 2 ≤
      K.κ 0 * ∫ s in Ioi 0, (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  have h := WeightedHistory.norm_integral_κ'_smul_sq_le K.toIsExponentialDampingKernel η
  refine h.trans_eq ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.norm_sq_eq]

/-- Cauchy–Schwarz bound in $L^2(0, \pi)$ for $\int_0^\infty \kappa'(s) \eta_x(s)\,ds$:
$\|\int_0^\infty \kappa'(s) \eta_x(s)\,ds\|_{L^2}^2 \le \kappa(0) \int_0^\infty (-\kappa'(s))
\|\eta_x(s)\|_{L^2}^2\,ds$. -/
theorem norm_gradient_integral_κ'_sq_le (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    ‖∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 ≤
      K.κ 0 * ∫ s in Ioi 0, (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  have heq : ∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((η : HistorySpace K) s) =
      DirichletH1.gradientL (∫ s in Ioi 0, K.κ' s • ((η : HistorySpace K) s)) := by
    rw [← DirichletH1.gradientL.integral_comp_comm
      (integrableOn_κ'_smul_of_mem_historyShiftOp K η)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    exact (map_smul DirichletH1.gradientL (K.κ' s) ((η : HistorySpace K) s)).symm
  rw [heq, ← DirichletH1.norm_sq_eq]
  exact norm_integral_κ'_smul_sq_le K η

/-- Combined Poincaré and Cauchy–Schwarz bound in $L^2(0, \pi)$ for
$\int_0^\infty \kappa'(s) \eta(s)\,ds$:
$\|\int_0^\infty \kappa'(s) \eta(s)\,ds\|_{L^2}^2 \le \pi^2 \kappa(0) \int_0^\infty (-\kappa'(s))
\|\eta_x(s)\|_{L^2}^2\,ds$. -/
theorem norm_value_integral_κ'_sq_le (K : MemoryKernel) (η : (historyShiftOp K).domain) :
    ‖∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((η : HistorySpace K) s)‖ ^ 2 ≤
      Real.pi ^ 2 * K.κ 0 *
        ∫ s in Ioi 0, (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  have heq : ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((η : HistorySpace K) s) =
      DirichletH1.valueL (∫ s in Ioi 0, K.κ' s • ((η : HistorySpace K) s)) := by
    rw [← DirichletH1.valueL.integral_comp_comm
      (integrableOn_κ'_smul_of_mem_historyShiftOp K η)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    exact (map_smul DirichletH1.valueL (K.κ' s) ((η : HistorySpace K) s)).symm
  rw [heq]
  have hpoinc := pow_le_pow_left₀ (norm_nonneg _)
    (DirichletH1.norm_value_le (∫ s in Ioi 0, K.κ' s • ((η : HistorySpace K) s))) 2
  rw [mul_pow] at hpoinc
  have hcs := mul_le_mul_of_nonneg_left (norm_integral_κ'_smul_sq_le K η) (sq_nonneg Real.pi)
  linarith

/-! ### Section 2: Weak Second-Derivative Operator on $H^2(0, \pi)$ -/

/-- Continuous linear weak second-derivative operator $H^2(0, \pi) \to L^2(0, \pi)$. -/
def secondDerivL : Wkp volume domainZeroPi 2 2 →L[ℝ] L2ZeroPi :=
  W1p.gradientL.comp (Wkp.derivW1pL 0 Real.pi 2)

/-- Definitional formula for `secondDerivL`. -/
theorem secondDerivL_def : secondDerivL = W1p.gradientL.comp (Wkp.derivW1pL 0 Real.pi 2) := by
  rfl

/-- Evaluation of `secondDerivL` as `W1p.gradient (Wkp.derivW1pL 0 Real.pi 2 U)`. -/
theorem secondDerivL_apply (U : Wkp volume domainZeroPi 2 2) :
    secondDerivL U = W1p.gradient (Wkp.derivW1pL 0 Real.pi 2 U) := by
  rw [secondDerivL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]

/-- Almost-everywhere agreement of `secondDerivL U` with `x ↦ Wkp.iteratedGradient 1 U x 1`. -/
theorem secondDerivL_ae (U : Wkp volume domainZeroPi 2 2) :
    (secondDerivL U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ Wkp.iteratedGradient 1 U x 1 := by
  rw [secondDerivL_apply]
  exact Wkp.gradient_derivW1pL_ae U

/-- Identification of `secondDerivL U` from an almost-everywhere formula for
`x ↦ Wkp.iteratedGradient 1 U x 1`. -/
theorem secondDerivL_eq_of_iteratedGradient_ae {U : Wkp volume domainZeroPi 2 2} {g : L2ZeroPi}
    (hg : (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      (g : ℝ → ℝ)) :
    secondDerivL U = g :=
  Lp.ext ((secondDerivL_ae U).trans hg)

/-- Second-order integration by parts against a Dirichlet test function $v \in H_0^1(0, \pi)$:
$\langle U_{xx}, v \rangle_{L^2} = -\langle U_x, v_x \rangle_{L^2}$. -/
theorem inner_secondDerivL_dirichlet (U : Wkp volume domainZeroPi 2 2) (v : DirichletH1) :
    ⟪secondDerivL U, DirichletH1.valueL v⟫_ℝ =
      -⟪W1p.gradient (Wkp.lowerOrder 1 U), DirichletH1.gradientL v⟫_ℝ := by
  rw [secondDerivL_apply, DirichletH1.valueL_apply, DirichletH1.gradientL_apply]
  exact IntervalSobolev.inner_secondDeriv_value_eq_neg_of_mem_w1p0 Real.pi_pos U
    (DirichletH1.coe_toW1p0_mem_w1p0Submodule v)

/-- Second-order integration by parts when $\Phi \in H^2(0, \pi)$ has vanishing endpoint
derivative trace: $\langle \Phi_{xx}, w \rangle_{L^2} = -\langle \Phi_x, w_x \rangle_{L^2}$ for
all $w \in H^1(0, \pi)$. -/
theorem inner_secondDerivL_of_trace_deriv_eq_zero {Φ : Wkp volume domainZeroPi 2 2}
    (hN : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ) = 0) (w : H1ZeroPi) :
    ⟪secondDerivL Φ, W1p.value w⟫_ℝ = -⟪W1p.gradient (Wkp.lowerOrder 1 Φ), W1p.gradient w⟫_ℝ := by
  rw [secondDerivL_apply]
  exact IntervalSobolev.inner_secondDeriv_value_eq_neg_of_trace_deriv_eq_zero Real.pi_pos hN w

/-- Homogeneous Neumann boundary conditions $\Phi_x(0) = \Phi_x(\pi) = 0$ imply zero spatial mean
of the weak second derivative: $\Phi_{xx} \in L_*^2(0, \pi)$. -/
theorem secondDerivL_mem_zeroMeanL2_of_trace_deriv_eq_zero {Φ : Wkp volume domainZeroPi 2 2}
    (hN : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ) = 0) :
    secondDerivL Φ ∈ L2ZeroMean := by
  have : IsFiniteMeasure (volume.restrict (domainZeroPi : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  rw [IntervalSobolev.mem_zeroMeanL2Submodule_iff]
  have hibp := inner_secondDerivL_of_trace_deriv_eq_zero hN
    (W1p.const (mu := volume) (Omega := domainZeroPi) (p := 2) (1 : ℝ))
  rw [W1p.value_const, W1p.gradient_const, inner_zero_right, neg_zero] at hibp
  change ⟪secondDerivL Φ, Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ)⟫_ℝ = 0 at hibp
  rwa [IntervalSobolev.inner_lpConst_right, one_mul] at hibp

/-! ### Section 3: Generator Domain $D(\mathcal{A})$ and Regularity Extractors -/

/-- Domain predicate $U \in D(\mathcal{A})$ for the porous thermoelastic operator $\mathcal{A}$:
$u \in H^2 \cap H_0^1$, $v \in H_0^1$, $\phi \in H^2 \cap H_*^1$ with $\phi_x(0) = \phi_x(\pi) =
0$, $\psi \in H_*^1$, $\theta \in H_0^1$, $\eta \in D(T)$, and
$\int_0^\infty \kappa(s) \eta(s)\,ds \in H^2 \cap H_0^1$. -/
def InSystemDomain (P : PorousMedium) (K : MemoryKernel) (U : EnergySpace P K) : Prop :=
  (∃ U₂ : Wkp volume domainZeroPi 2 2, Wkp.lowerOrder 1 U₂ = DirichletH1.toW1pL U.u) ∧
    (∃ v₁ : DirichletH1, DirichletH1.valueL v₁ = U.v) ∧
    (∃ Φ₂ : Wkp volume domainZeroPi 2 2,
      Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL U.phi ∧
        W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) = 0) ∧
    (∃ ψ₁ : H1ZeroMean, H1ZeroMean.valueZeroMeanL ψ₁ = U.psi) ∧
    (∃ θ₁ : DirichletH1, DirichletH1.valueL θ₁ = U.theta) ∧
    U.eta ∈ (historyShiftOp K).domain ∧
    (∃ W₂ : Wkp volume domainZeroPi 2 2,
      Wkp.lowerOrder 1 W₂ = DirichletH1.toW1pL (historyIntegralL K U.eta))

/-- Definitional formula for `InSystemDomain`. -/
theorem inSystemDomain_def (P : PorousMedium) (K : MemoryKernel) (U : EnergySpace P K) :
    InSystemDomain P K U ↔
      (∃ U₂ : Wkp volume domainZeroPi 2 2, Wkp.lowerOrder 1 U₂ = DirichletH1.toW1pL U.u) ∧
        (∃ v₁ : DirichletH1, DirichletH1.valueL v₁ = U.v) ∧
        (∃ Φ₂ : Wkp volume domainZeroPi 2 2,
          Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL U.phi ∧
            W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) = 0) ∧
        (∃ ψ₁ : H1ZeroMean, H1ZeroMean.valueZeroMeanL ψ₁ = U.psi) ∧
        (∃ θ₁ : DirichletH1, DirichletH1.valueL θ₁ = U.theta) ∧
        U.eta ∈ (historyShiftOp K).domain ∧
        (∃ W₂ : Wkp volume domainZeroPi 2 2,
          Wkp.lowerOrder 1 W₂ = DirichletH1.toW1pL (historyIntegralL K U.eta)) :=
  Iff.rfl

private lemma lowerOrder_one_zero_eq {u : H1ZeroPi} (hu : (0 : H1ZeroPi) = u) :
    Wkp.lowerOrder 1 (0 : Wkp volume domainZeroPi 2 2) = u := by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply 1, map_zero, hu]

private lemma lowerOrder_one_add_eq {U V : Wkp volume domainZeroPi 2 2} {u v w : H1ZeroPi}
    (hU : Wkp.lowerOrder 1 U = u) (hV : Wkp.lowerOrder 1 V = v) (hw : u + v = w) :
    Wkp.lowerOrder 1 (U + V) = w := by
  have hU' : Wkp.firstOrder 1 U = u := (Wkp.firstOrder_one U).trans hU
  have hV' : Wkp.firstOrder 1 V = v := (Wkp.firstOrder_one V).trans hV
  rw [← Wkp.firstOrder_one (U + V), ← Wkp.firstOrderL_apply 1 (U + V), map_add,
    Wkp.firstOrderL_apply 1 U, Wkp.firstOrderL_apply 1 V, hU', hV', hw]

private lemma lowerOrder_one_smul_eq (c : ℝ) {U : Wkp volume domainZeroPi 2 2} {u w : H1ZeroPi}
    (hU : Wkp.lowerOrder 1 U = u) (hw : c • u = w) :
    Wkp.lowerOrder 1 (c • U) = w := by
  have hU' : Wkp.firstOrder 1 U = u := (Wkp.firstOrder_one U).trans hU
  rw [← Wkp.firstOrder_one (c • U), ← Wkp.firstOrderL_apply 1 (c • U), map_smul,
    Wkp.firstOrderL_apply 1 U, hU', hw]

/-- Domain submodule $D(\mathcal{A}) \subseteq \mathcal{H}$ of `systemOperator P K`. -/
def systemDomain (P : PorousMedium) (K : MemoryKernel) : Submodule ℝ (EnergySpace P K) where
  carrier := {U | InSystemDomain P K U}
  zero_mem' := by
    change InSystemDomain P K 0
    refine ⟨⟨0, lowerOrder_one_zero_eq (by rw [EnergySpace.u_zero, map_zero])⟩,
      ⟨0, map_zero _⟩,
      ⟨0, lowerOrder_one_zero_eq (by rw [EnergySpace.phi_zero, map_zero]),
        by rw [map_zero, map_zero]⟩,
      ⟨0, map_zero _⟩,
      ⟨0, map_zero _⟩,
      (historyShiftOp K).domain.zero_mem,
      ⟨0, lowerOrder_one_zero_eq (by rw [EnergySpace.eta_zero, map_zero, map_zero])⟩⟩
  add_mem' := by
    intro U V hU hV
    change InSystemDomain P K U at hU
    change InSystemDomain P K V at hV
    change InSystemDomain P K (U + V)
    rcases hU with ⟨⟨U₂, hU₂⟩, ⟨v₁, hv₁⟩, ⟨Φ₂, hΦ₂, hΦtr⟩, ⟨ψ₁, hψ₁⟩, ⟨θ₁, hθ₁⟩, hη, ⟨W₂, hW₂⟩⟩
    rcases hV with
      ⟨⟨U₂', hU₂'⟩, ⟨v₁', hv₁'⟩, ⟨Φ₂', hΦ₂', hΦtr'⟩, ⟨ψ₁', hψ₁'⟩, ⟨θ₁', hθ₁'⟩, hη', ⟨W₂', hW₂'⟩⟩
    refine ⟨⟨U₂ + U₂', lowerOrder_one_add_eq hU₂ hU₂' (by rw [EnergySpace.u_add, map_add])⟩,
      ⟨v₁ + v₁', by rw [map_add, hv₁, hv₁', EnergySpace.v_add]⟩,
      ⟨Φ₂ + Φ₂', lowerOrder_one_add_eq hΦ₂ hΦ₂' (by rw [EnergySpace.phi_add, map_add]),
        by rw [map_add, map_add, hΦtr, hΦtr', add_zero]⟩,
      ⟨ψ₁ + ψ₁', by rw [map_add, hψ₁, hψ₁', EnergySpace.psi_add]⟩,
      ⟨θ₁ + θ₁', by rw [map_add, hθ₁, hθ₁', EnergySpace.theta_add]⟩,
      (historyShiftOp K).domain.add_mem hη hη',
      ⟨W₂ + W₂', lowerOrder_one_add_eq hW₂ hW₂' (by rw [EnergySpace.eta_add, map_add, map_add])⟩⟩
  smul_mem' := by
    intro c U hU
    change InSystemDomain P K U at hU
    change InSystemDomain P K (c • U)
    rcases hU with ⟨⟨U₂, hU₂⟩, ⟨v₁, hv₁⟩, ⟨Φ₂, hΦ₂, hΦtr⟩, ⟨ψ₁, hψ₁⟩, ⟨θ₁, hθ₁⟩, hη, ⟨W₂, hW₂⟩⟩
    refine ⟨⟨c • U₂, lowerOrder_one_smul_eq c hU₂ (by rw [EnergySpace.u_smul, map_smul])⟩,
      ⟨c • v₁, by rw [map_smul, hv₁, EnergySpace.v_smul]⟩,
      ⟨c • Φ₂, lowerOrder_one_smul_eq c hΦ₂ (by rw [EnergySpace.phi_smul, map_smul]),
        by rw [map_smul, map_smul, hΦtr, smul_zero]⟩,
      ⟨c • ψ₁, by rw [map_smul, hψ₁, EnergySpace.psi_smul]⟩,
      ⟨c • θ₁, by rw [map_smul, hθ₁, EnergySpace.theta_smul]⟩,
      (historyShiftOp K).domain.smul_mem c hη,
      ⟨c • W₂, lowerOrder_one_smul_eq c hW₂ (by rw [EnergySpace.eta_smul, map_smul, map_smul])⟩⟩

@[simp]
theorem mem_systemDomain_iff (P : PorousMedium) (K : MemoryKernel) (U : EnergySpace P K) :
    U ∈ systemDomain P K ↔ InSystemDomain P K U :=
  Iff.rfl

section RawDomainExtractors

variable (P : PorousMedium) (K : MemoryKernel)

private def rawU2 (U : systemDomain P K) : Wkp volume domainZeroPi 2 2 := U.2.1.choose
private def rawV1 (U : systemDomain P K) : DirichletH1 := U.2.2.1.choose
private def rawPhi2 (U : systemDomain P K) : Wkp volume domainZeroPi 2 2 := U.2.2.2.1.choose
private def rawPsi1 (U : systemDomain P K) : H1ZeroMean := U.2.2.2.2.1.choose
private def rawTheta1 (U : systemDomain P K) : DirichletH1 := U.2.2.2.2.2.1.choose
private def rawEta (U : systemDomain P K) : (historyShiftOp K).domain :=
  ⟨U.1.eta, U.2.2.2.2.2.2.1⟩
private def rawW2 (U : systemDomain P K) : Wkp volume domainZeroPi 2 2 := U.2.2.2.2.2.2.2.choose

private lemma rawU2_spec (U : systemDomain P K) :
    Wkp.lowerOrder 1 (rawU2 P K U) = DirichletH1.toW1pL U.1.u := U.2.1.choose_spec
private lemma rawV1_spec (U : systemDomain P K) :
    DirichletH1.valueL (rawV1 P K U) = U.1.v := U.2.2.1.choose_spec
private lemma rawPhi2_lowerOrder (U : systemDomain P K) :
    Wkp.lowerOrder 1 (rawPhi2 P K U) = H1ZeroMean.toW1pL U.1.phi := U.2.2.2.1.choose_spec.1
private lemma rawPhi2_trace (U : systemDomain P K) :
    W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 (rawPhi2 P K U)) = 0 :=
  U.2.2.2.1.choose_spec.2
private lemma rawPsi1_spec (U : systemDomain P K) :
    H1ZeroMean.valueZeroMeanL (rawPsi1 P K U) = U.1.psi := U.2.2.2.2.1.choose_spec
private lemma rawTheta1_spec (U : systemDomain P K) :
    DirichletH1.valueL (rawTheta1 P K U) = U.1.theta := U.2.2.2.2.2.1.choose_spec
private lemma rawW2_spec (U : systemDomain P K) :
    Wkp.lowerOrder 1 (rawW2 P K U) = DirichletH1.toW1pL (historyIntegralL K U.1.eta) :=
  U.2.2.2.2.2.2.2.choose_spec

private lemma rawU2_add (U V : systemDomain P K) :
    rawU2 P K (U + V) = rawU2 P K U + rawU2 P K V :=
  Wkp.ext_lowerOrder 1 ((rawU2_spec P K (U + V)).trans
    (lowerOrder_one_add_eq (rawU2_spec P K U) (rawU2_spec P K V)
      (by rw [Submodule.coe_add, EnergySpace.u_add, map_add])).symm)

private lemma rawU2_smul (c : ℝ) (U : systemDomain P K) :
    rawU2 P K (c • U) = c • rawU2 P K U :=
  Wkp.ext_lowerOrder 1 ((rawU2_spec P K (c • U)).trans
    (lowerOrder_one_smul_eq c (rawU2_spec P K U)
      (by rw [SetLike.val_smul, EnergySpace.u_smul, map_smul])).symm)

private lemma rawV1_add (U V : systemDomain P K) :
    rawV1 P K (U + V) = rawV1 P K U + rawV1 P K V :=
  DirichletH1.valueL_injective ((rawV1_spec P K (U + V)).trans
    (by rw [Submodule.coe_add, EnergySpace.v_add, ← rawV1_spec P K U, ← rawV1_spec P K V,
      map_add]))

private lemma rawV1_smul (c : ℝ) (U : systemDomain P K) :
    rawV1 P K (c • U) = c • rawV1 P K U :=
  DirichletH1.valueL_injective ((rawV1_spec P K (c • U)).trans
    (by rw [SetLike.val_smul, EnergySpace.v_smul, ← rawV1_spec P K U, map_smul]))

private lemma rawPhi2_add (U V : systemDomain P K) :
    rawPhi2 P K (U + V) = rawPhi2 P K U + rawPhi2 P K V :=
  Wkp.ext_lowerOrder 1 ((rawPhi2_lowerOrder P K (U + V)).trans
    (lowerOrder_one_add_eq (rawPhi2_lowerOrder P K U) (rawPhi2_lowerOrder P K V)
      (by rw [Submodule.coe_add, EnergySpace.phi_add, map_add])).symm)

private lemma rawPhi2_smul (c : ℝ) (U : systemDomain P K) :
    rawPhi2 P K (c • U) = c • rawPhi2 P K U :=
  Wkp.ext_lowerOrder 1 ((rawPhi2_lowerOrder P K (c • U)).trans
    (lowerOrder_one_smul_eq c (rawPhi2_lowerOrder P K U)
      (by rw [SetLike.val_smul, EnergySpace.phi_smul, map_smul])).symm)

private lemma rawPsi1_add (U V : systemDomain P K) :
    rawPsi1 P K (U + V) = rawPsi1 P K U + rawPsi1 P K V :=
  H1ZeroMean.valueZeroMeanL_injective ((rawPsi1_spec P K (U + V)).trans
    (by rw [Submodule.coe_add, EnergySpace.psi_add, ← rawPsi1_spec P K U, ← rawPsi1_spec P K V,
      map_add]))

private lemma rawPsi1_smul (c : ℝ) (U : systemDomain P K) :
    rawPsi1 P K (c • U) = c • rawPsi1 P K U :=
  H1ZeroMean.valueZeroMeanL_injective ((rawPsi1_spec P K (c • U)).trans
    (by rw [SetLike.val_smul, EnergySpace.psi_smul, ← rawPsi1_spec P K U, map_smul]))

private lemma rawTheta1_add (U V : systemDomain P K) :
    rawTheta1 P K (U + V) = rawTheta1 P K U + rawTheta1 P K V :=
  DirichletH1.valueL_injective ((rawTheta1_spec P K (U + V)).trans
    (by rw [Submodule.coe_add, EnergySpace.theta_add, ← rawTheta1_spec P K U,
      ← rawTheta1_spec P K V, map_add]))

private lemma rawTheta1_smul (c : ℝ) (U : systemDomain P K) :
    rawTheta1 P K (c • U) = c • rawTheta1 P K U :=
  DirichletH1.valueL_injective ((rawTheta1_spec P K (c • U)).trans
    (by rw [SetLike.val_smul, EnergySpace.theta_smul, ← rawTheta1_spec P K U, map_smul]))

private lemma rawEta_add (U V : systemDomain P K) :
    rawEta P K (U + V) = rawEta P K U + rawEta P K V := Subtype.ext rfl

private lemma rawEta_smul (c : ℝ) (U : systemDomain P K) :
    rawEta P K (c • U) = c • rawEta P K U := Subtype.ext rfl

private lemma rawW2_add (U V : systemDomain P K) :
    rawW2 P K (U + V) = rawW2 P K U + rawW2 P K V :=
  Wkp.ext_lowerOrder 1 ((rawW2_spec P K (U + V)).trans
    (lowerOrder_one_add_eq (rawW2_spec P K U) (rawW2_spec P K V)
      (by rw [Submodule.coe_add, EnergySpace.eta_add, map_add, map_add])).symm)

private lemma rawW2_smul (c : ℝ) (U : systemDomain P K) :
    rawW2 P K (c • U) = c • rawW2 P K U :=
  Wkp.ext_lowerOrder 1 ((rawW2_spec P K (c • U)).trans
    (lowerOrder_one_smul_eq c (rawW2_spec P K U)
      (by rw [SetLike.val_smul, EnergySpace.eta_smul, map_smul, map_smul])).symm)

private theorem psiRhs_mem_zeroMeanL2 (U : systemDomain P K) :
    (-(P.α / P.J)) • secondDerivL (rawPhi2 P K U) +
        (P.ξ / P.J) • H1ZeroMean.valueL U.1.phi +
        (P.b / P.J) • DirichletH1.gradientL U.1.u +
        (P.β / P.J) • DirichletH1.gradientL (rawTheta1 P K U) ∈
      L2ZeroMean := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (secondDerivL_mem_zeroMeanL2_of_trace_deriv_eq_zero (rawPhi2_trace P K U)))
  · exact Submodule.smul_mem _ _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (H1ZeroMean.value_mem_zeroMeanL2 U.1.phi))
  · exact Submodule.smul_mem _ _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (DirichletH1.gradient_mem_zeroMeanL2 U.1.u))
  · exact Submodule.smul_mem _ _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (DirichletH1.gradient_mem_zeroMeanL2 (rawTheta1 P K U)))

end RawDomainExtractors

/-- Unbounded porous thermoelastic evolution operator
$\mathcal{A} : D(\mathcal{A}) \subseteq \mathcal{H} \to \mathcal{H}$ (`\eqref{8}`) such that the
system takes the autonomous Cauchy form $U_t + \mathcal{A} U = 0$ (`\eqref{7}`). -/
def systemOperator (P : PorousMedium) (K : MemoryKernel) :
    EnergySpace P K →ₗ.[ℝ] EnergySpace P K where
  domain := systemDomain P K
  toFun :=
    { toFun := fun U ↦
        { u := -rawV1 P K U
          v := -(P.μ / P.ρ) • secondDerivL (rawU2 P K U) -
            (P.b / P.ρ) • H1ZeroMean.gradientL U.1.phi
          phi := -rawPsi1 P K U
          psi :=
            ⟨(-(P.α / P.J)) • secondDerivL (rawPhi2 P K U) +
              (P.ξ / P.J) • H1ZeroMean.valueL U.1.phi +
              (P.b / P.J) • DirichletH1.gradientL U.1.u +
              (P.β / P.J) • DirichletH1.gradientL (rawTheta1 P K U),
              psiRhs_mem_zeroMeanL2 P K U⟩
          theta :=
            (P.β / P.c) • H1ZeroMean.gradientL (rawPsi1 P K U) -
              (1 / P.c) • secondDerivL (rawW2 P K U)
          eta :=
            -historyConstL K (rawTheta1 P K U) - historyShiftOp K (rawEta P K U) }
      map_add' := fun U V ↦ by
        apply EnergySpace.ext
        · simp only [EnergySpace.u_add, rawV1_add]
          abel
        · simp only [EnergySpace.v_add, Submodule.coe_add, EnergySpace.phi_add, rawU2_add,
            map_add, smul_add]
          abel
        · simp only [EnergySpace.phi_add, rawPsi1_add]
          abel
        · apply Subtype.ext
          simp only [EnergySpace.psi_add, AddMemClass.coe_add,
            EnergySpace.phi_add, EnergySpace.u_add, rawPhi2_add, rawTheta1_add, map_add, smul_add]
          abel
        · simp only [EnergySpace.theta_add, rawPsi1_add, rawW2_add, map_add, smul_add]
          abel
        · simp only [EnergySpace.eta_add, rawTheta1_add, rawEta_add, map_add, LinearPMap.map_add]
          abel
      map_smul' := fun r U ↦ by
        apply EnergySpace.ext
        · simp only [RingHom.id_apply, EnergySpace.u_smul, rawV1_smul, smul_neg]
        · simp only [RingHom.id_apply, EnergySpace.v_smul, SetLike.val_smul, EnergySpace.phi_smul,
            rawU2_smul, map_smul, smul_sub, smul_comm r]
        · simp only [RingHom.id_apply, EnergySpace.phi_smul, rawPsi1_smul, smul_neg]
        · apply Subtype.ext
          simp only [RingHom.id_apply, EnergySpace.psi_smul, SetLike.val_smul,
            EnergySpace.phi_smul, EnergySpace.u_smul, rawPhi2_smul, rawTheta1_smul, map_smul,
            smul_add, smul_comm r]
        · simp only [RingHom.id_apply, EnergySpace.theta_smul, rawPsi1_smul, rawW2_smul,
            map_smul, smul_sub, smul_comm r]
        · simp only [RingHom.id_apply, EnergySpace.eta_smul, rawTheta1_smul, rawEta_smul,
            map_smul, LinearPMap.map_smul, smul_sub, smul_neg] }

/-- Equality of `(systemOperator P K).domain` with `systemDomain P K`. -/
theorem systemOperator_domain (P : PorousMedium) (K : MemoryKernel) :
    (systemOperator P K).domain = systemDomain P K := by
  rfl

/-- Characterization of membership in `(systemOperator P K).domain` via `InSystemDomain`. -/
@[simp]
theorem mem_systemOperator_domain_iff (P : PorousMedium) (K : MemoryKernel)
    (U : EnergySpace P K) :
    U ∈ (systemOperator P K).domain ↔ InSystemDomain P K U :=
  Iff.rfl

section DomainExtractors

variable (P : PorousMedium) (K : MemoryKernel)

/-- Canonical $H^2(0, \pi)$ lift of $U.u$ for $U \in D(\mathcal{A})$. -/
def domU2 (U : (systemOperator P K).domain) : Wkp volume domainZeroPi 2 2 := rawU2 P K U

/-- Canonical $H_0^1(0, \pi)$ lift of $U.v$ for $U \in D(\mathcal{A})$. -/
def domV1 (U : (systemOperator P K).domain) : DirichletH1 := rawV1 P K U

/-- Canonical Neumann $H^2(0, \pi)$ lift of $U.\mathrm{phi}$ for $U \in D(\mathcal{A})$. -/
def domPhi2 (U : (systemOperator P K).domain) : Wkp volume domainZeroPi 2 2 := rawPhi2 P K U

/-- Canonical $H_*^1(0, \pi)$ lift of $U.\mathrm{psi}$ for $U \in D(\mathcal{A})$. -/
def domPsi1 (U : (systemOperator P K).domain) : H1ZeroMean := rawPsi1 P K U

/-- Canonical $H_0^1(0, \pi)$ lift of $U.\mathrm{theta}$ for $U \in D(\mathcal{A})$. -/
def domTheta1 (U : (systemOperator P K).domain) : DirichletH1 := rawTheta1 P K U

/-- Canonical element of $D(T)$ underlying $U.\mathrm{eta}$ for $U \in D(\mathcal{A})$. -/
def domEta (U : (systemOperator P K).domain) : (historyShiftOp K).domain := rawEta P K U

/-- Canonical $H^2(0, \pi)$ lift of $\int_0^\infty \kappa(s) U.\mathrm{eta}(s)\,ds$ for
$U \in D(\mathcal{A})$. -/
def domW2 (U : (systemOperator P K).domain) : Wkp volume domainZeroPi 2 2 := rawW2 P K U

/-- Weak second spatial derivative $u_{xx} \in L^2(0, \pi)$ for $U \in D(\mathcal{A})$. -/
def domUxx (U : (systemOperator P K).domain) : L2ZeroPi := secondDerivL (domU2 P K U)

/-- Weak second spatial derivative $\phi_{xx} \in L^2(0, \pi)$ for $U \in D(\mathcal{A})$. -/
def domPhixx (U : (systemOperator P K).domain) : L2ZeroPi := secondDerivL (domPhi2 P K U)

/-- Weak second spatial derivative $\int_0^\infty \kappa(s) \eta_{xx}(s)\,ds \in L^2(0, \pi)$ for
$U \in D(\mathcal{A})$. -/
def domWxx (U : (systemOperator P K).domain) : L2ZeroPi := secondDerivL (domW2 P K U)

theorem domU2_spec (U : (systemOperator P K).domain) :
    Wkp.lowerOrder 1 (domU2 P K U) = DirichletH1.toW1pL U.1.u :=
  rawU2_spec P K U

@[simp]
theorem domV1_valueL (U : (systemOperator P K).domain) :
    DirichletH1.valueL (domV1 P K U) = U.1.v :=
  rawV1_spec P K U

theorem domPhi2_lowerOrder (U : (systemOperator P K).domain) :
    Wkp.lowerOrder 1 (domPhi2 P K U) = H1ZeroMean.toW1pL U.1.phi :=
  rawPhi2_lowerOrder P K U

theorem domPhi2_trace (U : (systemOperator P K).domain) :
    W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 (domPhi2 P K U)) = 0 :=
  rawPhi2_trace P K U

@[grind =]
theorem domPsi1_valueZeroMeanL (U : (systemOperator P K).domain) :
    H1ZeroMean.valueZeroMeanL (domPsi1 P K U) = U.1.psi :=
  rawPsi1_spec P K U

@[grind =]
theorem domPsi1_valueL (U : (systemOperator P K).domain) :
    H1ZeroMean.valueL (domPsi1 P K U) = (U.1.psi : L2ZeroPi) := by
  rw [← H1ZeroMean.coe_valueZeroMeanL, domPsi1_valueZeroMeanL]

@[simp]
theorem domTheta1_valueL (U : (systemOperator P K).domain) :
    DirichletH1.valueL (domTheta1 P K U) = U.1.theta :=
  rawTheta1_spec P K U

@[simp]
theorem domEta_coe (U : (systemOperator P K).domain) :
    (domEta P K U : HistorySpace K) = U.1.eta := by
  rfl

theorem domEta_mem (U : (systemOperator P K).domain) : U.1.eta ∈ (historyShiftOp K).domain :=
  U.2.2.2.2.2.2.1

theorem domW2_spec (U : (systemOperator P K).domain) :
    Wkp.lowerOrder 1 (domW2 P K U) = DirichletH1.toW1pL (historyIntegralL K U.1.eta) :=
  rawW2_spec P K U

theorem domUxx_def (U : (systemOperator P K).domain) :
    domUxx P K U = secondDerivL (domU2 P K U) := by
  rfl

theorem domPhixx_def (U : (systemOperator P K).domain) :
    domPhixx P K U = secondDerivL (domPhi2 P K U) := by
  rfl

theorem domWxx_def (U : (systemOperator P K).domain) :
    domWxx P K U = secondDerivL (domW2 P K U) := by
  rfl

/-- Uniqueness of `domU2 P K U`. -/
theorem domU2_eq_of_lowerOrder {U : (systemOperator P K).domain} {U₂ : Wkp volume domainZeroPi 2 2}
    (h : Wkp.lowerOrder 1 U₂ = DirichletH1.toW1pL U.1.u) : domU2 P K U = U₂ :=
  Wkp.ext_lowerOrder 1 ((domU2_spec P K U).trans h.symm)

/-- Uniqueness of `domV1 P K U`. -/
theorem domV1_eq_of_valueL {U : (systemOperator P K).domain} {v₁ : DirichletH1}
    (h : DirichletH1.valueL v₁ = U.1.v) : domV1 P K U = v₁ :=
  DirichletH1.valueL_injective ((domV1_valueL P K U).trans h.symm)

/-- Uniqueness of `domPhi2 P K U`. -/
theorem domPhi2_eq_of_lowerOrder {U : (systemOperator P K).domain}
    {Φ₂ : Wkp volume domainZeroPi 2 2}
    (h : Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL U.1.phi) : domPhi2 P K U = Φ₂ :=
  Wkp.ext_lowerOrder 1 ((domPhi2_lowerOrder P K U).trans h.symm)

/-- Uniqueness of `domPsi1 P K U`. -/
theorem domPsi1_eq_of_valueZeroMeanL {U : (systemOperator P K).domain} {ψ₁ : H1ZeroMean}
    (h : H1ZeroMean.valueZeroMeanL ψ₁ = U.1.psi) : domPsi1 P K U = ψ₁ :=
  H1ZeroMean.valueZeroMeanL_injective ((domPsi1_valueZeroMeanL P K U).trans h.symm)

/-- Uniqueness of `domTheta1 P K U`. -/
theorem domTheta1_eq_of_valueL {U : (systemOperator P K).domain} {θ₁ : DirichletH1}
    (h : DirichletH1.valueL θ₁ = U.1.theta) : domTheta1 P K U = θ₁ :=
  DirichletH1.valueL_injective ((domTheta1_valueL P K U).trans h.symm)

/-- Uniqueness of `domW2 P K U`. -/
theorem domW2_eq_of_lowerOrder {U : (systemOperator P K).domain}
    {W₂ : Wkp volume domainZeroPi 2 2}
    (h : Wkp.lowerOrder 1 W₂ = DirichletH1.toW1pL (historyIntegralL K U.1.eta)) :
    domW2 P K U = W₂ :=
  Wkp.ext_lowerOrder 1 ((domW2_spec P K U).trans h.symm)

/-- Zero-mean property $\phi_{xx} \in L_*^2(0, \pi)$ for $U \in D(\mathcal{A})$. -/
theorem domPhixx_mem_zeroMeanL2 (U : (systemOperator P K).domain) :
    domPhixx P K U ∈ L2ZeroMean :=
  secondDerivL_mem_zeroMeanL2_of_trace_deriv_eq_zero (domPhi2_trace P K U)

@[simp] theorem domU2_add (U V : (systemOperator P K).domain) :
    domU2 P K (U + V) = domU2 P K U + domU2 P K V := rawU2_add P K U V
@[simp] theorem domU2_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domU2 P K (c • U) = c • domU2 P K U := rawU2_smul P K c U
@[simp] theorem domV1_add (U V : (systemOperator P K).domain) :
    domV1 P K (U + V) = domV1 P K U + domV1 P K V := rawV1_add P K U V
@[simp] theorem domV1_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domV1 P K (c • U) = c • domV1 P K U := rawV1_smul P K c U
@[simp] theorem domPhi2_add (U V : (systemOperator P K).domain) :
    domPhi2 P K (U + V) = domPhi2 P K U + domPhi2 P K V := rawPhi2_add P K U V
@[simp] theorem domPhi2_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domPhi2 P K (c • U) = c • domPhi2 P K U := rawPhi2_smul P K c U
@[simp] theorem domPsi1_add (U V : (systemOperator P K).domain) :
    domPsi1 P K (U + V) = domPsi1 P K U + domPsi1 P K V := rawPsi1_add P K U V
@[simp] theorem domPsi1_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domPsi1 P K (c • U) = c • domPsi1 P K U := rawPsi1_smul P K c U
@[simp] theorem domTheta1_add (U V : (systemOperator P K).domain) :
    domTheta1 P K (U + V) = domTheta1 P K U + domTheta1 P K V := rawTheta1_add P K U V
@[simp] theorem domTheta1_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domTheta1 P K (c • U) = c • domTheta1 P K U := rawTheta1_smul P K c U
@[simp] theorem domEta_add (U V : (systemOperator P K).domain) :
    domEta P K (U + V) = domEta P K U + domEta P K V := Subtype.ext rfl
@[simp] theorem domEta_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domEta P K (c • U) = c • domEta P K U := Subtype.ext rfl
@[simp] theorem domW2_add (U V : (systemOperator P K).domain) :
    domW2 P K (U + V) = domW2 P K U + domW2 P K V := rawW2_add P K U V
@[simp] theorem domW2_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domW2 P K (c • U) = c • domW2 P K U := rawW2_smul P K c U
@[simp] theorem domUxx_add (U V : (systemOperator P K).domain) :
    domUxx P K (U + V) = domUxx P K U + domUxx P K V := by
  rw [domUxx_def, domU2_add, map_add, ← domUxx_def, ← domUxx_def]
@[simp] theorem domUxx_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domUxx P K (c • U) = c • domUxx P K U := by
  rw [domUxx_def, domU2_smul, map_smul, ← domUxx_def]
@[simp] theorem domPhixx_add (U V : (systemOperator P K).domain) :
    domPhixx P K (U + V) = domPhixx P K U + domPhixx P K V := by
  rw [domPhixx_def, domPhi2_add, map_add, ← domPhixx_def, ← domPhixx_def]
@[simp] theorem domPhixx_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domPhixx P K (c • U) = c • domPhixx P K U := by
  rw [domPhixx_def, domPhi2_smul, map_smul, ← domPhixx_def]
@[simp] theorem domWxx_add (U V : (systemOperator P K).domain) :
    domWxx P K (U + V) = domWxx P K U + domWxx P K V := by
  rw [domWxx_def, domW2_add, map_add, ← domWxx_def, ← domWxx_def]
@[simp] theorem domWxx_smul (c : ℝ) (U : (systemOperator P K).domain) :
    domWxx P K (c • U) = c • domWxx P K U := by
  rw [domWxx_def, domW2_smul, map_smul, ← domWxx_def]

/-- Integration by parts $\langle u_{xx}, w \rangle_{L^2} = -\langle u_x, w_x \rangle_{L^2}$ for
$U \in D(\mathcal{A})$ and $w \in H_0^1(0, \pi)$. -/
theorem inner_domUxx_dirichlet (U : (systemOperator P K).domain) (w : DirichletH1) :
    ⟪domUxx P K U, DirichletH1.valueL w⟫_ℝ =
      -⟪DirichletH1.gradientL U.1.u, DirichletH1.gradientL w⟫_ℝ := by
  rw [domUxx_def, inner_secondDerivL_dirichlet, domU2_spec, DirichletH1.toW1pL_apply,
    ← DirichletH1.gradientL_apply]

/-- Integration by parts $\langle \phi_{xx}, w \rangle_{L^2} = -\langle \phi_x, w_x \rangle_{L^2}$
for $U \in D(\mathcal{A})$ and $w \in H^1(0, \pi)$, using $\phi_x(0) = \phi_x(\pi) = 0$. -/
theorem inner_domPhixx_h1 (U : (systemOperator P K).domain) (w : H1ZeroPi) :
    ⟪domPhixx P K U, W1p.value w⟫_ℝ =
      -⟪H1ZeroMean.gradientL U.1.phi, W1p.gradient w⟫_ℝ := by
  rw [domPhixx_def, inner_secondDerivL_of_trace_deriv_eq_zero (domPhi2_trace P K U),
    domPhi2_lowerOrder, H1ZeroMean.toW1pL_apply, ← H1ZeroMean.gradientL_apply]

/-- Integration by parts $\langle \phi_{xx}, \psi \rangle_{L^2} = -\langle \phi_x, \psi_x
\rangle_{L^2}$ for $U \in D(\mathcal{A})$ and $\psi \in H_*^1(0, \pi)$. -/
theorem inner_domPhixx_zeroMean (U : (systemOperator P K).domain) (ψ : H1ZeroMean) :
    ⟪domPhixx P K U, H1ZeroMean.valueL ψ⟫_ℝ =
      -⟪H1ZeroMean.gradientL U.1.phi, H1ZeroMean.gradientL ψ⟫_ℝ := by
  rw [H1ZeroMean.valueL_apply ψ, H1ZeroMean.gradientL_apply ψ]
  exact inner_domPhixx_h1 P K U (ψ : H1ZeroPi)

/-- Integration by parts $\langle \phi_{xx}, v \rangle_{L^2} = -\langle \phi_x, v_x \rangle_{L^2}$
for $U \in D(\mathcal{A})$ and $v \in H_0^1(0, \pi)$. -/
theorem inner_domPhixx_dirichlet (U : (systemOperator P K).domain) (v : DirichletH1) :
    ⟪domPhixx P K U, DirichletH1.valueL v⟫_ℝ =
      -⟪H1ZeroMean.gradientL U.1.phi, DirichletH1.gradientL v⟫_ℝ := by
  rw [DirichletH1.valueL_apply v, DirichletH1.gradientL_apply v]
  exact inner_domPhixx_h1 P K U (v.toW1p0 : H1ZeroPi)

/-- Integration by parts $\langle \int_0^\infty \kappa(s)\eta_{xx}(s)\,ds, w \rangle_{L^2} =
-\langle (\int_0^\infty \kappa(s)\eta(s)\,ds)_x, w_x \rangle_{L^2}$ for $U \in D(\mathcal{A})$ and
$w \in H_0^1(0, \pi)$. -/
theorem inner_domWxx_dirichlet (U : (systemOperator P K).domain) (w : DirichletH1) :
    ⟪domWxx P K U, DirichletH1.valueL w⟫_ℝ =
      -⟪DirichletH1.gradientL (historyIntegralL K U.1.eta), DirichletH1.gradientL w⟫_ℝ := by
  rw [domWxx_def, inner_secondDerivL_dirichlet, domW2_spec, DirichletH1.toW1pL_apply,
    ← DirichletH1.gradientL_apply]

end DomainExtractors

/-! ### Section 4: Component Evaluations of $\mathcal{A}$ (`\eqref{8}`) and Lemma `\ref{L2}` -/

@[simp]
theorem systemOperator_u (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (systemOperator P K U).u = -domV1 P K U := by
  rfl

@[simp]
theorem systemOperator_v (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (systemOperator P K U).v =
      -(P.μ / P.ρ) • domUxx P K U - (P.b / P.ρ) • H1ZeroMean.gradientL U.1.phi := by
  rfl

@[simp]
theorem systemOperator_phi (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (systemOperator P K U).phi = -domPsi1 P K U := by
  rfl

@[simp]
theorem systemOperator_psi_coe (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    ((systemOperator P K U).psi : L2ZeroPi) =
      (-(P.α / P.J)) • domPhixx P K U +
        (P.ξ / P.J) • H1ZeroMean.valueL U.1.phi +
        (P.b / P.J) • DirichletH1.gradientL U.1.u +
        (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K U) := by
  rfl

@[simp]
theorem systemOperator_theta (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (systemOperator P K U).theta =
      (P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K U) -
        (1 / P.c) • domWxx P K U := by
  rfl

@[simp]
theorem systemOperator_eta (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (systemOperator P K U).eta =
      -historyConstL K (domTheta1 P K U) - historyShiftOp K (domEta P K U) := by
  rfl

/-- Constructor assembling membership $U \in D(\mathcal{A})$ directly from explicit regularity
witnesses. -/
theorem mem_systemDomain_of_witnesses {P : PorousMedium} {K : MemoryKernel}
    {U : EnergySpace P K}
    (U₂ : Wkp volume domainZeroPi 2 2) (hU₂ : Wkp.lowerOrder 1 U₂ = DirichletH1.toW1pL U.u)
    (v₁ : DirichletH1) (hv₁ : DirichletH1.valueL v₁ = U.v)
    (Φ₂ : Wkp volume domainZeroPi 2 2) (hΦ₂ : Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL U.phi)
    (hΦtr : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 Φ₂) = 0)
    (ψ₁ : H1ZeroMean) (hψ₁ : H1ZeroMean.valueZeroMeanL ψ₁ = U.psi)
    (θ₁ : DirichletH1) (hθ₁ : DirichletH1.valueL θ₁ = U.theta)
    (hη : U.eta ∈ (historyShiftOp K).domain)
    (W₂ : Wkp volume domainZeroPi 2 2)
    (hW₂ : Wkp.lowerOrder 1 W₂ = DirichletH1.toW1pL (historyIntegralL K U.eta)) :
    U ∈ (systemOperator P K).domain :=
  ⟨⟨U₂, hU₂⟩, ⟨v₁, hv₁⟩, ⟨Φ₂, hΦ₂, hΦtr⟩, ⟨ψ₁, hψ₁⟩, ⟨θ₁, hθ₁⟩, hη, ⟨W₂, hW₂⟩⟩

/-- Componentwise evaluation of `systemOperator P K ⟨U, hU⟩` directly in terms of explicit
regularity witnesses `(U₂, v₁, Φ₂, ψ₁, θ₁, hη, W₂)`. -/
theorem systemOperator_apply_of_witnesses {P : PorousMedium} {K : MemoryKernel}
    {U : EnergySpace P K}
    (U₂ : Wkp volume domainZeroPi 2 2) (hU₂ : Wkp.lowerOrder 1 U₂ = DirichletH1.toW1pL U.u)
    (v₁ : DirichletH1) (hv₁ : DirichletH1.valueL v₁ = U.v)
    (Φ₂ : Wkp volume domainZeroPi 2 2) (hΦ₂ : Wkp.lowerOrder 1 Φ₂ = H1ZeroMean.toW1pL U.phi)
    (ψ₁ : H1ZeroMean) (hψ₁ : H1ZeroMean.valueZeroMeanL ψ₁ = U.psi)
    (θ₁ : DirichletH1) (hθ₁ : DirichletH1.valueL θ₁ = U.theta)
    (hη : U.eta ∈ (historyShiftOp K).domain)
    (W₂ : Wkp volume domainZeroPi 2 2)
    (hW₂ : Wkp.lowerOrder 1 W₂ = DirichletH1.toW1pL (historyIntegralL K U.eta))
    (hU : U ∈ (systemOperator P K).domain) :
    (systemOperator P K ⟨U, hU⟩).u = -v₁ ∧
      (systemOperator P K ⟨U, hU⟩).v =
        -(P.μ / P.ρ) • secondDerivL U₂ - (P.b / P.ρ) • H1ZeroMean.gradientL U.phi ∧
      (systemOperator P K ⟨U, hU⟩).phi = -ψ₁ ∧
      ((systemOperator P K ⟨U, hU⟩).psi : L2ZeroPi) =
        (-(P.α / P.J)) • secondDerivL Φ₂ +
          (P.ξ / P.J) • H1ZeroMean.valueL U.phi +
          (P.b / P.J) • DirichletH1.gradientL U.u +
          (P.β / P.J) • DirichletH1.gradientL θ₁ ∧
      (systemOperator P K ⟨U, hU⟩).theta =
        (P.β / P.c) • H1ZeroMean.gradientL ψ₁ - (1 / P.c) • secondDerivL W₂ ∧
      (systemOperator P K ⟨U, hU⟩).eta =
        -historyConstL K θ₁ - historyShiftOp K ⟨U.eta, hη⟩ := by
  have h1 : domU2 P K ⟨U, hU⟩ = U₂ := domU2_eq_of_lowerOrder P K hU₂
  have h2 : domV1 P K ⟨U, hU⟩ = v₁ := domV1_eq_of_valueL P K hv₁
  have h3 : domPhi2 P K ⟨U, hU⟩ = Φ₂ := domPhi2_eq_of_lowerOrder P K hΦ₂
  have h4 : domPsi1 P K ⟨U, hU⟩ = ψ₁ := domPsi1_eq_of_valueZeroMeanL P K hψ₁
  have h5 : domTheta1 P K ⟨U, hU⟩ = θ₁ := domTheta1_eq_of_valueL P K hθ₁
  have h6 : domEta P K ⟨U, hU⟩ = ⟨U.eta, hη⟩ := Subtype.ext rfl
  have h7 : domW2 P K ⟨U, hU⟩ = W₂ := domW2_eq_of_lowerOrder P K hW₂
  have huxx : domUxx P K ⟨U, hU⟩ = secondDerivL U₂ := by rw [domUxx_def, h1]
  have hphixx : domPhixx P K ⟨U, hU⟩ = secondDerivL Φ₂ := by rw [domPhixx_def, h3]
  have hwxx : domWxx P K ⟨U, hU⟩ = secondDerivL W₂ := by rw [domWxx_def, h7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [systemOperator_u]; exact congrArg Neg.neg h2
  · rw [systemOperator_v]; exact congrArg (· - _) (congrArg (_ • ·) huxx)
  · rw [systemOperator_phi]; exact congrArg Neg.neg h4
  · rw [systemOperator_psi_coe]
    have hp1 : (-(P.α / P.J)) • domPhixx P K ⟨U, hU⟩ = (-(P.α / P.J)) • secondDerivL Φ₂ :=
      congrArg (_ • ·) hphixx
    have hp4 : (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K ⟨U, hU⟩) =
        (P.β / P.J) • DirichletH1.gradientL θ₁ :=
      congrArg (fun z ↦ (P.β / P.J) • DirichletH1.gradientL z) h5
    rw [hp1, hp4]
  · rw [systemOperator_theta]
    have ht1 : (P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K ⟨U, hU⟩) =
        (P.β / P.c) • H1ZeroMean.gradientL ψ₁ :=
      congrArg (fun z ↦ (P.β / P.c) • H1ZeroMean.gradientL z) h4
    have ht2 : (1 / P.c) • domWxx P K ⟨U, hU⟩ = (1 / P.c) • secondDerivL W₂ :=
      congrArg (_ • ·) hwxx
    rw [ht1, ht2]
  · rw [systemOperator_eta]
    exact congrArg₂ Sub.sub (congrArg (fun z ↦ -historyConstL K z) h5)
      (congrArg (historyShiftOp K) h6)

private lemma mul_inner_eq_neg_symm {M E : Type*} [AddCommGroup M] [Module ℝ M]
    [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (L : M →L[ℝ] E) {m n : M} (hm : m = -n) (y : E) :
    c * ⟪L m, y⟫_ℝ = -c * ⟪y, L n⟫_ℝ := by
  rw [hm, map_neg, inner_neg_left, real_inner_comm]
  ring

private lemma inner_lincomb2_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : ℝ) (x₁ x₂ y : E) :
    ⟪c₁ • x₁ - c₂ • x₂, y⟫_ℝ = c₁ * ⟪x₁, y⟫_ℝ - c₂ * ⟪x₂, y⟫_ℝ := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]

private lemma inner_lincomb4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ c₃ c₄ : ℝ) (x₁ x₂ x₃ x₄ y : E) :
    ⟪c₁ • x₁ + c₂ • x₂ + c₃ • x₃ + c₄ • x₄, y⟫_ℝ =
      c₁ * ⟪x₁, y⟫_ℝ + c₂ * ⟪x₂, y⟫_ℝ + c₃ * ⟪x₃, y⟫_ℝ + c₄ * ⟪x₄, y⟫_ℝ := by
  rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]

private lemma inner_sysOp_v (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    P.ρ * ⟪(systemOperator P K U).v, U.1.v⟫_ℝ =
      P.μ * ⟪DirichletH1.gradientL U.1.u, DirichletH1.gradientL (domV1 P K U)⟫_ℝ +
        P.b * ⟪H1ZeroMean.valueL U.1.phi, DirichletH1.gradientL (domV1 P K U)⟫_ℝ := by
  rw [systemOperator_v, (domV1_valueL P K U).symm, inner_lincomb2_sub,
    inner_domUxx_dirichlet P K U, H1ZeroMean.inner_gradient_dirichlet_eq_neg]
  field_simp [P.hρ.ne']
  ring

private lemma inner_sysOp_psi (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    P.J * ⟪((systemOperator P K U).psi : L2ZeroPi), (U.1.psi : L2ZeroPi)⟫_ℝ =
      P.α * ⟪H1ZeroMean.gradientL U.1.phi, H1ZeroMean.gradientL (domPsi1 P K U)⟫_ℝ +
        P.ξ * ⟪H1ZeroMean.valueL U.1.phi, H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        P.b * ⟪DirichletH1.gradientL U.1.u, H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        P.β * ⟪DirichletH1.gradientL (domTheta1 P K U),
          H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ := by
  have hlin : ⟪((systemOperator P K U).psi : L2ZeroPi), (U.1.psi : L2ZeroPi)⟫_ℝ =
      (-(P.α / P.J)) * ⟪domPhixx P K U, H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        (P.ξ / P.J) * ⟪H1ZeroMean.valueL U.1.phi, H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        (P.b / P.J) * ⟪DirichletH1.gradientL U.1.u, H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        (P.β / P.J) * ⟪DirichletH1.gradientL (domTheta1 P K U),
          H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ :=
    (congrArg₂ (inner ℝ) (systemOperator_psi_coe P K U) (domPsi1_valueL P K U).symm).trans
      (inner_lincomb4 _ _ _ _ _ _ _ _ _)
  have hibp := inner_domPhixx_zeroMean P K U (domPsi1 P K U)
  rw [hlin, hibp]
  field_simp [P.hJ.ne']

private lemma inner_sysOp_theta (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    P.c * ⟪(systemOperator P K U).theta, U.1.theta⟫_ℝ =
      -P.β * ⟪DirichletH1.gradientL (domTheta1 P K U),
          H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ +
        ⟪historyConstL K (domTheta1 P K U), U.1.eta⟫_ℝ := by
  rw [systemOperator_theta, (domTheta1_valueL P K U).symm, inner_lincomb2_sub,
    H1ZeroMean.inner_gradient_dirichlet_eq_neg, inner_domWxx_dirichlet P K U]
  have h1 : ⟪H1ZeroMean.valueL (domPsi1 P K U), DirichletH1.gradientL (domTheta1 P K U)⟫_ℝ =
      ⟪DirichletH1.gradientL (domTheta1 P K U), H1ZeroMean.valueL (domPsi1 P K U)⟫_ℝ :=
    real_inner_comm _ _
  have h2 : ⟪DirichletH1.gradientL (historyIntegralL K U.1.eta),
      DirichletH1.gradientL (domTheta1 P K U)⟫_ℝ =
      ⟪historyConstL K (domTheta1 P K U), U.1.eta⟫_ℝ := by
    rw [← DirichletH1.inner_eq, inner_historyIntegralL, real_inner_comm]
  rw [h1, h2]
  field_simp [P.hc.ne']
  ring

/-- **Exact dissipation identity in Lemma `\ref{L2}`:** for every $U \in D(\mathcal{A})$,
$\langle \mathcal{A} U, U \rangle_{\mathcal{H}} =
-\langle T \eta, \eta \rangle_{\mathcal{V}} =
-\frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_x(s)\|_{L^2(0, \pi)}^2\,ds$. -/
theorem inner_systemOperator_self (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    ⟪systemOperator P K U, (U : EnergySpace P K)⟫_ℝ =
      -⟪historyShiftOp K (domEta P K U), U.1.eta⟫_ℝ := by
  have h1 := inner_sysOp_v P K U
  have h2 := mul_inner_eq_neg_symm P.μ DirichletH1.gradientL
    (systemOperator_u P K U) (DirichletH1.gradientL U.1.u)
  have h3 := mul_inner_eq_neg_symm P.ξ H1ZeroMean.valueL
    (systemOperator_phi P K U) (H1ZeroMean.valueL U.1.phi)
  have h4 := mul_inner_eq_neg_symm P.α H1ZeroMean.gradientL
    (systemOperator_phi P K U) (H1ZeroMean.gradientL U.1.phi)
  have h5 := inner_sysOp_psi P K U
  have h6 := mul_inner_eq_neg_symm P.b H1ZeroMean.valueL
    (systemOperator_phi P K U) (DirichletH1.gradientL U.1.u)
  have h7 := mul_inner_eq_neg_symm P.b DirichletH1.gradientL
    (systemOperator_u P K U) (H1ZeroMean.valueL U.1.phi)
  have h8 := inner_sysOp_theta P K U
  have h9 : ⟪(systemOperator P K U).eta, U.1.eta⟫_ℝ =
      -⟪historyConstL K (domTheta1 P K U), U.1.eta⟫_ℝ -
        ⟪historyShiftOp K (domEta P K U), U.1.eta⟫_ℝ := by
    rw [systemOperator_eta, inner_sub_left, inner_neg_left]
  rw [EnergySpace.inner_eq]
  linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Integral expansion of $\langle \mathcal{A} U, U \rangle_{\mathcal{H}}$ via Lemma `\ref{L1}`. -/
theorem inner_systemOperator_self_eq_integral (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    ⟪systemOperator P K U, (U : EnergySpace P K)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL (U.1.eta s)‖ ^ 2 := by
  rw [inner_systemOperator_self]
  have h := inner_historyShiftOp_self K (domEta P K U)
  simp only [domEta_coe] at h
  linarith

/-- **Lemma `\ref{L2}`:** the porous thermoelastic operator $\mathcal{A}$ is monotone on
$\mathcal{H}$: $\langle \mathcal{A} U, U \rangle_{\mathcal{H}} \ge 0$ for all
$U \in D(\mathcal{A})$. -/
theorem systemOperator_monotone (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    0 ≤ ⟪systemOperator P K U, (U : EnergySpace P K)⟫_ℝ := by
  rw [inner_systemOperator_self]
  have h := inner_historyShiftOp_self_nonpos K (domEta P K U)
  rw [domEta_coe] at h
  linarith

/-! ### Section 5: Dirichlet and Neumann Fourier Modes on $(0, \pi)$ -/

private lemma sinFun_memLp (n : ℕ) :
    MemLp (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) 2 (volume.restrict (Ioo 0 Real.pi)) :=
  MemLp.of_bound
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private lemma cosFun_memLp (n : ℕ) :
    MemLp (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) 2 (volume.restrict (Ioo 0 Real.pi)) :=
  MemLp.of_bound
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- $L^2(0, \pi)$ class of $x \mapsto \sin(n x)$. -/
def sinL2 (n : ℕ) : L2ZeroPi := (sinFun_memLp n).toLp (fun x ↦ Real.sin ((n : ℝ) * x))

/-- $L^2(0, \pi)$ class of $x \mapsto \cos(n x)$. -/
def cosL2 (n : ℕ) : L2ZeroPi := (cosFun_memLp n).toLp (fun x ↦ Real.cos ((n : ℝ) * x))

/-- Almost-everywhere evaluation of `sinL2 n` on $(0, \pi)$. -/
theorem sinL2_ae (n : ℕ) :
    (sinL2 n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun x ↦ Real.sin ((n : ℝ) * x) :=
  (sinFun_memLp n).coeFn_toLp

/-- Almost-everywhere evaluation of `cosL2 n` on $(0, \pi)$. -/
theorem cosL2_ae (n : ℕ) :
    (cosL2 n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun x ↦ Real.cos ((n : ℝ) * x) :=
  (cosFun_memLp n).coeFn_toLp

private lemma integral_cos_nat_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioo 0 Real.pi, Real.cos ((n : ℝ) * x) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have hd : HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t))
        (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).sin
    simpa [mul_div_cancel_right₀ _ hn_ne] using hd.div_const (n : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  rw [mul_zero, Real.sin_zero, zero_div, Real.sin_nat_mul_pi n, zero_div, sub_self]

/-- Zero-mean property `cosL2 n ∈ L2ZeroMean` for $n \ge 1$. -/
theorem cosL2_mem_zeroMean {n : ℕ} (hn : 1 ≤ n) : cosL2 n ∈ L2ZeroMean := by
  rw [IntervalSobolev.mem_zeroMeanL2Submodule_iff, integral_congr_ae (cosL2_ae n)]
  exact integral_cos_nat_mul_eq_zero hn

/-- Zero-mean $L_*^2(0, \pi)$ class of $x \mapsto \cos(n x)$ for $n \ge 1$. -/
def cosZeroMeanL2 (n : ℕ) (hn : 1 ≤ n) : L2ZeroMean := ⟨cosL2 n, cosL2_mem_zeroMean hn⟩

@[simp]
theorem coe_cosZeroMeanL2 (n : ℕ) (hn : 1 ≤ n) : (cosZeroMeanL2 n hn : L2ZeroPi) = cosL2 n := by
  rfl

/-- Exact squared $L^2(0, \pi)$ norm $\|\sin(n \cdot)\|_{L^2(0, \pi)}^2 = \pi / 2$ for $n \ge 1$.
-/
theorem norm_sinL2_sq {n : ℕ} (hn : 1 ≤ n) : ‖sinL2 n‖ ^ 2 = Real.pi / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : ∫ x in Ioo 0 Real.pi, inner ℝ (sinL2 n x) (sinL2 n x) =
      ∫ x in Ioo 0 Real.pi, Real.sin ((n : ℝ) * x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [sinL2_ae n] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let F : ℝ → ℝ := fun t ↦ t / 2 - Real.sin ((2 * (n : ℝ)) * t) / (4 * (n : ℝ))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin ((n : ℝ) * x) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hd2 : HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ)) * t) / (4 * (n : ℝ)))
        (Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ)) / (4 * (n : ℝ))) x := by
      have hs : HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ)) * t))
          (Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ))) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * (n : ℝ))).sin
      exact hs.div_const (4 * (n : ℝ))
    have htrig : (1 / 2 : ℝ) -
        Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ)) / (4 * (n : ℝ)) =
        Real.sin ((n : ℝ) * x) ^ 2 := by
      have h2x : (2 * (n : ℝ)) * x = 2 * ((n : ℝ) * x) := by ring
      rw [h2x, Real.cos_two_mul, Real.sin_sq]
      field_simp [hn_ne]
      ring
    simpa only [F, htrig] using hd1.fun_sub hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      _ _)]
  have hsin_pi : Real.sin ((2 * (n : ℝ)) * Real.pi) = 0 := by
    have hcast : (2 * (n : ℝ)) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [hcast, Real.sin_nat_mul_pi]
  simp only [F, zero_div, mul_zero, Real.sin_zero, sub_zero, hsin_pi]

/-- Exact squared $L^2(0, \pi)$ norm $\|\cos(n \cdot)\|_{L^2(0, \pi)}^2 = \pi / 2$ for $n \ge 1$.
-/
theorem norm_cosL2_sq {n : ℕ} (hn : 1 ≤ n) : ‖cosL2 n‖ ^ 2 = Real.pi / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : ∫ x in Ioo 0 Real.pi, inner ℝ (cosL2 n x) (cosL2 n x) =
      ∫ x in Ioo 0 Real.pi, Real.cos ((n : ℝ) * x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [cosL2_ae n] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin ((2 * (n : ℝ)) * t) / (4 * (n : ℝ))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.cos ((n : ℝ) * x) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hd2 : HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ)) * t) / (4 * (n : ℝ)))
        (Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ)) / (4 * (n : ℝ))) x := by
      have hs : HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ)) * t))
          (Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ))) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * (n : ℝ))).sin
      exact hs.div_const (4 * (n : ℝ))
    have htrig : (1 / 2 : ℝ) +
        Real.cos ((2 * (n : ℝ)) * x) * (2 * (n : ℝ)) / (4 * (n : ℝ)) =
        Real.cos ((n : ℝ) * x) ^ 2 := by
      have h2x : (2 * (n : ℝ)) * x = 2 * ((n : ℝ) * x) := by ring
      rw [h2x, Real.cos_two_mul]
      field_simp [hn_ne]
      ring
    simpa only [F, htrig] using hd1.fun_add hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      _ _)]
  have hsin_pi : Real.sin ((2 * (n : ℝ)) * Real.pi) = 0 := by
    have hcast : (2 * (n : ℝ)) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [hcast, Real.sin_nat_mul_pi]
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero, hsin_pi]

private lemma exists_sinModeH2_spec (n : ℕ) :
    ∃ U : Wkp volume domainZeroPi 2 2,
      Wkp.value 2 U =ᵐ[volume.restrict (Ioo 0 Real.pi)] (fun x ↦ Real.sin ((n : ℝ) * x)) ∧
      (W1p.gradient (Wkp.firstOrder 1 U) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x)) := by
  have hf_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) (Ioo 0 Real.pi) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hd1 : deriv (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) =
      fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x) := funext fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sin ((n : ℝ) * y))
        (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).sin
    rw [hd.deriv, mul_comm]
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) =
      fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * Real.cos ((n : ℝ) * y))
        ((n : ℝ) * (-Real.sin ((n : ℝ) * x) * (n : ℝ))) x := by
      simpa using (((hasDerivAt_id x).const_mul (n : ℝ)).cos).const_mul (n : ℝ)
    rw [hd.deriv]
    ring
  have hm0 : MemLp (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) 2 (volume.restrict (Ioo 0 Real.pi)) :=
    sinFun_memLp n
  have hm1 : MemLp (deriv fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) 2
      (volume.restrict (Ioo 0 Real.pi)) := hd1 ▸ (cosFun_memLp n).const_mul _
  have hm2 : MemLp (iteratedDeriv 2 fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) 2
      (volume.restrict (Ioo 0 Real.pi)) := hd2 ▸ (sinFun_memLp n).const_mul _
  obtain ⟨U, h0, h1, h2⟩ := Wkp.exists_two_of_contDiffOn hf_cd hm0 hm1 hm2
  rw [hd1, ← Wkp.firstOrder_one U] at h1
  rw [hd2] at h2
  exact ⟨U, h0, h1, h2⟩

/-- $H^2(0, \pi)$ Dirichlet eigenmode $x \mapsto \sin(n x)$. -/
def sinModeH2 (n : ℕ) : Wkp volume domainZeroPi 2 2 := (exists_sinModeH2_spec n).choose

private lemma sinModeH2_value_ae (n : ℕ) :
    Wkp.value 2 (sinModeH2 n) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ Real.sin ((n : ℝ) * x) :=
  (exists_sinModeH2_spec n).choose_spec.1

private lemma sinModeH2_gradient_ae (n : ℕ) :
    (W1p.gradient (Wkp.firstOrder 1 (sinModeH2 n)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x) :=
  (exists_sinModeH2_spec n).choose_spec.2.1

private lemma sinModeH2_secondDeriv_ae (n : ℕ) :
    (fun x ↦ Wkp.iteratedGradient 1 (sinModeH2 n) x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) :=
  (exists_sinModeH2_spec n).choose_spec.2.2

private theorem sinModeH2_firstOrder_mem_w1p0 (n : ℕ) :
    Wkp.firstOrder 1 (sinModeH2 n) ∈ w1p0Submodule volume domainZeroPi 2 := by
  let u : H1ZeroPi := Wkp.firstOrder 1 (sinModeH2 n)
  have hrep : W1p.intervalRepresentativeL Real.pi_pos u =
      ⟨fun t : Icc (0 : ℝ) Real.pi ↦ Real.sin ((n : ℝ) * t.val),
        Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff Real.pi_pos u _).2
    have hval : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        fun x ↦ Real.sin ((n : ℝ) * x) := by
      dsimp only [u]
      rw [Wkp.value_firstOrder 1]
      exact sinModeH2_value_ae n
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
    rfl
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos,
    W1p.intervalTraceL_apply, hrep]
  exact Prod.ext (by simp) (by dsimp only; exact Real.sin_nat_mul_pi n)

/-- Homogeneous Dirichlet eigenmode $x \mapsto \sin(n x)$ in `DirichletH1`. -/
def sinMode (n : ℕ) : DirichletH1 :=
  ⟨⟨Wkp.firstOrder 1 (sinModeH2 n),
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (sinModeH2_firstOrder_mem_w1p0 n)⟩⟩

@[simp]
theorem sinModeH2_lowerOrder (n : ℕ) :
    Wkp.lowerOrder 1 (sinModeH2 n) = DirichletH1.toW1pL (sinMode n) := by
  rw [DirichletH1.toW1pL_apply]
  exact (Wkp.firstOrder_one (sinModeH2 n)).symm

@[simp]
theorem sinMode_valueL (n : ℕ) : DirichletH1.valueL (sinMode n) = sinL2 n := by
  rw [DirichletH1.valueL_apply]
  change W1p.value (Wkp.firstOrder 1 (sinModeH2 n)) = sinL2 n
  rw [Wkp.value_firstOrder 1]
  exact Lp.ext ((sinModeH2_value_ae n).trans (sinL2_ae n).symm)

@[simp]
theorem sinMode_gradientL (n : ℕ) : DirichletH1.gradientL (sinMode n) = (n : ℝ) • cosL2 n := by
  rw [DirichletH1.gradientL_apply]
  change W1p.gradient (Wkp.firstOrder 1 (sinModeH2 n)) = (n : ℝ) • cosL2 n
  apply Lp.ext
  filter_upwards [sinModeH2_gradient_ae n, Lp.coeFn_smul (n : ℝ) (cosL2 n),
    cosL2_ae n] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]

@[grind =]
theorem sinModeH2_secondDeriv (n : ℕ) :
    secondDerivL (sinModeH2 n) = -((n : ℝ) ^ 2) • sinL2 n := by
  apply secondDerivL_eq_of_iteratedGradient_ae
  filter_upwards [sinModeH2_secondDeriv_ae n,
    Lp.coeFn_smul (-((n : ℝ) ^ 2)) (sinL2 n), sinL2_ae n] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]

theorem norm_sinMode_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖sinMode n‖ ^ 2 = (n : ℝ) ^ 2 * (Real.pi / 2) := by
  rw [DirichletH1.norm_sq_eq, sinMode_gradientL, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_cosL2_sq hn]

private lemma exists_cosModeH2_spec (n : ℕ) :
    ∃ Φ : Wkp volume domainZeroPi 2 2,
      Wkp.value 2 Φ =ᵐ[volume.restrict (Ioo 0 Real.pi)] (fun x ↦ Real.cos ((n : ℝ) * x)) ∧
      (W1p.gradient (Wkp.firstOrder 1 Φ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 Φ x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) := by
  have hf_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) (Ioo 0 Real.pi) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hd1 : deriv (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) =
      fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x) := funext fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.cos ((n : ℝ) * y))
        (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).cos
    rw [hd.deriv]
    ring
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) =
      fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd : HasDerivAt (fun y : ℝ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * y))
        (-(n : ℝ) * (Real.cos ((n : ℝ) * x) * (n : ℝ))) x := by
      simpa using (((hasDerivAt_id x).const_mul (n : ℝ)).sin).const_mul (-(n : ℝ))
    rw [hd.deriv]
    ring
  have hm0 : MemLp (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) 2 (volume.restrict (Ioo 0 Real.pi)) :=
    cosFun_memLp n
  have hm1 : MemLp (deriv fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) 2
      (volume.restrict (Ioo 0 Real.pi)) := hd1 ▸ (sinFun_memLp n).const_mul _
  have hm2 : MemLp (iteratedDeriv 2 fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) 2
      (volume.restrict (Ioo 0 Real.pi)) := hd2 ▸ (cosFun_memLp n).const_mul _
  obtain ⟨Φ, h0, h1, h2⟩ := Wkp.exists_two_of_contDiffOn hf_cd hm0 hm1 hm2
  rw [hd1, ← Wkp.firstOrder_one Φ] at h1
  rw [hd2] at h2
  exact ⟨Φ, h0, h1, h2⟩

/-- $H^2(0, \pi)$ Neumann eigenmode $x \mapsto \cos(n x)$. -/
def cosModeH2 (n : ℕ) : Wkp volume domainZeroPi 2 2 := (exists_cosModeH2_spec n).choose

private lemma cosModeH2_value_ae (n : ℕ) :
    Wkp.value 2 (cosModeH2 n) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ Real.cos ((n : ℝ) * x) :=
  (exists_cosModeH2_spec n).choose_spec.1

private lemma cosModeH2_gradient_ae (n : ℕ) :
    (W1p.gradient (Wkp.firstOrder 1 (cosModeH2 n)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x) :=
  (exists_cosModeH2_spec n).choose_spec.2.1

private lemma cosModeH2_secondDeriv_ae (n : ℕ) :
    (fun x ↦ Wkp.iteratedGradient 1 (cosModeH2 n) x 1) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) :=
  (exists_cosModeH2_spec n).choose_spec.2.2

/-- Vanishing endpoint derivative trace of `cosModeH2 n` at $x = 0$ and $x = \pi$. -/
@[grind =]
theorem cosModeH2_trace_deriv (n : ℕ) :
    W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 (cosModeH2 n)) = 0 := by
  have hrep : W1p.intervalRepresentativeL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 (cosModeH2 n)) =
      ⟨fun t : Icc (0 : ℝ) Real.pi ↦ -(n : ℝ) * Real.sin ((n : ℝ) * t.val),
        continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_subtype_val))⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ _).2
    have hval : (W1p.value (Wkp.derivW1pL 0 Real.pi 2 (cosModeH2 n)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x) := by
      rw [Wkp.value_derivW1pL, ← Wkp.firstOrder_one]
      exact cosModeH2_gradient_ae n
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
    rfl
  rw [W1p.intervalTraceL_apply, hrep]
  refine Prod.ext (by simp) ?_
  change -(n : ℝ) * Real.sin ((n : ℝ) * Real.pi) = 0
  rw [Real.sin_nat_mul_pi n, mul_zero]

private theorem cosModeH2_firstOrder_mem_zeroMean (n : ℕ) (hn : 1 ≤ n) :
    Wkp.firstOrder 1 (cosModeH2 n) ∈ H1ZeroMean := by
  rw [IntervalSobolev.mem_zeroMeanH1Submodule_iff, Wkp.value_firstOrder 1,
    integral_congr_ae (cosModeH2_value_ae n)]
  exact integral_cos_nat_mul_eq_zero hn

/-- Zero-mean Neumann eigenmode $x \mapsto \cos(n x)$ in $H_*^1(0, \pi)$ for $n \ge 1$. -/
def cosMode (n : ℕ) (hn : 1 ≤ n) : H1ZeroMean :=
  ⟨Wkp.firstOrder 1 (cosModeH2 n), cosModeH2_firstOrder_mem_zeroMean n hn⟩

@[simp]
theorem cosModeH2_lowerOrder (n : ℕ) (hn : 1 ≤ n) :
    Wkp.lowerOrder 1 (cosModeH2 n) = H1ZeroMean.toW1pL (cosMode n hn) := by
  rw [H1ZeroMean.toW1pL_apply]
  exact (Wkp.firstOrder_one (cosModeH2 n)).symm

@[grind =]
theorem cosMode_valueL (n : ℕ) (hn : 1 ≤ n) : H1ZeroMean.valueL (cosMode n hn) = cosL2 n := by
  rw [H1ZeroMean.valueL_apply]
  change W1p.value (Wkp.firstOrder 1 (cosModeH2 n)) = cosL2 n
  rw [Wkp.value_firstOrder 1]
  exact Lp.ext ((cosModeH2_value_ae n).trans (cosL2_ae n).symm)

@[grind =]
theorem cosMode_valueZeroMeanL (n : ℕ) (hn : 1 ≤ n) :
    H1ZeroMean.valueZeroMeanL (cosMode n hn) = cosZeroMeanL2 n hn := by
  apply Subtype.ext
  rw [H1ZeroMean.coe_valueZeroMeanL, cosMode_valueL, coe_cosZeroMeanL2]

@[grind =]
theorem cosMode_gradientL (n : ℕ) (hn : 1 ≤ n) :
    H1ZeroMean.gradientL (cosMode n hn) = -(n : ℝ) • sinL2 n := by
  rw [H1ZeroMean.gradientL_apply]
  change W1p.gradient (Wkp.firstOrder 1 (cosModeH2 n)) = -(n : ℝ) • sinL2 n
  apply Lp.ext
  filter_upwards [cosModeH2_gradient_ae n, Lp.coeFn_smul (-(n : ℝ)) (sinL2 n),
    sinL2_ae n] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]

@[grind =]
theorem cosModeH2_secondDeriv (n : ℕ) :
    secondDerivL (cosModeH2 n) = -((n : ℝ) ^ 2) • cosL2 n := by
  apply secondDerivL_eq_of_iteratedGradient_ae
  filter_upwards [cosModeH2_secondDeriv_ae n,
    Lp.coeFn_smul (-((n : ℝ) ^ 2)) (cosL2 n), cosL2_ae n] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]

theorem norm_cosMode_gradientL_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖H1ZeroMean.gradientL (cosMode n hn)‖ ^ 2 = (n : ℝ) ^ 2 * (Real.pi / 2) := by
  rw [cosMode_gradientL, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, norm_sinL2_sq hn]

end Papers.arxiv_2307_04697

end
