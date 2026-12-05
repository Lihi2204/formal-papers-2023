module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Denis Vettoretti, Adolfo Anta, and
Florian Dörfler, "Grid-Forming Hybrid Angle Control: Behavior, Stability, Variants and
Verification", arXiv:2307.09398, https://arxiv.org/abs/2307.09398. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2307_09398.ClosedLoopEquilibria

/-!
# Grid-Forming Hybrid Angle Control: Nonlinear Energy-Based Stability Analysis

This module formalizes the nonlinear energy-based stability analysis of the desired equilibrium
$x^\star = (\delta_r, \zeta^\star, v_{\mathrm{dc},r}, i_d^\star, i_q^\star)$ for the five-state
closed-loop converter dynamics under grid-forming hybrid angle control (HAC), proportional-integral
dc voltage control, and feedforward ac voltage control.

## Main declarations

- `HybridAngleControl.energyFunGeneral`, `HybridAngleControl.energyFun`,
  `HybridAngleControl.energyFunGeneral_fig2`: general five-state energy function, canonical energy
  function with $(c_1, c_2, c_3, c_4, c_5) = (4/\kappa_{\mathrm{dc}}, \kappa_i/2,
  C_{\mathrm{dc}}/2, L/2, L/2)$, and the two-state angle-voltage specialization.
- `HybridAngleControl.localRegion`, `HybridAngleControl.sublevelBasin`: open local angle strip
  $|\delta - \delta_r| < 2\pi$ excluding adjacent angle equilibria and the forward-invariant
  sublevel basin $V(x) < 8 / \kappa_{\mathrm{dc}}$, together with positive definiteness of
  `energyFun` on `localRegion`.
- `HybridAngleControl.GridConnectedConverter.rhoCritical`,
  `HybridAngleControl.rhoCritical_strictAnti_kP`: critical HAC gain ratio $\rho_{\mathrm{critical}}$
  and its strict decrease with respect to the proportional dc voltage gain $\kappa_p$.
- `HybridAngleControl.energyFDeriv`, `HybridAngleControl.hasFDerivAt_energyFun`,
  `HybridAngleControl.energyOrbitalDeriv`,
  `HybridAngleControl.energyOrbitalDeriv_eq_sum_of_squares`, `HybridAngleControl.dissipationFun`:
  exact Fréchet derivative, orbital derivative along `closedLoopField`, exact sum-of-squares
  algebraic decomposition, and continuous nonnegative dissipation lower bound under
  $\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$.
- `HybridAngleControl.energyOrbitalDeriv_zeta_axis_eq_zero`,
  `HybridAngleControl.erratum_strict_dissipation_counterexample`: vanishing of the orbital
  derivative along the integrator-error axis $\hat{x} = (0, \varepsilon, 0, 0, 0)$ and concrete
  positive-parameter witness.
- `HybridAngleControl.existsUnique_globalForwardODESol_of_sublevelBasin`,
  `HybridAngleControl.lyapunov_stable_desiredEquilibrium`,
  `HybridAngleControl.tendsto_desiredEquilibrium_of_sublevelBasin`,
  `HybridAngleControl.closedLoop_locally_asymptotically_stable`,
  `HybridAngleControl.intendedDomain_stability_witness`: unique global forward ODE existence on the
  sublevel basin, Lyapunov stability, asymptotic convergence via LaSalle's invariance principle,
  combined local asymptotic stability theorem, and concrete positive-parameter non-vacuity witness.

## Source correspondence

Formalizes Section 3.3 ("Nonlinear energy-based stability analysis") of `arXiv:2307.09398`:
- `TSG-eq:LF`: `energyFunGeneral`, `energyFun`, `energyFun_eq`, `energyFun_pos_of_ne`
- `TSG-eq:LF derivative`: `energyFDeriv`, `hasFDerivAt_energyFun`, `energyOrbitalDeriv`,
  `hasDerivAt_energyFun_comp`, `energyOrbitalDeriv_eq_sum_of_squares`
- `TSG-eq: condition`: `GridConnectedConverter.rhoCritical`, `rhoCritical_strictAnti_kP`,
  `energyOrbitalDeriv_le_neg_dissipationFun`, `closedLoop_locally_asymptotically_stable`
- `TSG-fig:2`: `energyFunGeneral_fig2`

## Formalization Notes

In Section 3.3 of `arXiv:2307.09398`, the stability condition
$\rho = \kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$
(`TSG-eq: condition`) is stated as yielding strict negativity $\mathrm{d}V(\hat{x})/\mathrm{d}t < 0$
for all $x \neq x^\star$ in the local region. However, in the exact orbital derivative the
integrator error $\hat{\zeta} = \zeta - \zeta^\star$ cancels identically, so
$\mathrm{d}V/\mathrm{d}t = 0$ at every state of the form
$x = x^\star + (0, \varepsilon, 0, 0, 0)$ (`energyOrbitalDeriv_zeta_axis_eq_zero`, witnessed on
strictly positive parameters in `erratum_strict_dissipation_counterexample`). The orbital
derivative is negative semidefinite (`energyOrbitalDeriv_nonpos`) and strictly negative whenever
$(\hat{\delta}, \hat{v}_{\mathrm{dc}}, \hat{i}_d, \hat{i}_q) \neq 0$ on `localRegion`
(`energyOrbitalDeriv_neg_of_ne_reduced`). Local asymptotic stability of $x^\star$ on
`sublevelBasin` nevertheless holds without altering the stability condition, established here via
LaSalle's invariance principle (`tendsto_desiredEquilibrium_of_sublevelBasin`).
-/

@[expose] public section

namespace HybridAngleControl

open Filter Set Topology

/-! ### 1. General and Canonical Energy Functions and Local Region -/

/-- General five-state energy function
$V(\hat{x}) = c_1 (1 - \cos(\hat{\delta}/2)) + c_2 \hat{\zeta}^2 + c_3 \hat{v}_{\mathrm{dc}}^2 +
c_4 \hat{i}_d^2 + c_5 \hat{i}_q^2$. -/
noncomputable def energyFunGeneral (c₁ c₂ c₃ c₄ c₅ : ℝ) (xHat : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  c₁ * (1 - Real.cos (xHat 0 / 2)) + c₂ * xHat 1 ^ 2 + c₃ * xHat 2 ^ 2 +
    c₄ * xHat 3 ^ 2 + c₅ * xHat 4 ^ 2

lemma energyFunGeneral_def (c₁ c₂ c₃ c₄ c₅ : ℝ) (xHat : EuclideanSpace ℝ (Fin 5)) :
    energyFunGeneral c₁ c₂ c₃ c₄ c₅ xHat =
      c₁ * (1 - Real.cos (xHat 0 / 2)) + c₂ * xHat 1 ^ 2 + c₃ * xHat 2 ^ 2 +
        c₄ * xHat 3 ^ 2 + c₅ * xHat 4 ^ 2 := rfl

/-- Two-state angle-and-dc-voltage specialization of the general energy function from the
conceptual illustration of the energy landscape. -/
theorem energyFunGeneral_fig2 (c₂ c₄ c₅ δHat vDcHat : ℝ) :
    energyFunGeneral 2 c₂ (1 / 2) c₄ c₅ (mkState δHat 0 vDcHat 0 0) =
      2 * (1 - Real.cos (δHat / 2)) + (1 / 2) * vDcHat ^ 2 := by
  rw [energyFunGeneral_def]
  simp

/-- Canonical energy (Lyapunov) function associated with the closed-loop converter dynamics around
the desired equilibrium $x^\star$, with weights $(4/\kappa_{\mathrm{dc}}, \kappa_i/2,
C_{\mathrm{dc}}/2, L/2, L/2)$. -/
noncomputable def energyFun (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  energyFunGeneral (4 / p.kDc) (p.kI / 2) (p.cDc / 2) (p.inductance / 2) (p.inductance / 2)
    (x - p.desiredEquilibrium)

lemma energyFun_def (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    energyFun p x =
      energyFunGeneral (4 / p.kDc) (p.kI / 2) (p.cDc / 2) (p.inductance / 2) (p.inductance / 2)
        (x - p.desiredEquilibrium) := rfl

/-- Explicit coordinate expansion of `energyFun p x` around the desired equilibrium $x^\star$. -/
theorem energyFun_eq (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    energyFun p x =
      (4 / p.kDc) * (1 - Real.cos ((x 0 - p.deltaRef) / 2)) +
        (p.kI / 2) * (x 1 - p.desiredEquilibrium 1) ^ 2 +
        (p.cDc / 2) * (x 2 - p.vDcRef) ^ 2 +
        (p.inductance / 2) * (x 3 - p.desiredEquilibrium 3) ^ 2 +
        (p.inductance / 2) * (x 4 - p.desiredEquilibrium 4) ^ 2 := by
  rw [energyFun_def, energyFunGeneral_def]
  simp [PiLp.sub_apply]

/-- Local state-space region $\{x \in \mathbb{R}^5 : |\delta - \delta_r| < 2\pi\}$ around the
desired equilibrium excluding the adjacent angle equilibria $\delta_r \pm 2\pi$. -/
def localRegion (p : GridConnectedConverter) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | |x 0 - p.deltaRef| < 2 * Real.pi}

lemma localRegion_def (p : GridConnectedConverter) :
    localRegion p = {x | |x 0 - p.deltaRef| < 2 * Real.pi} := rfl

@[simp] lemma mem_localRegion_iff (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    x ∈ localRegion p ↔ |x 0 - p.deltaRef| < 2 * Real.pi := Iff.rfl

/-- The local state-space region `localRegion p` is open in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isOpen_localRegion (p : GridConnectedConverter) : IsOpen (localRegion p) := by
  rw [localRegion_def]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ |x 0 - p.deltaRef|) :=
    ((EuclideanSpace.proj (0 : Fin 5)).continuous.sub continuous_const).abs
  exact isOpen_lt hcont continuous_const

/-- The desired equilibrium lies in `localRegion p`. -/
theorem desiredEquilibrium_mem_localRegion (p : GridConnectedConverter) :
    p.desiredEquilibrium ∈ localRegion p := by
  rw [mem_localRegion_iff, GridConnectedConverter.desiredEquilibrium_zero, sub_self, abs_zero]
  positivity

/-- Forward-invariant sublevel basin
$\{x \in \mathrm{localRegion}(p) : V(x) < 8 / \kappa_{\mathrm{dc}}\}$ inside the local region. -/
def sublevelBasin (p : GridConnectedConverter) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | x ∈ localRegion p ∧ energyFun p x < 8 / p.kDc}

lemma sublevelBasin_def (p : GridConnectedConverter) :
    sublevelBasin p = {x | x ∈ localRegion p ∧ energyFun p x < 8 / p.kDc} := rfl

@[simp] lemma mem_sublevelBasin_iff (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    x ∈ sublevelBasin p ↔ x ∈ localRegion p ∧ energyFun p x < 8 / p.kDc := Iff.rfl

/-- The canonical energy function `energyFun p` is continuous on `EuclideanSpace ℝ (Fin 5)`. -/
theorem continuous_energyFun (p : GridConnectedConverter) : Continuous (energyFun p) := by
  have heq : energyFun p = fun x ↦
      (4 / p.kDc) * (1 - Real.cos ((x 0 - p.deltaRef) / 2)) +
        (p.kI / 2) * (x 1 - p.desiredEquilibrium 1) ^ 2 +
        (p.cDc / 2) * (x 2 - p.vDcRef) ^ 2 +
        (p.inductance / 2) * (x 3 - p.desiredEquilibrium 3) ^ 2 +
        (p.inductance / 2) * (x 4 - p.desiredEquilibrium 4) ^ 2 :=
    funext (energyFun_eq p)
  rw [heq]
  have hc : ∀ i : Fin 5, Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  fun_prop

/-- The sublevel basin `sublevelBasin p` is open in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isOpen_sublevelBasin (p : GridConnectedConverter) : IsOpen (sublevelBasin p) := by
  rw [sublevelBasin_def]
  exact (isOpen_localRegion p).inter (isOpen_lt (continuous_energyFun p) continuous_const)

/-- The canonical energy function vanishes at the desired equilibrium $x^\star$. -/
@[simp] theorem energyFun_desiredEquilibrium (p : GridConnectedConverter) :
    energyFun p p.desiredEquilibrium = 0 := by
  rw [energyFun_eq]
  simp

/-- The desired equilibrium belongs to `sublevelBasin p` whenever $\kappa_{\mathrm{dc}} > 0$. -/
theorem desiredEquilibrium_mem_sublevelBasin (p : GridConnectedConverter) (hkDc : 0 < p.kDc) :
    p.desiredEquilibrium ∈ sublevelBasin p := by
  rw [mem_sublevelBasin_iff, energyFun_desiredEquilibrium]
  exact ⟨desiredEquilibrium_mem_localRegion p, by positivity⟩

/-- Nonnegativity of `energyFun p` on $\mathbb{R}^5$ under positive energy weights. -/
theorem energyFun_nonneg (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance)
    (x : EuclideanSpace ℝ (Fin 5)) :
    0 ≤ energyFun p x := by
  rw [energyFun_eq]
  have hcos : 0 ≤ 1 - Real.cos ((x 0 - p.deltaRef) / 2) := sub_nonneg.mpr (Real.cos_le_one _)
  positivity

private lemma sin_half_eq_zero_iff_of_abs_lt {u : ℝ} (hu : |u| < 2 * Real.pi) :
    Real.sin (u / 2) = 0 ↔ u = 0 := by
  constructor
  · intro hsin
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : |(k : ℝ)| * Real.pi < Real.pi := by
      have h1 : |(k : ℝ) * Real.pi| = |u / 2| := by rw [hk]
      rw [abs_mul, abs_of_pos hpi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hk_abs : |(k : ℝ)| < 1 := by nlinarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_abs
      have h2 : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      omega
    subst hk0
    simp at hk
    linarith
  · rintro rfl
    simp

private lemma one_sub_cos_half_eq_zero_iff_of_abs_lt {u : ℝ} (hu : |u| < 2 * Real.pi) :
    1 - Real.cos (u / 2) = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hcos : Real.cos (u / 2) = 1 := by linarith
    have hsin2 : Real.sin (u / 2) ^ 2 = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      rw [hcos] at hsc
      linarith
    have hsin : Real.sin (u / 2) = 0 := sq_eq_zero_iff.mp hsin2
    exact (sin_half_eq_zero_iff_of_abs_lt hu).mp hsin
  · rintro rfl
    simp

/-- On `localRegion p`, `energyFun p x = 0` if and only if $x = x^\star$. -/
theorem energyFun_eq_zero_iff (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ localRegion p) :
    energyFun p x = 0 ↔ x = p.desiredEquilibrium := by
  constructor
  · intro h0
    rw [energyFun_eq] at h0
    have hcos_nn : 0 ≤ 1 - Real.cos ((x 0 - p.deltaRef) / 2) := sub_nonneg.mpr (Real.cos_le_one _)
    have ht0 : 0 ≤ (4 / p.kDc) * (1 - Real.cos ((x 0 - p.deltaRef) / 2)) := by positivity
    have ht1 : 0 ≤ (p.kI / 2) * (x 1 - p.desiredEquilibrium 1) ^ 2 := by positivity
    have ht2 : 0 ≤ (p.cDc / 2) * (x 2 - p.vDcRef) ^ 2 := by positivity
    have ht3 : 0 ≤ (p.inductance / 2) * (x 3 - p.desiredEquilibrium 3) ^ 2 := by positivity
    have ht4 : 0 ≤ (p.inductance / 2) * (x 4 - p.desiredEquilibrium 4) ^ 2 := by positivity
    have hz0 : (4 / p.kDc) * (1 - Real.cos ((x 0 - p.deltaRef) / 2)) = 0 := by linarith
    have hz1 : (p.kI / 2) * (x 1 - p.desiredEquilibrium 1) ^ 2 = 0 := by linarith
    have hz2 : (p.cDc / 2) * (x 2 - p.vDcRef) ^ 2 = 0 := by linarith
    have hz3 : (p.inductance / 2) * (x 3 - p.desiredEquilibrium 3) ^ 2 = 0 := by linarith
    have hz4 : (p.inductance / 2) * (x 4 - p.desiredEquilibrium 4) ^ 2 = 0 := by linarith
    have h1c : 1 - Real.cos ((x 0 - p.deltaRef) / 2) = 0 :=
      (mul_eq_zero.mp hz0).resolve_left (by positivity)
    have hδ : x 0 = p.deltaRef :=
      sub_eq_zero.mp ((one_sub_cos_half_eq_zero_iff_of_abs_lt hx).mp h1c)
    have hζ : x 1 = p.desiredEquilibrium 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by positivity)))
    have hv : x 2 = p.vDcRef :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity)))
    have hid : x 3 = p.desiredEquilibrium 3 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left (by positivity)))
    have hiq : x 4 = p.desiredEquilibrium 4 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz4).resolve_left (by positivity)))
    ext i
    fin_cases i
    · simpa using hδ
    · exact hζ
    · simpa using hv
    · exact hid
    · exact hiq
  · rintro rfl
    exact energyFun_desiredEquilibrium p

/-- Strict positivity of `energyFun p` at every non-equilibrium state in `localRegion p`. -/
theorem energyFun_pos_of_ne (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ localRegion p) (hne : x ≠ p.desiredEquilibrium) :
    0 < energyFun p x := by
  refine lt_of_le_of_ne (energyFun_nonneg p hkDc hkI hcDc hL x) ?_
  intro heq
  exact hne ((energyFun_eq_zero_iff p hkDc hkI hcDc hL hx).mp heq.symm)

/-! ### 2. Critical Gain Ratio and Monotonicity in Proportional DC Voltage Gain -/

namespace GridConnectedConverter

/-- Critical hybrid angle control gain ratio
$\rho_{\mathrm{critical}} = \frac{1}{G_{\mathrm{dc}} + \kappa_p} +
\frac{\mu^2 (i_d^{\star 2} + i_q^{\star 2})}{G_{\mathrm{dc}} + \kappa_p} +
\frac{\mu^2 v_{\mathrm{dc}}^{\star 2}}{R}$. -/
noncomputable def rhoCritical (p : GridConnectedConverter) : ℝ :=
  1 / (p.gDc + p.kP) +
    p.modAmp ^ 2 * (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2) /
      (p.gDc + p.kP) +
    p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance

lemma rhoCritical_def (p : GridConnectedConverter) :
    p.rhoCritical =
      1 / (p.gDc + p.kP) +
        p.modAmp ^ 2 * (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2) /
          (p.gDc + p.kP) +
        p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance := rfl

/-- Positivity of `p.rhoCritical` whenever $G_{\mathrm{dc}} + \kappa_p > 0$ and $R > 0$. -/
theorem rhoCritical_pos (p : GridConnectedConverter)
    (hD : 0 < p.gDc + p.kP) (hR : 0 < p.resistance) :
    0 < p.rhoCritical := by
  rw [rhoCritical_def]
  have h1 : 0 < 1 / (p.gDc + p.kP) := by positivity
  have h2 : 0 ≤ p.modAmp ^ 2 *
      (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2) / (p.gDc + p.kP) := by
    positivity
  have h3 : 0 ≤ p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance := by positivity
  linarith

end GridConnectedConverter

/-- Increasing the proportional dc voltage control gain $\kappa_p$ strictly decreases the critical
HAC gain ratio $\rho_{\mathrm{critical}}$. -/
theorem rhoCritical_strictAnti_kP (p₁ : GridConnectedConverter) {kP₂ : ℝ}
    (hD : 0 < p₁.gDc + p₁.kP) (hkP : p₁.kP < kP₂) :
    ({ p₁ with kP := kP₂ } : GridConnectedConverter).rhoCritical < p₁.rhoCritical := by
  set p₂ : GridConnectedConverter := { p₁ with kP := kP₂ }
  have hD_lt : p₁.gDc + p₁.kP < p₂.gDc + p₂.kP := by
    change p₁.gDc + p₁.kP < p₁.gDc + kP₂
    linarith
  have hD₂ : 0 < p₂.gDc + p₂.kP := hD.trans hD_lt
  have hid : p₂.steadyStateId p₂.deltaRef = p₁.steadyStateId p₁.deltaRef := by
    rw [GridConnectedConverter.steadyStateId_def, GridConnectedConverter.steadyStateId_def,
      GridConnectedConverter.impedanceDenom_def, GridConnectedConverter.impedanceDenom_def]
  have hiq : p₂.steadyStateIq p₂.deltaRef = p₁.steadyStateIq p₁.deltaRef := by
    rw [GridConnectedConverter.steadyStateIq_def, GridConnectedConverter.steadyStateIq_def,
      GridConnectedConverter.impedanceDenom_def, GridConnectedConverter.impedanceDenom_def]
  rw [GridConnectedConverter.rhoCritical_def, GridConnectedConverter.rhoCritical_def, hid, hiq]
  have h1 : 1 / (p₂.gDc + p₂.kP) < 1 / (p₁.gDc + p₁.kP) :=
    one_div_lt_one_div_of_lt hD hD_lt
  have hnum : 0 ≤ p₁.modAmp ^ 2 *
      (p₁.steadyStateId p₁.deltaRef ^ 2 + p₁.steadyStateIq p₁.deltaRef ^ 2) := by positivity
  have h2 : p₁.modAmp ^ 2 *
      (p₁.steadyStateId p₁.deltaRef ^ 2 + p₁.steadyStateIq p₁.deltaRef ^ 2) / (p₂.gDc + p₂.kP) ≤
      p₁.modAmp ^ 2 *
        (p₁.steadyStateId p₁.deltaRef ^ 2 + p₁.steadyStateIq p₁.deltaRef ^ 2) /
          (p₁.gDc + p₁.kP) :=
    div_le_div_of_nonneg_left hnum hD hD_lt.le
  have h3 : p₂.modAmp ^ 2 * p₂.vDcRef ^ 2 / p₂.resistance =
      p₁.modAmp ^ 2 * p₁.vDcRef ^ 2 / p₁.resistance := rfl
  have hm : p₂.modAmp = p₁.modAmp := rfl
  rw [hm, h3]
  linarith

/-! ### 3. Fréchet Derivative, Orbital Derivative, and Dissipation Bound -/

/-- Explicit Fréchet derivative of `energyFun p` at $x \in \mathbb{R}^5$ as a continuous linear
functional on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def energyFDeriv (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  ((2 / p.kDc) * Real.sin ((x 0 - p.deltaRef) / 2)) • EuclideanSpace.proj (0 : Fin 5) +
    (p.kI * (x 1 - p.desiredEquilibrium 1)) • EuclideanSpace.proj (1 : Fin 5) +
    (p.cDc * (x 2 - p.vDcRef)) • EuclideanSpace.proj (2 : Fin 5) +
    (p.inductance * (x 3 - p.desiredEquilibrium 3)) • EuclideanSpace.proj (3 : Fin 5) +
    (p.inductance * (x 4 - p.desiredEquilibrium 4)) • EuclideanSpace.proj (4 : Fin 5)

lemma energyFDeriv_def (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    energyFDeriv p x =
      ((2 / p.kDc) * Real.sin ((x 0 - p.deltaRef) / 2)) • EuclideanSpace.proj (0 : Fin 5) +
        (p.kI * (x 1 - p.desiredEquilibrium 1)) • EuclideanSpace.proj (1 : Fin 5) +
        (p.cDc * (x 2 - p.vDcRef)) • EuclideanSpace.proj (2 : Fin 5) +
        (p.inductance * (x 3 - p.desiredEquilibrium 3)) • EuclideanSpace.proj (3 : Fin 5) +
        (p.inductance * (x 4 - p.desiredEquilibrium 4)) • EuclideanSpace.proj (4 : Fin 5) := rfl

@[simp] lemma energyFDeriv_apply (p : GridConnectedConverter)
    (x h : EuclideanSpace ℝ (Fin 5)) :
    energyFDeriv p x h =
      (2 / p.kDc) * Real.sin ((x 0 - p.deltaRef) / 2) * h 0 +
        p.kI * (x 1 - p.desiredEquilibrium 1) * h 1 +
        p.cDc * (x 2 - p.vDcRef) * h 2 +
        p.inductance * (x 3 - p.desiredEquilibrium 3) * h 3 +
        p.inductance * (x 4 - p.desiredEquilibrium 4) * h 4 := by
  rw [energyFDeriv_def]
  simp [smul_eq_mul]

/-- The canonical energy function `energyFun p` is Fréchet differentiable everywhere with
derivative `energyFDeriv p x`. -/
theorem hasFDerivAt_energyFun (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (energyFun p) (energyFDeriv p x) x := by
  have heq : energyFun p = fun y ↦
      (4 / p.kDc) * (1 - Real.cos ((y 0 - p.deltaRef) / 2)) +
        (p.kI / 2) * (y 1 - p.desiredEquilibrium 1) ^ 2 +
        (p.cDc / 2) * (y 2 - p.vDcRef) ^ 2 +
        (p.inductance / 2) * (y 3 - p.desiredEquilibrium 3) ^ 2 +
        (p.inductance / 2) * (y 4 - p.desiredEquilibrium 4) ^ 2 :=
    funext (energyFun_eq p)
  rw [heq, energyFDeriv_def]
  have h0_scalar :
      HasDerivAt (fun u : ℝ ↦ (4 / p.kDc) * (1 - Real.cos ((u - p.deltaRef) / 2)))
        ((2 / p.kDc) * Real.sin ((x 0 - p.deltaRef) / 2)) (x 0) := by
    have hinner : HasDerivAt (fun u : ℝ ↦ (u - p.deltaRef) / 2) (1 / 2) (x 0) :=
      ((hasDerivAt_id (x 0)).sub_const p.deltaRef).div_const 2
    have hcos : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos ((u - p.deltaRef) / 2))
        (Real.sin ((x 0 - p.deltaRef) / 2) * (1 / 2)) (x 0) := by
      have hc := (Real.hasDerivAt_cos ((x 0 - p.deltaRef) / 2)).comp (x 0) hinner
      simpa [Function.comp_def] using (hc.const_sub (1 : ℝ))
    exact (hcos.const_mul (4 / p.kDc)).congr_deriv (by ring)
  have h0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦ (4 / p.kDc) * (1 - Real.cos ((y 0 - p.deltaRef) / 2)))
      (((2 / p.kDc) * Real.sin ((x 0 - p.deltaRef) / 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) x := by
    simpa [Function.comp_def] using
      h0_scalar.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt
  have hquad : ∀ (i : Fin 5) (a c : ℝ),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (a / 2) * (y i - c) ^ 2)
        ((a * (x i - c)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro i a c
    have hs : HasDerivAt (fun u : ℝ ↦ (a / 2) * (u - c) ^ 2) (a * (x i - c)) (x i) := by
      have hp := ((hasDerivAt_id' (x i)).sub_const c).pow 2
      exact (hp.const_mul (a / 2)).congr_deriv (by ring)
    simpa [Function.comp_def] using
      hs.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact (((h0.add (hquad 1 p.kI (p.desiredEquilibrium 1))).add
    (hquad 2 p.cDc p.vDcRef)).add
    (hquad 3 p.inductance (p.desiredEquilibrium 3))).add
    (hquad 4 p.inductance (p.desiredEquilibrium 4))

/-- Orbital (Lie) derivative of `energyFun p` along `closedLoopField p`. -/
noncomputable def energyOrbitalDeriv (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    ℝ :=
  energyFDeriv p x (closedLoopField p x)

lemma energyOrbitalDeriv_def (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    energyOrbitalDeriv p x = energyFDeriv p x (closedLoopField p x) := rfl

/-- Chain rule for `energyFun p` along any differentiable trajectory solving `closedLoopField p`. -/
theorem hasDerivAt_energyFun_comp (p : GridConnectedConverter) {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {t : ℝ} (hx : HasDerivAt x (closedLoopField p (x t)) t) :
    HasDerivAt (fun s ↦ energyFun p (x s)) (energyOrbitalDeriv p (x t)) t := by
  rw [energyOrbitalDeriv_def]
  exact (hasFDerivAt_energyFun p (x t)).comp_hasDerivAt t hx

/-- Chain rule for `energyFun p` along any within-set differentiable trajectory solving
`closedLoopField p`. -/
theorem hasDerivWithinAt_energyFun_comp (p : GridConnectedConverter)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (closedLoopField p (x t)) s t) :
    HasDerivWithinAt (fun r ↦ energyFun p (x r)) (energyOrbitalDeriv p (x t)) s t := by
  rw [energyOrbitalDeriv_def]
  exact (hasFDerivAt_energyFun p (x t)).comp_hasDerivWithinAt t hx

private lemma cos_sub_cos_eq_half_angle (δ δr : ℝ) :
    Real.cos δ - Real.cos δr =
      2 * (-Real.sin ((δ + δr) / 2)) * Real.sin ((δ - δr) / 2) := by
  have h := Real.cos_sub_cos δ δr
  linarith

private lemma sin_sub_sin_eq_half_angle (δ δr : ℝ) :
    Real.sin δ - Real.sin δr =
      2 * Real.cos ((δ + δr) / 2) * Real.sin ((δ - δr) / 2) := by
  have h := Real.sin_sub_sin δ δr
  linarith

/-- Exact sum-of-squares algebraic decomposition of `energyOrbitalDeriv p x`, showing the exact
cancellation of the integrator error $\hat{\zeta}$, the modulated power coupling, and the
cross-coupling $L\omega_0$ terms. -/
theorem energyOrbitalDeriv_eq_sum_of_squares (p : GridConnectedConverter)
    (hcDc : p.cDc ≠ 0) (hL : p.inductance ≠ 0) (hR : p.resistance ≠ 0)
    (hD : p.gDc + p.kP ≠ 0) (hkI : p.kI ≠ 0) (hkDc : p.kDc ≠ 0) (hZ : p.impedanceDenom ≠ 0)
    (x : EuclideanSpace ℝ (Fin 5)) :
    let s := Real.sin ((x 0 - p.deltaRef) / 2)
    let u₁ := -Real.sin ((x 0 + p.deltaRef) / 2)
    let u₂ := Real.cos ((x 0 + p.deltaRef) / 2)
    let a := 1 - p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
    let b := p.modAmp * p.vDcRef
    let D := p.gDc + p.kP
    energyOrbitalDeriv p x =
      -D * ((x 2 - p.vDcRef) - a / D * s) ^ 2 -
        p.resistance * ((x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s) ^ 2 -
        p.resistance * ((x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s) ^ 2 -
        (2 * (p.kAc / p.kDc) - a ^ 2 / D - b ^ 2 / p.resistance) * s ^ 2 := by
  intro s u₁ u₂ a b D
  have hdc := steadyState_dc_balance p hkI
  have hid := steadyState_id_balance p hZ
  have hiq := steadyState_iq_balance p hZ
  have hcos := cos_sub_cos_eq_half_angle (x 0) p.deltaRef
  have hsin := sin_sub_sin_eq_half_angle (x 0) p.deltaRef
  have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
    dsimp [u₁, u₂]
    simp
  rw [energyOrbitalDeriv_def, energyFDeriv_apply, closedLoopField_zero, closedLoopField_one,
    closedLoopField_two, closedLoopField_three, closedLoopField_four]
  have h2 :
      p.cDc * (x 2 - p.vDcRef) *
        ((-p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
          p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0))) / p.cDc) =
      (x 2 - p.vDcRef) *
        (-(p.gDc + p.kP) * (x 2 - p.vDcRef) - p.kI * (x 1 - p.desiredEquilibrium 1) -
          p.modAmp * ((x 3 - p.desiredEquilibrium 3) * Real.cos (x 0) +
            (x 4 - p.desiredEquilibrium 4) * Real.sin (x 0) +
            p.desiredEquilibrium 3 * (Real.cos (x 0) - Real.cos p.deltaRef) +
            p.desiredEquilibrium 4 * (Real.sin (x 0) - Real.sin p.deltaRef))) := by
    have hbal :
        -p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
          p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0)) =
        -(p.gDc + p.kP) * (x 2 - p.vDcRef) - p.kI * (x 1 - p.desiredEquilibrium 1) -
          p.modAmp * ((x 3 - p.desiredEquilibrium 3) * Real.cos (x 0) +
            (x 4 - p.desiredEquilibrium 4) * Real.sin (x 0) +
            p.desiredEquilibrium 3 * (Real.cos (x 0) - Real.cos p.deltaRef) +
            p.desiredEquilibrium 4 * (Real.sin (x 0) - Real.sin p.deltaRef)) := by
      linarith [hdc]
    rw [hbal]
    field_simp [hcDc]
  have h3 :
      p.inductance * (x 3 - p.desiredEquilibrium 3) *
        ((p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
          p.inductance * p.omega0 * x 4 - p.vGd) / p.inductance) =
      (x 3 - p.desiredEquilibrium 3) *
        (p.modAmp * (x 2 - p.vDcRef) * Real.cos (x 0) +
          p.modAmp * p.vDcRef * (Real.cos (x 0) - Real.cos p.deltaRef) -
          p.resistance * (x 3 - p.desiredEquilibrium 3) -
          p.inductance * p.omega0 * (x 4 - p.desiredEquilibrium 4)) := by
    have hbal :
        p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
          p.inductance * p.omega0 * x 4 - p.vGd =
        p.modAmp * (x 2 - p.vDcRef) * Real.cos (x 0) +
          p.modAmp * p.vDcRef * (Real.cos (x 0) - Real.cos p.deltaRef) -
          p.resistance * (x 3 - p.desiredEquilibrium 3) -
          p.inductance * p.omega0 * (x 4 - p.desiredEquilibrium 4) := by
      linarith [hid]
    rw [hbal]
    field_simp [hL]
  have h4 :
      p.inductance * (x 4 - p.desiredEquilibrium 4) *
        ((p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
          p.inductance * p.omega0 * x 3) / p.inductance) =
      (x 4 - p.desiredEquilibrium 4) *
        (p.modAmp * (x 2 - p.vDcRef) * Real.sin (x 0) +
          p.modAmp * p.vDcRef * (Real.sin (x 0) - Real.sin p.deltaRef) -
          p.resistance * (x 4 - p.desiredEquilibrium 4) +
          p.inductance * p.omega0 * (x 3 - p.desiredEquilibrium 3)) := by
    have hbal :
        p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
          p.inductance * p.omega0 * x 3 =
        p.modAmp * (x 2 - p.vDcRef) * Real.sin (x 0) +
          p.modAmp * p.vDcRef * (Real.sin (x 0) - Real.sin p.deltaRef) -
          p.resistance * (x 4 - p.desiredEquilibrium 4) +
          p.inductance * p.omega0 * (x 3 - p.desiredEquilibrium 3) := by
      linarith [hiq]
    rw [hbal]
    field_simp [hL]
  rw [h2, h3, h4, hcos, hsin]
  have hD' : D ≠ 0 := hD
  field_simp [hkDc, hD', hR]
  dsimp only [s, u₁, u₂, a, b, D]
  linear_combination
    (Real.sin ((x 0 - p.deltaRef) / 2) ^ 2 * p.kDc * p.vDcRef ^ 2 * (p.gDc + p.kP) *
      p.modAmp ^ 2) * (Real.sin_sq_add_cos_sq ((x 0 + p.deltaRef) / 2))

/-- Nonnegative continuous dissipation lower bound appearing in the orbital derivative estimate
`energyOrbitalDeriv p x ≤ -dissipationFun p x`. -/
noncomputable def dissipationFun (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  let s := Real.sin ((x 0 - p.deltaRef) / 2)
  let u₁ := -Real.sin ((x 0 + p.deltaRef) / 2)
  let u₂ := Real.cos ((x 0 + p.deltaRef) / 2)
  let a := 1 - p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
  let b := p.modAmp * p.vDcRef
  let D := p.gDc + p.kP
  D * ((x 2 - p.vDcRef) - a / D * s) ^ 2 +
    p.resistance * ((x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s) ^ 2 +
    p.resistance * ((x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s) ^ 2 +
    2 * (p.kAc / p.kDc - p.rhoCritical) * s ^ 2

lemma dissipationFun_def (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    dissipationFun p x =
      let s := Real.sin ((x 0 - p.deltaRef) / 2)
      let u₁ := -Real.sin ((x 0 + p.deltaRef) / 2)
      let u₂ := Real.cos ((x 0 + p.deltaRef) / 2)
      let a := 1 - p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
      let b := p.modAmp * p.vDcRef
      let D := p.gDc + p.kP
      D * ((x 2 - p.vDcRef) - a / D * s) ^ 2 +
        p.resistance * ((x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s) ^ 2 +
        p.resistance * ((x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s) ^ 2 +
        2 * (p.kAc / p.kDc - p.rhoCritical) * s ^ 2 := rfl

/-- Continuity of the dissipation lower bound `dissipationFun p` on `EuclideanSpace ℝ (Fin 5)`. -/
theorem continuous_dissipationFun (p : GridConnectedConverter) : Continuous (dissipationFun p) := by
  have heq : dissipationFun p = fun x ↦
      (p.gDc + p.kP) *
        ((x 2 - p.vDcRef) -
          (1 - p.modAmp * (p.desiredEquilibrium 3 * (-Real.sin ((x 0 + p.deltaRef) / 2)) +
            p.desiredEquilibrium 4 * Real.cos ((x 0 + p.deltaRef) / 2))) /
          (p.gDc + p.kP) * Real.sin ((x 0 - p.deltaRef) / 2)) ^ 2 +
      p.resistance *
        ((x 3 - p.desiredEquilibrium 3) -
          p.modAmp * p.vDcRef * (-Real.sin ((x 0 + p.deltaRef) / 2)) / p.resistance *
            Real.sin ((x 0 - p.deltaRef) / 2)) ^ 2 +
      p.resistance *
        ((x 4 - p.desiredEquilibrium 4) -
          p.modAmp * p.vDcRef * Real.cos ((x 0 + p.deltaRef) / 2) / p.resistance *
            Real.sin ((x 0 - p.deltaRef) / 2)) ^ 2 +
      2 * (p.kAc / p.kDc - p.rhoCritical) * Real.sin ((x 0 - p.deltaRef) / 2) ^ 2 :=
    funext (dissipationFun_def p)
  rw [heq]
  have hc : ∀ i : Fin 5, Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  fun_prop

/-- Nonnegativity of `dissipationFun p` under the parametric stability condition
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$. -/
theorem dissipationFun_nonneg (p : GridConnectedConverter)
    (hR : 0 < p.resistance) (hD : 0 < p.gDc + p.kP) (hρ : p.rhoCritical < p.kAc / p.kDc)
    (x : EuclideanSpace ℝ (Fin 5)) :
    0 ≤ dissipationFun p x := by
  rw [dissipationFun_def]
  have hgap : 0 < p.kAc / p.kDc - p.rhoCritical := sub_pos.mpr hρ
  positivity

/-- Upper bound `energyOrbitalDeriv p x ≤ -dissipationFun p x` under positive physical and control
parameters. -/
theorem energyOrbitalDeriv_le_neg_dissipationFun (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (x : EuclideanSpace ℝ (Fin 5)) :
    energyOrbitalDeriv p x ≤ -dissipationFun p x := by
  have hZ : p.impedanceDenom ≠ 0 := ne_of_gt (p.impedanceDenom_pos_of_resistance_pos hR)
  rw [energyOrbitalDeriv_eq_sum_of_squares p hcDc.ne' hL.ne' hR.ne' hD.ne' hkI.ne' hkDc.ne' hZ x,
    dissipationFun_def]
  dsimp only
  set s := Real.sin ((x 0 - p.deltaRef) / 2)
  set u₁ := -Real.sin ((x 0 + p.deltaRef) / 2)
  set u₂ := Real.cos ((x 0 + p.deltaRef) / 2)
  set a := 1 - p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
  set b := p.modAmp * p.vDcRef
  set D := p.gDc + p.kP
  have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
    dsimp [u₁, u₂]
    simp
  have hcs : (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂) ^ 2 ≤
      p.desiredEquilibrium 3 ^ 2 + p.desiredEquilibrium 4 ^ 2 := by
    have hsq := sq_nonneg (p.desiredEquilibrium 3 * u₂ - p.desiredEquilibrium 4 * u₁)
    nlinarith [hu]
  have ha_sq : a ^ 2 ≤
      2 + 2 * p.modAmp ^ 2 * (p.desiredEquilibrium 3 ^ 2 + p.desiredEquilibrium 4 ^ 2) := by
    set w := p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
    have h2 : a ^ 2 ≤ 2 + 2 * w ^ 2 := by
      have ha_eq : a = 1 - w := rfl
      rw [ha_eq]
      nlinarith [sq_nonneg (1 + w)]
    have hm : w ^ 2 ≤ p.modAmp ^ 2 * (p.desiredEquilibrium 3 ^ 2 + p.desiredEquilibrium 4 ^ 2) := by
      dsimp only [w]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    linarith
  have ha_div : a ^ 2 / D ≤
      2 * (1 / D) + 2 * (p.modAmp ^ 2 *
        (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2) / D) := by
    rw [GridConnectedConverter.desiredEquilibrium_three,
      GridConnectedConverter.desiredEquilibrium_four] at ha_sq
    have hdiv := div_le_div_of_nonneg_right ha_sq hD.le
    have hrhs : (2 + 2 * p.modAmp ^ 2 *
        (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2)) / D =
        2 * (1 / D) + 2 * (p.modAmp ^ 2 *
          (p.steadyStateId p.deltaRef ^ 2 + p.steadyStateIq p.deltaRef ^ 2) / D) := by ring
    linarith
  have hb_div : b ^ 2 / p.resistance ≤ 2 * (p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance) := by
    have hb_eq : b ^ 2 / p.resistance = p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance := by
      dsimp [b]; ring
    have hnn : 0 ≤ p.modAmp ^ 2 * p.vDcRef ^ 2 / p.resistance := by positivity
    linarith
  have hrho_bound : a ^ 2 / D + b ^ 2 / p.resistance ≤ 2 * p.rhoCritical := by
    rw [GridConnectedConverter.rhoCritical_def]
    dsimp only [D] at ha_div ⊢
    linarith
  have hcoeff : 2 * (p.kAc / p.kDc - p.rhoCritical) ≤
      2 * (p.kAc / p.kDc) - a ^ 2 / D - b ^ 2 / p.resistance := by
    linarith
  have hs_le : 2 * (p.kAc / p.kDc - p.rhoCritical) * s ^ 2 ≤
      (2 * (p.kAc / p.kDc) - a ^ 2 / D - b ^ 2 / p.resistance) * s ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg s)
  linarith

/-- Negative semidefiniteness of `energyOrbitalDeriv p` under the parametric stability condition. -/
theorem energyOrbitalDeriv_nonpos (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) (x : EuclideanSpace ℝ (Fin 5)) :
    energyOrbitalDeriv p x ≤ 0 := by
  have h1 := energyOrbitalDeriv_le_neg_dissipationFun p hcDc hL hR hD hkI hkDc x
  have h2 := dissipationFun_nonneg p hR hD hρ x
  linarith

/-- Characterization of the zero set of `dissipationFun p`. -/
theorem dissipationFun_eq_zero_iff (p : GridConnectedConverter)
    (hR : 0 < p.resistance) (hD : 0 < p.gDc + p.kP) (hρ : p.rhoCritical < p.kAc / p.kDc)
    (x : EuclideanSpace ℝ (Fin 5)) :
    dissipationFun p x = 0 ↔
      Real.sin ((x 0 - p.deltaRef) / 2) = 0 ∧ x 2 = p.vDcRef ∧
        x 3 = p.desiredEquilibrium 3 ∧ x 4 = p.desiredEquilibrium 4 := by
  rw [dissipationFun_def]
  dsimp only
  set s := Real.sin ((x 0 - p.deltaRef) / 2)
  set u₁ := -Real.sin ((x 0 + p.deltaRef) / 2)
  set u₂ := Real.cos ((x 0 + p.deltaRef) / 2)
  set a := 1 - p.modAmp * (p.desiredEquilibrium 3 * u₁ + p.desiredEquilibrium 4 * u₂)
  set b := p.modAmp * p.vDcRef
  set D := p.gDc + p.kP
  have hgap : 0 < p.kAc / p.kDc - p.rhoCritical := sub_pos.mpr hρ
  constructor
  · intro h0
    have ht1 : 0 ≤ D * ((x 2 - p.vDcRef) - a / D * s) ^ 2 := by positivity
    have ht2 : 0 ≤ p.resistance *
        ((x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s) ^ 2 := by positivity
    have ht3 : 0 ≤ p.resistance *
        ((x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s) ^ 2 := by positivity
    have ht4 : 0 ≤ 2 * (p.kAc / p.kDc - p.rhoCritical) * s ^ 2 := by positivity
    have hz1 : D * ((x 2 - p.vDcRef) - a / D * s) ^ 2 = 0 := by linarith
    have hz2 : p.resistance *
        ((x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s) ^ 2 = 0 := by linarith
    have hz3 : p.resistance *
        ((x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s) ^ 2 = 0 := by linarith
    have hz4 : 2 * (p.kAc / p.kDc - p.rhoCritical) * s ^ 2 = 0 := by linarith
    have hs0 : s = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz4).resolve_left (by positivity))
    have hv0 : (x 2 - p.vDcRef) - a / D * s = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hD.ne')
    have hd0 : (x 3 - p.desiredEquilibrium 3) - b * u₁ / p.resistance * s = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hR.ne')
    have hq0 : (x 4 - p.desiredEquilibrium 4) - b * u₂ / p.resistance * s = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hR.ne')
    rw [hs0, mul_zero, sub_zero, sub_eq_zero] at hv0 hd0 hq0
    exact ⟨hs0, hv0, hd0, hq0⟩
  · rintro ⟨hs0, hv, hd, hq⟩
    rw [hs0, hv, hd, hq]
    ring

/-- Strict negativity of `energyOrbitalDeriv p` at every state in `localRegion p` that differs from
$x^\star$ in at least one of the coordinates $(\delta, v_{\mathrm{dc}}, i_d, i_q)$. -/
theorem energyOrbitalDeriv_neg_of_ne_reduced (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ localRegion p)
    (hne : x 0 ≠ p.deltaRef ∨ x 2 ≠ p.vDcRef ∨
      x 3 ≠ p.desiredEquilibrium 3 ∨ x 4 ≠ p.desiredEquilibrium 4) :
    energyOrbitalDeriv p x < 0 := by
  have hle := energyOrbitalDeriv_le_neg_dissipationFun p hcDc hL hR hD hkI hkDc x
  have hpos : 0 < dissipationFun p x := by
    refine lt_of_le_of_ne (dissipationFun_nonneg p hR hD hρ x) ?_
    intro h0
    obtain ⟨hsin, hv, hd, hq⟩ := (dissipationFun_eq_zero_iff p hR hD hρ x).mp h0.symm
    have hδ : x 0 = p.deltaRef :=
      sub_eq_zero.mp ((sin_half_eq_zero_iff_of_abs_lt hx).mp hsin)
    rcases hne with h | h | h | h
    · exact h hδ
    · exact h hv
    · exact h hd
    · exact h hq
  linarith

/-- Exact characterization of the zero set of `energyOrbitalDeriv p` on `localRegion p`: it is the
one-dimensional integrator-error line $(\delta_r, \zeta, v_{\mathrm{dc},r}, i_d^\star, i_q^\star)$.
-/
theorem energyOrbitalDeriv_eq_zero_iff_on_localRegion (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ localRegion p) :
    energyOrbitalDeriv p x = 0 ↔
      x 0 = p.deltaRef ∧ x 2 = p.vDcRef ∧
        x 3 = p.desiredEquilibrium 3 ∧ x 4 = p.desiredEquilibrium 4 := by
  constructor
  · intro h0
    by_contra hnot
    have hne : x 0 ≠ p.deltaRef ∨ x 2 ≠ p.vDcRef ∨
        x 3 ≠ p.desiredEquilibrium 3 ∨ x 4 ≠ p.desiredEquilibrium 4 := by
      tauto
    have hlt := energyOrbitalDeriv_neg_of_ne_reduced p hcDc hL hR hD hkI hkDc hρ hx hne
    linarith
  · rintro ⟨hδ, hv, hd, hq⟩
    rw [energyOrbitalDeriv_def, energyFDeriv_apply, closedLoopField_one, hδ, hv, hd, hq]
    simp

/-! ### 4. Vanishing Along the Integrator-Error Axis (Statement Discrepancy Witness) -/

/-- The orbital derivative `energyOrbitalDeriv p` vanishes identically along the integrator-error
axis $x = x^\star + (0, \varepsilon, 0, 0, 0)$ for every parameter choice $p$ and every
$\varepsilon \in \mathbb{R}$. -/
theorem energyOrbitalDeriv_zeta_axis_eq_zero (p : GridConnectedConverter) (ε : ℝ) :
    energyOrbitalDeriv p (p.desiredEquilibrium + mkState 0 ε 0 0 0) = 0 := by
  rw [energyOrbitalDeriv_def, energyFDeriv_apply, closedLoopField_one]
  simp [PiLp.add_apply]

/-- Concrete strictly-positive-parameter counterexample showing that the stability condition
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$ does not force
`energyOrbitalDeriv` to be strictly negative at every non-equilibrium state in `localRegion`:
at `x = exampleConverter.desiredEquilibrium + mkState 0 1 0 0 0`, `energyOrbitalDeriv` vanishes. -/
theorem erratum_strict_dissipation_counterexample :
    (0 < exampleConverter.cDc ∧ 0 < exampleConverter.gDc ∧ 0 < exampleConverter.inductance ∧
      0 < exampleConverter.resistance ∧ 0 < exampleConverter.omega0 ∧ 0 < exampleConverter.vGd ∧
      0 < exampleConverter.vDcRef ∧ 0 < exampleConverter.deltaRef ∧ 0 < exampleConverter.modAmp ∧
      0 < exampleConverter.kP ∧ 0 < exampleConverter.kI ∧ 0 < exampleConverter.kDc ∧
      0 < exampleConverter.kAc) ∧
    exampleConverter.rhoCritical = 19 / 2 ∧
    exampleConverter.rhoCritical < exampleConverter.kAc / exampleConverter.kDc ∧
    let x := exampleConverter.desiredEquilibrium + mkState 0 1 0 0 0
    x ∈ localRegion exampleConverter ∧
      x ≠ exampleConverter.desiredEquilibrium ∧
      energyOrbitalDeriv exampleConverter x = 0 ∧
      ¬ energyOrbitalDeriv exampleConverter x < 0 := by
  obtain ⟨hpos, hid, hiq, -, -⟩ := erratum_equilibria3_sign_counterexample
  have hrho : exampleConverter.rhoCritical = 19 / 2 := by
    rw [GridConnectedConverter.rhoCritical_def, hid, hiq]
    simp only [exampleConverter_gDc, exampleConverter_kP, exampleConverter_modAmp,
      exampleConverter_vDcRef, exampleConverter_resistance]
    norm_num
  have hcond : exampleConverter.rhoCritical < exampleConverter.kAc / exampleConverter.kDc := by
    rw [hrho, exampleConverter_kAc, exampleConverter_kDc]
    norm_num
  set x := exampleConverter.desiredEquilibrium + mkState 0 1 0 0 0
  have hx_mem : x ∈ localRegion exampleConverter := by
    rw [mem_localRegion_iff]
    simp [x, PiLp.add_apply, Real.pi_pos]
  have hx_ne : x ≠ exampleConverter.desiredEquilibrium := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) heq
    simp [x, PiLp.add_apply] at h1
  have hderiv : energyOrbitalDeriv exampleConverter x = 0 :=
    energyOrbitalDeriv_zeta_axis_eq_zero exampleConverter 1
  exact ⟨hpos, hrho, hcond, hx_mem, hx_ne, hderiv, by linarith⟩

/-! ### 5. Global Forward ODE Existence, Lyapunov Stability, and LaSalle Convergence -/

private lemma abs_lt_two_pi_of_one_sub_cos_lt_two {u : ℝ}
    (hle : |u| ≤ 2 * Real.pi) (hlt : 1 - Real.cos (u / 2) < 2) :
    |u| < 2 * Real.pi := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hcos : Real.cos (u / 2) = -1 := by
    rcases eq_or_eq_neg_of_abs_eq heq with h | h
    · rw [h, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
    · rw [h, show -(2 * Real.pi) / 2 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  linarith

private lemma energySublevel_subset_localRegion (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance)
    {c : ℝ} (hc : c < 8 / p.kDc) :
    {z : EuclideanSpace ℝ (Fin 5) | |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ c} ⊆
      localRegion p := by
  intro z ⟨habs, hz⟩
  rw [energyFun_eq] at hz
  have hq : 0 ≤ (p.kI / 2) * (z 1 - p.desiredEquilibrium 1) ^ 2 +
      (p.cDc / 2) * (z 2 - p.vDcRef) ^ 2 +
      (p.inductance / 2) * (z 3 - p.desiredEquilibrium 3) ^ 2 +
      (p.inductance / 2) * (z 4 - p.desiredEquilibrium 4) ^ 2 := by positivity
  have h1 : (4 / p.kDc) * (1 - Real.cos ((z 0 - p.deltaRef) / 2)) < 8 / p.kDc := by linarith
  have h2 : 1 - Real.cos ((z 0 - p.deltaRef) / 2) < 2 := by
    have hmul : (4 / p.kDc) * (1 - Real.cos ((z 0 - p.deltaRef) / 2)) < (4 / p.kDc) * 2 := by
      linarith [show (4 / p.kDc) * 2 = 8 / p.kDc by ring]
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  exact abs_lt_two_pi_of_one_sub_cos_lt_two habs h2

private lemma isCompact_energySublevel (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (c : ℝ) :
    IsCompact
      {z : EuclideanSpace ℝ (Fin 5) | |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ c} := by
  have hclosed : IsClosed
      {z : EuclideanSpace ℝ (Fin 5) | |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ c} := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 5) ↦ |z 0 - p.deltaRef|) :=
      ((EuclideanSpace.proj (0 : Fin 5)).continuous.sub continuous_const).abs
    exact (isClosed_le hcont0 continuous_const).inter
      (isClosed_le (continuous_energyFun p) continuous_const)
  have hbdd : Bornology.IsBounded
      {z : EuclideanSpace ℝ (Fin 5) | |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ c} := by
    let c₀ := max c 0
    let R := Real.sqrt ((2 * Real.pi) ^ 2 + 2 * c₀ / p.kI + 2 * c₀ / p.cDc +
      2 * c₀ / p.inductance + 2 * c₀ / p.inductance)
    refine (Metric.isBounded_closedBall (x := p.desiredEquilibrium) (r := R)).subset ?_
    intro z ⟨habs, hz⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [energyFun_eq] at hz
    have hcos_nn : 0 ≤ 1 - Real.cos ((z 0 - p.deltaRef) / 2) := sub_nonneg.mpr (Real.cos_le_one _)
    have ht0 : 0 ≤ (4 / p.kDc) * (1 - Real.cos ((z 0 - p.deltaRef) / 2)) := by positivity
    have ht1 : 0 ≤ (p.kI / 2) * (z 1 - p.desiredEquilibrium 1) ^ 2 := by positivity
    have ht2 : 0 ≤ (p.cDc / 2) * (z 2 - p.vDcRef) ^ 2 := by positivity
    have ht3 : 0 ≤ (p.inductance / 2) * (z 3 - p.desiredEquilibrium 3) ^ 2 := by positivity
    have ht4 : 0 ≤ (p.inductance / 2) * (z 4 - p.desiredEquilibrium 4) ^ 2 := by positivity
    have hc₀ : c ≤ c₀ := le_max_left c 0
    have h0_sq : (z 0 - p.desiredEquilibrium 0) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      rw [GridConnectedConverter.desiredEquilibrium_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h1_sq : (z 1 - p.desiredEquilibrium 1) ^ 2 ≤ 2 * c₀ / p.kI := by
      rw [le_div_iff₀ hkI]; linarith
    have h2_sq : (z 2 - p.desiredEquilibrium 2) ^ 2 ≤ 2 * c₀ / p.cDc := by
      rw [GridConnectedConverter.desiredEquilibrium_two, le_div_iff₀ hcDc]; linarith
    have h3_sq : (z 3 - p.desiredEquilibrium 3) ^ 2 ≤ 2 * c₀ / p.inductance := by
      rw [le_div_iff₀ hL]; linarith
    have h4_sq : (z 4 - p.desiredEquilibrium 4) ^ 2 ≤ 2 * c₀ / p.inductance := by
      rw [le_div_iff₀ hL]; linarith
    have hnorm_sq : ‖z - p.desiredEquilibrium‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hR_nn : 0 ≤ (2 * Real.pi) ^ 2 + 2 * c₀ / p.kI + 2 * c₀ / p.cDc +
          2 * c₀ / p.inductance + 2 * c₀ / p.inductance := by
        have hc₀_nn : 0 ≤ c₀ := le_max_right c 0
        positivity
      rw [Real.sq_sqrt hR_nn]
      linarith
    exact le_of_sq_le_sq hnorm_sq (Real.sqrt_nonneg _)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma antitoneOn_energyFun_of_sol (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) {x₀ : EuclideanSpace ℝ (Fin 5)}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x) :
    AntitoneOn (energyFun p ∘ x) (Ici 0) := by
  intro a ha b _ hab
  have hcont : ContinuousOn (energyFun p ∘ x) (Ici a) :=
    (continuous_energyFun p).continuousOn.comp
      (hx.continuousOn.mono (Ici_subset_Ici.mpr ha)) (mapsTo_univ _ _)
  have hd : ∀ s ∈ Ici a,
      HasDerivWithinAt (energyFun p ∘ x) (energyOrbitalDeriv p (x s)) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_energyFun_comp p (hx.hasDerivWithinAt_Ici (ha.trans hs))
  have hle : ∀ s ∈ Ici a, energyOrbitalDeriv p (x s) ≤ -(0 : ℝ) * (energyFun p ∘ x) s :=
    fun s _ ↦ by simpa using energyOrbitalDeriv_nonpos p hcDc hL hR hD hkI hkDc hρ (x s)
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hd hle hab

/-- **Unique global forward ODE existence on the sublevel basin**: under
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$, every initial state
$x_0 \in \mathrm{sublevelBasin}(p)$ admits a unique global forward solution on $[0, \infty)$
staying inside the compact sublevel set $K = \{z : |z_0 - \delta_r| \le 2\pi \land V(z) \le V(x_0)\}
\subset \mathrm{localRegion}(p)$. -/
theorem existsUnique_globalForwardODESol_of_sublevelBasin (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : x₀ ∈ sublevelBasin p) :
    let K : Set (EuclideanSpace ℝ (Fin 5)) :=
      {z | |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ energyFun p x₀}
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ K) ∧
      (∀ t ∈ Ici 0, energyFun p (x t) ≤ energyFun p x₀) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ y →
        EqOn y x (Ici 0) := by
  intro K
  have hK_compact : IsCompact K := isCompact_energySublevel p hkDc hkI hcDc hL (energyFun p x₀)
  have hK_sub : K ⊆ localRegion p :=
    energySublevel_subset_localRegion p hkDc hkI hcDc hL hx₀.2
  have hsub : {z ∈ localRegion p | energyFun p z ≤ energyFun p x₀} ⊆ K :=
    fun z ⟨hz_loc, hz_le⟩ ↦ ⟨hz_loc.le, hz_le⟩
  exact ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt (isOpen_localRegion p)
    (locallyLipschitz_closedLoopField p).locallyLipschitzOn hK_compact hK_sub hx₀.1 hsub
    (fun z _ ↦ hasFDerivAt_energyFun p z)
    (fun z _ ↦ energyOrbitalDeriv_nonpos p hcDc hL hR hD hkI hkDc hρ z)

private lemma jordan_one_sub_cos_half {u : ℝ} (hu : |u| ≤ Real.pi) :
    u ^ 2 / (2 * Real.pi ^ 2) ≤ 1 - Real.cos (u / 2) := by
  have hident : 1 - Real.cos (u / 2) = 2 * Real.sin (u / 4) ^ 2 := by
    have h := Real.cos_two_mul' (u / 4)
    have hsc := Real.sin_sq_add_cos_sq (u / 4)
    have h2 : 2 * (u / 4) = u / 2 := by ring
    rw [h2] at h
    linarith
  rw [hident]
  have h0 : 0 ≤ |u| / 4 := by positivity
  have hle : |u| / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hj := Real.mul_le_sin h0 hle
  have hsin_sq : Real.sin (|u| / 4) ^ 2 = Real.sin (u / 4) ^ 2 := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_nonpos hu0, neg_div, Real.sin_neg, neg_sq]
  have hsq : (2 / Real.pi * (|u| / 4)) ^ 2 ≤ Real.sin (u / 4) ^ 2 := by
    rw [← hsin_sq]
    exact pow_le_pow_left₀ (by positivity) hj 2
  have hlhs : 2 * (2 / Real.pi * (|u| / 4)) ^ 2 = u ^ 2 / (2 * Real.pi ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    rw [sq_abs]
    ring
  linarith

private lemma abs_lt_pi_of_cos_half_pos {u : ℝ}
    (hu : |u| < 2 * Real.pi) (hcos : 0 < Real.cos (u / 2)) :
    |u| < Real.pi := by
  by_contra hnot
  have hge : Real.pi / 2 ≤ |u| / 2 := by linarith [not_lt.mp hnot]
  have hle : |u| / 2 ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
  have hnonpos : Real.cos (|u| / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge hle
  have hceq : Real.cos (|u| / 2) = Real.cos (u / 2) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_nonpos hu0, neg_div, Real.cos_neg]
  linarith

/-- **Lyapunov stability of the desired equilibrium**: under
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$, for every
$\varepsilon > 0$ there exists $\eta > 0$ such that every initial state with
$\|x_0 - x^\star\| < \eta$ lies in `sublevelBasin p` and every global forward ODE solution
starting at $x_0$ remains within distance $\varepsilon$ of $x^\star$ for all $t \ge 0$. -/
theorem lyapunov_stable_desiredEquilibrium (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) :
    ∀ ε > 0, ∃ η > 0, ∀ x₀ : EuclideanSpace ℝ (Fin 5),
      ‖x₀ - p.desiredEquilibrium‖ < η →
      x₀ ∈ sublevelBasin p ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x →
        ∀ t ≥ 0, ‖x t - p.desiredEquilibrium‖ < ε := by
  intro ε hε
  let m : ℝ :=
    min (2 / (p.kDc * Real.pi ^ 2)) (min (p.kI / 2) (min (p.cDc / 2) (p.inductance / 2)))
  have hm_pos : 0 < m := by
    dsimp [m]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hm0 : m ≤ 2 / (p.kDc * Real.pi ^ 2) := min_le_left _ _
  have hm1 : m ≤ p.kI / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ p.cDc / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ≤ p.inductance / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcoerc : ∀ z : EuclideanSpace ℝ (Fin 5), |z 0 - p.deltaRef| ≤ Real.pi →
      m * ‖z - p.desiredEquilibrium‖ ^ 2 ≤ energyFun p z := by
    intro z hz
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, energyFun_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      GridConnectedConverter.desiredEquilibrium_zero, GridConnectedConverter.desiredEquilibrium_two]
    have hj := jordan_one_sub_cos_half hz
    have h0 : m * (z 0 - p.deltaRef) ^ 2 ≤
        (4 / p.kDc) * (1 - Real.cos ((z 0 - p.deltaRef) / 2)) := by
      calc m * (z 0 - p.deltaRef) ^ 2
          ≤ (2 / (p.kDc * Real.pi ^ 2)) * (z 0 - p.deltaRef) ^ 2 :=
            mul_le_mul_of_nonneg_right hm0 (sq_nonneg _)
        _ = (4 / p.kDc) * ((z 0 - p.deltaRef) ^ 2 / (2 * Real.pi ^ 2)) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hkDc.ne', hpi]
            ring
        _ ≤ (4 / p.kDc) * (1 - Real.cos ((z 0 - p.deltaRef) / 2)) :=
            mul_le_mul_of_nonneg_left hj (by positivity)
    have h1 : m * (z 1 - p.desiredEquilibrium 1) ^ 2 ≤
        (p.kI / 2) * (z 1 - p.desiredEquilibrium 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have h2 : m * (z 2 - p.vDcRef) ^ 2 ≤ (p.cDc / 2) * (z 2 - p.vDcRef) ^ 2 :=
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have h3 : m * (z 3 - p.desiredEquilibrium 3) ^ 2 ≤
        (p.inductance / 2) * (z 3 - p.desiredEquilibrium 3) ^ 2 :=
      mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
    have h4 : m * (z 4 - p.desiredEquilibrium 4) ^ 2 ≤
        (p.inductance / 2) * (z 4 - p.desiredEquilibrium 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
    linarith
  let r : ℝ := min ε Real.pi
  have hr_pos : 0 < r := lt_min hε Real.pi_pos
  have hr_le : r ≤ ε := min_le_left _ _
  let B : ℝ := min (m * r ^ 2) (4 / p.kDc)
  have hB_pos : 0 < B := lt_min (by positivity) (by positivity)
  have hcont := Metric.continuousAt_iff.mp
    ((continuous_energyFun p).continuousAt (x := p.desiredEquilibrium)) B hB_pos
  obtain ⟨η₀, hη₀, hVη⟩ := hcont
  let η : ℝ := min η₀ Real.pi
  have hη_pos : 0 < η := lt_min hη₀ Real.pi_pos
  refine ⟨η, hη_pos, fun x₀ hx₀ ↦ ?_⟩
  have hVx₀_lt : energyFun p x₀ < B := by
    have hd := hVη (show dist x₀ p.desiredEquilibrium < η₀ by
      rw [dist_eq_norm]; exact hx₀.trans_le (min_le_left _ _))
    rw [Real.dist_eq, energyFun_desiredEquilibrium, sub_zero,
      abs_of_nonneg (energyFun_nonneg p hkDc hkI hcDc hL x₀)] at hd
    exact hd
  have hx₀_loc : x₀ ∈ localRegion p := by
    rw [mem_localRegion_iff]
    have h0 : |x₀ 0 - p.deltaRef| ≤ ‖x₀ - p.desiredEquilibrium‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (x₀ - p.desiredEquilibrium) (0 : Fin 5)
    have hlt_pi : ‖x₀ - p.desiredEquilibrium‖ < Real.pi := hx₀.trans_le (min_le_right _ _)
    linarith [Real.pi_pos]
  have hx₀_basin : x₀ ∈ sublevelBasin p := by
    refine ⟨hx₀_loc, hVx₀_lt.trans_le ((min_le_right _ _).trans ?_)⟩
    have : (4 : ℝ) ≤ 8 := by norm_num
    exact div_le_div_of_nonneg_right this hkDc.le
  refine ⟨hx₀_basin, fun x hx t ht ↦ ?_⟩
  have hanti := antitoneOn_energyFun_of_sol p hcDc hL hR hD hkI hkDc hρ hx
  have hVt_le : energyFun p (x t) ≤ energyFun p x₀ := by
    simpa [hx.apply_zero] using hanti le_rfl ht ht
  have hVt_lt_B : energyFun p (x t) < B := hVt_le.trans_lt hVx₀_lt
  have hcos_pos : 0 < Real.cos ((x t 0 - p.deltaRef) / 2) := by
    have hVt_lt4 : energyFun p (x t) < 4 / p.kDc := hVt_lt_B.trans_le (min_le_right _ _)
    rw [energyFun_eq] at hVt_lt4
    have hq : 0 ≤ (p.kI / 2) * (x t 1 - p.desiredEquilibrium 1) ^ 2 +
        (p.cDc / 2) * (x t 2 - p.vDcRef) ^ 2 +
        (p.inductance / 2) * (x t 3 - p.desiredEquilibrium 3) ^ 2 +
        (p.inductance / 2) * (x t 4 - p.desiredEquilibrium 4) ^ 2 := by positivity
    have h1 : (4 / p.kDc) * (1 - Real.cos ((x t 0 - p.deltaRef) / 2)) < (4 / p.kDc) * 1 := by
      linarith
    have h2 : 1 - Real.cos ((x t 0 - p.deltaRef) / 2) < 1 :=
      lt_of_mul_lt_mul_left h1 (by positivity)
    linarith
  have hδ_lt_pi : |x t 0 - p.deltaRef| < Real.pi :=
    abs_lt_pi_of_cos_half_pos (hx.mem_domain ht) hcos_pos
  have hnorm_sq : m * ‖x t - p.desiredEquilibrium‖ ^ 2 < m * r ^ 2 :=
    (hcoerc (x t) hδ_lt_pi.le).trans_lt (hVt_lt_B.trans_le (min_le_left _ _))
  have hsq_lt : ‖x t - p.desiredEquilibrium‖ ^ 2 < r ^ 2 :=
    lt_of_mul_lt_mul_left hnorm_sq hm_pos.le
  have hlt_r : ‖x t - p.desiredEquilibrium‖ < r := by
    nlinarith [norm_nonneg (x t - p.desiredEquilibrium), hr_pos]
  exact hlt_r.trans_le hr_le

private noncomputable def coerciveAnglePotential (u : ℝ) : ℝ :=
  if |u| ≤ 2 * Real.pi then 1 - Real.cos (u / 2) else 2 + (|u| - 2 * Real.pi) ^ 2

private lemma continuous_coerciveAnglePotential : Continuous coerciveAnglePotential := by
  have h1 : Continuous (fun u : ℝ ↦ 1 - Real.cos (u / 2)) := by fun_prop
  have h2 : Continuous (fun u : ℝ ↦ 2 + (|u| - 2 * Real.pi) ^ 2) := by fun_prop
  refine Continuous.if_le h1 h2 continuous_abs continuous_const ?_
  intro u hu
  have hcos : Real.cos (u / 2) = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hu with h | h
    · rw [h, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
    · rw [h, show -(2 * Real.pi) / 2 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  rw [hu, hcos]
  ring

private lemma coerciveAnglePotential_nonneg (u : ℝ) : 0 ≤ coerciveAnglePotential u := by
  dsimp [coerciveAnglePotential]
  split_ifs
  · exact sub_nonneg.mpr (Real.cos_le_one _)
  · positivity

private lemma abs_lt_two_pi_of_coerciveAnglePotential_lt_two {u : ℝ}
    (hlt : coerciveAnglePotential u < 2) : |u| < 2 * Real.pi := by
  dsimp [coerciveAnglePotential] at hlt
  split_ifs at hlt with hle
  · exact abs_lt_two_pi_of_one_sub_cos_lt_two hle hlt
  · linarith [sq_nonneg (|u| - 2 * Real.pi)]

private noncomputable def coerciveEnergyFun (p : GridConnectedConverter)
    (z : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (4 / p.kDc) * coerciveAnglePotential (z 0 - p.deltaRef) +
    (p.kI / 2) * (z 1 - p.desiredEquilibrium 1) ^ 2 +
    (p.cDc / 2) * (z 2 - p.vDcRef) ^ 2 +
    (p.inductance / 2) * (z 3 - p.desiredEquilibrium 3) ^ 2 +
    (p.inductance / 2) * (z 4 - p.desiredEquilibrium 4) ^ 2

private lemma continuous_coerciveEnergyFun (p : GridConnectedConverter) :
    Continuous (coerciveEnergyFun p) := by
  have hc : ∀ i : Fin 5, Continuous (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 5) ↦
      coerciveAnglePotential (z 0 - p.deltaRef)) :=
    continuous_coerciveAnglePotential.comp ((hc 0).sub continuous_const)
  unfold coerciveEnergyFun
  fun_prop

private lemma coerciveEnergyFun_eq_energyFun_of_mem_localRegion (p : GridConnectedConverter)
    {z : EuclideanSpace ℝ (Fin 5)} (hz : z ∈ localRegion p) :
    coerciveEnergyFun p z = energyFun p z := by
  rw [coerciveEnergyFun, energyFun_eq, coerciveAnglePotential, ite_eq_left hz.le]

private lemma mem_localRegion_of_coerciveEnergyFun_lt (p : GridConnectedConverter)
    (hkDc : 0 < p.kDc) (hkI : 0 < p.kI) (hcDc : 0 < p.cDc) (hL : 0 < p.inductance)
    {z : EuclideanSpace ℝ (Fin 5)} (hlt : coerciveEnergyFun p z < 8 / p.kDc) :
    z ∈ localRegion p := by
  unfold coerciveEnergyFun at hlt
  have hq : 0 ≤ (p.kI / 2) * (z 1 - p.desiredEquilibrium 1) ^ 2 +
      (p.cDc / 2) * (z 2 - p.vDcRef) ^ 2 +
      (p.inductance / 2) * (z 3 - p.desiredEquilibrium 3) ^ 2 +
      (p.inductance / 2) * (z 4 - p.desiredEquilibrium 4) ^ 2 := by positivity
  have h1 : (4 / p.kDc) * coerciveAnglePotential (z 0 - p.deltaRef) < (4 / p.kDc) * 2 := by
    linarith [show (4 / p.kDc) * 2 = 8 / p.kDc by ring]
  have h2 : coerciveAnglePotential (z 0 - p.deltaRef) < 2 :=
    lt_of_mul_lt_mul_left h1 (by positivity)
  exact abs_lt_two_pi_of_coerciveAnglePotential_lt_two h2

/-- **LaSalle asymptotic convergence on the sublevel basin**: under
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$, every global forward ODE
solution starting in `sublevelBasin p` converges to the desired equilibrium $x^\star$ and its
energy decays to $0$ as $t \to +\infty$. -/
theorem tendsto_desiredEquilibrium_of_sublevelBasin (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : x₀ ∈ sublevelBasin p) {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x) :
    Tendsto x atTop (𝓝 p.desiredEquilibrium) ∧
      Tendsto (fun t ↦ energyFun p (x t)) atTop (𝓝 0) := by
  have hanti := antitoneOn_energyFun_of_sol p hcDc hL hR hD hkI hkDc hρ hx
  let y : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ x (t + 1)
  have hy_mem : ∀ t ≥ 0, y t ∈ localRegion p := fun t ht ↦ hx.mem_domain (by linarith)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (closedLoopField p (y t)) t := fun t ht ↦ by
    have hd := hx.hasDerivAt (show 0 < t + 1 by linarith)
    have hshift : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id' t).add_const 1
    simpa [y, Function.comp_def, one_smul] using hd.scomp t hshift
  have hy0_lt : coerciveEnergyFun p (y 0) < 8 / p.kDc := by
    rw [coerciveEnergyFun_eq_energyFun_of_mem_localRegion p (hy_mem 0 le_rfl)]
    have hle : energyFun p (x 1) ≤ energyFun p x₀ := by
      simpa [hx.apply_zero] using hanti le_rfl (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    exact (show energyFun p (y 0) ≤ energyFun p x₀ by simpa [y] using hle).trans_lt hx₀.2
  have hK_eq : {z : EuclideanSpace ℝ (Fin 5) | coerciveEnergyFun p z ≤ coerciveEnergyFun p (y 0)} =
      {z : EuclideanSpace ℝ (Fin 5) |
        |z 0 - p.deltaRef| ≤ 2 * Real.pi ∧ energyFun p z ≤ coerciveEnergyFun p (y 0)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hloc := mem_localRegion_of_coerciveEnergyFun_lt p hkDc hkI hcDc hL (hz.trans_lt hy0_lt)
      rw [coerciveEnergyFun_eq_energyFun_of_mem_localRegion p hloc] at hz
      exact ⟨hloc.le, hz⟩
    · rintro ⟨habs, hz⟩
      have hloc := energySublevel_subset_localRegion p hkDc hkI hcDc hL hy0_lt ⟨habs, hz⟩
      rwa [coerciveEnergyFun_eq_energyFun_of_mem_localRegion p hloc]
  have hK_compact : IsCompact
      {z : EuclideanSpace ℝ (Fin 5) | coerciveEnergyFun p z ≤ coerciveEnergyFun p (y 0)} := by
    rw [hK_eq]
    exact isCompact_energySublevel p hkDc hkI hcDc hL (coerciveEnergyFun p (y 0))
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (coerciveEnergyFun p ∘ y) (energyOrbitalDeriv p (y t))
      (Ici t) t := by
    intro t ht
    have hd : HasDerivWithinAt (energyFun p ∘ y) (energyOrbitalDeriv p (y t)) (Ici t) t :=
      (hasDerivAt_energyFun_comp p (hy_deriv t ht)).hasDerivWithinAt
    refine hd.congr (fun s hs ↦ ?_) ?_
    · exact coerciveEnergyFun_eq_energyFun_of_mem_localRegion p (hy_mem s (ht.trans hs))
    · exact coerciveEnergyFun_eq_energyFun_of_mem_localRegion p (hy_mem t ht)
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 5),
      (∀ t ≥ 0, HasDerivAt z (closedLoopField p (z t)) t) →
      (∀ t ≥ 0, z t ∈ {w | coerciveEnergyFun p w ≤ coerciveEnergyFun p (y 0) ∧
        dissipationFun p w = 0}) →
      ∀ t ≥ 0, z t = p.desiredEquilibrium := by
    intro z hz_deriv hz_in
    have hz_red : ∀ s ≥ 0, z s 0 = p.deltaRef ∧ z s 2 = p.vDcRef ∧
        z s 3 = p.desiredEquilibrium 3 ∧ z s 4 = p.desiredEquilibrium 4 := by
      intro s hs
      obtain ⟨hz_sub, hz_diss⟩ := hz_in s hs
      have hloc := mem_localRegion_of_coerciveEnergyFun_lt p hkDc hkI hcDc hL
        (hz_sub.trans_lt hy0_lt)
      obtain ⟨hsin, hv, hd, hq⟩ := (dissipationFun_eq_zero_iff p hR hD hρ (z s)).mp hz_diss
      exact ⟨sub_eq_zero.mp ((sin_half_eq_zero_iff_of_abs_lt hloc).mp hsin), hv, hd, hq⟩
    intro t ht
    have hproj : HasDerivWithinAt (fun s ↦ z s 2) (closedLoopField p (z t) 2) (Ici 0) t := by
      have h1 : HasDerivAt (fun s ↦ z s 2) (closedLoopField p (z t) 2) t := by
        simpa [Function.comp_def] using
          (EuclideanSpace.proj (2 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hz_deriv t ht)
      exact h1.hasDerivWithinAt
    have hconst : HasDerivWithinAt (fun s ↦ z s 2) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) p.vDcRef).congr
        (fun s hs ↦ (hz_red s hs).2.1) (hz_red t ht).2.1
    have hfield2 : closedLoopField p (z t) 2 = 0 := by
      have heq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq hproj hconst
      simpa using DFunLike.congr_fun heq (1 : ℝ)
    obtain ⟨hδ, hv, hd, hq⟩ := hz_red t ht
    rw [closedLoopField_two, hδ, hv, hd, hq] at hfield2
    have hnum : -p.kP * (p.vDcRef - p.vDcRef) - p.kI * z t 1 - p.gDc * p.vDcRef -
        p.modAmp * (p.desiredEquilibrium 3 * Real.cos p.deltaRef +
          p.desiredEquilibrium 4 * Real.sin p.deltaRef) = 0 :=
      (div_eq_zero_iff.mp hfield2).resolve_right hcDc.ne'
    have hdc := steadyState_dc_balance p hkI.ne'
    have hζ : z t 1 = p.desiredEquilibrium 1 := by
      have hmul : p.kI * (z t 1 - p.desiredEquilibrium 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hkI.ne')
    ext i
    fin_cases i
    · simpa using hδ
    · exact hζ
    · simpa using hv
    · exact hd
    · exact hq
  have hy_tendsto : Tendsto y atTop (𝓝 p.desiredEquilibrium) :=
    ODE.tendsto_of_lasalle (continuous_closedLoopField p) hy_deriv
      (continuous_coerciveEnergyFun p) hK_compact (continuous_dissipationFun p)
      (dissipationFun_nonneg p hR hD hρ) hVd
      (fun t _ ↦ energyOrbitalDeriv_le_neg_dissipationFun p hcDc hL hR hD hkI hkDc (y t)) hinv
  have hx_tendsto : Tendsto x atTop (𝓝 p.desiredEquilibrium) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    simpa [y, Function.comp_def, sub_add_cancel] using hy_tendsto.comp hsub
  have hV_tendsto : Tendsto (fun t ↦ energyFun p (x t)) atTop (𝓝 0) := by
    have hc := (continuous_energyFun p).continuousAt.tendsto.comp hx_tendsto
    simpa [Function.comp_def, energyFun_desiredEquilibrium] using hc
  exact ⟨hx_tendsto, hV_tendsto⟩

/-- **Local asymptotic stability of the closed-loop converter equilibrium**: under positive
physical/control parameters and $\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} >
\rho_{\mathrm{critical}}$, the desired equilibrium $x^\star$ is Lyapunov stable and attracts every
trajectory initialized in the open sublevel basin `sublevelBasin p`, each of which exists uniquely
globally forward in time inside `localRegion p`. -/
theorem closedLoop_locally_asymptotically_stable (p : GridConnectedConverter)
    (hcDc : 0 < p.cDc) (hL : 0 < p.inductance) (hR : 0 < p.resistance)
    (hD : 0 < p.gDc + p.kP) (hkI : 0 < p.kI) (hkDc : 0 < p.kDc)
    (hρ : p.rhoCritical < p.kAc / p.kDc) :
    (∀ x₀ ∈ sublevelBasin p, ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ y →
        EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 p.desiredEquilibrium) ∧
      Tendsto (fun t ↦ energyFun p (x t)) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x₀ : EuclideanSpace ℝ (Fin 5),
      ‖x₀ - p.desiredEquilibrium‖ < η →
      x₀ ∈ sublevelBasin p ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (closedLoopField p) (localRegion p) x₀ x →
        ∀ t ≥ 0, ‖x t - p.desiredEquilibrium‖ < ε) := by
  refine ⟨fun x₀ hx₀ ↦ ?_, lyapunov_stable_desiredEquilibrium p hcDc hL hR hD hkI hkDc hρ⟩
  obtain ⟨x, hx, -, -, huniq⟩ :=
    existsUnique_globalForwardODESol_of_sublevelBasin p hcDc hL hR hD hkI hkDc hρ hx₀
  obtain ⟨htx, htV⟩ :=
    tendsto_desiredEquilibrium_of_sublevelBasin p hcDc hL hR hD hkI hkDc hρ hx₀ hx
  exact ⟨x, hx, huniq, htx, htV⟩

/-- Concrete strictly-positive-parameter non-vacuity witness showing that `exampleConverter`
satisfies all physical positivity hypotheses and the stability condition
$\kappa_{\mathrm{ac}} / \kappa_{\mathrm{dc}} > \rho_{\mathrm{critical}}$ with non-zero
steady-state currents and integrator state, and admits an explicit non-equilibrium initial state
in `sublevelBasin exampleConverter` whose unique global forward ODE trajectory converges to
`exampleConverter.desiredEquilibrium`. -/
theorem intendedDomain_stability_witness :
    (0 < exampleConverter.cDc ∧ 0 < exampleConverter.gDc ∧ 0 < exampleConverter.inductance ∧
      0 < exampleConverter.resistance ∧ 0 < exampleConverter.omega0 ∧ 0 < exampleConverter.vGd ∧
      0 < exampleConverter.vDcRef ∧ 0 < exampleConverter.deltaRef ∧ 0 < exampleConverter.modAmp ∧
      0 < exampleConverter.kP ∧ 0 < exampleConverter.kI ∧ 0 < exampleConverter.kDc ∧
      0 < exampleConverter.kAc) ∧
    exampleConverter.steadyStateId exampleConverter.deltaRef = -3 / 2 ∧
    exampleConverter.steadyStateIq exampleConverter.deltaRef = 1 / 2 ∧
    exampleConverter.steadyStateZeta exampleConverter.deltaRef = -2 ∧
    exampleConverter.rhoCritical < exampleConverter.kAc / exampleConverter.kDc ∧
    let x₀ := exampleConverter.desiredEquilibrium + mkState (Real.pi / 2) 1 0 0 0
    x₀ ≠ exampleConverter.desiredEquilibrium ∧
      x₀ ∈ sublevelBasin exampleConverter ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (closedLoopField exampleConverter)
          (localRegion exampleConverter) x₀ x ∧
        (∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
          ODE.IsGlobalForwardODESol (closedLoopField exampleConverter)
            (localRegion exampleConverter) x₀ y → EqOn y x (Ici 0)) ∧
        Tendsto x atTop (𝓝 exampleConverter.desiredEquilibrium) := by
  obtain ⟨hpos, hid, hiq, -, -⟩ := erratum_equilibria3_sign_counterexample
  obtain ⟨-, -, hcond, -, -, -, -⟩ := erratum_strict_dissipation_counterexample
  have hzeta : exampleConverter.steadyStateZeta exampleConverter.deltaRef = -2 := by
    rw [GridConnectedConverter.steadyStateZeta_def, hid, hiq]
    simp only [exampleConverter_gDc, exampleConverter_vDcRef, exampleConverter_modAmp,
      exampleConverter_deltaRef, exampleConverter_kI, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  set x₀ := exampleConverter.desiredEquilibrium + mkState (Real.pi / 2) 1 0 0 0
  have hx₀_ne : x₀ ≠ exampleConverter.desiredEquilibrium := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) heq
    simp [x₀, PiLp.add_apply] at h1
  have hx₀_loc : x₀ ∈ localRegion exampleConverter := by
    rw [mem_localRegion_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [x₀, PiLp.add_apply, GridConnectedConverter.desiredEquilibrium_zero, mkState_zero,
      add_sub_cancel_left]
    rw [abs_of_pos (by linarith)]
    linarith
  have hx₀_basin : x₀ ∈ sublevelBasin exampleConverter := by
    refine ⟨hx₀_loc, ?_⟩
    rw [energyFun_eq]
    simp only [x₀, PiLp.add_apply, GridConnectedConverter.desiredEquilibrium_zero,
      GridConnectedConverter.desiredEquilibrium_two, mkState_zero, mkState_one, mkState_two,
      mkState_three, mkState_four, add_sub_cancel_left, add_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      exampleConverter_kDc, exampleConverter_kI, exampleConverter_cDc, exampleConverter_inductance]
    have hcos_pos : 0 < Real.cos (Real.pi / 2 / 2) := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
      positivity
    linarith
  have hD : 0 < exampleConverter.gDc + exampleConverter.kP := by simp
  obtain ⟨hstab, -⟩ := closedLoop_locally_asymptotically_stable exampleConverter
    (by simp) (by simp) (by simp) hD (by simp) (by simp) hcond
  obtain ⟨x, hx, huniq, htend, -⟩ := hstab x₀ hx₀_basin
  exact ⟨hpos, hid, hiq, hzeta, hcond, hx₀_ne, hx₀_basin, x, hx, huniq, htend⟩

end HybridAngleControl
