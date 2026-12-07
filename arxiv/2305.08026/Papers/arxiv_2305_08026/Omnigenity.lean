module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Dudt, Alan G. Goodman, Rory
   Conlin, Dario Panici, Egemen Kolemen, "Magnetic Fields with General Omnigenity",
   arXiv:2305.08026 (v3), https://arxiv.org/abs/2305.08026, DOI:
   https://doi.org/10.1017/S0022377824000151. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_08026.CoordinateMap
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Omnigenity, Parameter-Space Scaling, and Target Configurations

This module formalizes the exact omnigenity theorem (bounce-distance invariance), parameter-space
dimension and asymptotic scaling, quasi-symmetry factorization and strict separation from general
omnigenity, optimization residuals and confinement error metrics, and the concrete non-QS target
configurations from Sections 2.3–2.4 and Section 3 of:

* Daniel W. Dudt, Alan G. Goodman, Rory Conlin, Dario Panici, and Egemen Kolemen,
  *Magnetic Fields with General Omnigenity*, Journal of Plasma Physics **90** (2024), 905900120
  (`arXiv:2305.08026v3`).

## Main results

* `compHelicityCoord_bounce_diff` (Eqs. 2.13a–c): the helicity coordinate difference between
  conjugate bounce points $\pm\eta$ along any field line equals $\Delta h = 4\eta$, independent of
  $\rho$, $\alpha$, and all variation coefficients $x_{lmn}$.
* `modelBounceDistance_poloidal`, `modelBounceDistance_toroidal`, `modelBounceDistance_helical`,
  `modelBounceDistance_independent_of_alpha`, `hasDerivAt_modelBounceDistance_alpha`: exact
  closed-form Boozer bounce distance $\delta(\rho, \eta, \alpha)$ across all three helicity classes
  and its exact invariance with respect to the field line label $\alpha$
  ($\partial\delta / \partial\alpha = 0$, Section 2.4, lines 304–318; Section 3, line 359).
* `card_paramIndexSet`, `compHelicityCoord_quasiSymmetric_of_Nα_eq_zero`,
  `quasiSymmetric_target_factors_through_h`, `paramCount_cubic_vs_quadratic`, and
  `paramCount_isTheta_cubic_and_quadratic`: dimension $(L_\rho + 1)(M_\eta + 1)(2N_\alpha + 1)$ of
  the omnigenous parameter space, quasi-symmetry reduction $B = B(h(\rho, \eta))$ at $N_\alpha = 0$,
  and exact $\Theta(M_\eta^3)$ vs $\Theta(M_\eta^2)$ asymptotic scaling (Section 2.4,
  lines 322–326).
* `wellWeight_bounds`, `omnigenityResidual_eq_zero_iff`, `multiObjectiveCost_eq_zero_iff`,
  `meanRelativeOmnigenityError_nonneg_and_eq_zero_iff`, and
  `normalizedQuasiSymmetryError_bounds_and_eq_zero_iff`: properties of the well weighting
  function (Eq. 2.10), multi-objective residual (Eq. 3.1), scalar omnigenity error (Eq. 3.2), and
  normalized Boozer quasi-symmetry error (Eq. 3.3).
* `concrete_configurations_amplitude_bounds` and
  `concrete_configurations_omnigenous_and_non_quasiSymmetric`: verification of Eq. (2.9), the
  single-valuedness bound $\sum m |x_{lmn}| < 2$, straight $B_{\max}$ contours, and strict
  separation from quasi-symmetry ($B \neq \tilde{B}(\rho, h)$) for the Figure 2 OP, Section 3.2 OH,
  and Section 3.3 OT target configurations.
-/

namespace Papers.arxiv_2305_08026

open Real Filter Asymptotics
open scoped BigOperators Real

public section

/-! ## Section 2.4: Exact Omnigenity and Bounce-Distance Invariance (Eqs. 2.13a–c) -/

/-- **Main Helicity Bounce Difference Identity (Section 2.4, Eqs. 2.13a–c, lines 308–317)**:
For any resolution `res`, any coefficient array `x`, any flux surface label `ρ`, any well
coordinate `η`, and any field line label `α`, the difference in $h$ between conjugate bounce
points $+\eta$ and $-\eta$ is identically $4\eta$:
$$\Delta h = h(\rho, +\eta, \alpha) - h(\rho, -\eta, \alpha) = 4\eta.$$
The Chebyshev-Fourier series cancels identically because $F_m(+\eta) - F_m(-\eta) = 0$ for all
$m \ge 0$. -/
theorem compHelicityCoord_bounce_diff
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    compHelicityCoord res x ρ η α - compHelicityCoord res x ρ (-η) α = 4 * η := by
  simp only [compHelicityCoord_def, fourierMode_natCast_neg]
  ring

/-- The bounce distance $\delta(\rho, \eta, \alpha) = \sqrt{\Delta\theta_B^2 + \Delta\zeta_B^2}$ in
Boozer coordinates between the conjugate bounce points $(\rho, -\eta, \alpha)$ and
$(\rho, +\eta, \alpha)$ along field line $\alpha$ (Section 2.4, lines 304–318). -/
noncomputable def modelBounceDistance (h : Helicity) (iotabar : ℝ)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) : ℝ :=
  let pPos := modelBoozerCoords h iotabar res x ρ η α
  let pNeg := modelBoozerCoords h iotabar res x ρ (-η) α
  bounceDistance (pPos.1 - pNeg.1) (pPos.2 - pNeg.2)

theorem modelBounceDistance_def (h : Helicity) (iotabar : ℝ)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBounceDistance h iotabar res x ρ η α =
      bounceDistance
        ((modelBoozerCoords h iotabar res x ρ η α).1 -
          (modelBoozerCoords h iotabar res x ρ (-η) α).1)
        ((modelBoozerCoords h iotabar res x ρ η α).2 -
          (modelBoozerCoords h iotabar res x ρ (-η) α).2) := by rfl

/-- Along any fixed field line $\alpha$, the displacement $(\Delta\theta_B, \Delta\zeta_B)$ between
conjugate bounce points $\pm\eta$ satisfies the straight field line relation
$\Delta\theta_B = \iotabar \Delta\zeta_B$ under the non-resonance condition
$N - M\iotabar \neq 0$ (Section 2.4, line 305). -/
theorem modelBoozerCoords_bounce_straight_fieldLine
    {h : Helicity} {iotabar : ℝ} (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    (modelBoozerCoords h iotabar res x ρ η α).1 -
      (modelBoozerCoords h iotabar res x ρ (-η) α).1 =
    iotabar *
      ((modelBoozerCoords h iotabar res x ρ η α).2 -
        (modelBoozerCoords h iotabar res x ρ (-η) α).2) := by
  obtain ⟨_, _, hN0⟩ := Helicity.isNonDegenerate_of_nonResonant hdenom
  rw [modelBoozerCoords_def, modelBoozerCoords_def, computationalToBoozer_def,
    computationalToBoozer_def]
  split_ifs with hM hN
  · ring
  · have hi : iotabar ≠ 0 := (hN0 hN).2
    field_simp [hi]
    ring
  · ring

private theorem modelBounceDistance_of_delta_zeta
    {h : Helicity} {iotabar : ℝ} (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α c : ℝ)
    (hζ : (modelBoozerCoords h iotabar res x ρ η α).2 -
      (modelBoozerCoords h iotabar res x ρ (-η) α).2 = c * (4 * η)) :
    modelBounceDistance h iotabar res x ρ η α = 4 * |c| * √(1 + iotabar ^ 2) * |η| := by
  rw [modelBounceDistance_def,
    modelBoozerCoords_bounce_straight_fieldLine hdenom res x ρ η α,
    bounceDistance_along_fieldLine, hζ, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

/-- **Poloidal Bounce Distance Formula ($M = 0, N \neq 0$, Section 2.4, Eqs. 2.12a & 2.13)**:
For any poloidal omnigenous model ($M = 0, N \neq 0$), the Boozer bounce distance between conjugate
bounce points $\pm\eta$ equals
$$\delta(\rho, \eta, \alpha) = \frac{4\sqrt{1 + \iotabar^2}}{|N|} |\eta|,$$
independent of the field line label $\alpha$, the flux surface $\rho$, and all variation parameters
$x_{lmn}$. -/
theorem modelBounceDistance_poloidal {h : Helicity} (hp : h.IsPoloidal) (iotabar : ℝ)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBounceDistance h iotabar res x ρ η α =
      (4 * √(1 + iotabar ^ 2) / |(h.N : ℝ)|) * |η| := by
  rw [Helicity.isPoloidal_iff] at hp
  rcases hp with ⟨hM, hN⟩
  have hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0 := by
    simp [hM, Int.cast_ne_zero.mpr hN]
  have hζ :
      (modelBoozerCoords h iotabar res x ρ η α).2 -
        (modelBoozerCoords h iotabar res x ρ (-η) α).2 =
      (1 / (h.N : ℝ)) * (4 * η) := by
    rw [modelBoozerCoords_def, modelBoozerCoords_def, computationalToBoozer_def,
      computationalToBoozer_def]
    simp only [hM, ↓reduceIte]
    linear_combination (1 / (h.N : ℝ)) * compHelicityCoord_bounce_diff res x ρ η α
  rw [modelBounceDistance_of_delta_zeta hdenom res x ρ η α (1 / (h.N : ℝ)) hζ,
    one_div, abs_inv]
  ring

/-- **Toroidal Bounce Distance Formula ($M \neq 0, N = 0, \iotabar \neq 0$, Section 2.4,
Eqs. 2.12b & 2.13)**:
For any toroidal omnigenous model ($M \neq 0, N = 0, \iotabar \neq 0$), the Boozer bounce distance
between conjugate bounce points $\pm\eta$ equals
$$\delta(\rho, \eta, \alpha) = \frac{4\sqrt{1 + \iotabar^2}}{|\iotabar|} |\eta|,$$
independent of $\alpha$, $\rho$, and $x_{lmn}$. -/
theorem modelBounceDistance_toroidal {h : Helicity} (ht : h.IsToroidal)
    {iotabar : ℝ} (hiota : iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBounceDistance h iotabar res x ρ η α =
      (4 * √(1 + iotabar ^ 2) / |iotabar|) * |η| := by
  rw [Helicity.isToroidal_iff] at ht
  rcases ht with ⟨hM, hN⟩
  have hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0 := by
    simp [hN, mul_ne_zero (Int.cast_ne_zero.mpr hM) hiota]
  have hζ :
      (modelBoozerCoords h iotabar res x ρ η α).2 -
        (modelBoozerCoords h iotabar res x ρ (-η) α).2 =
      (-1 / iotabar) * (4 * η) := by
    rw [modelBoozerCoords_def, modelBoozerCoords_def, computationalToBoozer_def,
      computationalToBoozer_def]
    simp only [hM, hN, ↓reduceIte]
    linear_combination (-1 / iotabar) * compHelicityCoord_bounce_diff res x ρ η α
  rw [modelBounceDistance_of_delta_zeta hdenom res x ρ η α (-1 / iotabar) hζ,
    abs_div, abs_neg, abs_one]
  ring

/-- **Helical Bounce Distance Formula ($M \neq 0, N \neq 0, N - M\iotabar \neq 0$, Section 2.4,
Eqs. 2.12c & 2.13)**:
For any non-resonant helical omnigenous model ($M \neq 0, N \neq 0, N - M\iotabar \neq 0$), the
Boozer bounce distance between conjugate bounce points $\pm\eta$ equals
$$\delta(\rho, \eta, \alpha) = \frac{4|M|\sqrt{1 + \iotabar^2}}{|N - M\iotabar|} |\eta|,$$
independent of $\alpha$, $\rho$, and $x_{lmn}$. -/
theorem modelBounceDistance_helical {h : Helicity} (hh : h.IsHelical) {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBounceDistance h iotabar res x ρ η α =
      (4 * |(h.M : ℝ)| * √(1 + iotabar ^ 2) / |(h.N : ℝ) - (h.M : ℝ) * iotabar|) * |η| := by
  rw [Helicity.isHelical_iff] at hh
  rcases hh with ⟨hM, hN⟩
  have hζ :
      (modelBoozerCoords h iotabar res x ρ η α).2 -
        (modelBoozerCoords h iotabar res x ρ (-η) α).2 =
      ((h.M : ℝ) / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * (4 * η) := by
    rw [modelBoozerCoords_def, modelBoozerCoords_def, computationalToBoozer_def,
      computationalToBoozer_def]
    simp only [hM, hN, ↓reduceIte]
    linear_combination
      ((h.M : ℝ) / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * compHelicityCoord_bounce_diff res x ρ η α
  rw [modelBounceDistance_of_delta_zeta hdenom res x ρ η α
    ((h.M : ℝ) / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) hζ, abs_div]
  ring

/-- **Omnigenity Bounce-Distance Invariance Theorem (Section 2.4, lines 304–318; Section 3,
line 359)**:
Under the non-resonance condition $N - M\iotabar \neq 0$, the bounce distance
$\delta(\rho, \eta, \alpha)$ between equal-$B$ bounce points $\pm\eta$ is independent of the field
line label $\alpha$. -/
theorem modelBounceDistance_independent_of_alpha
    {h : Helicity} {iotabar : ℝ} (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α₁ α₂ : ℝ) :
    modelBounceDistance h iotabar res x ρ η α₁ =
      modelBounceDistance h iotabar res x ρ η α₂ := by
  obtain ⟨hnd, _, hN0⟩ := Helicity.isNonDegenerate_of_nonResonant hdenom
  rcases h.trichotomy hnd with hp | ht | hh
  · rw [modelBounceDistance_poloidal hp iotabar res x ρ η α₁,
      modelBounceDistance_poloidal hp iotabar res x ρ η α₂]
  · have hi : iotabar ≠ 0 := (hN0 ((Helicity.isToroidal_iff h).mp ht).2).2
    rw [modelBounceDistance_toroidal ht hi res x ρ η α₁,
      modelBounceDistance_toroidal ht hi res x ρ η α₂]
  · rw [modelBounceDistance_helical hh hdenom res x ρ η α₁,
      modelBounceDistance_helical hh hdenom res x ρ η α₂]

/-- The partial derivative $\partial\delta / \partial\alpha$ of the bounce distance with respect to
the field line label $\alpha$ exists and vanishes identically:
$\frac{\partial\delta}{\partial\alpha} = 0$ (Section 3, line 359). -/
theorem hasDerivAt_modelBounceDistance_alpha
    {h : Helicity} {iotabar : ℝ} (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    HasDerivAt (fun α' => modelBounceDistance h iotabar res x ρ η α') 0 α := by
  have hconst :
      (fun α' => modelBounceDistance h iotabar res x ρ η α') =
        fun _ => modelBounceDistance h iotabar res x ρ η 0 := by
    ext α'
    exact modelBounceDistance_independent_of_alpha hdenom res x ρ η α' 0
  rw [hconst]
  exact hasDerivAt_const α _

/-! ## Section 2.4: Parameter Space Dimension and Quasi-Symmetry Subspace ($N_\alpha = 0$) -/

/-- The finite index set $[0, L_\rho] \times [0, M_\eta] \times [-N_\alpha, N_\alpha]$ of mode
indices $(l, m, n)$ for the parameters $x_{lmn}$ in Eq. (2.7) (Section 2.4, line 322). -/
@[expose] def paramIndexSet (res : CompResolution) : Finset (ℕ × ℕ × ℤ) :=
  (Finset.Iic res.Lρ) ×ˢ ((Finset.Iic res.Mη) ×ˢ (Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ)))

theorem paramIndexSet_def (res : CompResolution) :
    paramIndexSet res =
      (Finset.Iic res.Lρ) ×ˢ
        ((Finset.Iic res.Mη) ×ˢ (Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ))) := by rfl

theorem mem_paramIndexSet {res : CompResolution} {idx : ℕ × ℕ × ℤ} :
    idx ∈ paramIndexSet res ↔
      idx.1 ≤ res.Lρ ∧ idx.2.1 ≤ res.Mη ∧ -(res.Nα : ℤ) ≤ idx.2.2 ∧ idx.2.2 ≤ (res.Nα : ℤ) := by
  simp only [paramIndexSet_def, Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc]

/-- **Parameter Space Dimension Formula (Section 2.4, line 322)**:
The total number of coefficients $x_{lmn}$ used to describe an omnigenous magnetic field in
Eq. (2.7) is $(L_\rho + 1)(M_\eta + 1)(2N_\alpha + 1)$. -/
theorem card_paramIndexSet (res : CompResolution) :
    (paramIndexSet res).card = (res.Lρ + 1) * (res.Mη + 1) * (2 * res.Nα + 1) := by
  unfold paramIndexSet
  rw [Finset.card_product, Finset.card_product, Nat.card_Iic, Nat.card_Iic, Int.card_Icc]
  have hN : ((res.Nα : ℤ) + 1 - -(res.Nα : ℤ)).toNat = 2 * res.Nα + 1 := by omega
  rw [hN]
  ring

/-- **Quasi-Symmetry Subspace Reduction ($N_\alpha = 0$, Section 2.2, line 178 & Section 2.4,
line 323)**:
When $N_\alpha = 0$, the computational coordinate $h(\rho, \eta, \alpha)$ is independent of the
field line label $\alpha$, so the magnetic well shape is identical on all field lines. -/
theorem compHelicityCoord_quasiSymmetric_of_Nα_eq_zero
    {res : CompResolution} (hQS : res.Nα = 0)
    (x : ℕ → ℕ → ℤ → ℝ) (ρ η α₁ α₂ : ℝ) :
    compHelicityCoord res x ρ η α₁ = compHelicityCoord res x ρ η α₂ := by
  simp [compHelicityCoord_def, hQS]

/-- **Quasi-Symmetry Factorization ($B = B(h(\rho, \eta))$, Section 2.2, line 161 & Section 2.4,
line 323)**:
When $N_\alpha = 0$ and the amplitude bound $\sum_{l,m,n} m |x_{lmn}| < 2$ holds, any well profile
$B(\rho, \eta)$ factors through the helicity coordinate $h(\rho, \eta, \alpha)$ alone on every flux
surface $\rho \in [0, 1]$: there exists $\tilde{B}(\rho, h)$ such that
$B(\rho, \eta) = \tilde{B}(\rho, h(\rho, \eta, \alpha))$ for all $\eta, \alpha \in \mathbb{R}$. -/
theorem quasiSymmetric_target_factors_through_h
    {res : CompResolution} (hQS : res.Nα = 0)
    {x : ℕ → ℕ → ℤ → ℝ} (hamp : etaDerivSumBound res x < 2) (B : ℝ → ℝ → ℝ) :
    ∃ Bhat : ℝ → ℝ → ℝ, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ η α : ℝ,
      B ρ η = Bhat ρ (compHelicityCoord res x ρ η α) := by
  classical
  refine ⟨fun ρ hval =>
    if h : ∃ η₀ : ℝ, compHelicityCoord res x ρ η₀ 0 = hval then B ρ h.choose else 0,
    fun ρ hρ η α => ?_⟩
  have hα : compHelicityCoord res x ρ η α = compHelicityCoord res x ρ η 0 :=
    compHelicityCoord_quasiSymmetric_of_Nα_eq_zero hQS x ρ η α 0
  have hex : ∃ η₀ : ℝ, compHelicityCoord res x ρ η₀ 0 = compHelicityCoord res x ρ η α :=
    ⟨η, hα.symm⟩
  simp only [hex, ↓reduceDIte]
  have hmono := compHelicityCoord_strictMono_eta hamp hρ 0
  have heq : hex.choose = η := hmono.injective (hex.choose_spec.trans hα)
  rw [heq]

/-- When $N_\alpha = 0$ (quasi-symmetry), the parameter space dimension reduces to
$(L_\rho + 1)(M_\eta + 1)$ (Section 2.4, lines 322–324). -/
theorem card_paramIndexSet_of_Nα_eq_zero {res : CompResolution} (hQS : res.Nα = 0) :
    (paramIndexSet res).card = (res.Lρ + 1) * (res.Mη + 1) := by
  rw [card_paramIndexSet, hQS]
  ring

/-- **Cubic vs Quadratic Dimension Scaling (Section 2.4, lines 324–325)**:
When $L_\rho = M_\eta = N_\alpha = M$, the full omnigenous parameter space has dimension
$(M + 1)^2 (2M + 1) = \mathcal{O}(M^3)$, whereas the quasi-symmetric subspace ($N_\alpha = 0$) has
dimension $(M + 1)^2 = \mathcal{O}(M^2)$, with strict inclusion for every $M \ge 1$. -/
theorem paramCount_cubic_vs_quadratic (M NFP : ℕ) :
    (paramIndexSet ⟨M, M, M, NFP⟩).card = (M + 1) ^ 2 * (2 * M + 1) ∧
    (paramIndexSet ⟨M, M, 0, NFP⟩).card = (M + 1) ^ 2 ∧
    (1 ≤ M → (paramIndexSet ⟨M, M, 0, NFP⟩).card < (paramIndexSet ⟨M, M, M, NFP⟩).card) := by
  rw [card_paramIndexSet, card_paramIndexSet]
  refine ⟨by ring, by ring, fun hM => ?_⟩
  nlinarith

/-- Exact asymptotic scaling of the parameter counts as $M_\eta \to \infty$ (Section 2.4,
line 324): the full omnigenous space scales as $\Theta(M_\eta^3)$ while the quasi-symmetric
subspace scales as $\Theta(M_\eta^2)$. -/
theorem paramCount_isTheta_cubic_and_quadratic (NFP : ℕ) :
    ((fun M : ℕ => ((paramIndexSet ⟨M, M, M, NFP⟩).card : ℝ)) =Θ[atTop]
      (fun M : ℕ => (M : ℝ) ^ 3)) ∧
    ((fun M : ℕ => ((paramIndexSet ⟨M, M, 0, NFP⟩).card : ℝ)) =Θ[atTop]
      (fun M : ℕ => (M : ℝ) ^ 2)) := by
  constructor
  · refine ⟨?_, ?_⟩
    · refine isBigO_iff.mpr ⟨12, eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
      rw [(paramCount_cubic_vs_quadratic M NFP).1]
      have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      nlinarith [sq_nonneg ((M : ℝ) - 1)]
    · refine isBigO_iff.mpr ⟨1 / 2, eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
      rw [(paramCount_cubic_vs_quadratic M NFP).1]
      have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      nlinarith [sq_nonneg (M : ℝ)]
  · refine ⟨?_, ?_⟩
    · refine isBigO_iff.mpr ⟨4, eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
      rw [(paramCount_cubic_vs_quadratic M NFP).2.1]
      have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      nlinarith
    · refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
      rw [(paramCount_cubic_vs_quadratic M NFP).2.1]
      have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      nlinarith

/-- For the Section 3.1 resolution $L_\rho = M_\eta = N_\alpha = 4$ (OP) vs
$L_\rho = M_\eta = 4, N_\alpha = 0$ (QP) (line 432), the OP parameter space has $225$ coefficients
while the QP subspace has $25$ coefficients. -/
theorem paramCount_section3_poloidal_resolution :
    (paramIndexSet ⟨4, 4, 4, 2⟩).card = 225 ∧
    (paramIndexSet ⟨4, 4, 0, 1⟩).card = 25 := by
  simp [card_paramIndexSet]

/-! ## Section 2.3 & Section 3: Optimization Objective and Confinement Error Metrics -/

/-- The well weighting function $w(\eta) = \frac{3}{2} + \frac{1}{2}\cos(2\eta)$ used to weight the
minimum of the magnetic well relative to the maximum in the omnigenity objective (Section 2.3,
Eq. 2.10, line 195). -/
noncomputable def wellWeight (η : ℝ) : ℝ :=
  (3 : ℝ) / 2 + (1 : ℝ) / 2 * Real.cos (2 * η)

theorem wellWeight_def (η : ℝ) :
    wellWeight η = (3 : ℝ) / 2 + (1 : ℝ) / 2 * Real.cos (2 * η) := by rfl

@[simp]
theorem wellWeight_zero : wellWeight 0 = 2 := by
  rw [wellWeight_def]
  norm_num

@[simp]
theorem wellWeight_neg (η : ℝ) : wellWeight (-η) = wellWeight η := by
  rw [wellWeight_def, wellWeight_def, mul_neg, Real.cos_neg]

@[simp]
theorem wellWeight_half_pi : wellWeight (π / 2) = 1 := by
  rw [wellWeight_def]
  have harg : 2 * (π / 2) = π := by ring
  rw [harg, Real.cos_pi]
  norm_num

theorem wellWeight_neg_half_pi : wellWeight (-(π / 2)) = 1 := by
  rw [wellWeight_neg, wellWeight_half_pi]

/-- For every $\eta \in \mathbb{R}$, the weighting function satisfies $1 \le w(\eta) \le 2$,
achieving its maximum $2$ at the magnetic well minimum $\eta = 0$ and its minimum $1$ at the
magnetic well maxima $\eta = \pm\pi/2$ (Section 2.3, line 195). -/
theorem wellWeight_bounds (η : ℝ) : 1 ≤ wellWeight η ∧ wellWeight η ≤ 2 := by
  rw [wellWeight_def]
  have hlo : -1 ≤ Real.cos (2 * η) := Real.neg_one_le_cos (2 * η)
  have hhi : Real.cos (2 * η) ≤ 1 := Real.cos_le_one (2 * η)
  constructor <;> linarith

theorem wellWeight_pos (η : ℝ) : 0 < wellWeight η := by
  have h := (wellWeight_bounds η).1
  linarith

/-- The collocation omnigenity residual (Section 2.3, Eq. 2.10, line 193):
$$f_{\mathrm{om}}(\rho, \eta, \alpha) = \big[B_{\mathrm{eq}}(\rho, \eta, \alpha) -
  B(\rho, \eta)\big] w(\eta).$$ -/
noncomputable def omnigenityResidual (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (ρ η α : ℝ) : ℝ :=
  (Beq ρ η α - B ρ η) * wellWeight η

theorem omnigenityResidual_def (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ) (ρ η α : ℝ) :
    omnigenityResidual Beq B ρ η α = (Beq ρ η α - B ρ η) * wellWeight η := by rfl

/-- Because $w(\eta) \ge 1 > 0$ everywhere, the weighted omnigenity residual vanishes at a
collocation point $(\rho, \eta, \alpha)$ if and only if the equilibrium field matches the target
omnigenous field: $B_{\mathrm{eq}}(\rho, \eta, \alpha) = B(\rho, \eta)$ (Eq. 2.10). -/
theorem omnigenityResidual_eq_zero_iff (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (ρ η α : ℝ) :
    omnigenityResidual Beq B ρ η α = 0 ↔ Beq ρ η α = B ρ η := by
  rw [omnigenityResidual_def, mul_eq_zero]
  have hw : wellWeight η ≠ 0 := ne_of_gt (wellWeight_pos η)
  simp [hw, sub_eq_zero]

/-- The two-component multi-objective optimization vector
$\mathbf{f} = (f_{\mathrm{om}}(\rho, \eta, \alpha), \sigma f_{\mathrm{eq}}(\rho, \theta, \zeta))$
combining omnigenity errors and weighted equilibrium force-balance errors (Section 3, Eq. 3.1,
lines 339–346). -/
@[expose] noncomputable def multiObjectiveCost (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (feq : ℝ → ℝ → ℝ → ℝ) (σ ρ η α θ ζ : ℝ) : ℝ × ℝ :=
  (omnigenityResidual Beq B ρ η α, σ * feq ρ θ ζ)

theorem multiObjectiveCost_def (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (feq : ℝ → ℝ → ℝ → ℝ) (σ ρ η α θ ζ : ℝ) :
    multiObjectiveCost Beq B feq σ ρ η α θ ζ =
      (omnigenityResidual Beq B ρ η α, σ * feq ρ θ ζ) := by rfl

theorem multiObjectiveCost_eq_zero_iff (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (feq : ℝ → ℝ → ℝ → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (ρ η α θ ζ : ℝ) :
    multiObjectiveCost Beq B feq σ ρ η α θ ζ = (0, 0) ↔
      Beq ρ η α = B ρ η ∧ feq ρ θ ζ = 0 := by
  unfold multiObjectiveCost
  rw [Prod.mk.injEq, omnigenityResidual_eq_zero_iff, mul_eq_zero]
  simp [hσ]

/-- The scalar omnigenity error defined as the mean of the local relative errors over $K$
collocation points (Section 3, Eq. 3.2, line 362):
$$\frac{1}{K} \sum_{i=1}^K \frac{|B_{\mathrm{eq}}(\rho_i, \eta_i, \alpha_i) -
  B(\rho_i, \eta_i)|}{B(\rho_i, \eta_i)}.$$ -/
@[expose] noncomputable def meanRelativeOmnigenityError (K : ℕ)
    (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (pts : Fin K → ℝ × ℝ × ℝ) : ℝ :=
  (1 / (K : ℝ)) *
    ∑ i : Fin K,
      |Beq (pts i).1 (pts i).2.1 (pts i).2.2 - B (pts i).1 (pts i).2.1| /
        B (pts i).1 (pts i).2.1

theorem meanRelativeOmnigenityError_def (K : ℕ)
    (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (pts : Fin K → ℝ × ℝ × ℝ) :
    meanRelativeOmnigenityError K Beq B pts =
      (1 / (K : ℝ)) *
        ∑ i : Fin K,
          |Beq (pts i).1 (pts i).2.1 (pts i).2.2 - B (pts i).1 (pts i).2.1| /
            B (pts i).1 (pts i).2.1 := by rfl

/-- For positive target magnetic field strength $B(\rho_i, \eta_i) > 0$, the scalar omnigenity
error is non-negative and vanishes if and only if $B_{\mathrm{eq}} = B$ at every collocation point
(Section 3, Eq. 3.2). -/
theorem meanRelativeOmnigenityError_nonneg_and_eq_zero_iff
    {K : ℕ} (hK : 0 < K) (Beq : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (pts : Fin K → ℝ × ℝ × ℝ)
    (hBpos : ∀ i : Fin K, 0 < B (pts i).1 (pts i).2.1) :
    0 ≤ meanRelativeOmnigenityError K Beq B pts ∧
      (meanRelativeOmnigenityError K Beq B pts = 0 ↔
        ∀ i : Fin K, Beq (pts i).1 (pts i).2.1 (pts i).2.2 = B (pts i).1 (pts i).2.1) := by
  unfold meanRelativeOmnigenityError
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1K : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ |Beq (pts i).1 (pts i).2.1 (pts i).2.2 - B (pts i).1 (pts i).2.1| /
            B (pts i).1 (pts i).2.1 := fun i _ =>
    div_nonneg (abs_nonneg _) (le_of_lt (hBpos i))
  refine ⟨mul_nonneg (le_of_lt h1K) (Finset.sum_nonneg hterm_nonneg), ?_⟩
  rw [mul_eq_zero, or_iff_right (ne_of_gt h1K), Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (ne_of_gt (hBpos i)), abs_eq_zero, sub_eq_zero] at hi
    exact hi
  · intro h i _
    rw [h i, sub_self, abs_zero, zero_div]

/-- The normalized quasi-symmetry error in Boozer coordinates (Section 3, Eq. 3.3, line 366):
$$\frac{\sqrt{\sum_{n/m \neq N/M} B_{mn}^2}}{\sqrt{\sum_{m, n} B_{mn}^2}},$$
where symmetry-breaking modes are those with $m N \neq n M$. -/
@[expose] noncomputable def normalizedQuasiSymmetryError (h : Helicity)
    (modes : Finset (ℤ × ℤ)) (Bmn : ℤ × ℤ → ℝ) : ℝ :=
  √(∑ mn ∈ modes.filter (fun mn => mn.1 * h.N ≠ mn.2 * h.M), (Bmn mn) ^ 2) /
    √(∑ mn ∈ modes, (Bmn mn) ^ 2)

theorem normalizedQuasiSymmetryError_def (h : Helicity)
    (modes : Finset (ℤ × ℤ)) (Bmn : ℤ × ℤ → ℝ) :
    normalizedQuasiSymmetryError h modes Bmn =
      √(∑ mn ∈ modes.filter (fun mn => mn.1 * h.N ≠ mn.2 * h.M), (Bmn mn) ^ 2) /
        √(∑ mn ∈ modes, (Bmn mn) ^ 2) := by rfl

/-- For any non-vanishing Boozer spectrum ($\exists (m, n) \in \text{modes},\; B_{mn} \neq 0$), the
normalized quasi-symmetry error lies in $[0, 1]$ and vanishes if and only if every non-zero Fourier
mode satisfies the quasi-symmetry helicity ratio $m N = n M$ (Section 3, Eq. 3.3). -/
theorem normalizedQuasiSymmetryError_bounds_and_eq_zero_iff (h : Helicity)
    (modes : Finset (ℤ × ℤ)) (Bmn : ℤ × ℤ → ℝ)
    (hne : ∃ mn ∈ modes, Bmn mn ≠ 0) :
    0 ≤ normalizedQuasiSymmetryError h modes Bmn ∧
    normalizedQuasiSymmetryError h modes Bmn ≤ 1 ∧
    (normalizedQuasiSymmetryError h modes Bmn = 0 ↔
      ∀ mn ∈ modes, Bmn mn ≠ 0 → mn.1 * h.N = mn.2 * h.M) := by
  rcases hne with ⟨mn₀, hmn₀, hB₀⟩
  have hsum_pos : 0 < ∑ mn ∈ modes, (Bmn mn) ^ 2 := by
    have hpos0 : 0 < (Bmn mn₀) ^ 2 := sq_pos_of_ne_zero hB₀
    have hle : (Bmn mn₀) ^ 2 ≤ ∑ mn ∈ modes, (Bmn mn) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hmn₀
    linarith
  have hden_pos : 0 < √(∑ mn ∈ modes, (Bmn mn) ^ 2) := Real.sqrt_pos.mpr hsum_pos
  unfold normalizedQuasiSymmetryError
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hden_pos), ?_, ?_⟩
  · rw [div_le_one hden_pos]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  · rw [div_eq_zero_iff, or_iff_left (ne_of_gt hden_pos),
      Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    constructor
    · intro h0 mn hmn hB
      by_contra hratio
      have hsq0 : (Bmn mn) ^ 2 = 0 := h0 mn (Finset.mem_filter.mpr ⟨hmn, hratio⟩)
      exact hB (sq_eq_zero_iff.mp hsq0)
    · intro h0 mn hmem
      rcases Finset.mem_filter.mp hmem with ⟨hmn, hratio⟩
      have hB0 : Bmn mn = 0 := by
        by_contra hB
        exact hratio (h0 mn hmn hB)
      rw [hB0, zero_pow (by decide : 2 ≠ 0)]

/-! ## Section 2 & Section 3: Concrete Non-Quasi-Symmetric Target Configurations -/

/-- The exact omnigenous OP target coefficient array from Figure 2 (Section 2, line 101):
helicity $M = 0, N = 1$, $N_{\mathrm{FP}} = 1$, with non-zero modes
$x_{0, 1, -1} = -\pi/8$, $x_{0, 1, 0} = \pi/8$, $x_{0, 1, +1} = \pi/4$. -/
@[expose] noncomputable def fig2PoloidalCoeffs (l m : ℕ) (n : ℤ) : ℝ :=
  if l = 0 ∧ m = 1 then
    if n = -1 then -(π / 8)
    else if n = 0 then π / 8
    else if n = 1 then π / 4
    else 0
  else 0

theorem fig2PoloidalCoeffs_def (l m : ℕ) (n : ℤ) :
    fig2PoloidalCoeffs l m n =
      if l = 0 ∧ m = 1 then
        if n = -1 then -(π / 8)
        else if n = 0 then π / 8
        else if n = 1 then π / 4
        else 0
      else 0 := by rfl

/-- The prescribed general omnigenous OH target coefficient array from Section 3.2 (line 440):
helicity $M = 1, N = 5, N_{\mathrm{FP}} = 5$, with $x_{0, 1, +1} = -\pi/6$ as the only non-zero
parameter. -/
@[expose] noncomputable def sec3HelicalCoeffs (l m : ℕ) (n : ℤ) : ℝ :=
  if l = 0 ∧ m = 1 ∧ n = 1 then -(π / 6) else 0

theorem sec3HelicalCoeffs_def (l m : ℕ) (n : ℤ) :
    sec3HelicalCoeffs l m n =
      if l = 0 ∧ m = 1 ∧ n = 1 then -(π / 6) else 0 := by rfl

/-- The prescribed general omnigenous OT target coefficient array from Section 3.3 (line 451):
helicity $M = 1, N = 0, N_{\mathrm{FP}} = 1$, with $x_{0, 1, -1} = \pi/6$ as the only non-zero
parameter. -/
@[expose] noncomputable def sec3ToroidalCoeffs (l m : ℕ) (n : ℤ) : ℝ :=
  if l = 0 ∧ m = 1 ∧ n = -1 then π / 6 else 0

theorem sec3ToroidalCoeffs_def (l m : ℕ) (n : ℤ) :
    sec3ToroidalCoeffs l m n =
      if l = 0 ∧ m = 1 ∧ n = -1 then π / 6 else 0 := by rfl

/-- Whenever a coefficient array $x_{lmn}$ vanishes on all even $\eta$-modes $m$, it satisfies
the linear boundary constraint `EvenModeBoundaryConstraint` (Eq. 2.9) at every resolution. -/
theorem evenModeBoundaryConstraint_of_supported_on_odd
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ)
    (hodd : ∀ l m n, Even m → x l m n = 0) :
    EvenModeBoundaryConstraint res x := by
  rw [evenModeBoundaryConstraint_iff]
  intro l _ n _
  refine Finset.sum_eq_zero fun m hm => ?_
  have hev : Even m := (Finset.mem_filter.mp hm).2
  rw [hodd l m n hev, mul_zero]

/-- All three concrete non-quasi-symmetric target configurations (Figure 2 OP, Section 3.2 OH, and
Section 3.3 OT) satisfy the single-valuedness amplitude criterion $\sum_{l,m,n} m |x_{lmn}| < 2$
(Section 2.4, line 318): $\pi/2 < 2$ for Figure 2 and $\pi/6 < 2$ for Section 3.2/3.3. -/
theorem concrete_configurations_amplitude_bounds :
    etaDerivSumBound ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs = π / 2 ∧
    etaDerivSumBound ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs < 2 ∧
    etaDerivSumBound ⟨0, 1, 1, 5⟩ sec3HelicalCoeffs = π / 6 ∧
    etaDerivSumBound ⟨0, 1, 1, 5⟩ sec3HelicalCoeffs < 2 ∧
    etaDerivSumBound ⟨0, 1, 1, 1⟩ sec3ToroidalCoeffs = π / 6 ∧
    etaDerivSumBound ⟨0, 1, 1, 1⟩ sec3ToroidalCoeffs < 2 := by
  have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := by decide
  have hIic1 : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
  have hIcc1 : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hpi_lt : π < 4 := Real.pi_lt_four
  have h1 : etaDerivSumBound ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs = π / 2 := by
    rw [etaDerivSumBound_def]
    dsimp only
    rw [hIic0, hIic1, hIcc1]
    simp [fig2PoloidalCoeffs, abs_of_pos (by positivity : (0 : ℝ) < π / 8),
      abs_of_pos (by positivity : (0 : ℝ) < π / 4)]
    ring
  have h2 : etaDerivSumBound ⟨0, 1, 1, 5⟩ sec3HelicalCoeffs = π / 6 := by
    rw [etaDerivSumBound_def]
    dsimp only
    rw [hIic0, hIic1, hIcc1]
    simp [sec3HelicalCoeffs, abs_of_pos (by positivity : (0 : ℝ) < π / 6)]
  have h3 : etaDerivSumBound ⟨0, 1, 1, 1⟩ sec3ToroidalCoeffs = π / 6 := by
    rw [etaDerivSumBound_def]
    dsimp only
    rw [hIic0, hIic1, hIcc1]
    simp [sec3ToroidalCoeffs, abs_of_pos (by positivity : (0 : ℝ) < π / 6)]
  exact ⟨h1, by linarith, h2, by linarith, h3, by linarith⟩

/-- **Strict Separation of General Omnigenity from Quasi-Symmetry (Figure 1, Figure 2, Sections
2.4, 3.2, 3.3)**:
All three concrete target configurations (`fig2PoloidalCoeffs`, `sec3HelicalCoeffs`, and
`sec3ToroidalCoeffs`) satisfy the linear even-mode constraint (Eq. 2.9), enforce the straight
$B_{\max}$ boundary conditions $h(\rho, -\pi/2, \alpha) = 0$ and $h(\rho, \pi/2, \alpha) = 2\pi$,
and induce single-valued bijections $\eta \mapsto h(\rho, \eta, \alpha) : [-\pi/2, \pi/2] \to
[0, 2\pi]$ with $\alpha$-invariant bounce distances. Moreover, the Figure 2 OP target field
(`fig2MagneticWell` paired with `fig2PoloidalCoeffs`) does **not** factor as $B = \tilde{B}(\rho,
h)$, proving the strict inclusion $\mathrm{QS} \subsetneq \mathrm{Omnigenity}$ of Figure 1. -/
theorem concrete_configurations_omnigenous_and_non_quasiSymmetric (res : CompResolution) :
    EvenModeBoundaryConstraint res fig2PoloidalCoeffs ∧
    EvenModeBoundaryConstraint res sec3HelicalCoeffs ∧
    EvenModeBoundaryConstraint res sec3ToroidalCoeffs ∧
    (∀ ρ α : ℝ,
      compHelicityCoord res fig2PoloidalCoeffs ρ (-(π / 2)) α = 0 ∧
      compHelicityCoord res fig2PoloidalCoeffs ρ (π / 2) α = 2 * π ∧
      compHelicityCoord res sec3HelicalCoeffs ρ (-(π / 2)) α = 0 ∧
      compHelicityCoord res sec3HelicalCoeffs ρ (π / 2) α = 2 * π ∧
      compHelicityCoord res sec3ToroidalCoeffs ρ (-(π / 2)) α = 0 ∧
      compHelicityCoord res sec3ToroidalCoeffs ρ (π / 2) α = 2 * π) ∧
    (¬ ∃ Bhat : ℝ → ℝ → ℝ, ∀ η ∈ Set.Icc (-(π / 2)) (π / 2), ∀ α : ℝ,
      fig2MagneticWell 1 η = Bhat 1 (compHelicityCoord ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs 1 η α)) := by
  have h1 : EvenModeBoundaryConstraint res fig2PoloidalCoeffs := by
    refine evenModeBoundaryConstraint_of_supported_on_odd res fig2PoloidalCoeffs ?_
    rintro l m n ⟨k, rfl⟩
    unfold fig2PoloidalCoeffs
    have hm1 : k + k ≠ 1 := by omega
    simp [hm1]
  have h2 : EvenModeBoundaryConstraint res sec3HelicalCoeffs := by
    refine evenModeBoundaryConstraint_of_supported_on_odd res sec3HelicalCoeffs ?_
    rintro l m n ⟨k, rfl⟩
    unfold sec3HelicalCoeffs
    have hm1 : k + k ≠ 1 := by omega
    simp [hm1]
  have h3 : EvenModeBoundaryConstraint res sec3ToroidalCoeffs := by
    refine evenModeBoundaryConstraint_of_supported_on_odd res sec3ToroidalCoeffs ?_
    rintro l m n ⟨k, rfl⟩
    unfold sec3ToroidalCoeffs
    have hm1 : k + k ≠ 1 := by omega
    simp [hm1]
  refine ⟨h1, h2, h3, fun ρ α => ?_, ?_⟩
  · obtain ⟨h1a, h1b⟩ := compHelicityCoord_boundary_of_evenModeConstraint h1 ρ α
    obtain ⟨h2a, h2b⟩ := compHelicityCoord_boundary_of_evenModeConstraint h2 ρ α
    obtain ⟨h3a, h3b⟩ := compHelicityCoord_boundary_of_evenModeConstraint h3 ρ α
    exact ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩
  · rintro ⟨Bhat, hBhat⟩
    have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := by decide
    have hIic1 : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
    have hIcc1 : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    have hval0 : compHelicityCoord ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs 1 0 0 = 11 * π / 8 := by
      rw [compHelicityCoord_def]; dsimp only; rw [hIic0, hIic1, hIcc1]
      simp [fig2PoloidalCoeffs]; ring
    have hvalpi : compHelicityCoord ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs 1 0 π = 7 * π / 8 := by
      rw [compHelicityCoord_def]; dsimp only; rw [hIic0, hIic1, hIcc1]
      simp [fig2PoloidalCoeffs]; ring
    have hbc_fig2 : EvenModeBoundaryConstraint ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs := by
      refine evenModeBoundaryConstraint_of_supported_on_odd ⟨0, 1, 1, 1⟩ fig2PoloidalCoeffs ?_
      rintro l m n ⟨k, rfl⟩
      unfold fig2PoloidalCoeffs
      have hm1 : k + k ≠ 1 := by omega
      simp [hm1]
    have hbij := compHelicityCoord_bijOn_Icc concrete_configurations_amplitude_bounds.2.1 hbc_fig2
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) π
    have hmem : 11 * π / 8 ∈ Set.Icc (0 : ℝ) (2 * π) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rcases hbij.2.2 hmem with ⟨η₂, hη₂_mem, hη₂_eq⟩
    dsimp only at hη₂_eq
    have hη₂_ne : η₂ ≠ 0 := by
      intro h0
      subst h0
      linarith [Real.pi_pos, hvalpi, hη₂_eq]
    have hB_eq : fig2MagneticWell 1 η₂ = fig2MagneticWell 1 0 := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [hBhat η₂ hη₂_mem π, hBhat 0 h0_mem 0, hη₂_eq, hval0]
    have hwell := fig2MagneticWell_isMagneticWellShape 1
    have huniq := (hwell.1.unique_bounce_points hwell.2.1
      ⟨le_rfl, by positivity⟩ hη₂_mem).mp hB_eq
    rcases huniq with h0 | h0
    · exact hη₂_ne h0
    · exact hη₂_ne (by linarith)

end

end Papers.arxiv_2305_08026
