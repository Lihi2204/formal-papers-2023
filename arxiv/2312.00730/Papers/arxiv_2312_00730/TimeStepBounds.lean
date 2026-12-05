module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.PureGyrationOrbit

/-!
# Time-Step Restrictions and Anomalous $\nabla B$-Drift Circles

Time-scale and spatial-scale step restrictions for the alternating-step CBFV+FLR integrator,
effective magnetic moment limits, anomalous $\nabla B$-drift
decomposition, planar circle theorems for alternating trajectories
$\mathbf{a}^1$ and $\mathbf{a}^2$ (Appendix C), and adaptive $n_g$ and $\Delta t$ guarantees
(`arXiv:2312.00730v1`) under standard Lean axioms.

## Main declarations

- `effectiveMu_eq_tildeMuCN`, `effectiveMu_pureGyration_eq_tildeMuCN`, `tildeMuCN_tendsto_atTop`,
  `cbfvForceFB_large_dt_limit`, `tildeMuCN_nonneg_and_le`, `cbfvForceFB_small_dt_bound`:
  Crank–Nicolson $\tilde{\mu}$ bridge and Eq. (5) limits.
- `deltaPerp`, `deltaPar`, `deltaE`, `averagingTimeBound_iff`, `averagingTimeBound_largeDt_imp`
- `gradBDriftVel`, `apGradBDriftVel`, `anomalousGradBDrift`, `tildeMuCN`, `muEffCN`,
  `muEffCN_add_tildeMuCN`, `tildeMuCN_eq_one_sub_cos`, `anomalousGradBDrift_eq`,
  `anomDriftVel1`, `anomDriftVel2`, `anomalousGradBDrift_eq_anomDriftVel1_add_anomDriftVel2`,
  `anomalousGradBDrift_cn_eq_add`
- `anomDisp2_mem_circle`, `anomDisp2_step_len_eq`, `anomDisp2_radius_le`,
  `anomDisp2_diameter_lt_of_bound`, `anomDisp1_mem_circle`, `anomDisp1_step_len_eq`,
  `anomDisp1_step_le`, `anomDisp1_radius_le`, `anomDisp1_diameter_lt_of_bound`,
  `pureGyration_alt_unitDir_halfStepVec`, `spatial_step_restriction_iff`,
  `spatial_step_restriction_diameters_lt`, `appendixC_anomalousDisp_circles_lt`,
  `spatial_step_restriction_largeDt_imp`
- `adaptiveGyroSamplesClamped_mem_Icc`, `adaptiveGyroSamplesClamped_eq_one_of_le`,
  `adaptiveLargeDt_le_bounds`, `adaptiveLargeDt_lt_restrictions`

## Source correspondence & errata

`paperdraftFLR.tex`: Sec. 2.1, Sec. 3.4, Sec. 3.5,
App. C.
Errata: (1) Printed Eq. (72) (line 931) and Eq. (74) (line 940) write `+` instead of `-` before
$(\mathbf{I} - 2 \widehat{\mathbf{v}}_\perp \widehat{\mathbf{v}}_\perp) \cdot (\nabla B)_\perp$;
exact substitution of $\mathbf{G}^{n+1/2}$ into $\mathbf{F}_{\mathrm{eff}}$ yields `-`
(`anomalousGradBDrift_eq`), leaving norms, rotation angles, and radius bounds unchanged.
(2) Printed Eq. (73) (line 935) writes $\Omega_c^2 \Delta t^4 / 4$ in the denominator of
$\tilde{\mu}$ instead of $\Omega_c^2 \Delta t^2 / 4$ (cf. Sec. 3.4 line 558).
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry Filter
open scoped RealInnerProductSpace

/-! ### Section 2.1 & 3.4: Non-Dimensional Parameters & Averaging Time-Scale Constraints -/

/-- Perpendicular magnetic-gradient ratio $\delta_\perp = \rho \|\nabla_\perp B\| / B$. -/
noncomputable def deltaPerp (ρ normGradBPerp B : ℝ) : ℝ := ρ * normGradBPerp / B

/-- Definitional unfolding of `deltaPerp`. -/
lemma deltaPerp_def (ρ normGradBPerp B : ℝ) :
    deltaPerp ρ normGradBPerp B = ρ * normGradBPerp / B := by rfl

/-- Parallel magnetic-gradient ratio
$\delta_\parallel = (v_\parallel / \Omega_c)(\|\nabla_\parallel B\| / B)$. -/
noncomputable def deltaPar (vPar Ωc normGradBPar B : ℝ) : ℝ := vPar / Ωc * (normGradBPar / B)

/-- Definitional unfolding of `deltaPar`. -/
lemma deltaPar_def (vPar Ωc normGradBPar B : ℝ) :
    deltaPar vPar Ωc normGradBPar B = vPar / Ωc * (normGradBPar / B) := by rfl

/-- $\mathbf{E} \times \mathbf{B}$ magnetic-gradient ratio
$\delta_E = (v_E / \Omega_c)(\|\nabla_\perp B\| / B)$. -/
noncomputable def deltaE (vE Ωc normGradBPerp B : ℝ) : ℝ := vE / Ωc * (normGradBPerp / B)

/-- Definitional unfolding of `deltaE`. -/
lemma deltaE_def (vE Ωc normGradBPerp B : ℝ) :
    deltaE vE Ωc normGradBPerp B = vE / Ωc * (normGradBPerp / B) := by rfl

/-- Averaging time-scale constraint `\label{eq:timerestric}` (Eq. (39)). -/
theorem averagingTimeBound_iff {m Ωc : ℝ} (hm : 0 < m) (hΩ : 0 < Ωc) (dt δt τRes : ℝ) :
    m * ((dt + δt) / 2) < τRes ↔ Ωc * dt + Ωc * δt < (2 / m) * (Ωc * τRes) := by
  have hmΩ : 0 < 2 * Ωc / m := by positivity
  rw [show Ωc * dt + Ωc * δt = (2 * Ωc / m) * (m * ((dt + δt) / 2)) by field_simp [hm.ne'],
    show (2 / m) * (Ωc * τRes) = (2 * Ωc / m) * τRes by ring]
  exact (mul_lt_mul_iff_of_pos_left hmΩ).symm

/-- Large-step averaging time-scale sufficiency `\label{eq:timerestricsimp}` (Eq. (40)). -/
theorem averagingTimeBound_largeDt_imp {m Ωc dt δt τRes : ℝ} (hm : 0 < m) (hΩ : 0 < Ωc)
    (hdt : Ωc * dt < (2 / m) * (Ωc * τRes) - (2 / Real.pi) * m)
    (hδt : Ωc * δt ≤ (2 / Real.pi) * m) : m * ((dt + δt) / 2) < τRes :=
  (averagingTimeBound_iff hm hΩ dt δt τRes).mpr (by linarith)

/-! ### Section 3.4 & Appendix C: Anomalous $\nabla B$-Drift Decomposition -/

/-- Physical $\nabla B$-drift velocity $\mathbf{v}_{\nabla B} = \frac{\mathbf{b}}{\Omega_c}
\times \frac{\mu}{m} \nabla B$. -/
noncomputable def gradBDriftVel (b : E3) (Ωc μ m : ℝ) (gradB : E3) : E3 :=
  (1 / Ωc) • cross3 b ((μ / m) • gradB)

/-- Definitional unfolding of `gradBDriftVel`. -/
lemma gradBDriftVel_def (b : E3) (Ωc μ m : ℝ) (gradB : E3) :
    gradBDriftVel b Ωc μ m gradB = (1 / Ωc) • cross3 b ((μ / m) • gradB) := by rfl

/-- AP scheme $\nabla B$-drift velocity $\mathbf{v}^{\mathrm{AP}}_{\nabla B}
= \frac{\mathbf{b}}{\Omega_c} \times \frac{1}{m} (\mu_{\mathrm{eff}}^{\mathrm{CN}} \nabla B -
\mathbf{F}_{\mathrm{eff}})$. -/
noncomputable def apGradBDriftVel (b : E3) (Ωc μEffCN m : ℝ) (gradB Feff : E3) : E3 :=
  (1 / Ωc) • cross3 b ((1 / m) • (μEffCN • gradB - Feff))

/-- Definitional unfolding of `apGradBDriftVel`. -/
lemma apGradBDriftVel_def (b : E3) (Ωc μEffCN m : ℝ) (gradB Feff : E3) :
    apGradBDriftVel b Ωc μEffCN m gradB Feff =
      (1 / Ωc) • cross3 b ((1 / m) • (μEffCN • gradB - Feff)) := by rfl

/-- Anomalous $\nabla B$-drift velocity
$\Delta \mathbf{v}_{\nabla B} = \mathbf{v}_{\nabla B} - \mathbf{v}^{\mathrm{AP}}_{\nabla B}$
(Eq. (43)). -/
noncomputable def anomalousGradBDrift (b : E3) (Ωc μ μEffCN m : ℝ) (gradB Feff : E3) : E3 :=
  gradBDriftVel b Ωc μ m gradB - apGradBDriftVel b Ωc μEffCN m gradB Feff

/-- Definitional unfolding of `anomalousGradBDrift`. -/
lemma anomalousGradBDrift_def (b : E3) (Ωc μ μEffCN m : ℝ) (gradB Feff : E3) :
    anomalousGradBDrift b Ωc μ μEffCN m gradB Feff =
      gradBDriftVel b Ωc μ m gradB - apGradBDriftVel b Ωc μEffCN m gradB Feff := by rfl

/-- Numerical Crank–Nicolson effective magnetic moment
$\tilde{\mu} = \frac{\Omega_c^2 \Delta t^2 / 4}{1 + \Omega_c^2 \Delta t^2 / 4} \mu$. -/
noncomputable def tildeMuCN (Ωc dt μ : ℝ) : ℝ :=
  (Ωc ^ 2 * dt ^ 2 / 4 / (1 + Ωc ^ 2 * dt ^ 2 / 4)) * μ

/-- Definitional unfolding of `tildeMuCN`. -/
lemma tildeMuCN_def (Ωc dt μ : ℝ) :
    tildeMuCN Ωc dt μ = (Ωc ^ 2 * dt ^ 2 / 4 / (1 + Ωc ^ 2 * dt ^ 2 / 4)) * μ := by rfl

/-- Crank–Nicolson residual magnetic moment $\mu_{\mathrm{eff}}^{\mathrm{CN}} =
\mu / (1 + \Omega_c^2 \Delta t^2 / 4)$. -/
noncomputable def muEffCN (Ωc dt μ : ℝ) : ℝ := μ / (1 + Ωc ^ 2 * dt ^ 2 / 4)

/-- Definitional unfolding of `muEffCN`. -/
lemma muEffCN_def (Ωc dt μ : ℝ) :
    muEffCN Ωc dt μ = μ / (1 + Ωc ^ 2 * dt ^ 2 / 4) := by rfl

/-- Partition of physical magnetic moment: $\mu_{\mathrm{eff}}^{\mathrm{CN}} + \tilde{\mu} =
\mu$. -/
theorem muEffCN_add_tildeMuCN (Ωc dt μ : ℝ) : muEffCN Ωc dt μ + tildeMuCN Ωc dt μ = μ := by
  rw [muEffCN_def, tildeMuCN_def]
  field_simp [show 1 + Ωc ^ 2 * dt ^ 2 / 4 ≠ 0 by positivity]

/-- Trigonometric form $\tilde{\mu} = \frac{1 - \cos(\theta(\Omega_c \Delta t))}{2} \mu$. -/
theorem tildeMuCN_eq_one_sub_cos (Ωc dt μ : ℝ) :
    tildeMuCN Ωc dt μ = ((1 - Real.cos (cnRotAngle (Ωc * dt))) / 2) * μ := by
  rw [tildeMuCN_def, cos_cnRotAngle, show 1 + Ωc ^ 2 * dt ^ 2 / 4 = 1 + (Ωc * dt) ^ 2 / 4 by ring]
  congr 1; field_simp [show 1 + (Ωc * dt) ^ 2 / 4 ≠ 0 by positivity]; ring

/-- Bridge between Eq. (3)'s finite-difference effective magnetic moment `effectiveMu` and the
Crank–Nicolson algebraic formula `tildeMuCN` whenever perpendicular velocity undergoes a rotation
by `cnRotAngle (Ωc * dt)` (`\label{eq:CBFVdef}`, Eq. (3)). -/
theorem effectiveMu_eq_tildeMuCN {b v₀ v₁ u₀ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0)
    (m Ωc dt Bmag : ℝ)
    (hdiff : perpPart b v₁ - perpPart b v₀ = rodriguesRotate b (cnRotAngle (Ωc * dt)) u₀ - u₀) :
    effectiveMu m b v₀ v₁ Bmag = tildeMuCN Ωc dt (magneticMu m ‖u₀‖ Bmag) := by
  rw [effectiveMu_def, hdiff, norm_rodriguesRotate_sub_self_sq hb hu₀, tildeMuCN_eq_one_sub_cos,
    magneticMu_def]
  ring

/-- Bridge between `effectiveMu` and `tildeMuCN` under perpendicular decomposition
`v⊥ = vE + u` with constant `vE`. -/
theorem effectiveMu_exb_gyration_eq_tildeMuCN {b v₀ v₁ vE u₀ u₁ : E3} (hb : ‖b‖ = 1)
    (hu₀ : ⟪u₀, b⟫ = 0) (m Ωc dt Bmag : ℝ)
    (hv₀ : perpPart b v₀ = vE + u₀) (hv₁ : perpPart b v₁ = vE + u₁)
    (hrot : u₁ = rodriguesRotate b (cnRotAngle (Ωc * dt)) u₀) :
    effectiveMu m b v₀ v₁ Bmag = tildeMuCN Ωc dt (magneticMu m ‖u₀‖ Bmag) :=
  effectiveMu_eq_tildeMuCN hb hu₀ m Ωc dt Bmag (by rw [hv₀, hv₁, hrot]; abel)

/-- Specialization of `effectiveMu_eq_tildeMuCN` to an `IsPureGyrationStep` step. -/
theorem effectiveMu_pureGyration_eq_tildeMuCN {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    effectiveMu m b u₀ u₁ ‖B‖ = tildeMuCN Ωc dt (magneticMu m ‖u₀‖ ‖B‖) := by
  intro Ωc b
  have hb : ‖b‖ = 1 := norm_unitDir hB
  have hu₀b : ⟪u₀, b⟫ = 0 := by
    rw [show b = unitDir B from rfl, unitDir_def, real_inner_smul_right, hu₀, mul_zero]
  have hu₁b : ⟪u₁, b⟫ = 0 := by
    rw [show b = unitDir B from rfl, unitDir_def, real_inner_smul_right,
      pureGyrationStep_inner_u_B hstep hu₀, mul_zero]
  have hdiff : perpPart b u₁ - perpPart b u₀ =
      rodriguesRotate b (cnRotAngle (Ωc * dt)) u₀ - u₀ := by
    rw [perpPart_def, hu₁b, zero_smul, sub_zero, perpPart_def, hu₀b, zero_smul, sub_zero,
      pureGyrationStep_u_succ_eq_rodriguesRotate hstep hB hu₀]
  exact effectiveMu_eq_tildeMuCN hb hu₀b m Ωc dt ‖B‖ hdiff

/-- Large time-step limit of `tildeMuCN`: as `dt → +∞` with
`Ωc ≠ 0`, `tildeMuCN Ωc (dt i) μ → μ`. -/
theorem tildeMuCN_tendsto_atTop {ι : Type*} {l : Filter ι} {Ωc : ℝ} (hΩ : Ωc ≠ 0) (μ : ℝ)
    (dt : ι → ℝ) (hdt : Tendsto dt l atTop) :
    Tendsto (fun i ↦ tildeMuCN Ωc (dt i) μ) l (nhds μ) := by
  have hfn : (fun i ↦ tildeMuCN Ωc (dt i) μ) =
      fun i ↦ (1 - (1 + Ωc ^ 2 * dt i ^ 2 / 4)⁻¹) * μ := funext fun i ↦ by
    rw [tildeMuCN_def]; field_simp [show 1 + Ωc ^ 2 * dt i ^ 2 / 4 ≠ 0 by positivity]; ring
  have hsq : Tendsto (fun i ↦ dt i ^ 2) l atTop := (tendsto_pow_atTop two_ne_zero).comp hdt
  have hscale : Tendsto (fun i ↦ 1 + Ωc ^ 2 * dt i ^ 2 / 4) l atTop :=
    tendsto_atTop_add_const_left l 1
      ((hsq.const_mul_atTop (sq_pos_of_ne_zero hΩ)).atTop_div_const (by norm_num : (0 : ℝ) < 4))
  rw [hfn]
  exact ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hscale)).mul_const μ).trans_eq
    (by ring)

/-- **Large-step asymptotic limit of the BFV magnetic-gradient force**
(`\label{eq:BFV_force_limits}`, Eq. (5)): $\mathbf{F}_B \to -\mu \nabla B$ as
$\Delta t \to +\infty$ for $\Omega_c \ne 0$. -/
theorem cbfvForceFB_large_dt_limit {ι : Type*} {l : Filter ι} {Ωc : ℝ} (hΩ : Ωc ≠ 0) (μ : ℝ)
    (gradB : E3) (dt : ι → ℝ) (hdt : Tendsto dt l atTop) :
    Tendsto (fun i ↦ cbfvForceFB (tildeMuCN Ωc (dt i) μ) gradB) l (nhds (-μ • gradB)) := by
  simpa only [cbfvForceFB_def] using (tildeMuCN_tendsto_atTop hΩ μ dt hdt).neg.smul_const gradB

/-- Non-negativity, unit-step upper bound, and quadratic small-step bound on `tildeMuCN` when
`0 ≤ μ`: $0 \le \tilde{\mu} \le (\mu \Omega_c^2 / 4) \Delta t^2$ and $\tilde{\mu} \le \mu$. -/
theorem tildeMuCN_nonneg_and_le {μ : ℝ} (hμ : 0 ≤ μ) (Ωc dt : ℝ) :
    0 ≤ tildeMuCN Ωc dt μ ∧ tildeMuCN Ωc dt μ ≤ (μ * Ωc ^ 2 / 4) * dt ^ 2 ∧
      tildeMuCN Ωc dt μ ≤ μ := by
  have hden_ge : 1 ≤ 1 + Ωc ^ 2 * dt ^ 2 / 4 := le_add_of_nonneg_right (by positivity)
  have hden_pos : 0 < 1 + Ωc ^ 2 * dt ^ 2 / 4 := by positivity
  rw [tildeMuCN_def]
  refine ⟨by positivity, ?_, ?_⟩
  · have hq : (Ωc ^ 2 * dt ^ 2 / 4) / (1 + Ωc ^ 2 * dt ^ 2 / 4) ≤ Ωc ^ 2 * dt ^ 2 / 4 :=
      div_le_self (by positivity) hden_ge
    exact (mul_le_mul_of_nonneg_right hq hμ).trans_eq (by ring)
  · have hq : (Ωc ^ 2 * dt ^ 2 / 4) / (1 + Ωc ^ 2 * dt ^ 2 / 4) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hq hμ).trans_eq (one_mul μ)

/-- **Small-step quadratic bound on the BFV magnetic-gradient force**
(`\label{eq:BFV_force_limits}`, Eq. (5)):
$\|\mathbf{F}_B\| \le (|\mu| \Omega_c^2 / 4 \, \|\nabla B\|) \Delta t^2$ (`O(Δt^2)`). -/
theorem cbfvForceFB_small_dt_bound (Ωc dt μ : ℝ) (gradB : E3) :
    ‖cbfvForceFB (tildeMuCN Ωc dt μ) gradB‖ ≤ (|μ| * Ωc ^ 2 / 4 * ‖gradB‖) * dt ^ 2 := by
  have hbd := (tildeMuCN_nonneg_and_le (abs_nonneg μ) Ωc dt).2.1
  have habs : |tildeMuCN Ωc dt μ| = tildeMuCN Ωc dt |μ| := by
    rw [tildeMuCN_def, tildeMuCN_def, abs_mul,
      abs_of_nonneg (show 0 ≤ Ωc ^ 2 * dt ^ 2 / 4 / (1 + Ωc ^ 2 * dt ^ 2 / 4) by positivity)]
  rw [cbfvForceFB_def, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, habs]
  exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg gradB)).trans_eq (by ring)

private lemma effectiveForce_decomp {b vPerp : E3} (hb : ‖b‖ = 1) (hvPerp : ⟪vPerp, b⟫ = 0)
    (hne : vPerp ≠ 0) (vPar : ℝ) (G : E3) :
    cbfvEffectiveForce (vPar • b + vPerp) G b =
      G - ((vPar * ⟪G, b⟫ + ⟪vPerp, perpPart b G⟫) / ‖vPerp‖ ^ 2) • vPerp := by
  have hp : perpPart b (vPar • b + vPerp) = vPerp := by
    rw [perpPart_add, perpPart_smul_self hb, zero_add, perpPart_def, hvPerp, zero_smul, sub_zero]
  rw [cbfvEffectiveForce_def, hp, cross3_cross3_right,
    show ⟪vPar • b + vPerp, vPerp⟫ = ‖vPerp‖ ^ 2 by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm, hvPerp, mul_zero, zero_add,
        real_inner_self_eq_norm_sq],
    show ⟪vPar • b + vPerp, G⟫ = vPar * ⟪G, b⟫ + ⟪vPerp, perpPart b G⟫ by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm b G, perpPart_def,
        inner_sub_right, real_inner_smul_right, hvPerp, mul_zero, sub_zero],
    smul_sub, smul_smul, one_div_mul_cancel (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)),
    one_smul, one_div, div_eq_mul_inv, smul_smul]
  congr 2; ring

/-- **Exact anomalous $\nabla B$-drift decomposition** (Appendix C, repairing printed Eq. (72)):
in the gyration-dominated regime $0 < \|v_E\| \le u$ ($\eta = 1$, indicator $0$),
$\Delta \mathbf{v}_{\nabla B} = \frac{\tilde{\mu}}{m \Omega_c} \mathbf{b} \times \left(
\frac{v_\parallel}{v_\perp} (\nabla B)_\parallel \widehat{\mathbf{v}}_\perp -
(\mathbf{I} - 2 \widehat{\mathbf{v}}_\perp \widehat{\mathbf{v}}_\perp) (\nabla B)_\perp \right)$.
-/
theorem anomalousGradBDrift_eq {b vPerp vE gradB : E3} (hb : ‖b‖ = 1)
    (hvPerp : ⟪vPerp, b⟫ = 0) (hne : vPerp ≠ 0)
    {u vPar μ μEff tildeMu m Ωc : ℝ} (hvE_pos : 0 < ‖vE‖) (hvE_le : ‖vE‖ ≤ u)
    (hμ : μ = μEff + tildeMu) (hm : m ≠ 0) (hΩ : Ωc ≠ 0) :
    let vMid := vPar • b + vPerp
    let G := cbfvGSourceRepaired (cbfvForceFB tildeMu gradB) b vE vPar u ‖vE‖
    anomalousGradBDrift b Ωc μ μEff m gradB (cbfvEffectiveForce vMid G b) =
      (tildeMu / (m * Ωc)) • cross3 b
        ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp) -
          householderReflect (unitDir vPerp) (perpPart b gradB)) := by
  intro vMid G
  have hη : min 1 (u / ‖vE‖) = 1 := min_eq_left ((one_le_div hvE_pos).mpr hvE_le)
  have hind : ¬ (‖vE‖ > u) := not_lt_of_ge hvE_le
  have hG : G = (-tildeMu * parallelPart b gradB) • b + (-2 * tildeMu) • perpPart b gradB := by
    dsimp only [G]; rw [cbfvGSourceRepaired_def, cbfvGSource_def, cbfvForceFB_def]; dsimp only
    rw [hη, ite_eq_right_iff.mpr (fun h ↦ absurd h hind), perpPart_smul, parallelPart_def,
      parallelPart_def, real_inner_smul_left, real_inner_comm (unitDir vE)]
    norm_num; module
  have hGb : ⟪G, b⟫ = -tildeMu * parallelPart b gradB := by
    rw [hG, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb,
      real_inner_smul_left, inner_perpPart_self hb gradB]; ring
  have hv_norm_ne : ‖vPerp‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hterm (c : ℝ) : (c / ‖vPerp‖ ^ 2) • vPerp = (c / ‖vPerp‖) • unitDir vPerp := by
    rw [unitDir_def, smul_smul]; congr 1; field_simp [hv_norm_ne]
  have hFeff : cbfvEffectiveForce vMid G b =
      (-tildeMu * parallelPart b gradB) • b + (-2 * tildeMu) • perpPart b gradB +
        ((tildeMu * vPar * parallelPart b gradB / ‖vPerp‖) • unitDir vPerp +
          (2 * tildeMu * ⟪perpPart b gradB, unitDir vPerp⟫) • unitDir vPerp) := by
    rw [effectiveForce_decomp hb hvPerp hne vPar G, hGb, hG, perpPart_add, perpPart_smul_self hb,
      zero_add, perpPart_smul, perpPart_idem hb,
      show ⟪vPerp, (-2 * tildeMu) • perpPart b gradB⟫ =
          (-2 * tildeMu * ⟪perpPart b gradB, unitDir vPerp⟫) * ‖vPerp‖ by
        nth_rw 1 [← norm_smul_unitDir vPerp]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (unitDir vPerp)]; ring,
      hterm,
      show (vPar * (-tildeMu * parallelPart b gradB) +
          -2 * tildeMu * ⟪perpPart b gradB, unitDir vPerp⟫ * ‖vPerp‖) / ‖vPerp‖ =
          -(tildeMu * vPar * parallelPart b gradB / ‖vPerp‖) -
            2 * tildeMu * ⟪perpPart b gradB, unitDir vPerp⟫ by field_simp [hv_norm_ne]; ring]
    module
  have hsum : tildeMu • gradB + cbfvEffectiveForce vMid G b =
      tildeMu • ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp) -
        householderReflect (unitDir vPerp) (perpPart b gradB)) := by
    nth_rw 1 [← add_perpPart_parallelPart b gradB]
    rw [smul_add, smul_smul, add_comm (tildeMu • perpPart b gradB), hFeff, householderReflect_def,
      show (tildeMu * vPar * parallelPart b gradB / ‖vPerp‖) • unitDir vPerp =
        tildeMu • ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp)) by
      rw [smul_smul, smul_smul]; congr 1; ring]
    module
  rw [anomalousGradBDrift_def, gradBDriftVel_def, apGradBDriftVel_def, hμ,
    ← cross3_smul_right, ← cross3_smul_right, ← cross3_sub_right, ← smul_sub,
    show ((μEff + tildeMu) / m) • gradB - (1 / m) • (μEff • gradB - cbfvEffectiveForce vMid G b) =
      (1 / m) • (tildeMu • gradB + cbfvEffectiveForce vMid G b) by module,
    hsum, smul_smul, cross3_smul_right, cross3_smul_right, smul_smul,
    show (1 / Ωc * (1 / m)) * tildeMu = tildeMu / (m * Ωc) by field_simp [hm, hΩ]]

/-- Parallel-gradient part $\Delta \mathbf{v}_{\nabla B}^1 =
\frac{\tilde{\mu}}{m \Omega_c} \mathbf{b} \times \left( \frac{v_\parallel}{v_\perp}
(\nabla B)_\parallel \widehat{\mathbf{v}}_\perp \right)$ from Eq. (74). -/
noncomputable def anomDriftVel1 (b vPerp gradB : E3) (tildeMu m Ωc vPar : ℝ) : E3 :=
  (tildeMu / (m * Ωc)) • cross3 b ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp))

/-- Definitional unfolding of `anomDriftVel1`. -/
lemma anomDriftVel1_def (b vPerp gradB : E3) (tildeMu m Ωc vPar : ℝ) :
    anomDriftVel1 b vPerp gradB tildeMu m Ωc vPar =
      (tildeMu / (m * Ωc)) •
        cross3 b ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp)) := by rfl

/-- Perpendicular-reflection part $\Delta \mathbf{v}_{\nabla B}^2 =
-\frac{\tilde{\mu}}{m \Omega_c} \mathbf{b} \times \left((\mathbf{I} - 2 \widehat{\mathbf{v}}_\perp
\widehat{\mathbf{v}}_\perp) (\nabla B)_\perp \right)$ from Eq. (74)
(`\label{eq:v_anom_parts}`, repairing the inherited `+` sign typo). -/
noncomputable def anomDriftVel2 (b vPerp gradB : E3) (tildeMu m Ωc : ℝ) : E3 :=
  -(tildeMu / (m * Ωc)) • cross3 b (householderReflect (unitDir vPerp) (perpPart b gradB))

/-- Definitional unfolding of `anomDriftVel2`. -/
lemma anomDriftVel2_def (b vPerp gradB : E3) (tildeMu m Ωc : ℝ) :
    anomDriftVel2 b vPerp gradB tildeMu m Ωc =
      -(tildeMu / (m * Ωc)) • cross3 b (householderReflect (unitDir vPerp) (perpPart b gradB)) := by
  rfl

/-- Exact Eq. (74) split `\label{eq:v_anom_parts}`: $\Delta \mathbf{v}_{\nabla B} =
\Delta \mathbf{v}_{\nabla B}^1 + \Delta \mathbf{v}_{\nabla B}^2$. -/
theorem anomalousGradBDrift_eq_anomDriftVel1_add_anomDriftVel2 {b vPerp vE gradB : E3}
    (hb : ‖b‖ = 1) (hvPerp : ⟪vPerp, b⟫ = 0) (hne : vPerp ≠ 0)
    {u vPar μ μEff tildeMu m Ωc : ℝ} (hvE_pos : 0 < ‖vE‖) (hvE_le : ‖vE‖ ≤ u)
    (hμ : μ = μEff + tildeMu) (hm : m ≠ 0) (hΩ : Ωc ≠ 0) :
    let vMid := vPar • b + vPerp
    let G := cbfvGSourceRepaired (cbfvForceFB tildeMu gradB) b vE vPar u ‖vE‖
    anomalousGradBDrift b Ωc μ μEff m gradB (cbfvEffectiveForce vMid G b) =
      anomDriftVel1 b vPerp gradB tildeMu m Ωc vPar +
        anomDriftVel2 b vPerp gradB tildeMu m Ωc := by
  intro vMid G
  have h := anomalousGradBDrift_eq hb hvPerp hne hvE_pos hvE_le hμ hm hΩ
    (vPar := vPar) (gradB := gradB)
  dsimp only at h
  rw [h, anomDriftVel1_def, anomDriftVel2_def, cross3_sub_right, smul_sub, neg_smul, sub_eq_add_neg]

/-- Instantiation of Eq. (72) and Eq. (74) on the Crank–Nicolson partition
$\mu = \mu_{\mathrm{eff}}^{\mathrm{CN}} + \tilde{\mu}^{\mathrm{CN}}$. -/
theorem anomalousGradBDrift_cn_eq_add {b vPerp vE gradB : E3} (hb : ‖b‖ = 1)
    (hvPerp : ⟪vPerp, b⟫ = 0) (hne : vPerp ≠ 0) {u vPar μ m Ωc dt : ℝ}
    (hvE_pos : 0 < ‖vE‖) (hvE_le : ‖vE‖ ≤ u) (hm : m ≠ 0) (hΩ : Ωc ≠ 0) :
    let tildeMu := tildeMuCN Ωc dt μ
    let vMid := vPar • b + vPerp
    let G := cbfvGSourceRepaired (cbfvForceFB tildeMu gradB) b vE vPar u ‖vE‖
    anomalousGradBDrift b Ωc μ (muEffCN Ωc dt μ) m gradB (cbfvEffectiveForce vMid G b) =
      anomDriftVel1 b vPerp gradB tildeMu m Ωc vPar +
        anomDriftVel2 b vPerp gradB tildeMu m Ωc :=
  anomalousGradBDrift_eq_anomDriftVel1_add_anomDriftVel2 hb hvPerp hne hvE_pos hvE_le
    (muEffCN_add_tildeMuCN Ωc dt μ).symm hm hΩ

/-! ### Appendix C & Section 3.4: Anomalous Displacement Circles & Spatial Restrictions -/

private lemma alternating_radius_le_of_step_le {d₀ d₁ α : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hsin : Real.sin α ≠ 0) :
    Real.sqrt (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) / (2 * |Real.sin α|) ≤
      (d₀ + d₁) / (2 * |Real.sin α|) := by
  refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos (abs_pos.mpr hsin)).le
  have hc : 2 * d₀ * d₁ * Real.cos α ≤ 2 * d₀ * d₁ :=
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one α)
  exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (add_nonneg hd₀ hd₁))

private lemma abs_sin_two_mul_psi {m ψ : ℝ} (hm : 2 < m)
    (hψ : 2 * ψ = 2 * Real.pi * (1 - 1 / m)) :
    0 < Real.sin (2 * Real.pi / m) ∧ |Real.sin (2 * ψ)| = Real.sin (2 * Real.pi / m) := by
  have hm0 : 0 < m := by linarith
  have hlt : 2 * Real.pi / m < Real.pi := by rw [div_lt_iff₀ hm0]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.two_pi_pos hm0) hlt
  rw [show 2 * ψ = 2 * Real.pi - 2 * Real.pi / m by rw [hψ]; field_simp [hm0.ne'],
    Real.sin_two_pi_sub, abs_neg, abs_of_pos hsin_pos]
  exact ⟨hsin_pos, rfl⟩

private lemma abs_sin_psi {m ψ : ℝ} (hm : 1 < m) (hψ : ψ = Real.pi * (1 - 1 / m)) :
    0 < Real.sin (Real.pi / m) ∧ |Real.sin ψ| = Real.sin (Real.pi / m) := by
  have hm0 : 0 < m := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm0) (div_lt_self Real.pi_pos hm)
  rw [show ψ = Real.pi - Real.pi / m by rw [hψ]; field_simp [hm0.ne'], Real.sin_pi_sub,
    abs_of_pos hsin_pos]
  exact ⟨hsin_pos, rfl⟩

/-- Left cross product with the unit rotation axis `b` commutes with `rodriguesRotate b θ`. -/
theorem cross3_axis_rodriguesRotate {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (w : E3) :
    cross3 b (rodriguesRotate b θ w) = rodriguesRotate b θ (cross3 b w) := by
  rw [cross3_anticomm, cross3_rodriguesRotate_axis hb, cross3_anticomm b w,
    ← neg_one_smul ℝ (cross3 w b), rodriguesRotate_smul_vec, neg_one_smul]

/-- **Circle theorem for $\mathbf{a}^2$** (Appendix C): alternating steps with $\mathbf{b} \times$
applied to rotated Householder reflections lie in $\mathbf{b}^\perp$ on a circle of exact radius
$r_2$. -/
theorem anomDisp2_mem_circle {a₂ : ℕ → E3} {b n₀ w : E3}
    (hb : ‖b‖ = 1) (hn₀ : ‖n₀‖ = 1) (hnb : ⟪n₀, b⟫ = 0) (hwb : ⟪w, b⟫ = 0) (hw : w ≠ 0)
    (Δa₂ δa₂ ψ : ℝ) (hsin : Real.sin (2 * ψ) ≠ 0)
    (heven : ∀ k : ℕ, a₂ (2 * k + 1) - a₂ (2 * k) =
      Δa₂ • cross3 b (householderReflect (rodriguesRotate b ((2 * k : ℝ) * ψ) n₀) w))
    (hodd : ∀ k : ℕ, a₂ (2 * k + 2) - a₂ (2 * k + 1) =
      δa₂ • cross3 b (householderReflect (rodriguesRotate b ((2 * k + 1 : ℝ) * ψ) n₀) w)) :
    let r₂ : ℝ := Real.sqrt ((Δa₂ * ‖w‖) ^ 2 + (δa₂ * ‖w‖) ^ 2 +
      2 * (Δa₂ * ‖w‖) * (δa₂ * ‖w‖) * Real.cos (2 * ψ)) / (2 * |Real.sin (2 * ψ)|)
    ∃ c : E3, (∀ n : ℕ, ⟪a₂ n - a₂ 0, b⟫ = 0) ∧
      ∀ n : ℕ, a₂ n ∈ EuclideanGeometry.Sphere.mk c r₂ := by
  let u₀ : E3 := cross3 b (householderReflect n₀ w)
  have hu₀_b : ⟪u₀, b⟫ = 0 := inner_cross3_left_self _ _
  have hu₀_norm : ‖u₀‖ = ‖w‖ := by
    dsimp only [u₀]
    rw [norm_cross3_of_inner_eq_zero
        (by rw [real_inner_comm]; exact inner_householderReflect_axis hnb hwb),
      hb, one_mul, norm_householderReflect hn₀ w]
  let e : E3 := unitDir u₀
  have he_norm : ‖e‖ = 1 :=
    norm_unitDir (by rw [← norm_ne_zero_iff, hu₀_norm]; exact norm_ne_zero_iff.mpr hw)
  have he_b : ⟪e, b⟫ = 0 := by
    dsimp only [e]; rw [unitDir_def, real_inner_smul_left, hu₀_b, mul_zero]
  have hrot (s t : ℝ) : s • cross3 b (householderReflect (rodriguesRotate b (t * ψ) n₀) w) =
      rodriguesRotate b (t * (2 * ψ)) ((s * ‖w‖) • e) := by
    rw [householderReflect_rodriguesRotate hb hn₀ hnb hwb, cross3_axis_rodriguesRotate hb,
      show cross3 b (householderReflect n₀ w) = u₀ from rfl,
      show u₀ = ‖w‖ • e by dsimp only [e]; rw [← hu₀_norm]; exact (norm_smul_unitDir u₀).symm,
      ← rodriguesRotate_smul_vec, smul_smul]; congr 1; ring
  obtain ⟨hplane, hmem⟩ := alternatingStep_mem_sphere hb he_norm he_b (Δa₂ * ‖w‖) (δa₂ * ‖w‖)
    (2 * ψ) hsin (fun k ↦ (heven k).trans (hrot _ _)) (fun k ↦ (hodd k).trans (hrot _ _))
  exact ⟨_, hplane, hmem⟩

/-- Exact step length $\Delta a^2 = (1 - \cos \theta) \frac{\delta_\perp}{4} \Omega_c \Delta t
\rho$. -/
theorem anomDisp2_step_len_eq {Ωc dt m u B normGradBPerp : ℝ}
    (hΩ : Ωc ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0) :
    let μ := magneticMu m u B; let ρ := gyroradius u Ωc
    let δPerp := deltaPerp ρ normGradBPerp B; let θ := cnRotAngle (Ωc * dt)
    (tildeMuCN Ωc dt μ / (m * Ωc)) * normGradBPerp * dt =
      (1 - Real.cos θ) * (δPerp / 4) * (Ωc * dt) * ρ := by
  dsimp only; rw [tildeMuCN_eq_one_sub_cos, magneticMu_def, gyroradius_def, deltaPerp_def]
  field_simp [hΩ, hm, hB]; ring

/-- Upper bound on $r_2$ (Appendix C, line 971). -/
theorem anomDisp2_radius_le {θ δθ m Ωc dt δt ρ δPerp ψ : ℝ}
    (hm : 2 < m) (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt)
    (hρ : 0 ≤ ρ) (hδPerp : 0 ≤ δPerp) (hψ : 2 * ψ = 2 * Real.pi * (1 - 1 / m)) :
    let Δa₂ := (1 - Real.cos θ) * (δPerp / 4) * (Ωc * dt) * ρ
    let δa₂ := (1 - Real.cos δθ) * (δPerp / 4) * (Ωc * δt) * ρ
    let r₂ := Real.sqrt (Δa₂ ^ 2 + δa₂ ^ 2 + 2 * Δa₂ * δa₂ * Real.cos (2 * ψ)) /
      (2 * |Real.sin (2 * ψ)|)
    r₂ ≤ (1 / 2) * (ρ * δPerp / Real.sin (2 * Real.pi / m)) * (Ωc * ((dt + δt) / 2)) := by
  intro Δa₂ δa₂ r₂
  obtain ⟨hsin_pos, hsin_abs⟩ := abs_sin_two_mul_psi hm hψ
  have hΔ_nn : 0 ≤ Δa₂ := by
    have := sub_nonneg.mpr (Real.cos_le_one θ); dsimp only [Δa₂]; positivity
  have hδ_nn : 0 ≤ δa₂ := by
    have := sub_nonneg.mpr (Real.cos_le_one δθ); dsimp only [δa₂]; positivity
  have hstep (φ t : ℝ) (ht : 0 ≤ t) :
      (1 - Real.cos φ) * (δPerp / 4) * (Ωc * t) * ρ ≤ (1 / 2) * ρ * δPerp * (Ωc * t) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show 1 - Real.cos φ ≤ 2 by linarith [Real.neg_one_le_cos φ])
      (show 0 ≤ (δPerp / 4) * (Ωc * t) * ρ by positivity)
    linarith
  have hr_le := alternating_radius_le_of_step_le hΔ_nn hδ_nn
    (abs_pos.mp (hsin_abs ▸ hsin_pos)) (α := 2 * ψ)
  have hdiv := div_le_div_of_nonneg_right
    (show Δa₂ + δa₂ ≤ ρ * δPerp * (Ωc * ((dt + δt) / 2)) by
      dsimp only [Δa₂, δa₂]; linarith [hstep θ dt hdt, hstep δθ δt hδt])
    (by positivity : 0 ≤ 2 * Real.sin (2 * Real.pi / m))
  dsimp only [r₂]; rw [hsin_abs] at hr_le ⊢
  exact (hr_le.trans hdiv).trans_eq (by ring)

/-- Spatial resolution bound `\label{eq:restric1}` (Appendix C, line 975):
$2 r_2 < L_{\mathrm{res}}$. -/
theorem anomDisp2_diameter_lt_of_bound {θ δθ m Ωc dt δt ρ δPerp ψ LRes : ℝ}
    (hm : 2 < m) (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt)
    (hρ : 0 < ρ) (hδPerp : 0 < δPerp) (hψ : 2 * ψ = 2 * Real.pi * (1 - 1 / m))
    (hbound : Ωc * ((dt + δt) / 2) < (LRes / ρ) * (Real.sin (2 * Real.pi / m) / δPerp)) :
    let Δa₂ := (1 - Real.cos θ) * (δPerp / 4) * (Ωc * dt) * ρ
    let δa₂ := (1 - Real.cos δθ) * (δPerp / 4) * (Ωc * δt) * ρ
    let r₂ := Real.sqrt (Δa₂ ^ 2 + δa₂ ^ 2 + 2 * Δa₂ * δa₂ * Real.cos (2 * ψ)) /
      (2 * |Real.sin (2 * ψ)|)
    2 * r₂ < LRes := by
  intro Δa₂ δa₂ r₂
  obtain ⟨hsin_pos, _⟩ := abs_sin_two_mul_psi hm hψ
  have hr := anomDisp2_radius_le (θ := θ) (δθ := δθ) hm hΩ hdt hδt hρ.le hδPerp.le hψ
  calc 2 * r₂ ≤ (ρ * δPerp / Real.sin (2 * Real.pi / m)) * (Ωc * ((dt + δt) / 2)) := by linarith
    _ < (ρ * δPerp / Real.sin (2 * Real.pi / m)) *
          ((LRes / ρ) * (Real.sin (2 * Real.pi / m) / δPerp)) :=
        mul_lt_mul_of_pos_left hbound (by positivity)
    _ = LRes := by field_simp [hρ.ne', hδPerp.ne', hsin_pos.ne']

/-- **Circle theorem for $\mathbf{a}^1$** (Appendix C): alternating steps through $\mathbf{b} \times
\mathcal{R}_{n \psi} \mathbf{n}_0$ lie in $\mathbf{b}^\perp$ on a single circle of exact radius
$r_1$. -/
theorem anomDisp1_mem_circle {a₁ : ℕ → E3} {b n₀ : E3}
    (hb : ‖b‖ = 1) (hn : ⟪n₀, b⟫ = 0) (hn_ne : n₀ ≠ 0) (Δa₁ δa₁ ψ : ℝ) (hsin : Real.sin ψ ≠ 0)
    (heven : ∀ k : ℕ, a₁ (2 * k + 1) - a₁ (2 * k) =
      Δa₁ • cross3 b (rodriguesRotate b ((2 * k : ℝ) * ψ) n₀))
    (hodd : ∀ k : ℕ, a₁ (2 * k + 2) - a₁ (2 * k + 1) =
      δa₁ • cross3 b (rodriguesRotate b ((2 * k + 1 : ℝ) * ψ) n₀)) :
    let r₁ : ℝ := Real.sqrt ((Δa₁ * ‖n₀‖) ^ 2 + (δa₁ * ‖n₀‖) ^ 2 +
      2 * (Δa₁ * ‖n₀‖) * (δa₁ * ‖n₀‖) * Real.cos ψ) / (2 * |Real.sin ψ|)
    ∃ c : E3, (∀ n : ℕ, ⟪a₁ n - a₁ 0, b⟫ = 0) ∧
      ∀ n : ℕ, a₁ n ∈ EuclideanGeometry.Sphere.mk c r₁ := by
  let v₀ : E3 := cross3 b n₀
  have hv₀_b : ⟪v₀, b⟫ = 0 := inner_cross3_left_self _ _
  have hv₀_norm : ‖v₀‖ = ‖n₀‖ := by
    dsimp only [v₀]
    rw [norm_cross3_of_inner_eq_zero (by rw [real_inner_comm]; exact hn), hb, one_mul]
  let e : E3 := unitDir v₀
  have he_norm : ‖e‖ = 1 :=
    norm_unitDir (by rw [← norm_ne_zero_iff, hv₀_norm]; exact norm_ne_zero_iff.mpr hn_ne)
  have he_b : ⟪e, b⟫ = 0 := by
    dsimp only [e]; rw [unitDir_def, real_inner_smul_left, hv₀_b, mul_zero]
  have hrot (s t : ℝ) : s • cross3 b (rodriguesRotate b (t * ψ) n₀) =
      rodriguesRotate b (t * ψ) ((s * ‖n₀‖) • e) := by
    rw [cross3_axis_rodriguesRotate hb, show cross3 b n₀ = v₀ from rfl,
      show v₀ = ‖n₀‖ • e by dsimp only [e]; rw [← hv₀_norm]; exact (norm_smul_unitDir v₀).symm,
      ← rodriguesRotate_smul_vec, smul_smul]
  obtain ⟨hplane, hmem⟩ := alternatingStep_mem_sphere hb he_norm he_b (Δa₁ * ‖n₀‖) (δa₁ * ‖n₀‖)
    ψ hsin (fun k ↦ (heven k).trans (hrot _ _)) (fun k ↦ (hodd k).trans (hrot _ _))
  exact ⟨_, hplane, hmem⟩

/-- Exact step length $\Delta a^1 = \frac{1}{2} \frac{\Omega_c^3 \Delta t^3 / 4}
{\sqrt{1 + \Omega_c^2 \Delta t^2 / 4}} \delta_\parallel \rho$ (Appendix C, line 980). -/
theorem anomDisp1_step_len_eq {Ωc dt m u B vPar normGradBPar : ℝ}
    (hΩ : Ωc ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0) (hu : u ≠ 0) :
    let μ := magneticMu m u B; let ρ := gyroradius u Ωc
    let δPar := deltaPar vPar Ωc normGradBPar B
    let vPerp := u / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)
    (tildeMuCN Ωc dt μ / (m * Ωc)) * (vPar / vPerp) * normGradBPar * dt =
      (1 / 2) * ((Ωc ^ 3 * dt ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)) * δPar * ρ := by
  dsimp only; rw [tildeMuCN_def, magneticMu_def, gyroradius_def, deltaPar_def]
  have hpos : 0 < 1 + Ωc ^ 2 * dt ^ 2 / 4 := by positivity
  set s : ℝ := Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)
  rw [show 1 + Ωc ^ 2 * dt ^ 2 / 4 = s * s from (Real.mul_self_sqrt hpos.le).symm]
  field_simp [hΩ, hm, hB, hu, Real.sqrt_ne_zero'.mpr hpos]

/-- Step-length upper bound for $\mathbf{a}^1$ (Appendix C, line 986). -/
theorem anomDisp1_step_le {Ωc dt δPar ρ : ℝ}
    (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδPar : 0 ≤ δPar) (hρ : 0 ≤ ρ) :
    (1 / 2) * ((Ωc ^ 3 * dt ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)) * δPar * ρ ≤
      (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ := by
  have hpos : 0 < 1 + Ωc ^ 2 * dt ^ 2 / 4 := by positivity
  have hrt_pos : 0 < Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4) := Real.sqrt_pos.mpr hpos
  have hhalf : Ωc * dt / 2 ≤ Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4) :=
    (sq_le_sq₀ (by positivity) hrt_pos.le).mp (by rw [Real.sq_sqrt hpos.le]; nlinarith)
  have hmul := mul_le_mul_of_nonneg_left ((div_le_one hrt_pos).mpr hhalf)
    (show 0 ≤ (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ by positivity)
  calc (1 / 2) * ((Ωc ^ 3 * dt ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)) * δPar * ρ
      = ((1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ) *
          ((Ωc * dt / 2) / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)) := by ring
    _ ≤ (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ := hmul.trans_eq (mul_one _)

/-- Upper bound on $r_1$ (Appendix C, line 990). -/
theorem anomDisp1_radius_le {Δa₁ δa₁ m Ωc dt δt ρ δPar ψ : ℝ}
    (hm : 1 < m) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt) (hρ : 0 ≤ ρ) (hδPar : 0 ≤ δPar)
    (hψ : ψ = Real.pi * (1 - 1 / m))
    (hΔ₀ : 0 ≤ Δa₁) (hΔ₁ : Δa₁ ≤ (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ)
    (hδ₀ : 0 ≤ δa₁) (hδ₁ : δa₁ ≤ (1 / 4) * Ωc ^ 2 * δt ^ 2 * δPar * ρ) :
    let r₁ := Real.sqrt (Δa₁ ^ 2 + δa₁ ^ 2 + 2 * Δa₁ * δa₁ * Real.cos ψ) / (2 * |Real.sin ψ|)
    r₁ ≤ (1 / 2) * (ρ * δPar / Real.sin (Real.pi / m)) * (Ωc * ((dt + δt) / 2)) ^ 2 := by
  intro r₁
  obtain ⟨hsin_pos, hsin_abs⟩ := abs_sin_psi hm hψ
  have hr_le := alternating_radius_le_of_step_le hΔ₀ hδ₀
    (abs_pos.mp (hsin_abs ▸ hsin_pos)) (α := ψ)
  have hmul := mul_le_mul_of_nonneg_left
    (show dt ^ 2 + δt ^ 2 ≤ 4 * ((dt + δt) / 2) ^ 2 by nlinarith [mul_nonneg hdt hδt])
    (show 0 ≤ (1 / 4) * Ωc ^ 2 * δPar * ρ by positivity)
  have hdiv := div_le_div_of_nonneg_right
    (show Δa₁ + δa₁ ≤ ρ * δPar * (Ωc * ((dt + δt) / 2)) ^ 2 by linarith)
    (by positivity : 0 ≤ 2 * Real.sin (Real.pi / m))
  dsimp only [r₁]; rw [hsin_abs] at hr_le ⊢
  exact (hr_le.trans hdiv).trans_eq (by ring)

/-- Spatial resolution bound `\label{eq:restric2}` (Appendix C, line 994):
$2 r_1 < L_{\mathrm{res}}$. -/
theorem anomDisp1_diameter_lt_of_bound {Δa₁ δa₁ m Ωc dt δt ρ δPar ψ LRes : ℝ}
    (hm : 1 < m) (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt)
    (hρ : 0 < ρ) (hδPar : 0 < δPar) (hψ : ψ = Real.pi * (1 - 1 / m))
    (hΔ₀ : 0 ≤ Δa₁) (hΔ₁ : Δa₁ ≤ (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ)
    (hδ₀ : 0 ≤ δa₁) (hδ₁ : δa₁ ≤ (1 / 4) * Ωc ^ 2 * δt ^ 2 * δPar * ρ)
    (hbound : Ωc * ((dt + δt) / 2) <
      Real.sqrt ((LRes / ρ) * (Real.sin (Real.pi / m) / δPar))) :
    let r₁ := Real.sqrt (Δa₁ ^ 2 + δa₁ ^ 2 + 2 * Δa₁ * δa₁ * Real.cos ψ) / (2 * |Real.sin ψ|)
    2 * r₁ < LRes := by
  intro r₁
  obtain ⟨hsin_pos, _⟩ := abs_sin_psi hm hψ
  have hr := anomDisp1_radius_le hm hdt hδt hρ.le hδPar.le hψ hΔ₀ hΔ₁ hδ₀ hδ₁
  have havg_nn : 0 ≤ Ωc * ((dt + δt) / 2) := by positivity
  have hsq_lt : (Ωc * ((dt + δt) / 2)) ^ 2 < (LRes / ρ) * (Real.sin (Real.pi / m) / δPar) := by
    simpa only [sq, Real.mul_self_sqrt (Real.sqrt_pos.mp (lt_of_le_of_lt havg_nn hbound)).le]
      using mul_self_lt_mul_self havg_nn hbound
  calc 2 * r₁ ≤ (ρ * δPar / Real.sin (Real.pi / m)) * (Ωc * ((dt + δt) / 2)) ^ 2 := by linarith
    _ < (ρ * δPar / Real.sin (Real.pi / m)) * ((LRes / ρ) * (Real.sin (Real.pi / m) / δPar)) :=
        mul_lt_mul_of_pos_left hsq_lt (by positivity)
    _ = LRes := by field_simp [hρ.ne', hδPar.ne', hsin_pos.ne']

/-- Equivalence for the spatial step-size restriction `\label{eq:spacerestric}` (Eq. (44)). -/
theorem spatial_step_restriction_iff {m Ωc dt δt ρ δPerp δPar LRes : ℝ}
    (hm : 2 < m) (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt)
    (hρ : 0 < ρ) (hδPerp : 0 < δPerp) (hδPar : 0 < δPar) (hL : 0 < LRes) :
    let R₂ := (1 / 2) * (ρ * δPerp / Real.sin (2 * Real.pi / m)) * (Ωc * ((dt + δt) / 2))
    let R₁ := (1 / 2) * (ρ * δPar / Real.sin (Real.pi / m)) * (Ωc * ((dt + δt) / 2)) ^ 2
    2 * R₂ < LRes ∧ 2 * R₁ < LRes ↔
      Ωc * ((dt + δt) / 2) <
        min ((LRes / ρ) * (Real.sin (2 * Real.pi / m) / δPerp))
          (Real.sqrt ((LRes / ρ) * (Real.sin (Real.pi / m) / δPar))) := by
  intro R₂ R₁
  obtain ⟨hsin2_pos, _⟩ := abs_sin_two_mul_psi hm (ψ := Real.pi * (1 - 1 / m)) (by ring)
  obtain ⟨hsin1_pos, _⟩ := abs_sin_psi (by linarith : 1 < m) rfl
  have hiff2 : 2 * R₂ < LRes ↔
      Ωc * ((dt + δt) / 2) < (LRes / ρ) * (Real.sin (2 * Real.pi / m) / δPerp) := by
    rw [show 2 * R₂ = (Ωc * ((dt + δt) / 2)) * (ρ * δPerp / Real.sin (2 * Real.pi / m)) by
        dsimp only [R₂]; ring, ← lt_div_iff₀ (by positivity)]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring_nf
  have hiff1 : 2 * R₁ < LRes ↔
      Ωc * ((dt + δt) / 2) < Real.sqrt ((LRes / ρ) * (Real.sin (Real.pi / m) / δPar)) := by
    rw [show 2 * R₁ = (Ωc * ((dt + δt) / 2)) ^ 2 * (ρ * δPar / Real.sin (Real.pi / m)) by
        dsimp only [R₁]; ring, ← lt_div_iff₀ (by positivity),
      show LRes / (ρ * δPar / Real.sin (Real.pi / m)) =
        (LRes / ρ) * (Real.sin (Real.pi / m) / δPar) by
        field_simp [hρ.ne', hδPar.ne', hsin1_pos.ne']]
    exact ⟨fun h ↦ Real.lt_sqrt_of_sq_lt h, fun h ↦ by
      simpa only [sq, Real.mul_self_sqrt
          (by positivity : 0 ≤ (LRes / ρ) * (Real.sin (Real.pi / m) / δPar))]
        using mul_self_lt_mul_self (by positivity) h⟩
  simp only [hiff2, hiff1, lt_min_iff]

/-- The spatial step-size restriction `\label{eq:spacerestric}` (Eq. (44)) implies both
$2 r_2 < L_{\mathrm{res}}$ and $2 r_1 < L_{\mathrm{res}}$. -/
theorem spatial_step_restriction_diameters_lt
    {θ δθ Δa₁ δa₁ m Ωc dt δt ρ δPerp δPar ψ LRes : ℝ}
    (hm : 2 < m) (hΩ : 0 < Ωc) (hdt : 0 ≤ dt) (hδt : 0 ≤ δt)
    (hρ : 0 < ρ) (hδPerp : 0 < δPerp) (hδPar : 0 < δPar)
    (hψ : ψ = Real.pi * (1 - 1 / m))
    (hΔ₀ : 0 ≤ Δa₁) (hΔ₁ : Δa₁ ≤ (1 / 4) * Ωc ^ 2 * dt ^ 2 * δPar * ρ)
    (hδ₀ : 0 ≤ δa₁) (hδ₁ : δa₁ ≤ (1 / 4) * Ωc ^ 2 * δt ^ 2 * δPar * ρ)
    (hbound : Ωc * ((dt + δt) / 2) <
      min ((LRes / ρ) * (Real.sin (2 * Real.pi / m) / δPerp))
        (Real.sqrt ((LRes / ρ) * (Real.sin (Real.pi / m) / δPar)))) :
    let Δa₂ := (1 - Real.cos θ) * (δPerp / 4) * (Ωc * dt) * ρ
    let δa₂ := (1 - Real.cos δθ) * (δPerp / 4) * (Ωc * δt) * ρ
    let r₂ := Real.sqrt (Δa₂ ^ 2 + δa₂ ^ 2 + 2 * Δa₂ * δa₂ * Real.cos (2 * ψ)) /
      (2 * |Real.sin (2 * ψ)|)
    let r₁ := Real.sqrt (Δa₁ ^ 2 + δa₁ ^ 2 + 2 * Δa₁ * δa₁ * Real.cos ψ) / (2 * |Real.sin ψ|)
    2 * r₂ < LRes ∧ 2 * r₁ < LRes := by
  rw [lt_min_iff] at hbound
  exact ⟨anomDisp2_diameter_lt_of_bound hm hΩ hdt hδt hρ hδPerp
      (show 2 * ψ = 2 * Real.pi * (1 - 1 / m) by rw [hψ]; ring) hbound.1,
    anomDisp1_diameter_lt_of_bound (by linarith) hΩ hdt hδt hρ hδPar hψ hΔ₀ hΔ₁ hδ₀ hδ₁ hbound.2⟩

private lemma unitDir_smul_pos {c : ℝ} (hc : 0 < c) (v : E3) : unitDir (c • v) = unitDir v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [unitDir_def, unitDir_def, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1; field_simp [hc.ne', norm_ne_zero_iff.mpr hv]

/-- Along any alternating pure-gyration sequence (`dtSeq (2k) = dt`, `dtSeq (2k+1) = δt`), the
half-step gyration direction `unitDir (halfStepVec (u n) (u (n + 1)))` rotates uniformly by
`ψ = (cnRotAngle (Ωc * dt) + cnRotAngle (Ωc * δt)) / 2` per step (Appendix C, line 950). -/
theorem pureGyration_alt_unitDir_halfStepVec {q m dt δt : ℝ} {B : E3} {dtSeq : ℕ → ℝ}
    {x u : ℕ → E3} (hseq : IsPureGyrationSeq q m B dtSeq x u) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (hdt_even : ∀ k : ℕ, dtSeq (2 * k) = dt)
    (hdt_odd : ∀ k : ℕ, dtSeq (2 * k + 1) = δt) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let θ := cnRotAngle (Ωc * dt); let δθ := cnRotAngle (Ωc * δt)
    let ψ := (θ + δθ) / 2; let n₀ := unitDir (rodriguesRotate b (θ / 2) (u 0))
    (∀ n : ℕ, unitDir (halfStepVec (u n) (u (n + 1))) = rodriguesRotate b ((n : ℝ) * ψ) n₀) ∧
      (∀ n : ℕ, ‖halfStepVec (u n) (u (n + 1))‖ =
        ‖u 0‖ / Real.sqrt (1 + (Ωc * dtSeq n) ^ 2 / 4)) := by
  intro Ωc b θ δθ ψ n₀
  have hb : ‖b‖ = 1 := norm_unitDir hB
  have huB : ∀ n : ℕ, ⟪u n, B⟫ = 0 := fun n ↦ by
    have hax := pureGyration_inner_u_axis hseq hu₀ n
    calc ⟪u n, B⟫ = ⟪u n, ‖B‖ • b⟫ := by rw [show b = unitDir B from rfl, norm_smul_unitDir]
      _ = ‖B‖ * ⟪u n, b⟫ := real_inner_smul_right _ _ _
      _ = 0 := by rw [hax, mul_zero]
  have hu_alt : ∀ k : ℕ, u (2 * k) = rodriguesRotate b (((2 * k : ℕ) : ℝ) * ψ) (u 0) ∧
      u (2 * k + 1) = rodriguesRotate b (((2 * k : ℕ) : ℝ) * ψ + θ) (u 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [rodriguesRotate_zero], ?_⟩
      simpa [θ, Ωc, b, hdt_even 0] using
        pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ 0
    | succ k ih =>
      have h2k2 : u (2 * (k + 1)) = rodriguesRotate b (((2 * (k + 1) : ℕ) : ℝ) * ψ) (u 0) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ (2 * k + 1), hdt_odd k,
          show cnRotAngle ((q / m) * ‖B‖ * δt) = δθ from rfl,
          show unitDir B = b from rfl, ih.2, rodriguesRotate_add hb]
        congr 1; push_cast; dsimp only [ψ]; ring
      refine ⟨h2k2, ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega,
        pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ (2 * (k + 1)), hdt_even (k + 1),
        show cnRotAngle ((q / m) * ‖B‖ * dt) = θ from rfl,
        show unitDir B = b from rfl, h2k2, rodriguesRotate_add hb]
      congr 1; push_cast; ring
  have hunit_rot (α : ℝ) (v : E3) :
      unitDir (rodriguesRotate b α v) = rodriguesRotate b α (unitDir v) := by
    rw [unitDir_def, unitDir_def, norm_rodriguesRotate hb, rodriguesRotate_smul_vec]
  refine ⟨fun n ↦ ?_, fun n ↦ pureGyration_norm_halfStep_eq hseq hB hu₀ n⟩
  have hpos_rt : 0 < 1 / Real.sqrt (1 + (Ωc * dtSeq n) ^ 2 / 4) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hstep_n := (isPureGyrationSeq_def q m B dtSeq x u).mp hseq n
  have hn₀_eq : n₀ = rodriguesRotate b (θ / 2) (unitDir (u 0)) := hunit_rot _ _
  rw [pureGyrationStep_halfStep_eq_rodriguesRotate hstep_n hB (huB n), unitDir_smul_pos hpos_rt,
    hunit_rot]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, hdt_even k, show (q / m) * ‖B‖ * dt = Ωc * dt from rfl,
      (hu_alt k).1, hunit_rot, rodriguesRotate_add hb, hn₀_eq, rodriguesRotate_add hb]
    congr 1; push_cast; dsimp only [θ]; ring
  · rw [hdt_odd k, show (q / m) * ‖B‖ * δt = Ωc * δt from rfl, (hu_alt k).2,
      hunit_rot, rodriguesRotate_add hb, hn₀_eq, rodriguesRotate_add hb]
    congr 1; push_cast; dsimp only [ψ, θ, δθ]; ring

/-- **End-to-end Appendix C trajectory theorem**: for an alternating pure-gyration sequence
(`dtSeq (2k) = dt`, `dtSeq (2k+1) = δt`) with `(θ + δθ) / 2 = π (1 - 1 / mAlt)`, `mAlt > 2`,
the Eq. (75) anomalous displacement trajectories `a₁, a₂ : ℕ → E3` driven by Eq. (74)'s
`anomDriftVel1` and `anomDriftVel2` (evaluated with `vPerp = u^{n+1/2}`, `tildeMu = tildeMuCN`,
`μ = magneticMu m ‖u 0‖ ‖B‖`) lie in `b⊥` on two circles whose diameters both satisfy
`< LRes` under Eq. (44). -/
theorem appendixC_anomalousDisp_circles_lt
    {m q dt δt mAlt vPar LRes : ℝ} {B gradB : E3} {dtSeq : ℕ → ℝ} {x u a₁ a₂ : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dtSeq x u)
    (hdt_even : ∀ k : ℕ, dtSeq (2 * k) = dt) (hdt_odd : ∀ k : ℕ, dtSeq (2 * k + 1) = δt)
    (hdt : 0 ≤ dt) (hδt : 0 ≤ δt) (hm : 0 < m) (hB : B ≠ 0)
    (hΩ : 0 < (q / m) * ‖B‖) (hu₀ : ⟪u 0, B⟫ = 0) (hune : u 0 ≠ 0) (hmAlt : 2 < mAlt)
    (hangle : (cnRotAngle ((q / m) * ‖B‖ * dt) + cnRotAngle ((q / m) * ‖B‖ * δt)) / 2 =
      Real.pi * (1 - 1 / mAlt))
    (hδPerp : 0 < deltaPerp (gyroradius ‖u 0‖ ((q / m) * ‖B‖))
      ‖perpPart (unitDir B) gradB‖ ‖B‖)
    (hδPar : 0 < deltaPar |vPar| ((q / m) * ‖B‖) |parallelPart (unitDir B) gradB| ‖B‖)
    (ha₁ : ∀ n : ℕ, a₁ (n + 1) = a₁ n + dtSeq n • anomDriftVel1 (unitDir B)
      (halfStepVec (u n) (u (n + 1))) gradB
      (tildeMuCN ((q / m) * ‖B‖) (dtSeq n) (magneticMu m ‖u 0‖ ‖B‖)) m
      ((q / m) * ‖B‖) vPar)
    (ha₂ : ∀ n : ℕ, a₂ (n + 1) = a₂ n + dtSeq n • anomDriftVel2 (unitDir B)
      (halfStepVec (u n) (u (n + 1))) gradB
      (tildeMuCN ((q / m) * ‖B‖) (dtSeq n) (magneticMu m ‖u 0‖ ‖B‖)) m ((q / m) * ‖B‖))
    (hbound : ((q / m) * ‖B‖) * ((dt + δt) / 2) <
      min ((LRes / gyroradius ‖u 0‖ ((q / m) * ‖B‖)) *
        (Real.sin (2 * Real.pi / mAlt) /
          deltaPerp (gyroradius ‖u 0‖ ((q / m) * ‖B‖)) ‖perpPart (unitDir B) gradB‖ ‖B‖))
        (Real.sqrt ((LRes / gyroradius ‖u 0‖ ((q / m) * ‖B‖)) *
          (Real.sin (Real.pi / mAlt) /
            deltaPar |vPar| ((q / m) * ‖B‖) |parallelPart (unitDir B) gradB| ‖B‖)))) :
    ∃ (c₁ c₂ : E3) (r₁ r₂ : ℝ),
      (∀ n : ℕ, ⟪a₁ n - a₁ 0, unitDir B⟫ = 0) ∧
      (∀ n : ℕ, a₁ n ∈ EuclideanGeometry.Sphere.mk c₁ r₁) ∧
      (∀ n : ℕ, ⟪a₂ n - a₂ 0, unitDir B⟫ = 0) ∧
      (∀ n : ℕ, a₂ n ∈ EuclideanGeometry.Sphere.mk c₂ r₂) ∧
      2 * r₁ < LRes ∧ 2 * r₂ < LRes := by
  have hw_ne : perpPart (unitDir B) gradB ≠ 0 := by
    intro h0; rw [deltaPerp_def, h0, norm_zero, mul_zero, zero_div] at hδPerp
    exact lt_irrefl 0 hδPerp
  set Ωc := (q / m) * ‖B‖; set b := unitDir B
  set μ := magneticMu m ‖u 0‖ ‖B‖; set ρ := gyroradius ‖u 0‖ Ωc
  set w := perpPart b gradB
  set δPerp := deltaPerp ρ ‖w‖ ‖B‖
  set δPar := deltaPar |vPar| Ωc |parallelPart b gradB| ‖B‖
  set θ := cnRotAngle (Ωc * dt); set δθ := cnRotAngle (Ωc * δt); set ψ := (θ + δθ) / 2
  set n₀ := unitDir (rodriguesRotate b (θ / 2) (u 0))
  have hb : ‖b‖ = 1 := norm_unitDir hB
  have hBnorm : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hu₀_norm : ‖u 0‖ ≠ 0 := norm_ne_zero_iff.mpr hune
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; rw [gyroradius_def]; exact div_pos (norm_pos_iff.mpr hune) hΩ
  have hu₀b : ⟪u 0, b⟫ = 0 := by
    rw [show b = unitDir B from rfl, unitDir_def, real_inner_smul_right, hu₀, mul_zero]
  have hn₀_norm : ‖n₀‖ = 1 := norm_unitDir (by
    rw [← norm_ne_zero_iff, norm_rodriguesRotate hb, norm_ne_zero_iff]; exact hune)
  have hn₀_b : ⟪n₀, b⟫ = 0 := by
    dsimp only [n₀]; rw [unitDir_def, real_inner_smul_left, inner_rodriguesRotate_axis hb, hu₀b,
      mul_zero]
  obtain ⟨hdir, hnorm⟩ := pureGyration_alt_unitDir_halfStepVec hseq hB hu₀ hdt_even hdt_odd
  obtain ⟨hsin2_pos, hsin2_abs⟩ := abs_sin_two_mul_psi hmAlt
    (show 2 * ψ = 2 * Real.pi * (1 - 1 / mAlt) by
      rw [show ψ = Real.pi * (1 - 1 / mAlt) from hangle]; ring)
  have hsin2_ne : Real.sin (2 * ψ) ≠ 0 := abs_pos.mp (hsin2_abs ▸ hsin2_pos)
  obtain ⟨hsin1_pos, hsin1_abs⟩ := abs_sin_psi (by linarith : 1 < mAlt) hangle
  have hsin1_ne : Real.sin ψ ≠ 0 := abs_pos.mp (hsin1_abs ▸ hsin1_pos)
  -- Circle for a₂
  set Δa₂ := (1 - Real.cos θ) * (δPerp / 4) * (Ωc * dt) * ρ
  set δa₂ := (1 - Real.cos δθ) * (δPerp / 4) * (Ωc * δt) * ρ
  set cΔ₂ := -((tildeMuCN Ωc dt μ / (m * Ωc)) * dt)
  set cδ₂ := -((tildeMuCN Ωc δt μ / (m * Ωc)) * δt)
  have ha₂_step (n : ℕ) : a₂ (n + 1) - a₂ n =
      (-((tildeMuCN Ωc (dtSeq n) μ / (m * Ωc)) * dtSeq n)) •
        cross3 b (householderReflect (rodriguesRotate b ((n : ℝ) * ψ) n₀) w) := by
    rw [ha₂ n, add_sub_cancel_left, anomDriftVel2_def, hdir n, smul_smul, ← neg_mul]
    congr 1; ring
  have hcΔ₂_norm : cΔ₂ * ‖w‖ = -Δa₂ := by
    have hlen := anomDisp2_step_len_eq hΩ.ne' hm.ne' hBnorm (dt := dt) (u := ‖u 0‖)
      (normGradBPerp := ‖w‖)
    dsimp only [cΔ₂, Δa₂, θ, δPerp, ρ, μ]; linarith [hlen]
  have hcδ₂_norm : cδ₂ * ‖w‖ = -δa₂ := by
    have hlen := anomDisp2_step_len_eq hΩ.ne' hm.ne' hBnorm (dt := δt) (u := ‖u 0‖)
      (normGradBPerp := ‖w‖)
    dsimp only [cδ₂, δa₂, δθ, δPerp, ρ, μ]; linarith [hlen]
  obtain ⟨c₂, ha₂_plane, ha₂_mem⟩ := anomDisp2_mem_circle (a₂ := a₂) (w := w) hb hn₀_norm hn₀_b
    (inner_perpPart_self hb gradB) hw_ne cΔ₂ cδ₂ ψ hsin2_ne
    (fun k ↦ by rw [ha₂_step (2 * k), hdt_even k]; congr 2; push_cast; rfl)
    (fun k ↦ by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, ha₂_step (2 * k + 1), hdt_odd k]
      congr 2; push_cast; rfl)
  have hr₂_eq : Real.sqrt ((cΔ₂ * ‖w‖) ^ 2 + (cδ₂ * ‖w‖) ^ 2 +
      2 * (cΔ₂ * ‖w‖) * (cδ₂ * ‖w‖) * Real.cos (2 * ψ)) / (2 * |Real.sin (2 * ψ)|) =
      Real.sqrt (Δa₂ ^ 2 + δa₂ ^ 2 + 2 * Δa₂ * δa₂ * Real.cos (2 * ψ)) /
        (2 * |Real.sin (2 * ψ)|) := by
    rw [hcΔ₂_norm, hcδ₂_norm]; ring_nf
  -- Circle for a₁
  set sPar : ℝ := if 0 ≤ vPar * parallelPart b gradB then 1 else -1
  have hsPar_sq : sPar ^ 2 = 1 := by dsimp only [sPar]; split_ifs <;> norm_num
  have hvPar_sign : vPar * parallelPart b gradB = sPar * (|vPar| * |parallelPart b gradB|) := by
    rw [← abs_mul]; dsimp only [sPar]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set Δa₁ := (1 / 2) * ((Ωc ^ 3 * dt ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * dt ^ 2 / 4)) * δPar * ρ
  set δa₁ := (1 / 2) * ((Ωc ^ 3 * δt ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * δt ^ 2 / 4)) * δPar * ρ
  let coeff₁ (t : ℝ) : ℝ :=
    t * ((tildeMuCN Ωc t μ / (m * Ωc)) *
      (vPar / (‖u 0‖ / Real.sqrt (1 + (Ωc * t) ^ 2 / 4)) * parallelPart b gradB))
  have ha₁_step (n : ℕ) : a₁ (n + 1) - a₁ n =
      coeff₁ (dtSeq n) • cross3 b (rodriguesRotate b ((n : ℝ) * ψ) n₀) := by
    rw [ha₁ n, add_sub_cancel_left, anomDriftVel1_def, hdir n, hnorm n, smul_smul,
      cross3_smul_right, cross3_smul_right, smul_smul, smul_smul]
    congr 1; dsimp only [coeff₁]; ring
  have hcoeff₁_eq (t : ℝ) : coeff₁ t = sPar * ((1 / 2) *
      ((Ωc ^ 3 * t ^ 3 / 4) / Real.sqrt (1 + Ωc ^ 2 * t ^ 2 / 4)) * δPar * ρ) := by
    have hlen := anomDisp1_step_len_eq hΩ.ne' hm.ne' hBnorm hu₀_norm (dt := t)
      (vPar := |vPar|) (normGradBPar := |parallelPart b gradB|)
    dsimp only at hlen
    have hceq : coeff₁ t = sPar * ((tildeMuCN Ωc t μ / (m * Ωc)) *
        (|vPar| / (‖u 0‖ / Real.sqrt (1 + Ωc ^ 2 * t ^ 2 / 4))) *
          |parallelPart b gradB| * t) := by
      dsimp only [coeff₁]
      rw [show Ωc ^ 2 * t ^ 2 / 4 = (Ωc * t) ^ 2 / 4 by ring]
      calc t * ((tildeMuCN Ωc t μ / (m * Ωc)) *
            (vPar / (‖u 0‖ / Real.sqrt (1 + (Ωc * t) ^ 2 / 4)) * parallelPart b gradB))
          = (tildeMuCN Ωc t μ / (m * Ωc)) *
              (1 / (‖u 0‖ / Real.sqrt (1 + (Ωc * t) ^ 2 / 4))) *
              (vPar * parallelPart b gradB) * t := by ring
        _ = (tildeMuCN Ωc t μ / (m * Ωc)) *
              (1 / (‖u 0‖ / Real.sqrt (1 + (Ωc * t) ^ 2 / 4))) *
              (sPar * (|vPar| * |parallelPart b gradB|)) * t := by rw [hvPar_sign]
        _ = sPar * ((tildeMuCN Ωc t μ / (m * Ωc)) *
              (|vPar| / (‖u 0‖ / Real.sqrt (1 + (Ωc * t) ^ 2 / 4))) *
                |parallelPart b gradB| * t) := by ring
    rw [hceq, hlen]
  have hcΔ₁_eq : coeff₁ dt * ‖n₀‖ = sPar * Δa₁ := by rw [hn₀_norm, mul_one, hcoeff₁_eq]
  have hcδ₁_eq : coeff₁ δt * ‖n₀‖ = sPar * δa₁ := by rw [hn₀_norm, mul_one, hcoeff₁_eq]
  obtain ⟨c₁, ha₁_plane, ha₁_mem⟩ := anomDisp1_mem_circle (a₁ := a₁) hb hn₀_b
    (norm_ne_zero_iff.mp (hn₀_norm.symm ▸ one_ne_zero)) (coeff₁ dt) (coeff₁ δt) ψ hsin1_ne
    (fun k ↦ by rw [ha₁_step (2 * k), hdt_even k]; congr 2; push_cast; rfl)
    (fun k ↦ by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, ha₁_step (2 * k + 1), hdt_odd k]
      congr 2; push_cast; rfl)
  have hsPar_mul (x : ℝ) : (sPar * x) ^ 2 = x ^ 2 := by rw [mul_pow, hsPar_sq, one_mul]
  have hr₁_eq : Real.sqrt ((coeff₁ dt * ‖n₀‖) ^ 2 + (coeff₁ δt * ‖n₀‖) ^ 2 +
      2 * (coeff₁ dt * ‖n₀‖) * (coeff₁ δt * ‖n₀‖) * Real.cos ψ) / (2 * |Real.sin ψ|) =
      Real.sqrt (Δa₁ ^ 2 + δa₁ ^ 2 + 2 * Δa₁ * δa₁ * Real.cos ψ) / (2 * |Real.sin ψ|) := by
    rw [hcΔ₁_eq, hcδ₁_eq, hsPar_mul Δa₁, hsPar_mul δa₁,
      show 2 * (sPar * Δa₁) * (sPar * δa₁) * Real.cos ψ =
        sPar ^ 2 * (2 * Δa₁ * δa₁ * Real.cos ψ) by ring, hsPar_sq, one_mul]
  have hΔ₁_nn : 0 ≤ Δa₁ := by dsimp only [Δa₁]; positivity
  have hδ₁_nn : 0 ≤ δa₁ := by dsimp only [δa₁]; positivity
  obtain ⟨hdiam2, hdiam1⟩ := spatial_step_restriction_diameters_lt (θ := θ) (δθ := δθ)
    hmAlt hΩ hdt hδt hρ_pos hδPerp hδPar hangle hΔ₁_nn
    (anomDisp1_step_le hΩ hdt hδPar.le hρ_pos.le)
    hδ₁_nn (anomDisp1_step_le hΩ hδt hδPar.le hρ_pos.le) hbound
  refine ⟨c₁, c₂, _, _, ha₁_plane, ha₁_mem, ha₂_plane, ha₂_mem, ?_, ?_⟩
  · simpa only [hr₁_eq] using hdiam1
  · simpa only [hr₂_eq] using hdiam2

/-- Large-step spatial sufficiency `\label{eq:spacerestricsimp}` (Eq. (45)). -/
theorem spatial_step_restriction_largeDt_imp {Ωc dt δt m M : ℝ}
    (hdt : Ωc * dt < 2 * M - (2 / Real.pi) * m) (hδt : Ωc * δt ≤ (2 / Real.pi) * m) :
    Ωc * ((dt + δt) / 2) < M :=
  by linarith [show Ωc * ((dt + δt) / 2) = (Ωc * dt + Ωc * δt) / 2 by ring]

/-! ### Section 3.5: Adaptive Gyrosampling and Time-Stepping Guarantees -/

/-- The clamped adaptive gyrosample count `adaptiveGyroSamplesClamped` lies in `[1, 64]`. -/
theorem adaptiveGyroSamplesClamped_mem_Icc (a b c kPerp ρ Ωc dt : ℝ) :
    1 ≤ adaptiveGyroSamplesClamped a b c kPerp ρ Ωc dt ∧
      adaptiveGyroSamplesClamped a b c kPerp ρ Ωc dt ≤ 64 := by
  rw [adaptiveGyroSamplesClamped_def]
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Recovery of single-sample orbit integration (`n_g = 1`) for $\Omega_c \Delta t \le b^{-1}$. -/
theorem adaptiveGyroSamplesClamped_eq_one_of_le {a b c kPerp ρ Ωc dt : ℝ}
    (hb : 0 < b) (hle : Ωc * dt ≤ b⁻¹) :
    adaptiveGyroSamplesClamped a b c kPerp ρ Ωc dt = 1 := by
  have hceil : adaptiveGyroSamples a b c kPerp ρ Ωc dt ≤ 1 := by
    rw [adaptiveGyroSamples_def]
    exact Int.ceil_le.mpr (by
      simpa using (min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left hle hb.le).trans_eq (mul_inv_cancel₀ hb.ne')))
  rw [adaptiveGyroSamplesClamped_def, max_eq_left hceil, min_eq_right (by norm_num)]

/-- Adaptive large time-step guarantee (Section 3.5, Eq. (50)). -/
theorem adaptiveLargeDt_le_bounds {Ωc α m LResPerp ρ δPerp δPar τRes : ℝ}
    (hΩ : 0 < Ωc) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hδPerp : 0 < δPerp)
    (hm : 0 < m) (hF : 0 ≤ (LResPerp / ρ) * Real.sin (2 * Real.pi / m)) (hτ : 0 ≤ τRes) :
    let F := (LResPerp / ρ) * Real.sin (2 * Real.pi / m)
    let halfDt := Ωc * (adaptiveLargeDt Ωc α m LResPerp ρ δPerp δPar τRes / 2)
    halfDt ≤ α * min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) ∧
      halfDt ≤ min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) ∧
      halfDt ≤ α * (F / δPerp) ∧ halfDt ≤ α * Real.sqrt (F / δPar) ∧
      halfDt ≤ α * (Ωc * τRes / m) := by
  intro F halfDt
  have heq : halfDt = α * min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) := by
    dsimp only [halfDt, F]; rw [adaptiveLargeDt_def]; dsimp only; field_simp [hΩ.ne']
  have hmin_nn : 0 ≤ min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) :=
    le_min (div_nonneg hF hδPerp.le)
      (le_min (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hΩ.le hτ) hm.le))
  rw [heq]
  exact ⟨le_rfl, mul_le_of_le_one_left hmin_nn hα₁,
    mul_le_mul_of_nonneg_left (min_le_left _ _) hα₀,
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hα₀,
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hα₀⟩

/-- Strict adaptive large time-step guarantee when `0 < α < 1` and all scales are positive. -/
theorem adaptiveLargeDt_lt_restrictions {Ωc α m LResPerp ρ δPerp δPar τRes : ℝ}
    (hΩ : 0 < Ωc) (hα₀ : 0 < α) (hα₁ : α < 1) (hδPerp : 0 < δPerp) (hδPar : 0 < δPar)
    (hm : 0 < m) (hF : 0 < (LResPerp / ρ) * Real.sin (2 * Real.pi / m)) (hτ : 0 < τRes) :
    let F := (LResPerp / ρ) * Real.sin (2 * Real.pi / m)
    let halfDt := Ωc * (adaptiveLargeDt Ωc α m LResPerp ρ δPerp δPar τRes / 2)
    halfDt < F / δPerp ∧ halfDt < Real.sqrt (F / δPar) ∧ halfDt < Ωc * τRes / m := by
  intro F halfDt
  have hmin_pos : 0 < min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) :=
    lt_min (div_pos hF hδPerp)
      (lt_min (Real.sqrt_pos.mpr (div_pos hF hδPar)) (div_pos (mul_pos hΩ hτ) hm))
  have hlt : halfDt < min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) := by
    rw [show halfDt = α * min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) by
      dsimp only [halfDt, F]; rw [adaptiveLargeDt_def]; dsimp only; field_simp [hΩ.ne']]
    exact mul_lt_of_lt_one_left hmin_pos hα₁
  exact ⟨lt_of_lt_of_le hlt (min_le_left _ _),
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)),
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))⟩

end Papers.arxiv_2312_00730
