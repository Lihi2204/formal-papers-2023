module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Gabor Orosz, Aaron D.
   Ames, "On the Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier
   Functions", arXiv:2309.00074 (v1), https://arxiv.org/abs/2309.00074. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00074.CarFollowing
public import Papers.arxiv_2309_00074.ControlBarrier

import PaperLib.Analysis.ODE.PiecewiseSmooth

/-!
# Section IV-A & Appendix: Safe Time Headway for Connected Cruise Control

Formalization of Section IV-A, the corresponding Appendix derivations, and the concrete Table I
time-headway witnesses of Molnar, Orosz, and Ames, *"On the Safety of Connected Cruise Control:
Analysis and Synthesis with Control Barrier Functions"* (`arXiv:2309.00074v1`), proved under
standard Lean axioms:

1. **Scalar linear and cooperative ODE comparison lemmas and operating speed domains**:
   `nonneg_of_hasDerivWithinAt_ge_neg_mul`, `nonneg_pair_of_cooperative_hasDerivWithinAt`,
   safe-set bridge lemmas (`distSafeSet_eq_safeSet`, `headwaySafeSet_eq_safeSet`,
   `ttcSafeSet_eq_safeSet`), and operating domains (`nonnegVelDomain`, `nonnegSpeedsDomain`,
   `speedWindow`).
2. **Section IV-A — Safe Time Headway**:
   - Fréchet derivative, Lie derivatives, and CBF validity of $h_{\mathrm{TH}}$
     (`fderiv_headwayBarrier_apply`, `scalarLieDerivG_headwayBarrier`,
     `lieDerivF_headwayBarrier`, `isControlBarrierFunctionWith_headwayBarrier`,
     `isControlBarrierFunction_headwayBarrier`),
   - safe input threshold $k_{\mathrm{s}}$ (`headwaySafeInput`) and Nagumo equivalence
     (`headway_cbf_condition_iff`, `headway_nagumo_condition_iff`),
   - Appendix inequalities (`headwaySafeInput_sub_cccDesiredLaw_ge`,
     `barrierDeriv_headwayBarrier_add_mul_ge`,
     `headwaySafeInput_sub_cccDesiredLaw_on_boundary_ge`,
     `headwaySafeInput_sub_cccDesiredLaw_speedWindow_ge`),
   - Theorem 3 (`ccc_headway_safety_theorem`, `ccc_headway_safety_theorem_time`):
     `headway_nagumo_of_gain_eq_inv_th`, `ccc_headway_safe_of_gain_eq_inv_th`,
     `ccc_headway_safe_of_gain_eq_inv_th_time`, `headway_nagumo_of_gain_bound`,
     `ccc_headway_safe_of_gain_bound`, `ccc_headway_safe_of_gain_bound_time`,
     `ccc_headway_safety_theorem`, `ccc_headway_safety_theorem_time`,
   - closed-form time-headway safety filter (`headwaySafetyFilter`, `headwaySafetyFilterTime`),
     local Lipschitz regularity (`locallyLipschitz_cccDesiredLaw`,
     `locallyLipschitz_headwaySafeInput`, `locallyLipschitz_headwaySafetyFilter`), and global
     closed-loop safety (`ccc_headwaySafetyFilter_isSafeClosedLoop`,
     `ccc_headwaySafetyFilter_time_isSafeClosedLoop`).
3. **Concrete Table I Parameters and Time-Headway Witnesses**:
   - exact Table I reciprocal time headway parameters (`tableIExactParams`, `tableIVBar`),
   - joint non-vacuity of Theorem 3 at Table I Point P (`tableIGainsP_satisfies_headway_bullet1`,
     `tableIGainsP_satisfies_headway_bound`, `tableIGainsP_headway_safe`,
     `tableIGainsP_headway_safe_time`),
   - violation of Theorem 3 and boundary Nagumo condition at Table I Point Q
     (`tableIGainsQ_violates_headway_bound`, `exists_tableIGainsQ_headway_boundary_violation`),
   - closed-loop safety of the time-headway safety filter on unsafe Point Q
     (`tableIGainsQ_headwaySafetyFilter_safe`, `tableIGainsQ_headwaySafetyFilter_safe_time`).

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section IV-A, Appendix,
  Table I, Fig. 2, `arXiv:2309.00074v1`):
  - Eq. (26) (`2023_cdc.tex:551–557`): `fderiv_headwayBarrier_apply`,
    `fderiv_headwayBarrier_ne_zero`, `scalarLieDerivG_headwayBarrier`, `lieDerivF_headwayBarrier`,
    `barrierDeriv_headwayBarrier`, `isControlBarrierFunctionWith_headwayBarrier`,
    `isControlBarrierFunction_headwayBarrier`.
  - Eqs. (27)–(28): `headwaySafeInput`,
    `scalarSafeInput_headwayBarrier_eq`, `headway_cbf_condition_iff`,
    `headway_nagumo_condition_iff`.
  - Theorem 3 (Eq. (29)) and Appendix Eqs. (37)–(40):
    `headwaySafeInput_sub_cccDesiredLaw_ge`, `barrierDeriv_headwayBarrier_add_mul_ge`,
    `headwaySafeInput_sub_cccDesiredLaw_on_boundary_ge`,
    `headwaySafeInput_sub_cccDesiredLaw_speedWindow_ge`, `headway_nagumo_of_gain_eq_inv_th`,
    `ccc_headway_safe_of_gain_eq_inv_th`, `ccc_headway_safe_of_gain_eq_inv_th_time`,
    `headway_nagumo_of_gain_bound`, `ccc_headway_safe_of_gain_bound`,
    `ccc_headway_safe_of_gain_bound_time`, `ccc_headway_safety_theorem`,
    `ccc_headway_safety_theorem_time`.
  - Eq. (30), Fig. 2: `headwaySafetyFilter`, `headwaySafetyFilterTime`,
    `scalarSafetyFilter_headwayBarrier_eq`, `locallyLipschitz_headwaySafeInput`,
    `locallyLipschitz_headwaySafetyFilter`, `ccc_headwaySafetyFilter_isSafeClosedLoop`,
    `ccc_headwaySafetyFilter_time_isSafeClosedLoop`,
    `tableIGainsQ_headwaySafetyFilter_safe`, `tableIGainsQ_headwaySafetyFilter_safe_time`.
  - Table I: `tableIExactParams`, `tableIVBar`,
    `tableIGainsP_satisfies_headway_bullet1`, `tableIGainsP_satisfies_headway_bound`,
    `tableIGainsP_headway_safe`, `tableIGainsP_headway_safe_time`,
    `tableIGainsQ_violates_headway_bound`, `exists_tableIGainsQ_headway_boundary_violation`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_00074

/-! ## 1. Scalar Linear & Cooperative Comparison Lemmas and Operating Domains -/

section ComparisonAndDomains

/-- Scalar linear differential inequality comparison lemma: if `φ : ℝ → ℝ` is continuous on
`[0, ∞)` with `0 ≤ φ 0` and has right-hand derivative `φ' t ≥ -c * φ t` whenever `φ t < 0`
(for any `c : ℝ`), then `0 ≤ φ t` for all `t ≥ 0`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_mul
    {φ φ' : ℝ → ℝ} {c : ℝ} (hφ_cont : ContinuousOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici t) t)
    (hge : ∀ t ∈ Ici (0 : ℝ), φ t < 0 → -c * φ t ≤ φ' t) :
    ∀ t ≥ (0 : ℝ), 0 ≤ φ t := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (c * t) * φ t
  let ψ' : ℝ → ℝ := fun t ↦
    Real.exp (c * t) * (c * 1) * φ t + Real.exp (c * t) * φ' t
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hφ_cont
  have hψ0 : 0 ≤ ψ 0 := mul_nonneg (Real.exp_pos _).le hφ0
  have hψ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Ici t) t := fun t ht ↦
    ((((hasDerivAt_id t).const_mul c).exp).hasDerivWithinAt).mul (hderiv t ht)
  intro t ht
  have hψt : 0 ≤ ψ t := by
    refine ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg
      (hψ_cont.mono Ico_subset_Ici_self) hψ0
      (fun s hs ↦ hψ_deriv s hs.1) (fun s hs hneg ↦ ?_) t ⟨ht, lt_add_one t⟩
    have hexp : 0 < Real.exp (c * s) := Real.exp_pos _
    have hφ_neg : φ s < 0 := by
      by_contra hnot
      push Not at hnot
      exact not_le_of_gt hneg (mul_nonneg hexp.le hnot)
    have h1 := hge s hs.1 hφ_neg
    have hprod : 0 ≤ Real.exp (c * s) * (φ' s + c * φ s) :=
      mul_nonneg hexp.le (by linarith)
    dsimp only [ψ']
    linarith
  exact nonneg_of_mul_nonneg_right hψt (Real.exp_pos _)

/-- Two-dimensional cooperative linear differential inequality comparison lemma: if
`y₁, y₂ : ℝ → ℝ` are continuous on `[0, ∞)` with `0 ≤ y₁ 0`, `0 ≤ y₂ 0`, and on `[0, ∞)` have
right-hand derivatives satisfying `y₁' t ≥ -a₁ * y₁ t + y₂ t` and `y₂' t ≥ b * y₁ t - a₂ * y₂ t`
with `0 ≤ b`, then `0 ≤ y₁ t ∧ 0 ≤ y₂ t` for all `t ≥ 0`. -/
theorem nonneg_pair_of_cooperative_hasDerivWithinAt
    {y₁ y₁' y₂ y₂' : ℝ → ℝ} {a₁ a₂ b : ℝ}
    (hy₁_cont : ContinuousOn y₁ (Ici 0)) (hy₂_cont : ContinuousOn y₂ (Ici 0))
    (hy₁0 : 0 ≤ y₁ 0) (hy₂0 : 0 ≤ y₂ 0) (hb : 0 ≤ b)
    (hd₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y₁ (y₁' t) (Ici t) t)
    (hd₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y₂ (y₂' t) (Ici t) t)
    (hge₁ : ∀ t ∈ Ici (0 : ℝ), -a₁ * y₁ t + y₂ t ≤ y₁' t)
    (hge₂ : ∀ t ∈ Ici (0 : ℝ), b * y₁ t - a₂ * y₂ t ≤ y₂' t) :
    ∀ t ≥ (0 : ℝ), 0 ≤ y₁ t ∧ 0 ≤ y₂ t := by
  let disc : ℝ := (a₁ - a₂) ^ 2 + 4 * b
  have hdisc_nonneg : 0 ≤ disc := by positivity
  let c : ℝ := (-(a₁ - a₂) + Real.sqrt disc) / 2
  have hc_nonneg : 0 ≤ c := by
    have hle : a₁ - a₂ ≤ Real.sqrt disc :=
      calc a₁ - a₂ ≤ |a₁ - a₂| := le_abs_self _
        _ = Real.sqrt ((a₁ - a₂) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt disc := Real.sqrt_le_sqrt (by dsimp only [disc]; linarith)
    dsimp only [c]; linarith
  have hc_quad : c ^ 2 + (a₁ - a₂) * c - b = 0 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    calc c ^ 2 + (a₁ - a₂) * c - b
        = (Real.sqrt disc ^ 2 - ((a₁ - a₂) ^ 2 + 4 * b)) / 4 := by dsimp only [c]; ring
      _ = 0 := by rw [hsq]; dsimp only [disc]; ring
  let Φ : ℝ → ℝ := fun t ↦ c * y₁ t + y₂ t
  have hΦ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ Φ t := by
    refine nonneg_of_hasDerivWithinAt_ge_neg_mul (c := a₂ - c)
      ((continuousOn_const.mul hy₁_cont).add hy₂_cont) (by dsimp only [Φ]; nlinarith)
      (fun t ht ↦ ((hd₁ t ht).const_mul c).add (hd₂ t ht)) fun t ht _ ↦ ?_
    have h1 := hge₁ t ht
    have h2 := hge₂ t ht
    have hmul1 : c * (-a₁ * y₁ t + y₂ t) ≤ c * y₁' t := mul_le_mul_of_nonneg_left h1 hc_nonneg
    have hid : -(a₂ - c) * Φ t = c * (-a₁ * y₁ t + y₂ t) + (b * y₁ t - a₂ * y₂ t) +
        (c ^ 2 + (a₁ - a₂) * c - b) * y₁ t := by dsimp only [Φ]; ring
    rw [hid, hc_quad, zero_mul, add_zero]
    linarith
  have hy₁_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ y₁ t := by
    refine nonneg_of_hasDerivWithinAt_ge_neg_mul (c := a₁ + c) hy₁_cont hy₁0 hd₁ fun t ht _ ↦ ?_
    have h1 := hge₁ t ht
    have hΦt := hΦ_nonneg t ht
    dsimp only [Φ] at hΦt
    linarith
  have hy₂_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ y₂ t := by
    refine nonneg_of_hasDerivWithinAt_ge_neg_mul (c := a₂) hy₂_cont hy₂0 hd₂ fun t ht _ ↦ ?_
    have h2 := hge₂ t ht
    have hy₁t := hy₁_nonneg t ht
    nlinarith
  exact fun t ht ↦ ⟨hy₁_nonneg t ht, hy₂_nonneg t ht⟩

/-- Bridge lemma identifying `distSafeSet P` with `safeSet (distBarrier P)`. -/
theorem distSafeSet_eq_safeSet (P : CCCParams) : distSafeSet P = safeSet (distBarrier P) := by
  ext x; rw [mem_safeSet_iff]; exact mem_distSafeSet_iff_nonneg P x

/-- Bridge lemma identifying `headwaySafeSet P` with `safeSet (headwayBarrier P)`. -/
theorem headwaySafeSet_eq_safeSet (P : CCCParams) :
    headwaySafeSet P = safeSet (headwayBarrier P) := by
  ext x; rw [mem_safeSet_iff]; exact mem_headwaySafeSet_iff_nonneg P x

/-- Bridge lemma identifying `ttcSafeSet P` with `safeSet (ttcBarrier P)`. -/
theorem ttcSafeSet_eq_safeSet (P : CCCParams) : ttcSafeSet P = safeSet (ttcBarrier P) := by
  ext x; rw [mem_safeSet_iff]; exact mem_ttcSafeSet_iff_nonneg P x

/-- Domain of non-reversing ego vehicle speed `{x | 0 ≤ v}`. -/
def nonnegVelDomain : Set CCCState := {x : CCCState | 0 ≤ stateVel x}

theorem nonnegVelDomain_def : nonnegVelDomain = {x : CCCState | 0 ≤ stateVel x} := by rfl

@[simp, grind =]
theorem mem_nonnegVelDomain_iff {x : CCCState} : x ∈ nonnegVelDomain ↔ 0 ≤ stateVel x := Iff.rfl

/-- Domain of non-reversing ego and lead vehicle speeds `{x | 0 ≤ v ∧ 0 ≤ v_L}`. -/
def nonnegSpeedsDomain : Set CCCState := {x : CCCState | 0 ≤ stateVel x ∧ 0 ≤ stateLeadVel x}

theorem nonnegSpeedsDomain_def :
    nonnegSpeedsDomain = {x : CCCState | 0 ≤ stateVel x ∧ 0 ≤ stateLeadVel x} := by rfl

@[simp, grind =]
theorem mem_nonnegSpeedsDomain_iff {x : CCCState} :
    x ∈ nonnegSpeedsDomain ↔ 0 ≤ stateVel x ∧ 0 ≤ stateLeadVel x := Iff.rfl

/-- Bounded speed operating window `{x | v ∈ [0, vBar] ∧ v_L ∈ [0, vBar]}`. -/
def speedWindow (vBar : ℝ) : Set CCCState :=
  {x : CCCState | stateVel x ∈ Icc 0 vBar ∧ stateLeadVel x ∈ Icc 0 vBar}

theorem speedWindow_def (vBar : ℝ) :
    speedWindow vBar = {x : CCCState | stateVel x ∈ Icc 0 vBar ∧ stateLeadVel x ∈ Icc 0 vBar} :=
  by rfl

@[simp, grind =]
theorem mem_speedWindow_iff {vBar : ℝ} {x : CCCState} :
    x ∈ speedWindow vBar ↔ stateVel x ∈ Icc 0 vBar ∧ stateLeadVel x ∈ Icc 0 vBar := Iff.rfl

theorem speedWindow_subset_nonnegSpeedsDomain (vBar : ℝ) :
    speedWindow vBar ⊆ nonnegSpeedsDomain :=
  fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩

theorem speedWindow_subset_nonnegVelDomain (vBar : ℝ) :
    speedWindow vBar ⊆ nonnegVelDomain :=
  fun _ hx ↦ hx.1.1

theorem abs_stateLeadVel_sub_stateVel_le_of_mem_speedWindow {vBar : ℝ} {x : CCCState}
    (hx : x ∈ speedWindow vBar) :
    |stateLeadVel x - stateVel x| ≤ vBar := by
  rw [abs_le]
  exact ⟨by linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2],
    by linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩

end ComparisonAndDomains

/-! ## 2. Safe Time Headway: Lie Derivatives, Safety Conditions, and Safety Filter -/

section SafeTimeHeadway

/-- Fréchet derivative of `headwayBarrier P` evaluated on a tangent vector `v`. -/
@[simp, grind =]
theorem fderiv_headwayBarrier_apply (P : CCCParams) (x v : CCCState) :
    fderiv ℝ (headwayBarrier P) x v = P.th⁻¹ * stateDist v - stateVel v := by
  rw [(hasFDerivAt_headwayBarrier P x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, stateDist_apply, stateVel_apply]

/-- Nonvanishing gradient of `headwayBarrier P` everywhere on `CCCState`. -/
theorem fderiv_headwayBarrier_ne_zero (P : CCCParams) (x : CCCState) :
    fderiv ℝ (headwayBarrier P) x ≠ 0 := by
  intro hz
  have h1 := DFunLike.congr_fun hz (mkCCCState 0 1 0)
  rw [fderiv_headwayBarrier_apply P, zero_apply] at h1
  simp at h1

/-- Scalar control Lie derivative $L_g h_{\mathrm{TH}}(x) = -1$. -/
@[grind =]
theorem scalarLieDerivG_headwayBarrier (P : CCCParams) (x : CCCState) :
    scalarLieDerivG (headwayBarrier P) cccInputVec x = -1 := by
  rw [scalarLieDerivG_apply, fderiv_headwayBarrier_apply P, stateDist_cccInputVec,
    stateVel_cccInputVec]
  ring

theorem scalarLieDerivG_headwayBarrier_neg (P : CCCParams) (x : CCCState) :
    scalarLieDerivG (headwayBarrier P) cccInputVec x < 0 := by
  rw [scalarLieDerivG_headwayBarrier P]; norm_num

/-- Drift Lie derivative $L_f h_{\mathrm{TH}}(x) = T_{\mathrm{h}}^{-1} (v_{\mathrm{L}} - v) +
p(v)$. -/
@[grind =]
theorem lieDerivF_headwayBarrier (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) :
    lieDerivF (headwayBarrier P) (cccDrift p aL) x =
      P.th⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) := by
  rw [lieDerivF_apply, fderiv_headwayBarrier_apply P, stateDist_cccDrift, stateVel_cccDrift]
  ring

/-- Time derivative $\dot{h}_{\mathrm{TH}}(x, u) = T_{\mathrm{h}}^{-1}(v_{\mathrm{L}} - v) +
p(v) - u$. -/
@[grind =]
theorem barrierDeriv_headwayBarrier (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x u =
      P.th⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) - u := by
  rw [barrierDeriv_apply, lieDerivF_headwayBarrier P, lieDerivG_scalarInputMap,
    scalarLieDerivG_headwayBarrier P]
  ring

/-- `headwayBarrier P` is a Control Barrier Function with any extended class-$\mathcal{K}_\infty$
function `α`. -/
theorem isControlBarrierFunctionWith_headwayBarrier (P : CCCParams) (p aL : ℝ → ℝ) {α : ℝ → ℝ}
    (hα : ODE.IsExtendedClassKInf α) :
    IsControlBarrierFunctionWith (cccDrift p aL) (scalarInputMap cccInputVec)
      (headwayBarrier P) α := by
  rw [isControlBarrierFunctionWith_iff]
  refine ⟨differentiable_headwayBarrier P, hα, fun x _ ↦ ?_⟩
  rw [cbf_condition_iff_lieDerivG_zero]
  intro hz
  have h1 : scalarLieDerivG (headwayBarrier P) cccInputVec x = 0 :=
    (lieDerivG_scalarInputMap_eq_zero_iff (headwayBarrier P) cccInputVec x).mp hz
  rw [scalarLieDerivG_headwayBarrier] at h1
  norm_num at h1

/-- `headwayBarrier P` is a Control Barrier Function for the car-following system. -/
theorem isControlBarrierFunction_headwayBarrier (P : CCCParams) (p aL : ℝ → ℝ) :
    IsControlBarrierFunction (cccDrift p aL) (scalarInputMap cccInputVec) (headwayBarrier P) :=
  isControlBarrierFunction_iff.mpr
    ⟨id, isControlBarrierFunctionWith_headwayBarrier P p aL ODE.isExtendedClassKInf_id⟩

/-- Safe input threshold for time headway:
$k_{\mathrm{s}}(x) = T_{\mathrm{h}}^{-1}(v_{\mathrm{L}} - v) + p(v) +
\alpha(h_{\mathrm{TH}}(x))$. -/
noncomputable def headwaySafeInput (P : CCCParams) (p α : ℝ → ℝ) (x : CCCState) : ℝ :=
  P.th⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + α (headwayBarrier P x)

theorem headwaySafeInput_def (P : CCCParams) (p α : ℝ → ℝ) :
    headwaySafeInput P p α = fun x : CCCState ↦
      P.th⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + α (headwayBarrier P x) := by rfl

@[simp, grind =]
theorem headwaySafeInput_apply (P : CCCParams) (p α : ℝ → ℝ) (x : CCCState) :
    headwaySafeInput P p α x =
      P.th⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + α (headwayBarrier P x) := by rfl

/-- `scalarSafeInput` specialized to `headwayBarrier P` simplifies to `headwaySafeInput`. -/
theorem scalarSafeInput_headwayBarrier_eq (P : CCCParams) (p aL α : ℝ → ℝ) (x : CCCState) :
    scalarSafeInput (headwayBarrier P) (cccDrift p aL) cccInputVec α x =
      headwaySafeInput P p α x := by
  rw [scalarSafeInput_apply, lieDerivF_headwayBarrier P, scalarLieDerivG_headwayBarrier P,
    headwaySafeInput_apply P]
  ring

/-- Equivalence between the CBF inequality and `0 ≤ headwaySafeInput P p α x - u`. -/
theorem headway_cbf_condition_iff (P : CCCParams) (p aL α : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    -α (headwayBarrier P x) ≤
        barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x u ↔
      0 ≤ headwaySafeInput P p α x - u := by
  rw [barrierDeriv_headwayBarrier, headwaySafeInput_apply]
  constructor <;> intro h <;> linarith

/-- On `safeBoundary (headwayBarrier P)` with `α 0 = 0`, Nagumo's condition `0 ≤ barrierDeriv`
is equivalent to `0 ≤ headwaySafeInput P p α x - k x`. -/
theorem headway_nagumo_condition_iff (P : CCCParams) (p aL : ℝ → ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0)
    (k : CCCState → ℝ) {x : CCCState} (hx : x ∈ safeBoundary (headwayBarrier P)) :
    0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x (k x) ↔
      0 ≤ headwaySafeInput P p α x - k x := by
  have h1 := headway_cbf_condition_iff P p aL α x (k x)
  rwa [mem_safeBoundary_iff.mp hx, hα0, neg_zero] at h1

/-- Lower bound on `headwaySafeInput P p α x - cccDesiredLaw P G aL x` eliminating speed-limit
saturations and non-negative resistance `p (stateVel x)`. -/
theorem headwaySafeInput_sub_cccDesiredLaw_ge (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ)
    {x : CCCState} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hp : 0 ≤ p (stateVel x)) :
    α (headwayBarrier P x) + P.th⁻¹ * (stateLeadVel x - stateVel x) -
        G.A * (P.kappa * (stateDist x - P.dSt) - stateVel x) -
        G.B * (stateLeadVel x - stateVel x) ≤
      headwaySafeInput P p α x - cccDesiredLaw P G aL x := by
  rw [headwaySafeInput_apply, cccDesiredLaw_apply, hC, zero_mul, add_zero]
  have hV : G.A * (rangePolicyV P (stateDist x) - stateVel x) ≤
      G.A * (P.kappa * (stateDist x - P.dSt) - stateVel x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (rangePolicyV_le_linear P (stateDist x)) _) hA
  have hW : G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) ≤
      G.B * (stateLeadVel x - stateVel x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (speedPolicyW_le_self P (stateLeadVel x)) _) hB
  linarith

/-- Global linear lower bound on `barrierDeriv + (G.A * P.kappa * P.th) * headwayBarrier P x`
valid at every state in `CCCState`. -/
theorem barrierDeriv_headwayBarrier_add_mul_ge (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {x : CCCState} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hp : 0 ≤ p (stateVel x)) :
    G.A * P.kappa * (P.dSt - P.dSf) + G.A * (1 - P.kappa * P.th) * stateVel x +
        (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) ≤
      barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) + (G.A * P.kappa * P.th) * headwayBarrier P x := by
  have h1 := headwaySafeInput_sub_cccDesiredLaw_ge P G p aL (fun _ ↦ 0) hA hB hC hp
  rw [headwaySafeInput_apply] at h1
  rw [barrierDeriv_headwayBarrier]
  have hth_ne : P.th ≠ 0 := P.th_pos.ne'
  have hid : (P.th⁻¹ * (stateLeadVel x - stateVel x) -
        G.A * (P.kappa * (stateDist x - P.dSt) - stateVel x) -
        G.B * (stateLeadVel x - stateVel x)) + (G.A * P.kappa * P.th) * headwayBarrier P x =
      G.A * P.kappa * (P.dSt - P.dSf) + G.A * (1 - P.kappa * P.th) * stateVel x +
        (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) := by
    rw [headwayBarrier_apply]
    field_simp [hth_ne]
    ring
  linarith

/-- Boundary lower bound on `headwaySafeInput P p α x - cccDesiredLaw P G aL x` when
`headwayBarrier P x = 0`. -/
theorem headwaySafeInput_sub_cccDesiredLaw_on_boundary_ge (P : CCCParams) (G : CCCGains)
    (p aL : ℝ → ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) {x : CCCState}
    (hx : x ∈ safeBoundary (headwayBarrier P))
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hp : 0 ≤ p (stateVel x)) :
    G.A * (P.th⁻¹ - P.kappa) * (stateDist x - P.dSf) + G.A * P.kappa * (P.dSt - P.dSf) +
        (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) ≤
      headwaySafeInput P p α x - cccDesiredLaw P G aL x := by
  have h1 := headwaySafeInput_sub_cccDesiredLaw_ge P G p aL α hA hB hC hp
  have hx0 : headwayBarrier P x = 0 := mem_safeBoundary_iff.mp hx
  rw [hx0, hα0, zero_add] at h1
  have hv_zero : stateVel x - P.th⁻¹ * (stateDist x - P.dSf) = 0 := by
    rw [headwayBarrier_apply, div_eq_inv_mul] at hx0; linarith
  have hid : P.th⁻¹ * (stateLeadVel x - stateVel x) -
        G.A * (P.kappa * (stateDist x - P.dSt) - stateVel x) -
        G.B * (stateLeadVel x - stateVel x) =
      G.A * (P.th⁻¹ - P.kappa) * (stateDist x - P.dSf) + G.A * P.kappa * (P.dSt - P.dSf) +
        (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) +
        G.A * (stateVel x - P.th⁻¹ * (stateDist x - P.dSf)) := by ring
  rw [hv_zero, mul_zero, add_zero] at hid
  linarith

/-- Lower bound on `headwaySafeInput P p α x - cccDesiredLaw P G aL x` on
`safeBoundary (headwayBarrier P) ∩ speedWindow vBar` when `P.kappa ≤ P.th⁻¹`. -/
theorem headwaySafeInput_sub_cccDesiredLaw_speedWindow_ge (P : CCCParams) (G : CCCGains)
    (p aL : ℝ → ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) {vBar : ℝ} {x : CCCState}
    (hx : x ∈ safeBoundary (headwayBarrier P)) (hw : x ∈ speedWindow vBar)
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hκ : P.kappa ≤ P.th⁻¹)
    (hp : 0 ≤ p (stateVel x)) :
    G.A * P.kappa * (P.dSt - P.dSf) - |P.th⁻¹ - G.B| * vBar ≤
      headwaySafeInput P p α x - cccDesiredLaw P G aL x := by
  have h1 := headwaySafeInput_sub_cccDesiredLaw_on_boundary_ge P G p aL hα0 hx hA hB hC hp
  have hx0 : headwayBarrier P x = 0 := mem_safeBoundary_iff.mp hx
  have hD_nonneg : 0 ≤ stateDist x - P.dSf := by
    have hv : 0 ≤ stateVel x := hw.1.1
    rw [headwayBarrier_apply] at hx0
    have hdiv : 0 ≤ (stateDist x - P.dSf) / P.th := by linarith
    exact (div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith [P.th_pos, h.2]) |>.1
  have hterm1 : 0 ≤ G.A * (P.th⁻¹ - P.kappa) * (stateDist x - P.dSf) :=
    mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hκ)) hD_nonneg
  have habs : -(|P.th⁻¹ - G.B| * vBar) ≤ (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) := by
    have hprod : |(P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x)| ≤ |P.th⁻¹ - G.B| * vBar := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_stateLeadVel_sub_stateVel_le_of_mem_speedWindow hw)
        (abs_nonneg _)
    linarith [neg_abs_le ((P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x))]
  linarith

/-- Nagumo boundary certification for time headway when `G.B = P.th⁻¹`, `P.kappa ≤ P.th⁻¹`,
`P.dSf ≤ P.dSt`, `0 ≤ G.A`, `G.C = 0`, and `0 ≤ p v` for `v ≥ 0`. -/
theorem headway_nagumo_of_gain_eq_inv_th (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    (hA : 0 ≤ G.A) (hC : G.C = 0) (hd : P.dSf ≤ P.dSt) (hκ : P.kappa ≤ P.th⁻¹)
    (hB_eq : G.B = P.th⁻¹) (hp : ∀ v ≥ 0, 0 ≤ p v) :
    ∀ x ∈ safeBoundary (headwayBarrier P) ∩ nonnegVelDomain,
      0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) := by
  intro x ⟨hxb, hxv⟩
  rw [headway_nagumo_condition_iff P p aL (α := fun _ ↦ 0) rfl (cccDesiredLaw P G aL) hxb]
  have hB : 0 ≤ G.B := by rw [hB_eq]; exact inv_nonneg.mpr P.th_pos.le
  have h1 := headwaySafeInput_sub_cccDesiredLaw_on_boundary_ge P G p aL (α := fun _ ↦ 0) rfl hxb
    hA hB hC (hp (stateVel x) hxv)
  have hx0 : headwayBarrier P x = 0 := mem_safeBoundary_iff.mp hxb
  have hD_nonneg : 0 ≤ stateDist x - P.dSf := by
    rw [headwayBarrier_apply] at hx0
    have hdiv : 0 ≤ (stateDist x - P.dSf) / P.th := by linarith [mem_nonnegVelDomain_iff.mp hxv]
    have hmul := mul_nonneg hdiv P.th_pos.le
    rwa [div_mul_cancel₀ _ P.th_pos.ne'] at hmul
  have ht1 : 0 ≤ G.A * (P.th⁻¹ - P.kappa) * (stateDist x - P.dSf) :=
    mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hκ)) hD_nonneg
  have ht2 : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) :=
    mul_nonneg (mul_nonneg hA P.kappa_pos.le) (sub_nonneg.mpr hd)
  rw [hB_eq, sub_self, zero_mul, add_zero] at h1
  linarith

private lemma headwayBarrier_comp_setup (P : CCCParams) {x₀ : CCCState}
    (hx₀ : x₀ ∈ safeSet (headwayBarrier P)) {γ : ℝ → CCCState}
    (hγ_cont : ContinuousOn γ (Ici 0)) (hγ0 : γ 0 = x₀) :
    ContinuousOn (headwayBarrier P ∘ γ) (Ici 0) ∧ 0 ≤ (headwayBarrier P ∘ γ) 0 :=
  ⟨(differentiable_headwayBarrier P).continuous.comp_continuousOn hγ_cont,
    by simpa only [Function.comp_apply, hγ0] using mem_safeSet_iff.mp hx₀⟩

private lemma hasDerivWithinAt_headwayBarrier_comp_time
    (P : CCCParams) (p aL : ℝ → ℝ) (k : ℝ → CCCState → ℝ) {x₀ : CCCState} {γ : ℝ → CCCState}
    (hγ : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z + scalarInputMap cccInputVec z (k t z)) x₀ γ)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (headwayBarrier P ∘ γ)
      (barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL s))
        (scalarInputMap cccInputVec) (γ s) (k s (γ s)))
      (Ici s) s := by
  have hd := (differentiable_headwayBarrier P (γ s)).hasFDerivAt.comp_hasDerivWithinAt s
    (hγ.hasDerivWithinAt_Ici hs)
  have hfd : fderiv ℝ (headwayBarrier P) (γ s)
      (cccDriftTime p aL s (γ s) + scalarInputMap cccInputVec (γ s) (k s (γ s))) =
      barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL s))
        (scalarInputMap cccInputVec) (γ s) (k s (γ s)) := by
    rw [barrierDeriv_closedLoop, closedLoopField_apply, cccDriftTime_eq_cccDrift_const]
  simpa only [hfd] using hd

private lemma isSafeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg
    (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ) {Ω : Set CCCState}
    (hnonneg : ∀ x ∈ Ω,
      0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) + (G.A * P.kappa * P.th) * headwayBarrier P x) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      Ω (headwaySafeSet P) := by
  rw [headwaySafeSet_eq_safeSet, isSafeClosedLoopOn_iff]
  intro x₀ hx₀ γ hγ t ht
  obtain ⟨hcont, h0⟩ := headwayBarrier_comp_setup P hx₀ hγ.continuousOn hγ.apply_zero
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (headwayBarrier P ∘ γ)
      (barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) (γ s)
        (cccDesiredLaw P G aL (γ s))) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_barrier_comp (differentiable_headwayBarrier P (γ s))
      (hγ.hasDerivWithinAt_Ici hs)
  refine mem_safeSet_iff.mpr (nonneg_of_hasDerivWithinAt_ge_neg_mul
    (c := G.A * P.kappa * P.th) hcont h0 hderiv (fun s hs _ ↦ ?_) t ht)
  have h1 := hnonneg (γ s) (hγ.2.1 s hs)
  dsimp only [Function.comp_apply]
  linarith

/-- Closed-loop forward invariance of `headwaySafeSet P` on `nonnegVelDomain` when
`G.B = P.th⁻¹`, `P.kappa ≤ P.th⁻¹`, `P.dSf ≤ P.dSt`, `0 ≤ G.A`, `G.C = 0`, and `0 ≤ p v` for
`v ≥ 0`. -/
theorem ccc_headway_safe_of_gain_eq_inv_th (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    (hA : 0 ≤ G.A) (hC : G.C = 0) (hd : P.dSf ≤ P.dSt) (hκ : P.kappa ≤ P.th⁻¹)
    (hB_eq : G.B = P.th⁻¹) (hp : ∀ v ≥ 0, 0 ≤ p v) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      nonnegVelDomain (headwaySafeSet P) := by
  have hB : 0 ≤ G.B := by rw [hB_eq]; exact inv_nonneg.mpr P.th_pos.le
  have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
    have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
    rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
  have ht1 : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) :=
    mul_nonneg (mul_nonneg hA P.kappa_pos.le) (sub_nonneg.mpr hd)
  refine isSafeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL fun x hx ↦ ?_
  have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p aL hA hB hC (hp _ hx)
  have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
    mul_nonneg (mul_nonneg hA h1_nonneg) hx
  rw [hB_eq, sub_self, zero_mul, add_zero] at h1
  linarith

/-- Nagumo boundary certification on `safeBoundary (headwayBarrier P) ∩ speedWindow vBar` under
the gain lower bound `|P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A`. -/
theorem headway_nagumo_of_gain_bound (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hd : P.dSf < P.dSt) (hκ : P.kappa ≤ P.th⁻¹)
    (hbound : |P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v) :
    ∀ x ∈ safeBoundary (headwayBarrier P) ∩ speedWindow vBar,
      0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) := by
  intro x ⟨hxb, hxw⟩
  rw [headway_nagumo_condition_iff P p aL (α := fun _ ↦ 0) rfl (cccDesiredLaw P G aL) hxb]
  have h1 := headwaySafeInput_sub_cccDesiredLaw_speedWindow_ge P G p aL (α := fun _ ↦ 0) rfl
    hxb hxw hA hB hC hκ (hp (stateVel x) hxw.1)
  have hdenom_pos : 0 < P.kappa * (P.dSt - P.dSf) := mul_pos P.kappa_pos (sub_pos.mpr hd)
  have hmul := (div_le_iff₀ hdenom_pos).mp hbound
  linarith

/-- Closed-loop forward invariance of `headwaySafeSet P` on `speedWindow vBar` under the gain
lower bound `|P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A`. -/
theorem ccc_headway_safe_of_gain_bound (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hd : P.dSf < P.dSt) (hκ : P.kappa ≤ P.th⁻¹)
    (hbound : |P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      (speedWindow vBar) (headwaySafeSet P) := by
  have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
    have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
    rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
  have hdenom_pos : 0 < P.kappa * (P.dSt - P.dSf) := mul_pos P.kappa_pos (sub_pos.mpr hd)
  have hmul := (div_le_iff₀ hdenom_pos).mp hbound
  refine isSafeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL fun x hx ↦ ?_
  have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p aL hA hB hC (hp _ hx.1)
  have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
    mul_nonneg (mul_nonneg hA h1_nonneg) hx.1.1
  have habs : -(|P.th⁻¹ - G.B| * vBar) ≤ (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) := by
    have hprod : |(P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x)| ≤ |P.th⁻¹ - G.B| * vBar := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_stateLeadVel_sub_stateVel_le_of_mem_speedWindow hx)
        (abs_nonneg _)
    linarith [neg_abs_le ((P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x))]
  linarith

/-- Combined safe time-headway theorem on `speedWindow vBar`: under non-negative gains `A, B`
with `C = 0`, `κ ≤ T_h⁻¹`, non-negative resistance on `[0, vBar]`, and either `D_sf ≤ D_st` with
`B = T_h⁻¹` or `D_sf < D_st` with `|T_h⁻¹ - B| * vBar / (κ * (D_st - D_sf)) ≤ A`,
`headwaySafeSet P` is forward invariant on `speedWindow vBar`. -/
theorem ccc_headway_safety_theorem (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hκ : P.kappa ≤ P.th⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hcond : (P.dSf ≤ P.dSt ∧ G.B = P.th⁻¹) ∨
      (P.dSf < P.dSt ∧ |P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A)) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      (speedWindow vBar) (headwaySafeSet P) := by
  rcases hcond with ⟨hd, hB_eq⟩ | ⟨hd, hbound⟩
  · have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
      have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
      rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
    have ht1 : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) :=
      mul_nonneg (mul_nonneg hA P.kappa_pos.le) (sub_nonneg.mpr hd)
    refine isSafeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL fun x hx ↦ ?_
    have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p aL hA hB hC (hp _ hx.1)
    have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
      mul_nonneg (mul_nonneg hA h1_nonneg) hx.1.1
    rw [hB_eq, sub_self, zero_mul, add_zero] at h1
    linarith
  · exact ccc_headway_safe_of_gain_bound P G p aL hA hB hC hd hκ hbound hp

private lemma isSafeTimeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg
    (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ) {Ω : Set CCCState}
    (hnonneg : ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Ω,
      0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL t))
          (scalarInputMap cccInputVec) x (cccDesiredLawTime P G aL t x) +
        (G.A * P.kappa * P.th) * headwayBarrier P x) :
    IsSafeTimeClosedLoopOn (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (cccDesiredLawTime P G aL) Ω (headwaySafeSet P) := by
  rw [headwaySafeSet_eq_safeSet, isSafeTimeClosedLoopOn_iff]
  intro x₀ hx₀ γ hγ hΩ t ht
  obtain ⟨hcont, h0⟩ := headwayBarrier_comp_setup P hx₀ hγ.continuousOn hγ.apply_zero
  refine mem_safeSet_iff.mpr (nonneg_of_hasDerivWithinAt_ge_neg_mul
    (c := G.A * P.kappa * P.th) hcont h0
    (fun s hs ↦ hasDerivWithinAt_headwayBarrier_comp_time P p aL (cccDesiredLawTime P G aL) hγ hs)
    (fun s hs _ ↦ ?_) t ht)
  have h1 := hnonneg s hs (γ s) (hΩ s hs)
  dsimp only [Function.comp_apply]
  linarith

/-- Time-varying closed-loop forward invariance of `headwaySafeSet P` on `nonnegVelDomain` for
arbitrary exogenous lead-vehicle acceleration `aL : ℝ → ℝ` (`aL(t)`) when `G.B = P.th⁻¹`,
`P.kappa ≤ P.th⁻¹`, `P.dSf ≤ P.dSt`, `0 ≤ G.A`, `G.C = 0`, and `0 ≤ p v` for `v ≥ 0`. -/
theorem ccc_headway_safe_of_gain_eq_inv_th_time (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    (hA : 0 ≤ G.A) (hC : G.C = 0) (hd : P.dSf ≤ P.dSt) (hκ : P.kappa ≤ P.th⁻¹)
    (hB_eq : G.B = P.th⁻¹) (hp : ∀ v ≥ 0, 0 ≤ p v) :
    IsSafeTimeClosedLoopOn (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (cccDesiredLawTime P G aL) nonnegVelDomain (headwaySafeSet P) := by
  have hB : 0 ≤ G.B := by rw [hB_eq]; exact inv_nonneg.mpr P.th_pos.le
  have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
    have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
    rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
  have ht1 : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) :=
    mul_nonneg (mul_nonneg hA P.kappa_pos.le) (sub_nonneg.mpr hd)
  refine isSafeTimeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL
    fun t _ x hx ↦ ?_
  have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p (fun _ ↦ aL t) hA hB hC (hp _ hx)
  have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
    mul_nonneg (mul_nonneg hA h1_nonneg) hx
  rw [hB_eq, sub_self, zero_mul, add_zero] at h1
  simpa only [cccDesiredLawTime_eq_cccDesiredLaw_const] using (by linarith :
    0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL t)) (scalarInputMap cccInputVec)
      x (cccDesiredLaw P G (fun _ ↦ aL t) x) + G.A * P.kappa * P.th * headwayBarrier P x)

/-- Time-varying closed-loop forward invariance of `headwaySafeSet P` on `speedWindow vBar` for
arbitrary exogenous lead-vehicle acceleration `aL : ℝ → ℝ` (`aL(t)`) under the gain lower bound
`|P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A`. -/
theorem ccc_headway_safe_of_gain_bound_time (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {vBar : ℝ} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hd : P.dSf < P.dSt)
    (hκ : P.kappa ≤ P.th⁻¹)
    (hbound : |P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v) :
    IsSafeTimeClosedLoopOn (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (cccDesiredLawTime P G aL) (speedWindow vBar) (headwaySafeSet P) := by
  have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
    have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
    rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
  have hdenom_pos : 0 < P.kappa * (P.dSt - P.dSf) := mul_pos P.kappa_pos (sub_pos.mpr hd)
  have hmul := (div_le_iff₀ hdenom_pos).mp hbound
  refine isSafeTimeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL
    fun t _ x hx ↦ ?_
  have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p (fun _ ↦ aL t) hA hB hC (hp _ hx.1)
  have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
    mul_nonneg (mul_nonneg hA h1_nonneg) hx.1.1
  have habs : -(|P.th⁻¹ - G.B| * vBar) ≤ (P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x) := by
    have hprod : |(P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x)| ≤ |P.th⁻¹ - G.B| * vBar := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_stateLeadVel_sub_stateVel_le_of_mem_speedWindow hx)
        (abs_nonneg _)
    linarith [neg_abs_le ((P.th⁻¹ - G.B) * (stateLeadVel x - stateVel x))]
  simpa only [cccDesiredLawTime_eq_cccDesiredLaw_const] using (by linarith :
    0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL t)) (scalarInputMap cccInputVec)
      x (cccDesiredLaw P G (fun _ ↦ aL t) x) + G.A * P.kappa * P.th * headwayBarrier P x)

/-- Combined safe time-headway theorem on `speedWindow vBar` for arbitrary exogenous time-varying
lead-vehicle acceleration `aL : ℝ → ℝ` (`aL(t)`). -/
theorem ccc_headway_safety_theorem_time (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {vBar : ℝ} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC : G.C = 0) (hκ : P.kappa ≤ P.th⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hcond : (P.dSf ≤ P.dSt ∧ G.B = P.th⁻¹) ∨
      (P.dSf < P.dSt ∧ |P.th⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A)) :
    IsSafeTimeClosedLoopOn (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (cccDesiredLawTime P G aL) (speedWindow vBar) (headwaySafeSet P) := by
  rcases hcond with ⟨hd, hB_eq⟩ | ⟨hd, hbound⟩
  · have h1_nonneg : 0 ≤ 1 - P.kappa * P.th := by
      have hmul : P.kappa * P.th ≤ P.th⁻¹ * P.th := mul_le_mul_of_nonneg_right hκ P.th_pos.le
      rw [inv_mul_cancel₀ P.th_pos.ne'] at hmul; linarith
    have ht1 : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) :=
      mul_nonneg (mul_nonneg hA P.kappa_pos.le) (sub_nonneg.mpr hd)
    refine isSafeTimeClosedLoopOn_headwaySafeSet_of_barrierDeriv_add_mul_nonneg P G p aL
      fun t _ x hx ↦ ?_
    have h1 := barrierDeriv_headwayBarrier_add_mul_ge P G p (fun _ ↦ aL t) hA hB hC (hp _ hx.1)
    have ht2 : 0 ≤ G.A * (1 - P.kappa * P.th) * stateVel x :=
      mul_nonneg (mul_nonneg hA h1_nonneg) hx.1.1
    rw [hB_eq, sub_self, zero_mul, add_zero] at h1
    simpa only [cccDesiredLawTime_eq_cccDesiredLaw_const] using (by linarith :
      0 ≤ barrierDeriv (headwayBarrier P) (cccDrift p (fun _ ↦ aL t)) (scalarInputMap cccInputVec)
        x (cccDesiredLaw P G (fun _ ↦ aL t) x) + G.A * P.kappa * P.th * headwayBarrier P x)
  · exact ccc_headway_safe_of_gain_bound_time P G p aL hA hB hC hd hκ hbound hp

/-- Closed-form time-headway safety filter
$k(t, x) = \min\{k_{\mathrm{d}}(t, x), k_{\mathrm{s}}(x)\}$ for exogenous `aL(t)`. -/
noncomputable def headwaySafetyFilterTime (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ)
    (t : ℝ) (x : CCCState) : ℝ :=
  min (cccDesiredLawTime P G aL t x) (headwaySafeInput P p α x)

theorem headwaySafetyFilterTime_def (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ) :
    headwaySafetyFilterTime P G p aL α = fun t : ℝ ↦ fun x : CCCState ↦
      min (cccDesiredLawTime P G aL t x) (headwaySafeInput P p α x) := by rfl

@[simp, grind =]
theorem headwaySafetyFilterTime_apply (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ)
    (t : ℝ) (x : CCCState) :
    headwaySafetyFilterTime P G p aL α t x =
      min (cccDesiredLawTime P G aL t x) (headwaySafeInput P p α x) := by rfl

/-- Global closed-loop safety of `headwaySafetyFilterTime P G p aL α` for arbitrary feedback gains
`G` and arbitrary exogenous time-varying lead acceleration `aL : ℝ → ℝ` whenever `α` is extended
class $\mathcal{K}_\infty$. -/
theorem ccc_headwaySafetyFilter_time_isSafeClosedLoop (P : CCCParams) (G : CCCGains)
    (p aL : ℝ → ℝ) {α : ℝ → ℝ} (hα : ODE.IsExtendedClassKInf α) :
    IsSafeTimeClosedLoop (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilterTime P G p aL α) (headwaySafeSet P) := by
  rw [headwaySafeSet_eq_safeSet, isSafeTimeClosedLoop_iff]
  intro x₀ hx₀ γ hγ t ht
  obtain ⟨hcont, h0⟩ := headwayBarrier_comp_setup P hx₀ hγ.continuousOn hγ.apply_zero
  refine mem_safeSet_iff.mpr (ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf hα hcont h0
    (fun s hs ↦ hasDerivWithinAt_headwayBarrier_comp_time P p aL
      (headwaySafetyFilterTime P G p aL α) hγ hs)
    (fun s _ ↦ ?_) t ht)
  rw [barrierDeriv_headwayBarrier, headwaySafetyFilterTime_apply]
  have hmin : min (cccDesiredLawTime P G aL s (γ s)) (headwaySafeInput P p α (γ s)) ≤
      headwaySafeInput P p α (γ s) := min_le_right _ _
  rw [headwaySafeInput_apply] at hmin ⊢
  dsimp only [Function.comp_apply]
  linarith

/-- Closed-form time-headway safety filter
$k(x) = \min\{k_{\mathrm{d}}(x), k_{\mathrm{s}}(x)\}$. -/
noncomputable def headwaySafetyFilter (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ)
    (x : CCCState) : ℝ :=
  min (cccDesiredLaw P G aL x) (headwaySafeInput P p α x)

theorem headwaySafetyFilter_def (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ) :
    headwaySafetyFilter P G p aL α = fun x : CCCState ↦
      min (cccDesiredLaw P G aL x) (headwaySafeInput P p α x) := by rfl

@[simp, grind =]
theorem headwaySafetyFilter_apply (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ) (x : CCCState) :
    headwaySafetyFilter P G p aL α x =
      min (cccDesiredLaw P G aL x) (headwaySafeInput P p α x) := by rfl

/-- `scalarSafetyFilter` on `headwayBarrier P` simplifies to `headwaySafetyFilter`. -/
theorem scalarSafetyFilter_headwayBarrier_eq (P : CCCParams) (G : CCCGains) (p aL α : ℝ → ℝ)
    (x : CCCState) :
    scalarSafetyFilter (headwayBarrier P) (cccDrift p aL) cccInputVec α
        (cccDesiredLaw P G aL) x =
      headwaySafetyFilter P G p aL α x := by
  rw [scalarSafetyFilter_eq_min_of_neg (scalarLieDerivG_headwayBarrier_neg P x),
    scalarSafeInput_headwayBarrier_eq, headwaySafetyFilter_apply]

private lemma locallyLipschitz_add_real {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := by
  intro x
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf x
  obtain ⟨Kg, sg, hsg, hLg⟩ := hg x
  refine ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hfa := hLf.dist_le_mul a ha.1 b hb.1
  have hgb := hLg.dist_le_mul a ha.2 b hb.2
  rw [Real.dist_eq] at hfa hgb ⊢
  rw [show f a + g a - (f b + g b) = (f a - f b) + (g a - g b) by ring]
  have htri := abs_add_le (f a - f b) (g a - g b)
  push_cast
  linarith

private lemma locallyLipschitz_sub_real {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x - g x) := by
  intro x
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf x
  obtain ⟨Kg, sg, hsg, hLg⟩ := hg x
  refine ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hfa := hLf.dist_le_mul a ha.1 b hb.1
  have hgb := hLg.dist_le_mul a ha.2 b hb.2
  rw [Real.dist_eq] at hfa hgb ⊢
  rw [show f a - g a - (f b - g b) = (f a - f b) + -(g a - g b) by ring]
  have htri := abs_add_le (f a - f b) (-(g a - g b))
  rw [abs_neg] at htri
  push_cast
  linarith

private lemma locallyLipschitz_const_mul_real {E : Type*} [PseudoMetricSpace E]
    (c : ℝ) {f : E → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c * f x) := by
  intro x
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf x
  refine ⟨‖c‖₊ * Kf, sf, hsf,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hfa := hLf.dist_le_mul a ha b hb
  rw [Real.dist_eq] at hfa ⊢
  rw [show c * f a - c * f b = c * (f a - f b) by ring, abs_mul]
  have hmul := mul_le_mul_of_nonneg_left hfa (abs_nonneg c)
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  linarith

private lemma locallyLipschitz_min_real {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ min (f x) (g x)) := by
  intro x
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf x
  obtain ⟨Kg, sg, hsg, hLg⟩ := hg x
  refine ⟨max Kf Kg, sf ∩ sg, inter_mem hsf hsg,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hfa := hLf.dist_le_mul a ha.1 b hb.1
  have hgb := hLg.dist_le_mul a ha.2 b hb.2
  rw [Real.dist_eq] at hfa hgb ⊢
  have hle : |min (f a) (g a) - min (f b) (g b)| ≤ max |f a - f b| |g a - g b| := by
    rw [abs_le]
    have h1 := le_abs_self (f a - f b)
    have h2 := le_abs_self (g a - g b)
    have h3 := neg_abs_le (f a - f b)
    have h4 := neg_abs_le (g a - g b)
    have hm1 := le_max_left |f a - f b| |g a - g b|
    have hm2 := le_max_right |f a - f b| |g a - g b|
    constructor
    · suffices min (f b) (g b) - max |f a - f b| |g a - g b| ≤ min (f a) (g a) by linarith
      exact le_min (by linarith [min_le_left (f b) (g b)])
        (by linarith [min_le_right (f b) (g b)])
    · suffices min (f a) (g a) - max |f a - f b| |g a - g b| ≤ min (f b) (g b) by linarith
      exact le_min (by linarith [min_le_left (f a) (g a)])
        (by linarith [min_le_right (f a) (g a)])
  have hmax : max |f a - f b| |g a - g b| ≤ ((max Kf Kg : ℝ≥0) : ℝ) * dist a b := by
    rw [max_le_iff]
    refine ⟨hfa.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg),
      hgb.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
    · exact_mod_cast le_max_left Kf Kg
    · exact_mod_cast le_max_right Kf Kg
  exact hle.trans hmax

private lemma locallyLipschitz_stateDist : LocallyLipschitz stateDist := by
  have hfun : stateDist = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : CCCState →L[ℝ] ℝ) := by
    funext x; exact stateDist_apply x
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : CCCState →L[ℝ] ℝ).lipschitzWith.locallyLipschitz

private lemma locallyLipschitz_stateVel : LocallyLipschitz stateVel := by
  have hfun : stateVel = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : CCCState →L[ℝ] ℝ) := by
    funext x; exact stateVel_apply x
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : CCCState →L[ℝ] ℝ).lipschitzWith.locallyLipschitz

private lemma locallyLipschitz_stateLeadVel : LocallyLipschitz stateLeadVel := by
  have hfun : stateLeadVel = (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ) := by
    funext x; exact stateLeadVel_apply x
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ).lipschitzWith.locallyLipschitz

/-- Local Lipschitz continuity of the nominal CCC control law `cccDesiredLaw P G aL` whenever the
lead-vehicle acceleration profile `aL` is locally Lipschitz. -/
theorem locallyLipschitz_cccDesiredLaw (P : CCCParams) (G : CCCGains) {aL : ℝ → ℝ}
    (haL : LocallyLipschitz aL) :
    LocallyLipschitz (cccDesiredLaw P G aL) := by
  rw [cccDesiredLaw_def]
  have hV : LocallyLipschitz (fun x : CCCState ↦ rangePolicyV P (stateDist x)) :=
    (lipschitzWith_rangePolicyV P).locallyLipschitz.comp locallyLipschitz_stateDist
  have hW : LocallyLipschitz (fun x : CCCState ↦ speedPolicyW P (stateLeadVel x)) :=
    (lipschitzWith_speedPolicyW P).locallyLipschitz.comp locallyLipschitz_stateLeadVel
  have hA : LocallyLipschitz (fun x : CCCState ↦
      G.A * (rangePolicyV P (stateDist x) - stateVel x)) :=
    locallyLipschitz_const_mul_real G.A (locallyLipschitz_sub_real hV locallyLipschitz_stateVel)
  have hB : LocallyLipschitz (fun x : CCCState ↦
      G.B * (speedPolicyW P (stateLeadVel x) - stateVel x)) :=
    locallyLipschitz_const_mul_real G.B (locallyLipschitz_sub_real hW locallyLipschitz_stateVel)
  have hC : LocallyLipschitz (fun x : CCCState ↦ G.C * aL (stateLeadVel x)) :=
    locallyLipschitz_const_mul_real G.C (haL.comp locallyLipschitz_stateLeadVel)
  exact locallyLipschitz_add_real (locallyLipschitz_add_real hA hB) hC

/-- Local Lipschitz continuity of the time-headway safe input threshold
`headwaySafeInput P p α` when `p` and `α` are locally Lipschitz. -/
theorem locallyLipschitz_headwaySafeInput (P : CCCParams) {p α : ℝ → ℝ}
    (hp : LocallyLipschitz p) (hα : LocallyLipschitz α) :
    LocallyLipschitz (headwaySafeInput P p α) := by
  rw [headwaySafeInput_def]
  have hlin : LocallyLipschitz (fun x : CCCState ↦ P.th⁻¹ * (stateLeadVel x - stateVel x)) :=
    locallyLipschitz_const_mul_real P.th⁻¹
      (locallyLipschitz_sub_real locallyLipschitz_stateLeadVel locallyLipschitz_stateVel)
  have hpv : LocallyLipschitz (fun x : CCCState ↦ p (stateVel x)) :=
    hp.comp locallyLipschitz_stateVel
  have hbar : LocallyLipschitz (headwayBarrier P) := by
    have hfun : headwayBarrier P = fun x : CCCState ↦
        P.th⁻¹ * (stateDist x - P.dSf) - stateVel x := by
      funext x; rw [headwayBarrier_apply, div_eq_inv_mul]
    rw [hfun]
    exact locallyLipschitz_sub_real
      (locallyLipschitz_const_mul_real P.th⁻¹
        (locallyLipschitz_sub_real locallyLipschitz_stateDist
          (LipschitzWith.const P.dSf).locallyLipschitz))
      locallyLipschitz_stateVel
  have hαh : LocallyLipschitz (fun x : CCCState ↦ α (headwayBarrier P x)) := hα.comp hbar
  exact locallyLipschitz_add_real (locallyLipschitz_add_real hlin hpv) hαh

/-- Local Lipschitz continuity of the time-headway safety filter
`headwaySafetyFilter P G p aL α` when `p`, `aL`, and `α` are locally Lipschitz. -/
theorem locallyLipschitz_headwaySafetyFilter (P : CCCParams) (G : CCCGains) {p aL α : ℝ → ℝ}
    (hp : LocallyLipschitz p) (haL : LocallyLipschitz aL) (hα : LocallyLipschitz α) :
    LocallyLipschitz (headwaySafetyFilter P G p aL α) := by
  rw [headwaySafetyFilter_def]
  exact locallyLipschitz_min_real (locallyLipschitz_cccDesiredLaw P G haL)
    (locallyLipschitz_headwaySafeInput P hp hα)

/-- Global closed-loop safety of the time-headway safety filter `headwaySafetyFilter P G p aL α`
for arbitrary feedback gains `G` whenever `α` is extended class $\mathcal{K}_\infty$ and the
closed-loop vector field is locally Lipschitz. -/
theorem ccc_headwaySafetyFilter_isSafeClosedLoop (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {α : ℝ → ℝ} (hα : ODE.IsExtendedClassKInf α)
    (hklip : LocallyLipschitz (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilter P G p aL α))) :
    IsSafeClosedLoop (cccDrift p aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilter P G p aL α) (headwaySafeSet P) := by
  rw [headwaySafeSet_eq_safeSet]
  refine cbf_safety_theorem (isControlBarrierFunctionWith_headwayBarrier P p aL hα) hklip
    fun x _ ↦ ?_
  rw [← scalarSafetyFilter_headwayBarrier_eq]
  exact scalarSafetyFilter_satisfies_safety_condition fun hz ↦ by
    rw [scalarLieDerivG_headwayBarrier] at hz; norm_num at hz

end SafeTimeHeadway

/-! ## 3. Concrete Nominal Parameters and Time-Headway Witnesses -/

section TableIVerification

/-- Concrete nominal CCC parameters with exact reciprocal time headway `κ = T_h⁻¹ = T_c⁻¹ = 3/5`,
`D_st = 5`, `v_max = 15`, `D_sf = 1`, `T_h = T_c = 5/3`. -/
noncomputable def tableIExactParams : CCCParams where
  dSt := 5
  kappa := 3 / 5
  vMax := 15
  dSf := 1
  th := 5 / 3
  ttc := 5 / 3
  kappa_pos := by norm_num
  th_pos := by norm_num
  ttc_pos := by norm_num

@[simp, grind =] theorem tableIExactParams_dSt : tableIExactParams.dSt = 5 := by rfl
@[simp, grind =] theorem tableIExactParams_kappa : tableIExactParams.kappa = 3 / 5 := by rfl
@[simp, grind =] theorem tableIExactParams_vMax : tableIExactParams.vMax = 15 := by rfl
@[simp, grind =] theorem tableIExactParams_dSf : tableIExactParams.dSf = 1 := by rfl
@[simp, grind =] theorem tableIExactParams_th : tableIExactParams.th = 5 / 3 := by rfl
@[simp, grind =] theorem tableIExactParams_ttc : tableIExactParams.ttc = 5 / 3 := by rfl

/-- Concrete nominal upper speed bound `vBar = 15`. -/
def tableIVBar : ℝ := 15

theorem tableIVBar_def : tableIVBar = 15 := by rfl

@[simp, grind =] theorem tableIVBar_eq : tableIVBar = 15 := by rfl

/-- Concrete gain point P satisfies the matched-gain headway safety hypothesis
`D_sf ≤ D_st`, `κ ≤ T_h⁻¹`, and `B = T_h⁻¹` on `tableIExactParams`. -/
theorem tableIGainsP_satisfies_headway_bullet1 :
    tableIExactParams.dSf ≤ tableIExactParams.dSt ∧
      tableIExactParams.kappa ≤ tableIExactParams.th⁻¹ ∧
      tableIGainsP.B = tableIExactParams.th⁻¹ := by
  simp

/-- Concrete gain point P satisfies the speed-window headway gain bound on `tableIExactParams`
with `tableIVBar`. -/
theorem tableIGainsP_satisfies_headway_bound :
    |tableIExactParams.th⁻¹ - tableIGainsP.B| * tableIVBar /
        (tableIExactParams.kappa * (tableIExactParams.dSt - tableIExactParams.dSf)) ≤
      tableIGainsP.A := by
  simp; norm_num

/-- Non-vacuity witness for time-headway safety: on `tableIExactParams` with zero resistance,
gain point P renders `headwaySafeSet tableIExactParams` forward invariant on both
`nonnegVelDomain` and `speedWindow tableIVBar`. -/
theorem tableIGainsP_headway_safe (aL : ℝ → ℝ) :
    IsSafeClosedLoopOn (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
        (cccDesiredLaw tableIExactParams tableIGainsP aL) nonnegVelDomain
        (headwaySafeSet tableIExactParams) ∧
      IsSafeClosedLoopOn (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
        (cccDesiredLaw tableIExactParams tableIGainsP aL) (speedWindow tableIVBar)
        (headwaySafeSet tableIExactParams) := by
  refine ⟨ccc_headway_safe_of_gain_eq_inv_th tableIExactParams tableIGainsP (fun _ ↦ 0) aL
      (by simp; norm_num) (by simp) (by simp)
      (by simp) (by simp)
      (fun _ _ ↦ le_rfl),
    ccc_headway_safe_of_gain_bound tableIExactParams tableIGainsP (fun _ ↦ 0) aL
      (by simp; norm_num) (by simp; norm_num) (by simp)
      (by simp) (by simp)
      tableIGainsP_satisfies_headway_bound (fun _ _ ↦ le_rfl)⟩

/-- Concrete gain point Q violates the speed-window time-headway gain bound on both
`tableIExactParams` and `tableIParams`. -/
theorem tableIGainsQ_violates_headway_bound :
    tableIGainsQ.A <
        |tableIExactParams.th⁻¹ - tableIGainsQ.B| * tableIVBar /
          (tableIExactParams.kappa * (tableIExactParams.dSt - tableIExactParams.dSf)) ∧
      tableIGainsQ.A <
        |tableIParams.th⁻¹ - tableIGainsQ.B| * tableIVBar /
          (tableIParams.kappa * (tableIParams.dSt - tableIParams.dSf)) := by
  simp; norm_num

/-- Explicit boundary Nagumo violation at gain point Q: at `(26, 15, 0)` on
`safeBoundary (headwayBarrier tableIExactParams) ∩ speedWindow tableIVBar`, the nominal CCC law
has strictly negative time-headway barrier derivative. -/
theorem exists_tableIGainsQ_headway_boundary_violation (aL : ℝ → ℝ) :
    ∃ x ∈ safeBoundary (headwayBarrier tableIExactParams) ∩ speedWindow tableIVBar,
      barrierDeriv (headwayBarrier tableIExactParams) (cccDrift (fun _ ↦ 0) aL)
        (scalarInputMap cccInputVec) x
        (cccDesiredLaw tableIExactParams tableIGainsQ aL x) < 0 := by
  refine ⟨mkCCCState 26 15 0, ⟨?_, ?_⟩, ?_⟩
  · simp [mem_safeBoundary_iff]; norm_num
  · simp [mem_speedWindow_iff]
  · rw [barrierDeriv_headwayBarrier, cccDesiredLaw_apply]
    simp
    norm_num

/-- Global closed-loop safety of the time-headway safety filter applied to the nominal unsafe
gain point Q with zero resistance and identity class-$\mathcal{K}_\infty$ function, for any
locally Lipschitz lead-vehicle acceleration profile `aL`. -/
theorem tableIGainsQ_headwaySafetyFilter_safe (aL : ℝ → ℝ) (haL : LocallyLipschitz aL) :
    IsSafeClosedLoop (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id)
      (headwaySafeSet tableIExactParams) := by
  refine ccc_headwaySafetyFilter_isSafeClosedLoop tableIExactParams tableIGainsQ (fun _ ↦ 0) aL
    ODE.isExtendedClassKInf_id ?_
  have hcl : closedLoopField (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id) =
      fun x : CCCState ↦ cccDrift (fun _ ↦ 0) aL x +
        headwaySafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id x •
          cccInputVec x := by
    funext x
    exact closedLoopField_scalarInputMap _ _ _ x
  rw [hcl]
  have hp0 : LocallyLipschitz (fun _ : ℝ ↦ (0 : ℝ)) := (LipschitzWith.const 0).locallyLipschitz
  exact locallyLipschitz_cccClosedLoop hp0 haL
    (locallyLipschitz_headwaySafetyFilter tableIExactParams tableIGainsQ hp0 haL
      LipschitzWith.id.locallyLipschitz)

/-- Non-vacuity witness for time-headway safety under an arbitrary exogenous time-varying
lead-vehicle acceleration profile `aL : ℝ → ℝ` (`aL(t)`). -/
theorem tableIGainsP_headway_safe_time (aL : ℝ → ℝ) :
    IsSafeTimeClosedLoopOn (cccDriftTime (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
        (cccDesiredLawTime tableIExactParams tableIGainsP aL) nonnegVelDomain
        (headwaySafeSet tableIExactParams) ∧
      IsSafeTimeClosedLoopOn (cccDriftTime (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
        (cccDesiredLawTime tableIExactParams tableIGainsP aL) (speedWindow tableIVBar)
        (headwaySafeSet tableIExactParams) := by
  refine ⟨ccc_headway_safe_of_gain_eq_inv_th_time tableIExactParams tableIGainsP (fun _ ↦ 0) aL
      (by simp; norm_num) (by simp) (by simp)
      (by simp) (by simp)
      (fun _ _ ↦ le_rfl),
    ccc_headway_safe_of_gain_bound_time tableIExactParams tableIGainsP (fun _ ↦ 0) aL
      (by simp; norm_num) (by simp; norm_num) (by simp)
      (by simp) (by simp)
      tableIGainsP_satisfies_headway_bound (fun _ _ ↦ le_rfl)⟩

/-- Global time-varying safety of the time-headway safety filter applied to unsafe gain point Q
for any exogenous lead-vehicle acceleration profile `aL : ℝ → ℝ` (`aL(t)`). -/
theorem tableIGainsQ_headwaySafetyFilter_safe_time (aL : ℝ → ℝ) :
    IsSafeTimeClosedLoop (cccDriftTime (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (headwaySafetyFilterTime tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id)
      (headwaySafeSet tableIExactParams) :=
  ccc_headwaySafetyFilter_time_isSafeClosedLoop tableIExactParams tableIGainsQ (fun _ ↦ 0) aL
    ODE.isExtendedClassKInf_id

end TableIVerification

end Papers.arxiv_2309_00074
