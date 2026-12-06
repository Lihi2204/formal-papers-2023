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

public import Papers.arxiv_2309_00074.ExtendedCBF
public import Papers.arxiv_2309_00074.SafeHeadway

import PaperLib.Analysis.ODE.PiecewiseSmooth

/-!
# Section IV-B & Appendix: Safe Distance and Time to Conflict for Connected Cruise Control

Formalization of Section IV-B, the corresponding Appendix derivations, and the concrete Table I /
Fig. 5(b) witnesses of Molnar, Orosz, and Ames, *"On the Safety of Connected Cruise Control:
Analysis and Synthesis with Control Barrier Functions"* (`arXiv:2309.00074v1`), proved under
standard Lean axioms:

1. **Lead-vehicle braking bounds and non-reversing invariance**:
   - square-root class-$\mathcal{K}$ braking envelope `isClassK_sqrt_mul`,
   - forward nonnegativity of lead velocity under locally Lipschitz lead acceleration bounded
     below by a class-$\mathcal{K}$ function (`leadVel_nonneg_of_braking_bound`), and under
     nonnegativity on negative speeds (`leadVel_nonneg_of_nonneg_on_neg`).
2. **Section IV-B — Distance barrier, Observation, Proposition 1, and TTC safety filter**:
   - Fréchet derivative and Lie derivatives of $h_{\mathrm{D}}$ (`fderiv_distBarrier_apply`,
     `scalarLieDerivG_distBarrier`, `lieDerivG_distBarrier`, `lieDerivF_distBarrier`),
   - Observation realizing $h_{\mathrm{TTC}}$ as an extended CBF of $h_{\mathrm{D}}$ with
     $\alpha(r) = r / T_{\mathrm{c}}$ (`ttcBarrier_eq_lieDerivF_distBarrier_add`,
     `ttcBarrier_eq_extendedBarrier_distBarrier`, `isExtendedClassKInf_div_ttc`,
     `ttcSafeSet_eq_extendedSafeSet_distBarrier`,
     `ttcSafeBoundary_eq_extendedSafeBoundary_distBarrier`),
   - Fréchet derivative, Lie derivatives, CBF validity, and corner transversality of
     $h_{\mathrm{TTC}}$ (`fderiv_ttcBarrier_apply`, `scalarLieDerivG_ttcBarrier`,
     `lieDerivF_ttcBarrier`, `barrierDeriv_ttcBarrier`,
     `isControlBarrierFunctionWith_ttcBarrier`, `isControlBarrierFunction_ttcBarrier`,
     `hasCornerInwardDirection_distBarrier_ttcBarrier`),
   - Proposition 1 (`ccc_dist_ttc_safe_of_extended_nagumo`, `ccc_dist_ttc_safe_of_extended_cbf`),
   - safe input threshold (`ttcSafeInput`, `ttcSafeInputTime`), extended Nagumo equivalence
     (`ttc_cbf_condition_iff`, `ttc_nagumo_extended_condition_iff`), closed-form TTC safety filter
     (`ttcSafetyFilter`, `ttcSafetyFilterTime`), local Lipschitz regularity
     (`locallyLipschitz_ttcSafeInput`, `locallyLipschitz_ttcSafetyFilter`), and global closed-loop
     safety (`ccc_ttcSafetyFilter_isSafeClosedLoop`, `ccc_ttcSafetyFilter_time_isSafeClosedLoop`).
3. **Theorem 4 and Appendix derivations**:
   - Appendix inequalities (`barrierDeriv_ttcBarrier_add_mul_ge`,
     `barrierDeriv_ttcBarrier_add_mul_speedWindow_ge`),
   - equivalence of the universal condition on $[0, \bar{v}]$ with the attained infimum
     (`ttc_safety_cond_iff_sInf`),
   - Theorem 4 (`ttc_nagumo_of_safety_condition`, `ccc_ttc_safety_theorem`,
     `ccc_ttc_safety_theorem_of_sInf`, `ccc_ttc_safety_theorem_time`,
     `ccc_ttc_safety_theorem_of_sInf_time`) and the $C = 1$ specialization
     (`ttc_safety_condition_of_C_eq_one`).
4. **Concrete Table I and Fig. 5(b) witnesses**:
   - gain tuples `tableIGainsPC1` ($C = 1$) and `tableIGainsHalfC` ($C = 0.5$),
   - Theorem 4 witnesses `tableI_ttc_safe_witness`, `tableI_ttc_safe_witness_halfC`,
     `tableI_ttc_safe_witness_time`, `tableI_ttc_safe_witness_halfC_time`, and the explicit
     time-varying constant-jerk lead braking profile (`constantJerkAccel`, `constantJerkLeadVel`,
     `constantJerkAccel_braking_bound`),
   - closed-loop safety of the TTC safety filter on unsafe Point Q
     (`tableIGainsQ_ttcSafetyFilter_safe`, `tableIGainsQ_ttcSafetyFilter_safe_time`).

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section IV-B, Appendix,
  Table I, Fig. 5(b), `arXiv:2309.00074v1`):
  - Eq. (31) (`2023_cdc.tex:644–653`): `fderiv_distBarrier_apply`, `fderiv_distBarrier_ne_zero`,
    `scalarLieDerivG_distBarrier`, `lieDerivG_distBarrier`, `lieDerivF_distBarrier`.
  - Observation & Eq. (32) (`2023_cdc.tex:667–674`):
    `ttcBarrier_eq_lieDerivF_distBarrier_add`, `ttcBarrier_eq_extendedBarrier_distBarrier`,
    `isExtendedClassKInf_div_ttc`, `ttcSafeSet_eq_extendedSafeSet_distBarrier`,
    `ttcSafeBoundary_eq_extendedSafeBoundary_distBarrier`.
  - Eq. (33) (`2023_cdc.tex:677–686`): `fderiv_ttcBarrier_apply`, `fderiv_ttcBarrier_ne_zero`,
    `scalarLieDerivG_ttcBarrier`, `scalarLieDerivG_ttcBarrier_neg`, `lieDerivF_ttcBarrier`,
    `barrierDeriv_ttcBarrier`, `isControlBarrierFunctionWith_ttcBarrier`,
    `isControlBarrierFunction_ttcBarrier`, `hasCornerInwardDirection_distBarrier_ttcBarrier`.
  - Proposition 1 (`2023_cdc.tex:696–702`): `ccc_dist_ttc_safe_of_extended_nagumo`,
    `ccc_dist_ttc_safe_of_extended_cbf`.
  - Eqs. (34)–(35): `ttcSafeInput`, `ttcSafeInputTime`,
    `extendedScalarSafeInput_distBarrier_eq`, `scalarSafeInput_ttcBarrier_eq`,
    `ttc_cbf_condition_iff`, `ttc_nagumo_extended_condition_iff`, `ttcSafetyFilter`,
    `ttcSafetyFilterTime`, `scalarSafetyFilter_ttcBarrier_eq`, `locallyLipschitz_ttcSafeInput`,
    `locallyLipschitz_ttcSafetyFilter`, `ccc_ttcSafetyFilter_isSafeClosedLoop`,
    `ccc_ttcSafetyFilter_time_isSafeClosedLoop`,
    `tableIGainsQ_ttcSafetyFilter_safe`, `tableIGainsQ_ttcSafetyFilter_safe_time`.
  - Theorem 4 (Eq. (36)) & Appendix Eqs. (41)–(43): `isClassK_sqrt_mul`,
    `leadVel_nonneg_of_braking_bound`, `leadVel_nonneg_of_nonneg_on_neg`,
    `leadVel_nonneg_of_nonneg_on_neg_time`, `leadVel_nonneg_of_braking_bound_time`,
    `barrierDeriv_ttcBarrier_add_mul_ge`, `barrierDeriv_ttcBarrier_add_mul_speedWindow_ge`,
    `ttc_safety_cond_iff_sInf`, `ttc_nagumo_of_safety_condition`, `ccc_ttc_safety_theorem`,
    `ccc_ttc_safety_theorem_of_sInf`, `ccc_ttc_safety_theorem_time`,
    `ccc_ttc_safety_theorem_of_sInf_time`, `ttc_safety_condition_of_C_eq_one`.
  - Table I & Fig. 5(b): `tableIGainsPC1`, `tableIGainsHalfC`, `tableI_ttc_safe_witness`,
    `tableI_ttc_safe_witness_halfC`, `tableI_ttc_safe_witness_time`,
    `tableI_ttc_safe_witness_halfC_time`, `constantJerkAccel`, `constantJerkLeadVel`,
    `constantJerkAccel_braking_bound`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_00074

/-! ## 1. Lead-Vehicle Braking Bounds and Non-Reversing Invariance -/

section LeadBrakingInvariance

/-- For any positive constant `c`, the square-root braking envelope `r ↦ √(c * r)` belongs to
canonical class $\mathcal{K}$. -/
theorem isClassK_sqrt_mul {c : ℝ} (hc : 0 < c) :
    ODE.IsClassK (fun r : ℝ ↦ Real.sqrt (c * r)) := by
  rw [ODE.isClassK_iff]
  refine ⟨(Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn,
    by simp, fun a ha b hb hab ↦ ?_⟩
  exact Real.sqrt_lt_sqrt (mul_nonneg hc.le ha) (mul_lt_mul_of_pos_left hab hc)

private lemma continuous_stateLeadVel : Continuous stateLeadVel := by
  rw [stateLeadVel_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ).continuous

private lemma hasDerivWithinAt_stateLeadVel_comp
    {p aL : ℝ → ℝ} {k : CCCState → ℝ} {Ω : Set CCCState} {x₀ : CCCState} {x : ℝ → CCCState}
    (hsol : ODE.IsGlobalForwardODESol
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k) Ω x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ stateLeadVel (x s)) (aL (stateLeadVel (x t))) (Ici t) t := by
  have hd := (hasFDerivAt_stateLeadVel (x t)).comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_Ici ht)
  have hval : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ)
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k (x t)) =
      aL (stateLeadVel (x t)) := by
    rw [PiLp.proj_apply, ← stateLeadVel_apply, closedLoopField_scalarInputMap,
      stateLeadVel_add, stateLeadVel_smul, stateLeadVel_cccDrift, stateLeadVel_cccInputVec,
      mul_zero, add_zero]
  rwa [hval] at hd

/-- Lead-vehicle non-reversing invariance under a class-$\mathcal{K}$ braking bound: if `γ` is
class $\mathcal{K}$, `aL` is locally Lipschitz, and `aL vL ≥ -γ vL` for all `vL ≥ 0`, then any
forward closed-loop trajectory starting with `0 ≤ stateLeadVel x₀` maintains
`0 ≤ stateLeadVel (x t)` for all `t ≥ 0`. -/
theorem leadVel_nonneg_of_braking_bound
    {p aL γ : ℝ → ℝ} {k : CCCState → ℝ} {Ω : Set CCCState} {x₀ : CCCState} {x : ℝ → CCCState}
    (hγ : ODE.IsClassK γ)
    (haL : LocallyLipschitz aL)
    (hbrake : ∀ vL ≥ (0 : ℝ), -γ vL ≤ aL vL)
    (hsol : ODE.IsGlobalForwardODESol
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k) Ω x₀ x)
    (hvL0 : 0 ≤ stateLeadVel x₀) :
    ∀ t ≥ (0 : ℝ), 0 ≤ stateLeadVel (x t) := by
  let vL : ℝ → ℝ := fun s ↦ stateLeadVel (x s)
  have hcont : ContinuousOn vL (Ici 0) :=
    continuous_stateLeadVel.comp_continuousOn hsol.continuousOn
  have h0 : 0 ≤ vL 0 := by
    dsimp only [vL]
    rwa [hsol.apply_zero]
  have haL0 : 0 ≤ aL 0 := by
    have hγ0 : γ 0 = 0 := (ODE.isClassK_iff.mp hγ).2.1
    have hb0 := hbrake 0 le_rfl
    rwa [hγ0, neg_zero] at hb0
  obtain ⟨L, s, hs, hLip⟩ := haL 0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hs
  intro T hT
  by_contra hlt
  push Not at hlt
  change vL T < 0 at hlt
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun hEq ↦ by
    subst hEq
    exact not_lt_of_ge h0 hlt
  let S : Set ℝ := Icc 0 T ∩ vL ⁻¹' Ici 0
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun hEq ↦
    not_lt_of_ge ht₀_mem.2 (hEq ▸ hlt)
  have hvL_neg_after : ∀ t ∈ Ioc t₀ T, vL t < 0 := by
    intro t ht
    by_contra hnn
    push Not at hnn
    have ht_mem : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hnn⟩
    exact not_le_of_gt ht.1 (le_csSup hS_bdd ht_mem)
  have ht₀_cont_right : ContinuousWithinAt vL (Ici t₀) t₀ :=
    (hcont t₀ ht₀_mem.1.1).mono (Ici_subset_Ici.mpr ht₀_mem.1.1)
  have hvL_t₀_eq : vL t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    have hlim : Tendsto vL (𝓝[>] t₀) (𝓝 (vL t₀)) :=
      ht₀_cont_right.tendsto.mono_left (nhdsWithin_mono t₀ Ioi_subset_Ici_self)
    have hev : ∀ᶠ t in 𝓝[>] t₀, vL t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt_T] with t ht
      exact (hvL_neg_after t ⟨ht.1, ht.2.le⟩).le
    exact le_of_tendsto hlim hev
  have hmem_nhds : vL ⁻¹' Metric.ball 0 δ ∈ 𝓝[Ici t₀] t₀ :=
    ht₀_cont_right (by rw [hvL_t₀_eq]; exact Metric.ball_mem_nhds 0 hδ_pos)
  rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := hmem_nhds
  let t₁ : ℝ := min T (t₀ + ε / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_T (by linarith)
  have ht₁_le_T : t₁ ≤ T := min_le_left _ _
  have hvL_ball : ∀ t ∈ Icc t₀ t₁, vL t ∈ Metric.ball 0 δ := by
    intro t ht
    have hdist : dist t t₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hle : t ≤ t₀ + ε / 2 := ht.2.trans (min_le_right _ _)
      linarith
    exact hε_sub ⟨hdist, ht.1⟩
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * (t - t₀)) * vL t
  let ψ' : ℝ → ℝ := fun t ↦
    Real.exp (-(L : ℝ) * (t - t₀)) * (-(L : ℝ) * 1) * vL t +
      Real.exp (-(L : ℝ) * (t - t₀)) * aL (vL t)
  have hψ_cont : ContinuousOn ψ (Icc t₀ t₁) :=
    ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
      (hcont.mono (fun t ht ↦ ht₀_mem.1.1.trans ht.1))
  have hψ_t₀ : 0 ≤ ψ t₀ := by
    dsimp only [ψ]
    rw [hvL_t₀_eq, mul_zero]
  have hψ_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt ψ (ψ' t) (Ici t) t := by
    intro t ht
    have hlin : HasDerivAt (fun r : ℝ ↦ -(L : ℝ) * (r - t₀)) (-(L : ℝ) * 1) t :=
      ((hasDerivAt_id t).sub_const t₀).const_mul (-(L : ℝ))
    exact (hlin.exp.hasDerivWithinAt).mul
      (hasDerivWithinAt_stateLeadVel_comp hsol (ht₀_mem.1.1.trans ht.1))
  have hψ_sign : ∀ t ∈ Ico t₀ t₁, ψ t < 0 → 0 ≤ ψ' t := by
    intro t ht hneg
    have hexp : 0 < Real.exp (-(L : ℝ) * (t - t₀)) := Real.exp_pos _
    have hvL_neg : vL t < 0 := by
      by_contra hnn
      push Not at hnn
      exact not_le_of_gt hneg (mul_nonneg hexp.le hnn)
    have hvt_s : vL t ∈ s := hball (hvL_ball t ⟨ht.1, ht.2.le⟩)
    have h0_s : (0 : ℝ) ∈ s := hball (Metric.mem_ball_self hδ_pos)
    have hdl := hLip.dist_le_mul (vL t) hvt_s 0 h0_s
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_neg hvL_neg] at hdl
    have hle_aL : (L : ℝ) * vL t ≤ aL (vL t) := by
      have habs : aL 0 - aL (vL t) ≤ |aL (vL t) - aL 0| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hprod : 0 ≤ Real.exp (-(L : ℝ) * (t - t₀)) * (aL (vL t) - (L : ℝ) * vL t) :=
      mul_nonneg hexp.le (by linarith)
    dsimp only [ψ']
    linarith
  have hψ_t₁ : 0 ≤ ψ t₁ :=
    ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hψ_cont hψ_t₀ hψ_deriv hψ_sign t₁
      ⟨ht₀_lt_t₁.le, le_rfl⟩
  have hvL_t₁_nn : 0 ≤ vL t₁ := nonneg_of_mul_nonneg_right hψ_t₁ (Real.exp_pos _)
  exact not_lt_of_ge hvL_t₁_nn (hvL_neg_after t₁ ⟨ht₀_lt_t₁, ht₁_le_T⟩)

/-- Lead-vehicle non-reversing invariance when the lead acceleration is nonnegative on negative
speeds (covering non-Lipschitz braking profiles vanishing on `vL ≤ 0`). -/
theorem leadVel_nonneg_of_nonneg_on_neg
    {p aL : ℝ → ℝ} {k : CCCState → ℝ} {Ω : Set CCCState} {x₀ : CCCState} {x : ℝ → CCCState}
    (hnonneg : ∀ vL < (0 : ℝ), 0 ≤ aL vL)
    (hsol : ODE.IsGlobalForwardODESol
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k) Ω x₀ x)
    (hvL0 : 0 ≤ stateLeadVel x₀) :
    ∀ t ≥ (0 : ℝ), 0 ≤ stateLeadVel (x t) := by
  have hcont : ContinuousOn (fun s ↦ stateLeadVel (x s)) (Ici 0) :=
    continuous_stateLeadVel.comp_continuousOn hsol.continuousOn
  have h0 : 0 ≤ stateLeadVel (x 0) := by rwa [hsol.apply_zero]
  exact nonneg_of_hasDerivWithinAt_ge_neg_mul (c := 0) hcont h0
    (fun t ht ↦ hasDerivWithinAt_stateLeadVel_comp hsol ht)
    (fun t _ hneg ↦ by simp only [neg_zero, zero_mul]; exact hnonneg _ hneg)

private lemma hasDerivWithinAt_stateLeadVel_comp_time
    {p aL : ℝ → ℝ} {k : ℝ → CCCState → ℝ} {x₀ : CCCState} {x : ℝ → CCCState}
    (hsol : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z + scalarInputMap cccInputVec z (k t z)) x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ stateLeadVel (x s)) (aL t) (Ici t) t := by
  have hd := (hasFDerivAt_stateLeadVel (x t)).comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_Ici ht)
  have hval : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ)
      (cccDriftTime p aL t (x t) + scalarInputMap cccInputVec (x t) (k t (x t))) = aL t := by
    rw [PiLp.proj_apply, ← stateLeadVel_apply, stateLeadVel_add,
      stateLeadVel_cccDriftTime, scalarInputMap_apply, stateLeadVel_smul,
      stateLeadVel_cccInputVec, mul_zero, add_zero]
  rwa [hval] at hd

/-- Lead-vehicle non-reversing invariance for exogenous time-varying acceleration `aL : ℝ → ℝ`
(`aL(t)`) when `aL t ≥ 0` whenever `stateLeadVel (x t) < 0`. -/
theorem leadVel_nonneg_of_nonneg_on_neg_time
    {p aL : ℝ → ℝ} {k : ℝ → CCCState → ℝ} {x₀ : CCCState} {x : ℝ → CCCState}
    (hnonneg : ∀ t ∈ Ici (0 : ℝ), stateLeadVel (x t) < 0 → 0 ≤ aL t)
    (hsol : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z + scalarInputMap cccInputVec z (k t z)) x₀ x)
    (hvL0 : 0 ≤ stateLeadVel x₀) :
    ∀ t ≥ (0 : ℝ), 0 ≤ stateLeadVel (x t) := by
  have hcont : ContinuousOn (fun s ↦ stateLeadVel (x s)) (Ici 0) :=
    continuous_stateLeadVel.comp_continuousOn hsol.continuousOn
  have h0 : 0 ≤ stateLeadVel (x 0) := by rwa [hsol.apply_zero]
  exact nonneg_of_hasDerivWithinAt_ge_neg_mul (c := 0) hcont h0
    (fun t ht ↦ hasDerivWithinAt_stateLeadVel_comp_time hsol ht)
    (fun t ht hneg ↦ by simp only [neg_zero, zero_mul]; exact hnonneg t ht hneg)

/-- Lead-vehicle non-reversing invariance for exogenous time-varying acceleration `aL : ℝ → ℝ`
(`aL(t)`) under a class-$\mathcal{K}$ braking bound `-γ (max 0 (vL t)) ≤ aL t` along `x`. -/
theorem leadVel_nonneg_of_braking_bound_time
    {p aL γ : ℝ → ℝ} {k : ℝ → CCCState → ℝ} {x₀ : CCCState} {x : ℝ → CCCState}
    (hγ : ODE.IsClassK γ)
    (hbrake : ∀ t ∈ Ici (0 : ℝ), -γ (max 0 (stateLeadVel (x t))) ≤ aL t)
    (hsol : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z + scalarInputMap cccInputVec z (k t z)) x₀ x)
    (hvL0 : 0 ≤ stateLeadVel x₀) :
    ∀ t ≥ (0 : ℝ), 0 ≤ stateLeadVel (x t) := by
  refine leadVel_nonneg_of_nonneg_on_neg_time (fun t ht hneg ↦ ?_) hsol hvL0
  have hb := hbrake t ht
  rwa [max_eq_left hneg.le, hγ.map_zero, neg_zero] at hb

end LeadBrakingInvariance

/-! ## 2. Distance Barrier, Extended CBF, Proposition 1, and TTC Safety Filter -/

section SafeDistanceAndTTC

/-- Fréchet derivative of `distBarrier P` evaluated on a tangent vector `v`. -/
@[simp, grind =]
theorem fderiv_distBarrier_apply (P : CCCParams) (x v : CCCState) :
    fderiv ℝ (distBarrier P) x v = stateDist v := by
  rw [(hasFDerivAt_distBarrier P x).fderiv]
  simp only [PiLp.proj_apply, stateDist_apply]

/-- Nonvanishing gradient of `distBarrier P` everywhere on `CCCState`. -/
theorem fderiv_distBarrier_ne_zero (P : CCCParams) (x : CCCState) :
    fderiv ℝ (distBarrier P) x ≠ 0 := by
  intro hz
  have h1 := DFunLike.congr_fun hz (mkCCCState 1 0 0)
  rw [fderiv_distBarrier_apply P, zero_apply, stateDist_mk] at h1
  norm_num at h1

/-- Scalar control Lie derivative $L_g h_{\mathrm{D}}(x) = 0$. -/
@[grind =]
theorem scalarLieDerivG_distBarrier (P : CCCParams) (x : CCCState) :
    scalarLieDerivG (distBarrier P) cccInputVec x = 0 := by
  rw [scalarLieDerivG_apply, fderiv_distBarrier_apply P, stateDist_cccInputVec]

/-- Control Lie derivative $L_g h_{\mathrm{D}}(x) = 0$. -/
@[simp, grind =]
theorem lieDerivG_distBarrier (P : CCCParams) (x : CCCState) :
    lieDerivG (distBarrier P) (scalarInputMap cccInputVec) x = 0 :=
  (lieDerivG_scalarInputMap_eq_zero_iff (distBarrier P) cccInputVec x).mpr
    (scalarLieDerivG_distBarrier P x)

/-- Drift Lie derivative $L_f h_{\mathrm{D}}(x) = v_{\mathrm{L}} - v$. -/
@[grind =]
theorem lieDerivF_distBarrier (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) :
    lieDerivF (distBarrier P) (cccDrift p aL) x = stateLeadVel x - stateVel x := by
  rw [lieDerivF_apply, fderiv_distBarrier_apply P, stateDist_cccDrift]

/-- Identity $h_{\mathrm{TTC}}(x) = L_f h_{\mathrm{D}}(x) + h_{\mathrm{D}}(x) / T_{\mathrm{c}}$.
-/
theorem ttcBarrier_eq_lieDerivF_distBarrier_add (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) :
    ttcBarrier P x = lieDerivF (distBarrier P) (cccDrift p aL) x + distBarrier P x / P.ttc := by
  rw [ttcBarrier_apply, lieDerivF_distBarrier, distBarrier_apply]
  ring

/-- `ttcBarrier P` coincides with the extended barrier of `distBarrier P` with linear
class-$\mathcal{K}_\infty^{\mathrm{e}}$ function $r \mapsto r / T_{\mathrm{c}}$. -/
theorem ttcBarrier_eq_extendedBarrier_distBarrier (P : CCCParams) (p aL : ℝ → ℝ) :
    ttcBarrier P = extendedBarrier (distBarrier P) (cccDrift p aL) (fun r ↦ r / P.ttc) := by
  ext x
  rw [extendedBarrier_apply, ttcBarrier_eq_lieDerivF_distBarrier_add, add_comm]

/-- The linear map $r \mapsto r / T_{\mathrm{c}}$ belongs to canonical `ODE.IsExtendedClassKInf`.
-/
theorem isExtendedClassKInf_div_ttc (P : CCCParams) :
    ODE.IsExtendedClassKInf (fun r : ℝ ↦ r / P.ttc) := by
  have heq : (fun r : ℝ ↦ r / P.ttc) = fun r : ℝ ↦ P.ttc⁻¹ * r := by ext r; ring
  rw [heq]
  exact ODE.isExtendedClassKInf_mul_left (inv_pos.mpr P.ttc_pos)

/-- Identification of `ttcSafeSet P` with the extended safe set of `distBarrier P`. -/
theorem ttcSafeSet_eq_extendedSafeSet_distBarrier (P : CCCParams) (p aL : ℝ → ℝ) :
    ttcSafeSet P = extendedSafeSet (distBarrier P) (cccDrift p aL) (fun r ↦ r / P.ttc) := by
  rw [ttcSafeSet_eq_safeSet, extendedSafeSet_def, ← ttcBarrier_eq_extendedBarrier_distBarrier]

/-- Identification of `safeBoundary (ttcBarrier P)` with the extended safe boundary of
`distBarrier P`. -/
theorem ttcSafeBoundary_eq_extendedSafeBoundary_distBarrier (P : CCCParams) (p aL : ℝ → ℝ) :
    safeBoundary (ttcBarrier P) =
      extendedSafeBoundary (distBarrier P) (cccDrift p aL) (fun r ↦ r / P.ttc) := by
  rw [extendedSafeBoundary_def, ← ttcBarrier_eq_extendedBarrier_distBarrier]

/-- Fréchet derivative of `ttcBarrier P` evaluated on a tangent vector `v`. -/
@[simp, grind =]
theorem fderiv_ttcBarrier_apply (P : CCCParams) (x v : CCCState) :
    fderiv ℝ (ttcBarrier P) x v = P.ttc⁻¹ * stateDist v - stateVel v + stateLeadVel v := by
  rw [(hasFDerivAt_ttcBarrier P x).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, stateDist_apply,
    stateVel_apply, stateLeadVel_apply]
  ring

/-- Nonvanishing gradient of `ttcBarrier P` everywhere on `CCCState`. -/
theorem fderiv_ttcBarrier_ne_zero (P : CCCParams) (x : CCCState) :
    fderiv ℝ (ttcBarrier P) x ≠ 0 := by
  intro hz
  have h1 := DFunLike.congr_fun hz (mkCCCState 0 1 0)
  rw [fderiv_ttcBarrier_apply, zero_apply, stateDist_mk, stateVel_mk, stateLeadVel_mk] at h1
  norm_num at h1

/-- Scalar control Lie derivative $L_g h_{\mathrm{TTC}}(x) = -1$. -/
@[grind =]
theorem scalarLieDerivG_ttcBarrier (P : CCCParams) (x : CCCState) :
    scalarLieDerivG (ttcBarrier P) cccInputVec x = -1 := by
  rw [scalarLieDerivG_apply, fderiv_ttcBarrier_apply, stateDist_cccInputVec,
    stateVel_cccInputVec, stateLeadVel_cccInputVec]
  ring

/-- Strict negativity of the scalar control Lie derivative of `ttcBarrier P`. -/
theorem scalarLieDerivG_ttcBarrier_neg (P : CCCParams) (x : CCCState) :
    scalarLieDerivG (ttcBarrier P) cccInputVec x < 0 := by
  rw [scalarLieDerivG_ttcBarrier]; norm_num

/-- Drift Lie derivative
$L_f h_{\mathrm{TTC}}(x) = T_{\mathrm{c}}^{-1}(v_{\mathrm{L}} - v) + a_{\mathrm{L}} + p(v)$. -/
@[grind =]
theorem lieDerivF_ttcBarrier (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) :
    lieDerivF (ttcBarrier P) (cccDrift p aL) x =
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + aL (stateLeadVel x) + p (stateVel x) := by
  rw [lieDerivF_apply, fderiv_ttcBarrier_apply, stateDist_cccDrift, stateVel_cccDrift,
    stateLeadVel_cccDrift]
  ring

/-- Time derivative
$\dot{h}_{\mathrm{TTC}}(x, u) = T_{\mathrm{c}}^{-1}(v_{\mathrm{L}} - v) + a_{\mathrm{L}} +
p(v) - u$. -/
@[grind =]
theorem barrierDeriv_ttcBarrier (P : CCCParams) (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x u =
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + aL (stateLeadVel x) + p (stateVel x) - u := by
  rw [barrierDeriv_apply, lieDerivF_ttcBarrier, lieDerivG_scalarInputMap,
    scalarLieDerivG_ttcBarrier]
  ring

/-- `ttcBarrier P` is a Control Barrier Function for any canonical extended
class-$\mathcal{K}_\infty$ function `αe`. -/
theorem isControlBarrierFunctionWith_ttcBarrier (P : CCCParams) (p aL : ℝ → ℝ) {αe : ℝ → ℝ}
    (hαe : ODE.IsExtendedClassKInf αe) :
    IsControlBarrierFunctionWith (cccDrift p aL) (scalarInputMap cccInputVec)
      (ttcBarrier P) αe := by
  rw [isControlBarrierFunctionWith_iff]
  refine ⟨differentiable_ttcBarrier P, hαe, fun x _ ↦ ?_⟩
  rw [cbf_condition_iff_lieDerivG_zero]
  intro hz
  have h1 : scalarLieDerivG (ttcBarrier P) cccInputVec x = 0 :=
    (lieDerivG_scalarInputMap_eq_zero_iff (ttcBarrier P) cccInputVec x).mp hz
  rw [scalarLieDerivG_ttcBarrier] at h1
  norm_num at h1

/-- `ttcBarrier P` is a Control Barrier Function for the CCC car-following dynamics. -/
theorem isControlBarrierFunction_ttcBarrier (P : CCCParams) (p aL : ℝ → ℝ) :
    IsControlBarrierFunction (cccDrift p aL) (scalarInputMap cccInputVec) (ttcBarrier P) := by
  rw [isControlBarrierFunction_iff]
  exact ⟨id, isControlBarrierFunctionWith_ttcBarrier P p aL ODE.isExtendedClassKInf_id⟩

/-- Corner transversality for `distBarrier P` and `ttcBarrier P`: the vector `(1, 0, 1)` points
strictly inward into both `distSafeSet P` and `ttcSafeSet P`. -/
theorem hasCornerInwardDirection_distBarrier_ttcBarrier (P : CCCParams) :
    HasCornerInwardDirection (distBarrier P) (ttcBarrier P) := by
  rw [hasCornerInwardDirection_iff]
  intro x _
  refine ⟨mkCCCState 1 0 1, ?_, ?_⟩
  · rw [fderiv_distBarrier_apply, stateDist_mk]; exact zero_lt_one
  · rw [fderiv_ttcBarrier_apply, stateDist_mk, stateVel_mk, stateLeadVel_mk]
    have hpos : 0 < P.ttc⁻¹ := inv_pos.mpr P.ttc_pos
    linarith

/-- Joint safety of `distSafeSet P ∩ ttcSafeSet P` under the extended Nagumo boundary condition
on `safeBoundary (ttcBarrier P) ∩ distSafeSet P`. -/
theorem ccc_dist_ttc_safe_of_extended_nagumo (P : CCCParams) (p aL : ℝ → ℝ) (k : CCCState → ℝ)
    (hklip : LocallyLipschitz
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k))
    (hnag : ∀ x ∈ safeBoundary (ttcBarrier P) ∩ distSafeSet P,
      0 ≤ barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x (k x)) :
    IsSafeClosedLoop (cccDrift p aL) (scalarInputMap cccInputVec) k
      (distSafeSet P ∩ ttcSafeSet P) := by
  rw [distSafeSet_eq_safeSet, ttcSafeSet_eq_extendedSafeSet_distBarrier P p aL]
  refine extended_nagumo_safety_corollary (differentiable_distBarrier P) ?_ (zero_div P.ttc)
    (lieDerivG_distBarrier P) (fun x _ ↦ fderiv_distBarrier_ne_zero P x) ?_ ?_ hklip ?_
  · rw [← ttcBarrier_eq_extendedBarrier_distBarrier]; exact differentiable_ttcBarrier P
  · intro x _
    rw [← ttcBarrier_eq_extendedBarrier_distBarrier]; exact fderiv_ttcBarrier_ne_zero P x
  · rw [← ttcBarrier_eq_extendedBarrier_distBarrier]
    exact hasCornerInwardDirection_distBarrier_ttcBarrier P
  · intro x hx
    rw [← ttcBarrier_eq_extendedBarrier_distBarrier]
    rw [← ttcSafeBoundary_eq_extendedSafeBoundary_distBarrier, ← distSafeSet_eq_safeSet] at hx
    exact hnag x hx

/-- Joint safety of `distSafeSet P ∩ ttcSafeSet P` under the extended CBF inequality on
`ttcSafeSet P`. -/
theorem ccc_dist_ttc_safe_of_extended_cbf (P : CCCParams) (p aL : ℝ → ℝ) (k : CCCState → ℝ)
    {αe : ℝ → ℝ} (hαe : ODE.IsExtendedClassKInf αe)
    (hklip : LocallyLipschitz
      (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec) k))
    (hcbf : ∀ x ∈ ttcSafeSet P,
      -αe (ttcBarrier P x) ≤
        barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x (k x)) :
    IsSafeClosedLoop (cccDrift p aL) (scalarInputMap cccInputVec) k
      (distSafeSet P ∩ ttcSafeSet P) := by
  rw [distSafeSet_eq_safeSet, ttcSafeSet_eq_extendedSafeSet_distBarrier P p aL]
  refine extended_cbf_safety_corollary (αe := αe) (differentiable_distBarrier P)
    (isExtendedClassKInf_div_ttc P) (lieDerivG_distBarrier P) ?_ hklip ?_
  · rw [← ttcBarrier_eq_extendedBarrier_distBarrier]
    exact isControlBarrierFunctionWith_ttcBarrier P p aL hαe
  · intro x hx
    rw [← ttcBarrier_eq_extendedBarrier_distBarrier]
    rw [← ttcSafeSet_eq_extendedSafeSet_distBarrier] at hx
    exact hcbf x hx

/-- Safe scalar input threshold for time to conflict:
$k_{\mathrm{s}}(x) = T_{\mathrm{c}}^{-1}(v_{\mathrm{L}} - v) + p(v) +
\alpha_{\mathrm{e}}(h_{\mathrm{TTC}}(x)) + a_{\mathrm{L}}(v_{\mathrm{L}})$. -/
noncomputable def ttcSafeInput (P : CCCParams) (p aL αe : ℝ → ℝ) (x : CCCState) : ℝ :=
  P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) +
    aL (stateLeadVel x)

theorem ttcSafeInput_def (P : CCCParams) (p aL αe : ℝ → ℝ) :
    ttcSafeInput P p aL αe = fun x : CCCState ↦
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) +
        aL (stateLeadVel x) := by rfl

@[simp, grind =]
theorem ttcSafeInput_apply (P : CCCParams) (p aL αe : ℝ → ℝ) (x : CCCState) :
    ttcSafeInput P p aL αe x =
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) +
        aL (stateLeadVel x) := by rfl

/-- `extendedScalarSafeInput` on `distBarrier P` simplifies to `ttcSafeInput`. -/
theorem extendedScalarSafeInput_distBarrier_eq (P : CCCParams) (p aL αe : ℝ → ℝ) (x : CCCState) :
    extendedScalarSafeInput (distBarrier P) (cccDrift p aL) cccInputVec (fun r ↦ r / P.ttc) αe x =
      ttcSafeInput P p aL αe x := by
  rw [extendedScalarSafeInput_def, ← ttcBarrier_eq_extendedBarrier_distBarrier,
    lieDerivF_ttcBarrier, scalarLieDerivG_ttcBarrier, ttcSafeInput_apply]
  ring

/-- `scalarSafeInput` on `ttcBarrier P` simplifies to `ttcSafeInput`. -/
theorem scalarSafeInput_ttcBarrier_eq (P : CCCParams) (p aL αe : ℝ → ℝ) (x : CCCState) :
    scalarSafeInput (ttcBarrier P) (cccDrift p aL) cccInputVec αe x =
      ttcSafeInput P p aL αe x := by
  rw [scalarSafeInput_apply, lieDerivF_ttcBarrier, scalarLieDerivG_ttcBarrier, ttcSafeInput_apply]
  ring

/-- Equivalence between the TTC CBF inequality and the scalar upper bound `u ≤ ttcSafeInput`. -/
theorem ttc_cbf_condition_iff (P : CCCParams) (p aL αe : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    -αe (ttcBarrier P x) ≤
        barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x u ↔
      0 ≤ ttcSafeInput P p aL αe x - u := by
  rw [barrierDeriv_ttcBarrier, ttcSafeInput_apply]
  constructor <;> intro h <;> linarith

/-- On `safeBoundary (ttcBarrier P)` with `αe 0 = 0`, nonnegativity of
`barrierDeriv (ttcBarrier P)` is equivalent to `0 ≤ ttcSafeInput P p aL αe x - k x`. -/
theorem ttc_nagumo_extended_condition_iff (P : CCCParams) (p aL : ℝ → ℝ) {αe : ℝ → ℝ}
    (hαe0 : αe 0 = 0) (k : CCCState → ℝ) {x : CCCState} (hx : x ∈ safeBoundary (ttcBarrier P)) :
    0 ≤ barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x (k x) ↔
      0 ≤ ttcSafeInput P p aL αe x - k x := by
  have h1 := ttc_cbf_condition_iff P p aL αe x (k x)
  rwa [mem_safeBoundary_iff.mp hx, hαe0, neg_zero] at h1

/-- Closed-form safety filter for distance and time to conflict:
$k(x) = \min\{k_{\mathrm{d}}(x), k_{\mathrm{s}}(x)\}$. -/
noncomputable def ttcSafetyFilter (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ)
    (x : CCCState) : ℝ :=
  min (cccDesiredLaw P G aL x) (ttcSafeInput P p aL αe x)

theorem ttcSafetyFilter_def (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ) :
    ttcSafetyFilter P G p aL αe = fun x : CCCState ↦
      min (cccDesiredLaw P G aL x) (ttcSafeInput P p aL αe x) := by rfl

@[simp, grind =]
theorem ttcSafetyFilter_apply (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ) (x : CCCState) :
    ttcSafetyFilter P G p aL αe x =
      min (cccDesiredLaw P G aL x) (ttcSafeInput P p aL αe x) := by rfl

/-- `scalarSafetyFilter` on `ttcBarrier P` simplifies to `ttcSafetyFilter`. -/
theorem scalarSafetyFilter_ttcBarrier_eq (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ)
    (x : CCCState) :
    scalarSafetyFilter (ttcBarrier P) (cccDrift p aL) cccInputVec αe (cccDesiredLaw P G aL) x =
      ttcSafetyFilter P G p aL αe x := by
  rw [scalarSafetyFilter_eq_min_of_neg (scalarLieDerivG_ttcBarrier_neg P x),
    scalarSafeInput_ttcBarrier_eq, ttcSafetyFilter_apply]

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

/-- Local Lipschitz continuity of the TTC safe input threshold `ttcSafeInput P p aL αe` when
`p`, `aL`, and `αe` are locally Lipschitz. -/
theorem locallyLipschitz_ttcSafeInput (P : CCCParams) {p aL αe : ℝ → ℝ}
    (hp : LocallyLipschitz p) (haL : LocallyLipschitz aL) (hαe : LocallyLipschitz αe) :
    LocallyLipschitz (ttcSafeInput P p aL αe) := by
  rw [ttcSafeInput_def]
  have hlin : LocallyLipschitz (fun x : CCCState ↦ P.ttc⁻¹ * (stateLeadVel x - stateVel x)) :=
    locallyLipschitz_const_mul_real P.ttc⁻¹
      (locallyLipschitz_sub_real locallyLipschitz_stateLeadVel locallyLipschitz_stateVel)
  have hpv : LocallyLipschitz (fun x : CCCState ↦ p (stateVel x)) :=
    hp.comp locallyLipschitz_stateVel
  have hbar : LocallyLipschitz (ttcBarrier P) := by
    have hfun : ttcBarrier P = fun x : CCCState ↦
        P.ttc⁻¹ * (stateDist x - P.dSf) + (stateLeadVel x - stateVel x) := by
      funext x; rw [ttcBarrier_apply, div_eq_inv_mul]; ring
    rw [hfun]
    exact locallyLipschitz_add_real
      (locallyLipschitz_const_mul_real P.ttc⁻¹
        (locallyLipschitz_sub_real locallyLipschitz_stateDist
          (LipschitzWith.const P.dSf).locallyLipschitz))
      (locallyLipschitz_sub_real locallyLipschitz_stateLeadVel locallyLipschitz_stateVel)
  have hαeh : LocallyLipschitz (fun x : CCCState ↦ αe (ttcBarrier P x)) := hαe.comp hbar
  have haLv : LocallyLipschitz (fun x : CCCState ↦ aL (stateLeadVel x)) :=
    haL.comp locallyLipschitz_stateLeadVel
  exact locallyLipschitz_add_real
    (locallyLipschitz_add_real (locallyLipschitz_add_real hlin hpv) hαeh) haLv

/-- Local Lipschitz continuity of the TTC safety filter `ttcSafetyFilter P G p aL αe` when `p`,
`aL`, and `αe` are locally Lipschitz. -/
theorem locallyLipschitz_ttcSafetyFilter (P : CCCParams) (G : CCCGains) {p aL αe : ℝ → ℝ}
    (hp : LocallyLipschitz p) (haL : LocallyLipschitz aL) (hαe : LocallyLipschitz αe) :
    LocallyLipschitz (ttcSafetyFilter P G p aL αe) := by
  rw [ttcSafetyFilter_def]
  exact locallyLipschitz_min_real (locallyLipschitz_cccDesiredLaw P G haL)
    (locallyLipschitz_ttcSafeInput P hp haL hαe)

/-- Global closed-loop safety of `ttcSafetyFilter P G p aL αe` for arbitrary feedback gains `G`
whenever `αe` is extended class $\mathcal{K}_\infty$ and the closed-loop vector field is locally
Lipschitz. -/
theorem ccc_ttcSafetyFilter_isSafeClosedLoop (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {αe : ℝ → ℝ} (hαe : ODE.IsExtendedClassKInf αe)
    (hklip : LocallyLipschitz (closedLoopField (cccDrift p aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilter P G p aL αe))) :
    IsSafeClosedLoop (cccDrift p aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilter P G p aL αe) (distSafeSet P ∩ ttcSafeSet P) := by
  refine ccc_dist_ttc_safe_of_extended_cbf P p aL (ttcSafetyFilter P G p aL αe) hαe hklip
    fun x _ ↦ ?_
  rw [← scalarSafetyFilter_ttcBarrier_eq]
  exact scalarSafetyFilter_satisfies_safety_condition fun hz ↦ by
    rw [scalarLieDerivG_ttcBarrier] at hz; norm_num at hz

/-- Safe scalar input threshold for time to conflict with exogenous time-varying `aL : ℝ → ℝ`:
$k_{\mathrm{s}}(t, x) = T_{\mathrm{c}}^{-1}(v_{\mathrm{L}} - v) + p(v) +
\alpha_{\mathrm{e}}(h_{\mathrm{TTC}}(x)) + a_{\mathrm{L}}(t)$. -/
noncomputable def ttcSafeInputTime (P : CCCParams) (p aL αe : ℝ → ℝ) (t : ℝ) (x : CCCState) : ℝ :=
  P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) + aL t

theorem ttcSafeInputTime_def (P : CCCParams) (p aL αe : ℝ → ℝ) :
    ttcSafeInputTime P p aL αe = fun t : ℝ ↦ fun x : CCCState ↦
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) + aL t :=
  by rfl

@[simp, grind =]
theorem ttcSafeInputTime_apply (P : CCCParams) (p aL αe : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    ttcSafeInputTime P p aL αe t x =
      P.ttc⁻¹ * (stateLeadVel x - stateVel x) + p (stateVel x) + αe (ttcBarrier P x) + aL t :=
  by rfl

/-- Closed-form TTC safety filter
$k(t, x) = \min\{k_{\mathrm{d}}(t, x), k_{\mathrm{s}}(t, x)\}$ for exogenous `aL(t)`. -/
noncomputable def ttcSafetyFilterTime (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ)
    (t : ℝ) (x : CCCState) : ℝ :=
  min (cccDesiredLawTime P G aL t x) (ttcSafeInputTime P p aL αe t x)

theorem ttcSafetyFilterTime_def (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ) :
    ttcSafetyFilterTime P G p aL αe = fun t : ℝ ↦ fun x : CCCState ↦
      min (cccDesiredLawTime P G aL t x) (ttcSafeInputTime P p aL αe t x) := by rfl

@[simp, grind =]
theorem ttcSafetyFilterTime_apply (P : CCCParams) (G : CCCGains) (p aL αe : ℝ → ℝ)
    (t : ℝ) (x : CCCState) :
    ttcSafetyFilterTime P G p aL αe t x =
      min (cccDesiredLawTime P G aL t x) (ttcSafeInputTime P p aL αe t x) := by rfl

/-- Global closed-loop safety of `ttcSafetyFilterTime P G p aL αe` on
`distSafeSet P ∩ ttcSafeSet P` for arbitrary feedback gains `G` and arbitrary exogenous
time-varying lead acceleration `aL : ℝ → ℝ` whenever `αe` is extended class $\mathcal{K}_\infty$.
-/
theorem ccc_ttcSafetyFilter_time_isSafeClosedLoop (P : CCCParams) (G : CCCGains)
    (p aL : ℝ → ℝ) {αe : ℝ → ℝ} (hαe : ODE.IsExtendedClassKInf αe) :
    IsSafeTimeClosedLoop (cccDriftTime p aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilterTime P G p aL αe) (distSafeSet P ∩ ttcSafeSet P) := by
  rw [distSafeSet_eq_safeSet, ttcSafeSet_eq_safeSet, isSafeTimeClosedLoop_iff]
  intro x₀ hx₀ γ hγ t ht
  have httc_cont : ContinuousOn (ttcBarrier P ∘ γ) (Ici 0) :=
    (differentiable_ttcBarrier P).continuous.comp_continuousOn hγ.continuousOn
  have httc_0 : 0 ≤ (ttcBarrier P ∘ γ) 0 := by
    simpa only [Function.comp_apply, hγ.apply_zero] using mem_safeSet_iff.mp hx₀.2
  have httc_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (ttcBarrier P ∘ γ)
      (barrierDeriv (ttcBarrier P) (cccDrift p (fun _ ↦ aL s))
        (scalarInputMap cccInputVec) (γ s) (ttcSafetyFilterTime P G p aL αe s (γ s)))
      (Ici s) s := by
    intro s hs
    have hd := (differentiable_ttcBarrier P (γ s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hγ.hasDerivWithinAt_Ici hs)
    have hfd : fderiv ℝ (ttcBarrier P) (γ s)
        (cccDriftTime p aL s (γ s) + scalarInputMap cccInputVec (γ s)
          (ttcSafetyFilterTime P G p aL αe s (γ s))) =
        barrierDeriv (ttcBarrier P) (cccDrift p (fun _ ↦ aL s))
          (scalarInputMap cccInputVec) (γ s) (ttcSafetyFilterTime P G p aL αe s (γ s)) := by
      rw [barrierDeriv_closedLoop, closedLoopField_apply, cccDriftTime_eq_cccDrift_const]
    simpa only [hfd] using hd
  have httc_nn : ∀ s ≥ (0 : ℝ), 0 ≤ ttcBarrier P (γ s) := by
    refine ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf hαe httc_cont httc_0
      httc_deriv fun s _ ↦ ?_
    rw [barrierDeriv_ttcBarrier, ttcSafetyFilterTime_apply]
    have hmin : min (cccDesiredLawTime P G aL s (γ s)) (ttcSafeInputTime P p aL αe s (γ s)) ≤
        ttcSafeInputTime P p aL αe s (γ s) := min_le_right _ _
    rw [ttcSafeInputTime_apply] at hmin ⊢
    linarith
  have hd_cont : ContinuousOn (distBarrier P ∘ γ) (Ici 0) :=
    (differentiable_distBarrier P).continuous.comp_continuousOn hγ.continuousOn
  have hd_0 : 0 ≤ (distBarrier P ∘ γ) 0 := by
    simpa only [Function.comp_apply, hγ.apply_zero] using mem_safeSet_iff.mp hx₀.1
  have hd_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (distBarrier P ∘ γ)
      (stateLeadVel (γ s) - stateVel (γ s)) (Ici s) s := by
    intro s hs
    have hd := (differentiable_distBarrier P (γ s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hγ.hasDerivWithinAt_Ici hs)
    have hfd : fderiv ℝ (distBarrier P) (γ s)
        (cccDriftTime p aL s (γ s) + scalarInputMap cccInputVec (γ s)
          (ttcSafetyFilterTime P G p aL αe s (γ s))) =
        stateLeadVel (γ s) - stateVel (γ s) := by
      rw [fderiv_distBarrier_apply, stateDist_add, stateDist_cccDriftTime, scalarInputMap_apply,
        stateDist_smul, stateDist_cccInputVec, mul_zero, add_zero]
    simpa only [hfd] using hd
  have hd_nn : 0 ≤ distBarrier P (γ t) := by
    refine ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf (isExtendedClassKInf_div_ttc P)
      hd_cont hd_0 hd_deriv (fun s hs ↦ ?_) t ht
    have h1 := httc_nn s hs
    dsimp only [Function.comp_apply]
    rw [distBarrier_apply]
    rw [ttcBarrier_apply] at h1
    linarith
  exact ⟨mem_safeSet_iff.mpr hd_nn, mem_safeSet_iff.mpr (httc_nn t ht)⟩

end SafeDistanceAndTTC

/-! ## 3. TTC Safety Criterion, Infimum Equivalence, and Closed-Loop Safety -/

section TTCSafetyTheorem

/-- Pointwise lower bound on $\dot{h}_{\mathrm{TTC}}(x, k_{\mathrm{d}}(x)) +
A h_{\mathrm{TTC}}(x)$ valid at every state $x \in \mathbb{R}^3$. -/
theorem barrierDeriv_ttcBarrier_add_mul_ge (P : CCCParams) (G : CCCGains) (p aL : ℝ → ℝ)
    {x : CCCState} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hp : 0 ≤ p (stateVel x)) :
    G.A * (P.ttc⁻¹ - P.kappa) * distBarrier P x + G.A * P.kappa * (P.dSt - P.dSf) +
        G.A * stateLeadVel x + (1 - G.C) * aL (stateLeadVel x) +
        (P.ttc⁻¹ - G.B) * (stateLeadVel x - stateVel x) ≤
      barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) + G.A * ttcBarrier P x := by
  rw [barrierDeriv_ttcBarrier, cccDesiredLaw_apply, ttcBarrier_apply, distBarrier_apply,
    div_eq_inv_mul]
  have hV : G.A * (rangePolicyV P (stateDist x) - stateVel x) ≤
      G.A * (P.kappa * (stateDist x - P.dSt) - stateVel x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (rangePolicyV_le_linear P (stateDist x)) _) hA
  have hW : G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) ≤
      G.B * (stateLeadVel x - stateVel x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (speedPolicyW_le_self P (stateLeadVel x)) _) hB
  linarith

/-- Speed-window lower bound on $\dot{h}_{\mathrm{TTC}}(x, k_{\mathrm{d}}(x)) +
A h_{\mathrm{TTC}}(x)$ under `0 ≤ A`, `0 ≤ B`, `C ≤ 1`, nonnegative resistance, and the lead
braking bound `aL(vL) ≥ -γ(vL)`. -/
theorem barrierDeriv_ttcBarrier_add_mul_speedWindow_ge (P : CCCParams) (G : CCCGains)
    (p aL γ : ℝ → ℝ) {vBar : ℝ} {x : CCCState} (hw : x ∈ speedWindow vBar)
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1)
    (hp : 0 ≤ p (stateVel x)) (hbrake : -γ (stateLeadVel x) ≤ aL (stateLeadVel x)) :
    G.A * (P.ttc⁻¹ - P.kappa) * distBarrier P x +
        (G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
          ((P.ttc⁻¹ - G.B + G.A) * stateLeadVel x - (1 - G.C) * γ (stateLeadVel x))) ≤
      barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) + G.A * ttcBarrier P x := by
  rw [mem_speedWindow_iff] at hw
  have h1 := barrierDeriv_ttcBarrier_add_mul_ge P G p aL hA hB hp
  have h1C : -(1 - G.C) * γ (stateLeadVel x) ≤ (1 - G.C) * aL (stateLeadVel x) := by
    have hpos : 0 ≤ 1 - G.C := sub_nonneg.mpr hC_le
    nlinarith
  have hv_min : min 0 (G.B - P.ttc⁻¹) * vBar ≤ (G.B - P.ttc⁻¹) * stateVel x := by
    rcases le_total 0 (G.B - P.ttc⁻¹) with hge | hle
    · rw [min_eq_left hge, zero_mul]
      exact mul_nonneg hge hw.1.1
    · rw [min_eq_right hle]
      nlinarith [hw.1.1, hw.1.2]
  linarith

/-- Equivalence between the pointwise TTC safety inequality over `[0, vBar]` and the compact
attained-minimum (`sInf`) formulation whenever `0 ≤ vBar` and `γ` is continuous on `[0, vBar]`. -/
theorem ttc_safety_cond_iff_sInf (P : CCCParams) (G : CCCGains) (γ : ℝ → ℝ) {vBar : ℝ}
    (hvBar : 0 ≤ vBar) (hγ_cont : ContinuousOn γ (Icc 0 vBar)) :
    (∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
        ((P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL)) ↔
    0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
      sInf ((fun vL ↦ (P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL) '' Icc 0 vBar) := by
  let f : ℝ → ℝ := fun vL ↦ (P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL
  have hf_cont : ContinuousOn f (Icc 0 vBar) :=
    (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hγ_cont)
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hvBar) hf_cont
  have hleast : IsLeast (f '' Icc 0 vBar) (f v₀) :=
    ⟨mem_image_of_mem f hv₀, by rintro _ ⟨vL, hvL, rfl⟩; exact hmin hvL⟩
  have hsInf : sInf (f '' Icc 0 vBar) = f v₀ := hleast.csInf_eq
  change (∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar + f vL) ↔
    0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar + sInf (f '' Icc 0 vBar)
  rw [hsInf]
  exact ⟨fun h ↦ h v₀ hv₀, fun h vL hvL ↦ by
    have hle : f v₀ ≤ f vL := hmin hvL
    linarith⟩

/-- Boundary Nagumo certification for the nominal CCC law on
`safeBoundary (ttcBarrier P) ∩ distSafeSet P ∩ speedWindow vBar`. -/
theorem ttc_nagumo_of_safety_condition (P : CCCParams) (G : CCCGains) (p aL γ : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1) (hκ : P.kappa ≤ P.ttc⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hbrake : ∀ vL ∈ Icc 0 vBar, -γ vL ≤ aL vL)
    (hcond : ∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
        ((P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL)) :
    ∀ x ∈ (safeBoundary (ttcBarrier P) ∩ distSafeSet P) ∩ speedWindow vBar,
      0 ≤ barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) x
        (cccDesiredLaw P G aL x) := by
  intro x ⟨⟨hxb, hxd⟩, hxw⟩
  have hxw' := mem_speedWindow_iff.mp hxw
  have h1 := barrierDeriv_ttcBarrier_add_mul_speedWindow_ge P G p aL γ hxw hA hB hC_le
    (hp _ hxw'.1) (hbrake _ hxw'.2)
  rw [mem_safeBoundary_iff.mp hxb, mul_zero, add_zero] at h1
  have hd_nn : 0 ≤ distBarrier P x := (mem_distSafeSet_iff_nonneg P x).mp hxd
  have ht1 : 0 ≤ G.A * (P.ttc⁻¹ - P.kappa) * distBarrier P x :=
    mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hκ)) hd_nn
  have ht2 := hcond (stateLeadVel x) hxw'.2
  linarith

/-- Closed-loop trajectory safety of `distSafeSet P ∩ ttcSafeSet P` on `speedWindow vBar` under
the nominal CCC controller. -/
theorem ccc_ttc_safety_theorem (P : CCCParams) (G : CCCGains) (p aL γ : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1) (hκ : P.kappa ≤ P.ttc⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hbrake : ∀ vL ∈ Icc 0 vBar, -γ vL ≤ aL vL)
    (hcond : ∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
        ((P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL)) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      (speedWindow vBar) (distSafeSet P ∩ ttcSafeSet P) := by
  rw [isSafeClosedLoopOn_iff, distSafeSet_eq_safeSet, ttcSafeSet_eq_safeSet]
  intro x₀ hx₀ traj htraj t ht
  have hy₁_cont : ContinuousOn (distBarrier P ∘ traj) (Ici 0) :=
    (differentiable_distBarrier P).continuous.comp_continuousOn htraj.continuousOn
  have hy₂_cont : ContinuousOn (ttcBarrier P ∘ traj) (Ici 0) :=
    (differentiable_ttcBarrier P).continuous.comp_continuousOn htraj.continuousOn
  have hy₁0 : 0 ≤ (distBarrier P ∘ traj) 0 := by
    simpa only [Function.comp_apply, htraj.apply_zero] using mem_safeSet_iff.mp hx₀.1
  have hy₂0 : 0 ≤ (ttcBarrier P ∘ traj) 0 := by
    simpa only [Function.comp_apply, htraj.apply_zero] using mem_safeSet_iff.mp hx₀.2
  have hd₁ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (distBarrier P ∘ traj)
      (barrierDeriv (distBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) (traj s)
        (cccDesiredLaw P G aL (traj s))) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_barrier_comp (differentiable_distBarrier P (traj s))
      (htraj.hasDerivWithinAt_Ici hs)
  have hd₂ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (ttcBarrier P ∘ traj)
      (barrierDeriv (ttcBarrier P) (cccDrift p aL) (scalarInputMap cccInputVec) (traj s)
        (cccDesiredLaw P G aL (traj s))) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_barrier_comp (differentiable_ttcBarrier P (traj s))
      (htraj.hasDerivWithinAt_Ici hs)
  have hb_nonneg : 0 ≤ G.A * (P.ttc⁻¹ - P.kappa) := mul_nonneg hA (sub_nonneg.mpr hκ)
  have hpair := nonneg_pair_of_cooperative_hasDerivWithinAt
    (a₁ := P.ttc⁻¹) (a₂ := G.A) (b := G.A * (P.ttc⁻¹ - P.kappa))
    hy₁_cont hy₂_cont hy₁0 hy₂0 hb_nonneg hd₁ hd₂
    (fun s _ ↦ by
      dsimp only [Function.comp_apply]
      rw [barrierDeriv_apply, lieDerivG_distBarrier, zero_apply, add_zero,
        ttcBarrier_eq_lieDerivF_distBarrier_add P p aL (traj s), div_eq_inv_mul]
      linarith)
    (fun s hs ↦ by
      dsimp only [Function.comp_apply]
      have hws : traj s ∈ speedWindow vBar := htraj.2.1 s hs
      have hws' := mem_speedWindow_iff.mp hws
      have h1 := barrierDeriv_ttcBarrier_add_mul_speedWindow_ge P G p aL γ hws hA hB hC_le
        (hp _ hws'.1) (hbrake _ hws'.2)
      have h2 := hcond (stateLeadVel (traj s)) hws'.2
      linarith) t ht
  exact ⟨mem_safeSet_iff.mpr hpair.1, mem_safeSet_iff.mpr hpair.2⟩

/-- Closed-loop trajectory safety of `distSafeSet P ∩ ttcSafeSet P` on `speedWindow vBar`
directly from the compact attained-minimum (`sInf`) inequality. -/
theorem ccc_ttc_safety_theorem_of_sInf (P : CCCParams) (G : CCCGains) (p aL γ : ℝ → ℝ)
    {vBar : ℝ} (hvBar : 0 ≤ vBar) (hγ_cont : ContinuousOn γ (Icc 0 vBar))
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1) (hκ : P.kappa ≤ P.ttc⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hbrake : ∀ vL ∈ Icc 0 vBar, -γ vL ≤ aL vL)
    (hcond : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
      sInf ((fun vL ↦ (P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL) '' Icc 0 vBar)) :
    IsSafeClosedLoopOn (cccDrift p aL) (scalarInputMap cccInputVec) (cccDesiredLaw P G aL)
      (speedWindow vBar) (distSafeSet P ∩ ttcSafeSet P) :=
  ccc_ttc_safety_theorem P G p aL γ hA hB hC_le hκ hp hbrake
    ((ttc_safety_cond_iff_sInf P G γ hvBar hγ_cont).mpr hcond)

/-- Closed-loop trajectory safety of `distSafeSet P ∩ ttcSafeSet P` on `speedWindow vBar` under
the nominal CCC controller for arbitrary exogenous time-varying lead acceleration `aL : ℝ → ℝ`
(`aL(t)`) satisfying `-γ (vL t) ≤ aL t` along the trajectory. -/
theorem ccc_ttc_safety_theorem_time (P : CCCParams) (G : CCCGains) (p aL γ : ℝ → ℝ)
    {vBar : ℝ} (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1) (hκ : P.kappa ≤ P.ttc⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hcond : ∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
        ((P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL))
    {x₀ : CCCState} (hx₀ : x₀ ∈ distSafeSet P ∩ ttcSafeSet P) {traj : ℝ → CCCState}
    (htraj : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z +
        scalarInputMap cccInputVec z (cccDesiredLawTime P G aL t z)) x₀ traj)
    (hwin : ∀ t ∈ Ici (0 : ℝ), traj t ∈ speedWindow vBar)
    (hbrake : ∀ t ∈ Ici (0 : ℝ), -γ (stateLeadVel (traj t)) ≤ aL t) :
    ∀ t ≥ (0 : ℝ), traj t ∈ distSafeSet P ∩ ttcSafeSet P := by
  rw [distSafeSet_eq_safeSet, ttcSafeSet_eq_safeSet] at hx₀ ⊢
  have hy₁_cont : ContinuousOn (distBarrier P ∘ traj) (Ici 0) :=
    (differentiable_distBarrier P).continuous.comp_continuousOn htraj.continuousOn
  have hy₂_cont : ContinuousOn (ttcBarrier P ∘ traj) (Ici 0) :=
    (differentiable_ttcBarrier P).continuous.comp_continuousOn htraj.continuousOn
  have hy₁0 : 0 ≤ (distBarrier P ∘ traj) 0 := by
    simpa only [Function.comp_apply, htraj.apply_zero] using mem_safeSet_iff.mp hx₀.1
  have hy₂0 : 0 ≤ (ttcBarrier P ∘ traj) 0 := by
    simpa only [Function.comp_apply, htraj.apply_zero] using mem_safeSet_iff.mp hx₀.2
  have hd₁ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (distBarrier P ∘ traj)
      (barrierDeriv (distBarrier P) (cccDrift p (fun _ ↦ aL s)) (scalarInputMap cccInputVec)
        (traj s) (cccDesiredLaw P G (fun _ ↦ aL s) (traj s))) (Ici s) s := by
    intro s hs
    have hd := (differentiable_distBarrier P (traj s)).hasFDerivAt.comp_hasDerivWithinAt s
      (htraj.hasDerivWithinAt_Ici hs)
    have hfd : fderiv ℝ (distBarrier P) (traj s)
        (cccDriftTime p aL s (traj s) + scalarInputMap cccInputVec (traj s)
          (cccDesiredLawTime P G aL s (traj s))) =
        barrierDeriv (distBarrier P) (cccDrift p (fun _ ↦ aL s)) (scalarInputMap cccInputVec)
          (traj s) (cccDesiredLaw P G (fun _ ↦ aL s) (traj s)) := by
      rw [barrierDeriv_closedLoop, closedLoopField_apply, cccDriftTime_eq_cccDrift_const,
        cccDesiredLawTime_eq_cccDesiredLaw_const]
    simpa only [hfd] using hd
  have hd₂ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (ttcBarrier P ∘ traj)
      (barrierDeriv (ttcBarrier P) (cccDrift p (fun _ ↦ aL s)) (scalarInputMap cccInputVec)
        (traj s) (cccDesiredLaw P G (fun _ ↦ aL s) (traj s))) (Ici s) s := by
    intro s hs
    have hd := (differentiable_ttcBarrier P (traj s)).hasFDerivAt.comp_hasDerivWithinAt s
      (htraj.hasDerivWithinAt_Ici hs)
    have hfd : fderiv ℝ (ttcBarrier P) (traj s)
        (cccDriftTime p aL s (traj s) + scalarInputMap cccInputVec (traj s)
          (cccDesiredLawTime P G aL s (traj s))) =
        barrierDeriv (ttcBarrier P) (cccDrift p (fun _ ↦ aL s)) (scalarInputMap cccInputVec)
          (traj s) (cccDesiredLaw P G (fun _ ↦ aL s) (traj s)) := by
      rw [barrierDeriv_closedLoop, closedLoopField_apply, cccDriftTime_eq_cccDrift_const,
        cccDesiredLawTime_eq_cccDesiredLaw_const]
    simpa only [hfd] using hd
  have hb_nonneg : 0 ≤ G.A * (P.ttc⁻¹ - P.kappa) := mul_nonneg hA (sub_nonneg.mpr hκ)
  intro t ht
  have hpair := nonneg_pair_of_cooperative_hasDerivWithinAt
    (a₁ := P.ttc⁻¹) (a₂ := G.A) (b := G.A * (P.ttc⁻¹ - P.kappa))
    hy₁_cont hy₂_cont hy₁0 hy₂0 hb_nonneg hd₁ hd₂
    (fun s _ ↦ by
      dsimp only [Function.comp_apply]
      rw [barrierDeriv_apply, lieDerivG_distBarrier, zero_apply, add_zero,
        ttcBarrier_eq_lieDerivF_distBarrier_add P p (fun _ ↦ aL s) (traj s), div_eq_inv_mul]
      linarith)
    (fun s hs ↦ by
      dsimp only [Function.comp_apply]
      have hws : traj s ∈ speedWindow vBar := hwin s hs
      have hws' := mem_speedWindow_iff.mp hws
      have h1 := barrierDeriv_ttcBarrier_add_mul_speedWindow_ge P G p (fun _ ↦ aL s) γ hws hA hB
        hC_le (hp _ hws'.1) (hbrake s hs)
      have h2 := hcond (stateLeadVel (traj s)) hws'.2
      linarith) t ht
  exact ⟨mem_safeSet_iff.mpr hpair.1, mem_safeSet_iff.mpr hpair.2⟩

/-- Closed-loop trajectory safety of `distSafeSet P ∩ ttcSafeSet P` on `speedWindow vBar`
directly from the compact attained-minimum (`sInf`) inequality for exogenous `aL(t)`. -/
theorem ccc_ttc_safety_theorem_of_sInf_time (P : CCCParams) (G : CCCGains) (p aL γ : ℝ → ℝ)
    {vBar : ℝ} (hvBar : 0 ≤ vBar) (hγ_cont : ContinuousOn γ (Icc 0 vBar))
    (hA : 0 ≤ G.A) (hB : 0 ≤ G.B) (hC_le : G.C ≤ 1) (hκ : P.kappa ≤ P.ttc⁻¹)
    (hp : ∀ v ∈ Icc 0 vBar, 0 ≤ p v)
    (hcond : 0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
      sInf ((fun vL ↦ (P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL) '' Icc 0 vBar))
    {x₀ : CCCState} (hx₀ : x₀ ∈ distSafeSet P ∩ ttcSafeSet P) {traj : ℝ → CCCState}
    (htraj : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime p aL t z +
        scalarInputMap cccInputVec z (cccDesiredLawTime P G aL t z)) x₀ traj)
    (hwin : ∀ t ∈ Ici (0 : ℝ), traj t ∈ speedWindow vBar)
    (hbrake : ∀ t ∈ Ici (0 : ℝ), -γ (stateLeadVel (traj t)) ≤ aL t) :
    ∀ t ≥ (0 : ℝ), traj t ∈ distSafeSet P ∩ ttcSafeSet P :=
  ccc_ttc_safety_theorem_time P G p aL γ hA hB hC_le hκ hp
    ((ttc_safety_cond_iff_sInf P G γ hvBar hγ_cont).mpr hcond) hx₀ htraj hwin hbrake

/-- Specialization of the TTC safety condition to unit acceleration feedback `G.C = 1`, where
the lead-braking term `(1 - G.C) * γ vL` vanishes identically. -/
theorem ttc_safety_condition_of_C_eq_one (P : CCCParams) (G : CCCGains) (γ : ℝ → ℝ) {vBar : ℝ}
    (hA : 0 ≤ G.A) (hC1 : G.C = 1) (hd : P.dSf < P.dSt)
    (hbound : |P.ttc⁻¹ - G.B| * vBar / (P.kappa * (P.dSt - P.dSf)) ≤ G.A) :
    ∀ vL ∈ Icc 0 vBar,
      0 ≤ G.A * P.kappa * (P.dSt - P.dSf) + min 0 (G.B - P.ttc⁻¹) * vBar +
        ((P.ttc⁻¹ - G.B + G.A) * vL - (1 - G.C) * γ vL) := by
  intro vL hvL
  rw [hC1, sub_self, zero_mul, sub_zero]
  have hdenom_pos : 0 < P.kappa * (P.dSt - P.dSf) := mul_pos P.kappa_pos (sub_pos.mpr hd)
  have hmul := (div_le_iff₀ hdenom_pos).mp hbound
  have hAvL : 0 ≤ G.A * vL := mul_nonneg hA hvL.1
  rcases le_total G.B P.ttc⁻¹ with hle | hge
  · have hmin : min 0 (G.B - P.ttc⁻¹) = G.B - P.ttc⁻¹ := min_eq_right (sub_nonpos.mpr hle)
    have habs : |P.ttc⁻¹ - G.B| = P.ttc⁻¹ - G.B := abs_of_nonneg (sub_nonneg.mpr hle)
    have hvL_nn : 0 ≤ (P.ttc⁻¹ - G.B) * vL := mul_nonneg (sub_nonneg.mpr hle) hvL.1
    rw [hmin]; rw [habs] at hmul
    linarith
  · have hmin : min 0 (G.B - P.ttc⁻¹) = 0 := min_eq_left (sub_nonneg.mpr hge)
    have habs : |P.ttc⁻¹ - G.B| = G.B - P.ttc⁻¹ := by
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hge)
    have hvL_le : (G.B - P.ttc⁻¹) * vL ≤ (G.B - P.ttc⁻¹) * vBar :=
      mul_le_mul_of_nonneg_left hvL.2 (sub_nonneg.mpr hge)
    rw [hmin, zero_mul]; rw [habs] at hmul
    linarith

end TTCSafetyTheorem

/-! ## 4. Concrete Nominal Parameters and TTC Safety Witnesses -/

section ConcreteTTCWitnesses

/-- Concrete gain tuple `(A, B, C) = (2/5, 3/5, 1)` with unit acceleration feedback. -/
noncomputable def tableIGainsPC1 : CCCGains where
  A := 2 / 5
  B := 3 / 5
  C := 1

@[simp, grind =] theorem tableIGainsPC1_A : tableIGainsPC1.A = 2 / 5 := by rfl
@[simp, grind =] theorem tableIGainsPC1_B : tableIGainsPC1.B = 3 / 5 := by rfl
@[simp, grind =] theorem tableIGainsPC1_C : tableIGainsPC1.C = 1 := by rfl

/-- Concrete gain tuple `(A, B, C) = (1, 3/5, 1/2)` with partial acceleration feedback. -/
noncomputable def tableIGainsHalfC : CCCGains where
  A := 1
  B := 3 / 5
  C := 1 / 2

@[simp, grind =] theorem tableIGainsHalfC_A : tableIGainsHalfC.A = 1 := by rfl
@[simp, grind =] theorem tableIGainsHalfC_B : tableIGainsHalfC.B = 3 / 5 := by rfl
@[simp, grind =] theorem tableIGainsHalfC_C : tableIGainsHalfC.C = 1 / 2 := by rfl

/-- Concrete non-vacuity witness for joint distance and TTC safety with unit acceleration gain
`C = 1` and square-root braking envelope `vL ↦ √(20 * vL)`. -/
theorem tableI_ttc_safe_witness (aL : ℝ → ℝ)
    (hbrake : ∀ vL ∈ Icc 0 tableIVBar, -Real.sqrt (20 * vL) ≤ aL vL) :
    IsSafeClosedLoopOn (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (cccDesiredLaw tableIExactParams tableIGainsPC1 aL) (speedWindow tableIVBar)
      (distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams) := by
  refine ccc_ttc_safety_theorem tableIExactParams tableIGainsPC1 (fun _ ↦ 0) aL
    (fun vL ↦ Real.sqrt (20 * vL))
    (by simp; norm_num) (by simp; norm_num)
    (by simp) (by simp)
    (fun _ _ ↦ le_rfl) hbrake ?_
  refine ttc_safety_condition_of_C_eq_one tableIExactParams tableIGainsPC1
    (fun vL ↦ Real.sqrt (20 * vL)) (by simp; norm_num) (by simp)
    (by simp) ?_
  simp; norm_num

/-- Concrete non-vacuity witness for joint distance and TTC safety with partial acceleration gain
`C = 1/2` (`tableIGainsHalfC`), exercising the nonzero braking term `(1 - C) * √(20 * vL)`. -/
theorem tableI_ttc_safe_witness_halfC (aL : ℝ → ℝ)
    (hbrake : ∀ vL ∈ Icc 0 tableIVBar, -Real.sqrt (20 * vL) ≤ aL vL) :
    IsSafeClosedLoopOn (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (cccDesiredLaw tableIExactParams tableIGainsHalfC aL) (speedWindow tableIVBar)
      (distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams) := by
  refine ccc_ttc_safety_theorem tableIExactParams tableIGainsHalfC (fun _ ↦ 0) aL
    (fun vL ↦ Real.sqrt (20 * vL))
    (by simp) (by simp; norm_num) (by simp; norm_num) (by simp)
    (fun _ _ ↦ le_rfl) hbrake ?_
  intro vL hvL
  simp only [tableIGainsHalfC_A, tableIGainsHalfC_B, tableIGainsHalfC_C,
    tableIExactParams_kappa, tableIExactParams_dSt, tableIExactParams_dSf,
    tableIExactParams_ttc, tableIVBar_eq]
  have hsq : Real.sqrt (20 * vL) ^ 2 = 20 * vL := Real.sq_sqrt (by linarith [hvL.1])
  have hmin : min (0 : ℝ) ((3 : ℝ) / 5 - ((5 : ℝ) / 3)⁻¹) = 0 := by norm_num
  rw [hmin]
  nlinarith [sq_nonneg (Real.sqrt (20 * vL) - 5)]

/-- Global closed-loop safety of the TTC safety filter applied to the nominal unsafe gain point Q
with zero resistance and identity extended class-$\mathcal{K}_\infty$ function, for any locally
Lipschitz lead-vehicle acceleration profile `aL`. -/
theorem tableIGainsQ_ttcSafetyFilter_safe (aL : ℝ → ℝ) (haL : LocallyLipschitz aL) :
    IsSafeClosedLoop (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id)
      (distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams) := by
  refine ccc_ttcSafetyFilter_isSafeClosedLoop tableIExactParams tableIGainsQ (fun _ ↦ 0) aL
    ODE.isExtendedClassKInf_id ?_
  have hcl : closedLoopField (cccDrift (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id) =
      fun x : CCCState ↦ cccDrift (fun _ ↦ 0) aL x +
        ttcSafetyFilter tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id x •
          cccInputVec x := by
    funext x
    exact closedLoopField_scalarInputMap _ _ _ x
  rw [hcl]
  have hp0 : LocallyLipschitz (fun _ : ℝ ↦ (0 : ℝ)) := (LipschitzWith.const 0).locallyLipschitz
  exact locallyLipschitz_cccClosedLoop hp0 haL
    (locallyLipschitz_ttcSafetyFilter tableIExactParams tableIGainsQ hp0 haL
      LipschitzWith.id.locallyLipschitz)

/-- Concrete time-varying constant-jerk braking acceleration profile `aL : ℝ → ℝ`: cruises at
`0` on `(-∞, 1]`, ramps linearly to `-10` on `[1, 5/2]` and back to `0` on `[5/2, 4]`, and stays
at `0` on `[4, ∞)`. -/
noncomputable def constantJerkAccel (t : ℝ) : ℝ :=
  if t ≤ 1 then 0
  else if t ≤ 5 / 2 then -(20 / 3) * (t - 1)
  else if t ≤ 4 then -(20 / 3) * (4 - t)
  else 0

theorem constantJerkAccel_def (t : ℝ) :
    constantJerkAccel t =
      if t ≤ 1 then 0
      else if t ≤ 5 / 2 then -(20 / 3) * (t - 1)
      else if t ≤ 4 then -(20 / 3) * (4 - t)
      else 0 := by rfl

@[simp, grind =]
theorem constantJerkAccel_apply (t : ℝ) :
    constantJerkAccel t =
      if t ≤ 1 then 0
      else if t ≤ 5 / 2 then -(20 / 3) * (t - 1)
      else if t ≤ 4 then -(20 / 3) * (4 - t)
      else 0 := by rfl

/-- Exact lead-vehicle speed curve associated with `constantJerkAccel`, starting from
`vL(0) = 15` m/s and braking smoothly to a stop at `t = 4` s. -/
noncomputable def constantJerkLeadVel (t : ℝ) : ℝ :=
  if t ≤ 1 then 15
  else if t ≤ 5 / 2 then 15 - (10 / 3) * (t - 1) ^ 2
  else if t ≤ 4 then (10 / 3) * (4 - t) ^ 2
  else 0

theorem constantJerkLeadVel_def (t : ℝ) :
    constantJerkLeadVel t =
      if t ≤ 1 then 15
      else if t ≤ 5 / 2 then 15 - (10 / 3) * (t - 1) ^ 2
      else if t ≤ 4 then (10 / 3) * (4 - t) ^ 2
      else 0 := by rfl

@[simp, grind =]
theorem constantJerkLeadVel_apply (t : ℝ) :
    constantJerkLeadVel t =
      if t ≤ 1 then 15
      else if t ≤ 5 / 2 then 15 - (10 / 3) * (t - 1) ^ 2
      else if t ≤ 4 then (10 / 3) * (4 - t) ^ 2
      else 0 := by rfl

theorem hasDerivAt_constantJerkLeadVel (t : ℝ) :
    HasDerivAt constantJerkLeadVel (constantJerkAccel t) t := by
  have hlt_one : ∀ s, s < 1 → constantJerkLeadVel s = 15 := fun s hs ↦ by
    simp [constantJerkLeadVel, hs.le]
  have hmid1 : ∀ s, 1 < s → s < 5 / 2 →
      constantJerkLeadVel s = 15 - (10 / 3) * (s - 1) ^ 2 := fun s h1 h2 ↦ by
    simp [constantJerkLeadVel, not_le.mpr h1, h2.le]
  have hmid2 : ∀ s, 5 / 2 < s → s < 4 →
      constantJerkLeadVel s = (10 / 3) * (4 - s) ^ 2 := fun s h1 h2 ↦ by
    simp [constantJerkLeadVel, not_le.mpr (by linarith : 1 < s), not_le.mpr h1, h2.le]
  have hgt_four : ∀ s, 4 < s → constantJerkLeadVel s = 0 := fun s hs ↦ by
    simp [constantJerkLeadVel, not_le.mpr (by linarith : 1 < s),
      not_le.mpr (by linarith : 5 / 2 < s), not_le.mpr hs]
  have hd_mid1 : ∀ s, HasDerivAt (fun r : ℝ ↦ 15 - (10 / 3) * (r - 1) ^ 2)
      (-(20 / 3) * (s - 1)) s := fun s ↦ by
    have h1 := (((hasDerivAt_id s).sub_const 1).pow 2).const_mul (10 / 3)
    exact ((hasDerivAt_const s 15).sub h1).congr_deriv (by simp; ring)
  have hd_mid2 : ∀ s, HasDerivAt (fun r : ℝ ↦ (10 / 3) * (4 - r) ^ 2)
      (-(20 / 3) * (4 - s)) s := fun s ↦ by
    have h1 := (((hasDerivAt_const s 4).sub (hasDerivAt_id s)).pow 2).const_mul (10 / 3)
    exact h1.congr_deriv (by simp; ring)
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [show constantJerkAccel t = 0 by simp [constantJerkAccel, ht.le]]
    exact (hasDerivAt_const t 15).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) hlt_one)
  · rw [show constantJerkAccel 1 = 0 by simp [constantJerkAccel]]
    have hl : HasDerivWithinAt constantJerkLeadVel 0 (Iic 1) 1 :=
      (hasDerivAt_const (1 : ℝ) 15).hasDerivWithinAt.congr
        (fun s hs ↦ by simp [constantJerkLeadVel, mem_Iic.mp hs]) (by simp [constantJerkLeadVel])
    have hr : HasDerivWithinAt constantJerkLeadVel 0 (Ici 1) 1 := by
      have h0 : (-(20 / 3 : ℝ) * (1 - 1)) = 0 := by ring
      have hd := h0 ▸ (hd_mid1 1).hasDerivWithinAt (s := Ici 1)
      refine hd.congr_of_eventuallyEq ?_ (by simp [constantJerkLeadVel])
      filter_upwards [inter_mem_nhdsWithin (Ici 1) (Iio_mem_nhds (by norm_num : (1 : ℝ) < 5 / 2))]
        with s hs
      rcases eq_or_lt_of_le (mem_Ici.mp hs.1) with rfl | h1s
      · simp [constantJerkLeadVel]
      · exact hmid1 s h1s hs.2
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    exact hl.union hr
  · rcases lt_trichotomy t (5 / 2) with ht2 | rfl | ht2
    · rw [show constantJerkAccel t = -(20 / 3) * (t - 1) by
        simp [constantJerkAccel, not_le.mpr ht, ht2.le]]
      exact (hd_mid1 t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht ht2) fun s hs ↦ hmid1 s hs.1 hs.2)
    · rw [show constantJerkAccel (5 / 2) = -(20 / 3) * (5 / 2 - 1) by
        simp [constantJerkAccel]; norm_num]
      have hl : HasDerivWithinAt constantJerkLeadVel (-(20 / 3) * (5 / 2 - 1))
          (Iic (5 / 2)) (5 / 2) := by
        refine (hd_mid1 (5 / 2)).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by simp [constantJerkLeadVel]; norm_num)
        filter_upwards [inter_mem_nhdsWithin (Iic (5 / 2))
            (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 5 / 2))] with s hs
        rcases eq_or_lt_of_le (mem_Iic.mp hs.1) with rfl | hs2
        · simp [constantJerkLeadVel]; norm_num
        · exact hmid1 s hs.2 hs2
      have hr : HasDerivWithinAt constantJerkLeadVel (-(20 / 3) * (5 / 2 - 1))
          (Ici (5 / 2)) (5 / 2) := by
        have heq : -(20 / 3 : ℝ) * (4 - 5 / 2) = -(20 / 3) * (5 / 2 - 1) := by ring
        refine (heq ▸ (hd_mid2 (5 / 2)).hasDerivWithinAt).congr_of_eventuallyEq ?_
          (by simp [constantJerkLeadVel]; norm_num)
        filter_upwards [inter_mem_nhdsWithin (Ici (5 / 2))
            (Iio_mem_nhds (by norm_num : (5 / 2 : ℝ) < 4))] with s hs
        rcases eq_or_lt_of_le (mem_Ici.mp hs.1) with rfl | hs2
        · simp [constantJerkLeadVel]; norm_num
        · exact hmid2 s hs2 hs.2
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (5 / 2 : ℝ))]
      exact hl.union hr
    · rcases lt_trichotomy t 4 with ht4 | rfl | ht4
      · rw [show constantJerkAccel t = -(20 / 3) * (4 - t) by
          simp [constantJerkAccel, not_le.mpr (by linarith : 1 < t), not_le.mpr ht2, ht4.le]]
        exact (hd_mid2 t).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds ht2 ht4) fun s hs ↦ hmid2 s hs.1 hs.2)
      · rw [show constantJerkAccel 4 = 0 by simp [constantJerkAccel]; norm_num]
        have hl : HasDerivWithinAt constantJerkLeadVel 0 (Iic 4) 4 := by
          have h0 : -(20 / 3 : ℝ) * (4 - 4) = 0 := by ring
          refine (h0 ▸ (hd_mid2 4).hasDerivWithinAt).congr_of_eventuallyEq ?_
            (by simp [constantJerkLeadVel]; norm_num)
          filter_upwards [inter_mem_nhdsWithin (Iic 4)
              (Ioi_mem_nhds (by norm_num : (5 / 2 : ℝ) < 4))] with s hs
          rcases eq_or_lt_of_le (mem_Iic.mp hs.1) with rfl | hs4
          · simp [constantJerkLeadVel]; norm_num
          · exact hmid2 s hs.2 hs4
        have hr : HasDerivWithinAt constantJerkLeadVel 0 (Ici 4) 4 :=
          (hasDerivAt_const (4 : ℝ) 0).hasDerivWithinAt.congr (fun s hs ↦ by
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs4
            · simp [constantJerkLeadVel]; norm_num
            · exact hgt_four s hs4) (by simp [constantJerkLeadVel]; norm_num)
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (4 : ℝ))]
        exact hl.union hr
      · rw [show constantJerkAccel t = 0 by
          simp [constantJerkAccel, not_le.mpr (by linarith : 1 < t),
            not_le.mpr (by linarith : 5 / 2 < t), not_le.mpr ht4]]
        exact (hasDerivAt_const t 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds ht4) hgt_four)

theorem constantJerkLeadVel_mem_Icc (t : ℝ) : constantJerkLeadVel t ∈ Icc 0 tableIVBar := by
  rw [mem_Icc, tableIVBar_eq]
  unfold constantJerkLeadVel
  split_ifs with h1 h2 h3
  · norm_num
  · have h1lt : 1 < t := not_le.mp h1
    constructor <;> nlinarith [sq_nonneg (t - 1)]
  · have h2lt : 5 / 2 < t := not_le.mp h2
    constructor <;> nlinarith [sq_nonneg (4 - t)]
  · norm_num

/-- The exogenous time-varying constant-jerk profile satisfies the square-root braking envelope
`aL(t) ≥ -√(20 vL(t))` for all `t : ℝ`. -/
theorem constantJerkAccel_braking_bound (t : ℝ) :
    -Real.sqrt (20 * constantJerkLeadVel t) ≤ constantJerkAccel t := by
  unfold constantJerkAccel constantJerkLeadVel
  split_ifs with h1 h2 h3
  · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  · have h1lt : 1 < t := not_le.mp h1
    rw [neg_le]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (t - 1)]
  · have h2lt : 5 / 2 < t := not_le.mp h2
    rw [neg_le]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (4 - t)]
  · norm_num

/-- Concrete non-vacuity witness for joint distance and TTC safety with unit acceleration gain
`C = 1` and square-root braking envelope `vL ↦ √(20 * vL)` under exogenous time-varying `aL(t)`.
-/
theorem tableI_ttc_safe_witness_time (aL : ℝ → ℝ)
    {x₀ : CCCState} (hx₀ : x₀ ∈ distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams)
    {traj : ℝ → CCCState}
    (htraj : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime (fun _ ↦ 0) aL t z +
        scalarInputMap cccInputVec z (cccDesiredLawTime tableIExactParams tableIGainsPC1 aL t z))
      x₀ traj)
    (hwin : ∀ t ∈ Ici (0 : ℝ), traj t ∈ speedWindow tableIVBar)
    (hbrake : ∀ t ∈ Ici (0 : ℝ), -Real.sqrt (20 * stateLeadVel (traj t)) ≤ aL t) :
    ∀ t ≥ (0 : ℝ), traj t ∈ distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams := by
  refine ccc_ttc_safety_theorem_time tableIExactParams tableIGainsPC1 (fun _ ↦ 0) aL
    (fun vL ↦ Real.sqrt (20 * vL))
    (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
    (fun _ _ ↦ le_rfl) ?_ hx₀ htraj hwin hbrake
  refine ttc_safety_condition_of_C_eq_one tableIExactParams tableIGainsPC1
    (fun vL ↦ Real.sqrt (20 * vL)) (by simp; norm_num) (by simp) (by simp) ?_
  simp; norm_num

/-- Concrete non-vacuity witness for joint distance and TTC safety with partial acceleration gain
`C = 1/2` (`tableIGainsHalfC`) under exogenous time-varying `aL(t)`. -/
theorem tableI_ttc_safe_witness_halfC_time (aL : ℝ → ℝ)
    {x₀ : CCCState} (hx₀ : x₀ ∈ distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams)
    {traj : ℝ → CCCState}
    (htraj : ODE.IsGlobalODESolutionIci
      (fun t z ↦ cccDriftTime (fun _ ↦ 0) aL t z +
        scalarInputMap cccInputVec z (cccDesiredLawTime tableIExactParams tableIGainsHalfC aL t z))
      x₀ traj)
    (hwin : ∀ t ∈ Ici (0 : ℝ), traj t ∈ speedWindow tableIVBar)
    (hbrake : ∀ t ∈ Ici (0 : ℝ), -Real.sqrt (20 * stateLeadVel (traj t)) ≤ aL t) :
    ∀ t ≥ (0 : ℝ), traj t ∈ distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams := by
  refine ccc_ttc_safety_theorem_time tableIExactParams tableIGainsHalfC (fun _ ↦ 0) aL
    (fun vL ↦ Real.sqrt (20 * vL))
    (by simp) (by simp; norm_num) (by simp; norm_num) (by simp)
    (fun _ _ ↦ le_rfl) ?_ hx₀ htraj hwin hbrake
  intro vL hvL
  simp only [tableIGainsHalfC_A, tableIGainsHalfC_B, tableIGainsHalfC_C,
    tableIExactParams_kappa, tableIExactParams_dSt, tableIExactParams_dSf,
    tableIExactParams_ttc, tableIVBar_eq]
  have hsq : Real.sqrt (20 * vL) ^ 2 = 20 * vL := Real.sq_sqrt (by linarith [hvL.1])
  have hmin : min (0 : ℝ) ((3 : ℝ) / 5 - ((5 : ℝ) / 3)⁻¹) = 0 := by norm_num
  rw [hmin]
  nlinarith [sq_nonneg (Real.sqrt (20 * vL) - 5)]

/-- Global time-varying safety of the TTC safety filter applied to unsafe gain point Q for any
exogenous lead-vehicle acceleration profile `aL : ℝ → ℝ` (`aL(t)`). -/
theorem tableIGainsQ_ttcSafetyFilter_safe_time (aL : ℝ → ℝ) :
    IsSafeTimeClosedLoop (cccDriftTime (fun _ ↦ 0) aL) (scalarInputMap cccInputVec)
      (ttcSafetyFilterTime tableIExactParams tableIGainsQ (fun _ ↦ 0) aL id)
      (distSafeSet tableIExactParams ∩ ttcSafeSet tableIExactParams) :=
  ccc_ttcSafetyFilter_time_isSafeClosedLoop tableIExactParams tableIGainsQ (fun _ ↦ 0) aL
    ODE.isExtendedClassKInf_id

end ConcreteTTCWitnesses

end Papers.arxiv_2309_00074
