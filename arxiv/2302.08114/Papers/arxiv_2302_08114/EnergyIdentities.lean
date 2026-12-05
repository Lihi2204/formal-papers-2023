/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.MultiplierIBP
public import Papers.arxiv_2302_08114.Semigroup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Energy, Virial, Multiplier, and Lyapunov Identities for the Damped Wave Equation

Establishes the localized `L²` potential-energy estimate, the energy dissipation derivative and
integrated identity on classical orbits along with its density extension to all `WavePhase` data,
the virial identity, the Morawetz-type spatial multiplier identity, and the Lyapunov functional
`lyapunovG` together with its nonnegativity and integrated energy estimates.

## Main declarations

* Localized energy bound: `setIntegral_abs_le_le_totalEnergy`,
  `setIntegral_abs_le_waveSemigroup_le_totalEnergy`.
* Energy dissipation & density extension: `hasDerivWithinAt_totalEnergy_classical`,
  `energy_identity_classical`, `totalEnergy_waveSemigroup_le_init`,
  `antitoneOn_totalEnergy_waveSemigroup`.
* Virial identity: `virialFunctional`, `hasDerivWithinAt_virialFunctional_classical`,
  `virial_identity_classical`.
* Spatial multiplier identity: `multiplierFunctional`,
  `hasDerivWithinAt_multiplierFunctional_classical`.
* Lyapunov estimates: `lyapunovG`, `lyapunovG_nonneg_of_large_k`, `lyapunovG_zero_le`,
  `lyapunovG_integral_energy_le_of_large_k_classical`, `lyapunovG_integral_energy_le_classical`,
  `exists_lyapunovG_nonneg_and_integral_energy_le_classical`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 209–415):

* Section 2: `setIntegral_abs_le_le_totalEnergy`,
  `setIntegral_abs_le_waveSemigroup_le_totalEnergy`.
* Section 2: `hasDerivWithinAt_totalEnergy_classical`,
  `energy_identity_classical`, `hasDerivWithinAt_virialFunctional_classical`,
  `virial_identity_classical`.
* Section 2 (`\eqref{3}`–`\eqref{16}`):
  `hasDerivWithinAt_multiplierFunctional_classical`, `lyapunovG`, `lyapunovG_nonneg_of_large_k`,
  `lyapunovG_zero_le`, `lyapunovG_integral_energy_le_classical`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### 1. Quadratic-Form Bridges for `IsBC` Multiplication on `L²(ℝ)` -/

private lemma integrable_sq_lp (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (w x) ^ 2) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq

private lemma integral_sq_eq_norm_sq (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, (w x) ^ 2) = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, sq])

private lemma integrable_bdd_mul_sq {g : ℝ → ℝ} (hg_m : Measurable g) (C : ℝ)
    (hg_b : ∀ x : ℝ, |g x| ≤ C) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ g x * (w x) ^ 2) volume :=
  (integrable_sq_lp w).bdd_mul (c := C) hg_m.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_b x)

private lemma integrable_mul_sq_of_isBC {f : ℝ → ℝ} (hf : IsBC f)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * (w x) ^ 2) volume :=
  let ⟨C, hC⟩ := hf.exists_abs_le
  integrable_bdd_mul_sq hf.continuous.measurable C hC w

/-- Inner product of `hf.mulL2CLM w₁` with `w₂` expressed as an integral. -/
theorem inner_mulL2CLM_eq_integral {f : ℝ → ℝ} (hf : IsBC f)
    (w₁ w₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (hf.mulL2CLM w₁) w₂ = ∫ x : ℝ, f x * w₁ x * w₂ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_mulL2CLM_ae w₁] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]; ring

/-- Symmetry of `hf.mulL2CLM` with respect to the `L²(ℝ)` inner product. -/
theorem inner_mulL2CLM_comm {f : ℝ → ℝ} (hf : IsBC f)
    (w₁ w₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (hf.mulL2CLM w₁) w₂ = inner ℝ (hf.mulL2CLM w₂) w₁ := by
  rw [inner_mulL2CLM_eq_integral hf w₁ w₂, inner_mulL2CLM_eq_integral hf w₂ w₁]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Weighted `L²(ℝ)` quadratic form `∫ f(x) w(x)² dx` expressed as `⟪hf.mulL2CLM w, w⟫`. -/
theorem integral_mul_sq_eq_inner {f : ℝ → ℝ} (hf : IsBC f)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, f x * (w x) ^ 2) = inner ℝ (hf.mulL2CLM w) w := by
  rw [inner_mulL2CLM_eq_integral hf w w]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Continuity of `w ↦ ∫ f(x) w(x)² dx` on `L²(ℝ)` for `f ∈ BC(ℝ)`. -/
theorem continuous_integral_mul_sq {f : ℝ → ℝ} (hf : IsBC f) :
    Continuous (fun w : Lp ℝ 2 (volume : Measure ℝ) ↦ ∫ x : ℝ, f x * (w x) ^ 2) := by
  rw [show (fun w : Lp ℝ 2 (volume : Measure ℝ) ↦ ∫ x : ℝ, f x * (w x) ^ 2) =
      fun w ↦ inner ℝ (hf.mulL2CLM w) w from funext (integral_mul_sq_eq_inner hf)]
  exact hf.mulL2CLM.continuous.inner continuous_id

/-- Time-differentiability of `r ↦ ∫ f(x) w(r)(x)² dx` along differentiable `L²(ℝ)` curves. -/
theorem hasDerivWithinAt_integral_mul_sq {f : ℝ → ℝ} (hf : IsBC f)
    {w : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w' : Lp ℝ 2 (volume : Measure ℝ)}
    {s : Set ℝ} {t : ℝ} (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun r ↦ ∫ x : ℝ, f x * (w r x) ^ 2)
      (2 * inner ℝ (hf.mulL2CLM (w t)) w') s t := by
  have h0 := (hf.mulL2CLM.hasFDerivAt.comp_hasDerivWithinAt t hw).inner ℝ hw
  refine (h0.congr (fun r _ ↦ integral_mul_sq_eq_inner hf (w r))
    (integral_mul_sq_eq_inner hf (w t))).congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [inner_mulL2CLM_comm hf w' (w t), two_mul]

/-- Exact inner product identity for `sqrtPotentialMul` when `V ≥ 0`. -/
theorem inner_sqrtPotentialMul_eq {V : ℝ → ℝ} (hV : IsBC V) (hV_nn : ∀ x : ℝ, 0 ≤ V x)
    (w₁ w₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (sqrtPotentialMul V hV w₁) (sqrtPotentialMul V hV w₂) =
      inner ℝ (hV.mulL2CLM (TauCeti.h1ValueL w₁)) (TauCeti.h1ValueL w₂) := by
  rw [L2.inner_def, inner_mulL2CLM_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtPotentialMul_ae hV hV_nn w₁,
    coeFn_sqrtPotentialMul_ae hV hV_nn w₂] with x hx1 hx2
  simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]
  rw [show Real.sqrt (V x) * TauCeti.h1ValueL w₂ x *
      (Real.sqrt (V x) * TauCeti.h1ValueL w₁ x) =
      (Real.sqrt (V x)) ^ 2 * TauCeti.h1ValueL w₁ x * TauCeti.h1ValueL w₂ x by ring,
    Real.sq_sqrt (hV_nn x)]

/-- Quadratic upper bound on `totalEnergy` in terms of `‖u‖_{H¹}² + ‖v‖_{L²}²`. -/
theorem totalEnergy_le_norm_sq {V : ℝ → ℝ} (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV u v ≤ ((1 + hV.linftyNorm) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hsp : hV.sqrt_posPart.linftyNorm ≤ Real.sqrt hV.linftyNorm :=
    hV.sqrt_posPart.linftyNorm_le_of_forall_abs_le fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt
        (max_le ((le_abs_self _).trans (hV.abs_le_linftyNorm x)) hV.linftyNorm_nonneg)
  have hV_norm : ‖sqrtPotentialMul V hV u‖ ^ 2 ≤ hV.linftyNorm * ‖u‖ ^ 2 := by
    rw [sqrtPotentialMul_apply]
    have h1 := (hV.sqrt_posPart.norm_mulL2CLM_le (TauCeti.h1ValueL u)).trans
      (mul_le_mul_of_nonneg_right hsp (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt hV.linftyNorm_nonneg] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.norm_h1ValueL_le u) 2) hV.linftyNorm_nonneg)
  rw [totalEnergy_def]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (TauCeti.norm_h1DerivL_le u) 2,
    sq_nonneg ‖u‖, sq_nonneg ‖v‖, hV.linftyNorm_nonneg]

/-! ### 2. Localized `L²` Bound via Total Energy -/

/-- **Localized potential-energy bound**: for `V` satisfying `(V.1)` and `(V.2)` and any `L ≥ 0`,
`∫_{|x| ≤ L} u(x)² dx ≤ (2 / min (V L) (V (-L))) * totalEnergy V hV1.isBC u v` for all
`(u, v) ∈ H¹(ℝ) × L²(ℝ)`. -/
theorem setIntegral_abs_le_le_totalEnergy {V : ℝ → ℝ} (hV1 : IsPotentialV1 V)
    (hV2 : IsPotentialV2 V) {L : ℝ} (hL : 0 ≤ L)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL u x) ^ 2 ≤
      (2 / min (V L) (V (-L))) * totalEnergy V hV1.isBC u v := by
  set V_L : ℝ := min (V L) (V (-L))
  have hVL_pos : 0 < V_L := lt_min (hV1.pos L) (hV1.pos (-L))
  have hs : MeasurableSet {x : ℝ | |x| ≤ L} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hVu_int := integrable_potential_mul_sq hV1.isBC u
  rw [div_mul_eq_mul_div, le_div_iff₀' hVL_pos, ← MeasureTheory.integral_const_mul]
  exact ((setIntegral_mono_on ((integrable_sq_h1ValueL_on u _).const_mul V_L)
    hVu_int.integrableOn hs fun x hx ↦ mul_le_mul_of_nonneg_right
      (potential_min_endpoints_le hV1.isBC1.differentiable hV2 hL hx) (sq_nonneg _)).trans
    (setIntegral_le_integral hVu_int
      (Eventually.of_forall fun x ↦ mul_nonneg (hV1.nonneg x) (sq_nonneg _)))).trans
    (integral_potential_sq_le_totalEnergy hV1.isBC hV1.nonneg u v)

/-- Specialization of `setIntegral_abs_le_le_totalEnergy` along an orbit of `waveSemigroup`. -/
theorem setIntegral_abs_le_waveSemigroup_le_totalEnergy (a V : ℝ → ℝ) (ha : IsBC a)
    (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V) {L : ℝ} (hL : 0 ≤ L)
    (U₀ : WavePhase) (t : ℝ) :
    ∫ x in {x : ℝ | |x| ≤ L},
        (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) x) ^ 2 ≤
      (2 / min (V L) (V (-L))) *
        totalEnergy V hV1.isBC (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))
          (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) :=
  setIntegral_abs_le_le_totalEnergy hV1 hV2 hL _ _

/-! ### 3. Energy Dissipation Identity and Density Extension -/

/-- Continuity of `totalEnergy` as a functional on `WavePhase`. -/
theorem continuous_totalEnergy (V : ℝ → ℝ) (hV : IsBC V) :
    Continuous (fun U : WavePhase ↦ totalEnergy V hV (wavePos U) (waveVel U)) := by
  rw [show (fun U : WavePhase ↦ totalEnergy V hV (wavePos U) (waveVel U)) =
      fun U ↦ 2⁻¹ * (‖waveVel U‖ ^ 2 + ‖TauCeti.h1DerivL (wavePos U)‖ ^ 2 +
        ‖sqrtPotentialMul V hV (wavePos U)‖ ^ 2) from funext fun U ↦ totalEnergy_def V hV _ _]
  exact continuous_const.mul
    (((waveVel.continuous.norm.pow 2).add
      ((TauCeti.h1DerivL.comp wavePos).continuous.norm.pow 2)).add
      (((sqrtPotentialMul V hV).comp wavePos).continuous.norm.pow 2))

private lemma hasDerivWithinAt_totalEnergy_general {V : ℝ → ℝ} (hV : IsBC V)
    {u : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {u' : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v' : Lp ℝ 2 (volume : Measure ℝ)}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ totalEnergy V hV (u r) (v r))
      (inner ℝ (v t) v' + inner ℝ (TauCeti.h1DerivL (u t)) (TauCeti.h1DerivL u') +
        inner ℝ (sqrtPotentialMul V hV (u t)) (sqrtPotentialMul V hV u')) s t := by
  have h1 := TauCeti.h1DerivL.hasFDerivAt.comp_hasDerivWithinAt t hu
  have h2 := (sqrtPotentialMul V hV).hasFDerivAt.comp_hasDerivWithinAt t hu
  refine (((((hv.norm_sq.add h1.norm_sq).add h2.norm_sq).const_mul (2⁻¹ : ℝ)).congr
    (fun r _ ↦ totalEnergy_def V hV (u r) (v r))
    (totalEnergy_def V hV (u t) (v t)))).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

private lemma totalEnergy_deriv_cancel (a V : ℝ → ℝ) (ha : IsBC a) (hV1 : IsPotentialV1 V)
    (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    inner ℝ (waveVel U) (TauCeti.h2SecondDerivL (domainPosH2 U hU) -
        hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) +
      inner ℝ (TauCeti.h1DerivL (wavePos U)) (TauCeti.h1DerivL (domainVelH1 U hU)) +
      inner ℝ (sqrtPotentialMul V hV1.isBC (wavePos U))
        (sqrtPotentialMul V hV1.isBC (domainVelH1 U hU)) =
      -(∫ x : ℝ, a x * (waveVel U x) ^ 2) := by
  have hsec : inner ℝ (waveVel U) (TauCeti.h2SecondDerivL (domainPosH2 U hU)) =
      -inner ℝ (TauCeti.h1DerivL (wavePos U)) (TauCeti.h1DerivL (domainVelH1 U hU)) := by
    rw [real_inner_comm, ← h1ValueL_domainVelH1 U hU, TauCeti.inner_h2SecondDerivL_eq_neg_inner,
      h2DerivL_domainPosH2]
  have hpot : inner ℝ (sqrtPotentialMul V hV1.isBC (wavePos U))
        (sqrtPotentialMul V hV1.isBC (domainVelH1 U hU)) =
      inner ℝ (waveVel U) (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U))) := by
    rw [inner_sqrtPotentialMul_eq hV1.isBC hV1.nonneg, h1ValueL_domainVelH1, real_inner_comm]
  have hdamp : inner ℝ (waveVel U) (ha.mulL2CLM (waveVel U)) =
      ∫ x : ℝ, a x * (waveVel U x) ^ 2 := by
    rw [real_inner_comm, integral_mul_sq_eq_inner ha]
  rw [inner_sub_right, inner_sub_right, hsec, hpot, hdamp]; ring

/-- Energy dissipation derivative along classical orbits starting in `waveGeneratorDomain`. -/
theorem hasDerivWithinAt_totalEnergy_classical (a V : ℝ → ℝ) (ha : IsBC a)
    (hV1 : IsPotentialV1 V) (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)))
      (-(∫ x : ℝ, a x * (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀) x) ^ 2))
      (Set.Ici 0) t :=
  (hasDerivWithinAt_totalEnergy_general hV1.isBC
    (hasDerivWithinAt_wavePos_classical a V ha hV1.isBC U₀ ht)
    (hasDerivWithinAt_waveVel_classical a V ha hV1.isBC U₀ ht)).congr_deriv
    (totalEnergy_deriv_cancel a V ha hV1 _
      (waveSemigroup_realOperator_mem_domain a V ha hV1.isBC U₀.2 t))

/-- Integrated energy dissipation identity along classical orbits starting in
`waveGeneratorDomain`. -/
theorem energy_identity_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV1 : IsPotentialV1 V)
    (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) +
      (∫ s in (0 : ℝ)..t,
        ∫ x : ℝ, a x * (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀) x) ^ 2) =
      totalEnergy V hV1.isBC (wavePos U₀.1) (waveVel U₀.1) := by
  let S := waveSemigroup a V ha hV1.isBC
  have hU_cont : ContinuousOn (fun s ↦ S.realOperator s U₀) (Set.Icc 0 t) :=
    (S.realOperator_continuousOn_Ici U₀.1).mono Icc_subset_Ici_self
  have hE_cont := (continuous_totalEnergy V hV1.isBC).comp_continuousOn hU_cont
  have hD_cont := (continuous_integral_mul_sq ha).comp_continuousOn
    (waveVel.continuous.comp_continuousOn hU_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hE_cont
    (fun x hx ↦ (hasDerivWithinAt_totalEnergy_classical a V ha hV1 U₀ hx.1.le).mono
      (Ioi_subset_Ici hx.1.le))
    (hD_cont.neg.intervalIntegrable_of_Icc ht)
  dsimp only [Function.comp_def] at hftc
  rw [intervalIntegral.integral_neg, S.realOperator_zero_apply] at hftc
  linarith

/-- Nonincreasing energy bound `E(S(t) U₀) ≤ E(U₀)` for every `U₀ : WavePhase` and `t ≥ 0`. -/
theorem totalEnergy_waveSemigroup_le_init (a V : ℝ → ℝ) (ha : IsDampingA1 a)
    (hV1 : IsPotentialV1 V) (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀)) ≤
      totalEnergy V hV1.isBC (wavePos U₀) (waveVel U₀) := by
  let S := waveSemigroup a V ha.isBC hV1.isBC
  have hclosed : IsClosed {U : WavePhase |
      totalEnergy V hV1.isBC (wavePos (S.realOperator t U)) (waveVel (S.realOperator t U)) ≤
        totalEnergy V hV1.isBC (wavePos U) (waveVel U)} :=
    isClosed_le ((continuous_totalEnergy V hV1.isBC).comp (S.realOperator t).continuous)
      (continuous_totalEnergy V hV1.isBC)
  refine (hclosed.closure_subset_iff.mpr fun U hU ↦ ?_) (dense_waveGeneratorDomain U₀)
  have hid := energy_identity_classical a V ha.isBC hV1 ⟨U, hU⟩ ht
  have hdamp_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ∫ x : ℝ, a x * (waveVel (S.realOperator s U) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
  change totalEnergy V hV1.isBC (wavePos (S.realOperator t U)) (waveVel (S.realOperator t U)) ≤
    totalEnergy V hV1.isBC (wavePos U) (waveVel U)
  linarith [hid, hdamp_nn]

/-- Antitone monotonicity of total energy along weak orbits on `[0, ∞)`. -/
theorem antitoneOn_totalEnergy_waveSemigroup (a V : ℝ → ℝ) (ha : IsDampingA1 a)
    (hV1 : IsPotentialV1 V) (U₀ : WavePhase) :
    AntitoneOn (fun t ↦ totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))) (Set.Ici 0) := by
  intro s hs t _ hst
  let S := waveSemigroup a V ha.isBC hV1.isBC
  have hadd : S.realOperator t U₀ = S.realOperator (t - s) (S.realOperator s U₀) := by
    rw [← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr hst) hs U₀, sub_add_cancel]
  dsimp only; rw [hadd]
  exact totalEnergy_waveSemigroup_le_init a V ha hV1 (S.realOperator s U₀) (sub_nonneg.mpr hst)

/-! ### 4. Virial Functional and Virial Identity -/

/-- Virial functional `⟪v, u⟫_{L²} + 2⁻¹ ∫ a(x) u(x)² dx` on `H¹(ℝ) × L²(ℝ)`. -/
def virialFunctional (a : ℝ → ℝ) (_ha : IsBC a)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  inner ℝ v (TauCeti.h1ValueL u) + 2⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2)

theorem virialFunctional_def (a : ℝ → ℝ) (ha : IsBC a)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    virialFunctional a ha u v =
      inner ℝ v (TauCeti.h1ValueL u) + 2⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) :=
  (rfl)

/-- Continuity of `virialFunctional` on `WavePhase`. -/
theorem continuous_virialFunctional (a : ℝ → ℝ) (ha : IsBC a) :
    Continuous (fun U : WavePhase ↦ virialFunctional a ha (wavePos U) (waveVel U)) := by
  rw [show (fun U : WavePhase ↦ virialFunctional a ha (wavePos U) (waveVel U)) =
      fun U ↦ inner ℝ (waveVel U) (TauCeti.h1ValueL (wavePos U)) +
        2⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL (wavePos U) x) ^ 2) from
      funext fun U ↦ virialFunctional_def a ha _ _]
  exact (waveVel.continuous.inner (TauCeti.h1ValueL.comp wavePos).continuous).add
    (continuous_const.mul
      ((continuous_integral_mul_sq ha).comp (TauCeti.h1ValueL.comp wavePos).continuous))

private lemma hasDerivWithinAt_virialFunctional_general (a : ℝ → ℝ) (ha : IsBC a)
    {u : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {u' : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v' : Lp ℝ 2 (volume : Measure ℝ)}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ virialFunctional a ha (u r) (v r))
      (inner ℝ (v t) (TauCeti.h1ValueL u') + inner ℝ v' (TauCeti.h1ValueL (u t)) +
        inner ℝ (ha.mulL2CLM (TauCeti.h1ValueL (u t))) (TauCeti.h1ValueL u')) s t := by
  have hu_val := TauCeti.h1ValueL.hasFDerivAt.comp_hasDerivWithinAt t hu
  refine (((hv.inner ℝ hu_val).add
    ((hasDerivWithinAt_integral_mul_sq ha hu_val).const_mul (2⁻¹ : ℝ))).congr
    (fun r _ ↦ virialFunctional_def a ha (u r) (v r))
    (virialFunctional_def a ha (u t) (v t))).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

private lemma virial_deriv_cancel (a V : ℝ → ℝ) (ha : IsBC a) (hV1 : IsPotentialV1 V)
    (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    inner ℝ (waveVel U) (TauCeti.h1ValueL (domainVelH1 U hU)) +
      inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U hU) -
          hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U))
        (TauCeti.h1ValueL (wavePos U)) +
      inner ℝ (ha.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
        (TauCeti.h1ValueL (domainVelH1 U hU)) =
      ‖waveVel U‖ ^ 2 - ‖TauCeti.h1DerivL (wavePos U)‖ ^ 2 -
        ‖sqrtPotentialMul V hV1.isBC (wavePos U)‖ ^ 2 := by
  have hvv : inner ℝ (waveVel U) (TauCeti.h1ValueL (domainVelH1 U hU)) = ‖waveVel U‖ ^ 2 := by
    rw [h1ValueL_domainVelH1, real_inner_self_eq_norm_sq]
  have hsec : inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U hU))
        (TauCeti.h1ValueL (wavePos U)) = -‖TauCeti.h1DerivL (wavePos U)‖ ^ 2 := by
    rw [← h2ValueL_domainPosH2 U hU, TauCeti.inner_h2SecondDerivL_self, h2DerivL_domainPosH2]
  have hpot : inner ℝ (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
        (TauCeti.h1ValueL (wavePos U)) = ‖sqrtPotentialMul V hV1.isBC (wavePos U)‖ ^ 2 := by
    rw [← inner_sqrtPotentialMul_eq hV1.isBC hV1.nonneg, real_inner_self_eq_norm_sq]
  have hdamp : inner ℝ (ha.mulL2CLM (waveVel U)) (TauCeti.h1ValueL (wavePos U)) =
      inner ℝ (ha.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
        (TauCeti.h1ValueL (domainVelH1 U hU)) := by
    rw [h1ValueL_domainVelH1, inner_mulL2CLM_comm]
  linarith only [hvv, hsec, hpot, hdamp,
    inner_sub_left (𝕜 := ℝ) (TauCeti.h2SecondDerivL (domainPosH2 U hU) -
        hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
      (ha.mulL2CLM (waveVel U)) (TauCeti.h1ValueL (wavePos U)),
    inner_sub_left (𝕜 := ℝ) (TauCeti.h2SecondDerivL (domainPosH2 U hU))
      (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U))) (TauCeti.h1ValueL (wavePos U))]

/-- Virial derivative identity along classical orbits starting in `waveGeneratorDomain`. -/
theorem hasDerivWithinAt_virialFunctional_classical (a V : ℝ → ℝ) (ha : IsBC a)
    (hV1 : IsPotentialV1 V) (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ virialFunctional a ha
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)))
      (‖waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)‖ ^ 2 -
        ‖TauCeti.h1DerivL (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))‖ ^ 2 -
        ‖sqrtPotentialMul V hV1.isBC
          (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))‖ ^ 2)
      (Set.Ici 0) t :=
  (hasDerivWithinAt_virialFunctional_general a ha
    (hasDerivWithinAt_wavePos_classical a V ha hV1.isBC U₀ ht)
    (hasDerivWithinAt_waveVel_classical a V ha hV1.isBC U₀ ht)).congr_deriv
    (virial_deriv_cancel a V ha hV1 _
      (waveSemigroup_realOperator_mem_domain a V ha hV1.isBC U₀.2 t))

/-- Integrated virial identity along classical orbits starting in `waveGeneratorDomain`. -/
theorem virial_identity_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV1 : IsPotentialV1 V)
    (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    virialFunctional a ha
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) -
      virialFunctional a ha (wavePos U₀.1) (waveVel U₀.1) =
      ∫ s in (0 : ℝ)..t,
        (‖waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)‖ ^ 2 -
          ‖TauCeti.h1DerivL (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))‖ ^ 2 -
          ‖sqrtPotentialMul V hV1.isBC
            (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))‖ ^ 2) := by
  let S := waveSemigroup a V ha hV1.isBC
  have hU : ContinuousOn (fun s ↦ S.realOperator s U₀) (Set.Icc 0 t) :=
    (S.realOperator_continuousOn_Ici U₀.1).mono Icc_subset_Ici_self
  have hG_cont := (continuous_virialFunctional a ha).comp_continuousOn hU
  have hR_cont : ContinuousOn (fun s ↦ ‖waveVel (S.realOperator s U₀)‖ ^ 2 -
      ‖TauCeti.h1DerivL (wavePos (S.realOperator s U₀))‖ ^ 2 -
      ‖sqrtPotentialMul V hV1.isBC (wavePos (S.realOperator s U₀))‖ ^ 2) (Set.Icc 0 t) :=
    (((waveVel.continuous.comp_continuousOn hU).norm.pow 2).sub
      (((TauCeti.h1DerivL.comp wavePos).continuous.comp_continuousOn hU).norm.pow 2)).sub
      ((((sqrtPotentialMul V hV1.isBC).comp wavePos).continuous.comp_continuousOn hU).norm.pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hG_cont
    (fun x hx ↦ (hasDerivWithinAt_virialFunctional_classical a V ha hV1 U₀ hx.1.le).mono
      (Ioi_subset_Ici hx.1.le))
    (hR_cont.intervalIntegrable_of_Icc ht)
  dsimp only [Function.comp_def] at hftc
  rw [S.realOperator_zero_apply] at hftc
  exact hftc.symm

/-! ### 5. Spatial Multiplier Functional and Multiplier Identity -/

/-- Morawetz spatial multiplier pairing `⟪v, φ(·) (·) u_x⟫_{L²}` on `H¹(ℝ) × L²(ℝ)`. -/
def multiplierFunctional (L ε₁ : ℝ) (hL : 0 < L)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  inner ℝ v (spatialMultDerivL L ε₁ hL u)

theorem multiplierFunctional_def (L ε₁ : ℝ) (hL : 0 < L)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    multiplierFunctional L ε₁ hL u v = inner ℝ v (spatialMultDerivL L ε₁ hL u) := (rfl)

/-- Continuity of `multiplierFunctional` on `WavePhase`. -/
theorem continuous_multiplierFunctional (L ε₁ : ℝ) (hL : 0 < L) :
    Continuous (fun U : WavePhase ↦ multiplierFunctional L ε₁ hL (wavePos U) (waveVel U)) := by
  rw [show (fun U : WavePhase ↦ multiplierFunctional L ε₁ hL (wavePos U) (waveVel U)) =
      fun U ↦ inner ℝ (waveVel U) (spatialMultDerivL L ε₁ hL (wavePos U)) from
      funext fun U ↦ multiplierFunctional_def L ε₁ hL _ _]
  exact waveVel.continuous.inner ((spatialMultDerivL L ε₁ hL).comp wavePos).continuous

private lemma hasDerivWithinAt_multiplierFunctional_general (L ε₁ : ℝ) (hL : 0 < L)
    {u : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {u' : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {v' : Lp ℝ 2 (volume : Measure ℝ)}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ multiplierFunctional L ε₁ hL (u r) (v r))
      (inner ℝ (v t) (spatialMultDerivL L ε₁ hL u') +
        inner ℝ v' (spatialMultDerivL L ε₁ hL (u t))) s t := by
  have hm := (spatialMultDerivL L ε₁ hL).hasFDerivAt.comp_hasDerivWithinAt t hu
  exact (hv.inner ℝ hm).congr (fun r _ ↦ multiplierFunctional_def L ε₁ hL (u r) (v r))
    (multiplierFunctional_def L ε₁ hL (u t) (v t))

private lemma multiplier_deriv_cancel (a V : ℝ → ℝ) (ha : IsBC a) (hV1 : IsPotentialV1 V)
    {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    inner ℝ (waveVel U) (spatialMultDerivL L ε₁ hL (domainVelH1 U hU)) +
      inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U hU) -
          hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U))
        (spatialMultDerivL L ε₁ hL (wavePos U)) =
      -2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (waveVel U x) ^ 2) -
        2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
          (TauCeti.h1DerivL (wavePos U) x) ^ 2) +
        2⁻¹ * (∫ x : ℝ, (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
            deriv V x * spatialMult L ε₁ x) * (TauCeti.h1ValueL (wavePos U) x) ^ 2) -
        ∫ x : ℝ, a x * waveVel U x * (spatialMult L ε₁ x * TauCeti.h1DerivL (wavePos U) x) := by
  have ht1 : inner ℝ (waveVel U) (spatialMultDerivL L ε₁ hL (domainVelH1 U hU)) =
      -2⁻¹ * ∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (waveVel U x) ^ 2 := by
    have hv1 := h1ValueL_domainVelH1 U hU
    have hL_eq : inner ℝ (waveVel U) (spatialMultDerivL L ε₁ hL (domainVelH1 U hU)) =
        inner ℝ (TauCeti.h1DerivL (domainVelH1 U hU)) (TauCeti.lpInftyMulL2
          (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
          (TauCeti.h1ValueL (domainVelH1 U hU))) := by
      rw [hv1, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_spatialMultDerivL_ae L ε₁ hL (domainVelH1 U hU),
        TauCeti.lpInftyMulL2_ae
          (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
          (waveVel U),
        BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
          (spatialMultBCF L ε₁ hL)] with x hx1 hx2 hx3
      simp only [RCLike.inner_apply, conj_trivial, hx1, hx2, hx3, coe_spatialMultBCF]; ring
    rw [hL_eq, inner_h1DerivL_spatialMultDerivL_eq, hv1]
  have ht2 : inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U hU))
        (spatialMultDerivL L ε₁ hL (wavePos U)) =
      -2⁻¹ * ∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
        (TauCeti.h1DerivL (wavePos U) x) ^ 2 := by
    have hibp := inner_h2SecondDerivL_spatialMultDerivL_eq L ε₁ hL (domainPosH2 U hU)
    rwa [h2ToH1L_domainPosH2 U hU, h2DerivL_domainPosH2 U hU] at hibp
  have ht3 : inner ℝ (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
        (spatialMultDerivL L ε₁ hL (wavePos U)) =
      -2⁻¹ * ∫ x : ℝ, (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
          deriv V x * spatialMult L ε₁ x) * (TauCeti.h1ValueL (wavePos U) x) ^ 2 := by
    have hL_eq : inner ℝ (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
          (spatialMultDerivL L ε₁ hL (wavePos U)) =
        ∫ x : ℝ, (V x * TauCeti.h1ValueL (wavePos U) x) *
          (spatialMult L ε₁ x * TauCeti.h1DerivL (wavePos U) x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hV1.isBC.coeFn_mulL2CLM_ae (TauCeti.h1ValueL (wavePos U)),
        coeFn_spatialMultDerivL_ae L ε₁ hL (wavePos U)] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]; ring
    exact hL_eq.trans (integral_mul_h1ValueL_mul_spatialMultDerivL L ε₁ hL
      hV1.isBC1.differentiable hV1.isBC.continuous hV1.isBC.exists_abs_le
      hV1.isBC1.deriv_isBC.exists_abs_le (wavePos U))
  have ht4 : inner ℝ (ha.mulL2CLM (waveVel U)) (spatialMultDerivL L ε₁ hL (wavePos U)) =
      ∫ x : ℝ, a x * waveVel U x * (spatialMult L ε₁ x * TauCeti.h1DerivL (wavePos U) x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_mulL2CLM_ae (waveVel U),
      coeFn_spatialMultDerivL_ae L ε₁ hL (wavePos U)] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]; ring
  linarith only [ht1, ht2, ht3, ht4,
    inner_sub_left (𝕜 := ℝ) (TauCeti.h2SecondDerivL (domainPosH2 U hU) -
        hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U)))
      (ha.mulL2CLM (waveVel U)) (spatialMultDerivL L ε₁ hL (wavePos U)),
    inner_sub_left (𝕜 := ℝ) (TauCeti.h2SecondDerivL (domainPosH2 U hU))
      (hV1.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U))) (spatialMultDerivL L ε₁ hL (wavePos U))]

/-- Spatial multiplier derivative identity along classical orbits starting in
`waveGeneratorDomain`. -/
theorem hasDerivWithinAt_multiplierFunctional_classical (a V : ℝ → ℝ) (ha : IsBC a)
    (hV1 : IsPotentialV1 V) {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) (U₀ : waveGeneratorDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ multiplierFunctional L ε₁ hL
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)))
      (-2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
          (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀) x) ^ 2) -
        2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
          (TauCeti.h1DerivL
            (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) x) ^ 2) +
        2⁻¹ * (∫ x : ℝ, (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
            deriv V x * spatialMult L ε₁ x) *
          (TauCeti.h1ValueL
            (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) x) ^ 2) -
        ∫ x : ℝ, a x * waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀) x *
          (spatialMult L ε₁ x *
            TauCeti.h1DerivL (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)) x))
      (Set.Ici 0) t :=
  (hasDerivWithinAt_multiplierFunctional_general L ε₁ hL
    (hasDerivWithinAt_wavePos_classical a V ha hV1.isBC U₀ ht)
    (hasDerivWithinAt_waveVel_classical a V ha hV1.isBC U₀ ht)).congr_deriv
    (multiplier_deriv_cancel a V ha hV1 ε₁ hL _
      (waveSemigroup_realOperator_mem_domain a V ha hV1.isBC U₀.2 t))

/-! ### 6. Lyapunov Functional `lyapunovG` and Main Energy Estimates -/

/-- Lyapunov functional combining the spatial multiplier, virial functional with weight
`α = ε₁ / 4`, and `k` multiples of `totalEnergy`. -/
def lyapunovG (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (L ε₁ : ℝ) (hL : 0 < L) (k : ℝ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  multiplierFunctional L ε₁ hL u v + (ε₁ / 4) * virialFunctional a ha u v +
    k * totalEnergy V hV u v

theorem lyapunovG_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (L ε₁ : ℝ) (hL : 0 < L)
    (k : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    lyapunovG a V ha hV L ε₁ hL k u v =
      multiplierFunctional L ε₁ hL u v + (ε₁ / 4) * virialFunctional a ha u v +
        k * totalEnergy V hV u v := (rfl)

/-- Continuity of `lyapunovG` on `WavePhase`. -/
theorem continuous_lyapunovG (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (L ε₁ : ℝ)
    (hL : 0 < L) (k : ℝ) :
    Continuous (fun U : WavePhase ↦ lyapunovG a V ha hV L ε₁ hL k (wavePos U) (waveVel U)) := by
  rw [show (fun U : WavePhase ↦ lyapunovG a V ha hV L ε₁ hL k (wavePos U) (waveVel U)) =
      fun U ↦ multiplierFunctional L ε₁ hL (wavePos U) (waveVel U) +
        (ε₁ / 4) * virialFunctional a ha (wavePos U) (waveVel U) +
        k * totalEnergy V hV (wavePos U) (waveVel U) from
      funext fun U ↦ lyapunovG_def a V ha hV L ε₁ hL k _ _]
  exact ((continuous_multiplierFunctional L ε₁ hL).add
    (continuous_const.mul (continuous_virialFunctional a ha))).add
    (continuous_const.mul (continuous_totalEnergy V hV))

/-- Nonnegativity of `lyapunovG` on all of `H¹(ℝ) × L²(ℝ)` for sufficiently large `k`. -/
theorem lyapunovG_nonneg_of_large_k (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V) {k : ℝ}
    (hk : max 2 ((ε₁ / 4) / (ε₁ / 2) + (ε₁ / 4) * (ε₁ / 2) / min (V L) (V (-L)) + L * ε₁) ≤ k)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k u v := by
  set α : ℝ := ε₁ / 4; set ε : ℝ := ε₁ / 2; set V_L : ℝ := min (V L) (V (-L))
  have hL := ha2.L_pos; have hε₁ := ha2.eps_pos
  have hα : 0 < α := by positivity
  have hε : 0 < ε := by positivity
  have hVL : 0 < V_L := lt_min (hV1.pos L) (hV1.pos (-L))
  have hs : MeasurableSet {x : ℝ | |x| ≤ L} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hau2_int := integrable_mul_sq_of_isBC ha1.isBC (TauCeti.h1ValueL u)
  have hu2_split : ‖TauCeti.h1ValueL u‖ ^ 2 ≤
      (2 / V_L) * totalEnergy V hV1.isBC u v +
        ε₁⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) := by
    rw [← integral_sq_eq_norm_sq, ← integral_add_compl hs (integrable_sq_lp _)]
    refine add_le_add (setIntegral_abs_le_le_totalEnergy hV1 hV2 hL.le u v) ?_
    refine ((setIntegral_mono_on (integrable_sq_lp _).integrableOn
      (hau2_int.integrableOn.const_mul ε₁⁻¹) hs.compl fun x hx ↦ ?_).trans_eq
      (MeasureTheory.integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hau2_int
        (Eventually.of_forall fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _)))
        (inv_nonneg.mpr hε₁.le))
    have hax := ha2.ge_eps (not_le.mp (show ¬(|x| ≤ L) from hx)).le
    have hax1 : 1 ≤ ε₁⁻¹ * a x := by
      rw [← inv_mul_cancel₀ hε₁.ne']; exact mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr hε₁.le)
    nlinarith [sq_nonneg (TauCeti.h1ValueL u x)]
  have hvir_E : -α * inner ℝ v (TauCeti.h1ValueL u) ≤
      (α / ε + α * ε / V_L) * totalEnergy V hV1.isBC u v +
        (α * ε / (2 * ε₁)) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm v (TauCeti.h1ValueL u))
    have ham : α * (‖v‖ * ‖TauCeti.h1ValueL u‖) ≤
        (α / (2 * ε)) * ‖v‖ ^ 2 + (α * ε / 2) * ‖TauCeti.h1ValueL u‖ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * ε by positivity)
      have hsq : 0 ≤ α * (‖v‖ - ε * ‖TauCeti.h1ValueL u‖) ^ 2 := by positivity
      have hr : 2 * ε * ((α / (2 * ε)) * ‖v‖ ^ 2 + (α * ε / 2) * ‖TauCeti.h1ValueL u‖ ^ 2) =
          α * ‖v‖ ^ 2 + α * ε ^ 2 * ‖TauCeti.h1ValueL u‖ ^ 2 := by field_simp [hε.ne']
      rw [hr]; linarith
    have hvE := mul_le_mul_of_nonneg_left (norm_v_sq_le_totalEnergy V hV1.isBC u v)
      (show 0 ≤ α / (2 * ε) by positivity)
    have h1 : (α / (2 * ε)) * (2 * totalEnergy V hV1.isBC u v) =
        (α / ε) * totalEnergy V hV1.isBC u v := by field_simp [hε.ne']
    have huE := mul_le_mul_of_nonneg_left hu2_split (show 0 ≤ α * ε / 2 by positivity)
    have h2 : (α * ε / 2) * ((2 / V_L) * totalEnergy V hV1.isBC u v +
          ε₁⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2)) =
        (α * ε / V_L) * totalEnergy V hV1.isBC u v +
          (α * ε / (2 * ε₁)) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) := by
      field_simp [hVL.ne', hε₁.ne']
    linarith [mul_le_mul_of_nonneg_left hcs hα.le]
  have hmult_E : -multiplierFunctional L ε₁ hL u v ≤ (L * ε₁) * totalEnergy V hV1.isBC u v := by
    rw [multiplierFunctional_def]
    have hab := (neg_le_abs _).trans (abs_real_inner_le_norm v (spatialMultDerivL L ε₁ hL u))
    have hsm := norm_spatialMultDerivL_le hL hε₁.le u
    have hE := totalEnergy_def V hV1.isBC u v
    have ham : ‖v‖ * ‖TauCeti.h1DerivL u‖ ≤ totalEnergy V hV1.isBC u v := by
      nlinarith [sq_nonneg (‖v‖ - ‖TauCeti.h1DerivL u‖),
        sq_nonneg ‖sqrtPotentialMul V hV1.isBC u‖]
    nlinarith [mul_nonneg hL.le hε₁.le, norm_nonneg v,
      mul_le_mul_of_nonneg_left hsm (norm_nonneg v)]
  have hE_nn := totalEnergy_nonneg V hV1.isBC u v
  have ha_nn : 0 ≤ ∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _)
  have hk_thr : α / ε + α * ε / V_L + L * ε₁ ≤ k := (le_max_right _ _).trans hk
  have hcoeff_a : α * ε / (2 * ε₁) ≤ α / 2 := by
    dsimp only [α, ε]
    have : ε₁ ^ 2 / 16 ≤ ε₁ ^ 2 / 8 := by linarith [sq_nonneg ε₁]
    field_simp [hε₁.ne']; linarith
  rw [lyapunovG_def, virialFunctional_def]
  have hrw : multiplierFunctional L ε₁ hL u v +
      ε₁ / 4 * (inner ℝ v (TauCeti.h1ValueL u) +
        2⁻¹ * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2)) +
      k * totalEnergy V hV1.isBC u v =
      multiplierFunctional L ε₁ hL u v + α * inner ℝ v (TauCeti.h1ValueL u) +
        (α / 2) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) +
        k * totalEnergy V hV1.isBC u v := by dsimp only [α]; ring
  rw [hrw]; nlinarith

/-- Explicit quadratic upper bound on `|lyapunovG|` in terms of `‖u‖² + ‖v‖²`. -/
theorem abs_lyapunovG_le (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {L : ℝ} (ε₁ : ℝ)
    (hL : 0 < L) (k : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    |lyapunovG a V ha hV L ε₁ hL k u v| ≤
      (L * |ε₁| / 2 + |ε₁| / 8 + |ε₁| * ha.linftyNorm / 8 + |k| * (1 + hV.linftyNorm) / 2) *
        (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hu_val := TauCeti.norm_h1ValueL_le u
  have hu_der := TauCeti.norm_h1DerivL_le u
  have ham_uv : ‖v‖ * ‖u‖ ≤ 2⁻¹ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hmult : |multiplierFunctional L ε₁ hL u v| ≤ (L * |ε₁| / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [multiplierFunctional_def, spatialMultDerivL_def, comp_apply]
    have h1 := TauCeti.norm_lpInftyMulL2_le
      (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
      (TauCeti.h1DerivL u)
    rw [BoundedContinuousFunction.norm_toLpTop] at h1
    have h2 : ‖spatialMultBCF L ε₁ hL‖ ≤ L * |ε₁| :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
        rw [Real.norm_eq_abs, coe_spatialMultBCF, spatialMult_eq_clip hL, abs_mul]
        have hclip : |max (-L) (min x L)| ≤ L :=
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
        exact (mul_le_mul_of_nonneg_left hclip (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hsm := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hin := (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left hsm (norm_nonneg _))
    have h4 := (mul_le_mul_of_nonneg_left hu_der (norm_nonneg v)).trans ham_uv
    nlinarith [mul_nonneg hL.le (abs_nonneg ε₁)]
  have hinner_vu : |(ε₁ / 4) * inner ℝ v (TauCeti.h1ValueL u)| ≤
      (|ε₁| / 8) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := (abs_real_inner_le_norm v (TauCeti.h1ValueL u)).trans
      (mul_le_mul_of_nonneg_left hu_val (norm_nonneg _))
    nlinarith [abs_nonneg ε₁]
  have ha_u2 : |(ε₁ / 8) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2)| ≤
      (|ε₁| * ha.linftyNorm / 8) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), integral_mul_sq_eq_inner ha]
    have hcs : |inner ℝ (ha.mulL2CLM (TauCeti.h1ValueL u)) (TauCeti.h1ValueL u)| ≤
        ha.linftyNorm * ‖u‖ ^ 2 := by
      have h1 := (abs_real_inner_le_norm (ha.mulL2CLM (TauCeti.h1ValueL u))
        (TauCeti.h1ValueL u)).trans (mul_le_mul_of_nonneg_right
          (ha.norm_mulL2CLM_le (TauCeti.h1ValueL u)) (norm_nonneg (TauCeti.h1ValueL u)))
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_val 2)
        ha.linftyNorm_nonneg
      nlinarith
    exact (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg ‖v‖)) ha.linftyNorm_nonneg))
      (by positivity)).trans_eq (by ring)
  have hE_bd : |k * totalEnergy V hV u v| ≤
      (|k| * (1 + hV.linftyNorm) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (totalEnergy_nonneg V hV u v)]
    exact (mul_le_mul_of_nonneg_left (totalEnergy_le_norm_sq hV u v) (abs_nonneg _)).trans_eq
      (by ring)
  rw [show lyapunovG a V ha hV L ε₁ hL k u v =
      multiplierFunctional L ε₁ hL u v + (ε₁ / 4) * inner ℝ v (TauCeti.h1ValueL u) +
        (ε₁ / 8) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) + k * totalEnergy V hV u v by
      rw [lyapunovG_def, virialFunctional_def]; ring]
  have htri : |multiplierFunctional L ε₁ hL u v + (ε₁ / 4) * inner ℝ v (TauCeti.h1ValueL u) +
      (ε₁ / 8) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2) + k * totalEnergy V hV u v| ≤
      |multiplierFunctional L ε₁ hL u v| + |(ε₁ / 4) * inner ℝ v (TauCeti.h1ValueL u)| +
        |(ε₁ / 8) * (∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2)| +
        |k * totalEnergy V hV u v| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  linarith

/-- Existential quadratic bound on `|lyapunovG|` in terms of `‖u‖² + ‖v‖²`. -/
theorem lyapunovG_zero_le (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {L : ℝ} (ε₁ : ℝ)
    (hL : 0 < L) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (v : Lp ℝ 2 (volume : Measure ℝ)),
      |lyapunovG a V ha hV L ε₁ hL k u v| ≤ C * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let C₀ := L * |ε₁| / 2 + |ε₁| / 8 + |ε₁| * ha.linftyNorm / 8 + |k| * (1 + hV.linftyNorm) / 2
  refine ⟨max 1 C₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun u v ↦ ?_⟩
  exact (abs_lyapunovG_le a V ha hV ε₁ hL k u v).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma damping_cross_integral_le (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) {k : ℝ} (hk : 0 < k)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x)| ≤
      (L * ε₁ * k / 8) * (∫ x : ℝ, a x * (v x) ^ 2) +
        (2 * L * ε₁ * ha1.isBC.linftyNorm / k) * ‖TauCeti.h1DerivL u‖ ^ 2 := by
  have hL := ha2.L_pos; have hε₁ := ha2.eps_pos
  have hint_lhs : Integrable
      (fun x : ℝ ↦ a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x)) volume := by
    rw [show (fun x : ℝ ↦ a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x)) =
        fun x ↦ (a x * spatialMult L ε₁ x) * (v x * TauCeti.h1DerivL u x) from
        funext fun _ ↦ by ring]
    refine ((Lp.memLp v).integrable_mul (Lp.memLp (TauCeti.h1DerivL u))).bdd_mul
      (c := ha1.isBC.linftyNorm * (L * ε₁))
      ((ha1.isBC.continuous.mul (continuous_spatialMult ε₁ hL)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha1.isBC.abs_le_linftyNorm x) (abs_spatialMult_le hL hε₁.le x)
          (abs_nonneg _) ha1.isBC.linftyNorm_nonneg)
  have hint_a := integrable_mul_sq_of_isBC ha1.isBC v
  have hint_ux := integrable_sq_lp (TauCeti.h1DerivL u)
  have hpt : ∀ x : ℝ, ‖a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x)‖ ≤
      (L * ε₁ * k / 8) * (a x * (v x) ^ 2) +
        (2 * L * ε₁ * ha1.isBC.linftyNorm / k) * (TauCeti.h1DerivL u x) ^ 2 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha1.nonneg x)]
    have hsm := abs_spatialMult_le hL hε₁.le x
    have ha_bdd : a x ≤ ha1.isBC.linftyNorm :=
      (le_abs_self _).trans (ha1.isBC.abs_le_linftyNorm x)
    have h1 : a x * |v x| * (|spatialMult L ε₁ x| * |TauCeti.h1DerivL u x|) ≤
        L * ε₁ * a x * (|v x| * |TauCeti.h1DerivL u x|) := by
      have hm := mul_le_mul_of_nonneg_right hsm
        (mul_nonneg (mul_nonneg (ha1.nonneg x) (abs_nonneg (v x)))
          (abs_nonneg (TauCeti.h1DerivL u x)))
      linarith
    have h2 : L * ε₁ * a x * (|v x| * |TauCeti.h1DerivL u x|) ≤
        (L * ε₁ * k / 8) * (a x * (v x) ^ 2) +
          (2 * L * ε₁ / k) * (a x * (TauCeti.h1DerivL u x) ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 8 * k by positivity)
      have hsq : 0 ≤ L * ε₁ * a x * (k * |v x| - 4 * |TauCeti.h1DerivL u x|) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hL.le hε₁.le) (ha1.nonneg x)) (sq_nonneg _)
      have hr : 8 * k * ((L * ε₁ * k / 8) * (a x * (v x) ^ 2) +
            (2 * L * ε₁ / k) * (a x * (TauCeti.h1DerivL u x) ^ 2)) =
          L * ε₁ * a x * (k ^ 2 * |v x| ^ 2 + 16 * |TauCeti.h1DerivL u x| ^ 2) := by
        rw [sq_abs, sq_abs]; field_simp [hk.ne']; ring
      rw [hr]; linarith
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha_bdd (show 0 ≤ 2 * L * ε₁ / k by positivity))
      (sq_nonneg (TauCeti.h1DerivL u x))
    linarith [hm,
      show (2 * L * ε₁ / k) * (a x * (TauCeti.h1DerivL u x) ^ 2) =
        2 * L * ε₁ / k * a x * (TauCeti.h1DerivL u x) ^ 2 by ring,
      show 2 * L * ε₁ * ha1.isBC.linftyNorm / k * (TauCeti.h1DerivL u x) ^ 2 =
        2 * L * ε₁ / k * ha1.isBC.linftyNorm * (TauCeti.h1DerivL u x) ^ 2 by ring]
  rw [← Real.norm_eq_abs]
  refine ((MeasureTheory.norm_integral_le_integral_norm _).trans
    (integral_mono hint_lhs.norm ((hint_a.const_mul _).add (hint_ux.const_mul _))
      hpt)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hint_a.const_mul _) (hint_ux.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_sq_eq_norm_sq]

private lemma integrable_potential_virial_mul_sq {V : ℝ → ℝ} {L ε₁ : ℝ} (hL : 0 < L)
    (hε₁ : 0 ≤ ε₁) (hV1 : IsPotentialV1 V) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (deriv V x * x + V x) * cutoffPhi L ε₁ x * (w x) ^ 2) volume := by
  obtain ⟨CV, hCV⟩ := hV1.isBC.exists_abs_le
  obtain ⟨CVd, hCVd⟩ := hV1.isBC1.deriv_isBC.exists_abs_le
  rw [show (fun x : ℝ ↦ (deriv V x * x + V x) * cutoffPhi L ε₁ x * (w x) ^ 2) =
      fun x ↦ (deriv V x * spatialMult L ε₁ x + V x * cutoffPhi L ε₁ x) * (w x) ^ 2 from
      funext fun x ↦ by rw [spatialMult_def]; ring]
  refine integrable_bdd_mul_sq
    (((measurable_deriv V).mul (continuous_spatialMult ε₁ hL).measurable).add
      (hV1.isBC.continuous.measurable.mul (continuous_cutoffPhi ε₁ hL).measurable))
    (CVd * (L * ε₁) + CV * ε₁) (fun x ↦ ?_) w
  simp only [Pi.add_apply, Pi.mul_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (cutoffPhi_nonneg hL hε₁ x)]
  exact add_le_add
    (mul_le_mul (hCVd x) (abs_spatialMult_le hL hε₁ x) (abs_nonneg _)
      ((abs_nonneg _).trans (hCVd x)))
    (mul_le_mul (hCV x) (cutoffPhi_le hL hε₁ x) (cutoffPhi_nonneg hL hε₁ x)
      ((abs_nonneg _).trans (hCV x)))

private lemma potential_virial_integral_le (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, (deriv V x * x + V x) * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 ≤
      ε₁ * V 0 * max 4 (12 * L ^ 2) * ‖TauCeti.h1DerivL u‖ ^ 2 +
        (V 0 * max 4 (12 * L ^ 2) + max (V L) (V (-L))) *
          ∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2 := by
  have hL := ha2.L_pos; have hε₁ := ha2.eps_pos
  set Cstar : ℝ := max 4 (12 * L ^ 2); set V_L' : ℝ := max (V L) (V (-L))
  have hs : MeasurableSet {x : ℝ | |x| ≤ L} :=
    measurableSet_le continuous_abs.measurable measurable_const
  obtain ⟨CV, hCV⟩ := hV1.isBC.exists_abs_le
  have hint_Vphi : Integrable
      (fun x : ℝ ↦ V x * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2) volume :=
    integrable_bdd_mul_sq
      (hV1.isBC.continuous.measurable.mul (continuous_cutoffPhi ε₁ hL).measurable) (CV * ε₁)
      (fun x ↦ by
        simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (cutoffPhi_nonneg hL hε₁.le x)]
        exact mul_le_mul (hCV x) (cutoffPhi_le hL hε₁.le x) (cutoffPhi_nonneg hL hε₁.le x)
          ((abs_nonneg _).trans (hCV x)))
      (TauCeti.h1ValueL u)
  have h1 : ∫ x : ℝ, (deriv V x * x + V x) * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 ≤
      ∫ x : ℝ, V x * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 :=
    integral_mono (integrable_potential_virial_mul_sq hL hε₁.le hV1 (TauCeti.h1ValueL u))
      hint_Vphi fun x ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hV2.deriv_mul_nonpos x])
          (cutoffPhi_nonneg hL hε₁.le x)) (sq_nonneg _)
  have hin : ∫ x in {x : ℝ | |x| ≤ L}, V x * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 ≤
      ε₁ * V 0 * ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL u x) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on hint_Vphi.integrableOn
      ((integrable_sq_h1ValueL_on u _).const_mul (ε₁ * V 0)) hs fun x _ ↦
      mul_le_mul_of_nonneg_right ((mul_le_mul (potential_le_zero hV1.isBC1.differentiable hV2 x)
        (cutoffPhi_le hL hε₁.le x) (cutoffPhi_nonneg hL hε₁.le x) (hV1.pos 0).le).trans_eq
        (mul_comm _ _)) (sq_nonneg _)
  have hsub : {x : ℝ | |x| ≤ L}ᶜ ⊆ {x : ℝ | L ≤ |x|} := fun x hx ↦
    (not_le.mp (show ¬(|x| ≤ L) from hx)).le
  have hout : ∫ x in {x : ℝ | |x| ≤ L}ᶜ, V x * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 ≤
      ε₁ * V_L' * ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 := by
    have hset : ∫ x in {x : ℝ | |x| ≤ L}ᶜ, (TauCeti.h1ValueL u x) ^ 2 ≤
        ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 :=
      setIntegral_mono_set (integrable_sq_h1ValueL_on u _)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx)
    refine ((setIntegral_mono_on hint_Vphi.integrableOn
      ((integrable_sq_h1ValueL_on u _).const_mul (ε₁ * V_L')) hs.compl fun x hx ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul
          (potential_le_max_endpoints hV1.isBC1.differentiable hV2 hL.le (hsub hx))
          (cutoffPhi_le hL hε₁.le x) (cutoffPhi_nonneg hL hε₁.le x)
          (lt_of_lt_of_le (hV1.pos L) (le_max_left _ _)).le).trans_eq (mul_comm _ _))
          (sq_nonneg _)).trans_eq (MeasureTheory.integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left hset
        (mul_nonneg hε₁.le (lt_of_lt_of_le (hV1.pos L) (le_max_left _ _)).le))
  have hpoinc := mul_le_mul_of_nonneg_left (setIntegral_le_poincare_wholeLine hL u)
    (mul_nonneg hε₁.le (hV1.nonneg 0))
  have hpoinc' : ε₁ * V 0 * ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL u x) ^ 2 ≤
      ε₁ * V 0 * Cstar * ‖TauCeti.h1DerivL u‖ ^ 2 +
        ε₁ * V 0 * Cstar * ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 := by
    have hmul : ε₁ * V 0 * (Cstar * (‖TauCeti.h1DerivL u‖ ^ 2 +
        ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2)) =
        ε₁ * V 0 * Cstar * ‖TauCeti.h1DerivL u‖ ^ 2 +
          ε₁ * V 0 * Cstar * ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 := by ring
    linarith
  have ha_ext : ε₁ * ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 ≤
      ∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2 := by
    have hau2 := integrable_mul_sq_of_isBC ha1.isBC (TauCeti.h1ValueL u)
    rw [← MeasureTheory.integral_const_mul]
    exact (setIntegral_mono_on ((integrable_sq_h1ValueL_on u _).const_mul ε₁) hau2.integrableOn
      (measurableSet_le measurable_const continuous_abs.measurable) fun x hx ↦
      mul_le_mul_of_nonneg_right (ha2.ge_eps hx) (sq_nonneg _)).trans
      (setIntegral_le_integral hau2
        (Eventually.of_forall fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _)))
  have hcoeff_nn : 0 ≤ V 0 * Cstar + V_L' :=
    add_nonneg (mul_nonneg (hV1.nonneg 0) (by positivity))
      (le_trans (hV1.nonneg L) (le_max_left (V L) (V (-L))))
  have hcomb : (ε₁ * V 0 * Cstar + ε₁ * V_L') *
      ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 ≤
      (V 0 * Cstar + V_L') * ∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2 := by
    rw [show (ε₁ * V 0 * Cstar + ε₁ * V_L') *
        ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2 =
        (V 0 * Cstar + V_L') * (ε₁ * ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL u x) ^ 2) by
        ring]
    exact mul_le_mul_of_nonneg_left ha_ext hcoeff_nn
  linarith [integral_add_compl hs hint_Vphi]

private lemma gamma0_pos {V : ℝ → ℝ} {L ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    0 < ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0 := by
  set Cstar : ℝ := max 4 (12 * L ^ 2)
  have hCstar : 0 < Cstar := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [← one_div] at hV0
  have h1V0 : Cstar * V 0 < 4⁻¹ := by
    linarith [(lt_div_iff₀ (show (0 : ℝ) < 4 * Cstar by positivity)).mp hV0]
  exact (mul_pos hε₁ (sub_pos.mpr h1V0)).trans_eq (by ring)

private def lyapunovGWeightedDeriv (a V : ℝ → ℝ) (hV : IsBC V) (L ε₁ k : ℝ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  (-2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (v x) ^ 2) -
    2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
      (TauCeti.h1DerivL u x) ^ 2) +
    2⁻¹ * (∫ x : ℝ, (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
        deriv V x * spatialMult L ε₁ x) * (TauCeti.h1ValueL u x) ^ 2) -
    ∫ x : ℝ, a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x)) +
  (ε₁ / 4) * (‖v‖ ^ 2 - ‖TauCeti.h1DerivL u‖ ^ 2 - ‖sqrtPotentialMul V hV u‖ ^ 2) +
  k * -(∫ x : ℝ, a x * (v x) ^ 2) +
  (L * ε₁ * k / 8) * -(∫ x : ℝ, a x * (v x) ^ 2)

private lemma lyapunovG_deriv_le (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) {k : ℝ}
    (hk : max 2 (8 * L * ε₁ * ha1.isBC.linftyNorm /
      (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0)) ≤ k)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    lyapunovGWeightedDeriv a V hV1.isBC L ε₁ k u v ≤
      -((ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0) / 2) * totalEnergy V hV1.isBC u v +
        ((V 0 * max 4 (12 * L ^ 2) + max (V L) (V (-L))) / 2) *
          ∫ x : ℝ, a x * (TauCeti.h1ValueL u x) ^ 2 := by
  have hL := ha2.L_pos; have hε₁ := ha2.eps_pos
  set Cstar : ℝ := max 4 (12 * L ^ 2)
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set γ₀ : ℝ := ε₁ / 4 - Cstar * ε₁ * V 0
  have hγ₀_pos : 0 < γ₀ := gamma0_pos hε₁ hV0
  set η₀ : ℝ := γ₀ / 2
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : 0 < k := by linarith
  have hv2_int := integrable_sq_lp v
  have hux2_int := integrable_sq_lp (TauCeti.h1DerivL u)
  have hsum_m : Measurable (fun x : ℝ ↦ cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) := by
    rw [show (fun x : ℝ ↦ cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) =
        fun x ↦ if |x| ≤ L then ε₁ else 0 from funext (cutoffPhi_add_derivMulX_eq L ε₁)]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  have hsum_b : ∀ x : ℝ, |cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x| ≤ ε₁ := fun x ↦ by
    rw [cutoffPhi_add_derivMulX_eq]; split_ifs
    · rw [abs_of_nonneg hε₁.le]
    · simp [hε₁.le]
  have hint_v := integrable_bdd_mul_sq hsum_m ε₁ hsum_b v
  have hint_ux := integrable_bdd_mul_sq hsum_m ε₁ hsum_b (TauCeti.h1DerivL u)
  have hint_av := integrable_mul_sq_of_isBC ha1.isBC v
  have hkin_lower : (ε₁ / 8) * ‖v‖ ^ 2 ≤
      2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (v x) ^ 2) -
        (ε₁ / 4) * ‖v‖ ^ 2 + (k / 2) * (∫ x : ℝ, a x * (v x) ^ 2) := by
    have h_sub_int : Integrable
        (fun x : ℝ ↦ 2⁻¹ * ((cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (v x) ^ 2) -
          (ε₁ / 4) * (v x) ^ 2) volume :=
      (hint_v.const_mul 2⁻¹).sub (hv2_int.const_mul (ε₁ / 4))
    have hRHS : ∫ x : ℝ, (2⁻¹ * ((cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (v x) ^ 2) -
          (ε₁ / 4) * (v x) ^ 2 + (k / 2) * (a x * (v x) ^ 2)) =
        2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (v x) ^ 2) -
          (ε₁ / 4) * ‖v‖ ^ 2 + (k / 2) * (∫ x : ℝ, a x * (v x) ^ 2) := by
      rw [integral_add h_sub_int (hint_av.const_mul (k / 2)),
        integral_sub (hint_v.const_mul 2⁻¹) (hv2_int.const_mul (ε₁ / 4)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, integral_sq_eq_norm_sq]
    rw [← hRHS, ← integral_sq_eq_norm_sq v, ← MeasureTheory.integral_const_mul]
    refine integral_mono (hv2_int.const_mul (ε₁ / 8))
      (h_sub_int.add (hint_av.const_mul (k / 2))) fun x ↦ ?_
    have hpt : ε₁ / 8 ≤ 2⁻¹ * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) -
        ε₁ / 4 + (k / 2) * a x := by
      rw [cutoffPhi_add_derivMulX_eq]; split_ifs with hx
      · linarith [mul_nonneg (show 0 ≤ k / 2 by positivity) (ha1.nonneg x)]
      · nlinarith [ha2.ge_eps (not_le.mp hx).le]
    nlinarith [sq_nonneg (v x)]
  have hgrad_lower : (ε₁ / 8) * ‖TauCeti.h1DerivL u‖ ^ 2 ≤
      2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
          (TauCeti.h1DerivL u x) ^ 2) +
        (ε₁ / 4) * ‖TauCeti.h1DerivL u‖ ^ 2 := by
    have hRHS : ∫ x : ℝ, (2⁻¹ * ((cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
            (TauCeti.h1DerivL u x) ^ 2) + (ε₁ / 4) * (TauCeti.h1DerivL u x) ^ 2) =
        2⁻¹ * (∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) *
            (TauCeti.h1DerivL u x) ^ 2) + (ε₁ / 4) * ‖TauCeti.h1DerivL u‖ ^ 2 := by
      rw [integral_add (hint_ux.const_mul 2⁻¹) (hux2_int.const_mul (ε₁ / 4)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_sq_eq_norm_sq]
    rw [← hRHS, ← integral_sq_eq_norm_sq (TauCeti.h1DerivL u), ← MeasureTheory.integral_const_mul]
    refine integral_mono (hux2_int.const_mul (ε₁ / 8))
      ((hint_ux.const_mul 2⁻¹).add (hux2_int.const_mul (ε₁ / 4))) fun x ↦ ?_
    nlinarith [cutoffPhi_add_derivMulX_nonneg (L := L) hε₁.le x, sq_nonneg (TauCeti.h1DerivL u x)]
  have hpot_split : ∫ x : ℝ, (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
        deriv V x * spatialMult L ε₁ x) * (TauCeti.h1ValueL u x) ^ 2 ≤
      ∫ x : ℝ, (deriv V x * x + V x) * cutoffPhi L ε₁ x * (TauCeti.h1ValueL u x) ^ 2 := by
    obtain ⟨CV, hCV⟩ := hV1.isBC.exists_abs_le
    obtain ⟨CVd, hCVd⟩ := hV1.isBC1.deriv_isBC.exists_abs_le
    have hint1 := integrable_bdd_mul_sq ((hV1.isBC.continuous.measurable.mul hsum_m).add
        ((measurable_deriv V).mul (continuous_spatialMult ε₁ hL).measurable))
      (CV * ε₁ + CVd * (L * ε₁)) (fun x ↦ by
        simp only [Pi.add_apply, Pi.mul_apply]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hCV x) (hsum_b x) (abs_nonneg _) ((abs_nonneg _).trans (hCV x)))
          (mul_le_mul (hCVd x) (abs_spatialMult_le hL hε₁.le x) (abs_nonneg _)
            ((abs_nonneg _).trans (hCVd x)))) (TauCeti.h1ValueL u)
    refine integral_mono hint1
      (integrable_potential_virial_mul_sq hL hε₁.le hV1 (TauCeti.h1ValueL u)) fun x ↦ ?_
    rw [spatialMult_def]
    have hVphi : V x * cutoffPhiDerivMulX L ε₁ x ≤ 0 := by
      nlinarith [neg_cutoffPhiDerivMulX_nonneg hL hε₁.le x, hV1.nonneg x]
    nlinarith [hVphi, sq_nonneg (TauCeti.h1ValueL u x)]
  have hvir_bd := potential_virial_integral_le a V ha1 ha2 hV1 hV2 u
  have hcross_bd := (neg_le_abs
    (∫ x : ℝ, a x * v x * (spatialMult L ε₁ x * TauCeti.h1DerivL u x))).trans
    (damping_cross_integral_le a ha1 ha2 hk_pos u v)
  have hk_bd : 2 * L * ε₁ * ha1.isBC.linftyNorm / k ≤ γ₀ / 4 := by
    have h2 : 8 * L * ε₁ * ha1.isBC.linftyNorm ≤ k * γ₀ :=
      (div_le_iff₀ hγ₀_pos).mp ((le_max_right _ _).trans hk)
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hka_nn : 0 ≤ (k / 2) * (∫ x : ℝ, a x * (v x) ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _))
  have hη_v : η₀ * 2⁻¹ ≤ ε₁ / 8 := by
    dsimp only [η₀, γ₀]
    linarith [mul_nonneg hCstar_pos.le (mul_nonneg hε₁.le (hV1.nonneg 0))]
  have hcoeff_v := mul_le_mul_of_nonneg_right hη_v (sq_nonneg ‖v‖)
  have hcoeff_pot : η₀ * 2⁻¹ * ‖sqrtPotentialMul V hV1.isBC u‖ ^ 2 ≤
      (ε₁ / 4) * ‖sqrtPotentialMul V hV1.isBC u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hcoeff_ux : η₀ * 2⁻¹ * ‖TauCeti.h1DerivL u‖ ^ 2 ≤
      (ε₁ / 8 - Cstar * ε₁ * V 0 / 2 - 2 * L * ε₁ * ha1.isBC.linftyNorm / k) *
        ‖TauCeti.h1DerivL u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [η₀, γ₀] at *; linarith) (sq_nonneg _)
  have hE_split : η₀ * totalEnergy V hV1.isBC u v =
      η₀ * 2⁻¹ * ‖v‖ ^ 2 + η₀ * 2⁻¹ * ‖TauCeti.h1DerivL u‖ ^ 2 +
        η₀ * 2⁻¹ * ‖sqrtPotentialMul V hV1.isBC u‖ ^ 2 := by rw [totalEnergy_def]; ring
  rw [lyapunovGWeightedDeriv]; linarith

private lemma hasDerivWithinAt_lyapunovG_weighted_classical (a V : ℝ → ℝ) (ha : IsBC a)
    (hV1 : IsPotentialV1 V) {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) (k : ℝ) (U₀ : waveGeneratorDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ lyapunovG a V ha hV1.isBC L ε₁ hL k
          (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))
          (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)) +
        (L * ε₁ * k / 8) * totalEnergy V hV1.isBC
          (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator s U₀))
          (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator s U₀)))
      (lyapunovGWeightedDeriv a V hV1.isBC L ε₁ k
        (wavePos ((waveSemigroup a V ha hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha hV1.isBC).realOperator t U₀)))
      (Set.Ici 0) t := by
  have hdm := hasDerivWithinAt_multiplierFunctional_classical a V ha hV1 ε₁ hL U₀ ht
  have hdv := hasDerivWithinAt_virialFunctional_classical a V ha hV1 U₀ ht
  have hde := hasDerivWithinAt_totalEnergy_classical a V ha hV1 U₀ ht
  exact (((hdm.add (hdv.const_mul (ε₁ / 4))).add (hde.const_mul k)).add
    (hde.const_mul (L * ε₁ * k / 8))).congr
    (fun r _ ↦ by simp only [Pi.add_apply, lyapunovG_def])
    (by simp only [Pi.add_apply, lyapunovG_def])

private lemma lyapunovG_finish_real {Gt Et It init dInt G0 E0 Cd CG CE C η₀ w : ℝ}
    (hsub : Gt + w * Et - (G0 + w * E0) ≤ -η₀ * It + Cd * dInt)
    (hEt : 0 ≤ w * Et) (hG0 : G0 ≤ CG * init) (hE0 : w * E0 ≤ CE * init)
    (hC1 : CG + CE ≤ C) (hC2 : Cd ≤ C) (hinit : 0 ≤ init) (hdamp : 0 ≤ dInt) :
    Gt + η₀ * It ≤ C * (init + dInt) := by
  linarith [mul_le_mul_of_nonneg_right hC1 hinit, mul_le_mul_of_nonneg_right hC2 hdamp]

/-- Quantitative integrated Lyapunov energy estimate on classical orbits for all sufficiently
large parameters `k`. -/
theorem lyapunovG_integral_energy_le_of_large_k_classical (a V : ℝ → ℝ) (ha1 : IsDampingA1 a)
    {L ε₁ : ℝ} (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) {k : ℝ}
    (hk : max 2 (8 * L * ε₁ * ha1.isBC.linftyNorm /
      (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0)) ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U₀ : waveGeneratorDomain) {t : ℝ}, 0 ≤ t →
      lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) +
        ((ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0) / 2) *
          (∫ s in (0 : ℝ)..t,
            totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))) ≤
        C * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2 +
          ∫ s in (0 : ℝ)..t,
            ∫ x : ℝ, a x *
              (TauCeti.h1ValueL
                (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀)) x) ^ 2) := by
  have hL := ha2.L_pos; have hε₁ := ha2.eps_pos
  let Cstar : ℝ := max 4 (12 * L ^ 2)
  let η₀ : ℝ := (ε₁ / 4 - Cstar * ε₁ * V 0) / 2
  let C_G : ℝ := L * |ε₁| / 2 + |ε₁| / 8 + |ε₁| * ha1.isBC.linftyNorm / 8 +
    |k| * (1 + hV1.isBC.linftyNorm) / 2
  let C_E : ℝ := (L * ε₁ * k / 8) * ((1 + hV1.isBC.linftyNorm) / 2)
  let C_d : ℝ := (V 0 * Cstar + max (V L) (V (-L))) / 2
  let C : ℝ := max 1 (max (C_G + C_E) C_d)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun U₀ t ht ↦ ?_⟩
  let S := waveSemigroup a V ha1.isBC hV1.isBC
  have hU_cont : ContinuousOn (fun s ↦ S.realOperator s U₀) (Set.Icc 0 t) :=
    (S.realOperator_continuousOn_Ici U₀.1).mono Icc_subset_Ici_self
  have hE_cont : ContinuousOn
      (fun s ↦ totalEnergy V hV1.isBC
        (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀))) (Set.Icc 0 t) :=
    (continuous_totalEnergy V hV1.isBC).comp_continuousOn hU_cont
  have hH_cont : ContinuousOn
      (fun s ↦ lyapunovG a V ha1.isBC hV1.isBC L ε₁ hL k
          (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀)) +
        (L * ε₁ * k / 8) * totalEnergy V hV1.isBC
          (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀))) (Set.Icc 0 t) :=
    ((continuous_lyapunovG a V ha1.isBC hV1.isBC L ε₁ hL k).comp_continuousOn hU_cont).add
      (continuousOn_const.mul hE_cont)
  have hA_cont : ContinuousOn
      (fun s ↦ ∫ x : ℝ, a x * (TauCeti.h1ValueL (wavePos (S.realOperator s U₀)) x) ^ 2)
      (Set.Icc 0 t) :=
    (continuous_integral_mul_sq ha1.isBC).comp_continuousOn
      ((TauCeti.h1ValueL.comp wavePos).continuous.comp_continuousOn hU_cont)
  have hφ_cont : ContinuousOn
      (fun s ↦ -η₀ * totalEnergy V hV1.isBC
          (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀)) +
        C_d * (∫ x : ℝ, a x * (TauCeti.h1ValueL (wavePos (S.realOperator s U₀)) x) ^ 2))
      (Set.Icc 0 t) :=
    (continuousOn_const.mul hE_cont).add (continuousOn_const.mul hA_cont)
  have hsub := sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun x ↦ lyapunovGWeightedDeriv a V hV1.isBC L ε₁ k
      (wavePos (S.realOperator x U₀)) (waveVel (S.realOperator x U₀)))
    ht hH_cont
    (fun x hx ↦ (hasDerivWithinAt_lyapunovG_weighted_classical a V ha1.isBC hV1 ε₁ hL k U₀
      hx.1.le).mono (Ioi_subset_Ici hx.1.le))
    hφ_cont.integrableOn_Icc
    (fun x _ ↦ lyapunovG_deriv_le a V ha1 ha2 hV1 hV2 hV0 hk
      (wavePos (S.realOperator x U₀)) (waveVel (S.realOperator x U₀)))
  have hE_ii : IntervalIntegrable
      (fun s ↦ -η₀ * totalEnergy V hV1.isBC
        (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀))) volume 0 t :=
    (continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc ht
  have hA_ii : IntervalIntegrable
      (fun s ↦ C_d * (∫ x : ℝ, a x *
        (TauCeti.h1ValueL (wavePos (S.realOperator s U₀)) x) ^ 2)) volume 0 t :=
    (continuousOn_const.mul hA_cont).intervalIntegrable_of_Icc ht
  have hφ_int : ∫ s in (0 : ℝ)..t, (-η₀ * totalEnergy V hV1.isBC
        (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀)) +
      C_d * (∫ x : ℝ, a x * (TauCeti.h1ValueL (wavePos (S.realOperator s U₀)) x) ^ 2)) =
      -η₀ * (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
        (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀))) +
      C_d * (∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL (wavePos (S.realOperator s U₀)) x) ^ 2) := by
    rw [intervalIntegral.integral_add hE_ii hA_ii,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have h0 := S.realOperator_zero_apply U₀.1
  have hG0 : lyapunovG a V ha1.isBC hV1.isBC L ε₁ hL k
      (wavePos (S.realOperator 0 U₀)) (waveVel (S.realOperator 0 U₀)) ≤
      C_G * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2) := by
    rw [h0]
    exact (le_abs_self _).trans
      (abs_lyapunovG_le a V ha1.isBC hV1.isBC ε₁ hL k (wavePos U₀.1) (waveVel U₀.1))
  have hE0 : (L * ε₁ * k / 8) * totalEnergy V hV1.isBC
      (wavePos (S.realOperator 0 U₀)) (waveVel (S.realOperator 0 U₀)) ≤
      C_E * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2) := by
    rw [h0]
    have hmul : C_E * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2) =
        (L * ε₁ * k / 8) * (((1 + hV1.isBC.linftyNorm) / 2) *
          (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2)) := by dsimp only [C_E]; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (totalEnergy_le_norm_sq hV1.isBC _ _) (by positivity)
  exact lyapunovG_finish_real (hsub.trans_eq hφ_int)
    (mul_nonneg (by positivity) (totalEnergy_nonneg V hV1.isBC _ _)) hG0 hE0
    ((le_max_left (C_G + C_E) C_d).trans (le_max_right 1 _))
    ((le_max_right (C_G + C_E) C_d).trans (le_max_right 1 _)) (by positivity)
    (intervalIntegral.integral_nonneg ht fun s _ ↦
      integral_nonneg fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _))

/-- Integrated Lyapunov energy estimate on classical orbits under the smallness condition
`V 0 < (4 * max 4 (12 * L ^ 2))⁻¹`. -/
theorem lyapunovG_integral_energy_le_classical (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ k ≥ (2 : ℝ), ∃ η₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (U₀ : waveGeneratorDomain) {t : ℝ}, 0 ≤ t →
      lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) +
        η₀ * (∫ s in (0 : ℝ)..t,
          totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))) ≤
        C * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2 +
          ∫ s in (0 : ℝ)..t,
            ∫ x : ℝ, a x *
              (TauCeti.h1ValueL
                (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀)) x) ^ 2) := by
  have hγ₀_pos := gamma0_pos ha2.eps_pos hV0
  let k : ℝ := max 2
    (8 * L * ε₁ * ha1.isBC.linftyNorm / (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0))
  obtain ⟨C, hC_pos, hC⟩ :=
    lyapunovG_integral_energy_le_of_large_k_classical a V ha1 ha2 hV1 hV2 hV0 (k := k) le_rfl
  exact ⟨k, le_max_left _ _, (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0) / 2,
    half_pos hγ₀_pos, C, hC_pos, hC⟩

/-- Simultaneous Lyapunov nonnegativity on `H¹(ℝ) × L²(ℝ)` and integrated energy bound on
classical orbits for a single shared parameter `k ≥ 2`. -/
theorem exists_lyapunovG_nonneg_and_integral_energy_le_classical (a V : ℝ → ℝ)
    (ha1 : IsDampingA1 a) {L ε₁ : ℝ} (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V)
    (hV2 : IsPotentialV2 V) (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ k ≥ (2 : ℝ), ∃ η₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)),
        0 ≤ lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k u v) ∧
      (∀ (U₀ : waveGeneratorDomain) {t : ℝ}, 0 ≤ t →
        lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) +
          η₀ * (∫ s in (0 : ℝ)..t,
            totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))) ≤
          C * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2 +
            ∫ s in (0 : ℝ)..t,
              ∫ x : ℝ, a x *
                (TauCeti.h1ValueL
                  (wavePos
                    ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀)) x) ^ 2)) := by
  have hγ₀_pos := gamma0_pos ha2.eps_pos hV0
  let k₁ : ℝ := max 2 ((ε₁ / 4) / (ε₁ / 2) + (ε₁ / 4) * (ε₁ / 2) / min (V L) (V (-L)) + L * ε₁)
  let k₂ : ℝ := max 2
    (8 * L * ε₁ * ha1.isBC.linftyNorm / (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0))
  let k : ℝ := max k₁ k₂
  obtain ⟨C, hC_pos, hC⟩ := lyapunovG_integral_energy_le_of_large_k_classical
    a V ha1 ha2 hV1 hV2 hV0 (k := k) (le_max_right _ _)
  exact ⟨k, (le_max_left _ _).trans (le_max_left _ _),
    (ε₁ / 4 - max 4 (12 * L ^ 2) * ε₁ * V 0) / 2, half_pos hγ₀_pos, C, hC_pos,
    lyapunovG_nonneg_of_large_k a V ha1 ha2 hV1 hV2 (le_max_left _ _), hC⟩

end Papers.arxiv_2302_08114
