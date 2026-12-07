module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v2), https://arxiv.org/abs/2307.06170v2, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.Defs

import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic

/-!
# Energy Identity, Dissipativity, and Auxiliary Multiplier Derivative for the Damped Beam

This module establishes the Section 2 energy and dissipativity identities and the Section 3
auxiliary damping-multiplier derivative identity for regular weak solutions of the damped
variable-rigidity Euler--Bernoulli beam with boundary springs and dampers (`arXiv:2307.06170v2`).

## Main declarations

* `continuous_beamTotalEnergy`, `continuousOn_beamTotalEnergy`,
  `continuous_beamAuxFunctional`, `continuousOn_beamAuxFunctional`,
  `beamTotalEnergy_zero_eq`: global and `[0, T]` continuity of `E(t)` and `J(t)`, and
  identification of `E(0)` with the initial mechanical state energy.
* `hasWeakLineDerivOn_beamTotalEnergy`,
  `absolutelyContinuousOnInterval_beamTotalEnergy`,
  `ae_hasDerivAt_beamTotalEnergy`, `ae_hasDerivAt_beamTotalEnergy_beamTip`,
  `hasDerivAt_beamTotalEnergy_of_continuousOn`: weak and classical energy dissipation rate
  formulas (`dE/dt = -∫_0^ℓ μ u_t^2 dx - k_a u_{xt}(ℓ, t)^2 - k_v u_t(ℓ, t)^2`).
* `beamTotalEnergy_zero_sub_eq_dissipation_sum`,
  `beamTotalEnergy_add_viscousDissipation_eq_initial`,
  `beamTotalEnergy_add_viscousDissipation_eq`, `viscousDissipation_nonneg`,
  `rotationalDissipation_nonneg`, `translationalDissipation_nonneg`,
  `beamTotalEnergy_le_initial`, `beamTotalEnergy_le_stateEnergy`,
  `beamStateEnergy_nonneg`, `beamTotalEnergy_nonneg`: integral energy balance
  identities, nonnegativity of cumulative dissipation and mechanical energy, and monotonicity
  `E(t) ≤ E(0)`.
* `hasWeakLineDerivOn_beamAuxFunctional`,
  `absolutelyContinuousOnInterval_beamAuxFunctional`,
  `ae_hasDerivAt_beamAuxFunctional`, `beamAuxFunctional_sub_eq_integral`,
  `hasDerivAt_beamAuxFunctional_of_continuousOn`: weak, classical, and integral forms of
  the auxiliary multiplier derivative identity `dJ/dt = 2 ∫_0^ℓ ρ u_t^2 dx - 2 E(t)`.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * `Proposition 1`, eqs. `(3)`–`(5)` (`ll. 108-126`):
    `beamTotalEnergy_zero_eq`,
    `beamTotalEnergy_add_viscousDissipation_eq_initial`,
    `beamTotalEnergy_add_viscousDissipation_eq`.
  * `Proposition 2`, eq. `(7)` (`ll. 150-155`): `hasWeakLineDerivOn_beamTotalEnergy`,
    `absolutelyContinuousOnInterval_beamTotalEnergy`,
    `ae_hasDerivAt_beamTotalEnergy`, `ae_hasDerivAt_beamTotalEnergy_beamTip`,
    `hasDerivAt_beamTotalEnergy_of_continuousOn`.
  * `Corollary 1`, eqs. `(9)`–`(10)` (`ll. 174-192`):
    `beamTotalEnergy_zero_sub_eq_dissipation_sum`, `viscousDissipation_nonneg`,
    `rotationalDissipation_nonneg`, `translationalDissipation_nonneg`,
    `beamTotalEnergy_le_initial`, `beamTotalEnergy_le_stateEnergy`,
    `beamStateEnergy_nonneg`, `beamTotalEnergy_nonneg`.
  * Eqs. `(11)`–`(12)` (`ll. 199-209`): `hasWeakLineDerivOn_beamAuxFunctional`,
    `absolutelyContinuousOnInterval_beamAuxFunctional`,
    `ae_hasDerivAt_beamAuxFunctional`, `beamAuxFunctional_sub_eq_integral`,
    `hasDerivAt_beamAuxFunctional_of_continuousOn`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

section PrivateHelpers
variable {ℓ T : ℝ}

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

private lemma flip_bilinearComp_self {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Y →L[ℝ] Y →L[ℝ] ℝ} (hB : B.flip = B)
    (L : X →L[ℝ] Y) : (B.bilinearComp L L).flip = B.bilinearComp L L :=
  ContinuousLinearMap.ext fun x₁ ↦ ContinuousLinearMap.ext fun x₂ ↦ by
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.bilinearComp_apply, ← ContinuousLinearMap.flip_apply B, hB]

private lemma continuous_bilin_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {g : ℝ → V} (hg : Continuous g) :
    Continuous fun t ↦ B (g t) (g t) :=
  B.continuous₂.comp (hg.prodMk hg)

private lemma integrable_bilin_lp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (f : Lp V 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ B (f t) (f t)) (Ioo 0 T) :=
  memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp f))

private lemma hasWeakLineDerivOn_bilin_lp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hT : 0 < T) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.flip = B)
    {f f' : Lp V 2 (volume.restrict (Ioo 0 T))}
    (hf : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ B (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t))
        (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t)))
      (fun t ↦ 2 * B (f' t) (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t))) 1 := by
  have hBf' : MemLp (fun t ↦ B (f' t)) 2 (volume.restrict (Ioo 0 T)) :=
    (Lp.memLp (B.compLp f')).ae_eq (B.coeFn_compLp' f')
  have hprod := HasWeakLineDerivOn.bilin_self hB (hf.clm_comp B) (Lp.memLp f) hBf'
  refine (hprod.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [bochnerIntervalTrace_ae_eq hT hf] with t ht; rw [ht]
  · filter_upwards [bochnerIntervalTrace_ae_eq hT hf] with t ht; rw [ht]

private lemma hasWeakLineDerivOn_half_bilin_lp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (hT : 0 < T) {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.flip = B) {f f' : Lp V 2 (volume.restrict (Ioo 0 T))}
    (hf : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ 1 / 2 * B (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t))
        (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t)))
      (fun t ↦ B (f' t) (bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t))) 1 :=
  ((hasWeakLineDerivOn_bilin_lp hT hB hf).const_smul (1 / 2 : ℝ)).congr_ae_deriv <|
    Eventually.of_forall fun _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring

private def weightedL2Bilin (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ioo 0 ℓ)) 2 2).comp
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (Ioo 0 ℓ)) ∞ 2 2 φ)

private lemma weightedL2Bilin_apply_Ioo (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    weightedL2Bilin φ v₁ v₂ = ∫ x in Ioo 0 ℓ, φ x * v₁ x * v₂ x := by
  dsimp only [weightedL2Bilin]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) φ v₁] with x hx
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 φ v₁) x * v₂ x = φ x * v₁ x * v₂ x
  rw [hx]; rfl

private lemma weightedL2Bilin_apply (hℓ : 0 ≤ ℓ) (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    weightedL2Bilin φ v₁ v₂ = ∫ x in (0 : ℝ)..ℓ, φ x * v₁ x * v₂ x := by
  rw [weightedL2Bilin_apply_Ioo, integral_of_le hℓ, integral_Ioc_eq_integral_Ioo]

private lemma weightedL2Bilin_self (hℓ : 0 ≤ ℓ) (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    weightedL2Bilin φ v v = ∫ x in (0 : ℝ)..ℓ, φ x * (v x) ^ 2 := by
  rw [weightedL2Bilin_apply hℓ]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma flip_weightedL2Bilin (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    (weightedL2Bilin φ).flip = weightedL2Bilin φ :=
  ContinuousLinearMap.ext fun v₁ ↦ ContinuousLinearMap.ext fun v₂ ↦ by
    rw [ContinuousLinearMap.flip_apply, weightedL2Bilin_apply_Ioo, weightedL2Bilin_apply_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma intervalIntegrable_weightedL2 (hℓ : 0 ≤ ℓ)
    (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    IntervalIntegrable (fun x ↦ φ x * v₁ x * v₂ x) volume 0 ℓ := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ).2 (memLp_one_iff_integrable.1 ?_)
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 (Lp.memLp φ) (Lp.memLp v₁)
  exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 h1 (Lp.memLp v₂)

private lemma value_wkp_two_ae_eq_firstOrder_rep (hℓ : 0 < ℓ)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ W1p.intervalRepresentativeL hℓ (Wkp.firstOrder 1 w) (projIcc 0 ℓ hℓ.le x) := by
  rw [← Wkp.value_firstOrder]
  exact W1p.value_ae_eq_intervalRepresentativeL hℓ (Wkp.firstOrder 1 w)

private lemma memLp_top_value_wkp_two (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    MemLp (Wkp.value 2 r) ∞ (volume.restrict (Ioo 0 ℓ)) := by
  set rep := W1p.intervalRepresentativeL hℓ (Wkp.firstOrder 1 r)
  exact (memLp_top_of_bound (rep.continuous.comp continuous_projIcc).aestronglyMeasurable ‖rep‖
    (Eventually.of_forall fun x ↦ rep.norm_coe_le_norm (projIcc 0 ℓ hℓ.le x))).ae_eq
    (value_wkp_two_ae_eq_firstOrder_rep hℓ r).symm

private def wkpTwoToLpTop (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)) :=
  (memLp_top_value_wkp_two hℓ r).toLp (Wkp.value 2 r)

private def bendingBilin (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ]
      Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (weightedL2Bilin (wkpTwoToLpTop hℓ r)).bilinearComp
    (W1p.gradientL.comp (Wkp.derivW1pL 0 ℓ 2)) (W1p.gradientL.comp (Wkp.derivW1pL 0 ℓ 2))

private lemma bendingBilin_apply (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    bendingBilin hℓ r w₁ w₂ =
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w₁) x * W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w₂) x := by
  dsimp only [bendingBilin]
  rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, W1p.gradientL_apply, W1p.gradientL_apply,
    weightedL2Bilin_apply hℓ.le]
  exact intervalIntegral_congr_ae_Ioo hℓ.le
    ((memLp_top_value_wkp_two hℓ r).coeFn_toLp.mono fun x hx ↦ by
      dsimp only [wkpTwoToLpTop]; rw [hx])

private lemma bendingBilin_self (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    bendingBilin hℓ r w w =
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  rw [bendingBilin_apply hℓ]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma flip_bendingBilin (hℓ : 0 < ℓ) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    (bendingBilin hℓ r).flip = bendingBilin hℓ r :=
  flip_bilinearComp_self (flip_weightedL2Bilin _) _

private def dampingW2Bilin (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ]
      Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (weightedL2Bilin μ).bilinearComp (Wkp.valueL 2) (Wkp.valueL 2)

private lemma dampingW2Bilin_apply (hℓ : 0 ≤ ℓ) (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    dampingW2Bilin μ w₁ w₂ =
      ∫ x in (0 : ℝ)..ℓ, μ x * Wkp.value 2 w₁ x * Wkp.value 2 w₂ x := by
  dsimp only [dampingW2Bilin]
  rw [ContinuousLinearMap.bilinearComp_apply, Wkp.valueL_apply, Wkp.valueL_apply,
    weightedL2Bilin_apply hℓ]

private lemma dampingW2Bilin_self (hℓ : 0 ≤ ℓ) (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    dampingW2Bilin μ w w = ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2 := by
  rw [dampingW2Bilin_apply hℓ]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma flip_dampingW2Bilin (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    (dampingW2Bilin μ).flip = dampingW2Bilin μ :=
  flip_bilinearComp_self (flip_weightedL2Bilin _) _

private lemma flip_mul_real :
    (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
  ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a

private def rightDerivBilin (hℓ : 0 < ℓ) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ]
      Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (beamRightDerivL hℓ) (beamRightDerivL hℓ)

private lemma rightDerivBilin_apply (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    rightDerivBilin hℓ w₁ w₂ = beamRightDerivL hℓ w₁ * beamRightDerivL hℓ w₂ := rfl

private lemma flip_rightDerivBilin (hℓ : 0 < ℓ) :
    (rightDerivBilin hℓ).flip = rightDerivBilin hℓ :=
  flip_bilinearComp_self flip_mul_real _

private def rightValueBilin (hℓ : 0 < ℓ) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ]
      Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (beamRightValueL hℓ) (beamRightValueL hℓ)

private lemma rightValueBilin_apply (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    rightValueBilin hℓ w₁ w₂ = beamRightValueL hℓ w₁ * beamRightValueL hℓ w₂ := rfl

private lemma flip_rightValueBilin (hℓ : 0 < ℓ) :
    (rightValueBilin hℓ).flip = rightValueBilin hℓ :=
  flip_bilinearComp_self flip_mul_real _

private def crossStateBilin (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 × Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℝ]
      Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 × Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((weightedL2Bilin ρ).bilinearComp (Wkp.valueL 2) (.id ℝ _)).deriv₂

private lemma crossStateBilin_apply (hℓ : 0 ≤ ℓ) (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (p q : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 × Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    crossStateBilin ρ p q =
      1 / 2 * ((∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 p.1 x * q.2 x) +
        ∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 q.1 x * p.2 x) := by
  dsimp only [crossStateBilin]
  rw [smul_apply, smul_apply, ContinuousLinearMap.coe_deriv₂]
  dsimp only
  rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply,
    Wkp.valueL_apply, Wkp.valueL_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    weightedL2Bilin_apply hℓ, weightedL2Bilin_apply hℓ, smul_eq_mul]

private lemma flip_crossStateBilin (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) :
    (crossStateBilin ρ).flip = crossStateBilin ρ :=
  ContinuousLinearMap.ext fun p ↦ ContinuousLinearMap.ext fun q ↦ by
    dsimp only [crossStateBilin]
    rw [ContinuousLinearMap.flip_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      ContinuousLinearMap.coe_deriv₂, ContinuousLinearMap.coe_deriv₂]
    dsimp only
    rw [add_comm]

private lemma beamStateEnergy_eq_bilin (hℓ : 0 < ℓ)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (k_r k_d : ℝ) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r k_r k_d w v =
      1 / 2 * weightedL2Bilin ρ v v + 1 / 2 * bendingBilin hℓ r w w +
        k_r * (1 / 2 * rightDerivBilin hℓ w w) + k_d * (1 / 2 * rightValueBilin hℓ w w) := by
  have hρ_int : IntervalIntegrable (fun x ↦ ρ x * (v x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_weightedL2 hℓ.le ρ v v).congr fun _ _ ↦ by ring
  have hr_int : IntervalIntegrable
      (fun x ↦ Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) volume 0 ℓ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le]
    have htop : IntervalIntegrable
        (fun x ↦ wkpTwoToLpTop hℓ r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) volume 0 ℓ :=
      (intervalIntegrable_weightedL2 hℓ.le (wkpTwoToLpTop hℓ r)
        (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w)) (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w))).congr
        fun _ _ ↦ by ring
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).1 htop).congr
      ((memLp_top_value_wkp_two hℓ r).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [wkpTwoToLpTop]; rw [hx])
  rw [beamStateEnergy_def, intervalIntegral.integral_add hρ_int hr_int,
    weightedL2Bilin_self hℓ.le, bendingBilin_self hℓ, rightDerivBilin_apply, rightValueBilin_apply]
  ring

private lemma beamAuxState_eq_bilin (hℓ : 0 < ℓ)
    (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (k_a k_v : ℝ)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamAuxState hℓ ρ μ k_a k_v w v =
      crossStateBilin ρ (w, v) (w, v) + 1 / 2 * dampingW2Bilin μ w w +
        k_a * (1 / 2 * rightDerivBilin hℓ w w) + k_v * (1 / 2 * rightValueBilin hℓ w w) := by
  rw [beamAuxState_def, crossStateBilin_apply hℓ.le, dampingW2Bilin_self hℓ.le,
    rightDerivBilin_apply, rightValueBilin_apply]
  ring

private lemma hasWeakLineDerivOn_crossState (hℓ : 0 < ℓ) (hT : 0 < T)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1)
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ crossStateBilin ρ
        (beamDispTrace hT u u_t (projIcc 0 T hT.le t),
          beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t))
        (beamDispTrace hT u u_t (projIcc 0 T hT.le t),
          beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t)))
      (fun t ↦ (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2) +
        ∫ x in (0 : ℝ)..ℓ, ρ x * u_tt t x *
          Wkp.value 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) x) 1 := by
  let inlL := ContinuousLinearMap.inl ℝ (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
  let inrL := ContinuousLinearMap.inr ℝ (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
  have hf := hasWeakLineDerivOn_add_lp (hasWeakLineDerivOn_compLp inlL hu)
    (hasWeakLineDerivOn_compLp inrL hut)
  have htr : ∀ s : Icc 0 T,
      bochnerIntervalTrace hT (inlL.compLp ((Wkp.toW2pL 0 ℓ 2).compLp u) +
        inrL.compLp ((Wkp.valueL 2).compLp u_t)) (inlL.compLp u_t + inrL.compLp u_tt) s =
      (beamDispTrace hT u u_t s, beamVelTrace hT u_t u_tt s) := fun s ↦ by
    rw [bochnerIntervalTrace_add hT (hasWeakLineDerivOn_compLp inlL hu)
      (hasWeakLineDerivOn_compLp inrL hut), ContinuousMap.add_apply,
      bochnerIntervalTrace_compLp_apply hT inlL hu,
      bochnerIntervalTrace_compLp_apply hT inrL hut, ← beamDispTrace_def, ← beamVelTrace_def,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
      zero_add]
  have hprod := hasWeakLineDerivOn_bilin_lp hT (flip_crossStateBilin ρ) hf
  refine (hprod.congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [htr])).congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_add (inlL.compLp u_t) (inrL.compLp u_tt),
    inlL.coeFn_compLp' u_t, inrL.coeFn_compLp' u_tt,
    bochnerIntervalTrace_ae_eq hT hut, (Wkp.valueL 2).coeFn_compLp' u_t]
    with t hadd h1 h2 hvel hval
  have hf't : (inlL.compLp u_t + inrL.compLp u_tt) t = (u_t t, u_tt t) := by
    rw [hadd, Pi.add_apply, h1, h2, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hvelt : beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t) = Wkp.value 2 (u_t t) := by
    rw [beamVelTrace_def, ← hvel, hval, Wkp.valueL_apply]
  rw [hf't, htr, hvelt, crossStateBilin_apply hℓ.le]
  have h1' : ∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 (u_t t) x * Wkp.value 2 (u_t t) x =
      ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2' : ∫ x in (0 : ℝ)..ℓ,
        ρ x * Wkp.value 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) x * u_tt t x =
      ∫ x in (0 : ℝ)..ℓ,
        ρ x * u_tt t x * Wkp.value 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) x :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1', h2']; ring

private lemma integral_bendingMoment_mul_eq_of_mem_clamped (hℓ : 0 < ℓ)
    (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4)
    {v : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} (hv : v ∈ Wkp.clampedSubmodule hℓ 2) :
    ∫ x in (0 : ℝ)..ℓ,
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r w)) x * Wkp.value 2 v x =
      beamRightDerivL hℓ (beamBendingMoment hℓ r w) * beamRightValueL hℓ v -
        beamRightValueL hℓ (beamBendingMoment hℓ r w) * beamRightDerivL hℓ v +
        ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
          W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (Wkp.toW2pL 0 ℓ 2 w)) x *
          W1p.gradient (Wkp.derivW1pL 0 ℓ 2 v) x := by
  have hibp := Wkp.integral_weightedFourthDeriv_mul_eq_of_mem_clampedSubmodule hℓ r w hv
  rw [← beamBendingMoment_apply hℓ r w] at hibp
  have hL : ∫ x in (0 : ℝ)..ℓ,
      W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r w)) x * Wkp.value 2 v x =
      ∫ x in (0 : ℝ)..ℓ,
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r w)) x *
          W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 v) (projIcc 0 ℓ hℓ.le x) :=
    intervalIntegral_congr_ae_Ioo hℓ.le
      ((value_wkp_two_ae_eq_firstOrder_rep hℓ v).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Wkp.firstOrder_one])
  have hR : ∫ x in (0 : ℝ)..ℓ,
      W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 r) (projIcc 0 ℓ hℓ.le x) *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (Wkp.toW2pL 0 ℓ 2 w)) x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 v) x =
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (Wkp.toW2pL 0 ℓ 2 w)) x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 v) x :=
    intervalIntegral_congr_ae_Ioo hℓ.le
      ((value_wkp_two_ae_eq_firstOrder_rep hℓ r).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Wkp.firstOrder_one])
  rw [hL, hibp, hR, ← beamRightDerivL_apply hℓ (beamBendingMoment hℓ r w),
    ← beamRightValueL_apply hℓ v, ← beamRightValueL_apply hℓ r,
    ← beamRightValueL_apply hℓ (Wkp.secondDerivW2pL 0 ℓ 2 w),
    ← beamRightValueL_beamBendingMoment hℓ r w, ← beamRightDerivL_apply hℓ v]

private lemma ae_clamped_variational_eq {hℓ : 0 < ℓ} {hT : 0 < T}
    {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
    {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {k_r k_d k_a k_v : ℝ}
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ v ∈ Wkp.clampedSubmodule hℓ 2,
        (∫ x in (0 : ℝ)..ℓ, ρ x * u_tt t x * Wkp.value 2 v x) +
          (∫ x in (0 : ℝ)..ℓ, μ x * Wkp.value 2 (u_t t) x * Wkp.value 2 v x) +
          (∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
            W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) x *
            W1p.gradient (Wkp.derivW1pL 0 ℓ 2 v) x) +
          (k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
            k_v * beamRightValueL hℓ (u_t t)) * beamRightValueL hℓ v +
          (k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
            k_a * beamRightDerivL hℓ (u_t t)) * beamRightDerivL hℓ v = 0 := by
  obtain ⟨hu, _, _, _, _, _, hpde, hbc_rot, hbc_shear⟩ :=
    (isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol
  filter_upwards [hpde, hbc_rot, hbc_shear, bochnerIntervalTrace_ae_eq hT hu,
    (Wkp.toW2pL 0 ℓ 2).coeFn_compLp' u] with t hpde_t hrot_t hshear_t htr_t hcomp_t v hv
  have hw_eq : Wkp.toW2pL 0 ℓ 2 (u t) = beamDispTrace hT u u_t (projIcc 0 T hT.le t) := by
    rw [beamDispTrace_def, ← htr_t, hcomp_t]
  have hpde_int : ∫ x in (0 : ℝ)..ℓ,
      W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x * Wkp.value 2 v x =
      -((∫ x in (0 : ℝ)..ℓ, ρ x * u_tt t x * Wkp.value 2 v x) +
        ∫ x in (0 : ℝ)..ℓ, μ x * Wkp.value 2 (u_t t) x * Wkp.value 2 v x) := by
    have hae : (fun x ↦ W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x *
        Wkp.value 2 v x) =ᵐ[volume.restrict (Ioo 0 ℓ)]
        fun x ↦ -(ρ x * u_tt t x * Wkp.value 2 v x +
          μ x * Wkp.value 2 (u_t t) x * Wkp.value 2 v x) :=
      hpde_t.mono fun x hx ↦ by linear_combination hx * Wkp.value 2 v x
    rw [intervalIntegral_congr_ae_Ioo hℓ.le hae, intervalIntegral.integral_neg,
      intervalIntegral.integral_add (intervalIntegrable_weightedL2 hℓ.le ρ (u_tt t) (Wkp.value 2 v))
        (intervalIntegrable_weightedL2 hℓ.le μ (Wkp.value 2 (u_t t)) (Wkp.value 2 v))]
  have hibp := integral_bendingMoment_mul_eq_of_mem_clamped hℓ r (u t) hv
  rw [hw_eq, hpde_int] at hibp
  have hshear' : beamRightDerivL hℓ (beamBendingMoment hℓ r (u t)) =
      k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
        k_v * beamRightValueL hℓ (u_t t) := by linarith
  have hrot' : beamRightValueL hℓ (beamBendingMoment hℓ r (u t)) =
      -(k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
        k_a * beamRightDerivL hℓ (u_t t)) := by linarith
  rw [hshear', hrot'] at hibp
  linarith

private lemma hasDerivAt_of_hasWeakLineDerivOn_continuous_deriv (hT : 0 < T)
    {E dE g : ℝ → ℝ} (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ E dE 1)
    (hE : ContinuousOn E (Icc 0 T)) (hg : Continuous g)
    (hae : dE =ᵐ[volume.restrict (Ioo 0 T)] g) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt E (g t) t := by
  have hg_int : IntegrableOn g (Ioo 0 T) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ E g 1 := h.congr_ae_deriv hae
  refine (((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (E 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [hw.integral_eq_sub hg_int hE EventuallyEq.rfl (left_mem_Icc.2 hT.le)
    (Ioo_subset_Icc_self hs)]
  ring

private lemma integrableOn_viscous_rate (hℓ : 0 ≤ ℓ) (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2) (Ioo 0 T) :=
  (integrable_bilin_lp (dampingW2Bilin μ) u_t).congr
    (Eventually.of_forall fun t ↦ dampingW2Bilin_self hℓ μ (u_t t))

private lemma integrableOn_rotational_rate (hℓ : 0 < ℓ) (k_a : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ k_a * (beamRightDerivL hℓ (u_t t)) ^ 2) (Ioo 0 T) :=
  ((integrable_bilin_lp (rightDerivBilin hℓ) u_t).const_mul k_a).congr
    (Eventually.of_forall fun t ↦ by dsimp only; rw [rightDerivBilin_apply, sq])

private lemma integrableOn_translational_rate (hℓ : 0 < ℓ) (k_v : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ k_v * (beamRightValueL hℓ (u_t t)) ^ 2) (Ioo 0 T) :=
  ((integrable_bilin_lp (rightValueBilin hℓ) u_t).const_mul k_v).congr
    (Eventually.of_forall fun t ↦ by dsimp only; rw [rightValueBilin_apply, sq])

end PrivateHelpers

/-! ### Section 1: Continuity of total energy and auxiliary functional -/

section Continuity
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))

/-- The total mechanical energy curve `t ↦ beamTotalEnergy ... t` is globally continuous on `ℝ`. -/
theorem continuous_beamTotalEnergy (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    Continuous (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) := by
  have hw := (beamDispTrace hT u u_t).continuous.comp (continuous_projIcc (h := hT.le))
  have hv := (beamVelTrace hT u_t u_tt).continuous.comp (continuous_projIcc (h := hT.le))
  have hEq : beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt = fun t ↦
      1 / 2 * weightedL2Bilin ρ (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t))
          (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t)) +
        1 / 2 * bendingBilin hℓ r (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
        k_r * (1 / 2 * rightDerivBilin hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) +
        k_d * (1 / 2 * rightValueBilin hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) := by
    ext t; rw [beamTotalEnergy_def, beamStateEnergy_eq_bilin]
  rw [hEq]
  exact (((continuous_const.mul (continuous_bilin_diag (weightedL2Bilin ρ) hv)).add
    (continuous_const.mul (continuous_bilin_diag (bendingBilin hℓ r) hw))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_bilin_diag (rightDerivBilin hℓ) hw)))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_bilin_diag (rightValueBilin hℓ) hw)))

/-- Continuity of `beamTotalEnergy` on `[0, T]`. -/
theorem continuousOn_beamTotalEnergy (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) (Icc 0 T) :=
  (continuous_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt).continuousOn

/-- The auxiliary damping multiplier curve `t ↦ beamAuxFunctional ... t` is globally continuous
on `ℝ`. -/
theorem continuous_beamAuxFunctional (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (k_a k_v : ℝ)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    Continuous (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt) := by
  have hw := (beamDispTrace hT u u_t).continuous.comp (continuous_projIcc (h := hT.le))
  have hv := (beamVelTrace hT u_t u_tt).continuous.comp (continuous_projIcc (h := hT.le))
  have hEq : beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt = fun t ↦
      crossStateBilin ρ
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t),
            beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t),
            beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t)) +
        1 / 2 * dampingW2Bilin μ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
        k_a * (1 / 2 * rightDerivBilin hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) +
        k_v * (1 / 2 * rightValueBilin hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
          (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) := by
    ext t; rw [beamAuxFunctional_def, beamAuxState_eq_bilin]
  rw [hEq]
  exact (((continuous_bilin_diag (crossStateBilin ρ) (hw.prodMk hv)).add
    (continuous_const.mul (continuous_bilin_diag (dampingW2Bilin μ) hw))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_bilin_diag (rightDerivBilin hℓ) hw)))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_bilin_diag (rightValueBilin hℓ) hw)))

/-- Continuity of `beamAuxFunctional` on `[0, T]`. -/
theorem continuousOn_beamAuxFunctional (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (k_a k_v : ℝ)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt) (Icc 0 T) :=
  (continuous_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt).continuousOn

end Continuity

/-! ### Section 2: Nonnegativity of dissipation and mechanical energy -/

section Nonnegativity
variable {ℓ T : ℝ}

/-- Nonnegativity of cumulative viscous damping dissipation for `0 ≤ ℓ`, `μ ≥ 0` a.e. on `(0, ℓ)`,
and `0 ≤ t`. -/
theorem viscousDissipation_nonneg (hℓ : 0 ≤ ℓ) {μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ viscousDissipation μ u_t t := by
  rw [viscousDissipation_def]
  refine intervalIntegral.integral_nonneg ht fun _ _ ↦ ?_
  rw [integral_of_le hℓ, integral_Ioc_eq_integral_Ioo]
  exact integral_nonneg_of_ae (hμ.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))

/-- Nonnegativity of cumulative rotational boundary dissipation for `0 ≤ k_a` and `0 ≤ t`. -/
theorem rotationalDissipation_nonneg (hℓ : 0 < ℓ) {k_a : ℝ} (hka : 0 ≤ k_a)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rotationalDissipation hℓ k_a u_t t := by
  rw [rotationalDissipation_def]
  exact mul_nonneg hka (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of cumulative translational boundary dissipation for `0 ≤ k_v` and `0 ≤ t`. -/
theorem translationalDissipation_nonneg (hℓ : 0 < ℓ) {k_v : ℝ} (hkv : 0 ≤ k_v)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ translationalDissipation hℓ k_v u_t t := by
  rw [translationalDissipation_def]
  exact mul_nonneg hkv (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the instantaneous mechanical state energy under `ρ ≥ 0` a.e., `r ≥ 0` a.e.,
`k_r ≥ 0`, and `k_d ≥ 0`. -/
theorem beamStateEnergy_nonneg (hℓ : 0 < ℓ) {ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
    {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {k_r k_d : ℝ}
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ Wkp.value 2 r x)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    0 ≤ beamStateEnergy hℓ ρ r k_r k_d w v := by
  rw [beamStateEnergy_def, integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  have hint : 0 ≤ ∫ x in Ioo 0 ℓ,
      (ρ x * (v x) ^ 2 + Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hρ, hr] with _ hρx hrx; positivity
  have h1 : 0 ≤ 1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 := by positivity
  have h2 : 0 ≤ 1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2 := by positivity
  linarith

/-- Nonnegativity of `beamTotalEnergy` at every `t : ℝ` under `ρ ≥ 0` a.e., `r ≥ 0` a.e.,
`k_r ≥ 0`, and `k_d ≥ 0`. -/
theorem beamTotalEnergy_nonneg (hℓ : 0 < ℓ) (hT : 0 < T)
    {ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
    {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {k_r k_d : ℝ}
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ Wkp.value 2 r x)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    0 ≤ beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t := by
  rw [beamTotalEnergy_def]
  exact beamStateEnergy_nonneg hℓ hρ hr hkr hkd _ _

end Nonnegativity

/-! ### Section 3: Energy balance, dissipativity, and auxiliary derivative along solutions -/

section SolutionIdentities
variable {ℓ T : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T}
  {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
  {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {k_r k_d k_a k_v : ℝ}
  {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
  {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}

/-- For any regular weak solution with initial data `(u₀, u₁)`, the initial value of the total
energy curve `beamTotalEnergy ... 0` equals `beamStateEnergy hℓ ρ r k_r k_d u₀ u₁`. -/
theorem beamTotalEnergy_zero_eq
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 = beamStateEnergy hℓ ρ r k_r k_d u₀ u₁ := by
  obtain ⟨_, _, _, _, hu0, hu1, _, _, _⟩ :=
    (isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol
  rw [beamTotalEnergy_zero, hu0, hu1]

/-- **Weak energy dissipation rate.** For any regular weak solution on `(0, T)`, the total energy
`beamTotalEnergy` has weak first derivative
`t ↦ -(∫_0^ℓ μ u_t^2 dx) - k_a u_{xt}(ℓ, t)^2 - k_v u_t(ℓ, t)^2` on `(0, T)`. -/
theorem hasWeakLineDerivOn_beamTotalEnergy
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt)
      (fun t ↦ -(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2) -
        k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 -
        k_v * (beamRightValueL hℓ (u_t t)) ^ 2) 1 := by
  obtain ⟨hu, hut, hut_clamp, _, _, _, _, _, _⟩ :=
    (isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol
  have hkin := hasWeakLineDerivOn_half_bilin_lp hT (flip_weightedL2Bilin ρ) hut
  have hbend := hasWeakLineDerivOn_half_bilin_lp hT (flip_bendingBilin hℓ r) hu
  have hrot := (hasWeakLineDerivOn_half_bilin_lp hT (flip_rightDerivBilin hℓ) hu).const_smul k_r
  have hval := (hasWeakLineDerivOn_half_bilin_lp hT (flip_rightValueBilin hℓ) hu).const_smul k_d
  refine ((((hkin.add hbend).add hrot).add hval).congr_ae
    (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← beamVelTrace_def, ← beamDispTrace_def, beamTotalEnergy_def, beamStateEnergy_eq_bilin]
  · filter_upwards [ae_clamped_variational_eq hsol, hut_clamp, bochnerIntervalTrace_ae_eq hT hut,
      (Wkp.valueL 2).coeFn_compLp' u_t] with t hvar hut_cl hvel_tr hval_t
    have hv := hvar (u_t t) hut_cl
    have hvel_eq : beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t) = Wkp.value 2 (u_t t) := by
      rw [beamVelTrace_def, ← hvel_tr, hval_t, Wkp.valueL_apply]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← beamVelTrace_def, ← beamDispTrace_def, hvel_eq, weightedL2Bilin_apply hℓ.le,
      bendingBilin_apply hℓ, rightDerivBilin_apply, rightValueBilin_apply]
    have hbend_comm : ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (u_t t)) x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) x =
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (u_t t)) x :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hμ_sq : ∫ x in (0 : ℝ)..ℓ, μ x * Wkp.value 2 (u_t t) x * Wkp.value 2 (u_t t) x =
        ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hbend_comm]; rw [hμ_sq] at hv; linarith

/-- For any regular weak solution, `beamTotalEnergy` is absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_beamTotalEnergy
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    AbsolutelyContinuousOnInterval (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) 0 T :=
  (hasWeakLineDerivOn_beamTotalEnergy hsol).absolutelyContinuousOnInterval
    ((((integrableOn_viscous_rate hℓ.le μ u_t).neg).sub
      (integrableOn_rotational_rate hℓ k_a u_t)).sub
      (integrableOn_translational_rate hℓ k_v u_t))
    (continuousOn_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) EventuallyEq.rfl hT.le

/-- **Almost-everywhere classical energy dissipation rate.** For any regular weak solution,
`beamTotalEnergy` has classical derivative
`-(∫_0^ℓ μ u_t^2 dx) - k_a (u_t'(ℓ))^2 - k_v (u_t(ℓ))^2` at almost every `t ∈ (0, T)`. -/
theorem ae_hasDerivAt_beamTotalEnergy
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt)
        (-(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2) -
          k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 -
          k_v * (beamRightValueL hℓ (u_t t)) ^ 2) t := by
  filter_upwards [(hasWeakLineDerivOn_beamTotalEnergy hsol).ae_hasDerivAt
    (continuous_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt).continuousOn
    EventuallyEq.rfl hT.le] with t ht hmem
  exact ht (uIoc_of_le hT.le ▸ ⟨hmem.1, hmem.2.le⟩)

/-- Almost-everywhere classical energy dissipation rate expressed in terms of the boundary tip
traces `beamTipAngVel` and `beamTipVel` on `(0, T)`. -/
theorem ae_hasDerivAt_beamTotalEnergy_beamTip
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt)
        (-(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2) -
          k_a * (beamTipAngVel hℓ hT u u_t t) ^ 2 -
          k_v * (beamTipVel hℓ hT u u_t t) ^ 2) t := by
  obtain ⟨hu, _, _, _, _, _, _, _, _⟩ :=
    (isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol
  filter_upwards [ae_hasDerivAt_beamTotalEnergy hsol,
    (ae_restrict_iff' measurableSet_Ioo).1 (beamTipAngVel_ae_eq hℓ hT hu),
    (ae_restrict_iff' measurableSet_Ioo).1 (beamTipVel_ae_eq hℓ hT hu)] with t hd ha hv ht
  rw [ha ht, hv ht]; exact hd ht

/-- **Pointwise classical energy dissipation rate under `C([0, T], W^{2,2})` velocity regularity.**
If `u_t` agrees almost everywhere on `(0, T)` with a continuous curve
`v₂ : C(Icc 0 T, W^{2,2}(0, ℓ))`, then `beamTotalEnergy` is classically differentiable at every
`t ∈ (0, T)` with exact derivative given by evaluating the damping quadratic form along `v₂`. -/
theorem hasDerivAt_beamTotalEnergy_of_continuousOn
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ v₂ (projIcc 0 T hT.le t))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt)
      (-(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (v₂ ⟨t, Ioo_subset_Icc_self ht⟩) x) ^ 2) -
        k_a * (beamRightDerivL hℓ (v₂ ⟨t, Ioo_subset_Icc_self ht⟩)) ^ 2 -
        k_v * (beamRightValueL hℓ (v₂ ⟨t, Ioo_subset_Icc_self ht⟩)) ^ 2) t := by
  have hw_cont := v₂.continuous.comp (continuous_projIcc (h := hT.le))
  set g : ℝ → ℝ := fun s ↦
    -(dampingW2Bilin μ (v₂ (projIcc 0 T hT.le s)) (v₂ (projIcc 0 T hT.le s))) -
      k_a * rightDerivBilin hℓ (v₂ (projIcc 0 T hT.le s)) (v₂ (projIcc 0 T hT.le s)) -
      k_v * rightValueBilin hℓ (v₂ (projIcc 0 T hT.le s)) (v₂ (projIcc 0 T hT.le s))
  have hg_cont : Continuous g :=
    (((continuous_bilin_diag (dampingW2Bilin μ) hw_cont).neg).sub
      (continuous_const.mul (continuous_bilin_diag (rightDerivBilin hℓ) hw_cont))).sub
      (continuous_const.mul (continuous_bilin_diag (rightValueBilin hℓ) hw_cont))
  have hae : (fun s ↦ -(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t s) x) ^ 2) -
      k_a * (beamRightDerivL hℓ (u_t s)) ^ 2 -
      k_v * (beamRightValueL hℓ (u_t s)) ^ 2) =ᵐ[volume.restrict (Ioo 0 T)] g :=
    hv₂.mono fun s hs ↦ by
      dsimp only [g]
      rw [hs, dampingW2Bilin_self hℓ.le, rightDerivBilin_apply, rightValueBilin_apply, sq, sq]
  have hd := hasDerivAt_of_hasWeakLineDerivOn_continuous_deriv hT
    (hasWeakLineDerivOn_beamTotalEnergy hsol)
    (continuousOn_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) hg_cont hae ht
  dsimp only [g] at hd
  rwa [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht), dampingW2Bilin_self hℓ.le,
    rightDerivBilin_apply, rightValueBilin_apply, ← sq, ← sq] at hd

/-- **Cumulative energy dissipation identity.** For any regular weak solution and every
`t ∈ [0, T]`, the total energy drop `E(0) - E(t)` equals the sum of cumulative viscous,
rotational boundary, and translational boundary dissipations. -/
theorem beamTotalEnergy_zero_sub_eq_dissipation_sum
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 -
        beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t =
      viscousDissipation μ u_t t + rotationalDissipation hℓ k_a u_t t +
        translationalDissipation hℓ k_v u_t t := by
  have hv_Ioo := integrableOn_viscous_rate hℓ.le μ u_t
  have hr_Ioo := integrableOn_rotational_rate hℓ k_a u_t
  have ht_Ioo := integrableOn_translational_rate hℓ k_v u_t
  have hftc := (hasWeakLineDerivOn_beamTotalEnergy hsol).integral_eq_sub
    (((hv_Ioo.neg).sub hr_Ioo).sub ht_Ioo)
    (continuousOn_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt) EventuallyEq.rfl
    (left_mem_Icc.2 hT.le) ht
  have hv_int : IntervalIntegrable
      (fun τ ↦ ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t τ) x) ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (hv_Ioo.mono_set (Ioo_subset_Ioo_right ht.2))
  have hnv_int : IntervalIntegrable
      (fun τ ↦ -∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t τ) x) ^ 2) volume 0 t := hv_int.neg
  have hr_int : IntervalIntegrable
      (fun τ ↦ k_a * (beamRightDerivL hℓ (u_t τ)) ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (hr_Ioo.mono_set (Ioo_subset_Ioo_right ht.2))
  have ht_int : IntervalIntegrable
      (fun τ ↦ k_v * (beamRightValueL hℓ (u_t τ)) ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (ht_Ioo.mono_set (Ioo_subset_Ioo_right ht.2))
  have h12_int : IntervalIntegrable
      (fun τ ↦ -(∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t τ) x) ^ 2) -
        k_a * (beamRightDerivL hℓ (u_t τ)) ^ 2) volume 0 t := hnv_int.sub hr_int
  rw [intervalIntegral.integral_sub h12_int ht_int, intervalIntegral.integral_sub hnv_int hr_int,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← viscousDissipation_def, ← rotationalDissipation_def,
    ← translationalDissipation_def] at hftc
  linarith

/-- **Energy balance identity relative to `E(0)`.** For any regular weak solution and every
`t ∈ [0, T]`, `E(t) + 𝔧_μ(t) = E(0) - 𝔧_a(t) - 𝔧_v(t)`. -/
theorem beamTotalEnergy_add_viscousDissipation_eq_initial
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t + viscousDissipation μ u_t t =
      beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 -
        rotationalDissipation hℓ k_a u_t t - translationalDissipation hℓ k_v u_t t := by
  linarith [beamTotalEnergy_zero_sub_eq_dissipation_sum hsol ht]

/-- **Energy balance identity in terms of initial data `(u₀, u₁)`.** For any regular weak
solution and every `t ∈ [0, T]`, `E(t) + 𝔧_μ(t)` equals the initial state energy
`beamStateEnergy hℓ ρ r k_r k_d u₀ u₁` minus the cumulative boundary dissipations. -/
theorem beamTotalEnergy_add_viscousDissipation_eq
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t + viscousDissipation μ u_t t =
      beamStateEnergy hℓ ρ r k_r k_d u₀ u₁ -
        rotationalDissipation hℓ k_a u_t t - translationalDissipation hℓ k_v u_t t := by
  rw [beamTotalEnergy_add_viscousDissipation_eq_initial hsol ht, beamTotalEnergy_zero_eq hsol]

/-- **Weak derivative identity for the auxiliary multiplier functional.** For any regular weak
solution on `(0, T)`, `beamAuxFunctional` has weak first derivative
`t ↦ 2 * ∫_0^ℓ ρ u_t^2 dx - 2 * E(t)` on `(0, T)`. -/
theorem hasWeakLineDerivOn_beamAuxFunctional
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt)
      (fun t ↦ 2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2) -
        2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t) 1 := by
  obtain ⟨hu, hut, _, hu_clamp, _, _, _, _, _⟩ :=
    (isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol
  have hcross := hasWeakLineDerivOn_crossState hℓ hT ρ hu hut
  have hdamp := hasWeakLineDerivOn_half_bilin_lp hT (flip_dampingW2Bilin μ) hu
  have hrot := (hasWeakLineDerivOn_half_bilin_lp hT (flip_rightDerivBilin hℓ) hu).const_smul k_a
  have hval := (hasWeakLineDerivOn_half_bilin_lp hT (flip_rightValueBilin hℓ) hu).const_smul k_v
  refine ((((hcross.add hdamp).add hrot).add hval).congr_ae
    (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← beamDispTrace_def, beamAuxFunctional_def, beamAuxState_eq_bilin]
  · filter_upwards [ae_clamped_variational_eq hsol, bochnerIntervalTrace_ae_eq hT hut,
      (Wkp.valueL 2).coeFn_compLp' u_t] with t hvar hvel_tr hval_t
    set w_tr := beamDispTrace hT u u_t (projIcc 0 T hT.le t)
    have hv := hvar w_tr (hu_clamp (projIcc 0 T hT.le t))
    have hvel_eq : beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t) = Wkp.value 2 (u_t t) := by
      rw [beamVelTrace_def, ← hvel_tr, hval_t, Wkp.valueL_apply]
    have hE_eq : beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t =
        1 / 2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2) +
          1 / 2 * (∫ x in (0 : ℝ)..ℓ,
            Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w_tr) x) ^ 2) +
          1 / 2 * k_r * (beamRightDerivL hℓ w_tr) ^ 2 +
          1 / 2 * k_d * (beamRightValueL hℓ w_tr) ^ 2 := by
      rw [beamTotalEnergy_def, beamStateEnergy_eq_bilin, hvel_eq, weightedL2Bilin_self hℓ.le,
        bendingBilin_self hℓ, rightDerivBilin_apply, rightValueBilin_apply]
      ring
    have hbend_sq : ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w_tr) x *
        W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w_tr) x =
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w_tr) x) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hbend_sq] at hv
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← beamDispTrace_def, dampingW2Bilin_apply hℓ.le, rightDerivBilin_apply,
      rightValueBilin_apply, hE_eq]
    linarith

private lemma integrableOn_aux_deriv (hℓ : 0 < ℓ) (hT : 0 < T)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn
      (fun t ↦ 2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2) -
        2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t) (Ioo 0 T) :=
  ((integrableOn_viscous_rate hℓ.le ρ u_t).const_mul 2).sub
    ((((continuousOn_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self).const_mul 2)

/-- For any regular weak solution, `beamAuxFunctional` is absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_beamAuxFunctional
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    AbsolutelyContinuousOnInterval (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt) 0 T :=
  (hasWeakLineDerivOn_beamAuxFunctional hsol).absolutelyContinuousOnInterval
    (integrableOn_aux_deriv hℓ hT ρ r k_r k_d u u_t u_tt)
    (continuousOn_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt) EventuallyEq.rfl hT.le

/-- **Almost-everywhere classical derivative of `beamAuxFunctional`.** For any regular weak
solution, `beamAuxFunctional` has classical derivative
`2 * ∫_0^ℓ ρ u_t^2 dx - 2 * E(t)` at almost every `t ∈ (0, T)`. -/
theorem ae_hasDerivAt_beamAuxFunctional
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt)
        (2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2) -
          2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t) t := by
  filter_upwards [(hasWeakLineDerivOn_beamAuxFunctional hsol).ae_hasDerivAt
    (continuous_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt).continuousOn
    EventuallyEq.rfl hT.le] with t ht hmem
  exact ht (uIoc_of_le hT.le ▸ ⟨hmem.1, hmem.2.le⟩)

/-- Fundamental theorem of calculus for `beamAuxFunctional` between any two times `s, t ∈ [0, T]`
along a regular weak solution. -/
theorem beamAuxFunctional_sub_eq_integral
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t -
        beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt s =
      ∫ τ in s..t, (2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t τ) x) ^ 2) -
        2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt τ) :=
  ((hasWeakLineDerivOn_beamAuxFunctional hsol).integral_eq_sub
    (integrableOn_aux_deriv hℓ hT ρ r k_r k_d u u_t u_tt)
    (continuousOn_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt)
    EventuallyEq.rfl hs ht).symm

/-- **Pointwise classical derivative of `beamAuxFunctional` under `C([0, T], W^{2,2})` velocity
regularity.** If `u_t` agrees almost everywhere on `(0, T)` with a continuous curve
`v₂ : C(Icc 0 T, W^{2,2}(0, ℓ))`, then `beamAuxFunctional` is classically differentiable at every
`t ∈ (0, T)` with derivative `2 * ∫_0^ℓ ρ (v₂(t))^2 dx - 2 * E(t)`. -/
theorem hasDerivAt_beamAuxFunctional_of_continuousOn
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ v₂ (projIcc 0 T hT.le t))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt)
      (2 * (∫ x in (0 : ℝ)..ℓ,
          ρ x * (Wkp.value 2 (v₂ ⟨t, Ioo_subset_Icc_self ht⟩) x) ^ 2) -
        2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t) t := by
  have hw_cont := v₂.continuous.comp (continuous_projIcc (h := hT.le))
  set g : ℝ → ℝ := fun s ↦
    2 * dampingW2Bilin ρ (v₂ (projIcc 0 T hT.le s)) (v₂ (projIcc 0 T hT.le s)) -
      2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt s
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_bilin_diag (dampingW2Bilin ρ) hw_cont)).sub
      (continuous_const.mul (continuous_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt))
  have hae : (fun s ↦ 2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t s) x) ^ 2) -
      2 * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt s) =ᵐ[volume.restrict (Ioo 0 T)] g :=
    hv₂.mono fun s hs ↦ by dsimp only [g]; rw [hs, dampingW2Bilin_self hℓ.le]
  have hd := hasDerivAt_of_hasWeakLineDerivOn_continuous_deriv hT
    (hasWeakLineDerivOn_beamAuxFunctional hsol)
    (continuousOn_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt) hg_cont hae ht
  dsimp only [g] at hd
  rwa [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht), dampingW2Bilin_self hℓ.le] at hd

/-- **Energy dissipativity (`E(t) ≤ E(0)`).** Under nonnegative viscous damping `μ ≥ 0` a.e. on
`(0, ℓ)` and nonnegative boundary dampers `k_a ≥ 0`, `k_v ≥ 0`, the total energy of any regular
weak solution is bounded above by its initial value at every `t ∈ [0, T]`. -/
theorem beamTotalEnergy_le_initial
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
      beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 := by
  linarith [beamTotalEnergy_zero_sub_eq_dissipation_sum hsol ht,
    viscousDissipation_nonneg hℓ.le hμ u_t ht.1,
    rotationalDissipation_nonneg hℓ hka u_t ht.1,
    translationalDissipation_nonneg hℓ hkv u_t ht.1]

/-- Under nonnegative damping parameters `μ ≥ 0` a.e., `k_a ≥ 0`, `k_v ≥ 0`, the total energy at
any `t ∈ [0, T]` is bounded above by `beamStateEnergy hℓ ρ r k_r k_d u₀ u₁`. -/
theorem beamTotalEnergy_le_stateEnergy
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
      beamStateEnergy hℓ ρ r k_r k_d u₀ u₁ := by
  rw [← beamTotalEnergy_zero_eq hsol]
  exact beamTotalEnergy_le_initial hsol hμ hka hkv ht

end SolutionIdentities

end Papers.arxiv_2307_06170
end
