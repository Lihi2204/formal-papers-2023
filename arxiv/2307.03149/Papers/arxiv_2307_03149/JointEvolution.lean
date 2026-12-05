module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03149.SelfForceDecay
public import Papers.arxiv_2307_03149.SourceFlux
public import Papers.arxiv_2307_03149.WorldlineLift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Field–Particle Evolution: Well-Posedness and Asymptotic Rest

Formalizes the main theorems of Frolov, Leigh, and Tahvildar-Zadeh, *Joint evolution of a
Lorentz-covariant massless scalar field and its point-charge source in one space dimension*
(arXiv:2307.03149):

1. **Joint IVP predicates**: `IsCoordJointIVPSolution` (`\label{Joint 1}`–`\label{Joint 3}`) and
   `IsProperJointIVPSolution` (`\label{Intro Scalar IVP}`–`\label{Intro Charge IVP}`).
2. **Bridges & Porism 3.1**: `isJointIntegralSolution_of_isCoordJointIVPSolution`,
   `isCoordJointIVPSolution_of_isProperJointIVPSolution`, `porism_joint_ivp_from_integral`.
3. **Global well-posedness**: `theorem_global_wellposedness` and
   `theorem_intro_global_wellposedness`.
4. **Asymptotic stability & witness**: `lemma_displacement_divergence`,
   `corollary_external_force_vanish`, `theorem_asymptotic_rest`,
   `theorem_intro_asymptotic_rest`, `exists_moving_radiation_to_rest_witness`.

## Source correspondence

* `FLTZ_joint_evol_final.tex`: Intro (`\label{Intro Scalar IVP}`, unnumbered Theorem 2), Sec.
  3.1–3.2
  (`\label{Joint 1}`–`\label{Joint 3}`, Porism after `\label{Global Int}`),
  Sec. 4.1.

## Formalization Notes

None in this module (Section 4.1 errata are formalized in `SelfForceDecay.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Joint Initial Value Problem Predicates -/

/-- Global forward-time solution `(z, p, U)` of the coordinate-time joint IVP with `z(0) = (0,
0)`, `p(0) = 0`, continuous weak field
`U`, and proper-time worldline `z`. -/
def IsCoordJointIVPSolution (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (p : ℝ → ℝ)
    (U : ℝ × ℝ → ℝ) : Prop :=
  IsProperTimeWorldline z ∧ (z 0).2 = 0 ∧ p 0 = 0 ∧
    ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    IsPointSourceWaveCauchySolution a z U (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ ∧
    (∀ x₀ : ℝ, 0 ≤ x₀ → HasDerivWithinAt (worldlineSpace z)
      (p x₀ / Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2))
      (Set.Ici 0) x₀) ∧
    (∀ x₀ : ℝ, 0 ≤ x₀ → HasDerivWithinAt p (-(a ^ 2 / 2) *
        (p x₀ / Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2)) +
      a * (dynamicalMass m_bare a U (worldlineSpace z) x₀ /
          Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2)) *
        partialSpace (freeWave V₀ V₁) (x₀, worldlineSpace z x₀)) (Set.Ici 0) x₀)

/-- Definitional unfolding of `IsCoordJointIVPSolution`. -/
theorem isCoordJointIVPSolution_iff (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (p : ℝ → ℝ) (U : ℝ × ℝ → ℝ) :
    IsCoordJointIVPSolution m_bare a V₀ V₁ z p U ↔
      IsProperTimeWorldline z ∧ (z 0).2 = 0 ∧ p 0 = 0 ∧
        ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        IsPointSourceWaveCauchySolution a z U (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ ∧
        (∀ x₀ : ℝ, 0 ≤ x₀ → HasDerivWithinAt (worldlineSpace z)
          (p x₀ / Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2))
          (Set.Ici 0) x₀) ∧
        (∀ x₀ : ℝ, 0 ≤ x₀ → HasDerivWithinAt p (-(a ^ 2 / 2) *
            (p x₀ / Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2)) +
          a * (dynamicalMass m_bare a U (worldlineSpace z) x₀ /
              Real.sqrt (dynamicalMass m_bare a U (worldlineSpace z) x₀ ^ 2 + p x₀ ^ 2)) *
            partialSpace (freeWave V₀ V₁) (x₀, worldlineSpace z x₀))
          (Set.Ici 0) x₀) := Iff.rfl

/-- Global proper-time solution `(z, U)` of the joint IVP via weak wave solvability and tubular
energy-momentum conservation. -/
def IsProperJointIVPSolution (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (U : ℝ × ℝ → ℝ) : Prop :=
  IsProperTimeWorldline z ∧ (z 0).2 = 0 ∧ deriv z 0 = (1, 0) ∧
    ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    IsPointSourceWaveCauchySolution a z U (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ ∧
    ∀ ν : Fin 2, HasTubularEnergyMomentumConservation U z (dynamicalMomentum m_bare a U z) ν

/-- Definitional unfolding of `IsProperJointIVPSolution`. -/
theorem isProperJointIVPSolution_iff (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (U : ℝ × ℝ → ℝ) :
    IsProperJointIVPSolution m_bare a V₀ V₁ z U ↔
      IsProperTimeWorldline z ∧ (z 0).2 = 0 ∧ deriv z 0 = (1, 0) ∧
        ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        IsPointSourceWaveCauchySolution a z U (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ ∧
        ∀ ν : Fin 2, HasTubularEnergyMomentumConservation U z
          (dynamicalMomentum m_bare a U z) ν := Iff.rfl

/-! ### 2. Private Continuity and Congruence Helpers -/

private lemma freeWave_continuous {V₀ V₁ : ℝ → ℝ} (hV₀ : Continuous V₀) (hV₁ : Continuous V₁) :
    Continuous (freeWave V₀ V₁) := by
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have heq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) :=
    funext fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
        (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
      rw [freeWave_def]; linarith
  rw [heq]; fun_prop

private lemma partialSpace_freeWave_continuous {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) :
    Continuous (partialSpace (freeWave V₀ V₁)) := by
  rw [funext (partialSpace_freeWave (hV₀.differentiable one_ne_zero) hV₁)]
  have hdV₀ := hV₀.continuous_deriv_one; fun_prop

private lemma sourceWave_congr_eqOn {a : ℝ} {Q₁ Q₂ : ℝ → ℝ} (heq : Set.EqOn Q₁ Q₂ (Ici 0)) :
    Set.EqOn (sourceWave a Q₁) (sourceWave a Q₂) (Ici (0 : ℝ) ×ˢ univ) := fun _ hx ↦ by
  rw [sourceWave_def, sourceWave_def, intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hev : Q₁ =ᶠ[𝓝 t] Q₂ := eventually_of_mem (Ici_mem_nhds ht.1) heq
  rw [hev.deriv_eq, heq ht.1.le]

private lemma dynamicalMass_eq_coordMass_jointField {m_bare a : ℝ} {V₀ V₁ Q : ℝ → ℝ}
    {x₀ Wx : ℝ} (hx₀ : 0 ≤ x₀) (hQ : |Q x₀| ≤ x₀) (hW : sourceWave a Q (x₀, Q x₀) = Wx) :
    dynamicalMass m_bare a (jointField a V₀ V₁ Q) Q x₀ =
      coordMass m_bare a V₀ V₁ x₀ (Q x₀) Wx := by
  rw [dynamicalMass_def, jointField_def, statWave_eq_of_abs_le hx₀ hQ, hW,
    coordMass_eq_of_abs_le m_bare a V₀ V₁ hx₀ hQ]; ring

private lemma coordMass_continuousOn {m_bare a : ℝ} {V₀ V₁ Q W : ℝ → ℝ}
    (hV₀ : Continuous V₀) (hV₁ : Continuous V₁) (hQ : ContinuousOn Q (Ici 0))
    (hW : ContinuousOn W (Ici 0)) :
    ContinuousOn (fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t)) (Ici 0) :=
  ((((continuousOn_const.sub (continuousOn_const.mul ((exists_lipschitzWith_statWave
    a).choose_spec.continuous.comp_continuousOn (continuousOn_id.prodMk hQ)))).sub
    (continuousOn_const.mul ((freeWave_continuous hV₀ hV₁).comp_continuousOn
      (continuousOn_id.prodMk hQ)))).sub (continuousOn_const.mul hW)).congr fun t _ ↦
    coordMass_def m_bare a V₀ V₁ t (Q t) (W t))

private lemma scalarTubeFlux_eq_of_eqOn {U₁ U₂ : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) (hU : Set.EqOn U₁ U₂ (Ici (0 : ℝ) ×ˢ univ))
    (ν : Fin 2) {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) :
    scalarTubeFlux U₁ z ν τ₁ τ₂ ε = scalarTubeFlux U₂ z ν τ₁ τ₂ ε := by
  have hT_eq : ∀ μ x, x ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) →
      scalarEnergyTensor U₁ μ ν x = scalarEnergyTensor U₂ μ ν x := fun μ x hx ↦ by
    have hev : U₁ =ᶠ[𝓝 x] U₂ := eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hx)
      fun y hy ↦ hU ⟨hy.1.le, trivial⟩
    rw [scalarEnergyTensor_def, scalarEnergyTensor_def,
      show partialTime U₁ x = partialTime U₂ x by
        rw [partialTime_def, partialTime_def]
        exact (hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt).deriv_eq,
      show partialSpace U₁ x = partialSpace U₂ x by
        rw [partialSpace_def, partialSpace_def]
        exact (hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt).deriv_eq]
  have hz_pos : ∀ τ, τ₁ ≤ τ → 0 < (z τ).1 := fun τ hτ ↦
    (hτ₁.trans_le hτ).trans_le (le_worldline_fst hz (hτ₁.le.trans hτ))
  have hcap : ∀ τ, τ₁ ≤ τ →
      (∫ x₁ in ((z τ).2 - ε)..((z τ).2 + ε), scalarEnergyTensor U₁ 0 ν ((z τ).1, x₁)) =
        ∫ x₁ in ((z τ).2 - ε)..((z τ).2 + ε), scalarEnergyTensor U₂ 0 ν ((z τ).1, x₁) :=
    fun τ hτ ↦ intervalIntegral.integral_congr fun x₁ _ ↦
      hT_eq 0 ((z τ).1, x₁) ⟨hz_pos τ hτ, trivial⟩
  have hnf : ∀ τ, τ₁ ≤ τ → ∀ δ, normalScalarFlux U₁ z ν τ δ = normalScalarFlux U₂ z ν τ δ :=
    fun τ hτ δ ↦ by
      simp only [normalScalarFlux_def, Fin.sum_univ_two,
        hT_eq 0 ((z τ).1, (z τ).2 + δ) ⟨hz_pos τ hτ, trivial⟩,
        hT_eq 1 ((z τ).1, (z τ).2 + δ) ⟨hz_pos τ hτ, trivial⟩]
  have hlat : ∫ τ in τ₁..τ₂, (normalScalarFlux U₁ z ν τ ε - normalScalarFlux U₁ z ν τ (-ε)) =
      ∫ τ in τ₁..τ₂, (normalScalarFlux U₂ z ν τ ε - normalScalarFlux U₂ z ν τ (-ε)) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hτ₁₂] at hτ; rw [hnf τ hτ.1 ε, hnf τ hτ.1 (-ε)]
  rw [scalarTubeFlux_def, scalarTubeFlux_def, hcap τ₁ le_rfl, hcap τ₂ hτ₁₂, hlat]

/-! ### 3. Equivalence Bridges and Porism 3.1 -/

/-- Every solution `(z, p, U)` of the coordinate-time joint IVP (`IsCoordJointIVPSolution`)
satisfies `U = jointField a V₀ V₁ (worldlineSpace z)` on `[0, ∞) × ℝ`, yields a global
`IsJointIntegralSolution`, has strictly positive dynamical mass, and matches `coordFourVelZero`
and `coordFourVelOne` along `properTimeOfCoord z`. -/
theorem isJointIntegralSolution_of_isCoordJointIVPSolution {m_bare a : ℝ}
    {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {p : ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hc : IsCoordJointIVPSolution m_bare a V₀ V₁ z p U) :
    let Q := worldlineSpace z
    let W := fun x₀ : ℝ ↦ sourceWave a Q (x₀, Q x₀)
    Set.EqOn U (jointField a V₀ V₁ Q) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      IsJointIntegralSolution m_bare a V₀ V₁ Q p W ∧
      (∀ x₀ : ℝ, 0 ≤ x₀ → 0 < dynamicalMass m_bare a U Q x₀) ∧
      (∀ x₀ : ℝ, 0 ≤ x₀ →
        fourVelocity z (properTimeOfCoord z x₀) 0 = coordFourVelZero m_bare a V₀ V₁ Q p W x₀) ∧
      (∀ x₀ : ℝ, 0 ≤ x₀ →
        fourVelocity z (properTimeOfCoord z x₀) 1 = coordFourVelOne m_bare a V₀ V₁ Q p W x₀) := by
  obtain ⟨hz, hz0_snd, hp0, hU_cont, hU_cauchy, hQ_deriv, hp_deriv⟩ := hc
  set Q := worldlineSpace z; set W : ℝ → ℝ := fun x₀ ↦ sourceWave a Q (x₀, Q x₀)
  have hU_eq : Set.EqOn U (jointField a V₀ V₁ Q) (Ici 0 ×ˢ univ) :=
    eqOn_of_isPointSourceWaveCauchySolution hU_cont
      (continuousOn_jointField a hV₀.continuous hV₁ hz hz0_snd) hU_cauchy
      (jointField_isPointSourceWaveCauchySolution hV₀.continuous hV₁ hz)
  have hQ0 : Q 0 = 0 := worldlineSpace_zero hz hz0_snd
  have hQ_abs : ∀ {x₀ : ℝ}, 0 ≤ x₀ → |Q x₀| ≤ x₀ := fun {x₀} hx₀ ↦ by
    simpa only [Q, hQ0, sub_zero, abs_of_nonneg hx₀] using
      abs_worldlineSpace_sub_le hz le_rfl hx₀
  have hW_eq : ∀ {x₀ : ℝ}, 0 ≤ x₀ → W x₀ = (a / 2) * properTimeOfCoord z x₀ := fun {x₀} hx₀ ↦ by
    have hτ := properTimeOfCoord_nonneg hz hx₀
    have hzpt : (x₀, Q x₀) = z (properTimeOfCoord z x₀) :=
      Prod.ext (worldline_fst_properTimeOfCoord hz hx₀).symm rfl
    dsimp only [W]; rw [hzpt]; exact sourceWave_eval_worldline a hz hτ
  have hm_eq : ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      dynamicalMass m_bare a U Q x₀ = coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) :=
    fun {x₀} hx₀ ↦ by
      rw [dynamicalMass_def, hU_eq (x := (x₀, Q x₀)) ⟨hx₀, trivial⟩, ← dynamicalMass_def]
      exact dynamicalMass_eq_coordMass_jointField hx₀ (hQ_abs hx₀) rfl
  have hm_pos : ∀ {x₀ : ℝ}, 0 ≤ x₀ → 0 < coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) :=
    fun {x₀} hx₀ ↦ by
      have hτ := properTimeOfCoord_nonneg hz hx₀
      have hW_abs : |W x₀| ≤ (|a| / 2) * x₀ := by
        rw [hW_eq hx₀, abs_mul, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg hτ]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [worldline_fst_properTimeOfCoord hz hx₀] using le_worldline_fst hz hτ)
          (by positivity)
      exact (scaledMassLowerBound_pos ha hsmall).trans_le
        (scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀ hV₁ hsupp₁ hx₀ (hQ_abs hx₀)
          hW_abs)
  have hQ_cont : ContinuousOn Q (Ici 0) := fun x₀ hx₀ ↦ (hQ_deriv x₀ hx₀).continuousWithinAt
  have hp_cont : ContinuousOn p (Ici 0) := fun x₀ hx₀ ↦ (hp_deriv x₀ hx₀).continuousWithinAt
  have hW_cont : ContinuousOn W (Ici 0) :=
    (continuousOn_const.mul (Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε, hε, fun y hy hd ↦
      (abs_properTimeOfCoord_sub_le hz hx hy).trans_lt (Real.dist_eq y x ▸ hd)⟩)).congr
      fun _ hx₀ ↦ hW_eq hx₀
  have hvel : ∀ x₀ : ℝ, 0 ≤ x₀ →
      let m := coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)
      let r := Real.sqrt (m ^ 2 + p x₀ ^ 2)
      fourVelocity z (properTimeOfCoord z x₀) 0 = r / m ∧
        fourVelocity z (properTimeOfCoord z x₀) 1 = p x₀ / m := fun x₀ hx₀ ↦ by
    set τ := properTimeOfCoord z x₀; have hτ := properTimeOfCoord_nonneg hz hx₀
    set m := coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀); set r := Real.sqrt (m ^ 2 + p x₀ ^ 2)
    have hm_t := hm_pos hx₀; have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hQ1 := hQ_deriv x₀ hx₀; rw [hm_eq hx₀] at hQ1
    have hQ2 := hasDerivWithinAt_worldlineSpace hz hτ
    rw [worldline_fst_properTimeOfCoord hz hx₀] at hQ2
    have hrat : (deriv z τ).2 / (deriv z τ).1 = p x₀ / r :=
      (uniqueDiffOn_Ici 0 x₀ hx₀).eq_deriv (Ici 0) hQ2 hQ1
    obtain ⟨hu0_pos, hnorm⟩ := hz.2.2 τ hτ
    have hu1_eq : (deriv z τ).2 = (deriv z τ).1 * (p x₀ / r) := by
      rw [← hrat, mul_div_cancel₀ _ hu0_pos.ne']
    have hmr : m ^ 2 = r ^ 2 - p x₀ ^ 2 := by
      linarith [Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + p x₀ ^ 2)]
    have hprod_sq : ((deriv z τ).1 * (m / r)) ^ 2 = 1 := by
      calc ((deriv z τ).1 * (m / r)) ^ 2
          = (deriv z τ).1 ^ 2 * ((r ^ 2 - p x₀ ^ 2) / r ^ 2) := by rw [mul_pow, div_pow, hmr]
        _ = (deriv z τ).1 ^ 2 - ((deriv z τ).1 * (p x₀ / r)) ^ 2 := by field_simp [hr_pos.ne']
        _ = 1 := by rw [← hu1_eq]; exact hnorm
    have hu0_mul : (deriv z τ).1 * (m / r) = 1 :=
      (sq_eq_one_iff.mp hprod_sq).resolve_right
        (by linarith [mul_pos hu0_pos (div_pos hm_t hr_pos)])
    have hu0_eq : (deriv z τ).1 = r / m :=
      (eq_div_of_mul_eq (div_pos hm_t hr_pos).ne' hu0_mul).trans (one_div_div m r)
    refine ⟨by rw [fourVelocity_zero, hu0_eq],
      by rw [fourVelocity_one, hu1_eq, hu0_eq]; field_simp [hr_pos.ne']⟩
  have hW_deriv : ∀ x₀ : ℝ, 0 ≤ x₀ → HasDerivWithinAt W
      ((a / 2) * (coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) /
        Real.sqrt (coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) ^ 2 + p x₀ ^ 2)))
      (Ici 0) x₀ := fun x₀ hx₀ ↦ by
    have hpt := hasDerivWithinAt_properTimeOfCoord hz (properTimeOfCoord_nonneg hz hx₀)
    rw [worldline_fst_properTimeOfCoord hz hx₀, ← fourVelocity_zero, (hvel x₀ hx₀).1, inv_div]
      at hpt
    exact (hpt.const_mul (a / 2)).congr (fun s hs ↦ hW_eq hs) (hW_eq hx₀)
  have hm_cont := coordMass_continuousOn (m_bare := m_bare) (a := a)
    hV₀.continuous hV₁ hQ_cont hW_cont
  have hdenom_cont : ContinuousOn
      (fun t ↦ Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) (Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn ((hm_cont.pow 2).add (hp_cont.pow 2))
  have hdenom_ne : ∀ t ∈ Ici (0 : ℝ),
      Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2) ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hm_pos ht)) (sq_nonneg _))).ne'
  have hW0 : W 0 = 0 := by rw [hW_eq le_rfl, properTimeOfCoord_zero hz, mul_zero]
  refine ⟨hU_eq, (isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mpr
    ⟨hQ_cont, hp_cont, hW_cont, fun x₀ hx₀ ↦ ?_⟩,
    fun x₀ hx₀ ↦ hm_eq hx₀ ▸ hm_pos hx₀,
    fun x₀ hx₀ ↦ by rw [coordFourVelZero_def]; exact (hvel x₀ hx₀).1,
    fun x₀ hx₀ ↦ by rw [coordFourVelOne_def]; exact (hvel x₀ hx₀).2⟩
  have h_ftc : ∀ {f f' : ℝ → ℝ}, ContinuousOn f (Ici 0) → ContinuousOn f' (Ici 0) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t) → f 0 = 0 →
      f x₀ = ∫ t in (0 : ℝ)..x₀, f' t := fun {f f'} hf hf' hfd hf0 ↦ by
    linarith [hf0, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀
      (hf.mono Icc_subset_Ici_self) (fun t ht ↦ (hfd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
      ((hf'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx₀)]
  have hu_cont : ContinuousOn
      (fun t ↦ p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) (Ici 0) :=
    hp_cont.div hdenom_cont hdenom_ne
  have hw_cont : ContinuousOn (fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t) /
      Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) (Ici 0) :=
    hm_cont.div hdenom_cont hdenom_ne
  have hp'_cont : ContinuousOn (fun t ↦ -(a ^ 2 / 2) *
        (p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) +
      a * (coordMass m_bare a V₀ V₁ t (Q t) (W t) /
          Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) *
        partialSpace (freeWave V₀ V₁) (t, Q t)) (Ici 0) :=
    (continuousOn_const.mul hu_cont).add ((continuousOn_const.mul hw_cont).mul
      ((partialSpace_freeWave_continuous hV₀ hV₁).comp_continuousOn
        (continuousOn_id.prodMk hQ_cont)))
  exact ⟨h_ftc hQ_cont hu_cont (fun t ht ↦ by simpa only [hm_eq ht] using hQ_deriv t ht) hQ0,
    h_ftc hp_cont hp'_cont (fun t ht ↦ by simpa only [hm_eq ht] using hp_deriv t ht) hp0,
    h_ftc hW_cont (continuousOn_const.mul hw_cont) hW_deriv hW0⟩

/-- Every solution `(z, U)` of the proper-time joint IVP (`IsProperJointIVPSolution`) defines
`p(x₀) := dynamicalMomentum m_bare a U z (properTimeOfCoord z x₀) 1` solving the
coordinate-time joint IVP (`IsCoordJointIVPSolution`). -/
theorem isCoordJointIVPSolution_of_isProperJointIVPSolution {m_bare a : ℝ}
    {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hp_sol : IsProperJointIVPSolution m_bare a V₀ V₁ z U) :
    IsCoordJointIVPSolution m_bare a V₀ V₁ z
      (fun x₀ ↦ dynamicalMomentum m_bare a U z (properTimeOfCoord z x₀) 1) U := by
  obtain ⟨hz, hz0_snd, hz_d0, hU_cont, hU_cauchy, hcons⟩ := hp_sol
  set Q := worldlineSpace z; set U₀ := jointField a V₀ V₁ Q
  set p_prop : ℝ → ℝ := fun τ ↦ dynamicalMomentum m_bare a U z τ 1
  set p : ℝ → ℝ := fun x₀ ↦ p_prop (properTimeOfCoord z x₀)
  have hU_eq : Set.EqOn U U₀ (Ici 0 ×ˢ univ) :=
    eqOn_of_isPointSourceWaveCauchySolution hU_cont
      (continuousOn_jointField a hV₀.continuous hV₁ hz hz0_snd) hU_cauchy
      (jointField_isPointSourceWaveCauchySolution hV₀.continuous hV₁ hz)
  have hQ0 : Q 0 = 0 := worldlineSpace_zero hz hz0_snd
  have hm_pos : ∀ {τ : ℝ}, 0 ≤ τ → 0 < dynamicalMassProper m_bare a U z τ := fun {τ} hτ ↦ by
    have hx₀ : 0 ≤ (z τ).1 := hτ.trans (le_worldline_fst hz hτ)
    have hQ_abs : |Q (z τ).1| ≤ (z τ).1 := by
      simpa only [Q, hQ0, sub_zero, abs_of_nonneg hx₀] using
        abs_worldlineSpace_sub_le hz le_rfl hx₀
    have hW_abs : |(a / 2) * τ| ≤ (|a| / 2) * (z τ).1 := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (le_worldline_fst hz hτ) (by positivity)
    have hz_pt : ((z τ).1, Q (z τ).1) = z τ := Prod.ext rfl (worldlineSpace_worldline_fst hz hτ)
    have h_eq : dynamicalMassProper m_bare a U z τ =
        coordMass m_bare a V₀ V₁ (z τ).1 (Q (z τ).1) ((a / 2) * τ) := by
      rw [dynamicalMassProper_def, hU_eq (x := z τ) ⟨hx₀, trivial⟩, ← hz_pt, ← dynamicalMass_def]
      exact dynamicalMass_eq_coordMass_jointField hx₀ hQ_abs
        (hz_pt ▸ sourceWave_eval_worldline a hz hτ)
    rw [h_eq]
    exact (scaledMassLowerBound_pos ha hsmall).trans_le
      (scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀ hV₁ hsupp₁ hx₀ hQ_abs hW_abs)
  have hp0 : p 0 = 0 := by
    simp only [p, p_prop, properTimeOfCoord_zero hz, dynamicalMomentum_def, fourVelocity_one,
      hz_d0, mul_zero]
  let force : ℝ → ℝ := fun τ ↦
    -(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ)
  have hdz_cont : Continuous (deriv z) := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hz.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := (1 : ℝ)))
  have hforce_cont : Continuous force :=
    (continuous_const.mul (continuous_snd.comp hdz_cont)).add
      (continuous_const.mul ((partialSpace_freeWave_continuous hV₀ hV₁).comp hz.1.continuous))
  have hp_prop_cont : ContinuousOn p_prop (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.mul (hU_cont.comp hz.1.continuous.continuousOn
      fun τ hτ ↦ ⟨(mem_Ici.mp hτ).trans (le_worldline_fst hz (mem_Ici.mp hτ)), trivial⟩))).mul
      (continuous_snd.comp hdz_cont).continuousOn
  have hp_int : ∀ {τ : ℝ}, 0 ≤ τ → p_prop τ = p_prop 0 + ∫ s in (0 : ℝ)..τ, force s :=
    fun {τ} hτ ↦ by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · simp only [intervalIntegral.integral_same, add_zero]
      have hdiff : ∀ τ₁ ∈ Ioc (0 : ℝ) τ, p_prop τ - p_prop τ₁ = ∫ s in τ₁..τ, force s :=
        fun τ₁ hτ₁ ↦ by
          have hc1 := hcons 1 τ₁ τ 1 hτ₁.1.le hτ₁.2 one_pos
          rw [scalarTubeFlux_eq_of_eqOn hz hU_eq 1 hτ₁.1 hτ₁.2,
            scalarTubeFlux_jointField_eq_integral_one a hV₀ hV₁ hz hz0_snd hz_d0 hτ₁.1.le
              hτ₁.2 one_pos] at hc1
          linarith
      have htend_lhs : Tendsto (fun τ₁ ↦ p_prop τ - p_prop τ₁) (𝓝[>] 0)
          (𝓝 (p_prop τ - p_prop 0)) := tendsto_const_nhds.sub
        ((hp_prop_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      have hprim : Continuous (fun τ₁ ↦ ∫ s in (0 : ℝ)..τ₁, force s) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hforce_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
      have htend_rhs : Tendsto (fun τ₁ ↦ ∫ s in τ₁..τ, force s) (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..τ, force s)) := by
        have hlim : Tendsto (fun τ₁ ↦ (∫ s in (0 : ℝ)..τ, force s) - ∫ s in (0 : ℝ)..τ₁, force s)
            (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..τ, force s)) := by
          simpa only [intervalIntegral.integral_same, sub_zero] using
            tendsto_const_nhds.sub ((hprim.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds)
        exact hlim.congr fun τ₁ ↦ by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hforce_cont.intervalIntegrable (μ := volume) 0 τ₁)
            (hforce_cont.intervalIntegrable (μ := volume) τ₁ τ)]
      linarith [tendsto_nhds_unique (htend_lhs.congr'
        (eventually_of_mem (Ioc_mem_nhdsGT hτ_pos) hdiff)) htend_rhs]
  have hp_prop_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt p_prop (force τ) (Ici 0) τ :=
    fun τ hτ ↦ ((hforce_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.hasDerivWithinAt.const_add
      (p_prop 0)).congr (fun s hs ↦ hp_int hs) (hp_int hτ)
  refine ⟨hz, hz0_snd, hp0, hU_cont, hU_cauchy, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hτ := properTimeOfCoord_nonneg hz hx₀
    have hd := hasDerivWithinAt_worldlineSpace_eq_momentum hz hτ (hm_pos hτ)
    rwa [worldline_fst_properTimeOfCoord hz hx₀, ← dynamicalMass_worldlineSpace hz hx₀] at hd
  · set τ := properTimeOfCoord z x₀; have hτ := properTimeOfCoord_nonneg hz hx₀
    have hpt := hasDerivWithinAt_properTimeOfCoord hz hτ
    rw [worldline_fst_properTimeOfCoord hz hx₀] at hpt
    have hcomp := (hp_prop_deriv τ hτ).comp x₀ hpt (fun s hs ↦ properTimeOfCoord_nonneg hz hs)
    have hzτ_eq : z τ = (x₀, Q x₀) := Prod.ext (worldline_fst_properTimeOfCoord hz hx₀) rfl
    obtain ⟨hu0_pos, hnorm⟩ := hz.2.2 τ hτ
    have hu0 : (deriv z τ).1 = Real.sqrt (1 + (deriv z τ).2 ^ 2) :=
      ((Real.sqrt_eq_iff_mul_self_eq (by positivity) hu0_pos.le).mpr (by linarith)).symm
    have hp_eq : p x₀ = dynamicalMassProper m_bare a U z τ * (deriv z τ).2 := by
      simp only [p, p_prop, τ, dynamicalMomentum_def, fourVelocity_one]
    exact hcomp.congr_deriv (by
      dsimp only [force]
      rw [fourVelocity_one, ← div_eq_mul_inv, hzτ_eq,
        coordForce_one_eq (hm_pos hτ) hp_eq hu0, dynamicalMass_worldlineSpace hz hx₀])

/-- Lifting any global integral solution `(Q, p, W)` to the proper-time worldline
`z := worldlineOfCoord Q` and joint field `U := jointField a V₀ V₁ (worldlineSpace z)` yields
global solutions to both the coordinate-time and proper-time joint IVPs, global Lipschitz
regularity, exact proper-time self-force balance, and the Rankine–Hugoniot normal-flux jump
formula. -/
theorem porism_joint_ivp_from_integral {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 2 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) :
    let z := worldlineOfCoord Q
    let U := jointField a V₀ V₁ (worldlineSpace z)
    Set.EqOn U (jointField a V₀ V₁ Q) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      Set.EqOn (worldlineSpace z) Q (Set.Ici (0 : ℝ)) ∧
      (∀ τ : ℝ, τ ≤ 0 → z τ = (τ, 0)) ∧
      IsCoordJointIVPSolution m_bare a V₀ V₁ z p U ∧
      IsProperJointIVPSolution m_bare a V₀ V₁ z U ∧
      (∃ K_U : ℝ≥0, LipschitzOnWith K_U U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
      (∃ K_z : ℝ≥0, LipschitzWith K_z z) ∧
      (∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
        (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ))
        (Set.Ici 0) τ) ∧
      (∀ τ : ℝ, 0 < τ → Filter.Tendsto
        (fun δ ↦ -(normalScalarFlux U z 1 τ δ - normalScalarFlux U z 1 τ (-δ)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(a ^ 2 / 2) * fourVelocity z τ 1 +
          a * partialSpace (freeWave V₀ V₁) (z τ)))) := by
  have hV₀_one : ContDiff ℝ 1 V₀ := hV₀.of_le one_le_two
  have hV₁_cont : Continuous V₁ := hV₁.continuous
  obtain ⟨hQ_cont, hp_cont, hW_cont, _⟩ :=
    (isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol
  have hQ0 : Q 0 = 0 := hsol.zero_eval.1
  have hp0 : p 0 = 0 := hsol.zero_eval.2.1
  have hdv : ∀ t ≥ 0, derivWithin Q (Ici 0) t =
      p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2) := fun t ht ↦
    (hsol.hasDerivWithinAt ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall ht).1.derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have hdQ0 : derivWithin Q (Ici 0) 0 = 0 := by rw [hdv 0 le_rfl, hp0, zero_div]
  have hm_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < coordMass m_bare a V₀ V₁ t (Q t) (W t) := fun ht ↦
    (scaledMassLowerBound_pos ha hsmall).trans_le
      (hsol.scaledMassLowerBound_le hV₀_one hsupp₀ hV₁_cont hsupp₁ ht).2.2.2
  have hqDv_cont : ContinuousOn (derivWithin Q (Ici 0)) (Ici 0) := by
    have hm_on := coordMass_continuousOn (m_bare := m_bare) (a := a) hV₀_one.continuous
      hV₁_cont hQ_cont hW_cont
    exact (hp_cont.div
      (Real.continuous_sqrt.comp_continuousOn ((hm_on.pow 2).add (hp_cont.pow 2))) fun t ht ↦
        (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hm_pos ht)) (sq_nonneg _))).ne').congr
      fun t ht ↦ hdv t ht
  have hQ_cd : ContDiffOn ℝ 1 Q (Ici 0) := (contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ici 0)).mpr ⟨fun t ht ↦ (hsol.hasDerivWithinAt ha hV₀_one hsupp₀ hV₁_cont hsupp₁
      hsmall ht).1.differentiableWithinAt, fun hω ↦ absurd hω WithTop.coe_ne_top,
    contDiffOn_zero.mpr hqDv_cont⟩
  obtain ⟨θ, _, hθ1, hθ⟩ := exists_uniform_subluminal_of_jointIntegralSolution
    ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall hsol
  set z := worldlineOfCoord Q; set U := jointField a V₀ V₁ (worldlineSpace z)
  have hz : IsProperTimeWorldline z :=
    isProperTimeWorldline_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ
  obtain ⟨hz0, hz_d0⟩ := worldlineOfCoord_zero hQ0 hdQ0 hQ_cd hθ1 hθ
  have hz0_snd : (z 0).2 = 0 := by dsimp only [z]; rw [hz0]
  have hws_eq : Set.EqOn (worldlineSpace z) Q (Ici 0) := fun x₀ hx₀ ↦
    (worldlineSpace_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ x₀ hx₀).1
  have hU_eq : Set.EqOn U (jointField a V₀ V₁ Q) (Ici 0 ×ˢ univ) := fun x hx ↦ by
    dsimp only [U]; rw [jointField_def, jointField_def, sourceWave_congr_eqOn hws_eq hx]
  have hsrc := sourceWave_worldlineOfCoord_eq_W ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall hsol
  have hm_eq : ∀ {x₀ : ℝ}, 0 ≤ x₀ → dynamicalMass m_bare a U (worldlineSpace z) x₀ =
      coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) := fun {x₀} hx₀ ↦ by
    rw [dynamicalMass_def, hws_eq hx₀, hU_eq (x := (x₀, Q x₀)) ⟨hx₀, trivial⟩,
      ← dynamicalMass_def]
    exact (hsrc x₀ hx₀).2.1
  have hp_prop_eq : ∀ {τ : ℝ}, 0 ≤ τ → dynamicalMomentum m_bare a U z τ 1 = p (z τ).1 :=
    fun {τ} hτ ↦ by
      have hx₀ : 0 ≤ (z τ).1 := hτ.trans (le_worldline_fst hz hτ)
      rw [dynamicalMomentum_def, dynamicalMassProper_def, hU_eq (x := z τ) ⟨hx₀, trivial⟩,
        ← dynamicalMassProper_def, ← dynamicalMomentum_def]
      simpa only [z, properTimeOfCoord_worldline_fst hz hτ] using (hsrc (z τ).1 hx₀).2.2
  have hp1_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ))
      (Ici 0) τ := fun τ hτ ↦ by
    set x₀ := (z τ).1; have hx₀ : 0 ≤ x₀ := hτ.trans (le_worldline_fst hz hτ)
    have hdp := (hsol.hasDerivWithinAt ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall hx₀).2.1
    have hzfst : HasDerivWithinAt (fun s ↦ (z s).1) (deriv z τ).1 (Ici 0) τ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
        (hz.1.differentiable one_ne_zero τ).hasDerivAt).hasDerivWithinAt
    have hcomp := hdp.comp τ hzfst (fun s hs ↦ hs.trans (le_worldline_fst hz hs))
    have hzτ_eq : z τ = (x₀, Q x₀) :=
      Prod.ext rfl (by rw [← hws_eq hx₀, worldlineSpace_worldline_fst hz hτ])
    have hm_t : 0 < dynamicalMassProper m_bare a U z τ := by
      rw [dynamicalMassProper_eq_dynamicalMass hz hτ, hm_eq hx₀]; exact hm_pos hx₀
    have hp_val : p x₀ = dynamicalMassProper m_bare a U z τ * (deriv z τ).2 := by
      rw [← hp_prop_eq hτ, dynamicalMomentum_def, fourVelocity_one]
    obtain ⟨hu0_pos, hnorm⟩ := hz.2.2 τ hτ
    have hu0 : (deriv z τ).1 = Real.sqrt (1 + (deriv z τ).2 ^ 2) :=
      ((Real.sqrt_eq_iff_mul_self_eq (by positivity) hu0_pos.le).mpr (by linarith)).symm
    have hcf := coordForce_one_eq (a := a) hm_t hp_val hu0
      (d1_V := partialSpace (freeWave V₀ V₁) (z τ))
    have hhm : coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) =
        dynamicalMassProper m_bare a U z τ := by
      rw [dynamicalMassProper_eq_dynamicalMass hz hτ, hm_eq hx₀]
    exact (hcomp.congr (fun s hs ↦ hp_prop_eq hs) (hp_prop_eq hτ)).congr_deriv (by
      rw [hhm, ← hzτ_eq, ← hcf, div_mul_cancel₀ _ hu0_pos.ne', fourVelocity_one])
  have hm_prop_pos : ∀ τ ≥ 0, 0 < dynamicalMassProper m_bare a U z τ := fun τ hτ ↦ by
    rw [dynamicalMassProper_eq_dynamicalMass hz hτ, hm_eq (hτ.trans (le_worldline_fst hz hτ))]
    exact hm_pos (hτ.trans (le_worldline_fst hz hτ))
  have hc : IsCoordJointIVPSolution m_bare a V₀ V₁ z p U := by
    refine ⟨hz, hz0_snd, hp0, continuousOn_jointField a hV₀_one.continuous hV₁_cont hz hz0_snd,
      jointField_isPointSourceWaveCauchySolution hV₀_one.continuous hV₁_cont hz,
      fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · have h1 := (hsol.hasDerivWithinAt ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall hx₀).1
      rw [← hm_eq hx₀] at h1
      exact h1.congr (fun s hs ↦ hws_eq hs) (hws_eq hx₀)
    · have h2 := (hsol.hasDerivWithinAt ha hV₀_one hsupp₀ hV₁_cont hsupp₁ hsmall hx₀).2.1
      rwa [← hm_eq hx₀, ← hws_eq hx₀] at h2
  have hp_sol : IsProperJointIVPSolution m_bare a V₀ V₁ z U := by
    refine ⟨hz, hz0_snd, hz_d0, continuousOn_jointField a hV₀_one.continuous hV₁_cont hz hz0_snd,
      jointField_isPointSourceWaveCauchySolution hV₀_one.continuous hV₁_cont hz, fun ν ↦ ?_⟩
    fin_cases ν
    · exact hasTubularEnergyMomentumConservation_dynamicalMomentum_zero_of_one
        m_bare a hV₀_one hV₁_cont hz hz0_snd hz_d0 hm_prop_pos hp1_deriv
    · exact hasTubularEnergyMomentumConservation_jointField_one
        a hV₀_one hV₁_cont hz hz0_snd hz_d0 hp1_deriv
  refine ⟨hU_eq, hws_eq, fun τ hτ ↦ (worldlineOfCoord_def Q τ).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hτ h), hc, hp_sol,
    exists_lipschitzOnWith_jointField a hV₀ hsupp₀ hV₁ hsupp₁ hz hz0_snd hθ1
      (abs_fourVelocity_div_le_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ),
    exists_lipschitzWith_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ, hp1_deriv,
    fun τ hτ ↦ tendsto_neg_normalScalarFlux_jump_one a hV₀_one hV₁_cont hz hz0_snd hτ⟩

/-! ### 4. Main Global Well-Posedness Theorems (Theorem 3.1 and Intro Theorem 1) -/

/-- Global existence, uniqueness, global Lipschitz field and worldline bounds, `C^∞` worldline
and momentum regularity, and stationary past (`z(τ) = (τ, 0)` for `τ ≤ 0`) for the coordinate-time
and proper-time joint IVPs under smooth compactly supported small radiation data (`0 < m_bare` is
automatically entailed by `ha : a ≠ 0` and `hsmall` via `m_bare_pos_of_small`). -/
theorem theorem_global_wellposedness {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0)
    (hV₀ : ContDiff ℝ (⊤ : ℕ∞) V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    ∃ z : ℝ → ℝ × ℝ, ∃ p : ℝ → ℝ, ∃ U : ℝ × ℝ → ℝ,
      IsCoordJointIVPSolution m_bare a V₀ V₁ z p U ∧
      IsProperJointIVPSolution m_bare a V₀ V₁ z U ∧
      (∃ K_U : ℝ≥0, LipschitzOnWith K_U U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
      (∃ K_z : ℝ≥0, LipschitzWith K_z z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) z (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (worldlineSpace z) (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ici 0) ∧
      (∀ τ : ℝ, τ ≤ 0 → z τ = (τ, 0)) ∧
      (∀ (z' : ℝ → ℝ × ℝ) (p' : ℝ → ℝ) (U' : ℝ × ℝ → ℝ),
        IsCoordJointIVPSolution m_bare a V₀ V₁ z' p' U' →
          Set.EqOn z' z (Set.Ici 0) ∧ Set.EqOn p' p (Set.Ici 0) ∧
          Set.EqOn U' U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) := by
  have hV₀_two : ContDiff ℝ 2 V₀ := hV₀.of_le (by simp)
  have hV₁_one : ContDiff ℝ 1 V₁ := hV₁.of_le (by simp)
  have hV₀_one : ContDiff ℝ 1 V₀ := hV₀.of_le (by simp)
  obtain ⟨Q, p, W, hsol, huniq⟩ := existsUnique_global_integral_solution ha hV₀_two hsupp₀
    hV₁_one hsupp₁ hsmall
  obtain ⟨hQ_top, hp_top, _⟩ := hsol.contDiffOn_top ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall
  obtain ⟨θ, _, hθ1, hθ⟩ := exists_uniform_subluminal_of_jointIntegralSolution ha hV₀_one hsupp₀
    hV₁.continuous hsupp₁ hsmall hsol
  obtain ⟨_, hws_eq, hz_past, hc, hp_sol, hLipU, hLipz, _, _⟩ :=
    porism_joint_ivp_from_integral ha hV₀_two hsupp₀ hV₁_one hsupp₁ hsmall hsol
  refine ⟨worldlineOfCoord Q, p, jointField a V₀ V₁ (worldlineSpace (worldlineOfCoord Q)),
    hc, hp_sol, hLipU, hLipz,
    contDiffOn_top_worldlineOfCoord hsol.zero_eval.1 hQ_top hθ1 hθ,
    hQ_top.congr fun x hx ↦ hws_eq hx, hp_top, hz_past, fun z' p' U' hc' ↦ ?_⟩
  obtain ⟨hU'_eq, hsol', _⟩ := isJointIntegralSolution_of_isCoordJointIVPSolution
    ha hV₀_one hsupp₀ hV₁.continuous hsupp₁ hsmall hc'
  obtain ⟨hQ'_eq, hp'_eq, _⟩ := huniq _ _ _ hsol'
  have hws_match : Set.EqOn (worldlineSpace z') (worldlineSpace (worldlineOfCoord Q)) (Ici 0) :=
    fun x₀ hx₀ ↦ (hQ'_eq hx₀).trans (hws_eq hx₀).symm
  refine ⟨eqOn_of_worldlineSpace_eqOn hc'.1 hp_sol.1 hws_match, hp'_eq, fun x hx ↦ ?_⟩
  rw [hU'_eq hx, jointField_def, sourceWave_congr_eqOn hws_match hx, ← jointField_def]

/-- Global existence, Lipschitz and `C^∞` regularity, stationary past, and uniqueness for the
proper-time joint IVP (`IsProperJointIVPSolution`); `0 < m_bare` is entailed by `ha` and
`hsmall`. -/
theorem theorem_intro_global_wellposedness {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0)
    (hV₀ : ContDiff ℝ (⊤ : ℕ∞) V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    ∃ z : ℝ → ℝ × ℝ, ∃ U : ℝ × ℝ → ℝ,
      IsProperJointIVPSolution m_bare a V₀ V₁ z U ∧
      (∃ K_U : ℝ≥0, LipschitzOnWith K_U U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
      (∃ K_z : ℝ≥0, LipschitzWith K_z z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) z (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (worldlineSpace z) (Set.Ici 0) ∧
      (∀ τ : ℝ, τ ≤ 0 → z τ = (τ, 0)) ∧
      (∀ (z' : ℝ → ℝ × ℝ) (U' : ℝ × ℝ → ℝ),
        IsProperJointIVPSolution m_bare a V₀ V₁ z' U' →
          Set.EqOn z' z (Set.Ici 0) ∧ Set.EqOn U' U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) := by
  obtain ⟨z, p, U, _, hp_sol, hLipU, hLipz, hz_top, hws_top, _, hz_past, huniq⟩ :=
    theorem_global_wellposedness ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall
  refine ⟨z, U, hp_sol, hLipU, hLipz, hz_top, hws_top, hz_past, fun z' U' hp' ↦ ?_⟩
  have hc' := isCoordJointIVPSolution_of_isProperJointIVPSolution ha (hV₀.of_le (by simp)) hsupp₀
    hV₁.continuous hsupp₁ hsmall hp'
  exact ⟨(huniq z' _ U' hc').1, (huniq z' _ U' hc').2.2⟩

/-! ### 5. Asymptotic Stability Theorems (Lemma 4.1, Corollary 4.1, Theorem 4.2, Intro 2) -/

/-- Along any coordinate-time joint IVP solution `(z, p, U)`, the subluminal velocity deficit
`1 - |dz¹/dx⁰(t)|` has divergent integral on `[0, ∞)` and is not integrable on `[0, ∞)`. -/
theorem lemma_displacement_divergence {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {p : ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hc : IsCoordJointIVPSolution m_bare a V₀ V₁ z p U) :
    Filter.Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, (1 - |deriv (worldlineSpace z) t|))
        Filter.atTop Filter.atTop ∧
      ¬ MeasureTheory.IntegrableOn (fun t ↦ 1 - |deriv (worldlineSpace z) t|)
        (Set.Ici 0) MeasureTheory.volume := by
  obtain ⟨_, hsol, _⟩ := isJointIntegralSolution_of_isCoordJointIVPSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hc
  exact ⟨tendsto_integral_one_sub_abs_deriv_atTop ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol,
    not_integrableOn_one_sub_abs_deriv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol⟩

/-- Along any coordinate-time joint IVP solution `(z, p, U)`, the free-field derivatives `∂₁ V`
and `∂₀ V` and the external force `F_ext` along the worldline vanish identically after a finite
time `T > 0`. -/
theorem corollary_external_force_vanish {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {p : ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hc : IsCoordJointIVPSolution m_bare a V₀ V₁ z p U) :
    ∃ T : ℝ, 0 < T ∧ ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, worldlineSpace z x₀) = 0 ∧
      partialTime (freeWave V₀ V₁) (x₀, worldlineSpace z x₀) = 0 ∧
      extForce a V₀ V₁ (worldlineSpace z)
        (fourVelocity z (properTimeOfCoord z x₀) 0)
        (fourVelocity z (properTimeOfCoord z x₀) 1) x₀ = 0 := by
  obtain ⟨_, hsol, _, hvel0, hvel1⟩ := isJointIntegralSolution_of_isCoordJointIVPSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hc
  obtain ⟨T, hT, hvan⟩ := exists_time_radiation_deriv_zero_of_jointIntegralSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  refine ⟨T, hT, fun x₀ hx₀ ↦ ⟨(hvan x₀ hx₀).1, (hvan x₀ hx₀).2.1, ?_⟩⟩
  rw [hvel0 x₀ (hT.le.trans hx₀), hvel1 x₀ (hT.le.trans hx₀)]
  exact extForce_eq_zero_of_vanish ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT.le
    (fun t ht ↦ ⟨(hvan t ht).1, (hvan t ht).2.1⟩) hx₀

/-- Along any coordinate-time joint IVP solution `(z, p, U)`, the particle's spatial four-velocity
`u¹` decays to `0` as `x⁰ → ∞` (and as `τ → ∞`), so the particle asymptotically returns to
rest. -/
theorem theorem_asymptotic_rest {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {p : ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hc : IsCoordJointIVPSolution m_bare a V₀ V₁ z p U) :
    (∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, 0 < T_ε ∧
        ∀ x₀ : ℝ, T_ε < x₀ → |fourVelocity z (properTimeOfCoord z x₀) 1| < ε) ∧
      Filter.Tendsto (fun x₀ ↦ fourVelocity z (properTimeOfCoord z x₀) 1)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun τ ↦ fourVelocity z τ 1) Filter.atTop (nhds 0) := by
  obtain ⟨_, hsol, _, _, hvel1⟩ := isJointIntegralSolution_of_isCoordJointIVPSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hc
  obtain ⟨T, hT, hvan⟩ := exists_time_radiation_deriv_zero_of_jointIntegralSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  obtain ⟨htend_coord, heps⟩ := tendsto_coordFourVelOne_atTop_zero_of_vanish
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT (fun t ht ↦ ⟨(hvan t ht).1, (hvan t ht).2.1⟩)
  have htend_u1_coord :
      Tendsto (fun x₀ ↦ fourVelocity z (properTimeOfCoord z x₀) 1) atTop (𝓝 0) :=
    htend_coord.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x₀ hx₀ ↦ (hvel1 x₀ hx₀).symm)
  have hfst_top : Tendsto (fun τ : ℝ ↦ (z τ).1) atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ le_worldline_fst hc.1 hτ) tendsto_id
  have htend_u1_prop : Tendsto (fun τ ↦ fourVelocity z τ 1) atTop (𝓝 0) :=
    (htend_u1_coord.comp hfst_top).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
      simp only [Function.comp_apply, properTimeOfCoord_worldline_fst hc.1 hτ])
  refine ⟨fun ε hε ↦ ?_, htend_u1_coord, htend_u1_prop⟩
  obtain ⟨T_ε, hT_ε, hbd⟩ := heps ε hε
  exact ⟨T_ε, hT_ε, fun x₀ hx₀ ↦ (hvel1 x₀ (hT_ε.trans hx₀).le).symm ▸ hbd x₀ hx₀⟩

/-- Asymptotic rest (`u¹ → 0` in both coordinate time `x⁰ → ∞` and proper time `τ → ∞`) for any
solution `(z, U)` of the proper-time joint IVP (`IsProperJointIVPSolution`). -/
theorem theorem_intro_asymptotic_rest {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {U : ℝ × ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hp_sol : IsProperJointIVPSolution m_bare a V₀ V₁ z U) :
    (∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, 0 < T_ε ∧
        ∀ x₀ : ℝ, T_ε < x₀ → |fourVelocity z (properTimeOfCoord z x₀) 1| < ε) ∧
      Filter.Tendsto (fun x₀ ↦ fourVelocity z (properTimeOfCoord z x₀) 1)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun τ ↦ fourVelocity z τ 1) Filter.atTop (nhds 0) :=
  theorem_asymptotic_rest ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall
    (isCoordJointIVPSolution_of_isProperJointIVPSolution ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hp_sol)

/-! ### 6. Non-Degenerate Moving-Particle Radiation-to-Rest Witness -/

/-- Non-vacuity witness demonstrating that for every `m_bare > 0` and `a ≠ 0`, there exist
smooth compactly supported small radiation data `(V₀, V₁)` and a global `C^∞` / Lipschitz joint
IVP solution `(z, p, U)` that genuinely accelerates from rest (`u¹(t₁) > 0`, `z¹(t₁) > 0`) before
asymptotically returning to rest (`u¹(x⁰) → 0`). -/
theorem exists_moving_radiation_to_rest_witness {m_bare a : ℝ} (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ V₁ : ℝ → ℝ, ∃ z : ℝ → ℝ × ℝ, ∃ p : ℝ → ℝ, ∃ U : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧ HasCompactSupport V₁ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a| ∧
      IsCoordJointIVPSolution m_bare a V₀ V₁ z p U ∧
      IsProperJointIVPSolution m_bare a V₀ V₁ z U ∧
      (∃ K_U : ℝ≥0, LipschitzOnWith K_U U (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
      (∃ K_z : ℝ≥0, LipschitzWith K_z z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) z (Set.Ici 0) ∧
      (∃ t₁ : ℝ, 0 < t₁ ∧ 0 < fourVelocity z (properTimeOfCoord z t₁) 1 ∧
        0 < worldlineSpace z t₁) ∧
      Filter.Tendsto (fun x₀ ↦ fourVelocity z (properTimeOfCoord z x₀) 1)
        Filter.atTop (nhds 0) := by
  obtain ⟨V₀, V₁, Q, p, W, hV₀, hsupp₀, _, hV₁, hsupp₁, hsmall, hsol, hQ_top, _, _, _,
      ⟨t₁, ht₁, hu₁_pos, hQ_pos⟩, _⟩ :=
    exists_moving_solution_and_productRule_counterexample hm ha
  have hV₀_two : ContDiff ℝ 2 V₀ := hV₀.of_le (by simp)
  have hV₁_one : ContDiff ℝ 1 V₁ := hV₁.of_le (by simp)
  have hV₀_one : ContDiff ℝ 1 V₀ := hV₀.of_le (by simp)
  obtain ⟨_, hws_eq, _, hc, hp_sol, hLipU, hLipz, _, _⟩ :=
    porism_joint_ivp_from_integral ha hV₀_two hsupp₀ hV₁_one hsupp₁ hsmall hsol
  obtain ⟨θ, _, hθ1, hθ⟩ := exists_uniform_subluminal_of_jointIntegralSolution ha hV₀_one hsupp₀
    hV₁.continuous hsupp₁ hsmall hsol
  obtain ⟨_, _, _, _, hvel1⟩ := isJointIntegralSolution_of_isCoordJointIVPSolution
    ha hV₀_one hsupp₀ hV₁.continuous hsupp₁ hsmall hc
  have hW_match : sourceWave a (worldlineSpace (worldlineOfCoord Q))
      (t₁, worldlineSpace (worldlineOfCoord Q) t₁) = W t₁ := by
    rw [hws_eq ht₁.le, sourceWave_congr_eqOn hws_eq (x := (t₁, Q t₁)) ⟨ht₁.le, trivial⟩]
    exact (sourceWave_worldlineOfCoord_eq_W ha hV₀_one hsupp₀ hV₁.continuous hsupp₁ hsmall hsol
      t₁ ht₁.le).1
  have hu₁_eq : fourVelocity (worldlineOfCoord Q) (properTimeOfCoord (worldlineOfCoord Q) t₁) 1 =
      coordFourVelOne m_bare a V₀ V₁ Q p W t₁ := by
    rw [hvel1 t₁ ht₁.le, coordFourVelOne_def, coordFourVelOne_def, hW_match, hws_eq ht₁.le]
  exact ⟨V₀, V₁, worldlineOfCoord Q, p,
    jointField a V₀ V₁ (worldlineSpace (worldlineOfCoord Q)),
    hV₀, hsupp₀, hV₁, hsupp₁, hsmall, hc, hp_sol, hLipU, hLipz,
    contDiffOn_top_worldlineOfCoord hsol.zero_eval.1 hQ_top hθ1 hθ,
    ⟨t₁, ht₁, hu₁_eq ▸ hu₁_pos, (hws_eq ht₁.le).symm ▸ hQ_pos⟩,
    (theorem_asymptotic_rest ha hV₀_one hsupp₀ hV₁.continuous hsupp₁ hsmall hc).2.1⟩

end Papers.arxiv_2307_03149

end

end
