module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03187.Aerodynamics
public import Papers.arxiv_2301_03187.VariationalCalculus

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lagrange–d'Alembert Principle and Proposition 3

Formalizes Section 5.2 (`\label{alembert}`, `\label{eq17}`–`\label{eq19}`) and
Appendix C of `arXiv:2301.03187v2` under standard Lean axioms, building on the
Euler–Lagrange operators and $\mathrm{SO}(3)$ variation family in `VariationalCalculus`:

- **First variation & Proposition 3**: `firstVariation_action`,
  `prop3_lagrangeDAlembert_iff`.
- **Virtual work**: `hasDerivAt_aeroCenter_virtualDisp`,
  `infinitesimalAeroVirtualWork`, `wingAeroVirtualWork`, `jointTorqueVirtualWork`,
  `totalVirtualWork`, `paperTotalVirtualWork`, `wingAeroVirtualWork_eq`,
  `jointTorqueVirtualWork_eq`, `totalVirtualWork_eq`, `prop3_physical_equations`,
  `prop3_paper_virtualWork_equations`.
- **Witness**: `lagrangeDAlembert_action_variation_witness`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix MeasureTheory
open TauCeti (crossProductMatrix)
open scoped Matrix intervalIntegral Matrix.Norms.Elementwise

/-! ### 1. First Variation of Action and Proposition 3 -/

section ActionVariationAndProp3

private lemma clm_fin3_apply (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) :
    φ v = (fun k ↦ φ (stdBasis3 k)) ⬝ᵥ v := by
  conv_lhs => rw [show v = ∑ k : Fin 3, v k • stdBasis3 k from
    funext fun m ↦ by simp [stdBasis3_apply, Pi.single_apply]]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

private lemma contDiff_one_deriv {f : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

private lemma contDiff_expSkew_param {ξ : ℝ → Fin 3 → ℝ} (hξ : ContDiff ℝ 2 ξ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ NormedSpace.exp (q.2 • crossProductMatrix ℝ (ξ q.1))) :=
  contDiff_mat_iff.mpr fun r c ↦ by
    rw [show (fun q : ℝ × ℝ ↦ NormedSpace.exp (q.2 • crossProductMatrix ℝ (ξ q.1)) r c) =
        fun q : ℝ × ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ (q.2 • ξ q.1)) r c
      from funext fun q ↦ by rw [LinearMap.map_smul]]
    exact ((contDiff_expSkewEntry r c).of_le (by norm_num)).comp
      (contDiff_snd.smul ((hξ.of_le (by norm_num)).comp contDiff_fst))

private lemma contDiff_varied_angVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω ξ : ℝ → Fin 3 → ℝ}
    (hRO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) ((R t * crossProductMatrix ℝ (Ω t)) a b) t)
    (hΩ : ContDiff ℝ 1 Ω) (hξ : ContDiff ℝ 2 ξ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Dynamics.bodyAngularVel
      (R q.1 * NormedSpace.exp (q.2 • crossProductMatrix ℝ (ξ q.1)))
      (Dynamics.matrixEntryDeriv
        (fun s ↦ R s * NormedSpace.exp (q.2 • crossProductMatrix ℝ (ξ s))) q.1)) := by
  simp_rw [fun q : ℝ × ℝ ↦ bodyAngularVel_mul_exp_eq (ε := q.2) hRO (hRd q.1)
    (Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix (hRO q.1) rfl)
    (((hξ.of_le (by norm_num)).differentiable one_ne_zero q.1).hasDerivAt)]
  have hE := contDiff_expSkew_param hξ
  have hET : ContDiff ℝ 1
      (fun q : ℝ × ℝ ↦ (NormedSpace.exp (q.2 • crossProductMatrix ℝ (ξ q.1)))ᵀ) :=
    contDiff_mat_iff.mpr fun r c ↦ contDiff_mat_iff.mp hE c r
  have hD : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ expSkewTimeDerivMat (q.2 • ξ q.1) (deriv ξ q.1)) := by
    simp_rw [expSkewTimeDerivMat_def]
    exact contDiff_mat_iff.mpr fun r c ↦ ((contDiff_expSkewEntry r c).contDiff_fderiv_apply (m := 1)
      (by norm_num)).comp ((contDiff_snd.smul ((hξ.of_le (by norm_num)).comp contDiff_fst)).prodMk
        ((contDiff_one_deriv hξ).comp contDiff_fst))
  have hM := (contDiff_matMul3 (contDiff_matMul3 hET (contDiff_hat3 (hΩ.comp contDiff_fst)))
    hE).add (contDiff_snd.smul (contDiff_matMul3 hET hD))
  refine contDiff_pi.mpr fun k ↦ ?_; fin_cases k
  · change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ PaperLib.Dynamics.skewAxialVec _ 0)
    simp_rw [PaperLib.Dynamics.skewAxialVec_zero]; exact (contDiff_mat_iff.mp hM 1 2).neg
  · change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ PaperLib.Dynamics.skewAxialVec _ 1)
    simp_rw [PaperLib.Dynamics.skewAxialVec_one]; exact contDiff_mat_iff.mp hM 0 2
  · change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ PaperLib.Dynamics.skewAxialVec _ 2)
    simp_rw [PaperLib.Dynamics.skewAxialVec_two]; exact (contDiff_mat_iff.mp hM 0 1).neg

private lemma contDiff_varied_lagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    {cfg : ℝ → MultibodyConfig} {vel : ℝ → MultibodyVelocity}
    {δp η : ℝ → Fin 3 → ℝ} {ηw : Fin 4 → ℝ → Fin 3 → ℝ}
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hδp : ContDiff ℝ 2 δp) (hη : ContDiff ℝ 2 η) (hηw : ∀ i, ContDiff ℝ 2 (ηw i)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ lagrangian p geom
      (variedConfig cfg δp η ηw q.2 q.1) (variedVelocity cfg δp η ηw q.2 q.1)) := by
  have hz := contDiff_curve_stateVel hp hAB hAi hlin hangB hangW
  simp_rw [stateVelOf_def] at hz
  let posV : ℝ × ℝ → Fin 3 → ℝ := fun q ↦ (cfg q.1).body.position + q.2 • δp q.1
  let ABV : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun q ↦
    ((cfg q.1).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (q.2 • crossProductMatrix ℝ (η q.1))
  let AwV : ℝ × ℝ → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun q i ↦
    ((cfg q.1).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (q.2 • crossProductMatrix ℝ (ηw i q.1))
  let linV : ℝ × ℝ → Fin 3 → ℝ := fun q ↦ deriv (fun s ↦ (cfg s).body.position + q.2 • δp s) q.1
  let angBV : ℝ × ℝ → Fin 3 → ℝ := fun q ↦ variedBodyAngVel cfg η q.2 q.1
  let angWV : ℝ × ℝ → Fin 4 → Fin 3 → ℝ := fun q i ↦ variedWingAngVel cfg ηw i q.2 q.1
  have hlinV : ContDiff ℝ 1 linV := by
    rw [show linV = fun q : ℝ × ℝ ↦ (vel q.1).body.linVel + q.2 • deriv δp q.1 from funext fun q ↦
      ((hp q.1).add ((((hδp.of_le (by norm_num)).differentiable one_ne_zero
        q.1).hasDerivAt).const_smul q.2)).deriv]
    exact (hlin.comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_one_deriv hδp).comp contDiff_fst))
  rw [show (fun q : ℝ × ℝ ↦ lagrangian p geom (variedConfig cfg δp η ηw q.2 q.1)
        (variedVelocity cfg δp η ηw q.2 q.1)) =
      fun q : ℝ × ℝ ↦ lagrangianMat p geom (posV q) (ABV q) (AwV q)
        { body := { linVel := linV q, angVel := angBV q }, wings := { wingAngVel := angWV q } }
    from funext fun q ↦ by
      rw [lagrangian_eq_lagrangianMat]; simp only [variedConfig_body_position,
        variedConfig_body_attitude, variedConfig_wings_wing, variedVelocity_apply]; rfl]
  exact contDiff_lagrangianMat_comp p geom (((contDiff_fst.comp hz).comp contDiff_fst).add
    (contDiff_snd.smul ((hδp.of_le (by norm_num)).comp contDiff_fst)))
    (contDiff_matMul3 ((contDiff_fst.comp (contDiff_snd.comp hz)).comp contDiff_fst)
      (contDiff_expSkew_param hη))
    (fun i ↦ contDiff_matMul3 ((contDiff_pi.mp (contDiff_fst.comp (contDiff_snd.comp
      (contDiff_snd.comp hz))) i).comp contDiff_fst) (contDiff_expSkew_param (hηw i)))
    hlinV (by simpa only [angBV, variedBodyAngVel_def] using
      contDiff_varied_angVel (fun s ↦ (cfg s).body.attitude.2.1) hAB hangB hη)
    (fun i ↦ by simpa only [angWV, variedWingAngVel_def] using
      contDiff_varied_angVel (fun s ↦ ((cfg s).wings.wing i).2.1) (hAi i) (hangW i) (hηw i))

private lemma hasDerivAt_varied_lagrangian_zero (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) {cfg : ℝ → MultibodyConfig} {vel : ℝ → MultibodyVelocity}
    {δp η : ℝ → Fin 3 → ℝ} {ηw : Fin 4 → ℝ → Fin 3 → ℝ} {t : ℝ}
    (hp : ∀ s, HasDerivAt (fun τ ↦ (cfg τ).body.position) (vel s).body.linVel s)
    (hAB : ∀ a b, HasDerivAt (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i a b, HasDerivAt (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hδp : Differentiable ℝ δp) (hη : HasDerivAt η (deriv η t) t)
    (hηw : ∀ i, HasDerivAt (ηw i) (deriv (ηw i) t) t) :
    HasDerivAt
      (fun ε ↦ lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t))
      (lagrangianPosGrad p geom (cfg t) (vel t) ⬝ᵥ δp t +
        lagrangianLinVelGrad p geom (cfg t) (vel t) ⬝ᵥ deriv δp t +
        lagrangianBodyAngVelGrad p geom (cfg t) (vel t) ⬝ᵥ
          (deriv η t + (vel t).body.angVel ⨯₃ η t) -
        lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t) ⬝ᵥ η t +
        ∑ i : Fin 4, (lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ
            (deriv (ηw i) t + (vel t).wings.wingAngVel i ⨯₃ ηw i t) -
          lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i ⬝ᵥ ηw i t)) 0 := by
  have hΩB_eq := Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix (cfg t).body.attitude.2.1
    (rfl : ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      crossProductMatrix ℝ (vel t).body.angVel = _)
  have hΩi_eq : ∀ i, Dynamics.bodyAngularVel ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
      (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) = (vel t).wings.wingAngVel i :=
    fun i ↦ Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix ((cfg t).wings.wing i).2.1 rfl
  have hlin_eq : ∀ ε : ℝ, deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t =
      (vel t).body.linVel + ε • deriv δp t := fun ε ↦ by
    simp_rw [variedConfig_body_position]
    exact ((hp t).add ((hδp t).hasDerivAt.const_smul ε)).deriv
  have hd_add : ∀ a b : Fin 3 → ℝ, HasDerivAt (fun ε : ℝ ↦ a + ε • b) b 0 := fun a b ↦ by
    rw [hasDerivAt_pi]; intro k; change HasDerivAt (fun ε : ℝ ↦ a k + ε * b k) (b k) 0
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const (b k)).const_add _
  have hd_lin : HasDerivAt
      (fun ε : ℝ ↦ deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t)
      (deriv δp t) 0 := by simp_rw [hlin_eq]; exact hd_add (vel t).body.linVel (deriv δp t)
  have hZ := (hd_add (cfg t).body.position (δp t)).prodMk
    ((hasDerivAt_mat_iff.mpr (hasDerivAt_variedBodyAtt_eps cfg δp η ηw t)).prodMk
    ((hasDerivAt_pi.mpr fun i ↦
      hasDerivAt_mat_iff.mpr (hasDerivAt_variedWingAtt_eps cfg δp η ηw i t)).prodMk
    (hd_lin.prodMk ((hasDerivAt_variedBodyAngVel_eps cfg η hAB hΩB_eq hη).prodMk
      (hasDerivAt_pi.mpr fun i ↦
        hasDerivAt_variedWingAngVel_eps cfg ηw i (hAi i) (hΩi_eq i) (hηw i))))))
  have hZ0 : stateVelOf (variedConfig cfg δp η ηw 0 t) (variedVelocity cfg δp η ηw 0 t) =
      stateVelOf (cfg t) (vel t) := by
    have hvel0 : variedVelocity cfg δp η ηw 0 t = vel t := by
      have hB0 : variedBodyAngVel cfg η 0 t = (vel t).body.angVel := by
        rw [variedBodyAngVel_def]; dsimp only
        simp_rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
        rwa [Dynamics.matrixEntryDeriv_eq hAB]
      have hW0 : (fun i ↦ variedWingAngVel cfg ηw i 0 t) = (vel t).wings.wingAngVel := by
        ext i k; rw [variedWingAngVel_def]; dsimp only
        simp_rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
        rw [Dynamics.matrixEntryDeriv_eq (hAi i), hΩi_eq i]
      cases hv : vel t with
      | mk b w =>
        cases b; cases w; rw [variedVelocity_apply, hlin_eq 0, zero_smul, add_zero, hB0, hW0, hv]
    rw [variedConfig_zero, hvel0]
  have hcomp : (fun ε ↦ lagrangian p geom (variedConfig cfg δp η ηw ε t)
      (variedVelocity cfg δp η ηw ε t)) =
      fun ε ↦ lagrangianOnStateVel p geom ((cfg t).body.position + ε • δp t,
        ((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
        (fun i ↦ ((variedConfig cfg δp η ηw ε t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)),
        deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t,
        variedBodyAngVel cfg η ε t, fun i ↦ variedWingAngVel cfg ηw i ε t) := funext fun ε ↦ by
    rw [lagrangian_eq_lagrangianMat, lagrangianOnStateVel_apply, variedVelocity_apply,
      variedConfig_body_position]
  rw [hcomp]
  refine ((((contDiff_lagrangianOnStateVel p geom).differentiable (by simp)
    _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hZ).congr_deriv ?_)
  have hst0 : ((cfg t).body.position + (0 : ℝ) • δp t,
      ((variedConfig cfg δp η ηw 0 t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
      (fun i ↦ ((variedConfig cfg δp η ηw 0 t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)),
      deriv (fun s ↦ (variedConfig cfg δp η ηw 0 s).body.position) t,
      variedBodyAngVel cfg η 0 t, fun i ↦ variedWingAngVel cfg ηw i 0 t) =
      stateVelOf (variedConfig cfg δp η ηw 0 t) (variedVelocity cfg δp η ηw 0 t) := by
    rw [stateVelOf_apply, variedVelocity_apply, variedConfig_body_position]
  rw [hst0, hZ0]
  have hfd := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) (δp t) (η t) (deriv δp t)
    (deriv η t + (vel t).body.angVel ⨯₃ η t) (fun i ↦ ηw i t)
    (fun i ↦ deriv (ηw i) t + (vel t).wings.wingAngVel i ⨯₃ ηw i t)
  refine hfd.trans ?_; rw [Finset.sum_sub_distrib]; ring

private lemma integral_dotProduct_deriv_sub_eq_neg {u w ξ : ℝ → Fin 3 → ℝ} {t₀ t₁ : ℝ}
    (hu : ContDiff ℝ 1 u) (hw : Continuous w) (hξ : ContDiff ℝ 1 ξ)
    (hξ0 : ξ t₀ = 0) (hξ1 : ξ t₁ = 0) :
    (∫ t in t₀..t₁, (u t ⬝ᵥ deriv ξ t - w t ⬝ᵥ ξ t)) =
      -(∫ t in t₀..t₁, (deriv u t + w t) ⬝ᵥ ξ t) := by
  have hdu_c := hu.continuous_deriv le_rfl; have hdξ_c := hξ.continuous_deriv le_rfl
  have hibp : (∫ t in t₀..t₁, u t ⬝ᵥ deriv ξ t) = -(∫ t in t₀..t₁, deriv u t ⬝ᵥ ξ t) := by
    simp only [dotProduct]
    rw [(intervalIntegral_sum (f := fun k t ↦ u t k * deriv ξ t k) Finset.univ fun k _ ↦
        (((continuous_apply k).comp hu.continuous).mul
          ((continuous_apply k).comp hdξ_c)).intervalIntegrable (μ := volume) t₀ t₁).2,
      (intervalIntegral_sum (f := fun k t ↦ deriv u t k * ξ t k) Finset.univ fun k _ ↦
        (((continuous_apply k).comp hdu_c).mul
          ((continuous_apply k).comp hξ.continuous)).intervalIntegrable (μ := volume) t₀ t₁).2,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_pi.mp (hu.differentiable one_ne_zero t).hasDerivAt k)
      (fun t _ ↦ hasDerivAt_pi.mp (hξ.differentiable one_ne_zero t).hasDerivAt k)
      (((continuous_apply k).comp hdu_c).intervalIntegrable (μ := volume) t₀ t₁)
      (((continuous_apply k).comp hdξ_c).intervalIntegrable (μ := volume) t₀ t₁),
      hξ0, hξ1, Pi.zero_apply, mul_zero, mul_zero, sub_self, zero_sub]
  rw [intervalIntegral.integral_sub
    ((continuous_dot3 hu.continuous hdξ_c).intervalIntegrable (μ := volume) t₀ t₁)
    ((continuous_dot3 hw hξ.continuous).intervalIntegrable (μ := volume) t₀ t₁), hibp]
  have hadd := intervalIntegral.integral_add
    ((continuous_dot3 hdu_c hξ.continuous).intervalIntegrable (μ := volume) t₀ t₁)
    ((continuous_dot3 hw hξ.continuous).intervalIntegrable (μ := volume) t₀ t₁)
  simp_rw [← add_dotProduct] at hadd; linarith

/-- **First variation of the action integral (`\label{lhs}`, Appendix C)**:
along a $C^2$ kinematic trajectory `(cfg, vel)` and smooth fixed-endpoint variations
`(δp, η, ηw)` vanishing at `t₀` and `t₁`, differentiating the varied action integral at `ε = 0`
yields minus the integrated pairing of `(elTransLHS, elBodyRotLHS, elWingRotLHS)` with
`(δp, η, ηw)`. -/
theorem firstVariation_action (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity)
    (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (t₀ t₁ : ℝ)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hδp : ContDiff ℝ 2 δp) (hη : ContDiff ℝ 2 η) (hηw : ∀ i, ContDiff ℝ 2 (ηw i))
    (hδp0 : δp t₀ = 0) (hδp1 : δp t₁ = 0) (hη0 : η t₀ = 0) (hη1 : η t₁ = 0)
    (hηw0 : ∀ i, ηw i t₀ = 0) (hηw1 : ∀ i, ηw i t₁ = 0) :
    HasDerivAt (fun ε ↦ ∫ t in t₀..t₁,
        lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t))
      (-(∫ t in t₀..t₁, (elTransLHS p geom cfg vel t ⬝ᵥ δp t + elBodyRotLHS p geom cfg vel t ⬝ᵥ
        η t + ∑ i : Fin 4, elWingRotLHS p geom cfg vel i t ⬝ᵥ ηw i t))) 0 := by
  let G : ℝ × ℝ → ℝ := fun q ↦
    lagrangian p geom (variedConfig cfg δp η ηw q.2 q.1) (variedVelocity cfg δp η ηw q.2 q.1)
  have hG_cd := contDiff_varied_lagrangian p geom hp hAB hAi hlin hangB hangW hδp hη hηw
  let Ft : ℝ → ℝ → ℝ := fun t ε ↦ (fderiv ℝ G (t, ε)) (0, 1)
  have hFt_c : Continuous (Function.uncurry Ft) :=
    ((hG_cd.contDiff_fderiv_apply (m := 0) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  have hF_d : ∀ t ε, HasDerivAt (fun τ ↦ G (t, τ)) (Ft t ε) ε := fun t ε ↦
    (hG_cd.differentiable one_ne_zero (t, ε)).hasFDerivAt.comp_hasDerivAt ε
      ((hasDerivAt_const ε t).prodMk (hasDerivAt_id ε))
  refine (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn (F := fun t ε ↦ G (t, ε))
    (Ft := Ft) (A := min t₀ t₁) (B := max t₀ t₁) (δ := 1) (a := t₀) (t₀ := 0) (s := fun _ ↦ t₁)
    (s' := 0) zero_lt_one hG_cd.continuous.continuousOn hFt_c.continuousOn
    (fun t _ ε _ ↦ hF_d t ε) ⟨min_le_left _ _, le_max_left _ _⟩
    (Filter.Eventually.of_forall fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)
    (hasDerivAt_const (0 : ℝ) t₁)).congr_deriv ?_
  rw [mul_zero, zero_add]
  obtain ⟨hLin_cd, hBody_cd, hWing_cd, hElT_c, hElB_c, hElW_c⟩ :=
    contDiff_momentum_and_continuous_el p geom
      (contDiff_curve_stateVel hp hAB hAi hlin hangB hangW)
  have hδp1c : ContDiff ℝ 1 δp := hδp.of_le (by norm_num)
  have hη1c : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hηw1c : ∀ i, ContDiff ℝ 1 (ηw i) := fun i ↦ (hηw i).of_le (by norm_num)
  let wB : ℝ → Fin 3 → ℝ := fun t ↦ (vel t).body.angVel ⨯₃ lagrangianBodyAngVelGrad p geom
    (cfg t) (vel t) + lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t)
  let wW : Fin 4 → ℝ → Fin 3 → ℝ := fun i t ↦ (vel t).wings.wingAngVel i ⨯₃
    lagrangianWingAngVelGrad p geom (cfg t) (vel t) i +
    lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i
  have hFt0 : ∀ t, Ft t 0 =
      (lagrangianLinVelGrad p geom (cfg t) (vel t) ⬝ᵥ deriv δp t -
        (-lagrangianPosGrad p geom (cfg t) (vel t)) ⬝ᵥ δp t) +
      (lagrangianBodyAngVelGrad p geom (cfg t) (vel t) ⬝ᵥ deriv η t - wB t ⬝ᵥ η t) +
      ∑ i : Fin 4, (lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ deriv (ηw i) t -
        wW i t ⬝ᵥ ηw i t) := fun t ↦ by
    rw [(hF_d t 0).unique (hasDerivAt_varied_lagrangian_zero p geom hp (hAB t) (fun i ↦ hAi i t)
      (hδp1c.differentiable one_ne_zero) ((hη1c.differentiable one_ne_zero t).hasDerivAt)
      (fun i ↦ ((hηw1c i).differentiable one_ne_zero t).hasDerivAt))]
    have hws : ∀ i, lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ
          (deriv (ηw i) t + (vel t).wings.wingAngVel i ⨯₃ ηw i t) -
        lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i ⬝ᵥ ηw i t =
        lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ deriv (ηw i) t - wW i t ⬝ᵥ ηw i t :=
      fun i ↦ by simp only [wW, dotProduct_add, add_dotProduct, dotProduct_cross_swap]; ring
    simp_rw [hws]; simp only [wB, dotProduct_add, add_dotProduct, neg_dotProduct,
      dotProduct_cross_swap]; ring
  simp_rw [hFt0]
  have hPos_c : Continuous (fun t ↦ -lagrangianPosGrad p geom (cfg t) (vel t)) :=
    (hElT_c.sub (hLin_cd.continuous_deriv le_rfl)).congr fun t ↦ by
      ext k; change elTransLHS p geom cfg vel t k -
        deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t k = _
      rw [elTransLHS_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hwB_c : Continuous wB :=
    (hElB_c.sub (hBody_cd.continuous_deriv le_rfl)).congr fun t ↦ by
      ext k; change elBodyRotLHS p geom cfg vel t k -
        deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t k = wB t k
      rw [elBodyRotLHS_apply]; dsimp only [wB]; simp; ring
  have hwW_c : ∀ i, Continuous (wW i) := fun i ↦
    ((hElW_c i).sub ((hWing_cd i).continuous_deriv le_rfl)).congr fun t ↦ by
      ext k; change elWingRotLHS p geom cfg vel i t k -
        deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) i) t k = wW i t k
      rw [elWingRotLHS_apply]; dsimp only [wW]; simp; ring
  have hiT := ((continuous_dot3 hLin_cd.continuous
    (hδp1c.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) t₀ t₁).sub
    ((continuous_dot3 hPos_c hδp1c.continuous).intervalIntegrable (μ := volume) t₀ t₁)
  have hiB := ((continuous_dot3 hBody_cd.continuous
    (hη1c.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) t₀ t₁).sub
    ((continuous_dot3 hwB_c hη1c.continuous).intervalIntegrable (μ := volume) t₀ t₁)
  have hiW := intervalIntegral_sum (f := fun i t ↦
      lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ deriv (ηw i) t - wW i t ⬝ᵥ ηw i t)
    Finset.univ fun i _ ↦ ((continuous_dot3 (hWing_cd i).continuous
      ((hηw1c i).continuous_deriv le_rfl)).intervalIntegrable (μ := volume) t₀ t₁).sub
      ((continuous_dot3 (hwW_c i) (hηw1c i).continuous).intervalIntegrable (μ := volume) t₀ t₁)
  rw [intervalIntegral.integral_add (hiT.add hiB) hiW.1, intervalIntegral.integral_add hiT hiB,
    hiW.2, integral_dotProduct_deriv_sub_eq_neg hLin_cd hPos_c hδp1c hδp0 hδp1,
    integral_dotProduct_deriv_sub_eq_neg hBody_cd hwB_c hη1c hη0 hη1]
  have hT_eq : (∫ t in t₀..t₁,
      (deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t +
        -lagrangianPosGrad p geom (cfg t) (vel t)) ⬝ᵥ δp t) =
      ∫ t in t₀..t₁, elTransLHS p geom cfg vel t ⬝ᵥ δp t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [elTransLHS_def]; dsimp only; rw [sub_eq_add_neg]
  have hB_eq : (∫ t in t₀..t₁,
      (deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t + wB t) ⬝ᵥ η t) =
      ∫ t in t₀..t₁, elBodyRotLHS p geom cfg vel t ⬝ᵥ η t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [elBodyRotLHS_def]; dsimp only [wB]; rw [add_assoc]
  have hW_eq : (∑ i : Fin 4, ∫ t in t₀..t₁,
      (lagrangianWingAngVelGrad p geom (cfg t) (vel t) i ⬝ᵥ deriv (ηw i) t - wW i t ⬝ᵥ ηw i t)) =
      -(∑ i : Fin 4, ∫ t in t₀..t₁, elWingRotLHS p geom cfg vel i t ⬝ᵥ ηw i t) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_dotProduct_deriv_sub_eq_neg (hWing_cd i) (hwW_c i) (hηw1c i) (hηw0 i) (hηw1 i)]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
        simp [wW, elWingRotLHS_def, add_assoc]
  have hIntT := (continuous_dot3 hElT_c hδp1c.continuous).intervalIntegrable (μ := volume) t₀ t₁
  have hIntB := (continuous_dot3 hElB_c hη1c.continuous).intervalIntegrable (μ := volume) t₀ t₁
  have hIntW := intervalIntegral_sum (f := fun i t ↦ elWingRotLHS p geom cfg vel i t ⬝ᵥ ηw i t)
    Finset.univ fun i _ ↦
      (continuous_dot3 (hElW_c i) (hηw1c i).continuous).intervalIntegrable (μ := volume) t₀ t₁
  rw [hT_eq, hB_eq, hW_eq, intervalIntegral.integral_add (hIntT.add hIntB) hIntW.1,
    intervalIntegral.integral_add hIntT hIntB, hIntW.2]; ring

private lemma continuous_dot_of_tsupport_subset_Ioo {f ξ : ℝ → Fin 3 → ℝ} {t₀ t₁ : ℝ}
    (hf : ContinuousOn f (Set.Ioo t₀ t₁)) (hξ : Continuous ξ)
    (hsupp : tsupport ξ ⊆ Set.Ioo t₀ t₁) : Continuous (fun t ↦ f t ⬝ᵥ ξ t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t ∈ Set.Ioo t₀ t₁
  · have hf_at := hf.continuousAt (isOpen_Ioo.mem_nhds ht)
    rw [show (fun s ↦ f s ⬝ᵥ ξ s) = fun s ↦ f s 0 * ξ s 0 + f s 1 * ξ s 1 + f s 2 * ξ s 2
      from funext fun s ↦ by simp [dotProduct, Fin.sum_univ_three]]
    exact (((continuous_apply 0).continuousAt.comp hf_at).mul
      ((continuous_apply 0).continuousAt.comp hξ.continuousAt)).add
      (((continuous_apply 1).continuousAt.comp hf_at).mul
        ((continuous_apply 1).continuousAt.comp hξ.continuousAt)) |>.add
      (((continuous_apply 2).continuousAt.comp hf_at).mul
        ((continuous_apply 2).continuousAt.comp hξ.continuousAt))
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
      filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds fun hx ↦ ht (hsupp hx)] with
        s hs
      rw [image_eq_zero_of_notMem_tsupport hs, dotProduct_zero]))

private lemma eqOn_of_integral_contDiff_dotProduct_eq {a b : ℝ → Fin 3 → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (ha : ContinuousOn a (Set.Ioo t₀ t₁)) (hb : ContinuousOn b (Set.Ioo t₀ t₁))
    (hInt : ∀ ξ : ℝ → Fin 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo t₀ t₁ → (∫ t in t₀..t₁, a t ⬝ᵥ ξ t) = ∫ t in t₀..t₁, b t ⬝ᵥ ξ t) :
    ∀ t ∈ Set.Ioo t₀ t₁, a t = b t := by
  let d : ℝ → Fin 3 → ℝ := fun t ↦ a t - b t
  have hk : ∀ k : Fin 3, ∀ t ∈ Set.Ioo t₀ t₁, d t k = 0 := fun k ↦ by
    have hdk_c : ContinuousOn (fun t ↦ d t k) (Set.Ioo t₀ t₁) :=
      (continuous_apply k).comp_continuousOn (ha.sub hb)
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdk_c.locallyIntegrableOn measurableSet_Ioo) fun φ hφ_cd hφ_supp hφ_sub ↦ by
        let ξ : ℝ → Fin 3 → ℝ := fun t ↦ φ t • stdBasis3 k
        have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ := hφ_cd.smul contDiff_const
        have hξ_sub : tsupport ξ ⊆ Set.Ioo t₀ t₁ := (tsupport_smul_subset_left _ _).trans hφ_sub
        have h0 : (∫ t in t₀..t₁, d t ⬝ᵥ ξ t) = 0 := by
          simp_rw [d, sub_dotProduct]
          rw [intervalIntegral.integral_sub
            ((continuous_dot_of_tsupport_subset_Ioo ha hξ_cd.continuous hξ_sub).intervalIntegrable
              (μ := volume) t₀ t₁)
            ((continuous_dot_of_tsupport_subset_Ioo hb hξ_cd.continuous hξ_sub).intervalIntegrable
              (μ := volume) t₀ t₁), hInt ξ hξ_cd hφ_supp.smul_right hξ_sub, sub_self]
        rw [intervalIntegral.integral_of_le ht,
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero] at h0
        · exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp [ξ, dotProduct, stdBasis3_apply, Pi.single_apply, mul_comm])).trans h0
        · intro x hx; have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport
            fun hm ↦ hx (Set.Ioo_subset_Ioc_self (hφ_sub hm)); simp [ξ, hφx]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae)
      isOpen_Ioo hdk_c continuousOn_const
  intro t ht_m; ext k; exact sub_eq_zero.mp (hk k t ht_m)

/-- **Proposition 3 (Lagrange–d'Alembert variational equivalence)** `\label{prop3}`,
`\label{eq17}`–`\label{eq19}`:
for $t_0 \le t_1$, a $C^2$ kinematic trajectory `(cfg, vel)`, and continuous generalized forces
`f_p, f_B, f_w` on $(t_0, t_1)$, the Lagrange–d'Alembert principle holds for all smooth variations
compactly supported in $(t_0, t_1)$ if and only if `(elTransLHS, elBodyRotLHS, elWingRotLHS)`
equals `(f_p, f_B, f_w)` pointwise on $(t_0, t_1)$. -/
theorem prop3_lagrangeDAlembert_iff (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity)
    (f_p f_B : ℝ → Fin 3 → ℝ) (f_w : Fin 4 → ℝ → Fin 3 → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hfp : ContinuousOn f_p (Set.Ioo t₀ t₁)) (hfB : ContinuousOn f_B (Set.Ioo t₀ t₁))
    (hfw : ∀ i, ContinuousOn (f_w i) (Set.Ioo t₀ t₁)) :
    (∀ (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) δp → HasCompactSupport δp → tsupport δp ⊆ Set.Ioo t₀ t₁ →
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioo t₀ t₁ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ηw i)) → (∀ i, HasCompactSupport (ηw i)) →
      (∀ i, tsupport (ηw i) ⊆ Set.Ioo t₀ t₁) →
      -(deriv (fun ε ↦ ∫ t in t₀..t₁,
          lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t)) 0) =
        ∫ t in t₀..t₁, (f_p t ⬝ᵥ δp t + f_B t ⬝ᵥ η t + ∑ i : Fin 4, f_w i t ⬝ᵥ ηw i t)) ↔
    (∀ t ∈ Set.Ioo t₀ t₁, elTransLHS p geom cfg vel t = f_p t ∧
      elBodyRotLHS p geom cfg vel t = f_B t ∧
      ∀ i : Fin 4, elWingRotLHS p geom cfg vel i t = f_w i t) := by
  obtain ⟨_, _, _, hElT_c, hElB_c, hElW_c⟩ :=
    contDiff_momentum_and_continuous_el p geom
      (contDiff_curve_stateVel hp hAB hAi hlin hangB hangW)
  have hvan : ∀ {ξ : ℝ → Fin 3 → ℝ}, tsupport ξ ⊆ Set.Ioo t₀ t₁ → ξ t₀ = 0 ∧ ξ t₁ = 0 :=
    fun hsub ↦ ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl t₀) (hsub hm).1,
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl t₁) (hsub hm).2⟩
  have hzero_cd : ContDiff ℝ (⊤ : ℕ∞) (0 : ℝ → Fin 3 → ℝ) := contDiff_const
  constructor
  · intro hVar
    have hT := eqOn_of_integral_contDiff_dotProduct_eq ht hElT_c.continuousOn hfp
      fun δp hcd hsupp hsub ↦ by
        have hact := (firstVariation_action p geom cfg vel δp 0 0 t₀ t₁ hp hAB hAi hlin hangB
          hangW (hcd.of_le (by simp)) contDiff_const (fun _ ↦ contDiff_const) (hvan hsub).1
          (hvan hsub).2 rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)).deriv
        have heq := hVar δp 0 0 hcd hsupp hsub hzero_cd HasCompactSupport.zero (by simp)
          (fun _ ↦ hzero_cd) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
        rw [hact, neg_neg] at heq
        simpa only [Pi.zero_apply, dotProduct_zero, add_zero, Finset.sum_const_zero] using heq
    have hB := eqOn_of_integral_contDiff_dotProduct_eq ht hElB_c.continuousOn hfB
      fun η hcd hsupp hsub ↦ by
        have hact := (firstVariation_action p geom cfg vel 0 η 0 t₀ t₁ hp hAB hAi hlin hangB
          hangW contDiff_const (hcd.of_le (by simp)) (fun _ ↦ contDiff_const) rfl rfl
          (hvan hsub).1 (hvan hsub).2 (fun _ ↦ rfl) (fun _ ↦ rfl)).deriv
        have heq := hVar 0 η 0 hzero_cd HasCompactSupport.zero (by simp) hcd hsupp hsub
          (fun _ ↦ hzero_cd) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
        rw [hact, neg_neg] at heq
        simpa only [Pi.zero_apply, dotProduct_zero, zero_add, add_zero,
          Finset.sum_const_zero] using heq
    have hW : ∀ i : Fin 4, ∀ t ∈ Set.Ioo t₀ t₁, elWingRotLHS p geom cfg vel i t = f_w i t :=
      fun i ↦ eqOn_of_integral_contDiff_dotProduct_eq ht (hElW_c i).continuousOn (hfw i)
        fun ξ hcd hsupp hsub ↦ by
          let ηw : Fin 4 → ℝ → Fin 3 → ℝ := Pi.single i ξ
          have hηw_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ηw j) := fun j ↦ by
            by_cases h : j = i
            · subst h; simpa [ηw] using hcd
            · simpa [ηw, Pi.single_eq_of_ne h] using hzero_cd
          have hηw_supp : ∀ j, HasCompactSupport (ηw j) := fun j ↦ by
            by_cases h : j = i
            · subst h; simpa [ηw] using hsupp
            · simpa [ηw, Pi.single_eq_of_ne h] using HasCompactSupport.zero
          have hηw_sub : ∀ j, tsupport (ηw j) ⊆ Set.Ioo t₀ t₁ := fun j ↦ by
            by_cases h : j = i
            · subst h; simpa [ηw] using hsub
            · simp [ηw, Pi.single_eq_of_ne h]
          have hact := (firstVariation_action p geom cfg vel 0 0 ηw t₀ t₁ hp hAB hAi hlin hangB
            hangW contDiff_const contDiff_const (fun j ↦ (hηw_cd j).of_le (by simp)) rfl rfl rfl
            rfl (fun j ↦ (hvan (hηw_sub j)).1) (fun j ↦ (hvan (hηw_sub j)).2)).deriv
          have heq := hVar 0 0 ηw hzero_cd HasCompactSupport.zero (by simp) hzero_cd
            HasCompactSupport.zero (by simp) hηw_cd hηw_supp hηw_sub
          rw [hact, neg_neg] at heq
          have hsum : ∀ (g : Fin 4 → ℝ → Fin 3 → ℝ) t,
              (∑ j : Fin 4, g j t ⬝ᵥ ηw j t) = g i t ⬝ᵥ ξ t := fun g t ↦ by
            rw [Finset.sum_eq_single i (fun j _ h ↦ by simp [ηw, Pi.single_eq_of_ne h])
              (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [ηw]
          simpa only [Pi.zero_apply, dotProduct_zero, zero_add, hsum] using heq
    exact fun t hm ↦ ⟨hT t hm, hB t hm, fun i ↦ hW i t hm⟩
  · intro hEL δp η ηw hδp_cd _ hδp_sub hη_cd _ hη_sub hηw_cd _ hηw_sub
    have hact := (firstVariation_action p geom cfg vel δp η ηw t₀ t₁ hp hAB hAi hlin hangB hangW
      (hδp_cd.of_le (by simp)) (hη_cd.of_le (by simp)) (fun i ↦ (hηw_cd i).of_le (by simp))
      (hvan hδp_sub).1 (hvan hδp_sub).2 (hvan hη_sub).1 (hvan hη_sub).2
      (fun i ↦ (hvan (hηw_sub i)).1) (fun i ↦ (hvan (hηw_sub i)).2)).deriv
    rw [hact, neg_neg]; congr 1; ext t
    by_cases hm : t ∈ Set.Ioo t₀ t₁
    · obtain ⟨h1, h2, h3⟩ := hEL t hm; simp_rw [h1, h2, h3]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hm (hδp_sub h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hm (hη_sub h),
        fun i ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hm (hηw_sub i h)]

end ActionVariationAndProp3

/-! ### 2. Virtual Work Derivation -/

section VirtualWork

/-- Virtual displacement of an inertial wing-attached point
$\tilde{c}(\varepsilon) = p_\varepsilon + A_{B,\varepsilon} \mu_i +
A_{B,\varepsilon} A_{i,\varepsilon} c$ at $\varepsilon = 0$:
$\delta \tilde{c} = \delta p + A_B (\eta \times (\mu_i + A_i c)) +
A_B A_i (\eta_i \times c)$. -/
theorem hasDerivAt_aeroCenter_virtualDisp (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ)
    (i : Fin 4) (t : ℝ) (c : Fin 3 → ℝ) :
    let AB := ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
    let Ai := ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
    HasDerivAt (fun ε ↦ (variedConfig cfg δp η ηw ε t).body.position +
        ((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
        (((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          ((variedConfig cfg δp η ηw ε t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ c)
      (δp t + AB *ᵥ (η t ⨯₃ (geom.mu i + Ai *ᵥ c)) + (AB * Ai) *ᵥ (ηw i t ⨯₃ c)) 0 := by
  intro AB Ai
  have hd_p : HasDerivAt (fun ε : ℝ ↦ (cfg t).body.position + ε • δp t) (δp t) 0 :=
    hasDerivAt_pi.mpr fun k ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (δp t k)).const_add ((cfg t).body.position k)
  have hAB0 : ((variedConfig cfg δp η ηw 0 t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) = AB :=
    by simp [AB]
  have hAi0 : ((variedConfig cfg δp η ηw 0 t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) = Ai :=
    by simp [Ai]
  have hd_AB := hasDerivAt_variedBodyAtt_eps cfg δp η ηw t
  have hd_prod : ∀ r col, HasDerivAt (fun ε ↦
      (((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        ((variedConfig cfg δp η ηw ε t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) r col)
      ((AB * crossProductMatrix ℝ (η t) * Ai +
        AB * (Ai * crossProductMatrix ℝ (ηw i t))) r col) 0 := fun r col ↦
    (hasDerivAt_matrix_mul_entry hd_AB (hasDerivAt_variedWingAtt_eps cfg δp η ηw i t) r
      col).congr_deriv (by rw [hAB0, hAi0])
  have hd_μ := (Dynamics.hasDerivAt_mulVec_frame hd_AB
    (hasDerivAt_const (0 : ℝ) (geom.mu i))).congr_deriv (by rw [Matrix.mulVec_zero, zero_add])
  have hd_c := (Dynamics.hasDerivAt_mulVec_frame hd_prod
    (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by rw [Matrix.mulVec_zero, zero_add])
  simp_rw [variedConfig_body_position]
  refine ((hd_p.add hd_μ).add hd_c).congr_deriv ?_
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mul_assoc AB Ai,
    TauCeti.crossProductMatrix_mulVec, map_add, Matrix.mulVec_add]; abel

/-- Infinitesimal aerodynamic virtual work density at span coordinate `r` on wing `i`. -/
noncomputable def infinitesimalAeroVirtualWork (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η ηi : Fin 3 → ℝ) (i : Fin 4) (r : ℝ) : ℝ :=
  let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
  let Ai := (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
  let c := aeroCenter aero w geom cfg vel i r
  let dF := infinitesimalLift aero w geom cfg vel i r + infinitesimalDrag aero w geom cfg vel i r
  ((AB * Ai) *ᵥ dF) ⬝ᵥ (δp + AB *ᵥ (η ⨯₃ (geom.mu i + Ai *ᵥ c)) + (AB * Ai) *ᵥ (ηi ⨯₃ c))
theorem infinitesimalAeroVirtualWork_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η ηi : Fin 3 → ℝ) (i : Fin 4) :
    infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i = fun r ↦
      let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      let Ai := (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
      let c := aeroCenter aero w geom cfg vel i r
      let dF :=
        infinitesimalLift aero w geom cfg vel i r + infinitesimalDrag aero w geom cfg vel i r
      ((AB * Ai) *ᵥ dF) ⬝ᵥ (δp + AB *ᵥ (η ⨯₃ (geom.mu i + Ai *ᵥ c)) + (AB * Ai) *ᵥ (ηi ⨯₃ c)) :=
  by rfl
@[simp, grind =] theorem infinitesimalAeroVirtualWork_apply (aero : WingAeroLaw)
    (w : WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (δp η ηi : Fin 3 → ℝ) (i : Fin 4) (r : ℝ) :
    infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i r =
      let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      let Ai := (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
      let c := aeroCenter aero w geom cfg vel i r
      let dF :=
        infinitesimalLift aero w geom cfg vel i r + infinitesimalDrag aero w geom cfg vel i r
      ((AB * Ai) *ᵥ dF) ⬝ᵥ (δp + AB *ᵥ (η ⨯₃ (geom.mu i + Ai *ᵥ c)) + (AB * Ai) *ᵥ (ηi ⨯₃ c)) :=
  by rfl

/-- Span-integrated aerodynamic virtual work $\delta\mathcal{W}_i$ on wing `i`. -/
noncomputable def wingAeroVirtualWork (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η ηi : Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  ∫ r in (0 : ℝ)..geom.wingLength i,
    infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i r
theorem wingAeroVirtualWork_def (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η ηi : Fin 3 → ℝ) (i : Fin 4) : wingAeroVirtualWork aero w geom cfg vel δp η ηi i =
      ∫ r in (0 : ℝ)..geom.wingLength i,
        infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i r := by rfl
@[simp, grind =] theorem wingAeroVirtualWork_apply (aero : WingAeroLaw)
    (w : WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (δp η ηi : Fin 3 → ℝ) (i : Fin 4) :
    wingAeroVirtualWork aero w geom cfg vel δp η ηi i = ∫ r in (0 : ℝ)..geom.wingLength i,
      infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i r := by rfl

/-- Physical virtual work of internal joint torques $\tau_i$ acting between body and wings
with wing inertial virtual rotation $\eta_i^I = \eta_i + A_i^\top \eta$. -/
def jointTorqueVirtualWork (cfg : MultibodyConfig) (τ : Fin 4 → Fin 3 → ℝ)
    (η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 4,
  ((((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ
    (ηw i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ η)) + (-τ i) ⬝ᵥ η)
theorem jointTorqueVirtualWork_def (cfg : MultibodyConfig) (τ : Fin 4 → Fin 3 → ℝ)
    (η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) : jointTorqueVirtualWork cfg τ η ηw = ∑ i : Fin 4,
      ((((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ
        (ηw i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ η)) + (-τ i) ⬝ᵥ η) := by rfl
@[simp, grind =] theorem jointTorqueVirtualWork_apply (cfg : MultibodyConfig)
    (τ : Fin 4 → Fin 3 → ℝ) (η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) :
    jointTorqueVirtualWork cfg τ η ηw = ∑ i : Fin 4,
      ((((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ
        (ηw i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ η)) + (-τ i) ⬝ᵥ η) := by rfl

/-- Total physical virtual work $\delta\mathcal{W} = \delta\mathcal{W}_\tau +
\sum_{i=1}^4 \delta\mathcal{W}_i$. -/
noncomputable def totalVirtualWork (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) : ℝ :=
  jointTorqueVirtualWork cfg τ η ηw +
    ∑ i : Fin 4, wingAeroVirtualWork aero (w i) geom cfg vel δp η (ηw i) i
theorem totalVirtualWork_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) :
    totalVirtualWork aero w geom cfg vel τ δp η ηw = jointTorqueVirtualWork cfg τ η ηw +
      ∑ i : Fin 4, wingAeroVirtualWork aero (w i) geom cfg vel δp η (ηw i) i := by rfl
@[simp, grind =] theorem totalVirtualWork_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ)
    (ηw : Fin 4 → Fin 3 → ℝ) : totalVirtualWork aero w geom cfg vel τ δp η ηw =
      jointTorqueVirtualWork cfg τ η ηw +
        ∑ i : Fin 4, wingAeroVirtualWork aero (w i) geom cfg vel δp η (ηw i) i := by rfl

/-- Total virtual work expression stated in Appendix C of `arXiv:2301.03187v2`, yielding the
displayed right-hand sides of Proposition 3. -/
noncomputable def paperTotalVirtualWork (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) : ℝ :=
  let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
  (∑ i : Fin 4, (AB * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
      wingAeroForce aero (w i) geom cfg vel i) ⬝ᵥ δp +
    (∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        wingAeroForce aero (w i) geom cfg vel i) - τ i)) ⬝ᵥ η +
    ∑ i : Fin 4, (wingAeroTorque aero (w i) geom cfg vel i +
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i
theorem paperTotalVirtualWork_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) :
    paperTotalVirtualWork aero w geom cfg vel τ δp η ηw =
      let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      (∑ i : Fin 4, (AB * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) ⬝ᵥ δp +
        (∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroForce aero (w i) geom cfg vel i) - τ i)) ⬝ᵥ η +
        ∑ i : Fin 4, (wingAeroTorque aero (w i) geom cfg vel i +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i := by rfl
@[simp, grind =] theorem paperTotalVirtualWork_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ)
    (ηw : Fin 4 → Fin 3 → ℝ) : paperTotalVirtualWork aero w geom cfg vel τ δp η ηw =
      let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      (∑ i : Fin 4, (AB * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) ⬝ᵥ δp +
        (∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroForce aero (w i) geom cfg vel i) - τ i)) ⬝ᵥ η +
        ∑ i : Fin 4, (wingAeroTorque aero (w i) geom cfg vel i +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i := by rfl

/-- Exact cancellation of internal joint action–reaction torques on body virtual rotation $\eta$:
`jointTorqueVirtualWork cfg τ η ηw = ∑ i, (A_iᵀ *ᵥ τ i) ⬝ᵥ ηw i`. -/
theorem jointTorqueVirtualWork_eq (cfg : MultibodyConfig) (τ : Fin 4 → Fin 3 → ℝ)
    (η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ) : jointTorqueVirtualWork cfg τ η ηw =
      ∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i := by
  rw [jointTorqueVirtualWork_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ η)) = τ i ⬝ᵥ η := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff _ _).mp (cfg.wings.wing i).2.1, Matrix.one_mulVec]
  rw [dotProduct_add, hc, neg_dotProduct]; ring

private lemma dotProduct_ortho_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hR, Matrix.vecMul_one]

private lemma cross_mulVec_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R *ᵥ u) ⨯₃ (R *ᵥ v) = R *ᵥ (u ⨯₃ v) := by
  have hO := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  have hconj := congrArg (fun M ↦ M *ᵥ (R *ᵥ v))
    (Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup hR u)
  rw [TauCeti.crossProductMatrix_mulVec] at hconj
  rw [← hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc (R * crossProductMatrix ℝ u) Rᵀ R, hO,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]

private lemma dotProduct_mulVec_eq_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_cross_rot (a b c : Fin 3 → ℝ) : a ⬝ᵥ (b ⨯₃ c) = b ⬝ᵥ (c ⨯₃ a) := by
  simp [dotProduct, Fin.sum_univ_three, PaperLib.Dynamics.crossProduct_apply_zero,
    PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two]; ring

/-- Exact span-wise integration of the physical aerodynamic virtual work density on wing `i`:
$$\delta\mathcal{W}_i = (A_B A_i F_i) \cdot \delta p + (\mu_i \times (A_i F_i) + A_i M_i) \cdot
\eta + M_i \cdot \eta_i.$$ -/
theorem wingAeroVirtualWork_eq (aero : WingAeroLaw) (w : WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η ηi : Fin 3 → ℝ) (i : Fin 4)
    (hL : IntervalIntegrable
      (infinitesimalLift aero w geom cfg vel i) volume 0 (geom.wingLength i))
    (hD : IntervalIntegrable
      (infinitesimalDrag aero w geom cfg vel i) volume 0 (geom.wingLength i))
    (hM : IntervalIntegrable
      (infinitesimalTorque aero w geom cfg vel i) volume 0 (geom.wingLength i)) :
    let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
    let Ai := (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
    wingAeroVirtualWork aero w geom cfg vel δp η ηi i =
      ((AB * Ai) *ᵥ wingAeroForce aero w geom cfg vel i) ⬝ᵥ δp +
        (geom.mu i ⨯₃ (Ai *ᵥ wingAeroForce aero w geom cfg vel i) +
          Ai *ᵥ wingAeroTorque aero w geom cfg vel i) ⬝ᵥ η +
        wingAeroTorque aero w geom cfg vel i ⬝ᵥ ηi := by
  intro AB Ai
  let dF : ℝ → Fin 3 → ℝ := fun r ↦
    infinitesimalLift aero w geom cfg vel i r + infinitesimalDrag aero w geom cfg vel i r
  let dM := infinitesimalTorque aero w geom cfg vel i
  have hSO_B := cfg.body.attitude.2; have hSO_i := (cfg.wings.wing i).2
  let L1 := dotCLM3 (((AB * Ai)ᵀ *ᵥ δp) + (Aiᵀ *ᵥ (η ⨯₃ geom.mu i)))
  let L2 := dotCLM3 (Aiᵀ *ᵥ η + ηi)
  have hdF := hL.add hD
  have hcongr : (fun r ↦ infinitesimalAeroVirtualWork aero w geom cfg vel δp η ηi i r) =
      fun r ↦ L1 (dF r) + L2 (dM r) := funext fun r ↦ by
    rw [infinitesimalAeroVirtualWork_apply]
    let c := aeroCenter aero w geom cfg vel i r
    have h1 := dotProduct_mulVec_eq_transpose (AB * Ai) (dF r) δp
    have h2 : ((AB * Ai) *ᵥ dF r) ⬝ᵥ (AB *ᵥ (η ⨯₃ (geom.mu i + Ai *ᵥ c))) =
        (Aiᵀ *ᵥ (η ⨯₃ geom.mu i)) ⬝ᵥ dF r + (Aiᵀ *ᵥ η) ⬝ᵥ (c ⨯₃ dF r) := by
      rw [show η ⨯₃ (geom.mu i + Ai *ᵥ c) = η ⨯₃ geom.mu i + η ⨯₃ (Ai *ᵥ c) from by
          simp only [← TauCeti.crossProductMatrix_mulVec, map_add],
        ← Matrix.mulVec_mulVec, dotProduct_ortho_mulVec hSO_B.1, dotProduct_add,
        dotProduct_mulVec_eq_transpose Ai (dF r) (η ⨯₃ geom.mu i),
        dotProduct_cross_rot (Ai *ᵥ dF r) η (Ai *ᵥ c), cross_mulVec_of_mem_SO3 hSO_i c (dF r),
        dotProduct_comm η, dotProduct_mulVec_eq_transpose Ai (c ⨯₃ dF r) η]
    have h3 : ((AB * Ai) *ᵥ dF r) ⬝ᵥ ((AB * Ai) *ᵥ (ηi ⨯₃ c)) = ηi ⬝ᵥ (c ⨯₃ dF r) := by
      rw [dotProduct_ortho_mulVec (Submonoid.mul_mem _ hSO_B hSO_i).1,
        dotProduct_cross_rot (dF r) ηi c]
    change ((AB * Ai) *ᵥ dF r) ⬝ᵥ (δp + AB *ᵥ (η ⨯₃ (geom.mu i + Ai *ᵥ c)) +
      (AB * Ai) *ᵥ (ηi ⨯₃ c)) = _
    rw [dotProduct_add, dotProduct_add, h1, h2, h3]
    simp only [L1, L2, dotCLM3_apply, add_dotProduct, dM, infinitesimalTorque_def]; ring
  rw [wingAeroVirtualWork_def, hcongr,
    intervalIntegral.integral_add ⟨L1.integrable_comp hdF.1, L1.integrable_comp hdF.2⟩
      ⟨L2.integrable_comp hM.1, L2.integrable_comp hM.2⟩,
    L1.intervalIntegral_comp_comm hdF, L2.intervalIntegral_comp_comm hM]
  simp only [L1, L2, dotCLM3_apply, ← wingAeroForce_eq_integral aero w geom cfg vel i hL hD,
    ← wingAeroTorque_def, add_dotProduct, ← dotProduct_mulVec_eq_transpose]
  rw [dotProduct_cross_rot (Ai *ᵥ wingAeroForce aero w geom cfg vel i) η (geom.mu i),
    dotProduct_comm η (geom.mu i ⨯₃ _), dotProduct_comm ηi]; ring

/-- Total physical virtual work collected by virtual coordinates `δp`, `η`, `ηw`. -/
theorem totalVirtualWork_eq (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) (δp η : Fin 3 → ℝ) (ηw : Fin 4 → Fin 3 → ℝ)
    (hL : ∀ i, IntervalIntegrable
      (infinitesimalLift aero (w i) geom cfg vel i) volume 0 (geom.wingLength i))
    (hD : ∀ i, IntervalIntegrable
      (infinitesimalDrag aero (w i) geom cfg vel i) volume 0 (geom.wingLength i))
    (hM : ∀ i, IntervalIntegrable
      (infinitesimalTorque aero (w i) geom cfg vel i) volume 0 (geom.wingLength i)) :
    let AB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
    totalVirtualWork aero w geom cfg vel τ δp η ηw =
      (∑ i : Fin 4, (AB * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) ⬝ᵥ δp +
        (∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroForce aero (w i) geom cfg vel i) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroTorque aero (w i) geom cfg vel i)) ⬝ᵥ η +
        ∑ i : Fin 4, (wingAeroTorque aero (w i) geom cfg vel i +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i := by
  intro AB; rw [totalVirtualWork_def, jointTorqueVirtualWork_eq]
  simp_rw [fun i ↦
    wingAeroVirtualWork_eq aero (w i) geom cfg vel δp η (ηw i) i (hL i) (hD i) (hM i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_dotProduct, ← sum_dotProduct]
  have hw : (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i) +
      (∑ i : Fin 4, wingAeroTorque aero (w i) geom cfg vel i ⬝ᵥ ηw i) =
      ∑ i : Fin 4, (wingAeroTorque aero (w i) geom cfg vel i +
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i) ⬝ᵥ ηw i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_dotProduct, add_comm]
  dsimp only [AB] at hw ⊢; linarith [hw]

/-- Physical Lagrange–d'Alembert equations obtained from the exact virtual work `totalVirtualWork`
(including the aerodynamic wing-moment transmission $+A_i M_i$ and exact internal joint-torque
cancellation on $\eta$). -/
theorem prop3_physical_equations (p : BodyInertiaParams) (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (τ : Fin 4 → ℝ → Fin 3 → ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hL : ∀ t i, IntervalIntegrable
      (infinitesimalLift aero (w i) geom (cfg t) (vel t) i) volume 0 (geom.wingLength i))
    (hD : ∀ t i, IntervalIntegrable
      (infinitesimalDrag aero (w i) geom (cfg t) (vel t) i) volume 0 (geom.wingLength i))
    (hM : ∀ t i, IntervalIntegrable
      (infinitesimalTorque aero (w i) geom (cfg t) (vel t) i) volume 0 (geom.wingLength i))
    (hfp : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        wingAeroForce aero (w i) geom (cfg t) (vel t) i) (Set.Ioo t₀ t₁))
    (hfB : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) +
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroTorque aero (w i) geom (cfg t) (vel t) i)) (Set.Ioo t₀ t₁))
    (hfw : ∀ i, ContinuousOn (fun t ↦ wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) (Set.Ioo t₀ t₁)) :
    (∀ (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) δp → HasCompactSupport δp → tsupport δp ⊆ Set.Ioo t₀ t₁ →
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioo t₀ t₁ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ηw i)) → (∀ i, HasCompactSupport (ηw i)) →
      (∀ i, tsupport (ηw i) ⊆ Set.Ioo t₀ t₁) →
      -(deriv (fun ε ↦ ∫ t in t₀..t₁,
          lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t)) 0) =
        ∫ t in t₀..t₁, totalVirtualWork aero w geom (cfg t) (vel t) (fun i ↦ τ i t)
          (δp t) (η t) (fun i ↦ ηw i t)) ↔
    (∀ t ∈ Set.Ioo t₀ t₁,
      elTransLHS p geom cfg vel t = (∑ i : Fin 4,
        (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) ∧
      elBodyRotLHS p geom cfg vel t = (∑ i : Fin 4,
        (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroForce aero (w i) geom (cfg t) (vel t) i) +
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroTorque aero (w i) geom (cfg t) (vel t) i)) ∧
      ∀ i : Fin 4, elWingRotLHS p geom cfg vel i t =
        wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) := by
  simp_rw [fun (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ) t ↦
    totalVirtualWork_eq aero w geom (cfg t) (vel t) (fun i ↦ τ i t)
      (δp t) (η t) (fun i ↦ ηw i t) (hL t) (hD t) (hM t)]
  exact prop3_lagrangeDAlembert_iff p geom cfg vel _ _ _ ht hp hAB hAi hlin hangB hangW
    hfp hfB hfw

/-- Paper-faithful Proposition 3 equations (`\label{eq17}`–`\label{eq19}`) arising from the
paper's stated virtual work `paperTotalVirtualWork` in Appendix C. -/
theorem prop3_paper_virtualWork_equations (p : BodyInertiaParams) (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (τ : Fin 4 → ℝ → Fin 3 → ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hfp : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        wingAeroForce aero (w i) geom (cfg t) (vel t) i) (Set.Ioo t₀ t₁))
    (hfB : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) - τ i t)) (Set.Ioo t₀ t₁))
    (hfw : ∀ i, ContinuousOn (fun t ↦ wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) (Set.Ioo t₀ t₁)) :
    (∀ (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) δp → HasCompactSupport δp → tsupport δp ⊆ Set.Ioo t₀ t₁ →
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioo t₀ t₁ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ηw i)) → (∀ i, HasCompactSupport (ηw i)) →
      (∀ i, tsupport (ηw i) ⊆ Set.Ioo t₀ t₁) →
      -(deriv (fun ε ↦ ∫ t in t₀..t₁,
          lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t)) 0) =
        ∫ t in t₀..t₁, paperTotalVirtualWork aero w geom (cfg t) (vel t) (fun i ↦ τ i t)
          (δp t) (η t) (fun i ↦ ηw i t)) ↔
    (∀ t ∈ Set.Ioo t₀ t₁,
      elTransLHS p geom cfg vel t = (∑ i : Fin 4,
        (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) ∧
      elBodyRotLHS p geom cfg vel t = (∑ i : Fin 4,
        (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroForce aero (w i) geom (cfg t) (vel t) i) - τ i t)) ∧
      ∀ i : Fin 4, elWingRotLHS p geom cfg vel i t =
        wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
          ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) := by
  simpa only [paperTotalVirtualWork_apply] using
    prop3_lagrangeDAlembert_iff p geom cfg vel _ _ _ ht hp hAB hAi hlin hangB hangW hfp hfB hfw

end VirtualWork

/-! ### 3. Non-Triviality Witness -/

section Witnesses

/-- Non-trivial action-variation witness on a moving trajectory with non-identity $\mathrm{SO}(3)$
body and wing attitudes and a compactly supported smooth variation on $(0, 1)$. -/
theorem lagrangeDAlembert_action_variation_witness :
    ∃ (p : BodyInertiaParams) (geom : OrnithopterGeometry)
      (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      (cfg 0).body.attitude ≠ 1 ∧ δp (1 / 2) ≠ 0 ∧ η (1 / 2) ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) δp ∧ HasCompactSupport δp ∧ tsupport δp ⊆ Set.Ioo (0 : ℝ) 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioo (0 : ℝ) 1 ∧
      deriv (fun ε ↦ ∫ t in (0 : ℝ)..1,
        lagrangian p geom (variedConfig cfg δp η ηw ε t)
          (variedVelocity cfg δp η ηw ε t)) 0 ≠ 0 := by
  obtain ⟨ψ, hψ_cd, hψ_nn, _, hψ_out, hψ_one, hψ_int⟩ :=
    TauCeti.exists_contDiff_plateau (a := (1 / 4 : ℝ)) (b := 3 / 4) (δ := 1 / 8) (by norm_num)
  let p : BodyInertiaParams :=
    { bodyMass := 1, wingMass := fun _ ↦ 1 / 4, bodyInertia := 1,
      wingInertia := fun _ ↦ 1, gravity := 10 }
  let geom : OrnithopterGeometry := { mu := 0, kappa := 0, wingLength := fun _ ↦ 1 }
  let cfg : ℝ → MultibodyConfig := fun t ↦
    { body := { position := ![t, 0, 0], attitude := ⟨Dynamics.rotMatZ (Real.pi / 4 + t),
        Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ }
      wings := { wing := fun _ ↦ ⟨Dynamics.rotMatX (Real.pi / 6),
        Dynamics.rotMatX_mem_specialOrthogonalGroup _⟩ } }
  let vel : ℝ → MultibodyVelocity := fun _ ↦
    { body := { linVel := ![1, 0, 0], angVel := ![0, 0, 1] }, wings := { wingAngVel := 0 } }
  let δp : ℝ → Fin 3 → ℝ := fun t ↦ ψ t • stdBasis3 2
  let η : ℝ → Fin 3 → ℝ := fun t ↦ ψ t • stdBasis3 0
  let ηw : Fin 4 → ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
  have hψ_sub : tsupport ψ ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := closure_minimal (fun t ht ↦ by
    by_contra hn; exact ht (hψ_out t fun h ↦ hn (Set.Ioo_subset_Icc_self h))) isClosed_Icc
  have hψ_supp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc fun t ht ↦ hψ_sub (subset_tsupport ψ ht)
  have hIcc_sub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hAB_ne : (cfg 0).body.attitude ≠ 1 := fun h ↦ by
    have h00 : Dynamics.rotMatZ (Real.pi / 4 + 0) 0 0 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := congrFun₂ (congrArg Subtype.val h) 0 0
    rw [add_zero, Dynamics.rotMatZ_apply, Matrix.one_apply_eq] at h00
    change Real.cos (Real.pi / 4) = 1 at h00; rw [Real.cos_pi_div_four] at h00
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hψ_half : ψ (1 / 2) = 1 := hψ_one (1 / 2) ⟨by norm_num, by norm_num⟩
  have hδp_ne : δp (1 / 2) ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2; simp [δp, stdBasis3_apply] at h2; linarith
  have hη_ne : η (1 / 2) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [η, stdBasis3_apply] at h0; linarith
  have hp_d : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t := fun t ↦
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact hasDerivAt_id t
      · exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0
  have hAB_d : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t := fun t a b ↦ by
    simpa only [Function.comp_def, mul_one] using (Dynamics.hasDerivAt_rotMatZ (Real.pi / 4 + t)
      a b).comp t ((hasDerivAt_id t).const_add (Real.pi / 4))
  have hAi_d : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t := fun i t a b ↦ by
    simpa [cfg, vel] using hasDerivAt_const t (Dynamics.rotMatX (Real.pi / 6) a b)
  have hfv := (firstVariation_action p geom cfg vel δp η ηw 0 1 hp_d hAB_d hAi_d
    contDiff_const contDiff_const (fun _ ↦ contDiff_const)
    ((hψ_cd.of_le (by simp)).smul contDiff_const) ((hψ_cd.of_le (by simp)).smul contDiff_const)
    (fun _ ↦ contDiff_const) (by simp [δp, hψ_out 0 (by norm_num)])
    (by simp [δp, hψ_out 1 (by norm_num)]) (by simp [η, hψ_out 0 (by norm_num)])
    (by simp [η, hψ_out 1 (by norm_num)]) (fun _ ↦ rfl) (fun _ ↦ rfl)).deriv
  have hL_simp : ∀ (q : Fin 3 → ℝ) (AB : Matrix (Fin 3) (Fin 3) ℝ) (v ΩB : Fin 3 → ℝ),
      lagrangianMat p geom q AB (fun _ ↦ Dynamics.rotMatX (Real.pi / 6))
        { body := { linVel := v, angVel := ΩB }, wings := { wingAngVel := 0 } } =
        (v ⬝ᵥ v) + (5 / 2 : ℝ) * (ΩB ⬝ᵥ ΩB) + 20 * (stdBasis3 2 ⬝ᵥ q) := fun q AB v ΩB ↦ by
    have hO : (Dynamics.rotMatX (Real.pi / 6))ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mpr <| by
        rw [Matrix.transpose_transpose]
        exact (Matrix.mem_orthogonalGroup_iff _ _).mp
          (Dynamics.rotMatX_mem_specialOrthogonalGroup _).1
    simp only [lagrangianMat_apply, bodyKineticEnergy_apply, wingInertiaCOM_def, p, geom,
      Pi.zero_apply, Matrix.mulVec_zero, add_zero, zero_add, map_zero, Matrix.mul_zero,
      Matrix.one_mulVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, zero_pow two_ne_zero, smul_zero, dotProduct_ortho_mulVec hO]; ring
  have hsq_d : ∀ (w₀ : Fin 3 → ℝ),
      HasFDerivAt (fun u : Fin 3 → ℝ ↦ u ⬝ᵥ u) ((2 : ℝ) • dotCLM3 w₀) w₀ := fun w₀ ↦ by
    let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
    rw [show (fun u : Fin 3 → ℝ ↦ u ⬝ᵥ u) = fun u ↦ pr 0 u * pr 0 u + pr 1 u * pr 1 u +
      pr 2 u * pr 2 u from funext fun u ↦ by simp [pr, dotProduct, Fin.sum_univ_three]]
    refine ((((pr 0).hasFDerivAt.mul (pr 0).hasFDerivAt).add ((pr 1).hasFDerivAt.mul
      (pr 1).hasFDerivAt)).add ((pr 2).hasFDerivAt.mul (pr 2).hasFDerivAt)).congr_fderiv ?_
    ext w; simp [pr, dotCLM3_apply, dotProduct, Fin.sum_univ_three]; ring
  have hElT : ∀ s, elTransLHS p geom cfg vel s = ![0, 0, -20] := fun s ↦ by
    have hLin : ∀ r, lagrangianLinVelGrad p geom (cfg r) (vel r) = ![2, 0, 0] := fun r ↦ by
      ext k; rw [lagrangianLinVelGrad_apply, (show (fun v ↦ lagrangian p geom (cfg r)
          { vel r with body := { (vel r).body with linVel := v } }) = fun v ↦ (v ⬝ᵥ v) +
          ((5 / 2 : ℝ) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1]) + 20 *
            (stdBasis3 2 ⬝ᵥ ![r, 0, 0])) from funext fun v ↦ by
          rw [lagrangian_eq_lagrangianMat]; exact (hL_simp _ _ v _).trans (add_assoc _ _ _)),
        ((hsq_d ![1, 0, 0]).add_const _).fderiv]
      fin_cases k <;> simp [dotCLM3_apply, dotProduct, Fin.sum_univ_three, stdBasis3_apply]
    have hPos : lagrangianPosGrad p geom (cfg s) (vel s) = ![0, 0, 20] := by
      let φ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        (20 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
      ext k; rw [lagrangianPosGrad_apply, (show (fun q ↦ lagrangian p geom
          { cfg s with body := { (cfg s).body with position := q } } (vel s)) = fun q ↦
          ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] + (5 / 2 : ℝ) *
            ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1])) + φ q
        from funext fun q ↦ by rw [lagrangian_eq_lagrangianMat, hL_simp q _ _ _]; simp [φ,
          dotProduct, Fin.sum_univ_three, stdBasis3_apply]), (φ.hasFDerivAt.const_add _).fderiv]
      fin_cases k <;> simp [φ, stdBasis3_apply]
    ext k; rw [elTransLHS_apply]; simp_rw [hLin, hPos]; rw [deriv_const]; fin_cases k <;> simp
  have hElB : ∀ s, elBodyRotLHS p geom cfg vel s = 0 := fun s ↦ by
    have hBody : ∀ r, lagrangianBodyAngVelGrad p geom (cfg r) (vel r) = ![0, 0, 5] := fun r ↦ by
      ext k; rw [lagrangianBodyAngVelGrad_apply, (show (fun ω ↦ lagrangian p geom (cfg r)
          { vel r with body := { (vel r).body with angVel := ω } }) = fun ω ↦ (5 / 2 : ℝ) *
          (ω ⬝ᵥ ω) + ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] + 20 *
            (stdBasis3 2 ⬝ᵥ ![r, 0, 0])) from funext fun ω ↦ by
          rw [lagrangian_eq_lagrangianMat, hL_simp _ _ _ ω]; ring),
        (((hsq_d ![0, 0, 1]).const_mul (5 / 2 : ℝ)).add_const _).fderiv]
      fin_cases k <;> simp [dotCLM3_apply, dotProduct, Fin.sum_univ_three, stdBasis3_apply]
    have hAttB : lagrangianBodyAttRowCrossGrad p geom (cfg s) (vel s) = 0 := by
      let c₀ : ℝ := ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0]) + (5 / 2 : ℝ) *
        ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1]) + 20 * (stdBasis3 2 ⬝ᵥ ![s, 0, 0])
      ext k; rw [lagrangianBodyAttRowCrossGrad_apply, (show (fun M ↦ lagrangianMat p geom
          (cfg s).body.position M (fun i ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ))
          (vel s)) = fun _ ↦ c₀ from funext fun M ↦ hL_simp _ M _ _)]
      have hmr : ∀ j, matrixRowGrad (fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ c₀)
          ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) j = 0 := fun j ↦ by
        ext m; simp [matrixRowGrad_apply]
      simp_rw [hmr]; simp
    ext k; rw [elBodyRotLHS_apply]; simp_rw [hBody, hAttB]; rw [deriv_const]
    fin_cases k <;> simp [vel, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two]
  have hInt_val : (∫ t in (0 : ℝ)..1, (elTransLHS p geom cfg vel t ⬝ᵥ δp t +
      elBodyRotLHS p geom cfg vel t ⬝ᵥ η t +
        ∑ i : Fin 4, elWingRotLHS p geom cfg vel i t ⬝ᵥ ηw i t)) =
      -20 * ∫ t in (0 : ℝ)..1, ψ t := by
    simp_rw [fun t ↦ show elTransLHS p geom cfg vel t ⬝ᵥ δp t +
        elBodyRotLHS p geom cfg vel t ⬝ᵥ η t +
        ∑ i : Fin 4, elWingRotLHS p geom cfg vel i t ⬝ᵥ ηw i t = -20 * ψ t by
      rw [hElT t, hElB t]; simp [δp, ηw, dotProduct, Fin.sum_univ_three, stdBasis3_apply],
      intervalIntegral.integral_const_mul]
  have hInt_ge : (1 / 4 : ℝ) ≤ ∫ t in (0 : ℝ)..1, ψ t := by
    have hi1 := hψ_cd.continuous.intervalIntegrable (μ := volume) 0 (1 / 4)
    have hi2 := hψ_cd.continuous.intervalIntegrable (μ := volume) (1 / 4) (3 / 4)
    have hi3 := hψ_cd.continuous.intervalIntegrable (μ := volume) (3 / 4) 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
    linarith [hψ_int, intervalIntegral.integral_nonneg (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) fun x _ ↦ hψ_nn x,
      intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (3 / 4 : ℝ) ≤ 1)
        fun x _ ↦ hψ_nn x]
  refine ⟨p, geom, cfg, δp, η, ηw, hAB_ne, hδp_ne, hη_ne, hψ_cd.smul contDiff_const,
    hψ_supp.smul_right, (tsupport_smul_subset_left _ _).trans (hψ_sub.trans hIcc_sub),
    hψ_cd.smul contDiff_const, hψ_supp.smul_right,
    (tsupport_smul_subset_left _ _).trans (hψ_sub.trans hIcc_sub), ?_⟩
  rw [hfv, hInt_val]; linarith [hInt_ge]

end Witnesses

end Papers.arxiv_2301_03187
