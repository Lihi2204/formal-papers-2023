module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2303_14555.HopfPrequantum

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Geodesic Great-Circle Arcs, Horizontal Lifts, and the Hopf Segment Integral

This file formalizes geodesic great-circle arcs on `S²`, their unique horizontal lifts in the
Hopf prequantum bundle `(S³, hopfOneForm)`, and the explicit dihedral-angle formula for the line
integral of `hopfOneForm` along an arbitrary `C¹` lift of a geodesic segment, following Albert
Chern and Sadashige Ishida, *Area formula for spherical polygons via prequantization*
(`arXiv:2303.14555`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Pure-imaginary quaternion exponential and geodesic great-circle arcs**:
  `expImQuatSphere`, `coe_expImQuatSphere`, `greatCircleArc`, `coe_greatCircleArc`,
  `vecToImQuat_greatCircleArc`, `contMDiff_greatCircleArc`, `greatCircleArc_zero`,
  `greatCircleArc_one`, `greatCircleArc_self`, `coe_greatCircleArc_eq_slerp`.
- **Horizontal lift of a geodesic arc in `(S³, hopfOneForm)`**:
  `horizontalLiftArc`, `horizontalLiftArc_def`, `coe_horizontalLiftArc`,
  `contMDiff_horizontalLiftArc`, `horizontalLiftArc_zero`, `horizontalLiftArc_one`,
  `horizontalLiftArc_self`, `hopfMap_horizontalLiftArc`, `isHorizontalCurve_horizontalLiftArc`,
  `pathIntegral_hopfOneForm_horizontalLiftArc`, `eq_horizontalLiftArc_of_isHorizontalCurve`.
- **Hopf segment integral modulo `4π`, branch-cut real formula, and winding counterexample**:
  `pathIntegral_hopfOneForm_lift_mod_four_pi`,
  `pathIntegral_hopfOneForm_lift_mod_four_pi_of_forall`,
  `pathIntegral_hopfOneForm_lift_eq_two_mul_arg`,
  `pathIntegral_hopfOneForm_lift_eq_two_mul_arg_of_forall`,
  `exists_lift_pathIntegral_hopfOneForm_ne_two_mul_arg`.

## Source correspondence

- Pure-imaginary exponential and geodesic conjugation (`main.tex:300–304, 546–547`):
  `expImQuatSphere`, `greatCircleArc`, `contMDiff_greatCircleArc`, `greatCircleArc_zero`,
  `greatCircleArc_one`, `greatCircleArc_self`, `coe_greatCircleArc_eq_slerp`.
- Horizontal lift on `(S³, α)` (`\label{prop:horitontal_lift}`, `main.tex:544–598`):
  `horizontalLiftArc`, `hopfMap_horizontalLiftArc`, `isHorizontalCurve_horizontalLiftArc`,
  `pathIntegral_hopfOneForm_horizontalLiftArc`, `eq_horizontalLiftArc_of_isHorizontalCurve`.
- Segment integral (`\label{lem:SegmentIntegral}`, `main.tex:600–662`):
  `pathIntegral_hopfOneForm_lift_mod_four_pi`, `pathIntegral_hopfOneForm_lift_eq_two_mul_arg`.

## Formalization Notes

- **Omitted `mod 4π` in the single-edge segment integral (`\label{lem:SegmentIntegral}`,
  `main.tex:613`, `arXiv:2303.14555`)**: Equation (3.1) states the real-valued identity
  `∫_{\tilde\gamma} α = 2 arg(\bar{q}_1 Dihedral(p_0, p_1) q_0)` for *any* lift `\tilde\gamma`
  of the great-circle arc from `p_0` to `p_1`, dropping `mod 4π` because `arg` is treated as
  principal-valued while the fiber gauge angle `θ_t` can wind around `S¹` by `2π k` (`k ∈ ℤ`)
  without changing the endpoints `q_0, q_1`. We formalize:
  1. the unconditional congruence in `AddCircle (4 * Real.pi)` for every `C¹` lift
     (`pathIntegral_hopfOneForm_lift_mod_four_pi`),
  2. the exact equality in `ℝ` under the branch-cut hypothesis that the relative fiber ratio
     avoids `-1` along `[0, 1]` (`pathIntegral_hopfOneForm_lift_eq_two_mul_arg`), and
  3. a smooth counterexample lift over `(sphereI, sphereJ)` whose `hopfOneForm` integral equals
     `4π` while `2 arg(\bar{q}_1 Dihedral(p_0, p_1) q_0) = 0`
     (`exists_lift_pathIntegral_hopfOneForm_ne_two_mul_arg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

private local instance instNormedAlgebraRatQuat : NormedAlgebra ℚ ℍ[ℝ] :=
  NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. Pure-imaginary quaternion exponential in `S³` and great-circle geodesic arcs -/

private lemma star_exp_imQuat {v : ℍ[ℝ]} (hv : v.re = 0) :
    star (NormedSpace.exp v) = NormedSpace.exp (-v) := by
  rw [exp_imQuat hv, exp_imQuat (by simp [hv]), norm_neg, smul_neg, star_add,
    Quaternion.star_coe, Quaternion.star_smul, Quaternion.star_eq_neg.mpr hv, smul_neg]

private lemma norm_exp_imQuat {v : ℍ[ℝ]} (hv : v.re = 0) :
    ‖NormedSpace.exp v‖ = 1 := by
  have hnsq : ((Quaternion.normSq (NormedSpace.exp v) : ℝ) : ℍ[ℝ]) = 1 := by
    rw [← Quaternion.star_mul_self, star_exp_imQuat hv,
      ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl v)),
      neg_add_cancel, NormedSpace.exp_zero]
  have hnsq_real : Quaternion.normSq (NormedSpace.exp v) = 1 := by
    simpa using congrArg (fun x : ℍ[ℝ] ↦ x.re) hnsq
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hnsq_real, Real.sqrt_one]

/-- Exponential `exp v ∈ S³` of a pure-imaginary quaternion `v ∈ Im ℍ` (`v.re = 0`). -/
def expImQuatSphere (v : ℍ[ℝ]) (hv : v.re = 0) : S³ :=
  ⟨NormedSpace.exp v, mem_sphere_zero_iff_norm.mpr (norm_exp_imQuat hv)⟩

@[simp]
theorem coe_expImQuatSphere (v : ℍ[ℝ]) (hv : v.re = 0) :
    (expImQuatSphere v hv).1 = NormedSpace.exp v := by rfl

@[simp]
theorem expImQuatSphere_zero : expImQuatSphere 0 rfl = 1 := by
  apply Subtype.ext
  simp

private lemma exp_smul_imQuat {v : ℍ[ℝ]} (hv : v.re = 0) (t : ℝ) :
    NormedSpace.exp (t • v) =
      Real.cos (t * ‖v‖) • (1 : ℍ[ℝ]) + Real.sin (t * ‖v‖) • (‖v‖⁻¹ • v) := by
  rw [exp_imQuat (by simp [hv]), norm_smul, Real.norm_eq_abs, smul_smul, smul_smul]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have habs : |t| = -t := abs_of_neg htneg
        have hcos : Real.cos (|t| * ‖v‖) = Real.cos (t * ‖v‖) := by
          rw [habs, neg_mul, Real.cos_neg]
        have hsin : Real.sin (|t| * ‖v‖) / (|t| * ‖v‖) * t = Real.sin (t * ‖v‖) * ‖v‖⁻¹ := by
          rw [habs, neg_mul, Real.sin_neg]
          field_simp [ht0, hvn]
        rw [hcos, hsin]
        ext <;> simp
      · have habs : |t| = t := abs_of_pos htpos
        have hsin : Real.sin (|t| * ‖v‖) / (|t| * ‖v‖) * t = Real.sin (t * ‖v‖) * ‖v‖⁻¹ := by
          rw [habs]
          field_simp [ht0, hvn]
        rw [hsin, habs]
        ext <;> simp

private lemma contDiff_exp_half_smul_imQuat {v : ℍ[ℝ]} (hv : v.re = 0) {k : ℕ∞ω} :
    ContDiff ℝ k (fun t : ℝ ↦ NormedSpace.exp ((t / 2 : ℝ) • v)) := by
  have heq : (fun t : ℝ ↦ NormedSpace.exp ((t / 2 : ℝ) • v)) =
      fun t : ℝ ↦ Real.cos ((t / 2) * ‖v‖) • (1 : ℍ[ℝ]) +
        Real.sin ((t / 2) * ‖v‖) • (‖v‖⁻¹ • v) :=
    funext fun t ↦ exp_smul_imQuat hv (t / 2)
  have harg : ContDiff ℝ k (fun t : ℝ ↦ (t / 2) * ‖v‖) :=
    (contDiff_id.div_const 2).mul contDiff_const
  rw [heq]
  exact ((Real.contDiff_cos.comp harg).smul contDiff_const).add
    ((Real.contDiff_sin.comp harg).smul contDiff_const)

private lemma contMDiff_expImQuatSphere_half {v : ℍ[ℝ]} (hv : v.re = 0) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) k
      (fun t : ℝ ↦ expImQuatSphere ((t / 2 : ℝ) • v) (by simp [hv])) := by
  have hmem (t : ℝ) : NormedSpace.exp ((t / 2 : ℝ) • v) ∈ S³ :=
    (expImQuatSphere ((t / 2 : ℝ) • v) (by simp [hv])).2
  have hcod : (fun t : ℝ ↦ expImQuatSphere ((t / 2 : ℝ) • v) (by simp [hv])) =
      Set.codRestrict (fun t : ℝ ↦ NormedSpace.exp ((t / 2 : ℝ) • v)) S³ hmem :=
    funext fun _ ↦ rfl
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contDiff_exp_half_smul_imQuat hv).contMDiff hmem

private lemma re_conj_imQuat {q x : ℍ[ℝ]} (hx : x.re = 0) : (q * x * star q).re = 0 := by
  rw [← Quaternion.star_eq_neg]
  simp [mul_assoc, Quaternion.star_eq_neg.mpr hx]

/-- The parametrized great-circle geodesic arc `t ↦ exp(t v / 2) p₀ exp(-t v / 2)` on `S²`,
where `v = dihedralAxis p₀ p₁`. For `p₀ ≠ -p₁`, it connects `p₀` at `t = 0` to `p₁` at `t = 1`
with constant angular speed `arccos ⟪p₀, p₁⟫`. -/
def greatCircleArc (p₀ p₁ : S²) (t : ℝ) : S² :=
  ⟨imQuatToVec (NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁) * vecToImQuat p₀.1 *
      star (NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁))), by
    set r := NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁)
    have hr : ‖r‖ = 1 := norm_exp_imQuat (by simp)
    have hre : (r * vecToImQuat p₀.1 * star r).re = 0 := re_conj_imQuat (re_vecToImQuat p₀.1)
    rw [mem_sphere_zero_iff_norm, norm_imQuatToVec_of_re_eq_zero hre, norm_mul, norm_mul,
      Quaternion.norm_star, hr, vecToImQuat.norm_map, mem_sphere_zero_iff_norm.mp p₀.2,
      mul_one, mul_one]⟩

/-- Underlying vector in `EuclideanSpace ℝ (Fin 3)` of `greatCircleArc p₀ p₁ t`. -/
theorem coe_greatCircleArc (p₀ p₁ : S²) (t : ℝ) :
    (greatCircleArc p₀ p₁ t).1 =
      imQuatToVec (NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁) * vecToImQuat p₀.1 *
        star (NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁))) := by rfl

@[simp]
theorem vecToImQuat_greatCircleArc (p₀ p₁ : S²) (t : ℝ) :
    vecToImQuat (greatCircleArc p₀ p₁ t).1 =
      NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁) * vecToImQuat p₀.1 *
        star (NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁)) :=
  vecToImQuat_imQuatToVec_of_re_eq_zero (re_conj_imQuat (re_vecToImQuat p₀.1))

/-- The geodesic curve `greatCircleArc p₀ p₁ : ℝ → S²` is `C^k` for every smoothness `k`. -/
theorem contMDiff_greatCircleArc (p₀ p₁ : S²) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) k (greatCircleArc p₀ p₁) := by
  let starCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    LinearMap.toContinuousLinearMap
      { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  let r : ℝ → ℍ[ℝ] := fun t ↦ NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁)
  have hr : ContDiff ℝ k r := contDiff_exp_half_smul_imQuat (re_dihedralAxis p₀ p₁)
  let F : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ imQuatToVec.toContinuousLinearMap (r t * vecToImQuat p₀.1 * starCLM (r t))
  have hF : ContDiff ℝ k F :=
    imQuatToVec.toContinuousLinearMap.contDiff.comp
      ((hr.mul contDiff_const).mul (starCLM.contDiff.comp hr))
  have hmem (t : ℝ) : F t ∈ S² := (greatCircleArc p₀ p₁ t).2
  have hcod : greatCircleArc p₀ p₁ = Set.codRestrict F S² hmem :=
    funext fun _ ↦ rfl
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 2) hF.contMDiff hmem

@[simp]
theorem greatCircleArc_zero (p₀ p₁ : S²) : greatCircleArc p₀ p₁ 0 = p₀ := by
  apply Subtype.ext; apply vecToImQuat.injective
  simp

@[simp]
theorem greatCircleArc_one {p₀ p₁ : S²} (h : p₀ ≠ -p₁) : greatCircleArc p₀ p₁ 1 = p₁ := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [vecToImQuat_greatCircleArc, show (1 / 2 : ℝ) = (1 : ℝ) / 2 from rfl,
    exp_half_dihedralAxis h, dihedralSphere_conj h]

@[simp]
theorem greatCircleArc_self (p : S²) (t : ℝ) : greatCircleArc p p t = p := by
  apply Subtype.ext; apply vecToImQuat.injective
  simp

/-- Spherical linear interpolation (`slerp`) formula for `greatCircleArc p₀ p₁ t` when `p₀ ≠ p₁`
and `p₀ ≠ -p₁`: every point on the arc is an explicit linear combination of `p₀` and `p₁` with
constant angular speed `arccos ⟪p₀, p₁⟫`. -/
theorem coe_greatCircleArc_eq_slerp {p₀ p₁ : S²} (hpp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    (greatCircleArc p₀ p₁ t).1 =
      Real.cos (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ) • p₀.1 +
        (Real.sin (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ) /
          Real.sin (Real.arccos ⟪p₀.1, p₁.1⟫_ℝ)) • (p₁.1 - ⟪p₀.1, p₁.1⟫_ℝ • p₀.1) := by
  set c := ⟪p₀.1, p₁.1⟫_ℝ
  set θ := Real.arccos c
  set w := WithLp.toLp 2 (WithLp.ofLp p₀.1 ⨯₃ WithLp.ofLp p₁.1)
  have hc_gt : -1 < c := by linarith [one_add_inner_pos_of_ne_neg h]
  have hc_le : c ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp p₀.2, mem_sphere_zero_iff_norm.mp p₁.2] using
      real_inner_le_norm p₀.1 p₁.1
  have hc_lt : c < 1 := lt_of_le_of_ne hc_le fun hc1 ↦ hpp <| Subtype.ext <| sub_eq_zero.mp <|
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p₀.2, mem_sphere_zero_iff_norm.mp p₁.2]
      linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hc_gt
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_eq : Real.sin θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    rw [hsin_eq, Real.sq_sqrt (by nlinarith)]
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    have hdot (u v : EuclideanSpace ℝ (Fin 3)) : WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, Matrix.vec3_dotProduct]
      simp [mul_comm, add_assoc]
    rw [← real_inner_self_eq_norm_sq, ← hdot, cross_dot_cross, hdot p₀ p₀, hdot p₁ p₁,
      hdot p₀ p₁, hdot p₁ p₀, real_inner_comm p₀.1 p₁.1,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p₀.2, mem_sphere_zero_iff_norm.mp p₁.2]
    dsimp only [c]
    ring
  have hw_norm : ‖w‖ = Real.sin θ := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq, ← hsin_eq]
  have hnorm_ax : ‖dihedralAxis p₀ p₁‖ = θ := norm_dihedralAxis_of_ne_neg h
  have hunit_ax : ‖dihedralAxis p₀ p₁‖⁻¹ • dihedralAxis p₀ p₁ =
      (Real.sin θ)⁻¹ • vecToImQuat w := by
    rw [hnorm_ax, dihedralAxis_def]
    change θ⁻¹ • (θ / ‖w‖) • vecToImQuat w = (Real.sin θ)⁻¹ • vecToImQuat w
    rw [hw_norm, smul_smul]
    congr 1
    field_simp [hθ_pos.ne', hsin_pos.ne']
  set a := Real.cos (t * θ / 2)
  set b := Real.sin (t * θ / 2) * (Real.sin θ)⁻¹
  have hexp_eq : NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁) =
      a • (1 : ℍ[ℝ]) + b • vecToImQuat w := by
    rw [exp_smul_imQuat (re_dihedralAxis p₀ p₁), hunit_ax, hnorm_ax,
      show t / 2 * θ = t * θ / 2 by ring, smul_smul]
  have hp₀_sq : WithLp.ofLp p₀.1 0 ^ 2 + WithLp.ofLp p₀.1 1 ^ 2 + WithLp.ofLp p₀.1 2 ^ 2 = 1 := by
    have h1 : ⟪p₀.1, p₀.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.2, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
    simpa [sq, add_assoc] using h1
  have hc_coord : c = WithLp.ofLp p₀.1 0 * WithLp.ofLp p₁.1 0 +
      WithLp.ofLp p₀.1 1 * WithLp.ofLp p₁.1 1 + WithLp.ofLp p₀.1 2 * WithLp.ofLp p₁.1 2 := by
    dsimp only [c]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm, add_assoc]
  have hcomm_w : vecToImQuat w * vecToImQuat p₀.1 - vecToImQuat p₀.1 * vecToImQuat w =
      (2 : ℝ) • vecToImQuat (p₁.1 - c • p₀.1) := by
    ext
    · simp [vecToImQuat_apply]; ring
    · simp [w, vecToImQuat_apply, cross_apply, hc_coord]
      linear_combination 2 * WithLp.ofLp p₁.1 0 * hp₀_sq
    · simp [w, vecToImQuat_apply, cross_apply, hc_coord]
      linear_combination 2 * WithLp.ofLp p₁.1 1 * hp₀_sq
    · simp [w, vecToImQuat_apply, cross_apply, hc_coord]
      linear_combination 2 * WithLp.ofLp p₁.1 2 * hp₀_sq
  have hconj_w : vecToImQuat w * vecToImQuat p₀.1 * vecToImQuat w =
      (1 - c ^ 2) • vecToImQuat p₀.1 := by
    have hw_orth : ⟪w, p₀.1⟫_ℝ = 0 := by
      rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_three]
      have hd := dot_self_cross (WithLp.ofLp p₀.1) (WithLp.ofLp p₁.1)
      rw [Matrix.vec3_dotProduct] at hd
      simp [w] at hd ⊢
      linarith
    have hanti : vecToImQuat w * vecToImQuat p₀.1 = -(vecToImQuat p₀.1 * vecToImQuat w) := by
      rw [vecToImQuat_mul_vecToImQuat, vecToImQuat_mul_vecToImQuat, real_inner_comm w p₀.1,
        hw_orth, ← cross_anticomm (WithLp.ofLp w) (WithLp.ofLp p₀.1), WithLp.toLp_neg, map_neg]
      ext <;> simp
    have hw_qsq : vecToImQuat w * vecToImQuat w = -((1 - c ^ 2 : ℝ) : ℍ[ℝ]) := by
      have hw_self : ⟪w, w⟫_ℝ = 1 - c ^ 2 := by rw [real_inner_self_eq_norm_sq, hw_sq]
      rw [vecToImQuat_mul_vecToImQuat, hw_self, cross_self]
      ext <;> simp
    calc vecToImQuat w * vecToImQuat p₀.1 * vecToImQuat w
        = -(vecToImQuat p₀.1 * (vecToImQuat w * vecToImQuat w)) := by
          rw [hanti, neg_mul, mul_assoc]
      _ = (1 - c ^ 2) • vecToImQuat p₀.1 := by
          rw [hw_qsq, mul_neg, neg_neg, Quaternion.mul_coe_eq_smul]
  have hcos_double : Real.cos (t * θ) = a ^ 2 - Real.sin (t * θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t * θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (t * θ / 2)
    rw [show 2 * (t * θ / 2) = t * θ by ring] at h2
    dsimp only [a]
    linarith
  have hsin_double : Real.sin (t * θ) = 2 * a * Real.sin (t * θ / 2) := by
    have h2 := Real.sin_two_mul (t * θ / 2)
    rw [show 2 * (t * θ / 2) = t * θ by ring] at h2
    dsimp only [a]
    linarith
  have hb_sq : b ^ 2 * (1 - c ^ 2) = Real.sin (t * θ / 2) ^ 2 := by
    have h1mc : 1 - c ^ 2 ≠ 0 := by nlinarith
    dsimp only [b]
    rw [mul_pow, inv_pow, hsin_sq, mul_assoc, inv_mul_cancel₀ h1mc, mul_one]
  apply vecToImQuat.injective
  rw [vecToImQuat_greatCircleArc, hexp_eq, map_add, map_smul, map_smul]
  have hstar_r : star (a • (1 : ℍ[ℝ]) + b • vecToImQuat w) =
      a • (1 : ℍ[ℝ]) - b • vecToImQuat w := by
    rw [star_add, Quaternion.star_smul, star_one, Quaternion.star_smul, star_vecToImQuat,
      smul_neg, sub_eq_add_neg]
  rw [hstar_r]
  calc (a • (1 : ℍ[ℝ]) + b • vecToImQuat w) * vecToImQuat p₀.1 *
          (a • (1 : ℍ[ℝ]) - b • vecToImQuat w)
      = (a ^ 2) • vecToImQuat p₀.1 +
          (a * b) • (vecToImQuat w * vecToImQuat p₀.1 - vecToImQuat p₀.1 * vecToImQuat w) -
          (b ^ 2) • (vecToImQuat w * vecToImQuat p₀.1 * vecToImQuat w) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
        ext <;> simp <;> ring
    _ = (a ^ 2 - b ^ 2 * (1 - c ^ 2)) • vecToImQuat p₀.1 +
          (2 * a * b) • vecToImQuat (p₁.1 - c • p₀.1) := by
        rw [hcomm_w, hconj_w, smul_smul, smul_smul]
        ext <;> simp <;> ring
    _ = Real.cos (t * θ) • vecToImQuat p₀.1 +
          (Real.sin (t * θ) / Real.sin θ) • vecToImQuat (p₁.1 - c • p₀.1) := by
        rw [hb_sq, ← hcos_double]
        congr 2
        dsimp only [b]
        rw [hsin_double, div_eq_mul_inv]
        ring

/-! ### 2. Horizontal lift of a great-circle geodesic arc in `(S³, hopfOneForm)` -/

/-- The horizontal lift `t ↦ exp(t v / 2) * q` in `S³` of `greatCircleArc p₀ p₁` starting at
`q ∈ π⁻¹(p₀)`, where `v = dihedralAxis p₀ p₁`. -/
def horizontalLiftArc (p₀ p₁ : S²) (q : S³) (t : ℝ) : S³ :=
  expImQuatSphere ((t / 2 : ℝ) • dihedralAxis p₀ p₁) (by simp) * q

/-- Unfolding identity for `horizontalLiftArc`. -/
theorem horizontalLiftArc_def (p₀ p₁ : S²) (q : S³) (t : ℝ) :
    horizontalLiftArc p₀ p₁ q t =
      expImQuatSphere ((t / 2 : ℝ) • dihedralAxis p₀ p₁) (by simp) * q := by rfl

@[simp]
theorem coe_horizontalLiftArc (p₀ p₁ : S²) (q : S³) (t : ℝ) :
    (horizontalLiftArc p₀ p₁ q t).1 =
      NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁) * q.1 := by rfl

/-- The curve `horizontalLiftArc p₀ p₁ q : ℝ → S³` is `C^k` for every smoothness `k`. -/
theorem contMDiff_horizontalLiftArc (p₀ p₁ : S²) (q : S³) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) k (horizontalLiftArc p₀ p₁ q) :=
  contMDiff_mul_sphereQuat.comp
    ((contMDiff_expImQuatSphere_half (re_dihedralAxis p₀ p₁)).prodMk contMDiff_const)

@[simp]
theorem horizontalLiftArc_zero (p₀ p₁ : S²) (q : S³) :
    horizontalLiftArc p₀ p₁ q 0 = q := by
  apply Subtype.ext
  simp

@[simp]
theorem horizontalLiftArc_one {p₀ p₁ : S²} (h : p₀ ≠ -p₁) (q : S³) :
    horizontalLiftArc p₀ p₁ q 1 = dihedralSphere p₀ p₁ h * q := by
  apply Subtype.ext
  rw [coe_horizontalLiftArc, Metric.unitSphere.coe_mul,
    show (1 / 2 : ℝ) = (1 : ℝ) / 2 from rfl, exp_half_dihedralAxis h]

@[simp]
theorem horizontalLiftArc_self (p : S²) (q : S³) (t : ℝ) :
    horizontalLiftArc p p q t = q := by
  apply Subtype.ext
  simp

/-- `horizontalLiftArc p₀ p₁ q` projects under `hopfMap` to `greatCircleArc p₀ p₁` whenever
`hopfMap q = p₀`. -/
theorem hopfMap_horizontalLiftArc {p₀ p₁ : S²} {q : S³} (hq : hopfMap q = p₀) (t : ℝ) :
    hopfMap (horizontalLiftArc p₀ p₁ q t) = greatCircleArc p₀ p₁ t := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [horizontalLiftArc_def, vecToImQuat_hopfMap_mul, hq, coe_expImQuatSphere,
    vecToImQuat_greatCircleArc]

/-- **Horizontal lift theorem**: for any `q ∈ S³` with `hopfMap q = p₀`, `horizontalLiftArc p₀ p₁ q`
is horizontal with respect to `hopfOneForm` on every parameter interval `[[a, b]]`. -/
theorem isHorizontalCurve_horizontalLiftArc {p₀ p₁ : S²} {q : S³} (hq : hopfMap q = p₀)
    (a b : ℝ) :
    IsHorizontalCurve (𝓡 3) hopfOneForm (horizontalLiftArc p₀ p₁ q) a b := by
  rw [isHorizontalCurve_def]
  intro t _
  let γ : ℝ → S³ := horizontalLiftArc p₀ p₁ q
  set v : ℍ[ℝ] := dihedralAxis p₀ p₁
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t :=
    ((contMDiff_horizontalLiftArc p₀ p₁ q (k := 1)).mdifferentiableAt one_ne_zero)
  have hd₁ : HasDerivAt (Subtype.val ∘ γ)
      (mvfderiv (𝓡 3) Subtype.val (γ t) (Manifold.curveVelocity (𝓡 3) γ t)) t :=
    Manifold.hasDerivAt_comp_curve
      ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity hγ_diff)
  have hfun : Subtype.val ∘ γ =
      fun s : ℝ ↦ NormedSpace.exp (s • ((1 / 2 : ℝ) • v)) * q.1 :=
    funext fun s ↦ by
      change NormedSpace.exp ((s / 2 : ℝ) • v) * q.1 =
        NormedSpace.exp (s • ((1 / 2 : ℝ) • v)) * q.1
      rw [smul_smul, show s / 2 = s * (1 / 2) by ring]
  have hd₂ : HasDerivAt (Subtype.val ∘ γ)
      ((NormedSpace.exp (t • ((1 / 2 : ℝ) • v)) * ((1 / 2 : ℝ) • v)) * q.1) t := by
    rw [hfun]
    exact (hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • v) t).mul_const q.1
  change hopfOneForm.1 (γ t) ![Manifold.curveVelocity (𝓡 3) γ t] = 0
  rw [hopfOneForm_apply_eq_dq_mul_i_star_q]
  simp only [Matrix.cons_val_zero]
  rw [hd₁.unique hd₂]
  set r : ℍ[ℝ] := NormedSpace.exp ((t / 2 : ℝ) • v)
  have hr_eq : NormedSpace.exp (t • ((1 / 2 : ℝ) • v)) = r := by
    dsimp only [r]
    rw [smul_smul, show t * (1 / 2) = t / 2 by ring]
  have hγt : (γ t).1 = r * q.1 := rfl
  have hr_star : star r * r = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      norm_exp_imQuat (by simp [v]), mul_one, Quaternion.coe_one]
  have hqp₀ : q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1 = vecToImQuat p₀.1 := by
    rw [← vecToImQuat_hopfMap, hq]
  have hre_comm (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
    simp only [Quaternion.re_mul]; ring
  have hre_orth : (v * vecToImQuat p₀.1).re = 0 := by
    have hin := inner_vecToImQuat_dihedralAxis_left p₀ p₁
    rw [Quaternion.inner_def, Quaternion.star_eq_neg.mpr (re_dihedralAxis p₀ p₁),
      mul_neg, Quaternion.re_neg, neg_eq_zero] at hin
    rw [hre_comm]
    exact hin
  rw [hr_eq, hγt, star_mul]
  have hprod : r * ((1 / 2 : ℝ) • v) * q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (star q.1 * star r) =
      (1 / 2 : ℝ) • (r * (v * vecToImQuat p₀.1) * star r) := by
    rw [← hqp₀]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hre_cyc : (r * (v * vecToImQuat p₀.1) * star r).re = (v * vecToImQuat p₀.1).re := by
    rw [hre_comm _ (star r), ← mul_assoc, hr_star, one_mul]
  rw [hprod, Quaternion.re_smul, hre_cyc, hre_orth, smul_zero, mul_zero]

/-- The line integral of `hopfOneForm` along `horizontalLiftArc p₀ p₁ q` (`hopfMap q = p₀`)
vanishes on every parameter interval `a..b`. -/
theorem pathIntegral_hopfOneForm_horizontalLiftArc {p₀ p₁ : S²} {q : S³}
    (hq : hopfMap q = p₀) (a b : ℝ) :
    TauCeti.pathIntegral hopfOneForm.1 (horizontalLiftArc p₀ p₁ q) a b = 0 :=
  (isHorizontalCurve_horizontalLiftArc hq a b).pathIntegral_eq_zero

/-! ### 3. Smooth `[0, 1]` reparametrization, horizontal-lift uniqueness, and segment integral -/

private def unitClampParam (x : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * x) ^ 2

private lemma unitClampParam_zero : unitClampParam 0 = 0 := by
  simp [unitClampParam]

private lemma unitClampParam_one : unitClampParam 1 = 1 := by
  simp [unitClampParam]

private lemma unitClampParam_mem_Icc (x : ℝ) : unitClampParam x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

private lemma contDiff_unitClampParam {k : ℕ∞ω} : ContDiff ℝ k unitClampParam :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

private lemma hasDerivAt_unitClampParam (x : ℝ) :
    HasDerivAt unitClampParam
      (2 * Real.sin (Real.pi / 2 * x) * (Real.cos (Real.pi / 2 * x) * (Real.pi / 2))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * s) (Real.pi / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi / 2 * s))
      (Real.cos (Real.pi / 2 * x) * (Real.pi / 2)) x := hlin.sin
  have hmul := hsin.mul hsin
  have heq : unitClampParam = fun s : ℝ ↦ Real.sin (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s) :=
    funext fun s ↦ sq (Real.sin (Real.pi / 2 * s))
  rw [heq]
  exact hmul.congr_deriv (by ring)

private lemma exists_unitClampParam_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, unitClampParam x = t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let x : ℝ := 2 / Real.pi * Real.arcsin (Real.sqrt t)
  have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have harcsin_nonneg : 0 ≤ Real.arcsin (Real.sqrt t) :=
    Real.arcsin_nonneg.mpr (Real.sqrt_nonneg t)
  have harcsin_le : Real.arcsin (Real.sqrt t) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two (Real.sqrt t)
  refine ⟨x, ⟨by positivity, ?_⟩, ?_⟩
  · dsimp only [x]
    calc 2 / Real.pi * Real.arcsin (Real.sqrt t)
        ≤ 2 / Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left harcsin_le (by positivity)
      _ = 1 := by field_simp [hpi.ne']
  · dsimp only [unitClampParam, x]
    have hmul : Real.pi / 2 * (2 / Real.pi * Real.arcsin (Real.sqrt t)) =
        Real.arcsin (Real.sqrt t) := by field_simp [hpi.ne']
    rw [hmul, Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) hsqrt_le, Real.sq_sqrt ht.1]

private lemma pathIntegral_comp_unitClampParam {M : Type*} [TopologicalSpace M]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {φ : RoughForm I M ℝ 1} (hφ : IsSmoothForm I 0 φ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    TauCeti.pathIntegral φ (γ ∘ unitClampParam) a b =
      TauCeti.pathIntegral φ γ (unitClampParam a) (unitClampParam b) := by
  refine TauCeti.pathIntegral_comp hφ hγ (fun x _ ↦ hasDerivAt_unitClampParam x) ?_
  exact (((continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_id))).mul
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      continuous_const))).continuousOn

private lemma fiberRatio_congr {q₁ q₂ q₁' q₂' : S³} (h₁ : q₁ = q₂) (h₂ : q₁' = q₂')
    (hp₁ : hopfMap q₁ = hopfMap q₁') (hp₂ : hopfMap q₂ = hopfMap q₂') :
    fiberRatio q₁ q₁' hp₁ = fiberRatio q₂ q₂' hp₂ := by
  subst h₁; subst h₂; rfl

/-- **Uniqueness of the horizontal lift**: any `C¹` curve `γ : ℝ → S³` lifting
`greatCircleArc p₀ p₁` on `[0, 1]` with `γ 0 = q` that is horizontal with respect to `hopfOneForm`
on `[0, 1]` agrees with `horizontalLiftArc p₀ p₁ q` at every `t ∈ Set.Icc 0 1`. -/
theorem eq_horizontalLiftArc_of_isHorizontalCurve {p₀ p₁ : S²} {q : S³} {γ : ℝ → S³}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, hopfMap (γ t) = greatCircleArc p₀ p₁ t)
    (h0 : γ 0 = q)
    (hhoriz : IsHorizontalCurve (𝓡 3) hopfOneForm γ 0 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = horizontalLiftArc p₀ p₁ q t := by
  have hq : hopfMap q = p₀ := by
    rw [← h0, hlift 0 ⟨le_rfl, zero_le_one⟩, greatCircleArc_zero]
  let γH : ℝ → S³ := horizontalLiftArc p₀ p₁ q
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 unitClampParam := contDiff_unitClampParam.contMDiff
  have hπ (x : ℝ) : hopfMap (γH (unitClampParam x)) = hopfMap (γ (unitClampParam x)) := by
    rw [hopfMap_horizontalLiftArc hq, hlift _ (unitClampParam_mem_Icc x)]
  let u : ℝ → Circle := fun x ↦ fiberRatio (γH (unitClampParam x)) (γ (unitClampParam x)) (hπ x)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u :=
    contMDiff_fiberRatio_comp ((contMDiff_horizontalLiftArc p₀ p₁ q).comp hτ) (hγ.comp hτ) hπ
  have hsmul : γ ∘ unitClampParam =
      fun x ↦ hopfCircleAction.smul (u x) ((γH ∘ unitClampParam) x) :=
    funext fun x ↦ (hopfCircleAction_smul_fiberRatio (hπ x)).symm
  have hu0 : u 0 = 1 := by
    have h0eq : γH (unitClampParam 0) = γ (unitClampParam 0) := by
      simp [γH, unitClampParam_zero, h0]
    exact (fiberRatio_congr h0eq rfl (hπ 0) rfl).trans (fiberRatio_self _)
  intro t ht
  obtain ⟨x, -, rfl⟩ := exists_unitClampParam_eq ht
  have hint_γ : TauCeti.pathIntegral hopfOneForm.1 (γ ∘ unitClampParam) 0 x = 0 := by
    rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le) hγ 0 x,
      unitClampParam_zero]
    have hsub : Set.uIcc 0 (unitClampParam x) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (unitClampParam_mem_Icc x).1, Set.uIcc_of_le zero_le_one]
      exact fun s hs ↦ ⟨hs.1, hs.2.trans (unitClampParam_mem_Icc x).2⟩
    exact (hhoriz.mono hsub).pathIntegral_eq_zero
  have hint_γH : TauCeti.pathIntegral hopfOneForm.1 (γH ∘ unitClampParam) 0 x = 0 := by
    rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le)
      (contMDiff_horizontalLiftArc p₀ p₁ q) 0 x]
    exact pathIntegral_hopfOneForm_horizontalLiftArc hq _ _
  have hgauge := pathIntegral_hopfOneForm_smul hu
    ((contMDiff_horizontalLiftArc p₀ p₁ q).comp hτ) 0 x
  rw [← hsmul, hint_γ, hint_γH, zero_add] at hgauge
  have hint_u : TauCeti.pathIntegral TauCeti.circleAngularForm u 0 x = 0 := by linarith
  have hexp := circleExp_pathIntegral_circleAngularForm hu 0 x
  rw [hint_u, Circle.exp_zero, hu0, inv_one, one_mul] at hexp
  have hx_eq := congrFun hsmul x
  rw [Function.comp_apply, Function.comp_apply, ← hexp] at hx_eq
  exact hx_eq.trans (hopfCircleAction.one_smul _)

/-- **Segment integral modulo `4π`**: for any non-antipodal points `p₀ ≠ -p₁` on `S²` and any `C¹`
curve `γ : ℝ → S³` lifting `greatCircleArc p₀ p₁` on `[0, 1]`, the line integral of `hopfOneForm`
along `γ` on `0..1` agrees in `AddCircle (4 * Real.pi)` with
`2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf)`. -/
theorem pathIntegral_hopfOneForm_lift_mod_four_pi {p₀ p₁ : S²} (h : p₀ ≠ -p₁) {γ : ℝ → S³}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, hopfMap (γ t) = greatCircleArc p₀ p₁ t)
    (hf : hopfMap (dihedralSphere p₀ p₁ h * γ 0) = hopfMap (γ 1) := by
      rw [hopfMap_dihedralSphere_mul h
        ((hlift 0 ⟨le_rfl, zero_le_one⟩).trans (greatCircleArc_zero p₀ p₁)),
        hlift 1 ⟨zero_le_one, le_rfl⟩, greatCircleArc_one h]) :
    ((TauCeti.pathIntegral hopfOneForm.1 γ 0 1 : ℝ) : AddCircle (4 * Real.pi)) =
      ((2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  have hq0 : hopfMap (γ 0) = p₀ :=
    (hlift 0 ⟨le_rfl, zero_le_one⟩).trans (greatCircleArc_zero p₀ p₁)
  let γH : ℝ → S³ := horizontalLiftArc p₀ p₁ (γ 0)
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 unitClampParam := contDiff_unitClampParam.contMDiff
  have hπ (x : ℝ) : hopfMap (γH (unitClampParam x)) = hopfMap (γ (unitClampParam x)) := by
    rw [hopfMap_horizontalLiftArc hq0, hlift _ (unitClampParam_mem_Icc x)]
  let u : ℝ → Circle := fun x ↦ fiberRatio (γH (unitClampParam x)) (γ (unitClampParam x)) (hπ x)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u :=
    contMDiff_fiberRatio_comp ((contMDiff_horizontalLiftArc p₀ p₁ (γ 0)).comp hτ) (hγ.comp hτ) hπ
  have hsmul : γ ∘ unitClampParam =
      fun x ↦ hopfCircleAction.smul (u x) ((γH ∘ unitClampParam) x) :=
    funext fun x ↦ (hopfCircleAction_smul_fiberRatio (hπ x)).symm
  have hu0 : u 0 = 1 := by
    have h0eq : γH (unitClampParam 0) = γ (unitClampParam 0) := by simp [γH, unitClampParam_zero]
    exact (fiberRatio_congr h0eq rfl (hπ 0) rfl).trans (fiberRatio_self _)
  have hu1 : u 1 = fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf := by
    have h1_lhs : γH (unitClampParam 1) = dihedralSphere p₀ p₁ h * γ 0 := by
      simp [γH, unitClampParam_one, horizontalLiftArc_one h]
    have h1_rhs : γ (unitClampParam 1) = γ 1 := by rw [unitClampParam_one]
    exact fiberRatio_congr h1_lhs h1_rhs (hπ 1) hf
  have hint_eq : TauCeti.pathIntegral hopfOneForm.1 γ 0 1 =
      2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
    calc TauCeti.pathIntegral hopfOneForm.1 γ 0 1
        = TauCeti.pathIntegral hopfOneForm.1 (γ ∘ unitClampParam) 0 1 := by
          rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le) hγ 0 1,
            unitClampParam_zero, unitClampParam_one]
      _ = TauCeti.pathIntegral hopfOneForm.1 (γH ∘ unitClampParam) 0 1 +
            2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
          rw [hsmul]
          exact pathIntegral_hopfOneForm_smul hu
            ((contMDiff_horizontalLiftArc p₀ p₁ (γ 0)).comp hτ) 0 1
      _ = 2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
          rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le)
              (contMDiff_horizontalLiftArc p₀ p₁ (γ 0)) 0 1,
            pathIntegral_hopfOneForm_horizontalLiftArc hq0, zero_add]
  have hexp : Circle.exp (TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1) =
      Circle.exp (Complex.arg (u 1 : ℂ)) := by
    rw [circleExp_pathIntegral_circleAngularForm hu 0 1, hu0, inv_one, one_mul, Circle.exp_arg]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  rw [hint_eq, ← hu1, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by rw [zsmul_eq_mul]; linarith⟩

/-- Global-lift convenience form of `pathIntegral_hopfOneForm_lift_mod_four_pi` when
`hopfMap (γ t) = greatCircleArc p₀ p₁ t` holds for all `t : ℝ`. -/
theorem pathIntegral_hopfOneForm_lift_mod_four_pi_of_forall {p₀ p₁ : S²} (h : p₀ ≠ -p₁)
    {γ : ℝ → S³} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hlift : ∀ t : ℝ, hopfMap (γ t) = greatCircleArc p₀ p₁ t)
    (hf : hopfMap (dihedralSphere p₀ p₁ h * γ 0) = hopfMap (γ 1) := by
      rw [hopfMap_dihedralSphere_mul h ((hlift 0).trans (greatCircleArc_zero p₀ p₁)),
        hlift 1, greatCircleArc_one h]) :
    ((TauCeti.pathIntegral hopfOneForm.1 γ 0 1 : ℝ) : AddCircle (4 * Real.pi)) =
      ((2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) :=
  pathIntegral_hopfOneForm_lift_mod_four_pi h hγ (fun t _ ↦ hlift t) hf

/-- **Exact real segment integral under branch-cut avoidance**: when the relative fiber ratio
between `horizontalLiftArc p₀ p₁ (γ 0) t` and `γ t` avoids `-1` for all `t ∈ Set.Icc 0 1`, the
line integral of `hopfOneForm` along `γ` on `0..1` equals
`2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf)` in `ℝ`. -/
theorem pathIntegral_hopfOneForm_lift_eq_two_mul_arg {p₀ p₁ : S²} (h : p₀ ≠ -p₁) {γ : ℝ → S³}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, hopfMap (γ t) = greatCircleArc p₀ p₁ t)
    (hcut : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      fiberRatio (horizontalLiftArc p₀ p₁ (γ 0) t) (γ t)
        ((hopfMap_horizontalLiftArc
          ((hlift 0 ⟨le_rfl, zero_le_one⟩).trans (greatCircleArc_zero p₀ p₁)) t).trans
          (hlift t ht).symm) ≠ -1)
    (hf : hopfMap (dihedralSphere p₀ p₁ h * γ 0) = hopfMap (γ 1) := by
      rw [hopfMap_dihedralSphere_mul h
        ((hlift 0 ⟨le_rfl, zero_le_one⟩).trans (greatCircleArc_zero p₀ p₁)),
        hlift 1 ⟨zero_le_one, le_rfl⟩, greatCircleArc_one h]) :
    TauCeti.pathIntegral hopfOneForm.1 γ 0 1 =
      2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf : ℂ) := by
  have hq0 : hopfMap (γ 0) = p₀ :=
    (hlift 0 ⟨le_rfl, zero_le_one⟩).trans (greatCircleArc_zero p₀ p₁)
  let γH : ℝ → S³ := horizontalLiftArc p₀ p₁ (γ 0)
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 unitClampParam := contDiff_unitClampParam.contMDiff
  have hπ (x : ℝ) : hopfMap (γH (unitClampParam x)) = hopfMap (γ (unitClampParam x)) := by
    rw [hopfMap_horizontalLiftArc hq0, hlift _ (unitClampParam_mem_Icc x)]
  let u : ℝ → Circle := fun x ↦ fiberRatio (γH (unitClampParam x)) (γ (unitClampParam x)) (hπ x)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u :=
    contMDiff_fiberRatio_comp ((contMDiff_horizontalLiftArc p₀ p₁ (γ 0)).comp hτ) (hγ.comp hτ) hπ
  have hsmul : γ ∘ unitClampParam =
      fun x ↦ hopfCircleAction.smul (u x) ((γH ∘ unitClampParam) x) :=
    funext fun x ↦ (hopfCircleAction_smul_fiberRatio (hπ x)).symm
  have hu0 : u 0 = 1 := by
    have h0eq : γH (unitClampParam 0) = γ (unitClampParam 0) := by simp [γH, unitClampParam_zero]
    exact (fiberRatio_congr h0eq rfl (hπ 0) rfl).trans (fiberRatio_self _)
  have hu1 : u 1 = fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf := by
    have h1_lhs : γH (unitClampParam 1) = dihedralSphere p₀ p₁ h * γ 0 := by
      simp [γH, unitClampParam_one, horizontalLiftArc_one h]
    have h1_rhs : γ (unitClampParam 1) = γ 1 := by rw [unitClampParam_one]
    exact fiberRatio_congr h1_lhs h1_rhs (hπ 1) hf
  have hint_eq : TauCeti.pathIntegral hopfOneForm.1 γ 0 1 =
      2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
    calc TauCeti.pathIntegral hopfOneForm.1 γ 0 1
        = TauCeti.pathIntegral hopfOneForm.1 (γ ∘ unitClampParam) 0 1 := by
          rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le) hγ 0 1,
            unitClampParam_zero, unitClampParam_one]
      _ = TauCeti.pathIntegral hopfOneForm.1 (γH ∘ unitClampParam) 0 1 +
            2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
          rw [hsmul]
          exact pathIntegral_hopfOneForm_smul hu
            ((contMDiff_horizontalLiftArc p₀ p₁ (γ 0)).comp hτ) 0 1
      _ = 2 * TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 := by
          rw [pathIntegral_comp_unitClampParam (hopfOneForm.isSmoothForm.of_le zero_le)
              (contMDiff_horizontalLiftArc p₀ p₁ (γ 0)) 0 1,
            pathIntegral_hopfOneForm_horizontalLiftArc hq0, zero_add]
  have hcut_u : ∀ x ∈ Set.uIcc (0 : ℝ) 1, (u 0)⁻¹ * u x ≠ -1 := fun x _ ↦ by
    rw [hu0, inv_one, one_mul]
    exact hcut (unitClampParam x) (unitClampParam_mem_Icc x)
  rw [hint_eq, pathIntegral_circleAngularForm_eq_arg hu hcut_u, hu0, inv_one, one_mul, hu1]

/-- Global-lift convenience form of `pathIntegral_hopfOneForm_lift_eq_two_mul_arg` when
`hopfMap (γ t) = greatCircleArc p₀ p₁ t` holds for all `t : ℝ`. -/
theorem pathIntegral_hopfOneForm_lift_eq_two_mul_arg_of_forall {p₀ p₁ : S²} (h : p₀ ≠ -p₁)
    {γ : ℝ → S³} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hlift : ∀ t : ℝ, hopfMap (γ t) = greatCircleArc p₀ p₁ t)
    (hcut : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fiberRatio (horizontalLiftArc p₀ p₁ (γ 0) t) (γ t)
        ((hopfMap_horizontalLiftArc ((hlift 0).trans (greatCircleArc_zero p₀ p₁)) t).trans
          (hlift t).symm) ≠ -1)
    (hf : hopfMap (dihedralSphere p₀ p₁ h * γ 0) = hopfMap (γ 1) := by
      rw [hopfMap_dihedralSphere_mul h ((hlift 0).trans (greatCircleArc_zero p₀ p₁)),
        hlift 1, greatCircleArc_one h]) :
    TauCeti.pathIntegral hopfOneForm.1 γ 0 1 =
      2 * Complex.arg (fiberRatio (dihedralSphere p₀ p₁ h * γ 0) (γ 1) hf : ℂ) :=
  pathIntegral_hopfOneForm_lift_eq_two_mul_arg h hγ (fun t _ ↦ hlift t) hcut hf

/-- **Winding-lift counterexample to the unreduced real segment formula**: there exists a smooth
(`C^∞`) lift `γ : ℝ → S³` of `greatCircleArc sphereI sphereJ` whose `hopfOneForm` integral on
`0..1` equals `4 * Real.pi`, whereas the principal-argument expression
`2 * Complex.arg (fiberRatio (dihedralSphere sphereI sphereJ _ * γ 0) (γ 1) _)` vanishes, so the
real equality without reducing modulo `4π` fails. -/
theorem exists_lift_pathIntegral_hopfOneForm_ne_two_mul_arg :
    ∃ γ : ℝ → S³, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
      (∀ t : ℝ, hopfMap (γ t) = greatCircleArc sphereI sphereJ t) ∧
      ∃ hf : hopfMap (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) =
          hopfMap (γ 1),
        TauCeti.pathIntegral hopfOneForm.1 γ 0 1 = 4 * Real.pi ∧
        2 * Complex.arg
          (fiberRatio (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) (γ 1) hf : ℂ) =
          0 ∧
        TauCeti.pathIntegral hopfOneForm.1 γ 0 1 ≠
          2 * Complex.arg
            (fiberRatio (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) (γ 1) hf :
              ℂ) := by
  let u : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t)
  let γH : ℝ → S³ := horizontalLiftArc sphereI sphereJ 1
  let γ : ℝ → S³ := fun t ↦ hopfCircleAction.smul (u t) (γH t)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ u :=
    (contMDiff_circleExp (m := ∞)).comp (contDiff_const.mul contDiff_id).contMDiff
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp hu
      (contMDiff_horizontalLiftArc sphereI sphereJ 1)
  have hlift : ∀ t : ℝ, hopfMap (γ t) = greatCircleArc sphereI sphereJ t := fun t ↦ by
    dsimp only [γ, γH]
    rw [hopfMap_smul, hopfMap_horizontalLiftArc hopfMap_one]
  have hγ0 : γ 0 = 1 := by
    dsimp only [γ, u, γH]
    rw [mul_zero, Circle.exp_zero, horizontalLiftArc_zero]
    exact hopfCircleAction.one_smul 1
  have hγ1 : γ 1 = dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ := by
    dsimp only [γ, u, γH]
    rw [mul_one, Circle.exp_two_pi, horizontalLiftArc_one sphereI_ne_neg_sphereJ, mul_one]
    exact hopfCircleAction.one_smul _
  have hf : hopfMap (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) =
      hopfMap (γ 1) := by
    rw [hγ0, mul_one, hγ1]
  have hint : TauCeti.pathIntegral hopfOneForm.1 γ 0 1 = 4 * Real.pi := by
    have hsmul := pathIntegral_hopfOneForm_smul (hu.of_le (by simp))
      (contMDiff_horizontalLiftArc sphereI sphereJ 1) 0 1
    have hu_eq : u = fun t ↦ Circle.exp (2 * Real.pi * t + 0) :=
      funext fun t ↦ by simp [u]
    have hint_u : TauCeti.pathIntegral TauCeti.circleAngularForm u 0 1 = 2 * Real.pi := by
      rw [hu_eq, TauCeti.pathIntegral_comp_mul_add
        (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le)
        (contMDiff_circleExp (m := 1)) (2 * Real.pi) 0 0 1,
        TauCeti.pathIntegral_circleAngularForm_circleExp]
      ring
    dsimp only [γ]
    rw [hsmul, pathIntegral_hopfOneForm_horizontalLiftArc hopfMap_one, hint_u]
    ring
  have harg : 2 * Complex.arg
      (fiberRatio (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) (γ 1) hf : ℂ) =
      0 := by
    have h1eq : dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0 = γ 1 := by
      rw [hγ0, mul_one, hγ1]
    have hfr : fiberRatio (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * γ 0) (γ 1) hf =
        1 :=
      (fiberRatio_congr h1eq rfl hf rfl).trans (fiberRatio_self _)
    rw [hfr, Circle.coe_one, Complex.arg_one, mul_zero]
  refine ⟨γ, hγ_smooth, hlift, hf, hint, harg, ?_⟩
  rw [hint, harg]
  linarith [Real.pi_pos]

end Papers.arxiv_2303_14555
