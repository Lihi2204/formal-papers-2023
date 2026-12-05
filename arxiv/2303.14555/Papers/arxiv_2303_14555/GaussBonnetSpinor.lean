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

public import Papers.arxiv_2303_14555.SphericalPolygon
public import Papers.arxiv_2303_14555.GirardExcess
public import Papers.arxiv_2303_14555.HopfAreaFormula

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Gauss-Bonnet Spinor Monodromy, Smooth Darboux Loop, and Figure-Eight Counterexample

This file completes the derivation of the classical Gauss-Bonnet exterior-angle area formula from
the `SO(3)` prequantum bundle `(SO(3), so3OneForm)` and the quaternionic spinor double cover
`Quaternion.sphereToSO3 : S³ → SO(3)`, following Section 3 of Albert Chern and Sadashige Ishida,
*Area formula for spherical polygons via prequantization* (`arXiv:2303.14555`). All proofs rely
exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We prove full-arc compatibility `so3Proj (geodesicSO3Frame ...) = greatCircleArc ...` and
`Quaternion.sphereToSO3 (horizontalLiftArc ...) = geodesicSO3Frame ...`, construct the smooth
`2π`-periodic `SO(3)` Darboux loop `darbouxSO3Loop` whose `so3OneForm` integral equals
`-∑ᵢ ϑᵢ`, establish the `±1` spinor monodromy dichotomy (`q_n = q₀` vs. `q_n = -q₀`) for the
inductive spinor lift `darbouxSpinorStep`, explain the `2π` fiber jump as the `hopfOneForm`
integral along the half-fiber closure from `-q₀` to `q₀`, and instantiate both branches on
`octantPolygon` (`-1` monodromy) and a rational figure-eight `4`-gon `figEightPolygon` (`+1`
monodromy).

## Main declarations

- **Geodesic frame and horizontal spinor lift compatibility**:
  `so3Proj_geodesicSO3Frame`, `sphereToSO3_horizontalLiftArc`.
- **Smooth `SO(3)` Darboux loop and classical exterior-angle line integral**:
  `darbouxArcParam`, `darbouxArcParam_def`, `darbouxCornerParam`, `darbouxCornerParam_def`,
  `darbouxSO3Seg`, `darbouxSO3Seg_def`, `contMDiff_darbouxSO3Seg`, `darbouxSO3Seg_of_le`,
  `darbouxSO3Seg_of_ge`, `so3Proj_darbouxSO3Seg`, `darbouxSO3Loop`, `darbouxSO3Loop_def`,
  `contMDiff_darbouxSO3Loop`, `periodic_darbouxSO3Loop`, `pathIntegral_so3OneForm_darbouxSO3Loop`.
- **Spinor lift, `±1` monodromy dichotomy, and Gauss-Bonnet monodromy formulas**:
  `darbouxSpinorStep`, `darbouxSpinorStep_zero`, `darbouxSpinorStep_succ`,
  `hopfMap_darbouxSpinorStep`, `sphereToSO3_darbouxSpinorStep`,
  `darbouxSpinorStep_len_eq_or_neg`, `exists_darbouxSpinor_lift`, `darbouxSpinorStep_neg`,
  `darbouxSpinorStep_len_eq_iff_of_sphereToSO3_eq`, `darbouxSpinorSeg`, `darbouxSpinorSeg_def`,
  `contMDiff_darbouxSpinorSeg`, `sphereToSO3_darbouxSpinorSeg`,
  `pathIntegral_hopfOneForm_darbouxSpinorSeg`,
  `signedArea_eq_neg_sum_exteriorAngle_of_pos_monodromy`,
  `signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy`,
  `pathIntegral_hopfOneForm_halfFiber_closure`, `pathIntegral_darbouxSpinor_neg_monodromy_jump`.
- **Octant witness and rational figure-eight counterexample**:
  `octant_vertices_nonfolding`, `sphereToSO3_one_eq_geodesicSO3Frame_octant`,
  `octant_spinor_monodromy_neg_one`, `octantPolygon_gauss_bonnet`, `figEightVerts`,
  `figEight_ne`, `figEight_ne_neg`, `figEight_nonfolding`, `figEightPolygon`,
  `figEightPolygon_vertex`, `signedArea_figEightPolygon`, `sum_exteriorAngle_figEightPolygon`,
  `figEightPolygon_ne_gaussBonnet_formula`, `exists_figEight_spinor_lift`,
  `figEight_spinor_monodromy_pos_one`.

## Source correspondence

- Darboux tangent loop on `SO(3)` and classical exterior-angle integral
  (`\label{eq:classical_from_SO3}`, `main.tex:907–924`):
  `so3Proj_geodesicSO3Frame`, `darbouxSO3Seg`, `darbouxSO3Loop`,
  `pathIntegral_so3OneForm_darbouxSO3Loop`.
- Spinor cover lift `π₁ : S³ → SO(3)`, `2π` fiber jump, and Gauss-Bonnet formula
  (`\label{eq:GB_formula}`, `main.tex:109–111, 925–927, 943–946`):
  `sphereToSO3_horizontalLiftArc`, `darbouxSpinorStep`, `darbouxSpinorStep_len_eq_or_neg`,
  `darbouxSpinorSeg`, `signedArea_eq_neg_sum_exteriorAngle_of_pos_monodromy`,
  `signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy`,
  `pathIntegral_darbouxSpinor_neg_monodromy_jump`, `octant_spinor_monodromy_neg_one`,
  `octantPolygon_gauss_bonnet`.

## Formalization Notes

- **Omitted `-1` spinor monodromy hypothesis in Gauss-Bonnet (`\label{eq:GB_formula}`,
  `main.tex:109–111, 925–927`, `arXiv:2303.14555`)**: Equations `\label{eq:GB_formula}` and
  `main.tex:925–927` state `Area(Γ) = 2π - ∑ᵢ ϑᵢ` unconditionally for every spherical polygon
  `Γ = (p₀, ..., p_{n-1})`, asserting that the spinor lift of the Darboux tangent loop `γ̃` to
  `S³` always incurs a `π`-angle fiber jump (`2π` in `∫ α`). In fact, lifting `γ̃` along
  `π₁ : S³ → SO(3)` yields a `±1` spinor monodromy dichotomy (`darbouxSpinorStep_len_eq_or_neg`):
  `-1` monodromy gives `2π - ∑ᵢ ϑᵢ`
  (`signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy`, realized on `octantPolygon`),
  whereas `+1` monodromy gives `-∑ᵢ ϑᵢ mod 4π`
  (`signedArea_eq_neg_sum_exteriorAngle_of_pos_monodromy`). On the rational figure-eight
  `4`-gon `figEightPolygon` with vertices `(2/3, ±2/3, ±1/3)` (distinct, pairwise
  non-antipodal, and non-folding), `figEightPolygon.signedArea = 0` and `∑ᵢ ϑᵢ = 0`, so
  `2π - ∑ᵢ ϑᵢ = 2π ≠ 0` in `AddCircle (4 * Real.pi)`
  (`figEightPolygon_ne_gaussBonnet_formula`), forcing `+1` spinor monodromy for every lift
  (`figEight_spinor_monodromy_pos_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix
  Matrix.SpecialOrthogonalGroup.SO3Manifold Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ### 1. Geodesic frame projection and horizontal spinor lift compatibility -/

private lemma cos_arccos_inner_sphere (p₀ p₁ : S²) :
    Real.cos (Real.arccos ⟪p₀.1, p₁.1⟫_ℝ) = ⟪p₀.1, p₁.1⟫_ℝ := by
  have hb : |⟪p₀.1, p₁.1⟫_ℝ| ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp p₀.2, mem_sphere_zero_iff_norm.mp p₁.2] using
      abs_real_inner_le_norm p₀.1 p₁.1
  exact Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2

/-- Projecting `geodesicSO3Frame p₀ p₁ hp h t` under `so3Proj` recovers the great-circle arc
`greatCircleArc p₀ p₁ t` for every parameter `t : ℝ`. -/
theorem so3Proj_geodesicSO3Frame (p₀ p₁ : S²) (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    so3Proj (geodesicSO3Frame p₀ p₁ hp h t) = greatCircleArc p₀ p₁ t := by
  apply Subtype.ext
  rw [coe_so3Proj, coe_geodesicSO3Frame,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero, toLp_ofLp,
    coe_greatCircleArc_eq_slerp hp h t, cos_arccos_inner_sphere, smul_smul, div_eq_mul_inv]

private lemma exp_smul_dihedralAxis_comm_unitCross {p₀ p₁ : S²} (t : ℝ) :
    let u := vecToImQuat (unitCross p₀ p₁)
    let r := NormedSpace.exp ((t / 2 : ℝ) • dihedralAxis p₀ p₁)
    r * u * star r = u := by
  intro u r
  set θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
  have hax : (t / 2 : ℝ) • dihedralAxis p₀ p₁ = (t / 2 * θ) • u := by
    dsimp only [u]
    rw [dihedralAxis_def, unitCross_def, map_smul, smul_smul, smul_smul]
    congr 1; ring
  have hre_v : ((t / 2 : ℝ) • dihedralAxis p₀ p₁).re = 0 := by simp
  have hnorm_u : r * star r = 1 := by
    have hr := (expImQuatSphere ((t / 2 : ℝ) • dihedralAxis p₀ p₁) hre_v).2
    rw [coe_expImQuatSphere, mem_sphere_zero_iff_norm] at hr
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hr, mul_one,
      Quaternion.coe_one]
  have hcomm : r * u = u * r := by
    dsimp only [r]
    rw [exp_imQuat hre_v, hax, add_mul, mul_add, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul]
    congr 1
    simp only [smul_mul_assoc, mul_smul_comm]
  calc r * u * star r = u * r * star r := by rw [hcomm]
    _ = u * (r * star r) := mul_assoc u r (star r)
    _ = u := by rw [hnorm_u, mul_one]

/-- Compatibility between the quaternionic horizontal lift `horizontalLiftArc` in `S³` and
`geodesicSO3Frame` in `SO(3)` under the spinor double cover `Quaternion.sphereToSO3`. -/
theorem sphereToSO3_horizontalLiftArc {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁)
    {q₀ : S³} (hq : Quaternion.sphereToSO3 q₀ = geodesicSO3Frame p₀ p₁ hp h 0) (t : ℝ) :
    Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t) = geodesicSO3Frame p₀ p₁ hp h t := by
  have hq₀ : hopfMap q₀ = p₀ := by
    rw [← so3Proj_sphereToSO3 q₀, hq, so3Proj_geodesicSO3Frame_zero]
  apply so3_eq_of_col_zero_eq_of_col_two_eq
  · have hproj : so3Proj (Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)) =
        so3Proj (geodesicSO3Frame p₀ p₁ hp h t) := by
      rw [so3Proj_sphereToSO3, hopfMap_horizontalLiftArc hq₀, so3Proj_geodesicSO3Frame]
    have hvec := congrArg (fun p : S² ↦ ofLp p.1) hproj
    rwa [coe_so3Proj, coe_so3Proj, ofLp_toLp, ofLp_toLp] at hvec
  · set r : S³ := expImQuatSphere ((t / 2 : ℝ) • dihedralAxis p₀ p₁) (by simp)
    have hrq : horizontalLiftArc p₀ p₁ q₀ t = ⟨r.1 * q₀.1, (r * q₀).2⟩ := by
      rw [horizontalLiftArc_def]
      exact Subtype.ext (Metric.unitSphere.coe_mul r q₀)
    have hmulSO3 : (Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)).1 =
        (Quaternion.sphereToSO3 r).1 * (geodesicSO3Frame p₀ p₁ hp h 0).1 := by
      rw [hrq, Quaternion.sphereToSO3_mul r q₀ (r * q₀).2, hq, Submonoid.coe_mul]
    have hcol_mul : ((Quaternion.sphereToSO3 r).1 * (geodesicSO3Frame p₀ p₁ hp h 0).1).col 2 =
        (Quaternion.sphereToSO3 r).1 *ᵥ (geodesicSO3Frame p₀ p₁ hp h 0).1.col 2 := by
      ext i
      rw [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Matrix.col_apply]
    have hrot :
        (Quaternion.sphereToSO3 r).1 *ᵥ ofLp (unitCross p₀ p₁) = ofLp (unitCross p₀ p₁) := by
      set v := ofLp (unitCross p₀ p₁)
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      have hvec : (⟨0, v 0, v 1, v 2⟩ : ℍ[ℝ]) = vecToImQuat (unitCross p₀ p₁) := by
        ext <;> simp [v, vecToImQuat_apply]
      have hfix := exp_smul_dihedralAxis_comm_unitCross (p₀ := p₀) (p₁ := p₁) t
      dsimp only at hfix
      rw [hv, Quaternion.sphereToSO3_mulVec, hvec, coe_expImQuatSphere, hfix]
      ext i; fin_cases i <;> simp [v, vecToImQuat_apply]
    rw [hmulSO3, hcol_mul, geodesicSO3Frame_col_two hp h 0, hrot, geodesicSO3Frame_col_two hp h t]

/-! ### 2. Smooth `SO(3)` Darboux loop and classical exterior-angle line integral -/

/-- Smooth step function on `[0, 1]` equal to `0` for `u ≤ 1 / 4` and `1` for `3 / 8 ≤ u`, used
for the geodesic-arc half of each Darboux loop segment. -/
def darbouxArcParam (u : ℝ) : ℝ :=
  smoothStep (4 * u - 3 / 4)

/-- Unfolding identity for `darbouxArcParam`. -/
theorem darbouxArcParam_def (u : ℝ) :
    darbouxArcParam u = smoothStep (4 * u - 3 / 4) := (rfl)

/-- `darbouxArcParam` is `C^k` for every smoothness `k ≤ ∞`. -/
theorem contDiff_darbouxArcParam {k : ℕ∞ω} (hk : k ≤ ∞ := by simp) :
    ContDiff ℝ k darbouxArcParam :=
  (contDiff_smoothStep hk).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `darbouxArcParam u = 0` whenever `u ≤ 1 / 4`. -/
theorem darbouxArcParam_of_le {u : ℝ} (hu : u ≤ 1 / 4) : darbouxArcParam u = 0 :=
  smoothStep_of_le (by linarith)

/-- `darbouxArcParam u = 1` whenever `3 / 8 ≤ u`. -/
theorem darbouxArcParam_of_ge {u : ℝ} (hu : 3 / 8 ≤ u) : darbouxArcParam u = 1 :=
  smoothStep_of_ge (by linarith)

@[simp] theorem darbouxArcParam_zero : darbouxArcParam 0 = 0 :=
  darbouxArcParam_of_le (by norm_num)

theorem darbouxArcParam_half : darbouxArcParam (1 / 2) = 1 :=
  darbouxArcParam_of_ge (by norm_num)

@[simp] theorem darbouxArcParam_one : darbouxArcParam 1 = 1 :=
  darbouxArcParam_of_ge (by norm_num)

/-- Smooth step function on `[0, 1]` equal to `0` for `u ≤ 1 / 2` and `1` for `5 / 8 ≤ u`, used
for the exterior-angle corner rotation half of each Darboux loop segment. -/
def darbouxCornerParam (u : ℝ) : ℝ :=
  smoothStep (4 * u - 7 / 4)

/-- Unfolding identity for `darbouxCornerParam`. -/
theorem darbouxCornerParam_def (u : ℝ) :
    darbouxCornerParam u = smoothStep (4 * u - 7 / 4) := (rfl)

/-- `darbouxCornerParam` is `C^k` for every smoothness `k ≤ ∞`. -/
theorem contDiff_darbouxCornerParam {k : ℕ∞ω} (hk : k ≤ ∞ := by simp) :
    ContDiff ℝ k darbouxCornerParam :=
  (contDiff_smoothStep hk).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `darbouxCornerParam u = 0` whenever `u ≤ 1 / 2`. -/
theorem darbouxCornerParam_of_le {u : ℝ} (hu : u ≤ 1 / 2) : darbouxCornerParam u = 0 :=
  smoothStep_of_le (by linarith)

/-- `darbouxCornerParam u = 1` whenever `5 / 8 ≤ u`. -/
theorem darbouxCornerParam_of_ge {u : ℝ} (hu : 5 / 8 ≤ u) : darbouxCornerParam u = 1 :=
  smoothStep_of_ge (by linarith)

@[simp] theorem darbouxCornerParam_zero : darbouxCornerParam 0 = 0 :=
  darbouxCornerParam_of_le (by norm_num)

theorem darbouxCornerParam_half : darbouxCornerParam (1 / 2) = 0 :=
  darbouxCornerParam_of_le (by norm_num)

@[simp] theorem darbouxCornerParam_one : darbouxCornerParam 1 = 1 :=
  darbouxCornerParam_of_ge (by norm_num)

/-- Smooth `i`-th segment `ℝ → SO(3)` of the Darboux tangent loop: traverses `geodesicSO3Frame`
along edge `(pᵢ, p_{i+1})` on `[0, 3/8]`, then rotates the frame in the `so3Proj`-fiber at `p_{i+1}`
by `exteriorAngle pᵢ p_{i+1} p_{i+2}` on `[1/2, 5/8]`. -/
def darbouxSO3Seg {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (i : Fin n) (u : ℝ) : SO3 :=
  so3CircleAction.smul
    (Circle.exp (darbouxCornerParam u *
      exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))))
    (geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) (darbouxArcParam u))

/-- Unfolding identity for `darbouxSO3Seg`. -/
theorem darbouxSO3Seg_def {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (i : Fin n) (u : ℝ) :
    darbouxSO3Seg p hne hanti i u =
      so3CircleAction.smul
        (Circle.exp (darbouxCornerParam u *
          exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))))
        (geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) (darbouxArcParam u)) :=
  (rfl)

/-- Each segment `darbouxSO3Seg p hne hanti i : ℝ → SO(3)` is `C^∞`. -/
theorem contMDiff_darbouxSO3Seg {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (darbouxSO3Seg p hne hanti i) := by
  let θ := exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))
  have hcirc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun u ↦ Circle.exp (darbouxCornerParam u * θ)) :=
    contMDiff_circleExp.comp
      ((contDiff_darbouxCornerParam (k := ∞)).mul contDiff_const).contMDiff
  have hgeo : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun u ↦ geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) (darbouxArcParam u)) :=
    (contMDiff_geodesicSO3Frame (hne i) (hanti i)).comp
      (contDiff_darbouxArcParam (k := ∞)).contMDiff
  exact isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul_comp hcirc hgeo

/-- Left collar of `darbouxSO3Seg`: for `u ≤ 1 / 4`, `darbouxSO3Seg p hne hanti i u` equals the
initial edge frame `geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 0`. -/
theorem darbouxSO3Seg_of_le {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (i : Fin n) {u : ℝ} (hu : u ≤ 1 / 4) :
    darbouxSO3Seg p hne hanti i u =
      geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 0 := by
  rw [darbouxSO3Seg_def, darbouxCornerParam_of_le (by linarith),
    darbouxArcParam_of_le hu, zero_mul, Circle.exp_zero]
  exact so3CircleAction.one_smul _

/-- Right collar of `darbouxSO3Seg` for a non-folding polygon: for `3 / 4 ≤ u`,
`darbouxSO3Seg p hne hanti i u` equals the next edge's initial frame. -/
theorem darbouxSO3Seg_of_ge {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    (i : Fin n) {u : ℝ} (hu : 3 / 4 ≤ u) :
    darbouxSO3Seg p hne hanti i u =
      geodesicSO3Frame (p (finRotate n i)) (p (finRotate n (finRotate n i)))
        (hne (finRotate n i)) (hanti (finRotate n i)) 0 := by
  rw [darbouxSO3Seg_def, darbouxCornerParam_of_ge (by linarith),
    darbouxArcParam_of_ge (by linarith), one_mul]
  exact geodesicSO3Frame_cyclic_transition p hne hanti hfold i

/-- Projecting `darbouxSO3Seg` to `S²` recovers the geodesic arc `greatCircleArc` reparametrized
by `darbouxArcParam`. -/
theorem so3Proj_darbouxSO3Seg {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (i : Fin n) (u : ℝ) :
    so3Proj (darbouxSO3Seg p hne hanti i u) =
      greatCircleArc (p i) (p (finRotate n i)) (darbouxArcParam u) := by
  rw [darbouxSO3Seg_def, so3Proj_smul, so3Proj_geodesicSO3Frame]

/-- Smooth `2π`-periodic Darboux tangent loop `γ̃ : ℝ → SO(3)` of a spherical `n`-gon `p`. -/
def darbouxSO3Loop {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i)) :
    ℝ → SO3 :=
  periodicSmoothChain (darbouxSO3Seg p hne hanti)

/-- Unfolding identity for `darbouxSO3Loop`. -/
theorem darbouxSO3Loop_def {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i)) :
    darbouxSO3Loop p hne hanti = periodicSmoothChain (darbouxSO3Seg p hne hanti) := (rfl)

/-- For any non-folding polygon, `darbouxSO3Loop p hne hanti : ℝ → SO(3)` is `C^∞`. -/
theorem contMDiff_darbouxSO3Loop {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i)))) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (darbouxSO3Loop p hne hanti) :=
  contMDiff_periodicSmoothChain
    (fun i ↦ contMDiff_darbouxSO3Seg p hne hanti i)
    (fun i _ hu ↦ darbouxSO3Seg_of_le p hne hanti i hu)
    (fun i _ hu ↦ darbouxSO3Seg_of_ge p hne hanti hfold i hu)

/-- `darbouxSO3Loop p hne hanti` is `2π`-periodic. -/
theorem periodic_darbouxSO3Loop {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i)) :
    Function.Periodic (darbouxSO3Loop p hne hanti) (2 * Real.pi) :=
  periodic_periodicSmoothChain (darbouxSO3Seg p hne hanti)

/-- **Classical exterior-angle line integral** (`\label{eq:classical_from_SO3}`, `main.tex:920`):
integrating `so3OneForm` around the smooth closed loop `darbouxSO3Loop p hne hanti` over
`[0, 2π]` yields minus the sum of the vertex exterior angles. -/
theorem pathIntegral_so3OneForm_darbouxSO3Loop {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i)))) :
    TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Loop p hne hanti) 0 (2 * Real.pi) =
      -∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) := by
  have hchain :
      TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Loop p hne hanti) 0 (2 * Real.pi) =
        ∑ i : Fin n, TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Seg p hne hanti i) 0 1 := by
    rw [darbouxSO3Loop_def]
    exact pathIntegral_periodicSmoothChain_two_pi
      (fun i ↦ contMDiff_darbouxSO3Seg p hne hanti i)
      (fun i _ hu ↦ darbouxSO3Seg_of_le p hne hanti i hu)
      (fun i _ hu ↦ darbouxSO3Seg_of_ge p hne hanti hfold i hu)
      so3OneForm
  have hseg_int : ∀ i : Fin n,
      TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Seg p hne hanti i) 0 1 =
        -exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))) := by
    intro i
    let seg := darbouxSO3Seg p hne hanti i
    have hseg1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 seg :=
      (contMDiff_darbouxSO3Seg p hne hanti i).of_le (by simp)
    have hsmooth : TauCeti.IsSmoothForm (𝓡 3) 0 so3OneForm.1 :=
      so3OneForm.isSmoothForm.of_le zero_le
    have hint1 := hsmooth.intervalIntegrable_apply_curveVelocity hseg1 0 (1 / 2)
    have hint2 := hsmooth.intervalIntegrable_apply_curveVelocity hseg1 (1 / 2) 1
    rw [← TauCeti.pathIntegral_add_adjacent hint1 hint2]
    have harc_int : TauCeti.pathIntegral so3OneForm.1 seg 0 (1 / 2) = 0 := by
      have heq : EqOn seg (fun u ↦ geodesicSO3Frame (p i) (p (finRotate n i))
          (hne i) (hanti i) (darbouxArcParam u)) (Set.uIoo 0 (1 / 2)) := by
        intro u hu
        rw [Set.uIoo_of_le (by norm_num)] at hu
        dsimp only [seg]
        rw [darbouxSO3Seg_def, darbouxCornerParam_of_le hu.2.le, zero_mul, Circle.exp_zero]
        exact so3CircleAction.one_smul _
      have ha1 : ContDiff ℝ 1 darbouxArcParam := contDiff_darbouxArcParam (k := 1) (by simp)
      rw [TauCeti.pathIntegral_congr_of_eqOn_uIoo heq]
      refine (TauCeti.pathIntegral_comp hsmooth
        (contMDiff_geodesicSO3Frame (hne i) (hanti i) (k := 1))
        (σ := darbouxArcParam) (σ' := deriv darbouxArcParam)
        (fun t _ ↦ (ha1.differentiable one_ne_zero t).hasDerivAt)
        ha1.continuous_deriv_one.continuousOn).trans ?_
      exact pathIntegral_so3OneForm_geodesicSO3Frame (hne i) (hanti i) _ _
    have hcor_int : TauCeti.pathIntegral so3OneForm.1 seg (1 / 2) 1 =
        -exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))) := by
      set ϑ := exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))
      set F₁ := geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 1
      let σ : ℝ → ℝ := fun u ↦ darbouxCornerParam u * ϑ
      have hσ : ContDiff ℝ 1 σ :=
        (contDiff_darbouxCornerParam (k := 1) (by simp)).mul contDiff_const
      have heq : EqOn seg (fun u ↦ so3CircleAction.smul (Circle.exp (σ u)) F₁)
          (Set.uIoo (1 / 2) 1) := by
        intro u hu
        rw [Set.uIoo_of_le (by norm_num)] at hu
        dsimp only [seg, σ, F₁]
        rw [darbouxSO3Seg_def, darbouxArcParam_of_ge (by linarith [hu.1])]
      have horb : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1
          (fun θ : ℝ ↦ so3CircleAction.smul (Circle.exp θ) F₁) :=
        (contMDiff_circleExp_smul isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul F₁).of_le
          (by simp)
      have hσ0 : σ (1 / 2) = 0 := by dsimp only [σ]; rw [darbouxCornerParam_half, zero_mul]
      have hσ1 : σ 1 = ϑ := by dsimp only [σ]; rw [darbouxCornerParam_one, one_mul]
      rw [TauCeti.pathIntegral_congr_of_eqOn_uIoo heq]
      refine (TauCeti.pathIntegral_comp hsmooth horb (σ := σ) (σ' := deriv σ)
        (fun t _ ↦ (hσ.differentiable one_ne_zero t).hasDerivAt)
        hσ.continuous_deriv_one.continuousOn).trans ?_
      rw [hσ0, hσ1, pathIntegral_so3OneForm_circleExp_smul, zero_sub]
    rw [harc_int, hcor_int, zero_add]
  rw [hchain, Finset.sum_congr rfl fun i _ ↦ hseg_int i, Finset.sum_neg_distrib, neg_inj]
  rw [← Equiv.sum_comp (finRotate n) fun j ↦
    exteriorAngle (p ((finRotate n).symm j)) (p j) (p (finRotate n j))]
  simp only [Equiv.symm_apply_apply]

/-! ### 3. Inductive spinor lift, `±1` monodromy dichotomy, and `\label{eq:GB_formula}` -/

private lemma finRotate_pow_nat_apply_zero (n : ℕ) [NeZero n] (k : ℕ) :
    ((finRotate n ^ k) (0 : Fin n) : Fin n).val = k % n := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
      by_cases hlast : (finRotate (m + 1) ^ k) (0 : Fin (m + 1)) = Fin.last m
      · have hk : k % (m + 1) = m := by simpa [hlast] using ih.symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ← Nat.mod_add_mod, hk, Nat.mod_self]
      · have hk_ne : k % (m + 1) ≠ m := fun h ↦ hlast (Fin.ext (ih.trans h))
        have hk_lt : k % (m + 1) < m :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos m))) hk_ne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, ih, ← Nat.mod_add_mod,
          Nat.mod_eq_of_lt (Nat.succ_lt_succ hk_lt)]

private lemma finRotate_pow_val_apply_zero (n : ℕ) [NeZero n] (i : Fin n) :
    (finRotate n ^ (i : ℕ)) (0 : Fin n) = i :=
  Fin.ext ((finRotate_pow_nat_apply_zero n i).trans (Nat.mod_eq_of_lt i.isLt))

private lemma finRotate_pow_self_apply_zero (n : ℕ) [NeZero n] :
    (finRotate n ^ n) (0 : Fin n) = 0 :=
  Fin.ext ((finRotate_pow_nat_apply_zero n n).trans (Nat.mod_self n))

/-- Inductive discrete spinor lift `q_k ∈ S³` along the Darboux tangent loop `darbouxSO3Loop`:
starting from `q₀`, each step horizontally transports along `(p_k, p_{k+1})` and rotates in the
Hopf fiber by `-ϑ_{k+1} / 2` so that `Quaternion.sphereToSO3 q_k` matches the edge's initial
Darboux frame. -/
def darbouxSpinorStep {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) : ℕ → S³
  | 0 => q₀
  | k + 1 =>
    let idx := (finRotate n ^ k) 0
    let nxt := finRotate n idx
    let nxt2 := finRotate n nxt
    hopfCircleAction.smul (Circle.exp (-exteriorAngle (p idx) (p nxt) (p nxt2) / 2))
      (dihedralSphere (p idx) (p nxt) (hanti idx) * darbouxSpinorStep p hne hanti q₀ k)

/-- Initial step `darbouxSpinorStep p hne hanti q₀ 0 = q₀`. -/
@[simp]
theorem darbouxSpinorStep_zero {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) :
    darbouxSpinorStep p hne hanti q₀ 0 = q₀ := (rfl)

/-- Step recurrence for `darbouxSpinorStep`. -/
@[simp]
theorem darbouxSpinorStep_succ {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (k : ℕ) :
    darbouxSpinorStep p hne hanti q₀ (k + 1) =
      hopfCircleAction.smul
        (Circle.exp (-exteriorAngle (p ((finRotate n ^ k) 0))
          (p (finRotate n ((finRotate n ^ k) 0)))
          (p (finRotate n (finRotate n ((finRotate n ^ k) 0)))) / 2))
        (dihedralSphere (p ((finRotate n ^ k) 0)) (p (finRotate n ((finRotate n ^ k) 0)))
          (hanti ((finRotate n ^ k) 0)) * darbouxSpinorStep p hne hanti q₀ k) := (rfl)

/-- Every discrete spinor frame `darbouxSpinorStep p hne hanti q₀ k` projects under `hopfMap`
to vertex `p ((finRotate n ^ k) 0)`. -/
theorem hopfMap_darbouxSpinorStep {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    {q₀ : S³} (hq₀ : hopfMap q₀ = p 0) (k : ℕ) :
    hopfMap (darbouxSpinorStep p hne hanti q₀ k) = p ((finRotate n ^ k) 0) := by
  induction k with
  | zero => simpa using hq₀
  | succ k ih =>
    rw [darbouxSpinorStep_succ, hopfMap_smul, hopfMap_dihedralSphere_mul _ ih, pow_succ',
      Equiv.Perm.mul_apply]

private lemma geodesicSO3Frame_congr {p₀ p₁ p₀' p₁' : S²} (h₀ : p₀ = p₀') (h₁ : p₁ = p₁')
    (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (hp' : p₀' ≠ p₁') (h' : p₀' ≠ -p₁') (t : ℝ) :
    geodesicSO3Frame p₀ p₁ hp h t = geodesicSO3Frame p₀' p₁' hp' h' t := by
  subst h₀; subst h₁; rfl

private lemma dihedralSphere_congr {p₀ p₁ p₀' p₁' : S²} (h₀ : p₀ = p₀') (h₁ : p₁ = p₁')
    (h : p₀ ≠ -p₁) (h' : p₀' ≠ -p₁') :
    dihedralSphere p₀ p₁ h = dihedralSphere p₀' p₁' h' := by
  subst h₀; subst h₁; rfl

private lemma fiberRatio_congr {q₁ q₂ q₁' q₂' : S³} (h₁ : q₁ = q₁') (h₂ : q₂ = q₂')
    (hp : hopfMap q₁ = hopfMap q₂) (hp' : hopfMap q₁' = hopfMap q₂') :
    fiberRatio q₁ q₂ hp = fiberRatio q₁' q₂' hp' := by
  subst h₁; subst h₂; rfl

/-- Projecting `darbouxSpinorStep p hne hanti q₀ k` under `Quaternion.sphereToSO3` recovers the
initial Darboux geodesic frame on edge `((finRotate n ^ k) 0)`. -/
theorem sphereToSO3_darbouxSpinorStep {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    {q₀ : S³}
    (hq₀ : Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (p 0) (p (finRotate n 0)) (hne 0) (hanti 0) 0)
    (k : ℕ) :
    Quaternion.sphereToSO3 (darbouxSpinorStep p hne hanti q₀ k) =
      geodesicSO3Frame (p ((finRotate n ^ k) 0)) (p (finRotate n ((finRotate n ^ k) 0)))
        (hne ((finRotate n ^ k) 0)) (hanti ((finRotate n ^ k) 0)) 0 := by
  induction k with
  | zero => simpa using hq₀
  | succ k ih =>
    set idx := (finRotate n ^ k) 0
    set nxt := finRotate n idx
    have hpow : (finRotate n ^ (k + 1)) 0 = nxt := by rw [pow_succ', Equiv.Perm.mul_apply]
    have h1 : Quaternion.sphereToSO3
        (dihedralSphere (p idx) (p nxt) (hanti idx) * darbouxSpinorStep p hne hanti q₀ k) =
        geodesicSO3Frame (p idx) (p nxt) (hne idx) (hanti idx) 1 := by
      rw [← horizontalLiftArc_one (hanti idx)]
      exact sphereToSO3_horizontalLiftArc (hne idx) (hanti idx) ih 1
    rw [darbouxSpinorStep_succ, sphereToSO3_hopfCircleAction_smul_exp_neg_half, h1,
      geodesicSO3Frame_corner_transition (hne idx) (hanti idx) (hne nxt) (hanti nxt) (hfold idx)]
    exact geodesicSO3Frame_congr (congrArg p hpow.symm)
      (congrArg (fun j ↦ p (finRotate n j)) hpow.symm) _ _ _ _ 0

/-- **±1 spinor monodromy dichotomy**: after traversing all `n` edges of a non-folding polygon,
`darbouxSpinorStep p hne hanti q₀ n` returns to `±q₀` in `S³`. -/
theorem darbouxSpinorStep_len_eq_or_neg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    {q₀ : S³}
    (hq₀ : Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (p 0) (p (finRotate n 0)) (hne 0) (hanti 0) 0) :
    darbouxSpinorStep p hne hanti q₀ n = q₀ ∨ darbouxSpinorStep p hne hanti q₀ n = -q₀ := by
  have hstep := sphereToSO3_darbouxSpinorStep p hne hanti hfold hq₀ n
  have hpow : (finRotate n ^ n) 0 = 0 := finRotate_pow_self_apply_zero n
  have heq : Quaternion.sphereToSO3 q₀ =
      Quaternion.sphereToSO3 (darbouxSpinorStep p hne hanti q₀ n) := by
    rw [hstep, hq₀]
    exact geodesicSO3Frame_congr (congrArg p hpow.symm)
      (congrArg (fun j ↦ p (finRotate n j)) hpow.symm) _ _ _ _ 0
  exact (Quaternion.sphereToSO3_eq_iff _ _).mp heq

/-- Existence of an initial spinor lift `q₀ ∈ S³` over the initial Darboux frame. -/
theorem exists_darbouxSpinor_lift {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i)) :
    ∃ q₀ : S³, Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (p 0) (p (finRotate n 0)) (hne 0) (hanti 0) 0 :=
  Quaternion.surjective_sphereToSO3 _

/-- Negating the initial spinor `q₀` negates every step `darbouxSpinorStep p hne hanti q₀ k`. -/
theorem darbouxSpinorStep_neg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (k : ℕ) :
    darbouxSpinorStep p hne hanti (-q₀) k = -darbouxSpinorStep p hne hanti q₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [darbouxSpinorStep_succ, darbouxSpinorStep_succ, ih]
    apply Subtype.ext
    simp [hopfCircleAction_smul_def, Metric.unitSphere.coe_mul, mul_neg, neg_mul]

/-- The spinor monodromy sign (`+1` vs. `-1`) is independent of the choice of spinor lift `q₀`
over the initial Darboux frame. -/
theorem darbouxSpinorStep_len_eq_iff_of_sphereToSO3_eq {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    {q₀ q₀' : S³} (h : Quaternion.sphereToSO3 q₀ = Quaternion.sphereToSO3 q₀') :
    (darbouxSpinorStep p hne hanti q₀ n = q₀ ↔
      darbouxSpinorStep p hne hanti q₀' n = q₀') ∧
      (darbouxSpinorStep p hne hanti q₀ n = -q₀ ↔
        darbouxSpinorStep p hne hanti q₀' n = -q₀') := by
  rcases (Quaternion.sphereToSO3_eq_iff q₀ q₀').mp h with rfl | rfl
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · simp [darbouxSpinorStep_neg, neg_eq_iff_eq_neg, eq_comm]

/-- Smooth spinor segment `ℝ → S³` lifting `darbouxSO3Seg p hne hanti i` along
`Quaternion.sphereToSO3`. -/
def darbouxSpinorSeg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (i : Fin n) (u : ℝ) : S³ :=
  let ϑ := exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))
  hopfCircleAction.smul (Circle.exp (-(darbouxCornerParam u * ϑ) / 2))
    (horizontalLiftArc (p i) (p (finRotate n i))
      (darbouxSpinorStep p hne hanti q₀ (i : ℕ)) (darbouxArcParam u))

/-- Unfolding identity for `darbouxSpinorSeg`. -/
theorem darbouxSpinorSeg_def {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (i : Fin n) (u : ℝ) :
    darbouxSpinorSeg p hne hanti q₀ i u =
      hopfCircleAction.smul
        (Circle.exp (-(darbouxCornerParam u *
          exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))) / 2))
        (horizontalLiftArc (p i) (p (finRotate n i))
          (darbouxSpinorStep p hne hanti q₀ (i : ℕ)) (darbouxArcParam u)) := (rfl)

/-- Smoothness (`C^∞`) of each spinor segment `darbouxSpinorSeg`. -/
theorem contMDiff_darbouxSpinorSeg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (darbouxSpinorSeg p hne hanti q₀ i) := by
  let ϑ := exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))
  have hcirc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun u ↦ Circle.exp (-(darbouxCornerParam u * ϑ) / 2)) :=
    contMDiff_circleExp.comp
      ((((contDiff_darbouxCornerParam (k := ∞)).mul contDiff_const).neg).div_const 2).contMDiff
  have harc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun u ↦ horizontalLiftArc (p i) (p (finRotate n i))
        (darbouxSpinorStep p hne hanti q₀ (i : ℕ)) (darbouxArcParam u)) :=
    (contMDiff_horizontalLiftArc _ _ _).comp (contDiff_darbouxArcParam (k := ∞)).contMDiff
  exact isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp hcirc harc

/-- `darbouxSpinorSeg p hne hanti q₀ i` lifts `darbouxSO3Seg p hne hanti i` under
`Quaternion.sphereToSO3`. -/
theorem sphereToSO3_darbouxSpinorSeg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    {q₀ : S³}
    (hq₀ : Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (p 0) (p (finRotate n 0)) (hne 0) (hanti 0) 0)
    (i : Fin n) (u : ℝ) :
    Quaternion.sphereToSO3 (darbouxSpinorSeg p hne hanti q₀ i u) =
      darbouxSO3Seg p hne hanti i u := by
  have hstep := sphereToSO3_darbouxSpinorStep p hne hanti hfold hq₀ (i : ℕ)
  have hpow : (finRotate n ^ (i : ℕ)) 0 = i := finRotate_pow_val_apply_zero n i
  have hqi : Quaternion.sphereToSO3 (darbouxSpinorStep p hne hanti q₀ (i : ℕ)) =
      geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 0 :=
    hstep.trans (geodesicSO3Frame_congr (congrArg p hpow)
      (congrArg (fun j ↦ p (finRotate n j)) hpow) _ _ _ _ 0)
  rw [darbouxSpinorSeg_def, sphereToSO3_hopfCircleAction_smul_exp_neg_half,
    sphereToSO3_horizontalLiftArc (hne i) (hanti i) hqi, darbouxSO3Seg_def]

/-- Integrating `hopfOneForm` along `darbouxSpinorSeg p hne hanti q₀ i` on `[0, 1]` yields
`-exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))`. -/
theorem pathIntegral_hopfOneForm_darbouxSpinorSeg {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    {q₀ : S³} (hq₀ : hopfMap q₀ = p 0) (i : Fin n) :
    TauCeti.pathIntegral hopfOneForm.1 (darbouxSpinorSeg p hne hanti q₀ i) 0 1 =
      -exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))) := by
  set ϑ := exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))
  set qi := darbouxSpinorStep p hne hanti q₀ (i : ℕ)
  have hqi : hopfMap qi = p i := by
    simpa [qi, finRotate_pow_val_apply_zero n i] using
      hopfMap_darbouxSpinorStep p hne hanti hq₀ (i : ℕ)
  let σ : ℝ → ℝ := fun u ↦ -(darbouxCornerParam u * ϑ) / 2
  have hσ : ContDiff ℝ 1 σ :=
    (((contDiff_darbouxCornerParam (k := 1) (by simp)).mul contDiff_const).neg).div_const 2
  have ha : ContDiff ℝ 1 darbouxArcParam := contDiff_darbouxArcParam (k := 1) (by simp)
  have hcirc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 (fun u ↦ Circle.exp (σ u)) :=
    (contMDiff_circleExp (m := 1)).comp hσ.contMDiff
  have harc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1
      (fun u ↦ horizontalLiftArc (p i) (p (finRotate n i)) qi (darbouxArcParam u)) :=
    (contMDiff_horizontalLiftArc _ _ _ (k := 1)).comp ha.contMDiff
  rw [show darbouxSpinorSeg p hne hanti q₀ i =
      fun u ↦ hopfCircleAction.smul (Circle.exp (σ u))
        (horizontalLiftArc (p i) (p (finRotate n i)) qi (darbouxArcParam u)) from rfl,
    pathIntegral_hopfOneForm_smul hcirc1 harc1 0 1]
  have hint_arc : TauCeti.pathIntegral hopfOneForm.1
      (fun u ↦ horizontalLiftArc (p i) (p (finRotate n i)) qi (darbouxArcParam u)) 0 1 = 0 := by
    refine (TauCeti.pathIntegral_comp (hopfOneForm.isSmoothForm.of_le zero_le)
      (contMDiff_horizontalLiftArc (p i) (p (finRotate n i)) qi (k := 1))
      (σ := darbouxArcParam) (σ' := deriv darbouxArcParam)
      (fun t _ ↦ (ha.differentiable one_ne_zero t).hasDerivAt)
      ha.continuous_deriv_one.continuousOn).trans ?_
    exact pathIntegral_hopfOneForm_horizontalLiftArc hqi _ _
  have hint_circ :
      TauCeti.pathIntegral TauCeti.circleAngularForm (fun u ↦ Circle.exp (σ u)) 0 1 = -ϑ / 2 := by
    refine (TauCeti.pathIntegral_comp (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le)
      (contMDiff_circleExp (m := 1)) (σ := σ) (σ' := deriv σ)
      (fun t _ ↦ (hσ.differentiable one_ne_zero t).hasDerivAt)
      hσ.continuous_deriv_one.continuousOn).trans ?_
    rw [TauCeti.pathIntegral_circleAngularForm_circleExp, show σ 0 = 0 by simp [σ],
      show σ 1 = -ϑ / 2 by simp [σ], sub_zero]
  rw [hint_arc, hint_circ, zero_add]
  ring

private lemma hopfCircleAction_smul_exp_pi (q : S³) :
    hopfCircleAction.smul (Circle.exp Real.pi) q = -q := by
  apply Subtype.ext
  rw [coe_hopfCircleAction_smul_exp, Real.cos_pi, Real.sin_pi, neg_zero]
  ext <;> simp

private lemma darbouxSpinorStep_succ_at {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (q₀ : S³) (i : Fin n) :
    darbouxSpinorStep p hne hanti q₀ ((i : ℕ) + 1) =
      hopfCircleAction.smul
        (Circle.exp (-exteriorAngle (p i) (p (finRotate n i))
          (p (finRotate n (finRotate n i))) / 2))
        (dihedralSphere (p i) (p (finRotate n i)) (hanti i) *
          darbouxSpinorStep p hne hanti q₀ (i : ℕ)) := by
  have hpow : (finRotate n ^ (i : ℕ)) 0 = i := finRotate_pow_val_apply_zero n i
  rw [darbouxSpinorStep_succ]
  congr 2
  · simp [hpow]
  · exact dihedralSphere_congr (congrArg p hpow)
      (congrArg (fun j ↦ p (finRotate n j)) hpow) _ _

private lemma doubleArg_darbouxSpinor_interior {m : ℕ} (p : Fin (m + 1) → S²)
    (hne : ∀ i, p i ≠ p (finRotate (m + 1) i))
    (hanti : ∀ i, p i ≠ -p (finRotate (m + 1) i))
    {q₀ : S³} (hq₀ : hopfMap q₀ = p 0) (i : Fin (m + 1)) (hi : i ≠ Fin.last m) :
    let Γ : SphericalPolygon (m + 1) := ⟨p, hanti⟩
    let q : Fin (m + 1) → S³ := fun j ↦ darbouxSpinorStep p hne hanti q₀ (j : ℕ)
    have hq : ∀ j, hopfMap (q j) = Γ.vertex j := fun j ↦ by
      simpa [q, Γ, finRotate_pow_val_apply_zero (m + 1) j] using
        hopfMap_darbouxSpinorStep p hne hanti hq₀ (j : ℕ)
    doubleArgModFourPi (fiberRatio
      (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate (m + 1) i)) (Γ.ne_neg_next i) * q i)
      (q (finRotate (m + 1) i))
      ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
        (hq (finRotate (m + 1) i)).symm)) =
      ((-exteriorAngle (p i) (p (finRotate (m + 1) i))
        (p (finRotate (m + 1) (finRotate (m + 1) i))) : ℝ) : AddCircle (4 * Real.pi)) := by
  intro Γ q hq
  have hrot : (finRotate (m + 1) i : ℕ) = (i : ℕ) + 1 := by
    rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  set ϑ := exteriorAngle (p i) (p (finRotate (m + 1) i))
    (p (finRotate (m + 1) (finRotate (m + 1) i)))
  set x : S³ := dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate (m + 1) i))
    (Γ.ne_neg_next i) * q i
  have hq_next : q (finRotate (m + 1) i) = hopfCircleAction.smul (Circle.exp (-ϑ / 2)) x := by
    dsimp only [q, x, ϑ]
    rw [hrot, darbouxSpinorStep_succ_at]
  have hfr : fiberRatio x (q (finRotate (m + 1) i))
      ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
        (hq (finRotate (m + 1) i)).symm) = Circle.exp (-ϑ / 2) := by
    rw [fiberRatio_congr rfl hq_next _ (hopfMap_smul _ x).symm, fiberRatio_smul_right]
  rw [hfr, doubleArgModFourPi_exp]
  congr 1; ring

private lemma sum_neg_exteriorAngle_reindexed {n : ℕ} (p : Fin n → S²) :
    ∑ i : Fin n,
        ((-exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))) : ℝ) :
          AddCircle (4 * Real.pi)) =
      ((-∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  have hre : -∑ i : Fin n, exteriorAngle (p i) (p (finRotate n i))
      (p (finRotate n (finRotate n i))) =
      -∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) := by
    congr 1
    rw [← Equiv.sum_comp (finRotate n) fun j ↦
      exteriorAngle (p ((finRotate n).symm j)) (p j) (p (finRotate n j))]
    simp only [Equiv.symm_apply_apply]
  rw [← hre, ← Finset.sum_neg_distrib]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (4 * Real.pi)))
    (fun i ↦ -exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    Finset.univ).symm

/-- **Gauss-Bonnet formula under `+1` spinor monodromy**: when the spinor lift closes up (`q_n =
q₀`), `Γ.signedArea = -∑ᵢ ϑᵢ` modulo `4π` with zero `2π` correction. -/
theorem signedArea_eq_neg_sum_exteriorAngle_of_pos_monodromy {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    {q₀ : S³} (hq₀ : hopfMap q₀ = p 0)
    (hmon : darbouxSpinorStep p hne hanti q₀ n = q₀) :
    ({ vertex := p, ne_neg_next := hanti } : SphericalPolygon n).signedArea =
      ((-∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · let Γ : SphericalPolygon (m + 1) := ⟨p, hanti⟩
    let q : Fin (m + 1) → S³ := fun i ↦ darbouxSpinorStep p hne hanti q₀ (i : ℕ)
    have hq : ∀ i : Fin (m + 1), hopfMap (q i) = Γ.vertex i := fun i ↦ by
      simpa [q, Γ, finRotate_pow_val_apply_zero (m + 1) i] using
        hopfMap_darbouxSpinorStep p hne hanti hq₀ (i : ℕ)
    rw [Γ.signedArea_eq_sum_doubleArgModFourPi q hq, ← sum_neg_exteriorAngle_reindexed p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = Fin.last m
    · subst hi
      set ϑ := exteriorAngle (p (Fin.last m)) (p (finRotate (m + 1) (Fin.last m)))
        (p (finRotate (m + 1) (finRotate (m + 1) (Fin.last m))))
      set x : S³ := dihedralSphere (Γ.vertex (Fin.last m))
        (Γ.vertex (finRotate (m + 1) (Fin.last m))) (Γ.ne_neg_next (Fin.last m)) *
        q (Fin.last m)
      have hq_next : q (finRotate (m + 1) (Fin.last m)) =
          hopfCircleAction.smul (Circle.exp (-ϑ / 2)) x := by
        rw [finRotate_last]
        change q₀ = hopfCircleAction.smul (Circle.exp (-ϑ / 2)) x
        rw [← hmon]
        exact darbouxSpinorStep_succ_at p hne hanti q₀ (Fin.last m)
      have hfr : fiberRatio x (q (finRotate (m + 1) (Fin.last m)))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next (Fin.last m)) (hq (Fin.last m))).trans
            (hq (finRotate (m + 1) (Fin.last m))).symm) = Circle.exp (-ϑ / 2) := by
        rw [fiberRatio_congr rfl hq_next _ (hopfMap_smul _ x).symm, fiberRatio_smul_right]
      rw [hfr, doubleArgModFourPi_exp]
      congr 1; ring
    · exact doubleArg_darbouxSpinor_interior p hne hanti hq₀ i hi

/-- **Classical Gauss-Bonnet formula under `-1` spinor monodromy** (`\label{eq:GB_formula}`,
`main.tex:109–111, 925–946`): when the spinor lift returns to `-q₀`, the closing half-fiber jump
adds `2π`, yielding `Γ.signedArea = 2π - ∑ᵢ ϑᵢ` modulo `4π`. -/
theorem signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy {n : ℕ} [NeZero n]
    (p : Fin n → S²) (hne : ∀ i, p i ≠ p (finRotate n i))
    (hanti : ∀ i, p i ≠ -p (finRotate n i)) {q₀ : S³} (hq₀ : hopfMap q₀ = p 0)
    (hmon : darbouxSpinorStep p hne hanti q₀ n = -q₀) :
    ({ vertex := p, ne_neg_next := hanti } : SphericalPolygon n).signedArea =
      ((2 * Real.pi - ∑ i : Fin n,
          exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · let Γ : SphericalPolygon (m + 1) := ⟨p, hanti⟩
    let q : Fin (m + 1) → S³ := fun i ↦ darbouxSpinorStep p hne hanti q₀ (i : ℕ)
    have hq : ∀ i : Fin (m + 1), hopfMap (q i) = Γ.vertex i := fun i ↦ by
      simpa [q, Γ, finRotate_pow_val_apply_zero (m + 1) i] using
        hopfMap_darbouxSpinorStep p hne hanti hq₀ (i : ℕ)
    have hsum :
        ((2 * Real.pi - ∑ i : Fin (m + 1),
            exteriorAngle (p ((finRotate (m + 1)).symm i)) (p i) (p (finRotate (m + 1) i)) : ℝ) :
          AddCircle (4 * Real.pi)) =
          ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) +
            ((-∑ i : Fin (m + 1),
                exteriorAngle (p ((finRotate (m + 1)).symm i)) (p i)
                  (p (finRotate (m + 1) i)) : ℝ) : AddCircle (4 * Real.pi)) := by
      rw [sub_eq_add_neg, QuotientAddGroup.mk_add]
    rw [Γ.signedArea_eq_sum_doubleArgModFourPi q hq, hsum, ← sum_neg_exteriorAngle_reindexed p,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
    have hlast :
        doubleArgModFourPi (fiberRatio
          (dihedralSphere (Γ.vertex (Fin.last m)) (Γ.vertex (finRotate (m + 1) (Fin.last m)))
            (Γ.ne_neg_next (Fin.last m)) * q (Fin.last m))
          (q (finRotate (m + 1) (Fin.last m)))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next (Fin.last m)) (hq (Fin.last m))).trans
            (hq (finRotate (m + 1) (Fin.last m))).symm)) =
          ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) +
            ((-exteriorAngle (p (Fin.last m)) (p (finRotate (m + 1) (Fin.last m)))
                (p (finRotate (m + 1) (finRotate (m + 1) (Fin.last m)))) : ℝ) :
              AddCircle (4 * Real.pi)) := by
      set ϑ := exteriorAngle (p (Fin.last m)) (p (finRotate (m + 1) (Fin.last m)))
        (p (finRotate (m + 1) (finRotate (m + 1) (Fin.last m))))
      set x : S³ := dihedralSphere (Γ.vertex (Fin.last m))
        (Γ.vertex (finRotate (m + 1) (Fin.last m))) (Γ.ne_neg_next (Fin.last m)) *
        q (Fin.last m)
      have hq_next : q (finRotate (m + 1) (Fin.last m)) =
          hopfCircleAction.smul (Circle.exp (Real.pi - ϑ / 2)) x := by
        rw [finRotate_last]
        change q₀ = hopfCircleAction.smul (Circle.exp (Real.pi - ϑ / 2)) x
        have hstep_eq : darbouxSpinorStep p hne hanti q₀ (m + 1) =
            hopfCircleAction.smul (Circle.exp (-ϑ / 2)) x :=
          darbouxSpinorStep_succ_at p hne hanti q₀ (Fin.last m)
        have hneg : q₀ = -(darbouxSpinorStep p hne hanti q₀ (m + 1)) := by
          rw [hmon, neg_neg]
        have hmul_smul : ∀ (a b : Circle) (z : S³),
            hopfCircleAction.smul (a * b) z = hopfCircleAction.smul a (hopfCircleAction.smul b z) :=
          hopfCircleAction.mul_smul
        rw [hneg, hstep_eq, ← hopfCircleAction_smul_exp_pi, ← hmul_smul, ← Circle.exp_add,
          sub_eq_add_neg, neg_div]
      have hfr : fiberRatio x (q (finRotate (m + 1) (Fin.last m)))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next (Fin.last m)) (hq (Fin.last m))).trans
            (hq (finRotate (m + 1) (Fin.last m))).symm) = Circle.exp (Real.pi - ϑ / 2) := by
        rw [fiberRatio_congr rfl hq_next _ (hopfMap_smul _ x).symm, fiberRatio_smul_right]
      rw [hfr, doubleArgModFourPi_exp, ← QuotientAddGroup.mk_add]
      congr 1; ring
    have hrest :
        ∑ i ∈ Finset.univ.erase (Fin.last m), doubleArgModFourPi (fiberRatio
          (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate (m + 1) i)) (Γ.ne_neg_next i) * q i)
          (q (finRotate (m + 1) i))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
            (hq (finRotate (m + 1) i)).symm)) =
          ∑ i ∈ Finset.univ.erase (Fin.last m),
            ((-exteriorAngle (p i) (p (finRotate (m + 1) i))
              (p (finRotate (m + 1) (finRotate (m + 1) i))) : ℝ) : AddCircle (4 * Real.pi)) :=
      Finset.sum_congr rfl fun i hi ↦
        doubleArg_darbouxSpinor_interior p hne hanti hq₀ i (Finset.ne_of_mem_erase hi)
    rw [hlast, hrest]
    abel

/-- Integrating `hopfOneForm` along the half-fiber orbit `θ ↦ hopfCircleAction.smul (Circle.exp θ)
(-q₀)` connecting `-q₀` (`θ = 0`) to `q₀` (`θ = π`) equals `2π` (`main.tex:927–931`). -/
theorem pathIntegral_hopfOneForm_halfFiber_closure (q₀ : S³) :
    hopfCircleAction.smul (Circle.exp 0) (-q₀) = -q₀ ∧
      hopfCircleAction.smul (Circle.exp Real.pi) (-q₀) = q₀ ∧
      TauCeti.pathIntegral hopfOneForm.1
        (fun θ : ℝ ↦ hopfCircleAction.smul (Circle.exp θ) (-q₀)) 0 Real.pi = 2 * Real.pi := by
  refine ⟨by rw [Circle.exp_zero]; exact hopfCircleAction.one_smul (-q₀),
    by rw [hopfCircleAction_smul_exp_pi, neg_neg], ?_⟩
  rw [isCircleConnectionOneForm_half_hopfOneForm.pathIntegral_of_smul (-q₀) 0 Real.pi]
  ring

/-- Smooth-lift path-integral explanation of the `2π` jump (`main.tex:927–931`): for `-1` spinor
monodromy, summing the `n` lifted Darboux segments and the half-fiber closure from `-q₀` to `q₀`
adds `2π` to `TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Loop p hne hanti) 0 (2π)`, matching
`2π - ∑ᵢ ϑᵢ` and `Γ.signedArea` modulo `4π`. -/
theorem pathIntegral_darbouxSpinor_neg_monodromy_jump {n : ℕ} [NeZero n] (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    {q₀ : S³}
    (hq₀ : Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (p 0) (p (finRotate n 0)) (hne 0) (hanti 0) 0)
    (hmon : darbouxSpinorStep p hne hanti q₀ n = -q₀) :
    ∑ i : Fin n, TauCeti.pathIntegral hopfOneForm.1 (darbouxSpinorSeg p hne hanti q₀ i) 0 1 +
        TauCeti.pathIntegral hopfOneForm.1
          (fun θ : ℝ ↦ hopfCircleAction.smul (Circle.exp θ) (-q₀)) 0 Real.pi =
      TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Loop p hne hanti) 0 (2 * Real.pi) +
        2 * Real.pi ∧
      ((TauCeti.pathIntegral so3OneForm.1 (darbouxSO3Loop p hne hanti) 0 (2 * Real.pi) +
          2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) =
        ({ vertex := p, ne_neg_next := hanti } : SphericalPolygon n).signedArea := by
  have hhopf : hopfMap q₀ = p 0 := by
    rw [← so3Proj_sphereToSO3 q₀, hq₀, so3Proj_geodesicSO3Frame_zero]
  have hsum_spin :
      ∑ i : Fin n, TauCeti.pathIntegral hopfOneForm.1 (darbouxSpinorSeg p hne hanti q₀ i) 0 1 =
        -∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) := by
    rw [Finset.sum_congr rfl fun i _ ↦
        pathIntegral_hopfOneForm_darbouxSpinorSeg p hne hanti hhopf i,
      Finset.sum_neg_distrib, neg_inj]
    rw [← Equiv.sum_comp (finRotate n) fun j ↦
      exteriorAngle (p ((finRotate n).symm j)) (p j) (p (finRotate n j))]
    simp only [Equiv.symm_apply_apply]
  have hso3 := pathIntegral_so3OneForm_darbouxSO3Loop p hne hanti hfold
  have hjump := (pathIntegral_hopfOneForm_halfFiber_closure q₀).2.2
  refine ⟨by linarith, ?_⟩
  rw [hso3, signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy p hne hanti hhopf hmon]
  congr 1; ring

/-! ### 4. Positive-octant `-1` monodromy witness and rational figure-eight `+1` counterexample -/

private lemma unitCross_octant_zero : unitCross sphereI sphereJ = sphereK.1 := by
  rw [unitCross_def]
  have hcr : toLp 2 (ofLp sphereI.1 ⨯₃ ofLp sphereJ.1) = sphereK.1 := by
    ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  rw [hcr, mem_sphere_zero_iff_norm.mp sphereK.2, inv_one, one_smul]

private lemma unitCross_octant_one : unitCross sphereJ sphereK = sphereI.1 := by
  rw [unitCross_def]
  have hcr : toLp 2 (ofLp sphereJ.1 ⨯₃ ofLp sphereK.1) = sphereI.1 := by
    ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  rw [hcr, mem_sphere_zero_iff_norm.mp sphereI.2, inv_one, one_smul]

private lemma unitCross_octant_two : unitCross sphereK sphereI = sphereJ.1 := by
  rw [unitCross_def]
  have hcr : toLp 2 (ofLp sphereK.1 ⨯₃ ofLp sphereI.1) = sphereJ.1 := by
    ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  rw [hcr, mem_sphere_zero_iff_norm.mp sphereJ.2, inv_one, one_smul]

/-- Consecutive edge normals of `octantPolygon` are non-antipodal. -/
theorem octant_vertices_nonfolding (i : Fin 3) :
    unitCross (octantPolygon.vertex i) (octantPolygon.vertex (finRotate 3 i)) ≠
      -unitCross (octantPolygon.vertex (finRotate 3 i))
        (octantPolygon.vertex (finRotate 3 (finRotate 3 i))) := by
  rw [octantPolygon_vertex]
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  fin_cases i
  · change unitCross sphereI (![sphereI, sphereJ, sphereK] (finRotate 3 0)) ≠
      -unitCross (![sphereI, sphereJ, sphereK] (finRotate 3 0))
        (![sphereI, sphereJ, sphereK] (finRotate 3 (finRotate 3 0)))
    rw [r0, r1]; change unitCross sphereI sphereJ ≠ -unitCross sphereJ sphereK
    rw [unitCross_octant_zero, unitCross_octant_one]
    intro h; have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) h
    simp [coe_sphereK, coe_sphereI] at hz
  · change unitCross sphereJ (![sphereI, sphereJ, sphereK] (finRotate 3 1)) ≠
      -unitCross (![sphereI, sphereJ, sphereK] (finRotate 3 1))
        (![sphereI, sphereJ, sphereK] (finRotate 3 (finRotate 3 1)))
    rw [r1, r2]; change unitCross sphereJ sphereK ≠ -unitCross sphereK sphereI
    rw [unitCross_octant_one, unitCross_octant_two]
    intro h; have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 0) h
    simp [coe_sphereI, coe_sphereJ] at hx
  · change unitCross sphereK (![sphereI, sphereJ, sphereK] (finRotate 3 2)) ≠
      -unitCross (![sphereI, sphereJ, sphereK] (finRotate 3 2))
        (![sphereI, sphereJ, sphereK] (finRotate 3 (finRotate 3 2)))
    rw [r2, r0]; change unitCross sphereK sphereI ≠ -unitCross sphereI sphereJ
    rw [unitCross_octant_two, unitCross_octant_zero]
    intro h; have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 1) h
    simp [coe_sphereJ, coe_sphereK] at hy

/-- The identity spinor `1 ∈ S³` projects under `Quaternion.sphereToSO3` to the initial Darboux
frame of `octantPolygon`. -/
theorem sphereToSO3_one_eq_geodesicSO3Frame_octant :
    Quaternion.sphereToSO3 (1 : S³) =
      geodesicSO3Frame sphereI sphereJ
        (fun h ↦ by
          have h0 := congrArg (fun p : S² ↦ ofLp p.1 0) h
          simp [coe_sphereI, coe_sphereJ] at h0)
        sphereI_ne_neg_sphereJ 0 := by
  apply Subtype.ext
  have h1 : (Quaternion.sphereToSO3 (1 : S³)).1 = 1 := by
    change (Quaternion.sphereToSO3 ⟨1, by simp⟩).1 = 1
    rw [Quaternion.sphereToSO3_one]; rfl
  have hij : ⟪sphereI.1, sphereJ.1⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereI, coe_sphereJ]
  rw [h1, coe_geodesicSO3Frame]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
    zero_add, hij, Real.arccos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, inv_one,
    sub_zero]
  ext i j
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coe_sphereI, coe_sphereJ, cross_apply]

/-- **Positive-octant `-1` spinor monodromy witness**: starting from `q₀ = 1`, three Darboux
spinor steps around `octantPolygon` produce `-1 ∈ S³`. -/
theorem octant_spinor_monodromy_neg_one :
    darbouxSpinorStep ![sphereI, sphereJ, sphereK] octant_vertices_ne octant_vertices_ne_neg
        (1 : S³) 3 = -(1 : S³) := by
  let h := Real.sqrt 2 / 2
  have hh_sq : h * h = 1 / 2 := by
    dsimp only [h]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h2
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = h := by
    dsimp only [h]
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hinv_sqrt_two : (2 : ℝ)⁻¹.sqrt = h := by simpa only [one_div] using hsqrt_half
  have hq_exp (q : S³) :
      (hopfCircleAction.smul (Circle.exp (-(Real.pi / 2) / 2)) q).1 =
        q.1 * ⟨h, h, 0, 0⟩ := by
    rw [coe_hopfCircleAction_smul_exp, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, neg_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hd_ij : (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ).1 = ⟨h, 0, 0, h⟩ := by
    have hij : ⟪sphereI.1, sphereJ.1⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereI, coe_sphereJ]
    rw [coe_dihedralSphere, hij, add_zero, mul_zero, add_zero, hsqrt_half, hinv_sqrt_two]
    ext <;> simp [coe_sphereI, coe_sphereJ, cross_apply, vecToImQuat_apply]
  have hd_jk : (dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK).1 = ⟨h, h, 0, 0⟩ := by
    have hjk : ⟪sphereJ.1, sphereK.1⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereJ, coe_sphereK]
    rw [coe_dihedralSphere, hjk, add_zero, mul_zero, add_zero, hsqrt_half, hinv_sqrt_two]
    ext <;> simp [coe_sphereJ, coe_sphereK, cross_apply, vecToImQuat_apply]
  have hd_ki : (dihedralSphere sphereK sphereI sphereK_ne_neg_sphereI).1 = ⟨h, 0, h, 0⟩ := by
    have hki : ⟪sphereK.1, sphereI.1⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereK, coe_sphereI]
    rw [coe_dihedralSphere, hki, add_zero, mul_zero, add_zero, hsqrt_half, hinv_sqrt_two]
    ext <;> simp [coe_sphereK, coe_sphereI, cross_apply, vecToImQuat_apply]
  have p0 : (finRotate 3 ^ 0) (0 : Fin 3) = 0 := by decide
  have p1 : (finRotate 3 ^ 1) (0 : Fin 3) = 1 := by decide
  have p2 : (finRotate 3 ^ 2) (0 : Fin 3) = 2 := by decide
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have h1 : (darbouxSpinorStep ![sphereI, sphereJ, sphereK] octant_vertices_ne
      octant_vertices_ne_neg (1 : S³) 1).1 = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
    rw [darbouxSpinorStep_succ, darbouxSpinorStep_zero]
    simp only [p0, r0, r1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, exteriorAngle_sphereI_sphereJ_sphereK, hq_exp,
      Metric.unitSphere.coe_mul, hd_ij]
    ext <;> simp <;> nlinarith [hh_sq]
  have h2 : (darbouxSpinorStep ![sphereI, sphereJ, sphereK] octant_vertices_ne
      octant_vertices_ne_neg (1 : S³) 2).1 = ⟨-(1 / 2), 1 / 2, 1 / 2, 1 / 2⟩ := by
    rw [darbouxSpinorStep_succ]
    simp only [p1, r1, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, exteriorAngle_sphereJ_sphereK_sphereI, hq_exp,
      Metric.unitSphere.coe_mul, h1, hd_jk]
    ext <;> simp <;> nlinarith [hh_sq]
  apply Subtype.ext
  rw [darbouxSpinorStep_succ]
  simp only [p2, r2, r0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, exteriorAngle_sphereK_sphereI_sphereJ, hq_exp,
    Metric.unitSphere.coe_mul, h2, hd_ki]
  ext <;> simp <;> nlinarith [hh_sq]

/-- Recovering `signedArea_octantPolygon = π / 2` from the `-1` spinor monodromy Gauss-Bonnet
formula (`2π - 3(π/2)`). -/
theorem octantPolygon_gauss_bonnet :
    octantPolygon.signedArea =
      ((2 * Real.pi - ∑ i : Fin 3,
          exteriorAngle (octantPolygon.vertex ((finRotate 3).symm i))
            (octantPolygon.vertex i) (octantPolygon.vertex (finRotate 3 i)) : ℝ) :
        AddCircle (4 * Real.pi)) ∧
      octantPolygon.signedArea = ((Real.pi / 2 : ℝ) : AddCircle (4 * Real.pi)) := by
  have hoct : octantPolygon = ⟨![sphereI, sphereJ, sphereK], octant_vertices_ne_neg⟩ :=
    SphericalPolygon.ext octantPolygon_vertex
  have hgb := signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy
    ![sphereI, sphereJ, sphereK] octant_vertices_ne octant_vertices_ne_neg
    (hopfMap_one : hopfMap (1 : S³) = (![sphereI, sphereJ, sphereK] : Fin 3 → S²) 0)
    octant_spinor_monodromy_neg_one
  have hgb' : octantPolygon.signedArea =
      ((2 * Real.pi - ∑ i : Fin 3,
          exteriorAngle (octantPolygon.vertex ((finRotate 3).symm i))
            (octantPolygon.vertex i) (octantPolygon.vertex (finRotate 3 i)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
    rw [octantPolygon_vertex]
    conv_lhs => rw [hoct]
    exact hgb
  refine ⟨hgb', ?_⟩
  rw [hgb']
  have s0 : (finRotate 3).symm 0 = 2 := by decide
  have s1 : (finRotate 3).symm 1 = 0 := by decide
  have s2 : (finRotate 3).symm 2 = 1 := by decide
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  rw [Fin.sum_univ_three, s0, s1, s2, r0, r1, r2]
  simp only [octantPolygon_vertex, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    exteriorAngle_sphereK_sphereI_sphereJ, exteriorAngle_sphereI_sphereJ_sphereK,
    exteriorAngle_sphereJ_sphereK_sphereI]
  congr 1; ring

private lemma unit_sphere_two_thirds_mem (a b c : ℝ) (ha : a = 2 / 3 ∨ a = -(2 / 3))
    (hb : b = 2 / 3 ∨ b = -(2 / 3)) (hc : c = 1 / 3 ∨ c = -(1 / 3)) :
    toLp 2 ![a, b, c] ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have ha2 : a ^ 2 = 4 / 9 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : b ^ 2 = 4 / 9 := by rcases hb with rfl | rfl <;> norm_num
  have hc2 : c ^ 2 = 1 / 9 := by rcases hc with rfl | rfl <;> norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  rw [ha2, hb2, hc2]; norm_num

/-- Rational vertices of the figure-eight spherical `4`-gon on `S²`:
`(2/3, 2/3, 1/3)`, `(2/3, 2/3, -1/3)`, `(2/3, -2/3, 1/3)`, `(2/3, -2/3, -1/3)`. -/
def figEightVerts : Fin 4 → S² :=
  ![⟨toLp 2 ![2 / 3, 2 / 3, 1 / 3],
      unit_sphere_two_thirds_mem _ _ _ (.inl rfl) (.inl rfl) (.inl rfl)⟩,
    ⟨toLp 2 ![2 / 3, 2 / 3, -(1 / 3)],
      unit_sphere_two_thirds_mem _ _ _ (.inl rfl) (.inl rfl) (.inr rfl)⟩,
    ⟨toLp 2 ![2 / 3, -(2 / 3), 1 / 3],
      unit_sphere_two_thirds_mem _ _ _ (.inl rfl) (.inr rfl) (.inl rfl)⟩,
    ⟨toLp 2 ![2 / 3, -(2 / 3), -(1 / 3)],
      unit_sphere_two_thirds_mem _ _ _ (.inl rfl) (.inr rfl) (.inr rfl)⟩]

@[simp] theorem figEightVerts_zero :
    (figEightVerts 0).1 = toLp 2 ![2 / 3, 2 / 3, 1 / 3] := by simp [figEightVerts]
@[simp] theorem figEightVerts_one :
    (figEightVerts 1).1 = toLp 2 ![2 / 3, 2 / 3, -(1 / 3)] := by simp [figEightVerts]
@[simp] theorem figEightVerts_two :
    (figEightVerts 2).1 = toLp 2 ![2 / 3, -(2 / 3), 1 / 3] := by simp [figEightVerts]
@[simp] theorem figEightVerts_three :
    (figEightVerts 3).1 = toLp 2 ![2 / 3, -(2 / 3), -(1 / 3)] := by simp [figEightVerts]

/-- Consecutive vertices of `figEightVerts` are distinct. -/
theorem figEight_ne (i : Fin 4) : figEightVerts i ≠ figEightVerts (finRotate 4 i) := by
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  fin_cases i
  · change figEightVerts 0 ≠ figEightVerts (finRotate 4 0)
    rw [r0]; intro h; have hz := congrArg (fun p : S² ↦ ofLp p.1 2) h; simp at hz; norm_num at hz
  · change figEightVerts 1 ≠ figEightVerts (finRotate 4 1)
    rw [r1]; intro h; have hy := congrArg (fun p : S² ↦ ofLp p.1 1) h; simp at hy; norm_num at hy
  · change figEightVerts 2 ≠ figEightVerts (finRotate 4 2)
    rw [r2]; intro h; have hz := congrArg (fun p : S² ↦ ofLp p.1 2) h; simp at hz; norm_num at hz
  · change figEightVerts 3 ≠ figEightVerts (finRotate 4 3)
    rw [r3]; intro h; have hy := congrArg (fun p : S² ↦ ofLp p.1 1) h; simp at hy; norm_num at hy

/-- Consecutive vertices of `figEightVerts` are non-antipodal (every vertex has `x = 2/3 > 0`). -/
theorem figEight_ne_neg (i : Fin 4) : figEightVerts i ≠ -figEightVerts (finRotate 4 i) := by
  intro h
  have h0 := congrArg (fun p : S² ↦ ofLp p.1 0) h
  have hx : ∀ j : Fin 4, ofLp (figEightVerts j).1 0 = 2 / 3 := fun j ↦ by
    fin_cases j <;> simp
  rw [coe_neg_sphere, ofLp_neg, Pi.neg_apply, hx i, hx (finRotate 4 i)] at h0
  norm_num at h0

/-- Consecutive edge normals of `figEightVerts` are non-antipodal (`z`-coordinates alternate
between `0` and `±2/√5`). -/
theorem figEight_nonfolding (i : Fin 4) :
    unitCross (figEightVerts i) (figEightVerts (finRotate 4 i)) ≠
      -unitCross (figEightVerts (finRotate 4 i))
        (figEightVerts (finRotate 4 (finRotate 4 i))) := by
  have h2_zero {a b : S²} (hcr : ofLp (toLp 2 (ofLp a.1 ⨯₃ ofLp b.1)) 2 = 0) :
      ofLp (unitCross a b) 2 = 0 := by
    rw [unitCross_def, ofLp_smul, Pi.smul_apply, hcr, smul_zero]
  have h2_ne {a b : S²} (hcr : ofLp (toLp 2 (ofLp a.1 ⨯₃ ofLp b.1)) 2 ≠ 0) :
      ofLp (unitCross a b) 2 ≠ 0 := by
    have hn : ‖toLp 2 (ofLp a.1 ⨯₃ ofLp b.1)‖ ≠ 0 := fun h0 ↦ hcr <| by
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) (norm_eq_zero.mp h0)
      simpa using hv
    rw [unitCross_def, ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hn) hcr
  have hc01 : ofLp (toLp 2 (ofLp (figEightVerts 0).1 ⨯₃ ofLp (figEightVerts 1).1)) 2 = 0 := by
    simp [cross_apply]
  have hc12 : ofLp (toLp 2 (ofLp (figEightVerts 1).1 ⨯₃ ofLp (figEightVerts 2).1)) 2 ≠ 0 := by
    simp [cross_apply]; norm_num
  have hc23 : ofLp (toLp 2 (ofLp (figEightVerts 2).1 ⨯₃ ofLp (figEightVerts 3).1)) 2 = 0 := by
    simp [cross_apply]
  have hc30 : ofLp (toLp 2 (ofLp (figEightVerts 3).1 ⨯₃ ofLp (figEightVerts 0).1)) 2 ≠ 0 := by
    simp [cross_apply]
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  fin_cases i
  · change unitCross (figEightVerts 0) (figEightVerts (finRotate 4 0)) ≠
      -unitCross (figEightVerts (finRotate 4 0)) (figEightVerts (finRotate 4 (finRotate 4 0)))
    rw [r0, r1]; intro h
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) h
    rw [ofLp_neg, Pi.neg_apply, h2_zero hc01, eq_comm, neg_eq_zero] at hz
    exact h2_ne hc12 hz
  · change unitCross (figEightVerts 1) (figEightVerts (finRotate 4 1)) ≠
      -unitCross (figEightVerts (finRotate 4 1)) (figEightVerts (finRotate 4 (finRotate 4 1)))
    rw [r1, r2]; intro h
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) h
    rw [ofLp_neg, Pi.neg_apply, h2_zero hc23, neg_zero] at hz
    exact h2_ne hc12 hz
  · change unitCross (figEightVerts 2) (figEightVerts (finRotate 4 2)) ≠
      -unitCross (figEightVerts (finRotate 4 2)) (figEightVerts (finRotate 4 (finRotate 4 2)))
    rw [r2, r3]; intro h
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) h
    rw [ofLp_neg, Pi.neg_apply, h2_zero hc23, eq_comm, neg_eq_zero] at hz
    exact h2_ne hc30 hz
  · change unitCross (figEightVerts 3) (figEightVerts (finRotate 4 3)) ≠
      -unitCross (figEightVerts (finRotate 4 3)) (figEightVerts (finRotate 4 (finRotate 4 3)))
    rw [r3, r0]; intro h
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ofLp v 2) h
    rw [ofLp_neg, Pi.neg_apply, h2_zero hc01, neg_zero] at hz
    exact h2_ne hc30 hz

/-- Rational figure-eight spherical `4`-gon on `S²`. -/
def figEightPolygon : SphericalPolygon 4 where
  vertex := figEightVerts
  ne_neg_next := figEight_ne_neg

/-- Vertex table of `figEightPolygon`. -/
@[simp]
theorem figEightPolygon_vertex : figEightPolygon.vertex = figEightVerts := (rfl)

/-- The symmetric figure-eight `4`-gon `figEightPolygon` encloses zero signed spherical area in
`AddCircle (4 * Real.pi)`. -/
theorem signedArea_figEightPolygon : figEightPolygon.signedArea = 0 := by
  have hZ : ∀ i : Fin 4, sphereI ≠ -figEightPolygon.vertex i := fun i h ↦ by
    have h0 := congrArg (fun p : S² ↦ ofLp p.1 0) h
    have hx : ∀ j : Fin 4, ofLp (figEightVerts j).1 0 = 2 / 3 := fun j ↦ by
      fin_cases j <;> simp
    rw [coe_sphereI, coe_neg_sphere, ofLp_neg, Pi.neg_apply, figEightPolygon_vertex, hx i] at h0
    norm_num at h0
  rw [figEightPolygon.signedArea_eq_sum_poleLift_three_dihedral hZ
    (hopfMap_one : hopfMap (1 : S³) = sphereI)]
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  have hin (u v : EuclideanSpace ℝ (Fin 3)) :
      ⟪u, v⟫_ℝ = ofLp u 0 * ofLp v 0 + ofLp u 1 * ofLp v 1 + ofLp u 2 * ofLp v 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
  let φ : Fin 4 → Circle := fun i ↦
    fiberRatio
      (dihedralSphere (figEightPolygon.vertex (finRotate 4 i)) sphereI
          (ne_neg_symm (hZ (finRotate 4 i))) *
        (dihedralSphere (figEightPolygon.vertex i) (figEightPolygon.vertex (finRotate 4 i))
            (figEightPolygon.ne_neg_next i) *
          (dihedralSphere sphereI (figEightPolygon.vertex i) (hZ i) * (1 : S³))))
      (1 : S³)
      ((hopfMap_three_dihedralSphere_mul (hZ i) (figEightPolygon.ne_neg_next i)
        (ne_neg_symm (hZ (finRotate 4 i))) hopfMap_one).trans hopfMap_one.symm)
  have hterm_eq : ∀ i : Fin 4, (φ i : ℂ) =
      (((1 + ⟪(figEightVerts i).1, (figEightVerts (finRotate 4 i)).1⟫_ℝ +
          ⟪(figEightVerts (finRotate 4 i)).1, sphereI.1⟫_ℝ +
          ⟪sphereI.1, (figEightVerts i).1⟫_ℝ : ℝ) : ℂ) +
        (det3 (figEightVerts i).1 (figEightVerts (finRotate 4 i)).1 sphereI.1 : ℂ) * Complex.I) /
      Real.sqrt (2 * (1 + ⟪(figEightVerts i).1, (figEightVerts (finRotate 4 i)).1⟫_ℝ) *
        (1 + ⟪(figEightVerts (finRotate 4 i)).1, sphereI.1⟫_ℝ) *
        (1 + ⟪sphereI.1, (figEightVerts i).1⟫_ℝ)) := fun i ↦ by
    dsimp only [φ]
    rw [coe_fiberRatio_three_dihedralSphere (hZ i) (figEightPolygon.ne_neg_next i)
        (ne_neg_symm (hZ (finRotate 4 i))) (hopfMap_one : hopfMap (1 : S³) = sphereI),
      det3_cycle_left sphereI.1]
    simp only [figEightPolygon_vertex]
    congr 1
    · congr 2; ring
    · congr 2; ring
  have harg_zero (i : Fin 4)
      (hval : (φ i : ℂ) = (((20 / 9 : ℝ) : ℂ) + (0 : ℝ) * Complex.I) / Real.sqrt (400 / 81)) :
      Complex.arg (φ i : ℂ) = 0 := by
    have hre : (φ i : ℂ).re = 1 := by
      rw [hval, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, Complex.ofReal_im, zero_mul]
      rw [show (400 / 81 : ℝ) = (20 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have him : (φ i : ℂ).im = 0 := by
      rw [hval, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_one, Complex.ofReal_re, zero_mul, add_zero]
      norm_num
    have hcoe : (φ i : ℂ) = 1 := Complex.ext hre him
    rw [hcoe, Complex.arg_one]
  have h1 : Complex.arg (φ 1 : ℂ) = 0 := harg_zero 1 <| by
    have hval := hterm_eq 1
    rw [r1, hin, hin, hin, det3_def, hin] at hval
    simp only [figEightVerts_one, figEightVerts_two, coe_sphereI, cross_apply, ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hval
    rw [hval]; norm_num
  have h3 : Complex.arg (φ 3 : ℂ) = 0 := harg_zero 3 <| by
    have hval := hterm_eq 3
    rw [r3, hin, hin, hin, det3_def, hin] at hval
    simp only [figEightVerts_three, figEightVerts_zero, coe_sphereI, cross_apply, ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hval
    rw [hval]; norm_num
  have h02 : Complex.arg (φ 0 : ℂ) + Complex.arg (φ 2 : ℂ) = 0 := by
    have hv0 := hterm_eq 0
    have hv2 := hterm_eq 2
    rw [r0, hin, hin, hin, det3_def, hin] at hv0
    rw [r2, hin, hin, hin, det3_def, hin] at hv2
    simp only [figEightVerts_zero, figEightVerts_one, figEightVerts_two, figEightVerts_three,
      coe_sphereI, cross_apply, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hv0 hv2
    have hconj : (φ 2 : ℂ) = star (φ 0 : ℂ) := by
      rw [hv0, hv2, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      · congr 1
        · norm_num
        · norm_num
      · congr 1; norm_num
    have hre0 : 0 < (φ 0 : ℂ).re := by
      rw [hv0, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, Complex.ofReal_im, zero_mul]
      refine div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hne_pi : Complex.arg (φ 0 : ℂ) ≠ Real.pi := fun heq ↦ by
      have hnonpos := (Complex.arg_eq_pi_iff.mp heq).1
      linarith
    rw [hconj, Complex.star_def, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]
    ring
  change ((2 * ∑ i : Fin 4, Complex.arg (φ i : ℂ) : ℝ) : AddCircle (4 * Real.pi)) = 0
  rw [Fin.sum_univ_four, h1, h3]
  have hsum0 : Complex.arg (φ 0 : ℂ) + 0 + Complex.arg (φ 2 : ℂ) + 0 = 0 := by linarith
  rw [hsum0, mul_zero, QuotientAddGroup.mk_zero]

/-- Sum of the four signed exterior angles of `figEightPolygon` vanishes (`ϑ₀ + ϑ₃ = 0` and
`ϑ₁ + ϑ₂ = 0`). -/
theorem sum_exteriorAngle_figEightPolygon :
    ∑ i : Fin 4, exteriorAngle (figEightVerts ((finRotate 4).symm i))
      (figEightVerts i) (figEightVerts (finRotate 4 i)) = 0 := by
  have s0 : (finRotate 4).symm 0 = 3 := by decide
  have s1 : (finRotate 4).symm 1 = 0 := by decide
  have s2 : (finRotate 4).symm 2 = 1 := by decide
  have s3 : (finRotate 4).symm 3 = 2 := by decide
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  have hin (u v : EuclideanSpace ℝ (Fin 3)) :
      ⟪u, v⟫_ℝ = ofLp u 0 * ofLp v 0 + ofLp u 1 * ofLp v 1 + ofLp u 2 * ofLp v 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
  have hdet0 : det3 (figEightVerts 3).1 (figEightVerts 0).1 (figEightVerts 1).1 = -(16 / 27) := by
    rw [det3_def, hin]; simp [cross_apply]; norm_num
  have hdet3 : det3 (figEightVerts 2).1 (figEightVerts 3).1 (figEightVerts 0).1 = 16 / 27 := by
    rw [det3_def, hin]; simp [cross_apply]; norm_num
  have hdet1 : det3 (figEightVerts 0).1 (figEightVerts 1).1 (figEightVerts 2).1 = -(16 / 27) := by
    rw [det3_def, hin]; simp [cross_apply]; norm_num
  have hdet2 : det3 (figEightVerts 1).1 (figEightVerts 2).1 (figEightVerts 3).1 = 16 / 27 := by
    rw [det3_def, hin]; simp [cross_apply]; norm_num
  have hnorm01_23 : ‖toLp 2 (ofLp (figEightVerts 0).1 ⨯₃ ofLp (figEightVerts 1).1)‖ =
      ‖toLp 2 (ofLp (figEightVerts 2).1 ⨯₃ ofLp (figEightVerts 3).1)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [cross_apply, Real.norm_eq_abs, sq_abs]; norm_num
  have hnorm30_12 : ‖toLp 2 (ofLp (figEightVerts 3).1 ⨯₃ ofLp (figEightVerts 0).1)‖ =
      ‖toLp 2 (ofLp (figEightVerts 1).1 ⨯₃ ofLp (figEightVerts 2).1)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [cross_apply, Real.norm_eq_abs, sq_abs]; norm_num
  have hip03 : ⟪unitCross (figEightVerts 3) (figEightVerts 0),
        unitCross (figEightVerts 0) (figEightVerts 1)⟫_ℝ =
      ⟪unitCross (figEightVerts 2) (figEightVerts 3),
        unitCross (figEightVerts 3) (figEightVerts 0)⟫_ℝ := by
    simp_rw [unitCross_def]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hnorm01_23, hin, hin]
    simp [cross_apply]; ring
  have hip12 : ⟪unitCross (figEightVerts 0) (figEightVerts 1),
        unitCross (figEightVerts 1) (figEightVerts 2)⟫_ℝ =
      ⟪unitCross (figEightVerts 1) (figEightVerts 2),
        unitCross (figEightVerts 2) (figEightVerts 3)⟫_ℝ := by
    simp_rw [unitCross_def]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hnorm01_23, hin, hin]
    simp [cross_apply]; ring
  have h03 : exteriorAngle (figEightVerts 3) (figEightVerts 0) (figEightVerts 1) +
      exteriorAngle (figEightVerts 2) (figEightVerts 3) (figEightVerts 0) = 0 := by
    rw [exteriorAngle_def, exteriorAngle_def, hdet0, hdet3,
      Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num), hip03]
    ring
  have h12 : exteriorAngle (figEightVerts 0) (figEightVerts 1) (figEightVerts 2) +
      exteriorAngle (figEightVerts 1) (figEightVerts 2) (figEightVerts 3) = 0 := by
    rw [exteriorAngle_def, exteriorAngle_def, hdet1, hdet2,
      Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num), hip12]
    ring
  rw [Fin.sum_univ_four, s0, s1, s2, s3, r0, r1, r2, r3]
  linarith

/-- **Counterexample to unqualified `\label{eq:GB_formula}`**: on `figEightPolygon`,
`figEightPolygon.signedArea = 0` whereas `2π - ∑ᵢ ϑᵢ = 2π`, which are distinct in
`AddCircle (4 * Real.pi)`. -/
theorem figEightPolygon_ne_gaussBonnet_formula :
    figEightPolygon.signedArea ≠
      ((2 * Real.pi - ∑ i : Fin 4,
          exteriorAngle (figEightVerts ((finRotate 4).symm i))
            (figEightVerts i) (figEightVerts (finRotate 4 i)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rw [signedArea_figEightPolygon, sum_exteriorAngle_figEightPolygon, sub_zero]
  intro heq
  have hz : ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) = 0 := heq.symm
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  rw [zsmul_eq_mul] at hk
  have hk_int : 2 * k = 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne'
      (by linarith : (2 * k : ℝ) * Real.pi = 1 * Real.pi)
  omega

/-- Existence of an initial spinor lift over the initial Darboux frame of `figEightPolygon`. -/
theorem exists_figEight_spinor_lift :
    ∃ q₀ : S³, Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (figEightVerts 0) (figEightVerts (finRotate 4 0))
        (figEight_ne 0) (figEight_ne_neg 0) 0 :=
  exists_darbouxSpinor_lift figEightVerts figEight_ne figEight_ne_neg

/-- **`+1` spinor monodromy on `figEightPolygon`**: for every initial spinor lift `q₀` of the
initial Darboux frame of `figEightPolygon`, four Darboux spinor steps return strictly to `+q₀`. -/
theorem figEight_spinor_monodromy_pos_one {q₀ : S³}
    (hq₀ : Quaternion.sphereToSO3 q₀ =
      geodesicSO3Frame (figEightVerts 0) (figEightVerts (finRotate 4 0))
        (figEight_ne 0) (figEight_ne_neg 0) 0) :
    darbouxSpinorStep figEightVerts figEight_ne figEight_ne_neg q₀ 4 = q₀ := by
  have hhopf : hopfMap q₀ = figEightVerts 0 := by
    rw [← so3Proj_sphereToSO3 q₀, hq₀, so3Proj_geodesicSO3Frame_zero]
  rcases darbouxSpinorStep_len_eq_or_neg figEightVerts figEight_ne figEight_ne_neg
      figEight_nonfolding hq₀ with hpos | hneg
  · exact hpos
  · exfalso
    exact figEightPolygon_ne_gaussBonnet_formula
      (signedArea_eq_two_pi_sub_sum_exteriorAngle_of_neg_monodromy
        figEightVerts figEight_ne figEight_ne_neg hhopf hneg)

end Papers.arxiv_2303_14555
