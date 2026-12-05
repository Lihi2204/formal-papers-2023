module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ConvexRayGeometry
public import Papers.arxiv_2306_05833.PhaseAndPlanck

/-!
# Single-Reflection Ray Unfolding and Boundary/Volume Change of Variables

Ray reflection geometry and unfolded boundary/volume integral identities for Section 4
("Extension to Reflective Conditions (RC)", Proposition 2 `\label{prop3}`, eqs. `\eqref{SEE1}` and
`\eqref{REE1}`, compiled lines 349–408) of Pironneau & Tournier (`arXiv:2306.05833v1`):

1. **Orthogonal hyperplane reflection and broken-ray unfolding**: `mirrorReflect`, `dirReflect`,
   `mirrorBouncePoint`, involution/isometry/measure-preserving properties, collinearity on the
   unfolded segment, broken-ray path length `brokenRayLength_eq_mirrorDist`, incoming-direction
   laws, and optical depth unfolding `brokenOpticalDepth_eq_mirrorOpticalDepth`.
2. **Unfolded domain outer-normal locality and reflection change of variables**:
   `unfoldedDomain`, `ae_domainOuterNormal_unfoldedDomain_eq`, `integral_mirror_volume_smul`,
   and `integral_mirror_bdry_smul`.

## Source correspondence

- `scatteringPHT.tex`, Section 4 (compiled lines 349–408):
  reflection law `\eqref{RTc}` (`mirrorReflect`, `dirReflect`, `mirrorBouncePoint`) and the
  unfolded volume and boundary change-of-variables identities underlying Proposition 2
  `\label{prop3}` (`integral_mirror_volume_smul`, `integral_mirror_bdry_smul`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Orthogonal Hyperplane Reflection and Broken-Ray Unfolding -/

/-- Orthogonal reflection of `x ∈ ℝ³` across the affine hyperplane `{z | ⟪z, n₀.1⟫_ℝ = d}`. -/
def mirrorReflect (n₀ : UnitSphere 3) (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  x - (2 * (⟪x, n₀.1⟫_ℝ - d)) • n₀.1

/-- Unfolding lemma for `mirrorReflect`. -/
theorem mirrorReflect_def (n₀ : UnitSphere 3) (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mirrorReflect n₀ d x = x - (2 * (⟪x, n₀.1⟫_ℝ - d)) • n₀.1 := (rfl)

private lemma inner_unitSphere_self (n₀ : UnitSphere 3) : ⟪n₀.1, n₀.1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n₀.2, one_pow]

/-- Normal component of `mirrorReflect n₀ d x` satisfies
`⟪mirrorReflect n₀ d x, n₀⟫ = 2 d - ⟪x, n₀⟫`. -/
theorem inner_mirrorReflect (n₀ : UnitSphere 3) (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪mirrorReflect n₀ d x, n₀.1⟫_ℝ = 2 * d - ⟪x, n₀.1⟫_ℝ := by
  rw [mirrorReflect_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_unitSphere_self n₀]
  ring

/-- `mirrorReflect n₀ d` is an involution on `ℝ³`. -/
theorem mirrorReflect_involutive (n₀ : UnitSphere 3) (d : ℝ) :
    Function.Involutive (mirrorReflect n₀ d) := by
  intro x
  have h1 := inner_mirrorReflect n₀ d x
  rw [mirrorReflect_def, h1, mirrorReflect_def]
  have hscal : 2 * (2 * d - ⟪x, n₀.1⟫_ℝ - d) = -(2 * (⟪x, n₀.1⟫_ℝ - d)) := by ring
  rw [hscal, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `mirrorReflect n₀ d` fixes precisely the hyperplane `{x | ⟪x, n₀.1⟫_ℝ = d}`. -/
theorem mirrorReflect_eq_self_iff {n₀ : UnitSphere 3} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    mirrorReflect n₀ d x = x ↔ ⟪x, n₀.1⟫_ℝ = d := by
  rw [mirrorReflect_def, sub_eq_self, smul_eq_zero]
  have hn : n₀.1 ≠ 0 := by
    intro h0; have h1 := mem_sphere_zero_iff_norm.mp n₀.2; rw [h0, norm_zero] at h1; norm_num at h1
  simp only [hn, or_false]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Difference of reflected points equals the linear orthogonal reflection of the difference. -/
theorem mirrorReflect_sub (n₀ : UnitSphere 3) (d : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    mirrorReflect n₀ d x - mirrorReflect n₀ d y =
      (Submodule.span ℝ {n₀.1})ᗮ.reflection (x - y) := by
  have hn : ‖n₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₀.2
  rw [mirrorReflect_def, mirrorReflect_def,
    TauCeti.reflection_orthogonal_singleton_apply hn,
    real_inner_comm (x - y) n₀.1, inner_sub_left]
  have hscal : 2 * (⟪x, n₀.1⟫_ℝ - d) - 2 * (⟪y, n₀.1⟫_ℝ - d) =
      2 * (⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) := by ring
  rw [sub_sub_sub_comm, ← sub_smul, hscal]

/-- `mirrorReflect n₀ d` preserves Euclidean norms of differences. -/
theorem norm_mirrorReflect_sub (n₀ : UnitSphere 3) (d : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖mirrorReflect n₀ d x - mirrorReflect n₀ d y‖ = ‖x - y‖ := by
  rw [mirrorReflect_sub, LinearIsometryEquiv.norm_map]

/-- `mirrorReflect n₀ d` preserves Euclidean distance. -/
theorem dist_mirrorReflect (n₀ : UnitSphere 3) (d : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (mirrorReflect n₀ d x) (mirrorReflect n₀ d y) = dist x y := by
  simp only [dist_eq_norm, norm_mirrorReflect_sub]

/-- `mirrorReflect n₀ d` is an isometry of `ℝ³`. -/
theorem isometry_mirrorReflect (n₀ : UnitSphere 3) (d : ℝ) : Isometry (mirrorReflect n₀ d) :=
  Isometry.of_dist_eq (dist_mirrorReflect n₀ d)

/-- `mirrorReflect n₀ d` preserves Lebesgue volume measure on `ℝ³`. -/
theorem measurePreserving_mirrorReflect (n₀ : UnitSphere 3) (d : ℝ) :
    MeasurePreserving (mirrorReflect n₀ d) volume volume := by
  have hfun : mirrorReflect n₀ d =
      fun x ↦ (Submodule.span ℝ {n₀.1})ᗮ.reflection x + (2 * d) • n₀.1 := by
    ext x
    rw [mirrorReflect_def,
      TauCeti.reflection_orthogonal_singleton_apply (mem_sphere_zero_iff_norm.mp n₀.2),
      real_inner_comm x n₀.1]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact (measurePreserving_add_right volume ((2 * d) • n₀.1)).comp
    (Submodule.span ℝ {n₀.1})ᗮ.reflection.measurePreserving

/-- Specular direction reflection `ω ↦ ω - 2 ⟪ω, n₀⟫ n₀` on `S²` (`\eqref{RTc}`). -/
def dirReflect (n₀ : UnitSphere 3) (ω : UnitSphere 3) : UnitSphere 3 :=
  sphereReflectionMap (mem_sphere_zero_iff_norm.mp n₀.2) ω

/-- Coordinate evaluation of `dirReflect`. -/
theorem coe_dirReflect (n₀ ω : UnitSphere 3) :
    (dirReflect n₀ ω).1 = ω.1 - (2 * ⟪ω.1, n₀.1⟫_ℝ) • n₀.1 := by
  rw [dirReflect, coe_sphereReflectionMap_apply, sphereReflection_def, real_inner_comm n₀.1 ω.1]

/-- `dirReflect n₀` is an involution on `S²`. -/
theorem dirReflect_involutive (n₀ : UnitSphere 3) : Function.Involutive (dirReflect n₀) :=
  sphereReflection_involutive (mem_sphere_zero_iff_norm.mp n₀.2)

/-- Reflecting a direction negates its inner product with `n₀`. -/
theorem inner_dirReflect (n₀ ω : UnitSphere 3) :
    ⟪(dirReflect n₀ ω).1, n₀.1⟫_ℝ = -⟪ω.1, n₀.1⟫_ℝ := by
  rw [dirReflect, coe_sphereReflectionMap_apply,
    inner_sphereReflection_self (mem_sphere_zero_iff_norm.mp n₀.2), real_inner_comm n₀.1 ω.1]

/-- `dirReflect n₀` preserves the spherical surface measure `sphereMeasure 3`. -/
theorem measurePreserving_dirReflect (n₀ : UnitSphere 3) :
    MeasurePreserving (dirReflect n₀) (sphereMeasure 3) (sphereMeasure 3) :=
  measurePreserving_sphereReflection (mem_sphere_zero_iff_norm.mp n₀.2)

/-- Reflecting `radialDir x y` equals `radialDir` between the reflected endpoints. -/
theorem dirReflect_radialDir (n₀ : UnitSphere 3) (d : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    dirReflect n₀ (radialDir x y) = radialDir (mirrorReflect n₀ d x) (mirrorReflect n₀ d y) := by
  have hyx' : mirrorReflect n₀ d y ≠ mirrorReflect n₀ d x :=
    fun h ↦ hyx ((mirrorReflect_involutive n₀ d).injective h)
  refine Subtype.ext ?_
  rw [coe_dirReflect, coe_radialDir_of_ne hyx, coe_radialDir_of_ne hyx',
    norm_mirrorReflect_sub, mirrorReflect_sub,
    TauCeti.reflection_orthogonal_singleton_apply (mem_sphere_zero_iff_norm.mp n₀.2),
    real_inner_comm (y - x) n₀.1, inner_smul_left, RCLike.conj_to_real]
  module

/-- Intersection point `x'` of the unfolded segment `[mirrorReflect n₀ d x, y]` with the mirror
hyperplane `{z | ⟪z, n₀.1⟫_ℝ = d}`. -/
def mirrorBouncePoint (n₀ : UnitSphere 3) (d : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let xRefl := mirrorReflect n₀ d x
  let t := (d - ⟪x, n₀.1⟫_ℝ) / (2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ)
  xRefl + t • (y - xRefl)

/-- Unfolding lemma for `mirrorBouncePoint`. -/
theorem mirrorBouncePoint_def (n₀ : UnitSphere 3) (d : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    mirrorBouncePoint n₀ d x y =
      mirrorReflect n₀ d x +
        ((d - ⟪x, n₀.1⟫_ℝ) / (2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ)) •
          (y - mirrorReflect n₀ d x) := by
  dsimp only [mirrorBouncePoint]

/-- When `x` and `y` lie on the negative side of `{z | ⟪z, n₀.1⟫_ℝ = d}`, `mirrorBouncePoint`
lies on the mirror hyperplane. -/
theorem inner_mirrorBouncePoint {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    ⟪mirrorBouncePoint n₀ d x y, n₀.1⟫_ℝ = d := by
  have hden : 2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ ≠ 0 := by linarith
  rw [mirrorBouncePoint_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_sub_left, inner_mirrorReflect]
  field_simp [hden]; ring

/-- `mirrorBouncePoint n₀ d x y` is fixed by `mirrorReflect n₀ d`. -/
theorem mirrorReflect_mirrorBouncePoint {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    mirrorReflect n₀ d (mirrorBouncePoint n₀ d x y) = mirrorBouncePoint n₀ d x y :=
  mirrorReflect_eq_self_iff.mpr (inner_mirrorBouncePoint hx hy)

/-- `mirrorBouncePoint n₀ d x y` lies strictly between `mirrorReflect n₀ d x` and `y`. -/
theorem mirrorBouncePoint_mem_segment {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      mirrorBouncePoint n₀ d x y = mirrorReflect n₀ d x + t • (y - mirrorReflect n₀ d x) := by
  refine ⟨(d - ⟪x, n₀.1⟫_ℝ) / (2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ), ⟨?_, ?_⟩,
    mirrorBouncePoint_def n₀ d x y⟩
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

/-- Uniqueness of the hyperplane intersection on the line through `mirrorReflect n₀ d x` and `y`. -/
theorem eq_mirrorBouncePoint_of_mem_segment_hyperplane {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d)
    {s : ℝ} (hs : ⟪mirrorReflect n₀ d x + s • (y - mirrorReflect n₀ d x), n₀.1⟫_ℝ = d) :
    mirrorReflect n₀ d x + s • (y - mirrorReflect n₀ d x) = mirrorBouncePoint n₀ d x y := by
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    inner_mirrorReflect] at hs
  have hden : 2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ ≠ 0 := by linarith
  have hs_eq : s = (d - ⟪x, n₀.1⟫_ℝ) / (2 * d - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) := by
    rw [eq_div_iff hden]; linarith
  rw [mirrorBouncePoint_def, hs_eq]

/-- Broken-ray path length `‖x - x'‖ + ‖x' - y‖` equals the unfolded distance `‖x̃ - y‖`. -/
theorem brokenRayLength_eq_mirrorDist {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    ‖x - mirrorBouncePoint n₀ d x y‖ + ‖mirrorBouncePoint n₀ d x y - y‖ =
      ‖mirrorReflect n₀ d x - y‖ := by
  obtain ⟨t, ht, hx'⟩ := mirrorBouncePoint_mem_segment hx hy
  set xRefl := mirrorReflect n₀ d x
  have h1 : ‖x - mirrorBouncePoint n₀ d x y‖ = ‖xRefl - mirrorBouncePoint n₀ d x y‖ := by
    rw [← norm_mirrorReflect_sub n₀ d, mirrorReflect_mirrorBouncePoint hx hy]
  rw [h1, hx']
  have hsub1 : xRefl - (xRefl + t • (y - xRefl)) = (-t) • (y - xRefl) := by module
  have hsub2 : (xRefl + t • (y - xRefl)) - y = (-(1 - t)) • (y - xRefl) := by module
  rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr ht.1.le),
    Real.norm_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr ht.2.le)), norm_sub_rev]
  ring

/-- Reflected incoming direction at `x'` from `y` equals the unfolded direction from `y` to `x̃`. -/
theorem radialDir_right_mirrorBouncePoint {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    radialDir y (mirrorBouncePoint n₀ d x y) = radialDir y (mirrorReflect n₀ d x) := by
  obtain ⟨t, ht, hx'⟩ := mirrorBouncePoint_mem_segment hx hy
  set xRefl := mirrorReflect n₀ d x
  have hxRefly : xRefl ≠ y := fun h ↦ by
    have hi := inner_mirrorReflect n₀ d x
    rw [show mirrorReflect n₀ d x = xRefl from rfl, h] at hi; linarith
  have hx'y : mirrorBouncePoint n₀ d x y ≠ y := by
    intro h
    have hsub : (xRefl + t • (y - xRefl)) - y = (t - 1) • (y - xRefl) := by module
    rw [hx', ← sub_eq_zero, hsub, smul_eq_zero] at h
    rcases h with h1 | h0
    · linarith [ht.2]
    · exact hxRefly (sub_eq_zero.mp h0).symm
  refine Subtype.ext ?_
  have hdiff : mirrorBouncePoint n₀ d x y - y = (1 - t) • (xRefl - y) := by rw [hx']; module
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [coe_radialDir_of_ne hx'y, coe_radialDir_of_ne hxRefly, hdiff, norm_smul,
    Real.norm_of_nonneg h1t.le, mul_inv, smul_smul,
    show (1 - t)⁻¹ * ‖xRefl - y‖⁻¹ * (1 - t) = ‖xRefl - y‖⁻¹ by field_simp [h1t.ne']]

/-- Incoming direction at `x` from `x'` equals `dirReflect n₀ (radialDir y (mirrorReflect n₀ d x))`.
-/
theorem radialDir_left_mirrorBouncePoint {n₀ : UnitSphere 3} {d : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d) :
    radialDir (mirrorBouncePoint n₀ d x y) x =
      dirReflect n₀ (radialDir y (mirrorReflect n₀ d x)) := by
  obtain ⟨t, ht, hx'⟩ := mirrorBouncePoint_mem_segment hx hy
  set xRefl := mirrorReflect n₀ d x
  have hxRefly : xRefl ≠ y := fun h ↦ by
    have hi := inner_mirrorReflect n₀ d x
    rw [show mirrorReflect n₀ d x = xRefl from rfl, h] at hi; linarith
  have hx'xRefl : xRefl ≠ mirrorBouncePoint n₀ d x y := by
    intro h; rw [hx', left_eq_add, smul_eq_zero] at h
    rcases h with rfl | h0
    · exact lt_irrefl 0 ht.1
    · exact hxRefly (sub_eq_zero.mp h0).symm
  have hdir1 : radialDir (mirrorBouncePoint n₀ d x y) xRefl = radialDir y xRefl := by
    refine Subtype.ext ?_
    have hdiff : xRefl - mirrorBouncePoint n₀ d x y = t • (xRefl - y) := by rw [hx']; module
    rw [coe_radialDir_of_ne hx'xRefl, coe_radialDir_of_ne hxRefly, hdiff, norm_smul,
      Real.norm_of_nonneg ht.1.le, mul_inv, smul_smul,
      show t⁻¹ * ‖xRefl - y‖⁻¹ * t = ‖xRefl - y‖⁻¹ by field_simp [ht.1.ne']]
  rw [← hdir1, dirReflect_radialDir n₀ d hx'xRefl, mirrorReflect_mirrorBouncePoint hx hy,
    mirrorReflect_involutive n₀ d x]

/-- Mirror-symmetric extinction preserves `segmentOpticalDepth`. -/
theorem segmentOpticalDepth_mirrorReflect {n₀ : UnitSphere 3} {d : ℝ}
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ∀ z, κ (mirrorReflect n₀ d z) = κ z)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    segmentOpticalDepth κ (mirrorReflect n₀ d x) (mirrorReflect n₀ d y) =
      segmentOpticalDepth κ x y := by
  rw [segmentOpticalDepth_def, segmentOpticalDepth_def, norm_mirrorReflect_sub]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hpt : mirrorReflect n₀ d x + (s / ‖y - x‖) • (mirrorReflect n₀ d y - mirrorReflect n₀ d x) =
      mirrorReflect n₀ d (x + (s / ‖y - x‖) • (y - x)) := by
    have hsub := mirrorReflect_sub n₀ d y x
    rw [TauCeti.reflection_orthogonal_singleton_apply (mem_sphere_zero_iff_norm.mp n₀.2),
      real_inner_comm (y - x) n₀.1] at hsub
    rw [hsub, mirrorReflect_def, mirrorReflect_def, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    module
  rw [hpt, hκ]

/-- Broken-ray optical depth equals the unfolded optical depth under mirror-symmetric `κ`. -/
theorem brokenOpticalDepth_eq_mirrorOpticalDepth {n₀ : UnitSphere 3} {d : ℝ}
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ∀ z, κ (mirrorReflect n₀ d z) = κ z)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d) (hy : ⟪y, n₀.1⟫_ℝ < d)
    (hint : IntegrableOn
      (fun s ↦ κ (mirrorReflect n₀ d x + (s / ‖y - mirrorReflect n₀ d x‖) •
        (y - mirrorReflect n₀ d x)))
      (Ioo (0 : ℝ) ‖y - mirrorReflect n₀ d x‖)) :
    segmentOpticalDepth κ x (mirrorBouncePoint n₀ d x y) +
        segmentOpticalDepth κ (mirrorBouncePoint n₀ d x y) y =
      segmentOpticalDepth κ (mirrorReflect n₀ d x) y := by
  obtain ⟨t, ht, hx'⟩ := mirrorBouncePoint_mem_segment hx hy
  have h1 : segmentOpticalDepth κ x (mirrorBouncePoint n₀ d x y) =
      segmentOpticalDepth κ (mirrorReflect n₀ d x) (mirrorBouncePoint n₀ d x y) := by
    rw [← segmentOpticalDepth_mirrorReflect hκ, mirrorReflect_mirrorBouncePoint hx hy]
  rw [h1]
  exact segmentOpticalDepth_collinear_add κ ht.1.le ht.2.le hx' hint

/-! ### 2. Unfolded Reflection Domain and Boundary/Volume Change of Variables -/

/-- Unfolded reflection domain `interior (closure (Ω ∪ mirrorReflect n₀ d₀ '' Ω))`. -/
def unfoldedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n₀ : UnitSphere 3) (d₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  interior (closure (Ω ∪ mirrorReflect n₀ d₀ '' Ω))

/-- Unfolding lemma for `unfoldedDomain`. -/
theorem unfoldedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n₀ : UnitSphere 3) (d₀ : ℝ) :
    unfoldedDomain Ω n₀ d₀ = interior (closure (Ω ∪ mirrorReflect n₀ d₀ '' Ω)) := (rfl)

/-- `backwardEntryPoint Ω x (radialDir y x) = y` for every `y ∈ frontier Ω`. -/
theorem backwardEntryPoint_radialDir_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frontier Ω) : backwardEntryPoint Ω x (radialDir y x) = y := by
  have h := congr_arg Subtype.val
    ((frontierHomeomorphSphere hΩ hΩo hΩb hx).symm_apply_apply ⟨y, hy⟩)
  simpa only [coe_frontierHomeomorphSphere_apply, coe_frontierHomeomorphSphere_symm_apply] using h

/-- Continuity of `ω ↦ backwardEntryPoint Ω x ω` on `S²`. -/
theorem continuous_backwardEntryPoint {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    Continuous (backwardEntryPoint Ω x) := by
  have hc : Continuous fun ω : UnitSphere 3 ↦
      ((frontierHomeomorphSphere hΩ hΩo hΩb hx).symm ω : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp (frontierHomeomorphSphere hΩ hΩo hΩb hx).symm.continuous
  simpa only [coe_frontierHomeomorphSphere_symm_apply] using hc

/-- Joint continuity of `(a, b) ↦ segmentOpticalDepth κ a b` when `κ` is continuous. -/
theorem jointly_continuous_segmentOpticalDepth {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hκ : Continuous κ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      segmentOpticalDepth κ p.1 p.2 := by
  have hform : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      segmentOpticalDepth κ p.1 p.2) =
      fun p ↦ ‖p.2 - p.1‖ * ∫ t in (0 : ℝ)..1, κ (p.1 + t • (p.2 - p.1)) := by
    ext ⟨a, b⟩; rw [segmentOpticalDepth_def]
    set L : ℝ := ‖b - a‖
    rcases eq_or_ne L 0 with h0 | h0
    · simp [h0]
    have hL : 0 < L := lt_of_le_of_ne (norm_nonneg _) h0.symm
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun u ↦ κ (a + (u / L) • (b - a))) (a := 0) (b := 1) h0
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : ∫ t in (0 : ℝ)..1, κ (a + (L * t / L) • (b - a)) =
        ∫ t in (0 : ℝ)..1, κ (a + t • (b - a)) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [mul_div_cancel_left₀ t h0]
    rw [hcongr, eq_inv_mul_iff_mul_eq₀ h0] at hsub
    exact hsub.symm
  rw [hform]
  refine (continuous_snd.sub continuous_fst).norm.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact hκ.comp (continuous_fst.fst.add
    (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst)))

/-- Continuity of `y ↦ segmentOpticalDepth κ x y` when `κ` is continuous. -/
theorem continuous_segmentOpticalDepth_right {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hκ : Continuous κ) (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous (segmentOpticalDepth κ x) :=
  (jointly_continuous_segmentOpticalDepth hκ).comp (continuous_const.prodMk continuous_id)

/-- Boundary-to-sphere change of variables parametrized by `backwardEntryPoint Ω x ω`. -/
theorem integral_sphere_backwardEntryPoint_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {F : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hF : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ F p.1 p.2) :
    ∫ ω : UnitSphere 3, F (backwardEntryPoint Ω x ω) ω ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        F y (radialDir y x) *
          (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) ∂μHE[2] := by
  let g : UnitSphere 3 → ℝ := fun ω ↦ F (backwardEntryPoint Ω x ω) ω
  have hg : Continuous g :=
    hF.comp ((continuous_backwardEntryPoint hΩ hΩo hΩb hx).prodMk continuous_id)
  let negHomeo : UnitSphere 3 ≃ₜ UnitSphere 3 :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).unitSphereIsometryEquiv.toHomeomorph
  let me : UnitSphere 3 ≃ᵐ UnitSphere 3 := negHomeo.toMeasurableEquiv
  have hme : (me : UnitSphere 3 → UnitSphere 3) =
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).unitSphereEquiv :=
    funext fun _ ↦ Subtype.ext (by simp [me, negHomeo])
  have hmp' : MeasurePreserving me (sphereMeasure 3) (sphereMeasure 3) :=
    hme ▸ measurePreserving_unitSphereEquiv _
  have hantip : ∫ ω : UnitSphere 3, g ω ∂sphereMeasure 3 =
      ∫ ω : UnitSphere 3, g (negHomeo ω) ∂sphereMeasure 3 := by
    change ∫ ω : UnitSphere 3, g ω ∂sphereMeasure 3 = ∫ ω : UnitSphere 3, g (me ω) ∂sphereMeasure 3
    rw [hmp'.integral_comp' g]
  have hg_neg : Continuous fun ω : UnitSphere 3 ↦ g (negHomeo ω) := hg.comp negHomeo.continuous
  rw [hantip, integral_sphere_eq_integral_frontier_normalWeight hΩ hΩo hΩb hx hg_neg]
  refine setIntegral_congr_fun measurableSet_frontier fun y hy ↦ ?_
  have hyx : y ≠ x := fun h ↦ by have hf := hy.2; rw [hΩo.interior_eq, h] at hf; exact hf hx
  have hneg : negHomeo (radialDir x y) = radialDir y x :=
    Subtype.ext (by simp [negHomeo, radialDir_neg_eq hyx])
  simp only [g, hneg, backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx hy]

/-- Vector-valued boundary-to-sphere change of variables parametrized by `backwardEntryPoint Ω x ω`.
-/
theorem integral_sphere_backwardEntryPoint_smul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {F : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hF : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ F p.1 p.2)
    (hint2 : IntegrableOn (fun y ↦ (F y (radialDir y x) *
      (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ))) • (radialDir y x).1)
      (frontier Ω) μHE[2]) :
    ∫ ω : UnitSphere 3, F (backwardEntryPoint Ω x ω) ω • ω.1 ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        (F y (radialDir y x) *
          (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ))) •
          (radialDir y x).1 ∂μHE[2] := by
  refine PiLp.ext fun i ↦ ?_
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hint1 : Integrable (fun ω : UnitSphere 3 ↦ F (backwardEntryPoint Ω x ω) ω • ω.1)
      (sphereMeasure 3) :=
    ((hF.comp ((continuous_backwardEntryPoint hΩ hΩo hΩb hx).prodMk continuous_id)).smul
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp1 : (∫ ω : UnitSphere 3, F (backwardEntryPoint Ω x ω) ω • ω.1 ∂sphereMeasure 3).ofLp i =
      ∫ ω : UnitSphere 3, (F (backwardEntryPoint Ω x ω) ω * ω.1.ofLp i) ∂sphereMeasure 3 := by
    have h1 := proj.integral_comp_comm hint1
    simpa [proj] using h1.symm
  have hF' : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
      F p.1 p.2 * p.2.1.ofLp i :=
    hF.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      (continuous_subtype_val.comp continuous_snd))
  have hcomp2 : (∫ y in frontier Ω,
      (F y (radialDir y x) *
        (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ))) •
        (radialDir y x).1 ∂μHE[2]).ofLp i =
      ∫ y in frontier Ω,
        (F y (radialDir y x) * (radialDir y x).1.ofLp i) *
          (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) ∂μHE[2] := by
    have h1 : (∫ y in frontier Ω,
        (F y (radialDir y x) *
          (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ))) •
          (radialDir y x).1 ∂μHE[2]).ofLp i =
        proj (∫ y in frontier Ω,
          (F y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ))) •
            (radialDir y x).1 ∂μHE[2]) := rfl
    rw [h1, ← proj.integral_comp_comm hint2]
    refine setIntegral_congr_fun measurableSet_frontier fun y _ ↦ ?_
    simp only [proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have heq := integral_sphere_backwardEntryPoint_eq hΩ hΩo hΩb hx
    (F := fun y ω ↦ F y ω * ω.1.ofLp i) hF'
  rw [hcomp1, hcomp2, heq]

/-- `unfoldedDomain Ω n₀ d₀` is open. -/
theorem isOpen_unfoldedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n₀ : UnitSphere 3) (d₀ : ℝ) : IsOpen (unfoldedDomain Ω n₀ d₀) :=
  isOpen_interior

/-- `unfoldedDomain Ω n₀ d₀` is bounded whenever `Ω` is bounded. -/
theorem isBounded_unfoldedDomain {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω) (n₀ : UnitSphere 3) (d₀ : ℝ) :
    Bornology.IsBounded (unfoldedDomain Ω n₀ d₀) :=
  ((hΩb.union ((isometry_mirrorReflect n₀ d₀).lipschitzWith.isBounded_image hΩb)).closure).subset
    interior_subset

/-- Every point of open `Ω` belongs to `unfoldedDomain Ω n₀ d₀`. -/
theorem mem_unfoldedDomain_of_mem {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩo : IsOpen Ω) (n₀ : UnitSphere 3) (d₀ : ℝ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Ω) : z ∈ unfoldedDomain Ω n₀ d₀ :=
  interior_maximal (subset_union_left.trans subset_closure) hΩo hz

/-- Every reflected point `mirrorReflect n₀ d₀ z` (`z ∈ Ω`) belongs to `unfoldedDomain Ω n₀ d₀`. -/
theorem mem_unfoldedDomain_mirrorReflect {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩo : IsOpen Ω) (n₀ : UnitSphere 3) (d₀ : ℝ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Ω) :
    mirrorReflect n₀ d₀ z ∈ unfoldedDomain Ω n₀ d₀ := by
  have heq : mirrorReflect n₀ d₀ '' Ω = (mirrorReflect n₀ d₀) ⁻¹' Ω := by
    ext w; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (mirrorReflect_involutive n₀ d₀ u).symm ▸ hu,
      fun hw ↦ ⟨mirrorReflect n₀ d₀ w, hw, mirrorReflect_involutive n₀ d₀ w⟩⟩
  have hopen : IsOpen (mirrorReflect n₀ d₀ '' Ω) := by
    rw [heq]; exact hΩo.preimage (isometry_mirrorReflect n₀ d₀).continuous
  exact interior_maximal (subset_union_right.trans subset_closure) hopen ⟨z, hz, rfl⟩

private lemma unfoldedDomain_inter_halfSpace {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀) :
    unfoldedDomain Ω n₀ d₀ ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} = Ω := by
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ⟨mem_unfoldedDomain_of_mem hΩo n₀ d₀ hz,
    hΩ_lt z hz⟩)
  have hopen : IsOpen (unfoldedDomain Ω n₀ d₀ ∩ {w | ⟪w, n₀.1⟫_ℝ < d₀}) :=
    isOpen_interior.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  have hsub_cl : ball z r ⊆ closure Ω := by
    intro w hw
    have hcl := interior_subset (hr hw).1
    rw [closure_union] at hcl
    rcases hcl with hwΩ | hwRefl
    · exact hwΩ
    · exfalso
      have hsub_half : closure (mirrorReflect n₀ d₀ '' Ω) ⊆ {u | d₀ ≤ ⟪u, n₀.1⟫_ℝ} :=
        closure_minimal (by
          rintro _ ⟨u, hu, rfl⟩
          rw [Set.mem_ofPred_eq, inner_mirrorReflect]; linarith [hΩ_lt u hu])
          (isClosed_le continuous_const (continuous_id.inner continuous_const))
      have hwlt : ⟪w, n₀.1⟫_ℝ < d₀ := (hr hw).2
      have hwge : d₀ ≤ ⟪w, n₀.1⟫_ℝ := hsub_half hwRefl
      linarith
  let t : ℝ := min (1 / 2) (r / (2 * (‖z - x‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr0 (by linarith [norm_nonneg (z - x)]))
  let w : EuclideanSpace ℝ (Fin 3) := z + t • (z - x)
  have hw_ball : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖z - x‖ ≤ (r / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg (z - x)])]
          nlinarith [norm_nonneg (z - x)]
  have hz_eq : z = (1 / (1 + t)) • w + (t / (1 + t)) • x := by
    have h1a : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp [(by linarith : 1 + t ≠ 0)]
    have h2a : 1 / (1 + t) * t - t / (1 + t) = 0 := by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring
    have h1 : (1 / (1 + t) + t / (1 + t)) • z + (1 / (1 + t) * t - t / (1 + t)) • x = z := by
      rw [h1a, h2a, one_smul, zero_smul, add_zero]
    rw [← h1]; dsimp only [w]; module
  rw [hz_eq, ← hΩo.interior_eq]
  exact hΩ.combo_closure_interior_mem_interior (hsub_cl hw_ball) (by rwa [hΩo.interior_eq])
    (div_nonneg zero_le_one (by linarith)) (div_pos ht0 (by linarith))
    (by field_simp [(by linarith : 1 + t ≠ 0)])

private lemma frontier_unfoldedDomain_inter_halfSpace {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀) :
    frontier (unfoldedDomain Ω n₀ d₀) ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} =
      frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} := by
  ext z; simp only [mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_left fun hz ↦ ?_
  have hU : IsOpen {w : EuclideanSpace ℝ (Fin 3) | ⟪w, n₀.1⟫_ℝ < d₀} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hev : unfoldedDomain Ω n₀ d₀ =ᶠ[𝓝 z] Ω := by
    filter_upwards [hU.mem_nhds hz] with w hw
    refine ⟨fun h ↦ ?_, fun h ↦ mem_unfoldedDomain_of_mem hΩo n₀ d₀ h⟩
    rw [← unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt]
    exact ⟨h, hw⟩
  have hcl : z ∈ closure (unfoldedDomain Ω n₀ d₀) ↔ z ∈ closure Ω := by
    simp only [mem_closure_iff_nhds]
    refine ⟨fun h U hU' ↦ ?_, fun h U hU' ↦ ?_⟩
    · have hmem : U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω} ∈ 𝓝 z := by
        filter_upwards [hU', hev] with y hyU hyEq using ⟨hyU, hyEq⟩
      obtain ⟨w, hwU, hwW⟩ := h (U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω}) hmem
      exact ⟨w, hwU.1, hwU.2.mp hwW⟩
    · have hmem : U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω} ∈ 𝓝 z := by
        filter_upwards [hU', hev] with y hyU hyEq using ⟨hyU, hyEq⟩
      obtain ⟨w, hwU, hwΩ⟩ := h (U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω}) hmem
      exact ⟨w, hwU.1, hwU.2.mpr hwΩ⟩
  have hint : z ∈ interior (unfoldedDomain Ω n₀ d₀) ↔ z ∈ interior Ω := by
    simp only [mem_interior_iff_mem_nhds]
    exact ⟨fun h ↦ by filter_upwards [h, hev] with y hy1 hy2 using hy2.mp hy1,
      fun h ↦ by filter_upwards [h, hev] with y hy1 hy2 using hy2.mpr hy1⟩
  simp only [frontier, Set.mem_sdiff, hcl, hint]

/-- Exit time from `Ω` along the open ray `(0, s) ↦ x' - t • ω` starting from a boundary
point `x' ∈ frontier Ω`. -/
def boundaryExitTime (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x' : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • ω.1 ∈ Ω}

/-- Unfolding lemma for `boundaryExitTime`. -/
theorem boundaryExitTime_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x' : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    boundaryExitTime Ω x' ω =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • ω.1 ∈ Ω} := (rfl)

/-- Boundary exit point `x' - boundaryExitTime Ω x' ω • ω` of a reflected ray from `x'`. -/
def boundaryEntryPoint (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x' : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : EuclideanSpace ℝ (Fin 3) :=
  x' - boundaryExitTime Ω x' ω • ω.1

/-- Unfolding lemma for `boundaryEntryPoint`. -/
theorem boundaryEntryPoint_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x' : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    boundaryEntryPoint Ω x' ω = x' - boundaryExitTime Ω x' ω • ω.1 := (rfl)

/-- For bounded `Ω`, `{s ≥ 0 | ∀ t ∈ (0, s), x' - t ω ∈ Ω}` is bounded above. -/
theorem boundaryExitTime_bddAbove {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω) (x' : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    BddAbove {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • ω.1 ∈ Ω} := by
  obtain ⟨R, hR0, hR⟩ := hΩb.subset_ball_lt 0 x'
  refine ⟨R + 1, fun s hs ↦ by_contra fun hlt ↦ ?_⟩
  have hmem := hR (hs.2 (R + 1) ⟨by linarith, not_le.mp hlt⟩)
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    mem_sphere_zero_iff_norm.mp ω.2, mul_one, Real.norm_of_nonneg (by linarith)] at hmem
  linarith

/-- Points along `(0, boundaryExitTime Ω x' ω)` lie in `Ω`. -/
theorem sub_smul_mem_of_mem_Ioo_boundaryExitTime {x' : EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ω : UnitSphere 3} {t : ℝ}
    (ht0 : 0 < t) (ht : t < boundaryExitTime Ω x' ω) : x' - t • ω.1 ∈ Ω := by
  have hne : {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • ω.1 ∈ Ω}.Nonempty :=
    ⟨0, le_rfl, fun _ h ↦ absurd h.2 (not_lt.mpr h.1.le)⟩
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht
  exact hs.2 t ⟨ht0, hts⟩

private lemma boundaryEntryPoint_notMem_of_pos {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x' : EuclideanSpace ℝ (Fin 3)} {ω' : UnitSphere 3}
    (hs₂ : 0 < boundaryExitTime Ω x' ω') : boundaryEntryPoint Ω x' ω' ∉ Ω := by
  intro hmem
  set s₂ := boundaryExitTime Ω x' ω'
  have hz₀ : x' - (s₂ / 2) • ω'.1 ∈ Ω :=
    sub_smul_mem_of_mem_Ioo_boundaryExitTime (half_pos hs₂) (half_lt_self hs₂)
  obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hmem)
  have hmem' : x' - (s₂ + ε / 2) • ω'.1 ∈ Ω := hε (by
    rw [mem_ball, dist_eq_norm, boundaryEntryPoint_def,
      show x' - (s₂ + ε / 2) • ω'.1 - (x' - s₂ • ω'.1) = -((ε / 2) • ω'.1) by rw [add_smul]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hε0).le,
      mem_sphere_zero_iff_norm.mp ω'.2, mul_one]
    exact half_lt_self hε0)
  have hS : s₂ + ε / 2 ∈ {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • ω'.1 ∈ Ω} := by
    refine ⟨by linarith, fun u hu ↦ ?_⟩
    rcases le_or_gt u (s₂ / 2) with hle | hgt
    · exact sub_smul_mem_of_mem_Ioo_boundaryExitTime hu.1 (hle.trans_lt (half_lt_self hs₂))
    · have hden : 0 < (s₂ + ε) / 2 := by linarith
      set α : ℝ := (u - s₂ / 2) / ((s₂ + ε) / 2)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
      have hα1 : 0 < 1 - α := sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hu.2]))
      have hcoef : (1 - α) + α = 1 ∧ (1 - α) * (s₂ / 2) + α * (s₂ + ε / 2) = u := by
        dsimp only [α]; constructor <;> (field_simp [hden.ne']; ring)
      have heq : x' - u • ω'.1 = (1 - α) • (x' - (s₂ / 2) • ω'.1) +
          α • (x' - (s₂ + ε / 2) • ω'.1) := by
        calc x' - u • ω'.1
            = ((1 - α) + α) • x' - ((1 - α) * (s₂ / 2) + α * (s₂ + ε / 2)) • ω'.1 := by
                rw [hcoef.1, hcoef.2, one_smul]
          _ = (1 - α) • (x' - (s₂ / 2) • ω'.1) + α • (x' - (s₂ + ε / 2) • ω'.1) := by module
      rw [heq]
      exact hΩ hz₀ hmem' hα1.le hα0 (by ring)
  have hle := le_csSup (boundaryExitTime_bddAbove hΩb x' ω') hS
  change s₂ + ε / 2 ≤ s₂ at hle
  linarith

/-- Geometric ray-unfolding lemma for a reflected ray hitting `Γ₀ ⊆ frontier Ω ∩ {⟪·, n₀⟫ = d₀}`.
-/
theorem mirror_ray_unfolding {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    {ω : UnitSphere 3} (hω : backwardEntryPoint Ω x ω ∈ Γ₀)
    (h_refl : 0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)) :
    let x' := backwardEntryPoint Ω x ω
    let ω' := dirReflect n₀ ω
    let s₁ := backwardExitTime Ω x ω
    let s₂ := boundaryExitTime Ω x' ω'
    let xRefl := mirrorReflect n₀ d₀ x
    backwardExitTime (unfoldedDomain Ω n₀ d₀) xRefl ω' = s₁ + s₂ ∧
      (∀ s ∈ Ioo (0 : ℝ) s₁, xRefl - s • ω'.1 ∉ Ω) ∧
      (∀ u ∈ Ioo (0 : ℝ) s₂,
        xRefl - (s₁ + u) • ω'.1 = x' - u • ω'.1 ∧
        x' - u • ω'.1 ∈ Ω ∧
        mirrorBouncePoint n₀ d₀ x (x' - u • ω'.1) = x') := by
  intro x' ω' s₁ s₂ xRefl
  have hs₁ : 0 < s₁ := backwardExitTime_pos hΩo hΩb hx ω
  have hx'_mem : x' = x - s₁ • ω.1 := backwardEntryPoint_def Ω x ω
  have hx'_hd : ⟪x', n₀.1⟫_ℝ = d₀ := (hΓ₀_sub hω).2
  have hω_in : ⟪x, n₀.1⟫_ℝ - d₀ = s₁ * ⟪ω.1, n₀.1⟫_ℝ := by
    have h1 : ⟪x - s₁ • ω.1, n₀.1⟫_ℝ = d₀ := hx'_mem ▸ hx'_hd
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1; linarith
  have hxRefl_s₁ : xRefl - s₁ • ω'.1 = x' := by
    dsimp only [xRefl, ω']; rw [mirrorReflect_def, coe_dirReflect, hω_in, hx'_mem]; module
  have hω'_pos : 0 < ⟪ω'.1, n₀.1⟫_ℝ := by
    dsimp only [ω']; rw [inner_dirReflect]
    have hxlt : ⟪x, n₀.1⟫_ℝ < d₀ := hΩ_lt x hx; nlinarith
  have h_not_Ω : ∀ s ∈ Ioo (0 : ℝ) s₁, xRefl - s • ω'.1 ∉ Ω := by
    intro s hs hzΩ
    have hle : d₀ ≤ ⟪xRefl - s • ω'.1, n₀.1⟫_ℝ := by
      have heq : xRefl - s • ω'.1 = x' + (s₁ - s) • ω'.1 := by rw [← hxRefl_s₁]; module
      rw [heq, inner_add_left, inner_smul_left, RCLike.conj_to_real, hx'_hd]; nlinarith [hs.2]
    exact not_lt_of_ge hle (hΩ_lt _ hzΩ)
  have h_shift : ∀ u : ℝ, xRefl - (s₁ + u) • ω'.1 = x' - u • ω'.1 := fun u ↦ by
    rw [add_smul, ← sub_sub, hxRefl_s₁]
  have hy_def : boundaryEntryPoint Ω x' ω' = x' - s₂ • ω'.1 := boundaryEntryPoint_def Ω x' ω'
  have hy_lt : ⟪boundaryEntryPoint Ω x' ω', n₀.1⟫_ℝ < d₀ := by
    rw [hy_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hx'_hd]; nlinarith
  have hW_o : IsOpen (unfoldedDomain Ω n₀ d₀) := isOpen_unfoldedDomain Ω n₀ d₀
  have hW_b : Bornology.IsBounded (unfoldedDomain Ω n₀ d₀) := isBounded_unfoldedDomain hΩb n₀ d₀
  have hxRefl_W : xRefl ∈ unfoldedDomain Ω n₀ d₀ := mem_unfoldedDomain_mirrorReflect hΩo n₀ d₀ hx
  have hy_frontW : boundaryEntryPoint Ω x' ω' ∈ frontier (unfoldedDomain Ω n₀ d₀) := by
    have hy_fΩ : boundaryEntryPoint Ω x' ω' ∈ frontier Ω := by
      refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun m : ℕ ↦
          x' - ((1 - 1 / ((m : ℝ) + 2)) * s₂) • ω'.1, fun m ↦ ?_, ?_⟩, ?_⟩
      · have hn0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        exact sub_smul_mem_of_mem_Ioo_boundaryExitTime (mul_pos hn0 h_refl)
          (by nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])
      · have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2
            tendsto_natCast_atTop_atTop))
        have hlim : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) * s₂) atTop (𝓝 s₂) := by
          simpa [one_div] using hsub.mul_const s₂
        rw [hy_def]
        exact tendsto_const_nhds.sub (hlim.smul_const ω'.1)
      · rw [hΩo.interior_eq]
        exact boundaryEntryPoint_notMem_of_pos hΩ hΩo hΩb h_refl
    have hmem_int : boundaryEntryPoint Ω x' ω' ∈
        frontier (unfoldedDomain Ω n₀ d₀) ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} := by
      rw [frontier_unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt]; exact ⟨hy_fΩ, hy_lt⟩
    exact hmem_int.1
  have hT_W : backwardExitTime (unfoldedDomain Ω n₀ d₀) xRefl ω' = s₁ + s₂ := by
    have hy_eq_W : xRefl - (s₁ + s₂) • ω'.1 = boundaryEntryPoint Ω x' ω' := by rw [h_shift, hy_def]
    have hdir_W : radialDir (boundaryEntryPoint Ω x' ω') xRefl = ω' := by
      refine Subtype.ext ?_
      have hdiff : xRefl - boundaryEntryPoint Ω x' ω' = (s₁ + s₂) • ω'.1 := by
        rw [← hy_eq_W, sub_sub_cancel]
      have hpos : 0 < s₁ + s₂ := add_pos hs₁ h_refl
      rw [coe_radialDir_of_ne (fun h ↦ by
          have hf := hy_frontW.2; rw [hW_o.interior_eq, ← h] at hf; exact hf hxRefl_W),
        hdiff, norm_smul, Real.norm_of_nonneg hpos.le, mem_sphere_zero_iff_norm.mp ω'.2, mul_one,
        smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    have hbp := congr_arg Subtype.val
      ((frontierHomeomorphSphere hW hW_o hW_b hxRefl_W).symm_apply_apply ⟨_, hy_frontW⟩)
    simp only [coe_frontierHomeomorphSphere_apply, coe_frontierHomeomorphSphere_symm_apply,
      hdir_W] at hbp
    have hnorm := norm_sub_backwardEntryPoint hW_o hW_b hxRefl_W ω'
    rw [hbp, ← hy_eq_W, sub_sub_cancel, norm_smul, mem_sphere_zero_iff_norm.mp ω'.2, mul_one,
      Real.norm_of_nonneg (add_pos hs₁ h_refl).le] at hnorm
    exact hnorm.symm
  refine ⟨hT_W, h_not_Ω, fun u hu ↦ ?_⟩
  have huΩ : x' - u • ω'.1 ∈ Ω := sub_smul_mem_of_mem_Ioo_boundaryExitTime hu.1 hu.2
  refine ⟨h_shift u, huΩ, ?_⟩
  have ht_pos : 0 < s₁ + u := add_pos hs₁ hu.1
  have heq_seg : xRefl + (s₁ / (s₁ + u)) • ((x' - u • ω'.1) - xRefl) = x' := by
    rw [← h_shift u]
    have h1 : (xRefl - (s₁ + u) • ω'.1) - xRefl = (-(s₁ + u)) • ω'.1 := by
      rw [sub_sub_cancel_left, neg_smul]
    rw [h1, smul_smul, show (s₁ / (s₁ + u)) * (-(s₁ + u)) = -s₁ by field_simp [ht_pos.ne'],
      neg_smul, ← sub_eq_add_neg, hxRefl_s₁]
  have hinner_seg : ⟪xRefl + (s₁ / (s₁ + u)) • ((x' - u • ω'.1) - xRefl), n₀.1⟫_ℝ = d₀ := by
    rw [heq_seg]; exact hx'_hd
  rw [← eq_mirrorBouncePoint_of_mem_segment_hyperplane (hΩ_lt x hx) (hΩ_lt _ huΩ) hinner_seg,
    heq_seg]

private lemma not_mem_mirror_of_not_reflDir {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    {ω' : UnitSphere 3} (hω' : backwardEntryPoint Ω x (dirReflect n₀ ω') ∉ Γ₀)
    {s : ℝ} (hs : 0 < s) (hzΩ : mirrorReflect n₀ d₀ x - s • ω'.1 ∈ Ω) :
    mirrorBouncePoint n₀ d₀ x (mirrorReflect n₀ d₀ x - s • ω'.1) ∉ Γ₀ := by
  intro hb
  set z := mirrorReflect n₀ d₀ x - s • ω'.1
  obtain ⟨t, ht, hseg⟩ := mirrorBouncePoint_mem_segment (hΩ_lt x hx) (hΩ_lt z hzΩ)
  have h1 : z - mirrorReflect n₀ d₀ x = (-s) • ω'.1 := by rw [sub_sub_cancel_left, neg_smul]
  have hxb : mirrorBouncePoint n₀ d₀ x z = mirrorReflect n₀ d₀ x - (t * s) • ω'.1 := by
    rw [hseg, h1, smul_smul]; ring_nf; module
  have hrefl_pt : mirrorBouncePoint n₀ d₀ x z = x - (t * s) • (dirReflect n₀ ω').1 := by
    have h2 := congr_arg (mirrorReflect n₀ d₀) hxb
    rw [mirrorReflect_mirrorBouncePoint (hΩ_lt x hx) (hΩ_lt z hzΩ)] at h2
    have h3 : mirrorReflect n₀ d₀ (mirrorReflect n₀ d₀ x - (t * s) • ω'.1) =
        x - (t * s) • (dirReflect n₀ ω').1 := by
      rw [mirrorReflect_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        inner_mirrorReflect, mirrorReflect_def, coe_dirReflect]; module
    rw [h2, h3]
  have hdir : radialDir (mirrorBouncePoint n₀ d₀ x z) x = dirReflect n₀ ω' := by
    refine Subtype.ext ?_
    have hts : 0 < t * s := mul_pos ht.1 hs
    have hne : mirrorBouncePoint n₀ d₀ x z ≠ x := fun h ↦ by
      have hf := (hΓ₀_sub hb).1.2; rw [hΩo.interior_eq, h] at hf; exact hf hx
    have hdiff : x - mirrorBouncePoint n₀ d₀ x z = (t * s) • (dirReflect n₀ ω').1 := by
      rw [hrefl_pt, sub_sub_cancel]
    have hnorm : ‖x - mirrorBouncePoint n₀ d₀ x z‖ = t * s := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hts.le,
        mem_sphere_zero_iff_norm.mp (dirReflect n₀ ω').2, mul_one]
    rw [coe_radialDir_of_ne hne.symm, hnorm, hdiff, smul_smul, inv_mul_cancel₀ hts.ne', one_smul]
  have hbp := backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx (hΓ₀_sub hb).1
  rw [hdir] at hbp; exact hω' (hbp.symm ▸ hb)

/-- Unfolded volume change-of-variables identity for a single planar mirror patch `Γ₀`. -/
theorem integral_mirror_volume_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    (hΓ₀_meas : MeasurableSet Γ₀) (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (φ : UnitSphere 3 → F)
    (h_refl : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ₀ →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
    (hint_vol : IntegrableOn (fun y ↦ (Γ₀).indicator (fun x' ↦
      (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x')) • φ (radialDir x' x))
      (mirrorBouncePoint n₀ d₀ x y)) (unfoldedDomain Ω n₀ d₀))
    (hint_ray : ∀ ω' : UnitSphere 3,
      IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) • Ω.indicator (fun y ↦
        (Γ₀).indicator (fun x' ↦
          (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x')) • φ (radialDir x' x))
          (mirrorBouncePoint n₀ d₀ x y)) (mirrorReflect n₀ d₀ x - s • ω'.1))
        volume 0 (backwardExitTime (unfoldedDomain Ω n₀ d₀) (mirrorReflect n₀ d₀ x) ω')) :
    ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ Γ₀},
      (R (backwardEntryPoint Ω x ω) ω *
        ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)),
          Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
            segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
              (backwardEntryPoint Ω x ω - u • (dirReflect n₀ ω).1))) *
          S (backwardEntryPoint Ω x ω - u • (dirReflect n₀ ω).1) (dirReflect n₀ ω)) • φ ω
      ∂sphereMeasure 3 =
    ∫ y in Ω,
      (Γ₀).indicator (fun x' ↦
        (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
          (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
          R x' (radialDir x' x) * S y (radialDir y x')) • φ (radialDir x' x))
        (mirrorBouncePoint n₀ d₀ x y) := by
  let xRefl := mirrorReflect n₀ d₀ x
  let D₀ : Set (UnitSphere 3) := {ω | backwardEntryPoint Ω x ω ∈ Γ₀}
  have hD₀ : MeasurableSet D₀ :=
    (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable hΓ₀_meas
  let g_vol : EuclideanSpace ℝ (Fin 3) → F := fun y ↦
    (Γ₀).indicator (fun x' ↦
      (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x')) • φ (radialDir x' x))
      (mirrorBouncePoint n₀ d₀ x y)
  have h_eq_Ω : ∫ y in Ω, g_vol y = ∫ y in unfoldedDomain Ω n₀ d₀, Ω.indicator g_vol y := by
    rw [← integral_indicator hΩo.measurableSet,
      ← integral_indicator (isOpen_unfoldedDomain Ω n₀ d₀).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · simp [hy, mem_unfoldedDomain_of_mem hΩo n₀ d₀ hy]
    · rw [indicator_of_notMem hy]; unfold Set.indicator; split_ifs <;> rfl
  rw [h_eq_Ω, integral_convex_eq_integral_sphere_Ioo hW (isOpen_unfoldedDomain Ω n₀ d₀)
    (isBounded_unfoldedDomain hΩb n₀ d₀) (mem_unfoldedDomain_mirrorReflect hΩo n₀ d₀ hx)
    (hint_vol.indicator hΩo.measurableSet)]
  let me : UnitSphere 3 ≃ᵐ UnitSphere 3 :=
    { toEquiv := (dirReflect_involutive n₀).toPerm
      measurable_toFun := (measurePreserving_dirReflect n₀).measurable
      measurable_invFun := (measurePreserving_dirReflect n₀).measurable }
  change ∫ ω in D₀, _ ∂sphereMeasure 3 = _
  rw [← integral_indicator hD₀, ← (measurePreserving_dirReflect n₀).integral_comp' (f := me)]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  dsimp only; have hme : me ω' = dirReflect n₀ ω' := rfl; rw [hme]
  set ω := dirReflect n₀ ω'
  by_cases hω : ω ∈ D₀
  · rw [indicator_of_mem hω]
    obtain ⟨hT_W, h_not_Ω, h_in_Ω⟩ :=
      mirror_ray_unfolding hΩ hΩo hΩb hΓ₀_sub hx hΩ_lt hW hω (h_refl ω hω)
    have hω'_eq : dirReflect n₀ ω = ω' := dirReflect_involutive n₀ ω'; rw [hω'_eq] at hT_W h_in_Ω
    set x' := backwardEntryPoint Ω x ω; set s₁ := backwardExitTime Ω x ω
    set s₂ := boundaryExitTime Ω x' ω'
    have hs₁ : 0 < s₁ := backwardExitTime_pos hΩo hΩb hx ω
    have hs₂ : 0 < s₂ := by dsimp only [s₂, x']; rw [← hω'_eq]; exact h_refl ω hω
    have hII := hint_ray ω'; rw [hT_W] at hII
    have hRHS_eq : ∫ s in Ioo (0 : ℝ) (s₁ + s₂),
        (s ^ (2 : ℕ)) • Ω.indicator g_vol (xRefl - s • ω'.1) =
        ∫ s in (0 : ℝ)..(s₁ + s₂), (s ^ (2 : ℕ)) • Ω.indicator g_vol (xRefl - s • ω'.1) := by
      rw [intervalIntegral.integral_of_le (add_pos hs₁ hs₂).le, integral_Ioc_eq_integral_Ioo]
    rw [hT_W, hRHS_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hII.mono_set (by rw [uIcc_of_le hs₁.le, uIcc_of_le (add_pos hs₁ hs₂).le]
                        exact Icc_subset_Icc_right (by linarith)))
      (hII.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (add_pos hs₁ hs₂).le]
                        exact Icc_subset_Icc_left hs₁.le))]
    have hzero1 : ∫ s in (0 : ℝ)..s₁,
        (s ^ (2 : ℕ)) • Ω.indicator g_vol (xRefl - s • ω'.1) = 0 := by
      rw [intervalIntegral.integral_of_le hs₁.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : xRefl - s • ω'.1 ∉ Ω := by
        dsimp only [xRefl]; rw [← hω'_eq]; exact h_not_Ω s hs
      rw [Ω.indicator_of_notMem hnot, smul_zero]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ (s ^ (2 : ℕ)) • Ω.indicator g_vol (xRefl - s • ω'.1))
      (a := 0) (b := s₂) s₁
    rw [add_zero] at hshift
    rw [hzero1, zero_add, ← hshift, intervalIntegral.integral_of_le hs₂.le,
      integral_Ioc_eq_integral_Ioo, mul_smul, ← integral_smul_const, ← integral_smul, hω'_eq]
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) s₂)) fun u hu ↦ ?_
    obtain ⟨hpt, huΩ, hbp⟩ := h_in_Ω u hu
    have hdir1 : radialDir x' x = ω := radialDir_backwardEntryPoint_eq hΩ hΩo hΩb hx ω
    have hdir2 : radialDir (x' - u • ω'.1) x' = ω' := Subtype.ext (by
      have hne : x' - u • ω'.1 ≠ x' := fun h ↦ by
        rw [sub_eq_self, smul_eq_zero] at h
        rcases h with rfl | h0
        · exact lt_irrefl 0 hu.1
        · have hn := mem_sphere_zero_iff_norm.mp ω'.2; rw [h0, norm_zero] at hn; norm_num at hn
      rw [coe_radialDir_of_ne hne.symm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hu.1.le,
        mem_sphere_zero_iff_norm.mp ω'.2, mul_one, smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul])
    have hlen : ‖x - x'‖ + ‖x' - (x' - u • ω'.1)‖ = s₁ + u := by
      rw [norm_sub_backwardEntryPoint hΩo hΩb hx ω, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg hu.1.le, mem_sphere_zero_iff_norm.mp ω'.2, mul_one]
    rw [hpt, Ω.indicator_of_mem huΩ]; dsimp only [g_vol]
    rw [hbp, Γ₀.indicator_of_mem hω, hlen, hdir1, hdir2, smul_smul, smul_smul]; congr 1
    have hsq : (s₁ + u) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (add_pos hs₁ hu.1).ne'
    field_simp [hsq, (add_pos hs₁ hu.1).ne']; ring
  · rw [indicator_of_notMem hω]; symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    by_cases hzΩ : mirrorReflect n₀ d₀ x - s • ω'.1 ∈ Ω
    · have hnb := not_mem_mirror_of_not_reflDir hΩ hΩo hΩb hΓ₀_sub hx hΩ_lt hω hs.1 hzΩ
      rw [Ω.indicator_of_mem hzΩ, indicator_of_notMem hnb, smul_zero]
    · rw [Ω.indicator_of_notMem hzΩ, smul_zero]

end Papers.arxiv_2306_05833
