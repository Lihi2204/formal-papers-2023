module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Papers.arxiv_2309_08055.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Topology.Continuum

/-!
# The `1/3`-von Koch Curve, Self-Similar Sub-Pieces, and Geometric Separation

Constructs the planar `1/3`-von Koch curve `vonKochSnowflake` inside `EuclideanSpace ℝ (Fin 2)`,
establishes its topological, metric, self-similar, and `log_4(3)`-bi-Hölder parametrization
properties, and proves multi-scale geometric separation of sub-snowflakes.

## Main declarations
- `Papers.arxiv_2309_08055.vonKochMap`, `Papers.arxiv_2309_08055.vonKochTriangle`,
  `Papers.arxiv_2309_08055.vonKochApprox`, `Papers.arxiv_2309_08055.vonKochSnowflake`:
  contracting `1/3`-similarities, enclosing triangle, nested approximations, and `S = ⋂ k, A_k`.
- `Papers.arxiv_2309_08055.vonKochWordMap`, `Papers.arxiv_2309_08055.vonKochPiece`,
  `Papers.arxiv_2309_08055.vonKochGroup`, `Papers.arxiv_2309_08055.vonKochSubpiece`:
  word-indexed similarities, sub-snowflakes, and level-`(k - 2)` groups with `4` sub-pieces.
- `Papers.arxiv_2309_08055.dist_vonKochSubpiece_one_vonKochGroup_ge`,
  `Papers.arxiv_2309_08055.vonKochSubpiece_inter_vonKochGroup_eq_empty`: Euclidean separation
  and disjointness of `r`-ball hit sets between `A_{j, 2}` and `Ã_m` for `j ≠ m`.
- `Papers.arxiv_2309_08055.vonKochCurve`, `Papers.arxiv_2309_08055.image_vonKochCurve_Icc`,
  `Papers.arxiv_2309_08055.isBiHolderCurveWith_vonKochCurve`: canonical continuous
  parametrization of `vonKochSnowflake` on `[0, 1]` and its `log_4(3)`-bi-Hölder regularity.

## Source correspondence
Formalizes results from `arXiv:2309.08055` (`AsymptoticsPaper.tex`):
- Section 3 (`\label{sec: MDP Holder}`, line 504): `vonKochCurve`, `image_vonKochCurve_Icc`,
  `isBiHolderCurveWith_sixteen_vonKochCurve`, `isBiHolderCurveWith_vonKochCurve`.
- Section 3.2 (`\label{sec: neighborhoodsOfVonKoch}`, line 593, lines
  619–632): `coords_mem_Icc_of_mem_vonKochSnowflake`, `diam_vonKochSnowflake`, `vonKochGroup`,
  `vonKochSubpiece`, `dist_vonKochSubpiece_one_vonKochGroup_ge`,
  `vonKochSubpiece_inter_vonKochGroup_eq_empty`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2309_08055
open Set Metric Filter Topology EuclideanGeometry
open scoped NNReal RealInnerProductSpace

/-! ### Planar coordinates and the four `1/3`-similarity contractions -/

/-- Convenience constructor for a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
/-- Definitional unfolding of `planarPt`. -/
theorem planarPt_def (x y : ℝ) : planarPt x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem planarPt_zero_coord (x y : ℝ) : planarPt x y 0 = x := by rfl
@[simp, grind =] theorem planarPt_one_coord (x y : ℝ) : planarPt x y 1 = y := by rfl
@[simp] theorem planarPt_zero_zero : planarPt 0 0 = 0 := by ext i; fin_cases i <;> rfl
/-- Exact Euclidean distance formula on `planarPt`. -/
theorem dist_planarPt_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, show planarPt x₁ y₁ - planarPt x₂ y₂ = WithLp.toLp 2 ![x₁ - x₂, y₁ - y₂] by
    ext i; fin_cases i <;> rfl, Metric.norm_toLp_pair_two]

/-- The apex `(1 / 2, √3 / 6)` of the standard enclosing triangle of the von Koch curve. -/
noncomputable def vonKochApex : EuclideanSpace ℝ (Fin 2) := planarPt (1 / 2) (Real.sqrt 3 / 6)
/-- The right endpoint `(1, 0)` of the standard von Koch curve. -/
def vonKochRight : EuclideanSpace ℝ (Fin 2) := planarPt 1 0
@[simp] theorem vonKochApex_zero : vonKochApex 0 = 1 / 2 := by rfl
@[simp] theorem vonKochApex_one : vonKochApex 1 = Real.sqrt 3 / 6 := by rfl
@[simp] theorem vonKochRight_zero : vonKochRight 0 = 1 := by rfl
@[simp] theorem vonKochRight_one : vonKochRight 1 = 0 := by rfl

/-- Rotation angles `0, π / 3, -π / 3, 0` of the four von Koch similarity contractions. -/
noncomputable def vonKochAngle : Fin 4 → ℝ
  | 0 => 0 | 1 => Real.pi / 3 | 2 => -(Real.pi / 3) | 3 => 0
/-- Translation vectors of the four von Koch similarity contractions. -/
noncomputable def vonKochShift : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0 | 1 => planarPt (1 / 3) 0 | 2 => vonKochApex | 3 => planarPt (2 / 3) 0
/-- The four contracting similarities `vonKochMap i : ℝ² → ℝ²` of ratio `1 / 3` generating the
`1/3`-von Koch curve. -/
noncomputable def vonKochMap (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • planarRot (vonKochAngle i) x + vonKochShift i
/-- Definitional unfolding of `vonKochMap`. -/
theorem vonKochMap_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochMap i x = (1 / 3 : ℝ) • planarRot (vonKochAngle i) x + vonKochShift i := by rfl
/-- Every `vonKochMap i` scales Euclidean distances by `1 / 3`. -/
theorem dist_vonKochMap (i : Fin 4) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (vonKochMap i x) (vonKochMap i y) = (1 / 3 : ℝ) * dist x y := by
  rw [vonKochMap_def, vonKochMap_def, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
/-- Every `vonKochMap i` is injective. -/
theorem vonKochMap_injective (i : Fin 4) : Function.Injective (vonKochMap i) := fun x y hxy ↦ by
  have hd := (dist_vonKochMap i x y).symm; rw [hxy, dist_self, mul_eq_zero] at hd
  exact dist_eq_zero.mp (hd.resolve_left (by norm_num))
/-- Every `vonKochMap i` is `(1 / 3)`-Lipschitz. -/
theorem lipschitzWith_vonKochMap (i : Fin 4) : LipschitzWith (1 / 3) (vonKochMap i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_vonKochMap]; push_cast; exact le_rfl
/-- Every `vonKochMap i` is continuous. -/
theorem continuous_vonKochMap (i : Fin 4) : Continuous (vonKochMap i) :=
  (lipschitzWith_vonKochMap i).continuous

private theorem vonKochMap_coords_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochMap 0 x 0 = x 0 / 3 ∧ vonKochMap 0 x 1 = x 1 / 3 := by
  simp only [vonKochMap_def, vonKochAngle, vonKochShift, planarRot_zero,
    LinearIsometryEquiv.coe_refl, id_eq, add_zero, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring⟩
private theorem vonKochMap_coords_one (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochMap 1 x 0 = x 0 / 6 - Real.sqrt 3 / 6 * x 1 + 1 / 3 ∧
      vonKochMap 1 x 1 = Real.sqrt 3 / 6 * x 0 + x 1 / 6 := by
  simp only [vonKochMap_def, vonKochAngle, vonKochShift, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, planarRot_apply_zero, planarRot_apply_one, Real.cos_pi_div_three,
    Real.sin_pi_div_three, planarPt_zero_coord, planarPt_one_coord]
  exact ⟨by ring, by ring⟩
private theorem vonKochMap_coords_two (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochMap 2 x 0 = x 0 / 6 + Real.sqrt 3 / 6 * x 1 + 1 / 2 ∧
      vonKochMap 2 x 1 = -(Real.sqrt 3 / 6 * x 0) + x 1 / 6 + Real.sqrt 3 / 6 := by
  simp only [vonKochMap_def, vonKochAngle, vonKochShift, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, planarRot_apply_zero, planarRot_apply_one, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three, vonKochApex_zero, vonKochApex_one]
  exact ⟨by ring, by ring⟩
private theorem vonKochMap_coords_three (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochMap 3 x 0 = x 0 / 3 + 2 / 3 ∧ vonKochMap 3 x 1 = x 1 / 3 := by
  simp only [vonKochMap_def, vonKochAngle, vonKochShift, planarRot_zero,
    LinearIsometryEquiv.coe_refl, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    planarPt_zero_coord, planarPt_one_coord]
  exact ⟨by ring, by ring⟩

@[simp] theorem vonKochMap_zero_zero : vonKochMap 0 0 = 0 := by simp [vonKochMap_def, vonKochShift]
@[simp] theorem vonKochMap_three_right : vonKochMap 3 vonKochRight = vonKochRight := by
  ext i; have h := vonKochMap_coords_three vonKochRight
  fin_cases i <;> dsimp [vonKochRight]
  · exact h.1.trans (by norm_num)
  · exact h.2.trans (by norm_num)

/-- Endpoint matching `vonKochMap 0 (1, 0) = vonKochMap 1 (0, 0) = (1 / 3, 0)`. -/
theorem vonKochMap_zero_right_eq_one_zero : vonKochMap 0 vonKochRight = vonKochMap 1 0 := by
  ext i; have h0 := vonKochMap_coords_zero vonKochRight; have h1 := vonKochMap_coords_one 0
  fin_cases i <;> dsimp
  · exact h0.1.trans (by rw [h1.1]; norm_num [vonKochRight])
  · exact h0.2.trans (by rw [h1.2]; simp [vonKochRight])
/-- Endpoint matching `vonKochMap 1 (1, 0) = vonKochMap 2 (0, 0) = (1 / 2, √3 / 6)`. -/
theorem vonKochMap_one_right_eq_two_zero : vonKochMap 1 vonKochRight = vonKochMap 2 0 := by
  ext i; have h1 := vonKochMap_coords_one vonKochRight; have h2 := vonKochMap_coords_two 0
  fin_cases i <;> dsimp
  · exact h1.1.trans (by rw [h2.1]; norm_num [vonKochRight])
  · exact h1.2.trans (by rw [h2.2]; simp [vonKochRight])
/-- Endpoint matching `vonKochMap 2 (1, 0) = vonKochMap 3 (0, 0) = (2 / 3, 0)`. -/
theorem vonKochMap_two_right_eq_three_zero : vonKochMap 2 vonKochRight = vonKochMap 3 0 := by
  ext i; have h2 := vonKochMap_coords_two vonKochRight; have h3 := vonKochMap_coords_three 0
  fin_cases i <;> dsimp
  · exact h2.1.trans (by rw [h3.1]; norm_num [vonKochRight])
  · exact h2.2.trans (by rw [h3.2]; simp [vonKochRight])

/-! ### Enclosing triangle `vonKochTriangle` -/

/-- The standard isosceles enclosing triangle of the `1/3`-von Koch curve, with vertices `(0, 0)`,
`(1 / 2, √3 / 6)`, and `(1, 0)`. -/
noncomputable def vonKochTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({0, vonKochApex, vonKochRight} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `vonKochTriangle`. -/
theorem vonKochTriangle_def :
    vonKochTriangle =
      convexHull ℝ ({0, vonKochApex, vonKochRight} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl
/-- `(0, 0)` belongs to `vonKochTriangle`. -/
theorem zero_mem_vonKochTriangle : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vonKochTriangle :=
  subset_convexHull ℝ _ (by simp)
/-- `vonKochApex` belongs to `vonKochTriangle`. -/
theorem vonKochApex_mem_vonKochTriangle : vonKochApex ∈ vonKochTriangle :=
  subset_convexHull ℝ _ (by simp)
/-- `vonKochRight` belongs to `vonKochTriangle`. -/
theorem vonKochRight_mem_vonKochTriangle : vonKochRight ∈ vonKochTriangle :=
  subset_convexHull ℝ _ (by simp)
/-- `vonKochTriangle` is convex. -/
theorem convex_vonKochTriangle : Convex ℝ vonKochTriangle := convex_convexHull ℝ _
/-- `vonKochTriangle` is compact. -/
theorem isCompact_vonKochTriangle : IsCompact vonKochTriangle := by
  rw [vonKochTriangle_def]
  exact (((finite_singleton _).insert _).insert _).isCompact_convexHull (𝕜 := ℝ)
/-- `vonKochTriangle` is connected. -/
theorem isConnected_vonKochTriangle : IsConnected vonKochTriangle :=
  convex_vonKochTriangle.isConnected ⟨0, zero_mem_vonKochTriangle⟩

private theorem sqrt_three_sq_and_bounds :
    Real.sqrt 3 * Real.sqrt 3 = 3 ∧ 0 < Real.sqrt 3 ∧ 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 < 2 :=
  ⟨Real.mul_self_sqrt (by norm_num), Real.sqrt_pos.mpr (by norm_num),
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Exact linear-inequality characterization of membership in `vonKochTriangle`. -/
theorem mem_vonKochTriangle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vonKochTriangle ↔
      0 ≤ p 1 ∧ Real.sqrt 3 * p 1 ≤ p 0 ∧ p 0 + Real.sqrt 3 * p 1 ≤ 1 := by
  obtain ⟨hsq, hsqrt_pos, _, _⟩ := sqrt_three_sq_and_bounds
  constructor
  · refine fun hp ↦ convexHull_min
      (t := {q : EuclideanSpace ℝ (Fin 2) |
        0 ≤ q 1 ∧ Real.sqrt 3 * q 1 ≤ q 0 ∧ q 0 + Real.sqrt 3 * q 1 ≤ 1}) ?_ ?_ hp
    · rintro x (rfl | rfl | rfl)
      · simp
      · simp only [Set.mem_ofPred_eq, vonKochApex_zero, vonKochApex_one]
        exact ⟨by positivity, by nlinarith, by nlinarith⟩
      · simp [vonKochRight]
    · intro x hx y hy a b ha hb _
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hyx, hxy1⟩
    let w : Fin 3 → ℝ
      | 0 => 1 - p 0 - Real.sqrt 3 * p 1 | 1 => 2 * Real.sqrt 3 * p 1
      | 2 => p 0 - Real.sqrt 3 * p 1
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) | 0 => 0 | 1 => vonKochApex | 2 => vonKochRight
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> dsimp [w] <;> nlinarith
    have hwsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp [w]; ring
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        z i ∈ ({0, vonKochApex, vonKochRight} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro i _; fin_cases i <;> simp [z]
    have hcm := (Finset.univ : Finset (Fin 3)).centerMass_mem_convexHull hw0 (by linarith) hz
    have heq : (Finset.univ : Finset (Fin 3)).centerMass w z = p := by
      rw [Finset.centerMass, hwsum, inv_one, one_smul, Fin.sum_univ_three]
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j <;> dsimp [w, z, vonKochApex, vonKochRight, planarPt]
      · ring
      · nlinarith
    rwa [heq] at hcm

/-- Each `vonKochMap i` maps `vonKochTriangle` into itself. -/
theorem vonKochMap_mem_vonKochTriangle (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ vonKochTriangle) : vonKochMap i p ∈ vonKochTriangle := by
  obtain ⟨hsq, hsqrt_pos, _, _⟩ := sqrt_three_sq_and_bounds
  rw [mem_vonKochTriangle_iff] at hp ⊢; rcases hp with ⟨h1, h2, h3⟩
  fin_cases i <;> dsimp
  · obtain ⟨hx, hy⟩ := vonKochMap_coords_zero p
    rw [hx, hy]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hx, hy⟩ := vonKochMap_coords_one p
    rw [hx, hy]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hx, hy⟩ := vonKochMap_coords_two p
    rw [hx, hy]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hx, hy⟩ := vonKochMap_coords_three p
    rw [hx, hy]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
/-- Set-image invariance `vonKochMap i '' vonKochTriangle ⊆ vonKochTriangle` for all `i : Fin 4`. -/
theorem image_vonKochMap_vonKochTriangle_subset (i : Fin 4) :
    vonKochMap i '' vonKochTriangle ⊆ vonKochTriangle := by
  rintro _ ⟨p, hp, rfl⟩; exact vonKochMap_mem_vonKochTriangle i hp
/-- Coordinate bounds on `vonKochTriangle`: `0 ≤ p 0 ≤ 1` and `0 ≤ p 1 ≤ √3 / 6`. -/
theorem coords_mem_of_mem_vonKochTriangle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ vonKochTriangle) :
    p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) (Real.sqrt 3 / 6) := by
  obtain ⟨hsq, hsqrt_pos, _, _⟩ := sqrt_three_sq_and_bounds
  rcases mem_vonKochTriangle_iff.mp hp with ⟨h1, h2, h3⟩
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨h1, by nlinarith⟩⟩

/-- Every pair of points in `vonKochTriangle` has Euclidean distance at most `1`. -/
theorem dist_le_one_of_mem_vonKochTriangle {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ vonKochTriangle) (hq : q ∈ vonKochTriangle) : dist p q ≤ 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd01 : dist (0 : EuclideanSpace ℝ (Fin 2)) vonKochApex ≤ 1 := by
    rw [← planarPt_zero_zero, vonKochApex, dist_planarPt_eq]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have hd02 : dist (0 : EuclideanSpace ℝ (Fin 2)) vonKochRight = 1 := by
    rw [← planarPt_zero_zero, vonKochRight, dist_planarPt_eq]; norm_num
  have hd12 : dist vonKochApex vonKochRight ≤ 1 := by
    rw [vonKochApex, vonKochRight, dist_planarPt_eq]; exact Real.sqrt_le_one.mpr (by nlinarith)
  have hv : ∀ v ∈ ({0, vonKochApex, vonKochRight} : Set (EuclideanSpace ℝ (Fin 2))),
      vonKochTriangle ⊆ Metric.closedBall v 1 := fun v hv ↦ convexHull_min (fun w hw ↦ by
    rw [mem_closedBall]; rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | (simp [hd02]; done) | (rw [dist_comm]; exact hd01) | exact hd01 |
        (rw [dist_comm]; exact hd12) | exact hd12 | rw [dist_comm, hd02])
      (convex_closedBall v 1)
  refine mem_closedBall.mp (convexHull_min (fun v hv_mem ↦ ?_) (convex_closedBall q 1) hp)
  rw [mem_closedBall, dist_comm]; exact mem_closedBall.mp (hv v hv_mem hq)

/-- The diameter of `vonKochTriangle` is `1`. -/
theorem diam_vonKochTriangle : Metric.diam vonKochTriangle = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun _ hp _ hq ↦
    dist_le_one_of_mem_vonKochTriangle hp hq) ?_
  have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) vonKochRight = 1 := by
    rw [← planarPt_zero_zero, vonKochRight, dist_planarPt_eq]; norm_num
  exact hd ▸ Metric.dist_le_diam_of_mem isCompact_vonKochTriangle.isBounded
    zero_mem_vonKochTriangle vonKochRight_mem_vonKochTriangle

/-! ### Nested approximations and the von Koch curve `vonKochSnowflake` -/

/-- Level-`k` nested union of `4 ^ k` sub-triangles approximating the `1/3`-von Koch curve. -/
noncomputable def vonKochApprox : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => vonKochTriangle
  | k + 1 => ⋃ i : Fin 4, vonKochMap i '' vonKochApprox k

@[simp] theorem vonKochApprox_zero : vonKochApprox 0 = vonKochTriangle := by rfl
/-- Step equation for `vonKochApprox (k + 1)`. -/
theorem vonKochApprox_succ (k : ℕ) :
    vonKochApprox (k + 1) = ⋃ i : Fin 4, vonKochMap i '' vonKochApprox k := by rfl

/-- The `1/3`-von Koch curve `S ⊆ ℝ²`, defined as `⋂ k : ℕ, vonKochApprox k`. -/
noncomputable def vonKochSnowflake : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ k : ℕ, vonKochApprox k
/-- Definitional unfolding of `vonKochSnowflake`. -/
theorem vonKochSnowflake_def : vonKochSnowflake = ⋂ k : ℕ, vonKochApprox k := by rfl

private theorem zero_mem_vonKochApprox (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ vonKochApprox k := by
  induction k with
  | zero => exact zero_mem_vonKochTriangle
  | succ _ ih => exact mem_iUnion.mpr ⟨0, 0, ih, vonKochMap_zero_zero⟩
private theorem vonKochRight_mem_vonKochApprox (k : ℕ) : vonKochRight ∈ vonKochApprox k := by
  induction k with
  | zero => exact vonKochRight_mem_vonKochTriangle
  | succ _ ih => exact mem_iUnion.mpr ⟨3, vonKochRight, ih, vonKochMap_three_right⟩

/-- `(0, 0)` belongs to `vonKochSnowflake`. -/
theorem zero_mem_vonKochSnowflake : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vonKochSnowflake :=
  mem_iInter.mpr zero_mem_vonKochApprox
/-- `(1, 0)` belongs to `vonKochSnowflake`. -/
theorem vonKochRight_mem_vonKochSnowflake : vonKochRight ∈ vonKochSnowflake :=
  mem_iInter.mpr vonKochRight_mem_vonKochApprox
/-- `vonKochSnowflake` is nonempty. -/
theorem vonKochSnowflake_nonempty : vonKochSnowflake.Nonempty := ⟨0, zero_mem_vonKochSnowflake⟩
/-- `vonKochSnowflake` is contained in `vonKochTriangle`. -/
theorem vonKochSnowflake_subset_vonKochTriangle : vonKochSnowflake ⊆ vonKochTriangle :=
  iInter_subset vonKochApprox 0
/-- `vonKochApprox` is antitone (`vonKochApprox (k + 1) ⊆ vonKochApprox k`). -/
theorem antitone_vonKochApprox : Antitone vonKochApprox :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => exact iUnion_subset image_vonKochMap_vonKochTriangle_subset
    | succ _ ih => exact iUnion_mono fun _ ↦ image_mono ih
/-- Every `vonKochApprox k` is compact. -/
theorem isCompact_vonKochApprox (k : ℕ) : IsCompact (vonKochApprox k) := by
  induction k with
  | zero => exact isCompact_vonKochTriangle
  | succ _ ih => exact isCompact_iUnion fun i ↦ ih.image (continuous_vonKochMap i)

private theorem iUnion_fin_four_eq {X : Type*} (F : Fin 4 → Set X) :
    (⋃ i : Fin 4, F i) = ((F 0 ∪ F 1) ∪ F 2) ∪ F 3 := by
  ext x; constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩; fin_cases i <;> simp_all
  · rintro (((h0 | h1) | h2) | h3)
    · exact mem_iUnion.mpr ⟨0, h0⟩
    · exact mem_iUnion.mpr ⟨1, h1⟩
    · exact mem_iUnion.mpr ⟨2, h2⟩
    · exact mem_iUnion.mpr ⟨3, h3⟩

/-- If `E ⊆ ℝ²` is connected and contains `0` and `vonKochRight`, then the union of its four
`vonKochMap` images is connected. -/
theorem isConnected_iUnion_vonKochMap {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsConnected E)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ E) (h1 : vonKochRight ∈ E) :
    IsConnected (⋃ i : Fin 4, vonKochMap i '' E) := by
  rw [iUnion_fin_four_eq]
  have hc (i : Fin 4) : IsConnected (vonKochMap i '' E) :=
    hE.image _ (continuous_vonKochMap i).continuousOn
  have h01 := IsConnected.union ⟨vonKochMap 0 vonKochRight, mem_image_of_mem _ h1,
    vonKochMap_zero_right_eq_one_zero ▸ mem_image_of_mem _ h0⟩ (hc 0) (hc 1)
  have h012 := IsConnected.union ⟨vonKochMap 1 vonKochRight, Or.inr (mem_image_of_mem _ h1),
    vonKochMap_one_right_eq_two_zero ▸ mem_image_of_mem _ h0⟩ h01 (hc 2)
  exact IsConnected.union ⟨vonKochMap 2 vonKochRight, Or.inr (mem_image_of_mem _ h1),
    vonKochMap_two_right_eq_three_zero ▸ mem_image_of_mem _ h0⟩ h012 (hc 3)
/-- Every `vonKochApprox k` is connected. -/
theorem isConnected_vonKochApprox (k : ℕ) : IsConnected (vonKochApprox k) := by
  induction k with
  | zero => exact isConnected_vonKochTriangle
  | succ k ih =>
    exact isConnected_iUnion_vonKochMap ih (zero_mem_vonKochApprox k)
      (vonKochRight_mem_vonKochApprox k)
/-- `vonKochSnowflake` is compact. -/
theorem isCompact_vonKochSnowflake : IsCompact vonKochSnowflake :=
  isCompact_vonKochTriangle.of_isClosed_subset
    (isClosed_iInter fun k ↦ (isCompact_vonKochApprox k).isClosed)
    vonKochSnowflake_subset_vonKochTriangle
/-- `vonKochSnowflake` is connected. -/
theorem isConnected_vonKochSnowflake : IsConnected vonKochSnowflake :=
  TauCeti.isConnected_iInter_of_directed antitone_vonKochApprox.directed_ge
    (fun k ↦ ⟨0, zero_mem_vonKochApprox k⟩) isCompact_vonKochApprox
    (fun k ↦ (isConnected_vonKochApprox k).isPreconnected)

/-- Exact self-similarity equation for `vonKochSnowflake`. -/
theorem vonKochSnowflake_eq_iUnion :
    vonKochSnowflake = ⋃ i : Fin 4, vonKochMap i '' vonKochSnowflake := by
  refine Subset.antisymm ?_ (iUnion_subset fun i ↦ ?_)
  · intro y hy; by_contra hnot
    have hex : ∀ i : Fin 4, ∃ k : ℕ, y ∉ vonKochMap i '' vonKochApprox k := fun i ↦ by
      by_contra hall; push Not at hall; obtain ⟨x₀, _, rfl⟩ := hall 0
      have hx_mem : x₀ ∈ vonKochSnowflake := mem_iInter.mpr fun k ↦ by
        obtain ⟨x, hx, hxy⟩ := hall k; exact vonKochMap_injective i hxy ▸ hx
      exact hnot (mem_iUnion.mpr ⟨i, x₀, hx_mem, rfl⟩)
    choose k hk using hex
    rcases mem_iUnion.mp (mem_iInter.mp hy (Finset.univ.sup k + 1)) with ⟨i, x, hxK, rfl⟩
    exact hk i ⟨x, antitone_vonKochApprox (Finset.le_sup (Finset.mem_univ i)) hxK, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun k ↦ ?_
    cases k with
    | zero => exact vonKochMap_mem_vonKochTriangle i (vonKochSnowflake_subset_vonKochTriangle hx)
    | succ k => exact mem_iUnion.mpr ⟨i, x, mem_iInter.mp hx k, rfl⟩

/-- Bounding box of `vonKochSnowflake`: every `x ∈ vonKochSnowflake` lies in
`[0, 1] × [0, 1 / 3]`. -/
theorem coords_mem_Icc_of_mem_vonKochSnowflake {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ vonKochSnowflake) :
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  obtain ⟨hx0, hx1⟩ :=
    coords_mem_of_mem_vonKochTriangle (vonKochSnowflake_subset_vonKochTriangle hx)
  exact ⟨hx0, hx1.1, hx1.2.trans (by linarith [sqrt_three_sq_and_bounds.2.2.2])⟩

/-- Exact diameter of `vonKochSnowflake`: `Metric.diam vonKochSnowflake = 1`. -/
theorem diam_vonKochSnowflake : Metric.diam vonKochSnowflake = 1 := by
  refine le_antisymm
    ((Metric.diam_mono vonKochSnowflake_subset_vonKochTriangle
      isCompact_vonKochTriangle.isBounded).trans_eq diam_vonKochTriangle) ?_
  have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) vonKochRight = 1 := by
    rw [← planarPt_zero_zero, vonKochRight, dist_planarPt_eq]; norm_num
  exact hd ▸ Metric.dist_le_diam_of_mem isCompact_vonKochSnowflake.isBounded
    zero_mem_vonKochSnowflake vonKochRight_mem_vonKochSnowflake

/-! ### Word-indexed similarities, sub-snowflakes, and left-to-right base-`4` indexing -/

/-- Accumulated rotation angle along a word `w : List (Fin 4)`. -/
noncomputable def vonKochWordAngle : List (Fin 4) → ℝ
  | [] => 0 | i :: w => vonKochAngle i + vonKochWordAngle w

/-- Iterated similarity contraction along a word `w : List (Fin 4)`. -/
noncomputable def vonKochWordMap :
    List (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | [], x => x | i :: w, x => vonKochMap i (vonKochWordMap w x)

@[simp] theorem vonKochWordMap_nil (x : EuclideanSpace ℝ (Fin 2)) : vonKochWordMap [] x = x := by
  rfl
@[simp] theorem vonKochWordMap_cons (i : Fin 4) (w : List (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochWordMap (i :: w) x = vonKochMap i (vonKochWordMap w x) := by rfl
/-- Composition of `vonKochWordMap` along word concatenation. -/
theorem vonKochWordMap_append (w₁ w₂ : List (Fin 4)) (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochWordMap (w₁ ++ w₂) x = vonKochWordMap w₁ (vonKochWordMap w₂ x) := by
  induction w₁ with | nil => rfl | cons _ _ ih => simp [ih]
/-- Additivity of `vonKochWordAngle` along word concatenation. -/
theorem vonKochWordAngle_append (w₁ w₂ : List (Fin 4)) :
    vonKochWordAngle (w₁ ++ w₂) = vonKochWordAngle w₁ + vonKochWordAngle w₂ := by
  induction w₁ with
  | nil => simp [vonKochWordAngle]
  | cons _ _ ih => simp [vonKochWordAngle, ih, add_assoc]

/-- Explicit similarity decomposition of `vonKochWordMap w` as scaling by `3⁻¹ ^ w.length`,
planar rotation by `vonKochWordAngle w`, and translation by `vonKochWordMap w 0`. -/
theorem vonKochWordMap_eq_planarRot (w : List (Fin 4)) (x : EuclideanSpace ℝ (Fin 2)) :
    vonKochWordMap w x =
      ((3 : ℝ)⁻¹ ^ w.length) • planarRot (vonKochWordAngle w) x + vonKochWordMap w 0 := by
  induction w with
  | nil => simp [vonKochWordAngle]
  | cons i w ih =>
    simp only [vonKochWordMap_cons, List.length_cons, vonKochWordAngle]
    rw [ih, vonKochMap_def, vonKochMap_def, map_add, map_smul, planarRot_add, smul_add,
      smul_smul, show (1 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ w.length = (3 : ℝ)⁻¹ ^ (w.length + 1) by ring]
    abel
/-- `vonKochWordMap w` scales Euclidean distances by `(3 : ℝ)⁻¹ ^ w.length`. -/
theorem dist_vonKochWordMap (w : List (Fin 4)) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (vonKochWordMap w x) (vonKochWordMap w y) = (3 : ℝ)⁻¹ ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [vonKochWordMap_cons, vonKochWordMap_cons, dist_vonKochMap, ih, List.length_cons]; ring

/-- The sub-snowflake `vonKochPiece w := vonKochWordMap w '' vonKochSnowflake` indexed by `w`. -/
noncomputable def vonKochPiece (w : List (Fin 4)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  vonKochWordMap w '' vonKochSnowflake
/-- Enclosing triangle `vonKochWordMap w '' vonKochTriangle` of `vonKochPiece w`. -/
noncomputable def vonKochEnclosingTriangle (w : List (Fin 4)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  vonKochWordMap w '' vonKochTriangle

private theorem vonKochEnclosingTriangle_subset_vonKochApprox (w : List (Fin 4)) :
    vonKochEnclosingTriangle w ⊆ vonKochApprox w.length := by
  induction w with
  | nil => simp [vonKochEnclosingTriangle]
  | cons i w ih =>
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨i, vonKochWordMap w x, ih ⟨x, hx, rfl⟩, rfl⟩
/-- Every `vonKochPiece w` is contained in `vonKochSnowflake`. -/
theorem vonKochPiece_subset_vonKochSnowflake (w : List (Fin 4)) :
    vonKochPiece w ⊆ vonKochSnowflake := by
  induction w with
  | nil => simp [vonKochPiece]
  | cons i w ih =>
    rintro _ ⟨x, hx, rfl⟩; rw [vonKochSnowflake_eq_iUnion]
    exact mem_iUnion.mpr ⟨i, vonKochWordMap w x, ih ⟨x, hx, rfl⟩, rfl⟩
/-- Every `vonKochPiece w` is contained in `vonKochEnclosingTriangle w`. -/
theorem vonKochPiece_subset_enclosingTriangle (w : List (Fin 4)) :
    vonKochPiece w ⊆ vonKochEnclosingTriangle w :=
  image_mono vonKochSnowflake_subset_vonKochTriangle
/-- Every `vonKochPiece w` is compact. -/
theorem isCompact_vonKochPiece (w : List (Fin 4)) : IsCompact (vonKochPiece w) :=
  isCompact_vonKochSnowflake.image
    (LipschitzWith.of_dist_le_mul (K := (3 : ℝ≥0)⁻¹ ^ w.length) fun x y ↦ by
      rw [dist_vonKochWordMap]; push_cast; exact le_rfl).continuous
/-- Every `vonKochPiece w` is nonempty. -/
theorem vonKochPiece_nonempty (w : List (Fin 4)) : (vonKochPiece w).Nonempty :=
  vonKochSnowflake_nonempty.image _
/-- Exact diameter `(3 : ℝ)⁻¹ ^ w.length` of `vonKochPiece w`. -/
theorem diam_vonKochPiece (w : List (Fin 4)) :
    Metric.diam (vonKochPiece w) = (3 : ℝ)⁻¹ ^ w.length := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_vonKochWordMap]
    exact mul_le_of_le_one_right (by positivity)
      ((Metric.dist_le_diam_of_mem isCompact_vonKochSnowflake.isBounded hx hy).trans_eq
        diam_vonKochSnowflake)
  · have hd : dist (vonKochWordMap w 0) (vonKochWordMap w vonKochRight) =
        (3 : ℝ)⁻¹ ^ w.length := by
      rw [dist_vonKochWordMap, ← planarPt_zero_zero, vonKochRight, dist_planarPt_eq]; norm_num
    exact hd ▸ Metric.dist_le_diam_of_mem (isCompact_vonKochPiece w).isBounded
      ⟨0, zero_mem_vonKochSnowflake, rfl⟩ ⟨vonKochRight, vonKochRight_mem_vonKochSnowflake, rfl⟩

/-- Left-to-right base-`4` word of length `n` associated to index `j : ℕ`. -/
def vonKochWordOfNat : ℕ → ℕ → List (Fin 4)
  | 0, _ => []
  | n + 1, j => vonKochWordOfNat n (j / 4) ++ [⟨j % 4, Nat.mod_lt j (by positivity)⟩]
@[simp] theorem length_vonKochWordOfNat (n j : ℕ) : (vonKochWordOfNat n j).length = n := by
  induction n generalizing j with | zero => rfl | succ _ ih => simp [vonKochWordOfNat, ih]
/-- Base-`4` digit decomposition of `vonKochWordOfNat (n + 1) (4 * q + r)`. -/
theorem vonKochWordOfNat_succ_mul_add (n q : ℕ) (r : Fin 4) :
    vonKochWordOfNat (n + 1) (4 * q + r.1) = vonKochWordOfNat n q ++ [r] := by
  have hr := r.2; simp only [vonKochWordOfNat, show (4 * q + r.1) / 4 = q by omega]
  congr 2; exact Fin.ext (show (4 * q + r.1) % 4 = r.1 by omega)
private theorem vonKochWordOfNat_succ_of_div_mod {n j q : ℕ} {r : Fin 4}
    (hdiv : j / 4 = q) (hmod : j % 4 = r.1) :
    vonKochWordOfNat (n + 1) j = vonKochWordOfNat n q ++ [r] := by
  simp only [vonKochWordOfNat, hdiv]; congr 2; exact Fin.ext hmod

/-- Decomposition of `vonKochSnowflake` into the `4 ^ n` sub-snowflakes at level `n`. -/
theorem vonKochSnowflake_eq_iUnion_vonKochPiece (n : ℕ) :
    vonKochSnowflake = ⋃ j : Fin (4 ^ n), vonKochPiece (vonKochWordOfNat n j.1) := by
  induction n with
  | zero => ext x; simp [vonKochWordOfNat, vonKochPiece]
  | succ n ih =>
    refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ vonKochPiece_subset_vonKochSnowflake _)
    intro x hx; rw [ih] at hx; rcases mem_iUnion.mp hx with ⟨q, y, hy, rfl⟩
    rw [vonKochSnowflake_eq_iUnion] at hy; rcases mem_iUnion.mp hy with ⟨r, z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨4 * q.1 + r.1, by have := q.2; have := r.2; rw [pow_succ]; omega⟩, ?_⟩
    rw [vonKochWordOfNat_succ_mul_add]
    exact ⟨z, hz, vonKochWordMap_append (vonKochWordOfNat n q.1) [r] z⟩

/-! ### Junction geometry and multi-scale separation (Claim 3.7) -/

private theorem adjacent_endpoint_and_angle (n : ℕ) :
    ∀ j : ℕ, j + 1 < 4 ^ n →
      vonKochWordMap (vonKochWordOfNat n j) vonKochRight =
        vonKochWordMap (vonKochWordOfNat n (j + 1)) 0 ∧
      (vonKochWordAngle (vonKochWordOfNat n (j + 1)) -
        vonKochWordAngle (vonKochWordOfNat n j) = Real.pi / 3 ∨
       vonKochWordAngle (vonKochWordOfNat n (j + 1)) -
        vonKochWordAngle (vonKochWordOfNat n j) = -(2 * Real.pi / 3)) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have step (qL qR : ℕ) (rL rR : Fin 4) (hL : j % 4 = rL.1) (hqL : j / 4 = qL)
        (hqR : (j + 1) / 4 = qR) (hR : (j + 1) % 4 = rR.1) :
        vonKochWordOfNat (n + 1) j = vonKochWordOfNat n qL ++ [rL] ∧
        vonKochWordOfNat (n + 1) (j + 1) = vonKochWordOfNat n qR ++ [rR] :=
      ⟨vonKochWordOfNat_succ_of_div_mod hqL hL, vonKochWordOfNat_succ_of_div_mod hqR hR⟩
    rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h0 | h1 | h2 | h3
    · obtain ⟨e1, e2⟩ := step (j / 4) (j / 4) 0 1 h0 rfl (by omega) (by omega)
      simp [e1, e2, vonKochWordMap_append, vonKochWordAngle_append, vonKochWordAngle, vonKochAngle,
        vonKochMap_zero_right_eq_one_zero]
    · obtain ⟨e1, e2⟩ := step (j / 4) (j / 4) 1 2 h1 rfl (by omega) (by omega)
      simp only [e1, e2, vonKochWordMap_append, vonKochWordAngle_append, vonKochWordAngle,
        vonKochAngle, vonKochWordMap_cons, vonKochWordMap_nil]
      exact ⟨congrArg _ vonKochMap_one_right_eq_two_zero, Or.inr (by ring)⟩
    · obtain ⟨e1, e2⟩ := step (j / 4) (j / 4) 2 3 h2 rfl (by omega) (by omega)
      simp [e1, e2, vonKochWordMap_append, vonKochWordAngle_append, vonKochWordAngle, vonKochAngle,
        vonKochMap_two_right_eq_three_zero]
    · obtain ⟨hend, hang⟩ := ih (j / 4) (by rw [pow_succ] at hj; omega)
      obtain ⟨e1, e2⟩ := step (j / 4) (j / 4 + 1) 3 0 h3 rfl (by omega) (by omega)
      simpa [e1, e2, vonKochWordMap_append, vonKochWordAngle_append, vonKochWordAngle,
        vonKochAngle] using And.intro hend hang
private theorem dist_ge_of_linear_functional (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (a * p 0 + b * p 1) - (a * q 0 + b * q 1) ≤ dist p q := by
  have hu : ‖planarPt a b‖ = 1 := by
    rw [planarPt_def, Metric.norm_toLp_pair_two, hab, Real.sqrt_one]
  have hinner : ⟪p - q, planarPt a b⟫ = (a * p 0 + b * p 1) - (a * q 0 + b * q 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, planarPt_zero_coord,
      planarPt_one_coord]; ring
  calc
    (a * p 0 + b * p 1) - (a * q 0 + b * q 1) = ⟪p - q, planarPt a b⟫ := hinner.symm
    _ ≤ ‖p - q‖ * ‖planarPt a b‖ := real_inner_le_norm (p - q) (planarPt a b)
    _ = dist p q := by rw [hu, mul_one, dist_eq_norm]
private theorem cos_sin_neg_two_pi_div_three :
    Real.cos (-(2 * Real.pi / 3)) = -(1 / 2) ∧
      Real.sin (-(2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) :=
  ⟨by rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three],
   by rw [Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]⟩
private theorem unit_junction_sep_left {r₁ : Fin 4} (hr₁ : r₁.1 < 3) {Δθ : ℝ}
    (hθ : Δθ = Real.pi / 3 ∨ Δθ = -(2 * Real.pi / 3))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vonKochTriangle) (hy : y ∈ vonKochTriangle) :
    Real.sqrt 3 / 6 ≤ dist (vonKochMap r₁ x) (vonKochRight + planarRot Δθ y) := by
  obtain ⟨hsq, hsqrt_pos, _, hsqrt_lt⟩ := sqrt_three_sq_and_bounds
  have hp0 : vonKochMap r₁ x 0 ≤ 2 / 3 := by
    rcases mem_vonKochTriangle_iff.mp hx with ⟨h1, h2, h3⟩
    fin_cases r₁ <;> dsimp at hr₁ ⊢
    · rw [(vonKochMap_coords_zero x).1]; nlinarith
    · rw [(vonKochMap_coords_one x).1]; nlinarith
    · rw [(vonKochMap_coords_two x).1]; nlinarith
    · omega
  have hp1 : 0 ≤ vonKochMap r₁ x 1 :=
    (mem_vonKochTriangle_iff.mp (vonKochMap_mem_vonKochTriangle r₁ hx)).1
  obtain ⟨hy1, hy2, _⟩ := mem_vonKochTriangle_iff.mp hy
  rcases hθ with rfl | rfl
  · have hq0 : 1 ≤ (vonKochRight + planarRot (Real.pi / 3) y) 0 := by
      simp only [PiLp.add_apply, vonKochRight_zero, planarRot_apply_zero, Real.cos_pi_div_three,
        Real.sin_pi_div_three]; linarith
    have hd := dist_ge_of_linear_functional 1 0 (by norm_num)
      (vonKochRight + planarRot (Real.pi / 3) y) (vonKochMap r₁ x)
    rw [dist_comm] at hd; linarith
  · obtain ⟨hcos, hsin⟩ := cos_sin_neg_two_pi_div_three
    have hd := dist_ge_of_linear_functional (-(Real.sqrt 3 / 2)) (1 / 2) (by nlinarith)
      (vonKochMap r₁ x) (vonKochRight + planarRot (-(2 * Real.pi / 3)) y)
    have hq_eval : -(Real.sqrt 3 / 2) * (vonKochRight + planarRot (-(2 * Real.pi / 3)) y) 0 +
        1 / 2 * (vonKochRight + planarRot (-(2 * Real.pi / 3)) y) 1 =
        -(Real.sqrt 3 / 2) - y 1 := by
      simp only [PiLp.add_apply, vonKochRight_zero, vonKochRight_one, zero_add,
        planarRot_apply_zero, planarRot_apply_one, hcos, hsin]; nlinarith
    nlinarith
private theorem unit_junction_sep_right {r₂ : Fin 4} (hr₂ : 0 < r₂.1) {Δθ : ℝ}
    (hθ : Δθ = Real.pi / 3 ∨ Δθ = -(2 * Real.pi / 3))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vonKochTriangle) (hy : y ∈ vonKochTriangle) :
    Real.sqrt 3 / 6 ≤ dist x (vonKochRight + planarRot Δθ (vonKochMap r₂ y)) := by
  obtain ⟨hsq, hsqrt_pos, _, hsqrt_lt⟩ := sqrt_three_sq_and_bounds
  obtain ⟨hx1, _, hx3⟩ := mem_vonKochTriangle_iff.mp hx
  have hz0 : 1 / 3 ≤ vonKochMap r₂ y 0 := by
    rcases mem_vonKochTriangle_iff.mp hy with ⟨h1, h2, h3⟩
    fin_cases r₂ <;> dsimp at hr₂ ⊢
    · omega
    · rw [(vonKochMap_coords_one y).1]; nlinarith
    · rw [(vonKochMap_coords_two y).1]; nlinarith
    · rw [(vonKochMap_coords_three y).1]; nlinarith
  have hz1 : 0 ≤ vonKochMap r₂ y 1 :=
    (mem_vonKochTriangle_iff.mp (vonKochMap_mem_vonKochTriangle r₂ hy)).1
  rcases hθ with rfl | rfl
  · have hd := dist_ge_of_linear_functional (1 / 2) (Real.sqrt 3 / 2) (by nlinarith)
      (vonKochRight + planarRot (Real.pi / 3) (vonKochMap r₂ y)) x
    rw [dist_comm] at hd
    have hq_eval : 1 / 2 * (vonKochRight + planarRot (Real.pi / 3) (vonKochMap r₂ y)) 0 +
        Real.sqrt 3 / 2 * (vonKochRight + planarRot (Real.pi / 3) (vonKochMap r₂ y)) 1 =
        1 / 2 + vonKochMap r₂ y 0 := by
      simp only [PiLp.add_apply, vonKochRight_zero, vonKochRight_one, zero_add,
        planarRot_apply_zero, planarRot_apply_one, Real.cos_pi_div_three,
        Real.sin_pi_div_three]; nlinarith
    nlinarith
  · obtain ⟨hcos, hsin⟩ := cos_sin_neg_two_pi_div_three
    have hd := dist_ge_of_linear_functional 0 1 (by norm_num)
      x (vonKochRight + planarRot (-(2 * Real.pi / 3)) (vonKochMap r₂ y))
    have hq1 : (vonKochRight + planarRot (-(2 * Real.pi / 3)) (vonKochMap r₂ y)) 1 =
        -(Real.sqrt 3 / 2) * vonKochMap r₂ y 0 - 1 / 2 * vonKochMap r₂ y 1 := by
      simp only [PiLp.add_apply, vonKochRight_one, zero_add, planarRot_apply_one, hcos, hsin]; ring
    nlinarith
private theorem vonKochWordMap_succ_eq {n q : ℕ} (hq : q + 1 < 4 ^ n)
    (z : EuclideanSpace ℝ (Fin 2)) :
    vonKochWordMap (vonKochWordOfNat n (q + 1)) z =
      vonKochWordMap (vonKochWordOfNat n q)
        (vonKochRight + planarRot (vonKochWordAngle (vonKochWordOfNat n (q + 1)) -
          vonKochWordAngle (vonKochWordOfNat n q)) z) := by
  obtain ⟨hend, _⟩ := adjacent_endpoint_and_angle n q hq
  let wL := vonKochWordOfNat n q; let wR := vonKochWordOfNat n (q + 1)
  let Δθ := vonKochWordAngle wR - vonKochWordAngle wL
  change vonKochWordMap wR z = vonKochWordMap wL (vonKochRight + planarRot Δθ z)
  rw [vonKochWordMap_eq_planarRot wR z, ← hend, vonKochWordMap_eq_planarRot wL vonKochRight,
    vonKochWordMap_eq_planarRot wL (vonKochRight + planarRot Δθ z), length_vonKochWordOfNat,
    length_vonKochWordOfNat, map_add, smul_add, ← planarRot_add,
    show vonKochWordAngle wL + Δθ = vonKochWordAngle wR by dsimp [Δθ]; ring]
  abel
private theorem adjacent_enclosingTriangle_sep_left {n q : ℕ} (hq : q + 1 < 4 ^ n)
    {r₁ : Fin 4} (hr₁ : r₁.1 < 3) {p p' : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ vonKochEnclosingTriangle (vonKochWordOfNat n q ++ [r₁]))
    (hp' : p' ∈ vonKochEnclosingTriangle (vonKochWordOfNat n (q + 1))) :
    Real.sqrt 3 / 6 * (3 : ℝ)⁻¹ ^ n ≤ dist p p' := by
  obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hp'
  rw [vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil,
    vonKochWordMap_succ_eq hq y, dist_vonKochWordMap, length_vonKochWordOfNat,
    mul_comm ((3 : ℝ)⁻¹ ^ n)]
  exact mul_le_mul_of_nonneg_right
    (unit_junction_sep_left hr₁ (adjacent_endpoint_and_angle n q hq).2 hx hy) (by positivity)
private theorem adjacent_enclosingTriangle_sep_right {n q : ℕ} (hq : q + 1 < 4 ^ n)
    {r₂ : Fin 4} (hr₂ : 0 < r₂.1) {p p' : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ vonKochEnclosingTriangle (vonKochWordOfNat n q))
    (hp' : p' ∈ vonKochEnclosingTriangle (vonKochWordOfNat n (q + 1) ++ [r₂])) :
    Real.sqrt 3 / 6 * (3 : ℝ)⁻¹ ^ n ≤ dist p p' := by
  obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hp'
  rw [vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil,
    vonKochWordMap_succ_eq hq (vonKochMap r₂ y), dist_vonKochWordMap, length_vonKochWordOfNat,
    mul_comm ((3 : ℝ)⁻¹ ^ n)]
  exact mul_le_mul_of_nonneg_right
    (unit_junction_sep_right hr₂ (adjacent_endpoint_and_angle n q hq).2 hx hy) (by positivity)
private theorem level_one_sep {r₁ r₂ : Fin 4} (hr : r₁.1 + 2 ≤ r₂.1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vonKochTriangle) (hy : y ∈ vonKochTriangle) :
    1 / 6 ≤ dist (vonKochMap r₁ x) (vonKochMap r₂ y) := by
  obtain ⟨hsq, hsqrt_pos, _, _⟩ := sqrt_three_sq_and_bounds
  obtain ⟨hx1, hx2, hx3⟩ := mem_vonKochTriangle_iff.mp hx
  obtain ⟨hy1, hy2, hy3⟩ := mem_vonKochTriangle_iff.mp hy
  have hd := dist_ge_of_linear_functional 1 0 (by norm_num) (vonKochMap r₂ y) (vonKochMap r₁ x)
  rw [dist_comm] at hd
  fin_cases r₁ <;> fin_cases r₂ <;> dsimp at hr hd ⊢
  all_goals try omega
  · rw [(vonKochMap_coords_two y).1, (vonKochMap_coords_zero x).1] at hd; nlinarith
  · rw [(vonKochMap_coords_three y).1, (vonKochMap_coords_zero x).1] at hd; nlinarith
  · rw [(vonKochMap_coords_three y).1, (vonKochMap_coords_one x).1] at hd; nlinarith

/-- Any two non-adjacent level-`n` enclosing triangles (`j₁ + 2 ≤ j₂ < 4 ^ n`) are separated by
at least `(1 / 2) * (3 : ℝ)⁻¹ ^ n`. -/
theorem dist_enclosingTriangle_ge_of_add_two_le (n : ℕ) :
    ∀ {j₁ j₂ : ℕ}, j₁ + 2 ≤ j₂ → j₂ < 4 ^ n →
      ∀ {p q : EuclideanSpace ℝ (Fin 2)},
        p ∈ vonKochEnclosingTriangle (vonKochWordOfNat n j₁) →
        q ∈ vonKochEnclosingTriangle (vonKochWordOfNat n j₂) →
        (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ n ≤ dist p q := by
  induction n with
  | zero => intro j₁ j₂ h12 hj₂; omega
  | succ n ih =>
    intro j₁ j₂ h12 hj₂ p q hp hq
    let q₁ := j₁ / 4; let q₂ := j₂ / 4
    let r₁ : Fin 4 := ⟨j₁ % 4, Nat.mod_lt j₁ (by positivity)⟩
    let r₂ : Fin 4 := ⟨j₂ % 4, Nat.mod_lt j₂ (by positivity)⟩
    have hq₂_lt : q₂ < 4 ^ n := by dsimp [q₂]; rw [pow_succ] at hj₂; omega
    have hq_le : q₁ ≤ q₂ := by dsimp [q₁, q₂]; omega
    have hp_sub : p ∈ vonKochEnclosingTriangle (vonKochWordOfNat n q₁) := by
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [vonKochWordOfNat, vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil]
      exact ⟨vonKochMap r₁ x, vonKochMap_mem_vonKochTriangle r₁ hx, rfl⟩
    have hq_sub : q ∈ vonKochEnclosingTriangle (vonKochWordOfNat n q₂) := by
      obtain ⟨y, hy, rfl⟩ := hq
      simp only [vonKochWordOfNat, vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil]
      exact ⟨vonKochMap r₂ y, vonKochMap_mem_vonKochTriangle r₂ hy, rfl⟩
    rcases eq_or_lt_of_le hq_le with hqq | hq_lt
    · obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hq
      simp only [vonKochWordOfNat, vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil]
      change _ ≤ dist (vonKochWordMap (vonKochWordOfNat n q₁) (vonKochMap r₁ x))
        (vonKochWordMap (vonKochWordOfNat n q₂) (vonKochMap r₂ y))
      rw [← hqq, dist_vonKochWordMap, length_vonKochWordOfNat, pow_succ]
      have hr12 : r₁.1 + 2 ≤ r₂.1 := by dsimp [q₁, q₂, r₁, r₂] at *; omega
      nlinarith [level_one_sep hr12 hx hy, pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) n]
    · by_cases hq1 : q₂ = q₁ + 1
      · have hr_cases : r₁.1 < 3 ∨ 0 < r₂.1 := by dsimp [q₁, q₂, r₁, r₂] at *; omega
        have hstep : Real.sqrt 3 / 6 * (3 : ℝ)⁻¹ ^ n ≤ dist p q := by
          have hq₁_lt : q₁ + 1 < 4 ^ n := hq1 ▸ hq₂_lt
          rcases hr_cases with hr₁ | hr₂
          · exact adjacent_enclosingTriangle_sep_left hq₁_lt hr₁ hp (by simpa [hq1] using hq_sub)
          · exact adjacent_enclosingTriangle_sep_right hq₁_lt hr₂ hp_sub
              (by simpa [vonKochWordOfNat, q₂, r₂, hq1] using hq)
        rw [pow_succ]
        nlinarith [sqrt_three_sq_and_bounds.2.2.1, pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) n]
      · rw [pow_succ]
        nlinarith [ih (by omega : q₁ + 2 ≤ q₂) hq₂_lt hp_sub hq_sub,
          pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) n]

/-- The `j`-th level-`(k - 2)` sub-snowflake group `Ã_j` (ordered from left to right). -/
noncomputable def vonKochGroup (k : ℕ) (j : Fin (4 ^ (k - 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  vonKochPiece (vonKochWordOfNat (k - 2) j.1)
/-- The `i`-th level-`(k - 1)` sub-snowflake `A_{j, i + 1}` inside `vonKochGroup k j`. -/
noncomputable def vonKochSubpiece (k : ℕ) (j : Fin (4 ^ (k - 2))) (i : Fin 4) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  vonKochPiece (vonKochWordOfNat (k - 2) j.1 ++ [i])
/-- Every `vonKochSubpiece k j i` is contained in `vonKochGroup k j`. -/
theorem vonKochSubpiece_subset_vonKochGroup (k : ℕ) (j : Fin (4 ^ (k - 2))) (i : Fin 4) :
    vonKochSubpiece k j i ⊆ vonKochGroup k j := by
  rintro _ ⟨x, hx, rfl⟩
  rw [vonKochWordMap_append, vonKochWordMap_cons, vonKochWordMap_nil]
  exact ⟨vonKochMap i x, by rw [vonKochSnowflake_eq_iUnion]; exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩,
    rfl⟩
/-- Every `vonKochSubpiece k j i` is contained in `vonKochSnowflake`. -/
theorem vonKochSubpiece_subset_vonKochSnowflake (k : ℕ) (j : Fin (4 ^ (k - 2))) (i : Fin 4) :
    vonKochSubpiece k j i ⊆ vonKochSnowflake := vonKochPiece_subset_vonKochSnowflake _
/-- Every `vonKochSubpiece k j i` is compact. -/
theorem isCompact_vonKochSubpiece (k : ℕ) (j : Fin (4 ^ (k - 2))) (i : Fin 4) :
    IsCompact (vonKochSubpiece k j i) := isCompact_vonKochPiece _
/-- Every `vonKochGroup k j` is compact. -/
theorem isCompact_vonKochGroup (k : ℕ) (j : Fin (4 ^ (k - 2))) :
    IsCompact (vonKochGroup k j) := isCompact_vonKochPiece _
/-- Every `vonKochSubpiece k j i` is nonempty. -/
theorem vonKochSubpiece_nonempty (k : ℕ) (j : Fin (4 ^ (k - 2))) (i : Fin 4) :
    (vonKochSubpiece k j i).Nonempty := vonKochPiece_nonempty _

/-- Euclidean separation between `vonKochSubpiece k j 1` (`A_{j, 2}`) and `vonKochGroup k m`
(`Ã_m`) for all `3 ≤ k` and `j ≠ m`. -/
theorem dist_vonKochSubpiece_one_vonKochGroup_ge {k : ℕ} (hk : 3 ≤ k)
    {j m : Fin (4 ^ (k - 2))} (hjm : j ≠ m)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ vonKochSubpiece k j 1)
    (hq : q ∈ vonKochGroup k m) :
    Real.sqrt 3 / 2 * (3 : ℝ)⁻¹ ^ (k - 1) ≤ dist p q := by
  have hpT := vonKochPiece_subset_enclosingTriangle _ hp
  have hpG := vonKochPiece_subset_enclosingTriangle _
    (vonKochSubpiece_subset_vonKochGroup k j 1 hp)
  have hqT := vonKochPiece_subset_enclosingTriangle _ hq
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hsqrt_le : Real.sqrt 3 ≤ 3 := by linarith [sqrt_three_sq_and_bounds.2.2.2]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjm) with hlt | hgt
  · by_cases hm1 : m.1 = j.1 + 1
    · have hsep := adjacent_enclosingTriangle_sep_left (hm1 ▸ m.2) (by decide : (1 : Fin 4).1 < 3)
        hpT (by simpa [hm1] using hqT)
      rw [hk1, pow_succ]; linarith
    · have hsep := dist_enclosingTriangle_ge_of_add_two_le (k - 2) (by omega) m.2 hpG hqT
      rw [hk1, pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) (k - 2)]
  · by_cases hj1 : j.1 = m.1 + 1
    · have hsep := adjacent_enclosingTriangle_sep_right (hj1 ▸ j.2)
        (by decide : 0 < (1 : Fin 4).1) hqT (by simpa [hj1] using hpT)
      rw [dist_comm] at hsep; rw [hk1, pow_succ]; linarith
    · have hsep := dist_enclosingTriangle_ge_of_add_two_le (k - 2) (by omega) j.2 hqT hpG
      rw [dist_comm] at hsep; rw [hk1, pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) (k - 2)]

/-- Disjointness of `r`-ball hit sets `Γ_{A_{j, 2}}` and `Γ_{Ã_m}` when `3 ≤ k`,
`(3 : ℝ) ^ k * r < 1`, and `j ≠ m`. -/
theorem vonKochSubpiece_inter_vonKochGroup_eq_empty {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr₁ : (3 : ℝ) ^ k * r < 1) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    {j m : Fin (4 ^ (k - 2))} (hjm : j ≠ m) :
    {x ∈ Γ | (Metric.closedBall x r ∩ vonKochSubpiece k j 1).Nonempty} ∩
      {x ∈ Γ | (Metric.closedBall x r ∩ vonKochGroup k m).Nonempty} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨⟨_, ⟨p, ⟨hpx, hp⟩⟩⟩, ⟨_, ⟨q, ⟨hqx, hq⟩⟩⟩⟩
  have hsep := dist_vonKochSubpiece_one_vonKochGroup_ge hk hjm hp hq
  have hp_le : dist p x ≤ r := by simpa [dist_comm] using mem_closedBall.mp hpx
  have hq_le : dist x q ≤ r := by simpa [dist_comm] using mem_closedBall.mp hqx
  have htri : dist p q ≤ 2 * r := (dist_triangle p x q).trans (by linarith)
  set s := k - 1; have hk' : k = s + 1 := by omega
  have hmul' : (3 : ℝ) ^ s * (3 : ℝ)⁻¹ ^ s = 1 := by rw [← mul_pow]; norm_num
  have h3k : (3 : ℝ) ^ k * (Real.sqrt 3 / 2 * (3 : ℝ)⁻¹ ^ s) = 3 * Real.sqrt 3 / 2 := by
    rw [hk', pow_succ]; linear_combination (3 * Real.sqrt 3 / 2) * hmul'
  have hle : 3 * Real.sqrt 3 / 2 ≤ 2 * ((3 : ℝ) ^ k * r) := by
    calc
      3 * Real.sqrt 3 / 2 = (3 : ℝ) ^ k * (Real.sqrt 3 / 2 * (3 : ℝ)⁻¹ ^ s) := h3k.symm
      _ ≤ (3 : ℝ) ^ k * (2 * r) := mul_le_mul_of_nonneg_left (hsep.trans htri) (by positivity)
      _ = 2 * ((3 : ℝ) ^ k * r) := by ring
  have hsq1 : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-! ### Canonical continuous parametrization `vonKochCurve` and `log_4(3)`-bi-Hölder regularity -/

/-- Level-`k` piecewise-linear approximation `vonKochPoly k : ℝ → ℝ²` of the von Koch curve,
clamped to `(0, 0)` on `(-∞, 0]` and `(1, 0)` on `[1, ∞)`. -/
noncomputable def vonKochPoly : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => (max 0 (min 1 t)) • vonKochRight
  | k + 1, t =>
      if t ≤ 1 / 4 then vonKochMap 0 (vonKochPoly k (4 * t))
      else if t ≤ 2 / 4 then vonKochMap 1 (vonKochPoly k (4 * t - 1))
      else if t ≤ 3 / 4 then vonKochMap 2 (vonKochPoly k (4 * t - 2))
      else vonKochMap 3 (vonKochPoly k (4 * t - 3))
private theorem vonKochPoly_succ_eq (k : ℕ) (t : ℝ) :
    vonKochPoly (k + 1) t =
      if t ≤ 1 / 4 then vonKochMap 0 (vonKochPoly k (4 * t))
      else if t ≤ 2 / 4 then vonKochMap 1 (vonKochPoly k (4 * t - 1))
      else if t ≤ 3 / 4 then vonKochMap 2 (vonKochPoly k (4 * t - 2))
      else vonKochMap 3 (vonKochPoly k (4 * t - 3)) := by rfl
private theorem vonKochPoly_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) : vonKochPoly k t = 0 := by
  induction k generalizing t with
  | zero => simp [vonKochPoly, max_eq_left (min_le_of_right_le ht)]
  | succ k ih =>
    rw [vonKochPoly_succ_eq, ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim,
      ih (by linarith), vonKochMap_zero_zero]
private theorem vonKochPoly_of_one_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    vonKochPoly k t = vonKochRight := by
  induction k generalizing t with
  | zero => simp [vonKochPoly, min_eq_left ht]
  | succ k ih =>
    rw [vonKochPoly_succ_eq]; split_ifs <;> try linarith
    rw [ih (by linarith), vonKochMap_three_right]
private theorem vonKochPoly_succ_div_four (k : ℕ) (i : Fin 4) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    vonKochPoly (k + 1) (((i : ℝ) + s) / 4) = vonKochMap i (vonKochPoly k s) := by
  rcases hs with ⟨hs0, hs1⟩; rw [vonKochPoly_succ_eq]; fin_cases i <;> dsimp <;> push_cast
  · rw [zero_add, ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim]; congr 2; ring
  · split_ifs with h1 h2 h3 <;> try linarith
    · rw [show s = 0 by linarith, show 4 * ((1 + (0 : ℝ)) / 4) = 1 by ring,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_zero_right_eq_one_zero]
    · congr 2; ring
  · split_ifs with h1 h2 h3 <;> try linarith
    · rw [show s = 0 by linarith, show 4 * ((2 + (0 : ℝ)) / 4) - 1 = 1 by ring,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_one_right_eq_two_zero]
    · congr 2; ring
  · split_ifs with h1 h2 h3 <;> try linarith
    · rw [show s = 0 by linarith, show 4 * ((3 + (0 : ℝ)) / 4) - 2 = 1 by ring,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_two_right_eq_three_zero]
    · congr 2; ring
private theorem continuous_vonKochPoly (k : ℕ) : Continuous (vonKochPoly k) := by
  induction k with
  | zero =>
    exact (continuous_const.max (continuous_const.min continuous_id)).smul continuous_const
  | succ k ih =>
    have hc (i : Fin 4) (c : ℝ) : Continuous fun t : ℝ ↦
        vonKochMap i (vonKochPoly k (4 * t - c)) :=
      (continuous_vonKochMap i).comp
        (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))
    have hc0 : Continuous fun t : ℝ ↦ vonKochMap 0 (vonKochPoly k (4 * t)) := by simpa using hc 0 0
    have hc23 := Continuous.if_le (hc 2 2) (hc 3 3) continuous_id'
        (continuous_const : Continuous fun _ : ℝ ↦ (3 / 4 : ℝ)) fun t ht ↦ by
      rw [ht, show 4 * (3 / 4 : ℝ) - 2 = 1 by ring, show 4 * (3 / 4 : ℝ) - 3 = 0 by ring,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_two_right_eq_three_zero]
    have hc123 := Continuous.if_le (hc 1 1) hc23 continuous_id'
        (continuous_const : Continuous fun _ : ℝ ↦ (2 / 4 : ℝ)) fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim,
        show 4 * (2 / 4 : ℝ) - 1 = 1 by ring, show 4 * (2 / 4 : ℝ) - 2 = 0 by ring,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_one_right_eq_two_zero]
    exact Continuous.if_le hc0 hc123 continuous_id'
        (continuous_const : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ)) fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim,
        show 4 * (1 / 4 : ℝ) = 1 by ring, sub_self,
        vonKochPoly_of_one_le k le_rfl, vonKochPoly_of_nonpos k le_rfl,
        vonKochMap_zero_right_eq_one_zero]
private theorem vonKochPoly_mem_vonKochTriangle (k : ℕ) (t : ℝ) :
    vonKochPoly k t ∈ vonKochTriangle := by
  induction k generalizing t with
  | zero =>
    rw [vonKochPoly, mem_vonKochTriangle_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, vonKochRight_zero, vonKochRight_one, mul_zero,
      mul_one, add_zero]
    exact ⟨le_rfl, le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  | succ k ih =>
    rw [vonKochPoly_succ_eq]; split_ifs <;> exact vonKochMap_mem_vonKochTriangle _ (ih _)
private theorem dist_vonKochPoly_succ (k : ℕ) (t : ℝ) :
    dist (vonKochPoly (k + 1) t) (vonKochPoly k t) ≤ (1 / 3 : ℝ) ^ k := by
  induction k generalizing t with
  | zero =>
    simpa using dist_le_one_of_mem_vonKochTriangle (vonKochPoly_mem_vonKochTriangle 1 t)
      (vonKochPoly_mem_vonKochTriangle 0 t)
  | succ k ih =>
    rw [vonKochPoly_succ_eq (k + 1) t, vonKochPoly_succ_eq k t]
    split_ifs with h1 h2 h3 <;> rw [dist_vonKochMap, pow_succ'] <;>
      exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
private theorem dist_vonKochPoly_add (k d : ℕ) (t : ℝ) :
    dist (vonKochPoly k t) (vonKochPoly (d + k) t) ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
  induction d generalizing k with
  | zero => rw [zero_add, dist_self]; positivity
  | succ d ih =>
    calc
      dist (vonKochPoly k t) (vonKochPoly (d + 1 + k) t)
        = dist (vonKochPoly k t) (vonKochPoly (d + (k + 1)) t) := by
            rw [show d + 1 + k = d + (k + 1) by omega]
      _ ≤ dist (vonKochPoly k t) (vonKochPoly (k + 1) t) +
            dist (vonKochPoly (k + 1) t) (vonKochPoly (d + (k + 1)) t) := dist_triangle _ _ _
      _ ≤ (1 / 3 : ℝ) ^ k + (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (k + 1) := by
            rw [dist_comm (vonKochPoly k t)]
            exact add_le_add (dist_vonKochPoly_succ k t) (ih (k + 1))
      _ = (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ k := by rw [pow_succ]; ring

/-- Canonical continuous parametrization `vonKochCurve : ℝ → ℝ²` of the `1/3`-von Koch curve on
`[0, 1]`, defined as the uniform limit of `vonKochPoly k`. -/
noncomputable def vonKochCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  limUnder atTop (fun k ↦ vonKochPoly k t)
/-- Definitional unfolding of `vonKochCurve`. -/
theorem vonKochCurve_def (t : ℝ) :
    vonKochCurve t = limUnder atTop (fun k ↦ vonKochPoly k t) := by rfl
/-- Pointwise convergence of `vonKochPoly k t` to `vonKochCurve t`. -/
theorem tendsto_vonKochPoly (t : ℝ) :
    Tendsto (fun k ↦ vonKochPoly k t) atTop (𝓝 (vonKochCurve t)) := by
  refine (cauchySeq_of_le_geometric (1 / 3) 1 (by norm_num) fun k ↦ ?_).tendsto_limUnder
  rw [dist_comm, one_mul]; exact dist_vonKochPoly_succ k t
/-- Uniform convergence of `vonKochPoly` to `vonKochCurve`. -/
theorem tendstoUniformly_vonKochPoly : TendstoUniformly vonKochPoly vonKochCurve atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 3 : ℝ) ^ N < ε / 2 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk t ↦ ?_⟩
  have hlim : Tendsto (fun d ↦ dist (vonKochPoly k t) (vonKochPoly (d + k) t)) atTop
      (𝓝 (dist (vonKochPoly k t) (vonKochCurve t))) :=
    tendsto_const_nhds.dist ((tendsto_add_atTop_iff_nat k).mpr (tendsto_vonKochPoly t))
  have hle : dist (vonKochPoly k t) (vonKochCurve t) ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ k :=
    le_of_tendsto hlim (Filter.Eventually.of_forall fun d ↦ dist_vonKochPoly_add k d t)
  have hmono : (1 / 3 : ℝ) ^ k ≤ (1 / 3 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  rw [dist_comm]; linarith
/-- `vonKochCurve` is globally continuous. -/
theorem continuous_vonKochCurve : Continuous vonKochCurve :=
  tendstoUniformly_vonKochPoly.continuous
    (Filter.Eventually.of_forall continuous_vonKochPoly).frequently
@[simp] theorem vonKochCurve_zero : vonKochCurve 0 = 0 :=
  tendsto_nhds_unique (tendsto_vonKochPoly 0) (by simp [vonKochPoly_of_nonpos _ le_rfl])
@[simp] theorem vonKochCurve_one : vonKochCurve 1 = vonKochRight :=
  tendsto_nhds_unique (tendsto_vonKochPoly 1) (by simp [vonKochPoly_of_one_le _ le_rfl])

/-- Functional self-similarity of `vonKochCurve` on each quarter interval. -/
theorem vonKochCurve_div_four (i : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    vonKochCurve (((i : ℝ) + s) / 4) = vonKochMap i (vonKochCurve s) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_vonKochPoly (((i : ℝ) + s) / 4))
  have h2 := (continuous_vonKochMap i).continuousAt.tendsto.comp (tendsto_vonKochPoly s)
  simp_rw [vonKochPoly_succ_div_four _ i hs] at h1
  exact tendsto_nhds_unique h1 h2

private theorem vonKochCurve_subinterval (n j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    vonKochCurve (((j : ℝ) + s) / (4 : ℝ) ^ n) =
      vonKochWordMap (vonKochWordOfNat n j) (vonKochCurve s) ∨ 4 ^ n ≤ j := by
  induction n generalizing j s with
  | zero =>
    by_cases hj : j = 0
    · subst hj; left; simp [vonKochWordOfNat]
    · right; omega
  | succ n ih =>
    by_cases hj : j < 4 ^ (n + 1)
    · left; let q := j / 4; let r : Fin 4 := ⟨j % 4, Nat.mod_lt j (by positivity)⟩
      have hj_eq : (j : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast (Nat.div_add_mod j 4).symm
      have hs' : ((r : ℝ) + s) / 4 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) r.1],
         by have : (r : ℝ) ≤ 3 := by exact_mod_cast Nat.le_sub_one_of_lt r.2
            linarith [hs.2]⟩
      have harg : ((j : ℝ) + s) / (4 : ℝ) ^ (n + 1) =
          ((q : ℝ) + ((r : ℝ) + s) / 4) / (4 : ℝ) ^ n := by rw [hj_eq, pow_succ]; ring
      rcases ih q hs' with hrec | hge
      · rw [harg, hrec, vonKochCurve_div_four r hs]
        simp [vonKochWordOfNat, vonKochWordMap_append, r, q]
      · rw [pow_succ] at hj; omega
    · right; omega
private theorem subinterval_index_of_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < 4 ^ n ∧ (j : ℝ) / (4 : ℝ) ^ n ≤ t ∧ t ≤ ((j : ℝ) + 1) / (4 : ℝ) ^ n := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have ht0 : 0 ≤ t * (4 : ℝ) ^ n := mul_nonneg ht.1 h4pos.le
  rcases lt_or_ge t 1 with hlt | hge
  · refine ⟨⌊t * (4 : ℝ) ^ n⌋₊, ?_, (div_le_iff₀ h4pos).mpr (Nat.floor_le ht0),
        (le_div_iff₀ h4pos).mpr (Nat.lt_floor_add_one _).le⟩
    exact (Nat.floor_lt ht0).mpr (by exact_mod_cast mul_lt_of_lt_one_left h4pos hlt)
  · have ht1 : t = 1 := le_antisymm ht.2 hge; subst ht1
    have hpow_pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by positivity)
    refine ⟨4 ^ n - 1, Nat.sub_lt hpow_pos zero_lt_one,
      (div_le_one h4pos).mpr (by exact_mod_cast Nat.sub_le (4 ^ n) 1), ?_⟩
    rw [show ((4 ^ n - 1 : ℕ) : ℝ) + 1 = (4 : ℝ) ^ n by exact_mod_cast Nat.sub_add_cancel hpow_pos,
      div_self h4pos.ne']
private theorem vonKochCurve_mem_enclosingTriangle_of_subinterval {n j : ℕ} (hj : j < 4 ^ n)
    {t : ℝ} (ht1 : (j : ℝ) / (4 : ℝ) ^ n ≤ t) (ht2 : t ≤ ((j : ℝ) + 1) / (4 : ℝ) ^ n) :
    vonKochCurve t ∈ vonKochEnclosingTriangle (vonKochWordOfNat n j) := by
  let s : ℝ := t * (4 : ℝ) ^ n - (j : ℝ)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by have := (div_le_iff₀ h4pos).mp ht1; dsimp [s]; linarith,
     by have := (le_div_iff₀ h4pos).mp ht2; dsimp [s]; linarith⟩
  have ht_eq : t = ((j : ℝ) + s) / (4 : ℝ) ^ n := by dsimp [s]; field_simp [h4pos.ne']; ring
  rcases vonKochCurve_subinterval n j hs with heq | hge
  · rw [ht_eq, heq]
    exact ⟨vonKochCurve s, isCompact_vonKochTriangle.isClosed.mem_of_tendsto (tendsto_vonKochPoly s)
      (Filter.Eventually.of_forall fun k ↦ vonKochPoly_mem_vonKochTriangle k s), rfl⟩
  · omega

/-- The image of `[0, 1]` under `vonKochCurve` is `vonKochSnowflake`. -/
theorem image_vonKochCurve_Icc : vonKochCurve '' Set.Icc (0 : ℝ) 1 = vonKochSnowflake := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; refine mem_iInter.mpr fun k ↦ ?_
    obtain ⟨j, hj, hlo, hhi⟩ := subinterval_index_of_mem_Icc k ht
    have hmem := vonKochEnclosingTriangle_subset_vonKochApprox (vonKochWordOfNat k j)
      (vonKochCurve_mem_enclosingTriangle_of_subinterval hj hlo hhi)
    rwa [length_vonKochWordOfNat] at hmem
  · intro y hy
    have hclosed : IsClosed (vonKochCurve '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image continuous_vonKochCurve).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (3 : ℝ)⁻¹ ^ n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
    have hy_union := hy; rw [vonKochSnowflake_eq_iUnion_vonKochPiece n] at hy_union
    rcases mem_iUnion.mp hy_union with ⟨j, z, hz, rfl⟩
    let t : ℝ := (j.1 : ℝ) / (4 : ℝ) ^ n
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast j.2.le)⟩
    refine ⟨vonKochCurve t, ⟨t, ht, rfl⟩, ?_⟩
    have hcurve_t : vonKochCurve t = vonKochWordMap (vonKochWordOfNat n j.1) 0 := by
      rcases vonKochCurve_subinterval n j.1 (left_mem_Icc.mpr zero_le_one) with heq | hge
      · simpa [t] using heq
      · exact absurd j.2 (not_lt.mpr hge)
    rw [hcurve_t, dist_vonKochWordMap, length_vonKochWordOfNat]
    exact (mul_le_of_le_one_right (by positivity)
      (dist_le_one_of_mem_vonKochTriangle (vonKochSnowflake_subset_vonKochTriangle hz)
        zero_mem_vonKochTriangle)).trans_lt hn

private theorem logb_four_three_bounds : 0 < Real.logb 4 3 ∧ Real.logb 4 3 < 1 := by
  refine ⟨Real.logb_pos (by norm_num) (by norm_num), ?_⟩
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_one]; norm_num
private theorem inv_four_pow_rpow_logb (n : ℕ) :
    ((4 : ℝ)⁻¹ ^ n) ^ Real.logb 4 3 = (3 : ℝ)⁻¹ ^ n := by
  have h4 : (4 : ℝ) ^ Real.logb 4 3 = 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.inv_rpow (by positivity), h4, Real.rpow_natCast]
private theorem exists_four_inv_pow_bounds {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    ∃ k : ℕ, (4 : ℝ)⁻¹ ^ (k + 1) < d ∧ d ≤ (4 : ℝ)⁻¹ ^ k := by
  let u := -Real.logb 4 d
  have hu0 : 0 ≤ u := Left.nonneg_neg_iff.mpr (Real.logb_nonpos (by norm_num) hd0.le hd1)
  have hd_eq : (4 : ℝ) ^ (-u) = d := by
    change (4 : ℝ) ^ (-(-Real.logb 4 d)) = d
    rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hd0]
  refine ⟨⌊u⌋₊, ?_, ?_⟩
  · have hr1 : (4 : ℝ) ^ (-((⌊u⌋₊ : ℝ) + 1)) < d :=
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (by linarith [Nat.lt_floor_add_one u])).trans_eq hd_eq
    have heq1 : (4 : ℝ) ^ (-((⌊u⌋₊ : ℝ) + 1)) = (4 : ℝ)⁻¹ ^ (⌊u⌋₊ + 1) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      exact_mod_cast Real.rpow_natCast (4 : ℝ)⁻¹ (⌊u⌋₊ + 1)
    rwa [← heq1]
  · have hr2 : d ≤ (4 : ℝ) ^ (-(⌊u⌋₊ : ℝ)) :=
      hd_eq.symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.floor_le hu0]))
    have heq2 : (4 : ℝ) ^ (-(⌊u⌋₊ : ℝ)) = (4 : ℝ)⁻¹ ^ ⌊u⌋₊ := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), Real.rpow_natCast]
    rwa [← heq2]

/-- Explicit `log_4(3)`-bi-Hölder regularity of `vonKochCurve` on `[0, 1]` with constant `16`. -/
theorem isBiHolderCurveWith_sixteen_vonKochCurve :
    IsBiHolderCurveWith (Real.logb 4 3) (Real.logb 4 3) 16 vonKochCurve := by
  obtain ⟨hα0, hα1⟩ := logb_four_three_bounds
  rw [isBiHolderCurveWith_iff]; refine ⟨hα0, le_rfl, by norm_num, ?_⟩
  have hpair {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x < y) :
      (16 : ℝ)⁻¹ * (y - x) ^ Real.logb 4 3 ≤ dist (vonKochCurve x) (vonKochCurve y) ∧
        dist (vonKochCurve x) (vonKochCurve y) ≤ 16 * (y - x) ^ Real.logb 4 3 := by
    have hd_pos : 0 < y - x := sub_pos.mpr hxy
    have hd_le : y - x ≤ 1 := by linarith [hx.1, hy.2]
    constructor
    · obtain ⟨m, hm1, hm2⟩ := exists_four_inv_pow_bounds (d := (y - x) / 2)
        (by positivity) (by linarith)
      let n := m + 1
      obtain ⟨j₁, hj₁_lt, hj₁_lo, hj₁_hi⟩ := subinterval_index_of_mem_Icc n hx
      obtain ⟨j₂, hj₂_lt, hj₂_lo, hj₂_hi⟩ := subinterval_index_of_mem_Icc n hy
      have hj12 : j₁ + 2 ≤ j₂ := by
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have hgap : 2 / (4 : ℝ) ^ n < y - x := by
          have hm1' : ((4 : ℝ) ^ n)⁻¹ < (y - x) / 2 := by rw [← inv_pow]; exact hm1
          rw [div_eq_mul_inv]; linarith
        have hsp : ((j₁ : ℝ) + 2) / (4 : ℝ) ^ n = (j₁ : ℝ) / (4 : ℝ) ^ n + 2 / (4 : ℝ) ^ n := by
          ring
        have hineq : ((j₁ : ℝ) + 2) / (4 : ℝ) ^ n < ((j₂ : ℝ) + 1) / (4 : ℝ) ^ n := by linarith
        have hlt_nat : j₁ + 2 < j₂ + 1 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right h4pos).mp hineq
        omega
      have hdist_ge := dist_enclosingTriangle_ge_of_add_two_le n hj12 hj₂_lt
        (vonKochCurve_mem_enclosingTriangle_of_subinterval hj₁_lt hj₁_lo hj₁_hi)
        (vonKochCurve_mem_enclosingTriangle_of_subinterval hj₂_lt hj₂_lo hj₂_hi)
      have hd_upper : y - x ≤ 8 * (4 : ℝ)⁻¹ ^ n := by dsimp [n]; rw [pow_succ]; linarith
      have hrpow_le : (y - x) ^ Real.logb 4 3 ≤ 8 * (3 : ℝ)⁻¹ ^ n := by
        calc
          (y - x) ^ Real.logb 4 3 ≤ (8 * (4 : ℝ)⁻¹ ^ n) ^ Real.logb 4 3 :=
            Real.rpow_le_rpow hd_pos.le hd_upper hα0.le
          _ = (8 : ℝ) ^ Real.logb 4 3 * (3 : ℝ)⁻¹ ^ n := by
            rw [Real.mul_rpow (by norm_num) (by positivity), inv_four_pow_rpow_logb]
          _ ≤ 8 * (3 : ℝ)⁻¹ ^ n := by
            have h8 := Real.rpow_le_rpow_of_exponent_le (x := (8 : ℝ)) (by norm_num) hα1.le
            rw [Real.rpow_one] at h8; exact mul_le_mul_of_nonneg_right h8 (by positivity)
      linarith
    · obtain ⟨k, hk1, hk2⟩ := exists_four_inv_pow_bounds hd_pos hd_le
      obtain ⟨j₁, hj₁_lt, hj₁_lo, hj₁_hi⟩ := subinterval_index_of_mem_Icc k hx
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hdiam_sub {j : ℕ} (hj : j < 4 ^ k) {a b : ℝ}
          (ha1 : (j : ℝ) / (4 : ℝ) ^ k ≤ a) (ha2 : a ≤ ((j : ℝ) + 1) / (4 : ℝ) ^ k)
          (hb1 : (j : ℝ) / (4 : ℝ) ^ k ≤ b) (hb2 : b ≤ ((j : ℝ) + 1) / (4 : ℝ) ^ k) :
          dist (vonKochCurve a) (vonKochCurve b) ≤ (3 : ℝ)⁻¹ ^ k := by
        obtain ⟨pa, hpa, ha_eq⟩ := vonKochCurve_mem_enclosingTriangle_of_subinterval hj ha1 ha2
        obtain ⟨pb, hpb, hb_eq⟩ := vonKochCurve_mem_enclosingTriangle_of_subinterval hj hb1 hb2
        rw [← ha_eq, ← hb_eq, dist_vonKochWordMap, length_vonKochWordOfNat]
        exact mul_le_of_le_one_right (by positivity) (dist_le_one_of_mem_vonKochTriangle hpa hpb)
      have hdist_le : dist (vonKochCurve x) (vonKochCurve y) ≤ 2 * (3 : ℝ)⁻¹ ^ k := by
        rcases le_or_gt y (((j₁ : ℝ) + 1) / (4 : ℝ) ^ k) with hy_in | hy_gt
        · linarith [hdiam_sub hj₁_lt hj₁_lo hj₁_hi (hj₁_lo.trans hxy.le) hy_in,
            pow_nonneg (by positivity : (0 : ℝ) ≤ 3⁻¹) k]
        · have hj₁_succ_lt : j₁ + 1 < 4 ^ k := by
            exact_mod_cast (div_lt_one h4pos).mp (hy_gt.trans_le hy.2)
          have hy_hi : y ≤ (((j₁ + 1 : ℕ) : ℝ) + 1) / (4 : ℝ) ^ k := by
            have hk2' : y - x ≤ 1 / (4 : ℝ) ^ k := by rwa [inv_pow, inv_eq_one_div] at hk2
            push_cast
            exact (show y = x + (y - x) by ring).trans_le
              ((add_le_add hj₁_hi hk2').trans_eq (by ring))
          let mid := ((j₁ : ℝ) + 1) / (4 : ℝ) ^ k
          have h1 := hdiam_sub hj₁_lt hj₁_lo hj₁_hi
            ((div_le_div_iff_of_pos_right h4pos).mpr (by linarith)) le_rfl
          have h2 := hdiam_sub hj₁_succ_lt (by push_cast; exact le_rfl)
            ((div_le_div_iff_of_pos_right h4pos).mpr (by push_cast; linarith))
            (by push_cast; exact hy_gt.le) hy_hi
          linarith [dist_triangle (vonKochCurve x) (vonKochCurve mid) (vonKochCurve y)]
      have hrpow_ge : (3 : ℝ)⁻¹ ^ (k + 1) ≤ (y - x) ^ Real.logb 4 3 := by
        rw [← inv_four_pow_rpow_logb (k + 1)]
        exact Real.rpow_le_rpow (by positivity) hk1.le hα0.le
      rw [pow_succ] at hrpow_ge; linarith [show 0 ≤ (y - x) ^ Real.logb 4 3 by positivity]
  intro x hx y hy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]; exact hpair hx hy hlt
  · simp [Real.zero_rpow hα0.ne']
  · rw [abs_of_pos (sub_pos.mpr hgt), dist_comm]; exact hpair hy hx hgt

/-- `vonKochCurve` is a `log_4(3)`-bi-Hölder curve on `[0, 1]`. -/
theorem isBiHolderCurveWith_vonKochCurve :
    ∃ C ≥ 1, IsBiHolderCurveWith (Real.logb 4 3) (Real.logb 4 3) C vonKochCurve :=
  ⟨16, by norm_num, isBiHolderCurveWith_sixteen_vonKochCurve⟩

end Papers.arxiv_2309_08055
