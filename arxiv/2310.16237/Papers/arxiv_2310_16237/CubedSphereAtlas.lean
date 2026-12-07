module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TangentialCalculus.SurfaceModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Six-Patch Cubed-Sphere $C^2$ Surface Atlas on $\mathbb{S}_a^2$

This module constructs the orientation-preserving six-patch gnomonic and equi-angular cubed-sphere
charts on the two-sphere $\mathbb{S}_a^2 = \{x \in \mathbb{R}^3 \mid x \cdot x = a^2\}$ of radius
$a > 0$, proves the closed-form outward normal cross-product identity, verifies global injectivity,
open-patch disjointness, closed-patch covering, and 12-edge seam conormal cancellation, and
instantiates `TangentialCalculus.C2SurfaceAtlas` and `TangentialCalculus.IsCompactOrientedC2Surface`
on $\mathbb{S}_a^2$.

## Main declarations

* `Papers.arxiv_2310_16237.sphereSurface`: two-sphere $\{x : \mathrm{Fin}\,3 \to \mathbb{R} \mid
  x \cdot x = a^2\}$ of radius $a$, with compactness, nonemptiness, and Hausdorff measure bounds.
* `Papers.arxiv_2310_16237.cubeFaceVec`, `Papers.arxiv_2310_16237.gnomonicScale`,
  `Papers.arxiv_2310_16237.gnomonicChart`, `Papers.arxiv_2310_16237.gnomonicInv`:
  positive-axis 6-face gnomonic cubed-sphere parametrization and global left/hemisphere inverse.
* `Papers.arxiv_2310_16237.normalCross_gnomonicChart`,
  `Papers.arxiv_2310_16237.norm_normalCross_gnomonicChart`,
  `Papers.arxiv_2310_16237.sphereUnitNormal_gnomonicChart`: closed-form radial normal cross
  product, Jacobian area element, and outward unit normal compatibility.
* `Papers.arxiv_2310_16237.cubedSphereSeam`, `Papers.arxiv_2310_16237.cubedSphereAtlas`,
  `Papers.arxiv_2310_16237.isCompactOrientedC2Surface_sphere`: 12-edge seam involution, explicit
  6-patch `C2SurfaceAtlas`, and `IsCompactOrientedC2Surface` theorem on `sphereSurface a`.
* `Papers.arxiv_2310_16237.equiangularChart`, `Papers.arxiv_2310_16237.equiangularInv`:
  equi-angular cubed-sphere charts on $(-\pi/2, \pi/2)^2$ and $[-\pi/4, \pi/4]^2$.

## Source correspondence

* Section 2 (spherical manifold $\Omega = \mathbb{S}_a^2$ without boundary) and Section 5 (6-panel
  equi-angular cubed-sphere geometry on the sphere of radius $a > 0$) of `arXiv:2310.16237v3`,
  proved under standard Lean axioms.
-/

public section

open Function Matrix MeasureTheory Measure ParametricSurface Set TangentialCalculus WithLp
open scoped ENNReal InnerProductSpace Matrix Topology

noncomputable section

namespace Papers.arxiv_2310_16237

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sphere surface $\mathbb{S}_a^2$ and extrinsic geometry -/

/-- The 2-sphere $\{x : \mathrm{Fin}\,3 \to \mathbb{R} \mid x \cdot x = a^2\}$ of radius $a$. -/
@[expose] def sphereSurface (a : ℝ) : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | dotProduct x x = a ^ 2}
theorem sphereSurface_def (a : ℝ) :
    sphereSurface a = {x : Fin 3 → ℝ | dotProduct x x = a ^ 2}  := by rfl
@[simp, grind =] theorem mem_sphereSurface_iff {a : ℝ} {x : Fin 3 → ℝ} :
    x ∈ sphereSurface a ↔ dotProduct x x = a ^ 2  := by rfl
/-- `sphereSurface a` is nonempty for every `a : ℝ`, witnessed by `(a, 0, 0)`. -/
theorem sphereSurface_nonempty {a : ℝ} : (sphereSurface a).Nonempty :=
  ⟨![a, 0, 0], by simp [sphereSurface_def, dotProduct, Fin.sum_univ_three, sq]⟩
@[simp] theorem sphereSurface_neg (a : ℝ) : sphereSurface (-a) = sphereSurface a := by
  ext x; simp [mem_sphereSurface_iff]
@[simp] theorem sphereSurface_abs (a : ℝ) : sphereSurface |a| = sphereSurface a := by
  ext x; simp [mem_sphereSurface_iff]
@[simp] theorem sphereSurface_zero : sphereSurface 0 = ({0} : Set (Fin 3 → ℝ)) := by
  ext x; simp [mem_sphereSurface_iff, dotProduct_self_eq_zero]
/-- `sphereSurface a` is a closed subset of `Fin 3 → ℝ`. -/
theorem isClosed_sphereSurface (a : ℝ) : IsClosed (sphereSurface a) := by
  have hfn : (fun x : Fin 3 → ℝ ↦ dotProduct x x) =
      (((fun x ↦ x 0) * fun x ↦ x 0) + ((fun x ↦ x 1) * fun x ↦ x 1)) +
        ((fun x ↦ x 2) * fun x ↦ x 2) := by ext x; simp [dotProduct, Fin.sum_univ_three]
  have hcont : Continuous (fun x : Fin 3 → ℝ ↦ dotProduct x x) := by
    rw [hfn]
    exact (((continuous_apply 0).mul (continuous_apply 0)).add
      ((continuous_apply 1).mul (continuous_apply 1))).add
      ((continuous_apply 2).mul (continuous_apply 2))
  exact isClosed_eq hcont continuous_const
/-- `sphereSurface a` is bounded in `Fin 3 → ℝ`. -/
theorem isBounded_sphereSurface (a : ℝ) : Bornology.IsBounded (sphereSurface a) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|a|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg a)]
  intro k; rw [Real.norm_eq_abs]
  have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx
  have hsq : x k ^ 2 ≤ |a| ^ 2 := by
    rw [sq_abs]; fin_cases k <;> dsimp <;>
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (abs_nonneg a))
/-- `sphereSurface a` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_sphereSurface (a : ℝ) : IsCompact (sphereSurface a) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_sphereSurface a) (isBounded_sphereSurface a)
/-- `sphereSurface a` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_sphereSurface (a : ℝ) : MeasurableSet (sphereSurface a) :=
  (isClosed_sphereSurface a).measurableSet
/-- Every point on `sphereSurface a` with `a ≠ 0` is nonzero. -/
theorem ne_zero_of_mem_sphereSurface {a : ℝ} (ha : a ≠ 0) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : x ≠ 0 := by
  rintro rfl; exact pow_ne_zero 2 ha (by simpa [mem_sphereSurface_iff] using hx.symm)
/-- On `sphereSurface a` (`0 ≤ a`), the Euclidean length `√(x ⬝ᵥ x)` equals `a`. -/
theorem sqrt_dotProduct_of_mem_sphereSurface {a : ℝ} (ha : 0 ≤ a) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : Real.sqrt (dotProduct x x) = a := by rw [hx, Real.sqrt_sq ha]
/-- On `sphereSurface a` (`0 < a`), `sphereUnitNormal x = a⁻¹ • x`. -/
theorem sphereUnitNormal_of_mem_sphereSurface {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : sphereUnitNormal x = a⁻¹ • x := by
  rw [sphereUnitNormal_def, implicitUnitNormal_def, sqrt_dotProduct_of_mem_sphereSurface ha.le hx]
/-- On `sphereSurface a` (`0 < a`), `weingartenMap sphereUnitNormal x = a⁻¹ • tangentProj ...`. -/
theorem weingartenMap_sphereUnitNormal_of_mem_sphereSurface {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) :
    weingartenMap sphereUnitNormal x = a⁻¹ • tangentProj (sphereUnitNormal x) := by
  rw [weingartenMap_sphereUnitNormal (ne_zero_of_mem_sphereSurface ha.ne' hx),
    sqrt_dotProduct_of_mem_sphereSurface ha.le hx]
/-- On `sphereSurface a` (`0 < a`), the mean curvature of `sphereUnitNormal` equals `2 / a`. -/
theorem meanCurvature_sphereUnitNormal_of_mem_sphereSurface {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : meanCurvature sphereUnitNormal x = 2 / a := by
  have hunit := isUnitNormal_sphereUnitNormal (ne_zero_of_mem_sphereSurface ha.ne' hx)
  rw [meanCurvature_def, weingartenMap_sphereUnitNormal_of_mem_sphereSurface ha hx,
    Matrix.trace_smul, trace_tangentProj_eq_two hunit, smul_eq_mul, inv_mul_eq_div]

/-! ### 2. Positive-axis cube face vectors, gnomonic charts, and global inverse -/

/-- Orientation-preserving positive-axis tangent-cube vector on face `i : Fin 6`:
`0` (`+X`): `(1, ξ₀, ξ₁)`, `1` (`-X`): `(-1, ξ₁, ξ₀)`, `2` (`+Y`): `(ξ₁, 1, ξ₀)`,
`3` (`-Y`): `(ξ₀, -1, ξ₁)`, `4` (`+Z`): `(ξ₀, ξ₁, 1)`, `5` (`-Z`): `(ξ₁, ξ₀, -1)`. -/
def cubeFaceVec (i : Fin 6) (ξ₀ ξ₁ : ℝ) : Fin 3 → ℝ :=
  match i with
  | 0 => ![1, ξ₀, ξ₁] | 1 => ![-1, ξ₁, ξ₀] | 2 => ![ξ₁, 1, ξ₀]
  | 3 => ![ξ₀, -1, ξ₁] | 4 => ![ξ₀, ξ₁, 1] | 5 => ![ξ₁, ξ₀, -1]
theorem cubeFaceVec_def (i : Fin 6) (ξ₀ ξ₁ : ℝ) :
    cubeFaceVec i ξ₀ ξ₁ =
      match i with
      | 0 => ![1, ξ₀, ξ₁] | 1 => ![-1, ξ₁, ξ₀] | 2 => ![ξ₁, 1, ξ₀]
      | 3 => ![ξ₀, -1, ξ₁] | 4 => ![ξ₀, ξ₁, 1] | 5 => ![ξ₁, ξ₀, -1]  := by rfl
@[simp] theorem cubeFaceVec_zero (ξ₀ ξ₁ : ℝ) : cubeFaceVec 0 ξ₀ ξ₁ = ![1, ξ₀, ξ₁]  := by rfl
@[simp] theorem cubeFaceVec_one (ξ₀ ξ₁ : ℝ) : cubeFaceVec 1 ξ₀ ξ₁ = ![-1, ξ₁, ξ₀]  := by rfl
@[simp] theorem cubeFaceVec_two (ξ₀ ξ₁ : ℝ) : cubeFaceVec 2 ξ₀ ξ₁ = ![ξ₁, 1, ξ₀]  := by rfl
@[simp] theorem cubeFaceVec_three (ξ₀ ξ₁ : ℝ) : cubeFaceVec 3 ξ₀ ξ₁ = ![ξ₀, -1, ξ₁]  := by rfl
@[simp] theorem cubeFaceVec_four (ξ₀ ξ₁ : ℝ) : cubeFaceVec 4 ξ₀ ξ₁ = ![ξ₀, ξ₁, 1]  := by rfl
@[simp] theorem cubeFaceVec_five (ξ₀ ξ₁ : ℝ) : cubeFaceVec 5 ξ₀ ξ₁ = ![ξ₁, ξ₀, -1]  := by rfl
/-- Constant coordinate basis vectors `∂_α (cubeFaceVec i)` of tangent-cube face `i : Fin 6`. -/
def cubeFaceDir (i : Fin 6) (α : Fin 2) : Fin 3 → ℝ :=
  match i, α with
  | 0, 0 => ![0, 1, 0] | 0, 1 => ![0, 0, 1] | 1, 0 => ![0, 0, 1] | 1, 1 => ![0, 1, 0]
  | 2, 0 => ![0, 0, 1] | 2, 1 => ![1, 0, 0] | 3, 0 => ![1, 0, 0] | 3, 1 => ![0, 0, 1]
  | 4, 0 => ![1, 0, 0] | 4, 1 => ![0, 1, 0] | 5, 0 => ![0, 1, 0] | 5, 1 => ![1, 0, 0]
theorem cubeFaceDir_def (i : Fin 6) (α : Fin 2) :
    cubeFaceDir i α =
      match i, α with
      | 0, 0 => ![0, 1, 0] | 0, 1 => ![0, 0, 1] | 1, 0 => ![0, 0, 1] | 1, 1 => ![0, 1, 0]
      | 2, 0 => ![0, 0, 1] | 2, 1 => ![1, 0, 0] | 3, 0 => ![1, 0, 0] | 3, 1 => ![0, 0, 1]
      | 4, 0 => ![1, 0, 0] | 4, 1 => ![0, 1, 0] | 5, 0 => ![0, 1, 0] | 5, 1 => ![1, 0, 0]  := by rfl
/-- Squared Euclidean norm of `cubeFaceVec i ξ₀ ξ₁` equals `1 + ξ₀ ^ 2 + ξ₁ ^ 2` on every face. -/
@[simp] theorem dotProduct_cubeFaceVec_self (i : Fin 6) (ξ₀ ξ₁ : ℝ) :
    dotProduct (cubeFaceVec i ξ₀ ξ₁) (cubeFaceVec i ξ₀ ξ₁) = 1 + ξ₀ ^ 2 + ξ₁ ^ 2 := by
  fin_cases i <;> simp [cubeFaceVec, dotProduct, Fin.sum_univ_three] <;> ring
private lemma one_add_sq_add_sq_pos (ξ₀ ξ₁ : ℝ) : 0 < 1 + ξ₀ ^ 2 + ξ₁ ^ 2 := by
  nlinarith [sq_nonneg ξ₀, sq_nonneg ξ₁]
private lemma sqrt_one_add_sq_add_sq_pos (ξ₀ ξ₁ : ℝ) : 0 < Real.sqrt (1 + ξ₀ ^ 2 + ξ₁ ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_add_sq_pos ξ₀ ξ₁)
/-- Radial gnomonic projection factor `a / √(1 + ξ₀² + ξ₁²)`. -/
def gnomonicScale (a ξ₀ ξ₁ : ℝ) : ℝ := a / Real.sqrt (1 + ξ₀ ^ 2 + ξ₁ ^ 2)
theorem gnomonicScale_def (a ξ₀ ξ₁ : ℝ) :
    gnomonicScale a ξ₀ ξ₁ = a / Real.sqrt (1 + ξ₀ ^ 2 + ξ₁ ^ 2)  := by rfl
theorem gnomonicScale_pos {a : ℝ} (ha : 0 < a) (ξ₀ ξ₁ : ℝ) : 0 < gnomonicScale a ξ₀ ξ₁ :=
  div_pos ha (sqrt_one_add_sq_add_sq_pos ξ₀ ξ₁)
theorem gnomonicScale_ne_zero {a : ℝ} (ha : a ≠ 0) (ξ₀ ξ₁ : ℝ) : gnomonicScale a ξ₀ ξ₁ ≠ 0 :=
  div_ne_zero ha (sqrt_one_add_sq_add_sq_pos ξ₀ ξ₁).ne'
/-- Six-face gnomonic cubed-sphere chart `ℝ² → ℝ³` projecting `cubeFaceVec i (ξ 0) (ξ 1)` onto the
sphere of radius `a`. -/
def gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) : ℝ³ :=
  toLp 2 (gnomonicScale a (ξ 0) (ξ 1) • cubeFaceVec i (ξ 0) (ξ 1))
theorem gnomonicChart_def (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    gnomonicChart a i ξ = toLp 2 (gnomonicScale a (ξ 0) (ξ 1) • cubeFaceVec i (ξ 0) (ξ 1))  := by
  rfl
theorem gnomonicChart_ofLp (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    (gnomonicChart a i ξ).ofLp = gnomonicScale a (ξ 0) (ξ 1) • cubeFaceVec i (ξ 0) (ξ 1)  := by rfl
/-- Every point in the image of `gnomonicChart a i` lies on `sphereSurface a`. -/
theorem gnomonicChart_mem_sphereSurface (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    (gnomonicChart a i ξ).ofLp ∈ sphereSurface a := by
  have hpos : 0 < 1 + ξ 0 ^ 2 + ξ 1 ^ 2 := one_add_sq_add_sq_pos (ξ 0) (ξ 1)
  rw [mem_sphereSurface_iff, gnomonicChart_ofLp, smul_dotProduct, dotProduct_smul,
    dotProduct_cubeFaceVec_self, smul_eq_mul, smul_eq_mul, gnomonicScale_def]
  calc
    a / Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2) *
        (a / Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2) * (1 + ξ 0 ^ 2 + ξ 1 ^ 2))
      = a ^ 2 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * (1 + ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
    _ = a ^ 2 / (1 + ξ 0 ^ 2 + ξ 1 ^ 2) * (1 + ξ 0 ^ 2 + ξ 1 ^ 2) := by rw [Real.sq_sqrt hpos.le]
    _ = a ^ 2 := div_mul_cancel₀ _ hpos.ne'
/-- Euclidean norm of `gnomonicChart a i ξ` equals `|a|`. -/
theorem norm_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) : ‖gnomonicChart a i ξ‖ = |a| := by
  refine sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    sq_abs, gnomonicChart_mem_sphereSurface a i ξ]
/-- Explicit gnomonic inverse map recovering `(ξ₀, ξ₁)` from ambient coordinates `x : Fin 3 → ℝ`. -/
def gnomonicInv (i : Fin 6) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  match i with
  | 0 => ![x 1 / x 0, x 2 / x 0] | 1 => ![x 2 / (-x 0), x 1 / (-x 0)]
  | 2 => ![x 2 / x 1, x 0 / x 1] | 3 => ![x 0 / (-x 1), x 2 / (-x 1)]
  | 4 => ![x 0 / x 2, x 1 / x 2] | 5 => ![x 1 / (-x 2), x 0 / (-x 2)]
theorem gnomonicInv_def (i : Fin 6) (x : Fin 3 → ℝ) :
    gnomonicInv i x =
      match i with
      | 0 => ![x 1 / x 0, x 2 / x 0] | 1 => ![x 2 / (-x 0), x 1 / (-x 0)]
      | 2 => ![x 2 / x 1, x 0 / x 1] | 3 => ![x 0 / (-x 1), x 2 / (-x 1)]
      | 4 => ![x 0 / x 2, x 1 / x 2] | 5 => ![x 1 / (-x 2), x 0 / (-x 2)]  := by rfl
@[simp] theorem gnomonicInv_zero (x : Fin 3 → ℝ) : gnomonicInv 0 x = ![x 1 / x 0, x 2 / x 0]  := by
  rfl
@[simp] theorem gnomonicInv_one (x : Fin 3 → ℝ) :
    gnomonicInv 1 x = ![x 2 / (-x 0), x 1 / (-x 0)]  := by rfl
@[simp] theorem gnomonicInv_two (x : Fin 3 → ℝ) : gnomonicInv 2 x = ![x 2 / x 1, x 0 / x 1]  := by
  rfl
@[simp] theorem gnomonicInv_three (x : Fin 3 → ℝ) :
    gnomonicInv 3 x = ![x 0 / (-x 1), x 2 / (-x 1)]  := by rfl
@[simp] theorem gnomonicInv_four (x : Fin 3 → ℝ) : gnomonicInv 4 x = ![x 0 / x 2, x 1 / x 2]  := by
  rfl
@[simp] theorem gnomonicInv_five (x : Fin 3 → ℝ) :
    gnomonicInv 5 x = ![x 1 / (-x 2), x 0 / (-x 2)]  := by rfl
/-- Global left-inverse identity: `gnomonicInv i (gnomonicChart a i ξ).ofLp = ξ.ofLp` (`0 < a`). -/
@[simp] theorem gnomonicInv_gnomonicChart {a : ℝ} (ha : 0 < a) (i : Fin 6) (ξ : ℝ²) :
    gnomonicInv i (gnomonicChart a i ξ).ofLp = ξ.ofLp := by
  have hs : gnomonicScale a (ξ 0) (ξ 1) ≠ 0 := gnomonicScale_ne_zero ha.ne' (ξ 0) (ξ 1)
  fin_cases i <;> ext α <;> fin_cases α <;>
    simp [gnomonicChart_ofLp, cubeFaceVec, gnomonicInv] <;> field_simp [hs]
/-- Global injectivity of `gnomonicChart a i` on all of `ℝ²` whenever `0 < a`. -/
theorem injective_gnomonicChart {a : ℝ} (ha : 0 < a) (i : Fin 6) :
    Injective (gnomonicChart a i) := by
  intro ξ₁ ξ₂ heq
  have hinv := congrArg (fun v : ℝ³ ↦ gnomonicInv i v.ofLp) heq
  rw [gnomonicInv_gnomonicChart ha, gnomonicInv_gnomonicChart ha] at hinv
  exact WithLp.ofLp_injective 2 hinv
/-- `gnomonicChart a i` is injective on every subset `S ⊆ ℝ²` whenever `0 < a`. -/
theorem injOn_gnomonicChart {a : ℝ} (ha : 0 < a) (i : Fin 6) (S : Set ℝ²) :
    InjOn (gnomonicChart a i) S := (injective_gnomonicChart ha i).injOn
/-- Signed outward principal coordinate `x_k` or `-x_k` associated with cube face `i : Fin 6`. -/
def cubeFaceCoord (i : Fin 6) (x : Fin 3 → ℝ) : ℝ :=
  match i with | 0 => x 0 | 1 => -x 0 | 2 => x 1 | 3 => -x 1 | 4 => x 2 | 5 => -x 2
theorem cubeFaceCoord_def (i : Fin 6) (x : Fin 3 → ℝ) :
    cubeFaceCoord i x =
      match i with | 0 => x 0 | 1 => -x 0 | 2 => x 1 | 3 => -x 1 | 4 => x 2 | 5 => -x 2  := by rfl
@[simp] theorem cubeFaceCoord_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    cubeFaceCoord i (gnomonicChart a i ξ).ofLp = gnomonicScale a (ξ 0) (ξ 1) := by
  fin_cases i <;> simp [cubeFaceCoord, gnomonicChart_ofLp, cubeFaceVec]
/-- Rescaling identity reconstructing `x` from `gnomonicInv i x` when `cubeFaceCoord i x ≠ 0`. -/
theorem cubeFaceVec_gnomonicInv {i : Fin 6} {x : Fin 3 → ℝ} (hd : cubeFaceCoord i x ≠ 0) :
    cubeFaceVec i (gnomonicInv i x 0) (gnomonicInv i x 1) = (cubeFaceCoord i x)⁻¹ • x := by
  fin_cases i <;> simp [cubeFaceCoord] at hd <;> ext k <;> fin_cases k <;>
    simp [cubeFaceVec, gnomonicInv, cubeFaceCoord] <;> field_simp [hd]
/-- Right-inverse identity on the open hemisphere `0 < cubeFaceCoord i x` of `sphereSurface a`
(`0 < a`): `gnomonicChart a i (toLp 2 (gnomonicInv i x))` evaluates back to `x`. -/
theorem gnomonicChart_gnomonicInv {a : ℝ} (ha : 0 < a) {i : Fin 6} {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) (hd : 0 < cubeFaceCoord i x) :
    (gnomonicChart a i (toLp 2 (gnomonicInv i x))).ofLp = x := by
  have hv := cubeFaceVec_gnomonicInv hd.ne'
  have hsq : 1 + (gnomonicInv i x 0) ^ 2 + (gnomonicInv i x 1) ^ 2 =
      (a / cubeFaceCoord i x) ^ 2 := by
    rw [← dotProduct_cubeFaceVec_self i, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mem_sphereSurface_iff.mp hx]; field_simp [hd.ne']
  have hscale : gnomonicScale a (gnomonicInv i x 0) (gnomonicInv i x 1) = cubeFaceCoord i x := by
    rw [gnomonicScale_def, hsq, Real.sqrt_sq (div_pos ha hd).le]; field_simp [ha.ne', hd.ne']
  change gnomonicScale a (gnomonicInv i x 0) (gnomonicInv i x 1) •
      cubeFaceVec i (gnomonicInv i x 0) (gnomonicInv i x 1) = x
  rw [hscale, hv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

/-! ### 3. Smoothness, coordinate tangents, fundamental cross product, and unit normal -/

private abbrev proj2 (α : Fin 2) : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α
private lemma cubeFaceVec_affine_decomp (i : Fin 6) (ξ : ℝ²) :
    (toLp 2 (cubeFaceVec i (ξ 0) (ξ 1)) : ℝ³) =
      toLp 2 (cubeFaceVec i 0 0) + proj2 0 ξ • toLp 2 (cubeFaceDir i 0) +
        proj2 1 ξ • toLp 2 (cubeFaceDir i 1) := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [cubeFaceVec, cubeFaceDir, proj2]
private lemma contDiff_gnomonicScale_comp (a : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ξ : ℝ² ↦ gnomonicScale a (ξ 0) (ξ 1)) := by
  rw [contDiff_iff_contDiffAt]; intro ξ
  have hpos : 0 < 1 + ξ 0 ^ 2 + ξ 1 ^ 2 := one_add_sq_add_sq_pos (ξ 0) (ξ 1)
  have hrad : ContDiffAt ℝ n (fun q : ℝ² ↦ 1 + (proj2 0 q) ^ 2 + (proj2 1 q) ^ 2) ξ :=
    (contDiffAt_const.add ((proj2 0).contDiff.contDiffAt.pow 2)).add
      ((proj2 1).contDiff.contDiffAt.pow 2)
  exact contDiffAt_const.div (hrad.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
/-- `gnomonicChart a i` is smooth (`ContDiff ℝ n` for all `n`) on all of `ℝ²`. -/
theorem contDiff_gnomonicChart (a : ℝ) (i : Fin 6) (n : WithTop ℕ∞) :
    ContDiff ℝ n (gnomonicChart a i) := by
  have hvec : ContDiff ℝ n (fun ξ : ℝ² ↦ (toLp 2 (cubeFaceVec i (ξ 0) (ξ 1)) : ℝ³)) := by
    rw [show (fun ξ : ℝ² ↦ (toLp 2 (cubeFaceVec i (ξ 0) (ξ 1)) : ℝ³)) =
      fun ξ ↦ toLp 2 (cubeFaceVec i 0 0) + proj2 0 ξ • toLp 2 (cubeFaceDir i 0) +
        proj2 1 ξ • toLp 2 (cubeFaceDir i 1) from funext (cubeFaceVec_affine_decomp i)]
    exact (contDiff_const.add ((proj2 0).contDiff.smul contDiff_const)).add
      ((proj2 1).contDiff.smul contDiff_const)
  exact (contDiff_gnomonicScale_comp a n).smul hvec
/-- `gnomonicChart a i` is `ContDiffOn ℝ n` on any subset `U ⊆ ℝ²`. -/
theorem contDiffOn_gnomonicChart (a : ℝ) (i : Fin 6) (n : WithTop ℕ∞) (U : Set ℝ²) :
    ContDiffOn ℝ n (gnomonicChart a i) U := (contDiff_gnomonicChart a i n).contDiffOn
private lemma gnomonicScale_eq_div_cube (a ξ₀ ξ₁ : ℝ) :
    gnomonicScale a ξ₀ ξ₁ =
      a * (1 + ξ₀ ^ 2 + ξ₁ ^ 2) / (Real.sqrt (1 + ξ₀ ^ 2 + ξ₁ ^ 2)) ^ 3 := by
  have hpos := one_add_sq_add_sq_pos ξ₀ ξ₁
  set R := Real.sqrt (1 + ξ₀ ^ 2 + ξ₁ ^ 2)
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : R ^ 2 = 1 + ξ₀ ^ 2 + ξ₁ ^ 2 := Real.sq_sqrt hpos.le
  change a / R = a * (1 + ξ₀ ^ 2 + ξ₁ ^ 2) / R ^ 3; rw [← hsq]; field_simp [hR_ne]
private lemma hasFDerivAt_gnomonicScale_comp (a : ℝ) (ξ : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ gnomonicScale a (q 0) (q 1))
      ((-a * ξ 0 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) • proj2 0 +
        (-a * ξ 1 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) • proj2 1) ξ := by
  have hpos : 0 < 1 + ξ 0 ^ 2 + ξ 1 ^ 2 := one_add_sq_add_sq_pos (ξ 0) (ξ 1)
  set R := Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h0 : HasFDerivAt (fun q : ℝ² ↦ q 0 ^ 2) ((2 * ξ 0) • proj2 0) ξ := by
    refine (((proj2 0).hasFDerivAt (x := ξ)).pow 2).congr_fderiv ?_; ext v; simp [proj2]
  have h1 : HasFDerivAt (fun q : ℝ² ↦ q 1 ^ 2) ((2 * ξ 1) • proj2 1) ξ := by
    refine (((proj2 1).hasFDerivAt (x := ξ)).pow 2).congr_fderiv ?_; ext v; simp [proj2]
  have hrad : HasFDerivAt (fun q : ℝ² ↦ 1 + q 0 ^ 2 + q 1 ^ 2)
      ((2 * ξ 0) • proj2 0 + (2 * ξ 1) • proj2 1) ξ := by
    refine (((hasFDerivAt_const (1 : ℝ) ξ).fun_add h0).fun_add h1).congr_fderiv ?_
    ext v; simp [proj2]
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt ξ hrad
  have hinv := (hasDerivAt_inv hR_ne).comp_hasFDerivAt ξ hsqrt
  rw [show (fun q : ℝ² ↦ gnomonicScale a (q 0) (q 1)) =
      fun q ↦ a * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ by
    funext q; simp [gnomonicScale_def, div_eq_mul_inv]]
  refine (hinv.const_mul a).congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, smul_eq_mul]; field_simp [hR_ne]; ring
private lemma hasFDerivAt_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    HasFDerivAt (gnomonicChart a i)
      (gnomonicScale a (ξ 0) (ξ 1) •
          ((proj2 0).smulRight (toLp 2 (cubeFaceDir i 0)) +
            (proj2 1).smulRight (toLp 2 (cubeFaceDir i 1))) +
        ((-a * ξ 0 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) • proj2 0 +
            (-a * ξ 1 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) • proj2 1).smulRight
          (toLp 2 (cubeFaceVec i (ξ 0) (ξ 1)))) ξ := by
  have hvec : HasFDerivAt (fun q : ℝ² ↦ (toLp 2 (cubeFaceVec i (q 0) (q 1)) : ℝ³))
      ((proj2 0).smulRight (toLp 2 (cubeFaceDir i 0)) +
        (proj2 1).smulRight (toLp 2 (cubeFaceDir i 1))) ξ := by
    rw [show (fun q : ℝ² ↦ (toLp 2 (cubeFaceVec i (q 0) (q 1)) : ℝ³)) =
      fun q ↦ toLp 2 (cubeFaceVec i 0 0) + proj2 0 q • toLp 2 (cubeFaceDir i 0) +
        proj2 1 q • toLp 2 (cubeFaceDir i 1) from funext (cubeFaceVec_affine_decomp i)]
    refine (((((proj2 0).hasFDerivAt (x := ξ)).smul_const
      (toLp 2 (cubeFaceDir i 0))).const_add (toLp 2 (cubeFaceVec i 0 0))).fun_add
      (((proj2 1).hasFDerivAt (x := ξ)).smul_const (toLp 2 (cubeFaceDir i 1)))).congr_fderiv ?_
    ext v; simp [proj2]
  exact (hasFDerivAt_gnomonicScale_comp a ξ).fun_smul hvec
/-- Explicit polynomial-factored coordinate tangent formula for `gnomonicChart a i` at `ξ`. -/
theorem paramTangent_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) (α : Fin 2) :
    paramTangent (gnomonicChart a i) ξ α =
      (a / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) •
        toLp 2 ((1 + ξ 0 ^ 2 + ξ 1 ^ 2) • cubeFaceDir i α - ξ α • cubeFaceVec i (ξ 0) (ξ 1)) := by
  rw [paramTangent_def, (hasFDerivAt_gnomonicChart a i ξ).fderiv, gnomonicScale_eq_div_cube]
  fin_cases α <;> ext k <;>
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, proj2, PiLp.proj_apply,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      zero_smul, add_zero, zero_add, one_smul, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;> ring
private lemma cross_gnomonic_poly (i : Fin 6) (ξ₀ ξ₁ : ℝ) :
    crossProduct ((1 + ξ₀ ^ 2 + ξ₁ ^ 2) • cubeFaceDir i 0 - ξ₀ • cubeFaceVec i ξ₀ ξ₁)
        ((1 + ξ₀ ^ 2 + ξ₁ ^ 2) • cubeFaceDir i 1 - ξ₁ • cubeFaceVec i ξ₀ ξ₁) =
      (1 + ξ₀ ^ 2 + ξ₁ ^ 2) • cubeFaceVec i ξ₀ ξ₁ := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [cubeFaceDir, cubeFaceVec, cross_apply] <;> ring
/-- **Closed-form outward normal cross product for `gnomonicChart`** in terms of `cubeFaceVec`:
`∂₀σ × ∂₁σ = (a² / √(1 + ξ₀² + ξ₁²)⁴) • cubeFaceVec i (ξ 0) (ξ 1)`. -/
theorem normalCross_gnomonicChart_eq_cubeFaceVec (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    normalCross (gnomonicChart a i) ξ =
      (a ^ 2 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 4) • toLp 2 (cubeFaceVec i (ξ 0) (ξ 1)) := by
  have hpos : 0 < 1 + ξ 0 ^ 2 + ξ 1 ^ 2 := one_add_sq_add_sq_pos (ξ 0) (ξ 1)
  set R := Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hR_sq : R ^ 2 = 1 + ξ 0 ^ 2 + ξ 1 ^ 2 := Real.sq_sqrt hpos.le
  rw [normalCross_def, paramTangent_gnomonicChart a i ξ 0, paramTangent_gnomonicChart a i ξ 1]
  change toLp 2 (crossProduct
      ((a / R ^ 3) •
        ((1 + ξ 0 ^ 2 + ξ 1 ^ 2) • cubeFaceDir i 0 - ξ 0 • cubeFaceVec i (ξ 0) (ξ 1)))
      ((a / R ^ 3) •
        ((1 + ξ 0 ^ 2 + ξ 1 ^ 2) • cubeFaceDir i 1 - ξ 1 • cubeFaceVec i (ξ 0) (ξ 1)))) =
    (a ^ 2 / R ^ 4) • toLp 2 (cubeFaceVec i (ξ 0) (ξ 1))
  rw [LinearMap.map_smul₂, map_smul, cross_gnomonic_poly, ← hR_sq]
  ext k; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hR_ne]
/-- **Closed-form radial normal cross product for `gnomonicChart`**: for every face `i : Fin 6`,
`normalCross (gnomonicChart a i) ξ = (a / √(1 + ξ 0 ^ 2 + ξ 1 ^ 2) ^ 3) • gnomonicChart a i ξ`. -/
theorem normalCross_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    normalCross (gnomonicChart a i) ξ =
      (a / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3) • gnomonicChart a i ξ := by
  set R := Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)
  have hR_ne : R ≠ 0 := (sqrt_one_add_sq_add_sq_pos (ξ 0) (ξ 1)).ne'
  rw [normalCross_gnomonicChart_eq_cubeFaceVec, gnomonicChart_def, gnomonicScale_def]; ext k
  change a ^ 2 / R ^ 4 * cubeFaceVec i (ξ 0) (ξ 1) k =
    a / R ^ 3 * (a / R * cubeFaceVec i (ξ 0) (ξ 1) k)
  field_simp [hR_ne]
/-- Norm of `normalCross (gnomonicChart a i) ξ` equals `a ^ 2 / √(1 + ξ₀² + ξ₁²)³` for all `a`. -/
theorem norm_normalCross_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    ‖normalCross (gnomonicChart a i) ξ‖ = a ^ 2 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3 := by
  set R := Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)
  have hR_pos : 0 < R := sqrt_one_add_sq_add_sq_pos (ξ 0) (ξ 1)
  have ha_sq : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
  rw [normalCross_gnomonicChart, norm_smul, norm_gnomonicChart]
  change ‖a / R ^ 3‖ * |a| = a ^ 2 / R ^ 3
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR_pos 3), div_mul_eq_mul_div, ha_sq]
/-- `surfaceAreaElement` of `gnomonicChart a i` equals `a ^ 2 / √(1 + ξ₀² + ξ₁²)³`. -/
theorem surfaceAreaElement_gnomonicChart (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    surfaceAreaElement (gnomonicChart a i) ξ =
      a ^ 2 / (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3 := by
  rw [surfaceAreaElement_def, norm_normalCross_gnomonicChart]
/-- Strict positivity of `‖normalCross (gnomonicChart a i) ξ‖` when `0 < a`. -/
theorem norm_normalCross_gnomonicChart_pos {a : ℝ} (ha : 0 < a) (i : Fin 6) (ξ : ℝ²) :
    0 < ‖normalCross (gnomonicChart a i) ξ‖ := by
  rw [norm_normalCross_gnomonicChart]
  exact div_pos (pow_pos ha 2) (pow_pos (sqrt_one_add_sq_add_sq_pos (ξ 0) (ξ 1)) 3)
/-- Regularity (`normalCross ≠ 0`) of `gnomonicChart a i` on all of `ℝ²` whenever `0 < a`. -/
theorem normalCross_gnomonicChart_ne_zero {a : ℝ} (ha : 0 < a) (i : Fin 6) (ξ : ℝ²) :
    normalCross (gnomonicChart a i) ξ ≠ 0 :=
  norm_ne_zero_iff.mp (norm_normalCross_gnomonicChart_pos ha i ξ).ne'
/-- Outward unit normal of `gnomonicChart a i` (`0 < a`) equals `a⁻¹ • gnomonicChart a i ξ`. -/
theorem unitNormal_gnomonicChart {a : ℝ} (ha : 0 < a) (i : Fin 6) (ξ : ℝ²) :
    (unitNormal (gnomonicChart a i) ξ).ofLp = a⁻¹ • (gnomonicChart a i ξ).ofLp := by
  set R := Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)
  have hR_ne : R ≠ 0 := (sqrt_one_add_sq_add_sq_pos (ξ 0) (ξ 1)).ne'
  rw [unitNormal_def, norm_normalCross_gnomonicChart, normalCross_gnomonicChart]; ext k
  change (a ^ 2 / R ^ 3)⁻¹ * (a / R ^ 3 * (gnomonicChart a i ξ).ofLp k) =
    a⁻¹ * (gnomonicChart a i ξ).ofLp k
  field_simp [ha.ne', hR_ne]
/-- Compatibility of `sphereUnitNormal` with `unitNormal` on `gnomonicChart` (`0 < a`). -/
theorem sphereUnitNormal_gnomonicChart {a : ℝ} (ha : 0 < a) (i : Fin 6) (ξ : ℝ²) :
    sphereUnitNormal (gnomonicChart a i ξ).ofLp = (unitNormal (gnomonicChart a i) ξ).ofLp := by
  rw [sphereUnitNormal_of_mem_sphereSurface ha (gnomonicChart_mem_sphereSurface a i ξ),
    unitNormal_gnomonicChart ha]

/-! ### 4. Open-patch disjointness, closed-patch covering, and 12-edge seam cancellation -/

private lemma abs_lt_cubeFaceCoord_of_mem_openParamBox {a : ℝ} (ha : 0 < a) (i : Fin 6) {ξ : ℝ²}
    (hξ : ξ ∈ openParamBox ![-1, -1] ![1, 1]) :
    let x := (gnomonicChart a i ξ).ofLp
    0 < cubeFaceCoord i x ∧
      match i with
      | 0 | 1 => |x 1| < cubeFaceCoord i x ∧ |x 2| < cubeFaceCoord i x
      | 2 | 3 => |x 0| < cubeFaceCoord i x ∧ |x 2| < cubeFaceCoord i x
      | 4 | 5 => |x 0| < cubeFaceCoord i x ∧ |x 1| < cubeFaceCoord i x := by
  have h0 : |ξ 0| < 1 := abs_lt.mpr ⟨by simpa using hξ.1.1, by simpa using hξ.1.2⟩
  have h1 : |ξ 1| < 1 := abs_lt.mpr ⟨by simpa using hξ.2.1, by simpa using hξ.2.2⟩
  have hs : 0 < gnomonicScale a (ξ 0) (ξ 1) := gnomonicScale_pos ha (ξ 0) (ξ 1)
  have hs0 : |gnomonicScale a (ξ 0) (ξ 1)| * |ξ 0| < gnomonicScale a (ξ 0) (ξ 1) := by
    rw [abs_of_pos hs]; nlinarith
  have hs1 : |gnomonicScale a (ξ 0) (ξ 1)| * |ξ 1| < gnomonicScale a (ξ 0) (ξ 1) := by
    rw [abs_of_pos hs]; nlinarith
  fin_cases i <;> simp [cubeFaceCoord, gnomonicChart_ofLp, cubeFaceVec, hs, hs0, hs1]
/-- Distinct open gnomonic cubed-sphere patches on `(-1, 1)²` are pairwise disjoint (`0 < a`). -/
theorem pairwise_disjoint_openImage_gnomonicChart {a : ℝ} (ha : 0 < a) :
    Pairwise fun i j : Fin 6 ↦
      Disjoint (gnomonicChart a i '' openParamBox ![-1, -1] ![1, 1])
        (gnomonicChart a j '' openParamBox ![-1, -1] ![1, 1]) := by
  intro i j hij; rw [Set.disjoint_left]; rintro y ⟨ξ₁, hξ₁, rfl⟩ ⟨ξ₂, hξ₂, heq⟩
  let x := (gnomonicChart a i ξ₁).ofLp
  have hpi := abs_lt_cubeFaceCoord_of_mem_openParamBox ha i hξ₁
  have hpj := abs_lt_cubeFaceCoord_of_mem_openParamBox ha j hξ₂
  rw [show (gnomonicChart a j ξ₂).ofLp = x from congrArg WithLp.ofLp heq] at hpj
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals
    simp only [cubeFaceCoord] at hpi hpj
    linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
      le_abs_self (x 0), neg_le_abs (x 0), le_abs_self (x 1), neg_le_abs (x 1),
      le_abs_self (x 2), neg_le_abs (x 2)]
private lemma exists_sign_face {x : Fin 3 → ℝ} {M : ℝ} (hM : 0 < M) (hall : ∀ j, |x j| ≤ M)
    (k : Fin 3) (hk : M = |x k|) :
    ∃ i : Fin 6, 0 < cubeFaceCoord i x ∧ ∀ j, |x j| ≤ cubeFaceCoord i x := by
  rcases le_or_gt 0 (x k) with hs | hs
  · have hm : x k = M := (abs_of_nonneg hs).symm.trans hk.symm
    refine ⟨match k with | 0 => 0 | 1 => 2 | 2 => 4, ?_, fun j ↦ ?_⟩
    · fin_cases k <;> (dsimp at hm; simpa [cubeFaceCoord, hm] using hM)
    · fin_cases k <;> (dsimp at hm; simpa [cubeFaceCoord, hm] using hall j)
  · have hm : -x k = M := (abs_of_neg hs).symm.trans hk.symm
    refine ⟨match k with | 0 => 1 | 1 => 3 | 2 => 5, ?_, fun j ↦ ?_⟩
    · fin_cases k <;> (dsimp at hm; simpa [cubeFaceCoord, hm] using hM)
    · fin_cases k <;> (dsimp at hm; simpa [cubeFaceCoord, hm] using hall j)
private lemma exists_face_cubeFaceCoord_max {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin 6, 0 < cubeFaceCoord i x ∧ ∀ k : Fin 3, |x k| ≤ cubeFaceCoord i x := by
  let M := max |x 0| (max |x 1| |x 2|)
  have hM0 : |x 0| ≤ M := le_max_left _ _
  have hM1 : |x 1| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : |x 2| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_pos : 0 < M := by
    by_contra! hle; apply hx; ext k; fin_cases k
    · exact abs_eq_zero.mp (le_antisymm (hM0.trans hle) (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm (hM1.trans hle) (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm (hM2.trans hle) (abs_nonneg _))
  have hall : ∀ k : Fin 3, |x k| ≤ M := fun k ↦ by fin_cases k <;> assumption
  rcases max_choice |x 0| (max |x 1| |x 2|) with h0 | h12
  · exact exists_sign_face hM_pos hall 0 h0
  · rcases max_choice |x 1| |x 2| with h1 | h2
    · exact exists_sign_face hM_pos hall 1 (h12.trans h1)
    · exact exists_sign_face hM_pos hall 2 (h12.trans h2)
private lemma gnomonicInv_mem_closedParamBox {i : Fin 6} {x : Fin 3 → ℝ}
    (hd : 0 < cubeFaceCoord i x) (hmax : ∀ k : Fin 3, |x k| ≤ cubeFaceCoord i x) :
    (toLp 2 (gnomonicInv i x) : ℝ²) ∈ closedParamBox ![-1, -1] ![1, 1] := by
  have hdiv : ∀ k : Fin 3, x k / cubeFaceCoord i x ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
    rcases abs_le.mp (hmax k) with ⟨h1, h2⟩
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  have h0 := hdiv 0; have h1 := hdiv 1; have h2 := hdiv 2
  fin_cases i <;>
    simpa [closedParamBox_def, gnomonicInv, cubeFaceCoord] using ⟨by assumption, by assumption⟩
/-- The six closed gnomonic cubed-sphere patches on `[-1, 1]²` cover `sphereSurface a` (`0 < a`). -/
theorem sphereSurface_eq_iUnion_gnomonicChart {a : ℝ} (ha : 0 < a) :
    sphereSurface a =
      ⋃ i : Fin 6, ofLp '' (gnomonicChart a i '' closedParamBox ![-1, -1] ![1, 1]) := by
  ext x; constructor
  · intro hx
    obtain ⟨i, hd, hmax⟩ := exists_face_cubeFaceCoord_max (ne_zero_of_mem_sphereSurface ha.ne' hx)
    rw [mem_iUnion]
    exact ⟨i, gnomonicChart a i (toLp 2 (gnomonicInv i x)),
      ⟨toLp 2 (gnomonicInv i x), gnomonicInv_mem_closedParamBox hd hmax, rfl⟩,
      gnomonicChart_gnomonicInv ha hx hd⟩
  · rintro hx; rw [mem_iUnion] at hx; rcases hx with ⟨i, _, ⟨ξ, -, rfl⟩, rfl⟩
    exact gnomonicChart_mem_sphereSurface a i ξ
/-- Fixed-point-free involution pairing the 24 oriented face sides `Fin 6 × Fin 4` across the 12
edges of the cubed sphere without parameter reversal (`t ↦ t` on every seam):
`(0, 0) ↔ (2, 2)`, `(0, 1) ↔ (3, 0)`, `(0, 2) ↔ (4, 0)`, `(0, 3) ↔ (5, 2)`,
`(1, 0) ↔ (4, 1)`, `(1, 1) ↔ (5, 3)`, `(1, 2) ↔ (2, 3)`, `(1, 3) ↔ (3, 1)`,
`(2, 0) ↔ (4, 2)`, `(2, 1) ↔ (5, 0)`, `(3, 2) ↔ (4, 3)`, `(3, 3) ↔ (5, 1)`. -/
def cubedSphereSeam (p : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  match p.1, p.2 with
  | 0, 0 => (2, 2) | 0, 1 => (3, 0) | 0, 2 => (4, 0) | 0, 3 => (5, 2)
  | 1, 0 => (4, 1) | 1, 1 => (5, 3) | 1, 2 => (2, 3) | 1, 3 => (3, 1)
  | 2, 0 => (4, 2) | 2, 1 => (5, 0) | 2, 2 => (0, 0) | 2, 3 => (1, 2)
  | 3, 0 => (0, 1) | 3, 1 => (1, 3) | 3, 2 => (4, 3) | 3, 3 => (5, 1)
  | 4, 0 => (0, 2) | 4, 1 => (1, 0) | 4, 2 => (2, 0) | 4, 3 => (3, 2)
  | 5, 0 => (2, 1) | 5, 1 => (3, 3) | 5, 2 => (0, 3) | 5, 3 => (1, 1)
theorem cubedSphereSeam_def (p : Fin 6 × Fin 4) :
    cubedSphereSeam p =
      match p.1, p.2 with
      | 0, 0 => (2, 2) | 0, 1 => (3, 0) | 0, 2 => (4, 0) | 0, 3 => (5, 2)
      | 1, 0 => (4, 1) | 1, 1 => (5, 3) | 1, 2 => (2, 3) | 1, 3 => (3, 1)
      | 2, 0 => (4, 2) | 2, 1 => (5, 0) | 2, 2 => (0, 0) | 2, 3 => (1, 2)
      | 3, 0 => (0, 1) | 3, 1 => (1, 3) | 3, 2 => (4, 3) | 3, 3 => (5, 1)
      | 4, 0 => (0, 2) | 4, 1 => (1, 0) | 4, 2 => (2, 0) | 4, 3 => (3, 2)
      | 5, 0 => (2, 1) | 5, 1 => (3, 3) | 5, 2 => (0, 3) | 5, 3 => (1, 1)  := by rfl
@[simp] theorem cubedSphereSeam_involutive (p : Fin 6 × Fin 4) :
    cubedSphereSeam (cubedSphereSeam p) = p := by
  rcases p with ⟨i, s⟩; fin_cases i <;> fin_cases s <;> rfl
theorem cubedSphereSeam_fst_ne (p : Fin 6 × Fin 4) : (cubedSphereSeam p).1 ≠ p.1 := by
  rcases p with ⟨i, s⟩; fin_cases i <;> fin_cases s <;> decide
theorem cubedSphereSeam_ne_self (p : Fin 6 × Fin 4) : cubedSphereSeam p ≠ p :=
  fun h ↦ cubedSphereSeam_fst_ne p (congrArg Prod.fst h)
/-- Along every paired seam `p` and `cubedSphereSeam p`, `cubeFaceVec` evaluates to the exact same
ambient vector at every parameter `t : ℝ` without sign reversal. -/
theorem cubeFaceVec_boxSideParam_seam (p : Fin 6 × Fin 4) (t : ℝ) :
    let ξq := boxSideParam ![-1, -1] ![1, 1] (cubedSphereSeam p).2 t
    let ξp := boxSideParam ![-1, -1] ![1, 1] p.2 t
    cubeFaceVec (cubedSphereSeam p).1 (ξq 0) (ξq 1) = cubeFaceVec p.1 (ξp 0) (ξp 1) := by
  rcases p with ⟨i, s⟩
  fin_cases i <;> fin_cases s <;> ext k <;> fin_cases k <;> simp [cubedSphereSeam, cubeFaceVec]
/-- Along every paired seam `p` and `cubedSphereSeam p`, `gnomonicChart` traces the exact same
spatial curve in `ℝ³` for all `t : ℝ`. -/
theorem gnomonicChart_boxSideParam_seam (a : ℝ) (p : Fin 6 × Fin 4) (t : ℝ) :
    gnomonicChart a (cubedSphereSeam p).1
        (boxSideParam ![-1, -1] ![1, 1] (cubedSphereSeam p).2 t) =
      gnomonicChart a p.1 (boxSideParam ![-1, -1] ![1, 1] p.2 t) := by
  let ξq := boxSideParam ![-1, -1] ![1, 1] (cubedSphereSeam p).2 t
  let ξp := boxSideParam ![-1, -1] ![1, 1] p.2 t
  have hvec : cubeFaceVec (cubedSphereSeam p).1 (ξq 0) (ξq 1) = cubeFaceVec p.1 (ξp 0) (ξp 1) :=
    cubeFaceVec_boxSideParam_seam p t
  have hscale : gnomonicScale a (ξq 0) (ξq 1) = gnomonicScale a (ξp 0) (ξp 1) := by
    rw [gnomonicScale_def, gnomonicScale_def,
      ← dotProduct_cubeFaceVec_self (cubedSphereSeam p).1 (ξq 0) (ξq 1),
      ← dotProduct_cubeFaceVec_self p.1 (ξp 0) (ξp 1), hvec]
  change toLp 2 (gnomonicScale a (ξq 0) (ξq 1) • cubeFaceVec (cubedSphereSeam p).1 (ξq 0) (ξq 1)) =
    toLp 2 (gnomonicScale a (ξp 0) (ξp 1) • cubeFaceVec p.1 (ξp 0) (ξp 1))
  rw [hscale, hvec]
private def boxSideSign (s : Fin 4) : ℝ := match s with | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1
private lemma boxSideSign_cubedSphereSeam (p : Fin 6 × Fin 4) :
    boxSideSign (cubedSphereSeam p).2 = -boxSideSign p.2 := by
  rcases p with ⟨i, s⟩; fin_cases i <;> fin_cases s <;> norm_num [cubedSphereSeam, boxSideSign]
private lemma norm_smul_conormal_normalize (N : Fin 3 → ℝ) (v : ℝ³) :
    ‖v‖ • conormal N (‖v‖⁻¹ • v.ofLp) = conormal N v.ofLp := by
  by_cases hv : v = 0
  · simp [hv, conormal_def]
  · rw [conormal_def, conormal_def, map_smul, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
private lemma norm_deriv_smul_boxSideConormal {σ : ℝ² → ℝ³} {c d : Fin 2 → ℝ} (s : Fin 4) {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (boxSideParam c d s t)) :
    ‖deriv (fun τ ↦ σ (boxSideParam c d s τ)) t‖ • boxSideConormal σ s (boxSideParam c d s t) =
      boxSideSign s • conormal (unitNormal σ (boxSideParam c d s t)).ofLp
        (deriv (fun τ ↦ σ (boxSideParam c d s τ)) t).ofLp := by
  rw [deriv_comp_boxSideParam s hσ]
  fin_cases s <;> simp [boxSideConormal_zero, boxSideConormal_one, boxSideConormal_two,
    boxSideConormal_three, boxSideSign, conormal_neg_right, norm_smul_conormal_normalize]
/-- Speed-weighted outward conormals cancel identically across every cubed-sphere seam `p` and
`cubedSphereSeam p` at every parameter `t : ℝ` when `0 < a`. -/
theorem gnomonicChart_seam_conormal_cancel {a : ℝ} (ha : 0 < a) (p : Fin 6 × Fin 4) (t : ℝ) :
    let q := cubedSphereSeam p
    ‖deriv (fun τ ↦ gnomonicChart a q.1 (boxSideParam ![-1, -1] ![1, 1] q.2 τ)) t‖ •
        boxSideConormal (gnomonicChart a q.1) q.2 (boxSideParam ![-1, -1] ![1, 1] q.2 t) =
      -(‖deriv (fun τ ↦ gnomonicChart a p.1 (boxSideParam ![-1, -1] ![1, 1] p.2 τ)) t‖ •
        boxSideConormal (gnomonicChart a p.1) p.2 (boxSideParam ![-1, -1] ![1, 1] p.2 t)) := by
  intro q
  let γq := fun τ ↦ gnomonicChart a q.1 (boxSideParam ![-1, -1] ![1, 1] q.2 τ)
  let γp := fun τ ↦ gnomonicChart a p.1 (boxSideParam ![-1, -1] ![1, 1] p.2 τ)
  have hder : deriv γq t = deriv γp t :=
    congrFun (congrArg deriv (funext (gnomonicChart_boxSideParam_seam a p))) t
  have hdq := (contDiff_gnomonicChart a q.1 1).differentiable one_ne_zero
    (boxSideParam ![-1, -1] ![1, 1] q.2 t)
  have hdp := (contDiff_gnomonicChart a p.1 1).differentiable one_ne_zero
    (boxSideParam ![-1, -1] ![1, 1] p.2 t)
  have hNq : (unitNormal (gnomonicChart a q.1) (boxSideParam ![-1, -1] ![1, 1] q.2 t)).ofLp =
      (unitNormal (gnomonicChart a p.1) (boxSideParam ![-1, -1] ![1, 1] p.2 t)).ofLp := by
    rw [← sphereUnitNormal_gnomonicChart ha, ← sphereUnitNormal_gnomonicChart ha,
      gnomonicChart_boxSideParam_seam a p t]
  rw [norm_deriv_smul_boxSideConormal q.2 hdq, norm_deriv_smul_boxSideConormal p.2 hdp]
  change boxSideSign q.2 • conormal _ (deriv γq t).ofLp =
    -(boxSideSign p.2 • conormal _ (deriv γp t).ofLp)
  rw [hNq, hder, boxSideSign_cubedSphereSeam p, neg_smul]

/-! ### 5. `cubedSphereAtlas`, `isCompactOrientedC2Surface_sphere`, and surface measure bounds -/

/-- Explicit six-patch gnomonic `C2SurfaceAtlas` on the 2-sphere `sphereSurface a` (`0 < a`)
without boundary (`dΓ = ∅`), oriented by `TangentialCalculus.sphereUnitNormal`. -/
@[expose] def cubedSphereAtlas {a : ℝ} (ha : 0 < a) :
    C2SurfaceAtlas (sphereSurface a) ∅ sphereUnitNormal (fun _ ↦ 0) where
  ι := Fin 6
  instFintype := inferInstance
  instDecidableEq := inferInstance
  nonempty_ι := inferInstance
  lower _ := ![-1, -1]
  upper _ := ![1, 1]
  openDom _ := Set.univ
  chart := gnomonicChart a
  lower_lt_upper _ α := by fin_cases α <;> norm_num
  isOpen_openDom _ := isOpen_univ
  closedBox_subset _ := subset_univ _
  contDiffOn_chart i := contDiffOn_gnomonicChart a i 2 Set.univ
  normalCross_ne_zero i ξ _ := normalCross_gnomonicChart_ne_zero ha i ξ
  injOn_openBox i := injOn_gnomonicChart ha i _
  pairwise_disjoint_openImage := pairwise_disjoint_openImage_gnomonicChart ha
  cover_surface := sphereSurface_eq_iUnion_gnomonicChart ha
  nField_eq_unitNormal i ξ _ := sphereUnitNormal_gnomonicChart ha i ξ
  differentiableAt_nField i ξ _ :=
    differentiableAt_sphereUnitNormal
      (ne_zero_of_mem_sphereSurface ha.ne' (gnomonicChart_mem_sphereSurface a i ξ))
  isBdry _ := false
  injOn_bdrySide _ h := by cases h
  pairwise_disjoint_bdrySide _ _ _ h _ := by cases h
  bdry_subset := by simp
  bdry_subset_surface := empty_subset _; measurableSet_bdry := .empty; bdry_diff_null := by simp
  nBdry_eq_conormal _ h := by cases h
  seamInv := cubedSphereSeam
  seamInv_involutive p _ := cubedSphereSeam_involutive p
  seamInv_isBdry _ _ := rfl
  seamInv_ne_self p _ := cubedSphereSeam_ne_self p
  seam_lower_eq p _ := by rcases p with ⟨i, s⟩; fin_cases i <;> fin_cases s <;> rfl
  seam_upper_eq p _ := by rcases p with ⟨i, s⟩; fin_cases i <;> fin_cases s <;> rfl
  seam_point_eq p _ t _ := gnomonicChart_boxSideParam_seam a p t
  seam_conormal_cancel p _ t _ := gnomonicChart_seam_conormal_cancel ha p t
/-- Data-field characterization of `cubedSphereAtlas`. -/
theorem cubedSphereAtlas_def {a : ℝ} (ha : 0 < a) :
    let A := cubedSphereAtlas ha
    A.ι = Fin 6 ∧ (∀ i, A.lower i = ![-1, -1]) ∧ (∀ i, A.upper i = ![1, 1]) ∧
      (∀ i, A.openDom i = Set.univ) ∧ (∀ i, A.chart i = gnomonicChart a i) ∧
      (∀ p, A.isBdry p = false) ∧ A.seamInv = cubedSphereSeam :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
/-- **The 2-sphere `sphereSurface a` (`0 < a`) is a compact oriented $C^2$ surface without
boundary** (`dΓ = ∅`) in $\mathbb{R}^3$ oriented by `TangentialCalculus.sphereUnitNormal`. -/
theorem isCompactOrientedC2Surface_sphere {a : ℝ} (ha : 0 < a) :
    IsCompactOrientedC2Surface (sphereSurface a) ∅ sphereUnitNormal (fun _ ↦ 0) :=
  .of_atlas (cubedSphereAtlas ha)
/-- For `0 < a`, `euclideanSurfaceMeasure (sphereSurface a)` is strictly positive. -/
theorem euclideanSurfaceMeasure_sphereSurface_pos {a : ℝ} (ha : 0 < a) :
    0 < euclideanSurfaceMeasure (sphereSurface a) := by
  let E : Set ℝ² := openParamBox ![-1, -1] ![1, 1]; let c : ℝ := a ^ 2 / (Real.sqrt 3) ^ 3
  have hsub : gnomonicChart a 0 '' E ⊆ ofLp ⁻¹' sphereSurface a := by
    rintro _ ⟨ξ, -, rfl⟩; exact gnomonicChart_mem_sphereSurface a 0 ξ
  have harea := euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
    (measurableSet_openParamBox ![-1, -1] ![1, 1])
    (fun ξ _ ↦ (contDiff_gnomonicChart a 0 1).differentiable one_ne_zero ξ)
    (fun ξ _ ↦ (surfaceAreaElement_ne_zero_iff _ _).mpr (normalCross_gnomonicChart_ne_zero ha 0 ξ))
    (injOn_gnomonicChart ha 0 E)
  have hc_pos : 0 < c := div_pos (pow_pos ha 2) (pow_pos (Real.sqrt_pos.mpr (by norm_num)) 3)
  have hle_elem : ∀ ξ ∈ E, c ≤ surfaceAreaElement (gnomonicChart a 0) ξ := fun ξ hξ ↦ by
    have h0 : |ξ 0| < 1 := abs_lt.mpr ⟨by simpa using hξ.1.1, by simpa using hξ.1.2⟩
    have h1 : |ξ 1| < 1 := abs_lt.mpr ⟨by simpa using hξ.2.1, by simpa using hξ.2.2⟩
    have hsq0 : ξ 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ξ 0)]
    have hsq1 : ξ 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ξ 1)]
    rw [surfaceAreaElement_gnomonicChart]
    exact div_le_div_of_nonneg_left (pow_nonneg ha.le 2)
      (pow_pos (sqrt_one_add_sq_add_sq_pos (ξ 0) (ξ 1)) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) 3)
  have hvol_pos : 0 < volume E := (isOpen_openParamBox ![-1, -1] ![1, 1]).measure_pos volume
    ⟨0, by simp [openParamBox_def]⟩
  have hlow : ENNReal.ofReal c * volume E ≤ (μHE[2] : Measure ℝ³) (gnomonicChart a 0 '' E) := by
    rw [harea, ← setLIntegral_const]; exact setLIntegral_mono' (measurableSet_openParamBox _ _)
      fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (hle_elem ξ hξ)
  rw [euclideanSurfaceMeasure_apply]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hvol_pos.ne')
    (hlow.trans (measure_mono hsub))
private lemma euclideanSurfaceMeasure_sphereSurface_lt_top_of_pos {a : ℝ} (ha : 0 < a) :
    euclideanSurfaceMeasure (sphereSurface a) < ⊤ := by
  let E : Set ℝ² := openParamBox ![-1, -1] ![1, 1]
  let K : Set ℝ² := closedParamBox ![-1, -1] ![1, 1]
  rw [sphereSurface_eq_iUnion_gnomonicChart ha]
  refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)
  have hae : (gnomonicChart a i '' E : Set ℝ³) =ᵐ[μHE[2]] (gnomonicChart a i '' K : Set ℝ³) :=
    image_openParamBox_ae_eq_closedParamBox isOpen_univ (subset_univ _)
      (contDiffOn_gnomonicChart a i 1 Set.univ) (fun α ↦ by fin_cases α <;> norm_num)
  rw [euclideanSurfaceMeasure_image_ofLp, ← measure_congr hae,
    euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
      (measurableSet_openParamBox ![-1, -1] ![1, 1])
      (fun ξ _ ↦ (contDiff_gnomonicChart a i 1).differentiable one_ne_zero ξ)
      (fun ξ _ ↦ (surfaceAreaElement_ne_zero_iff _ _).mpr
        (normalCross_gnomonicChart_ne_zero ha i ξ))
      (injOn_gnomonicChart ha i E)]
  have hbound : ∀ ξ ∈ E, surfaceAreaElement (gnomonicChart a i) ξ ≤ a ^ 2 := by
    intro ξ _
    have h1 : 1 ≤ Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)])
    have hge1 : 1 ≤ (Real.sqrt (1 + ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 3 :=
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ zero_le_one h1 3
    rw [surfaceAreaElement_gnomonicChart]; exact div_le_self (pow_nonneg ha.le 2) hge1
  have hup : (∫⁻ ξ in E, ENNReal.ofReal (surfaceAreaElement (gnomonicChart a i) ξ)) ≤
      ENNReal.ofReal (a ^ 2) * volume E := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_openParamBox ![-1, -1] ![1, 1])
      fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (hbound ξ hξ)
  have hvol_lt : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono (openParamBox_subset_closedParamBox _ _))
      (isCompact_closedParamBox ![-1, -1] ![1, 1]).measure_lt_top
  exact lt_of_le_of_lt hup (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt)
/-- For every `a : ℝ`, `euclideanSurfaceMeasure (sphereSurface a) < ⊤`. -/
theorem euclideanSurfaceMeasure_sphereSurface_lt_top {a : ℝ} :
    euclideanSurfaceMeasure (sphereSurface a) < ⊤ := by
  by_cases ha : a = 0
  · subst ha; rw [sphereSurface_zero]
    have h0 : ({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) =
        ofLp '' ((fun _ : ℝ ↦ (0 : ℝ³)) '' Icc (0 : ℝ) 0) := by simp
    rw [h0, euclideanSurfaceMeasure_image_ofLp,
      euclideanHausdorffMeasure_two_image_eq_zero_of_lipschitzOnWith Subset.rfl
        (LipschitzWith.const 0).lipschitzOnWith]
    exact ENNReal.zero_lt_top
  · rw [← sphereSurface_abs]
    exact euclideanSurfaceMeasure_sphereSurface_lt_top_of_pos (abs_pos.mpr ha)
/-- Every continuous vector-valued function on `sphereSurface a` is `euclideanSurfaceMeasure`
integrable. -/
theorem integrableOn_sphereSurface_of_continuousOn {F : Type*} [NormedAddCommGroup F] {a : ℝ}
    {g : (Fin 3 → ℝ) → F} (hg : ContinuousOn g (sphereSurface a)) :
    IntegrableOn g (sphereSurface a) euclideanSurfaceMeasure := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure.restrict (sphereSurface a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanSurfaceMeasure_sphereSurface_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_sphereSurface a).exists_bound_of_continuousOn hg
  exact Integrable.of_bound (hg.aestronglyMeasurable (measurableSet_sphereSurface a)) C
    (ae_restrict_of_forall_mem (measurableSet_sphereSurface a) hC)

/-! ### 6. Equi-angular cubed-sphere charts on `(-π/2, π/2)²` and `[-π/4, π/4]²` -/

/-- Open angular domain `(-π/2, π/2)²` on which `equiangularChart` is smooth and regular. -/
def equiangularOpenDom : Set ℝ² :=
  openParamBox ![-(Real.pi / 2), -(Real.pi / 2)] ![Real.pi / 2, Real.pi / 2]
theorem equiangularOpenDom_def :
    equiangularOpenDom =
      openParamBox ![-(Real.pi / 2), -(Real.pi / 2)] ![Real.pi / 2, Real.pi / 2]  := by rfl
/-- Closed equi-angular reference square `[-π/4, π/4]²` mapping onto `[-1, 1]²`. -/
def equiangularClosedBox : Set ℝ² :=
  closedParamBox ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4]
theorem equiangularClosedBox_def :
    equiangularClosedBox =
      closedParamBox ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4]  := by rfl
/-- Open equi-angular reference square `(-π/4, π/4)²` mapping onto `(-1, 1)²`. -/
def equiangularOpenBox : Set ℝ² :=
  openParamBox ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4]
theorem equiangularOpenBox_def :
    equiangularOpenBox =
      openParamBox ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4]  := by rfl
theorem isOpen_equiangularOpenDom : IsOpen equiangularOpenDom := isOpen_openParamBox _ _
theorem equiangularClosedBox_subset_openDom : equiangularClosedBox ⊆ equiangularOpenDom := by
  rintro α ⟨h0, h1⟩
  simp only [equiangularOpenDom_def, mem_openParamBox_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc, mem_Ioo] at h0 h1 ⊢
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
/-- Equi-angular cubed-sphere chart `α ↦ gnomonicChart a i (tan α₀, tan α₁)` on `(-π/2, π/2)²`. -/
def equiangularChart (a : ℝ) (i : Fin 6) (α : ℝ²) : ℝ³ :=
  gnomonicChart a i (toLp 2 ![Real.tan (α 0), Real.tan (α 1)])
theorem equiangularChart_def (a : ℝ) (i : Fin 6) (α : ℝ²) :
    equiangularChart a i α = gnomonicChart a i (toLp 2 ![Real.tan (α 0), Real.tan (α 1)])  := by rfl
theorem equiangularChart_mem_sphereSurface (a : ℝ) (i : Fin 6) (α : ℝ²) :
    (equiangularChart a i α).ofLp ∈ sphereSurface a := gnomonicChart_mem_sphereSurface a i _
/-- Explicit inverse `(arctan ξ₀, arctan ξ₁)` of `equiangularChart a i` on face `i`. -/
def equiangularInv (i : Fin 6) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![Real.arctan (gnomonicInv i x 0), Real.arctan (gnomonicInv i x 1)]
theorem equiangularInv_def (i : Fin 6) (x : Fin 3 → ℝ) :
    equiangularInv i x = ![Real.arctan (gnomonicInv i x 0), Real.arctan (gnomonicInv i x 1)]  := by
  rfl
/-- Left-inverse identity for `equiangularChart` on `equiangularOpenDom` (`0 < a`). -/
theorem equiangularInv_equiangularChart {a : ℝ} (ha : 0 < a) (i : Fin 6) {α : ℝ²}
    (hα : α ∈ equiangularOpenDom) : equiangularInv i (equiangularChart a i α).ofLp = α.ofLp := by
  rw [equiangularInv_def, equiangularChart_def, gnomonicInv_gnomonicChart ha]; ext k; fin_cases k
  · simpa using Real.arctan_tan hα.1.1 hα.1.2
  · simpa using Real.arctan_tan hα.2.1 hα.2.2
/-- `equiangularChart a i` is injective on `equiangularOpenDom` whenever `0 < a`. -/
theorem injOn_equiangularChart {a : ℝ} (ha : 0 < a) (i : Fin 6) :
    InjOn (equiangularChart a i) equiangularOpenDom := by
  intro α₁ h₁ α₂ h₂ heq
  have hinv := congrArg (fun v : ℝ³ ↦ equiangularInv i v.ofLp) heq
  rw [equiangularInv_equiangularChart ha i h₁, equiangularInv_equiangularChart ha i h₂] at hinv
  exact WithLp.ofLp_injective 2 hinv
private lemma tanMap_eq_smul (α : ℝ²) :
    (toLp 2 ![Real.tan (α 0), Real.tan (α 1)] : ℝ²) =
      Real.tan (proj2 0 α) • EuclideanSpace.single 0 1 +
        Real.tan (proj2 1 α) • EuclideanSpace.single 1 1 := by
  ext k; fin_cases k <;> simp [proj2, EuclideanSpace.single]
private lemma cos_ne_zero_of_mem_equiangularOpenDom {α : ℝ²} (hα : α ∈ equiangularOpenDom)
    (k : Fin 2) : Real.cos (α k) ≠ 0 := by
  fin_cases k
  · exact (Real.cos_pos_of_mem_Ioo hα.1).ne'
  · exact (Real.cos_pos_of_mem_Ioo hα.2).ne'
/-- `equiangularChart a i` is smooth (`ContDiffOn ℝ n` for all `n`) on `equiangularOpenDom`. -/
theorem contDiffOn_equiangularChart (a : ℝ) (i : Fin 6) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (equiangularChart a i) equiangularOpenDom := by
  have htan_coord : ∀ k : Fin 2, ∀ α ∈ equiangularOpenDom,
      ContDiffAt ℝ n (fun q : ℝ² ↦ Real.tan (proj2 k q)) α := fun k α hα ↦ by
    rw [show (fun q : ℝ² ↦ Real.tan (proj2 k q)) =
      fun q ↦ Real.sin (proj2 k q) / Real.cos (proj2 k q) from funext fun _ ↦
        Real.tan_eq_sin_div_cos _]
    exact (Real.contDiff_sin.comp (proj2 k).contDiff).contDiffAt.div
      (Real.contDiff_cos.comp (proj2 k).contDiff).contDiffAt
      (cos_ne_zero_of_mem_equiangularOpenDom hα k)
  have htan : ContDiffOn ℝ n (fun α : ℝ² ↦ (toLp 2 ![Real.tan (α 0), Real.tan (α 1)] : ℝ²))
      equiangularOpenDom := by
    rw [show (fun α : ℝ² ↦ (toLp 2 ![Real.tan (α 0), Real.tan (α 1)] : ℝ²)) =
      fun α ↦ Real.tan (proj2 0 α) • EuclideanSpace.single 0 1 +
        Real.tan (proj2 1 α) • EuclideanSpace.single 1 1 from funext tanMap_eq_smul]
    exact fun α hα ↦ (((htan_coord 0 α hα).smul contDiffAt_const).add
      ((htan_coord 1 α hα).smul contDiffAt_const)).contDiffWithinAt
  exact (contDiff_gnomonicChart a i n).comp_contDiffOn htan
/-- Coordinate tangent vectors of `equiangularChart a i` on `equiangularOpenDom`. -/
theorem paramTangent_equiangularChart (a : ℝ) (i : Fin 6) {α : ℝ²}
    (hα : α ∈ equiangularOpenDom) (k : Fin 2) :
    paramTangent (equiangularChart a i) α k =
      (1 / Real.cos (α k) ^ 2) •
        paramTangent (gnomonicChart a i) (toLp 2 ![Real.tan (α 0), Real.tan (α 1)]) k := by
  have htan_d : ∀ j : Fin 2, HasFDerivAt (fun q : ℝ² ↦ Real.tan (proj2 j q))
      ((1 / Real.cos (α j) ^ 2) • proj2 j) α := fun j ↦ by
    have hc : Real.cos (proj2 j α) ≠ 0 := cos_ne_zero_of_mem_equiangularOpenDom hα j
    refine ((Real.hasDerivAt_tan hc).comp_hasFDerivAt α
      ((proj2 j).hasFDerivAt (x := α))).congr_fderiv ?_
    ext v; simp [proj2, one_div]
  have hd_tan : HasFDerivAt (fun q : ℝ² ↦ (toLp 2 ![Real.tan (q 0), Real.tan (q 1)] : ℝ²))
      (((1 / Real.cos (α 0) ^ 2) • proj2 0).smulRight (EuclideanSpace.single 0 1) +
        ((1 / Real.cos (α 1) ^ 2) • proj2 1).smulRight (EuclideanSpace.single 1 1)) α := by
    rw [show (fun q : ℝ² ↦ (toLp 2 ![Real.tan (q 0), Real.tan (q 1)] : ℝ²)) =
      fun q ↦ Real.tan (proj2 0 q) • EuclideanSpace.single 0 1 +
        Real.tan (proj2 1 q) • EuclideanSpace.single 1 1 from funext tanMap_eq_smul]
    exact ((htan_d 0).smul_const _).fun_add ((htan_d 1).smul_const _)
  have hd_eq : HasFDerivAt (equiangularChart a i) _ α :=
    ((contDiff_gnomonicChart a i 1).differentiable one_ne_zero _).hasFDerivAt.comp α hd_tan
  rw [paramTangent_def, hd_eq.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases k <;> simp [proj2, paramTangent_def]
/-- Normal cross product of `equiangularChart a i` on `equiangularOpenDom`. -/
theorem normalCross_equiangularChart (a : ℝ) (i : Fin 6) {α : ℝ²} (hα : α ∈ equiangularOpenDom) :
    normalCross (equiangularChart a i) α =
      (1 / (Real.cos (α 0) ^ 2 * Real.cos (α 1) ^ 2)) •
        normalCross (gnomonicChart a i) (toLp 2 ![Real.tan (α 0), Real.tan (α 1)]) := by
  let ξ : ℝ² := toLp 2 ![Real.tan (α 0), Real.tan (α 1)]
  rw [normalCross_def, paramTangent_equiangularChart a i hα 0,
    paramTangent_equiangularChart a i hα 1]
  change toLp 2 (crossProduct
      ((1 / Real.cos (α 0) ^ 2) • (paramTangent _ ξ 0).ofLp)
      ((1 / Real.cos (α 1) ^ 2) • (paramTangent _ ξ 1).ofLp)) =
    (1 / (Real.cos (α 0) ^ 2 * Real.cos (α 1) ^ 2)) • normalCross _ ξ
  rw [LinearMap.map_smul₂, map_smul, normalCross_def]
  ext k; dsimp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]; ring
/-- Regularity (`normalCross ≠ 0`) of `equiangularChart a i` on `equiangularOpenDom` (`0 < a`). -/
theorem normalCross_equiangularChart_ne_zero {a : ℝ} (ha : 0 < a) (i : Fin 6) {α : ℝ²}
    (hα : α ∈ equiangularOpenDom) : normalCross (equiangularChart a i) α ≠ 0 := by
  rw [normalCross_equiangularChart a i hα]
  have hc0 : 0 < Real.cos (α 0) := Real.cos_pos_of_mem_Ioo hα.1
  have hc1 : 0 < Real.cos (α 1) := Real.cos_pos_of_mem_Ioo hα.2
  exact smul_ne_zero (by positivity) (normalCross_gnomonicChart_ne_zero ha i _)
/-- Compatibility of `sphereUnitNormal` with `unitNormal` on `equiangularChart` (`0 < a`). -/
theorem sphereUnitNormal_equiangularChart {a : ℝ} (ha : 0 < a) (i : Fin 6) {α : ℝ²}
    (hα : α ∈ equiangularOpenDom) :
    sphereUnitNormal (equiangularChart a i α).ofLp =
      (unitNormal (equiangularChart a i) α).ofLp := by
  set ξ : ℝ² := toLp 2 ![Real.tan (α 0), Real.tan (α 1)]
  have hc0 : 0 < Real.cos (α 0) := Real.cos_pos_of_mem_Ioo hα.1
  have hc1 : 0 < Real.cos (α 1) := Real.cos_pos_of_mem_Ioo hα.2
  set s : ℝ := 1 / (Real.cos (α 0) ^ 2 * Real.cos (α 1) ^ 2)
  have hs_pos : 0 < s := by positivity
  have hnc_ne : ‖normalCross (gnomonicChart a i) ξ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (normalCross_gnomonicChart_ne_zero ha i ξ)
  have hunit_eq : unitNormal (equiangularChart a i) α = unitNormal (gnomonicChart a i) ξ := by
    rw [unitNormal_def, unitNormal_def, normalCross_equiangularChart a i hα]
    change ‖s • normalCross (gnomonicChart a i) ξ‖⁻¹ • (s • normalCross (gnomonicChart a i) ξ) =
      ‖normalCross (gnomonicChart a i) ξ‖⁻¹ • normalCross (gnomonicChart a i) ξ
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_inv, smul_smul]
    congr 1; field_simp [hs_pos.ne', hnc_ne]
  rw [hunit_eq, equiangularChart_def, sphereUnitNormal_gnomonicChart ha]
private lemma pi_div_four_mem_Ioo :
    Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      -(Real.pi / 4) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
private lemma tan_mem_Icc_iff {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.tan θ ∈ Icc (-1 : ℝ) 1 ↔ θ ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
  obtain ⟨hp4, hnp4⟩ := pi_div_four_mem_Ioo
  rw [mem_Icc, mem_Icc, show (-1 : ℝ) = Real.tan (-(Real.pi / 4)) by
      rw [Real.tan_neg, Real.tan_pi_div_four], ← Real.tan_pi_div_four]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Real.strictMonoOn_tan.le_iff_le hnp4 hθ).mp h1,
      (Real.strictMonoOn_tan.le_iff_le hθ hp4).mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(Real.strictMonoOn_tan.le_iff_le hnp4 hθ).mpr h1,
      (Real.strictMonoOn_tan.le_iff_le hθ hp4).mpr h2⟩⟩
private lemma tan_mem_Ioo_iff {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.tan θ ∈ Ioo (-1 : ℝ) 1 ↔ θ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  obtain ⟨hp4, hnp4⟩ := pi_div_four_mem_Ioo
  rw [mem_Ioo, mem_Ioo, show (-1 : ℝ) = Real.tan (-(Real.pi / 4)) by
      rw [Real.tan_neg, Real.tan_pi_div_four], ← Real.tan_pi_div_four]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Real.strictMonoOn_tan.lt_iff_lt hnp4 hθ).mp h1,
      (Real.strictMonoOn_tan.lt_iff_lt hθ hp4).mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(Real.strictMonoOn_tan.lt_iff_lt hnp4 hθ).mpr h1,
      (Real.strictMonoOn_tan.lt_iff_lt hθ hp4).mpr h2⟩⟩
private def arctanVec (ξ : ℝ²) : ℝ² := toLp 2 ![Real.arctan (ξ 0), Real.arctan (ξ 1)]
private lemma arctanVec_mem_openDom (ξ : ℝ²) : arctanVec ξ ∈ equiangularOpenDom :=
  ⟨⟨Real.neg_pi_div_two_lt_arctan (ξ 0), Real.arctan_lt_pi_div_two (ξ 0)⟩,
    ⟨Real.neg_pi_div_two_lt_arctan (ξ 1), Real.arctan_lt_pi_div_two (ξ 1)⟩⟩
private lemma equiangularChart_arctanVec (a : ℝ) (i : Fin 6) (ξ : ℝ²) :
    equiangularChart a i (arctanVec ξ) = gnomonicChart a i ξ := by
  rw [equiangularChart_def]; congr 1; ext k; fin_cases k <;> simp [arctanVec, Real.tan_arctan]
/-- Image equivalence on closed face squares: `equiangularChart a i '' [-π/4, π/4]²` coincides with
`gnomonicChart a i '' [-1, 1]²`. -/
theorem image_equiangularChart_closedBox (a : ℝ) (i : Fin 6) :
    equiangularChart a i '' equiangularClosedBox =
      gnomonicChart a i '' closedParamBox ![-1, -1] ![1, 1] := by
  ext y; constructor
  · rintro ⟨α, hα, rfl⟩; have hdom := equiangularClosedBox_subset_openDom hα
    exact ⟨toLp 2 ![Real.tan (α 0), Real.tan (α 1)],
      ⟨(tan_mem_Icc_iff hdom.1).mpr hα.1, (tan_mem_Icc_iff hdom.2).mpr hα.2⟩, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    have hdom := arctanVec_mem_openDom ξ
    exact ⟨arctanVec ξ, ⟨(tan_mem_Icc_iff hdom.1).mp ((Real.tan_arctan (ξ 0)).symm ▸ hξ.1),
      (tan_mem_Icc_iff hdom.2).mp ((Real.tan_arctan (ξ 1)).symm ▸ hξ.2)⟩,
      equiangularChart_arctanVec a i ξ⟩
/-- Image equivalence on open face squares: `equiangularChart a i '' (-π/4, π/4)²` coincides with
`gnomonicChart a i '' (-1, 1)²`. -/
theorem image_equiangularChart_openBox (a : ℝ) (i : Fin 6) :
    equiangularChart a i '' equiangularOpenBox =
      gnomonicChart a i '' openParamBox ![-1, -1] ![1, 1] := by
  ext y; constructor
  · rintro ⟨α, hα, rfl⟩
    have hdom := equiangularClosedBox_subset_openDom (openParamBox_subset_closedParamBox _ _ hα)
    exact ⟨toLp 2 ![Real.tan (α 0), Real.tan (α 1)],
      ⟨(tan_mem_Ioo_iff hdom.1).mpr hα.1, (tan_mem_Ioo_iff hdom.2).mpr hα.2⟩, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    have hdom := arctanVec_mem_openDom ξ
    exact ⟨arctanVec ξ, ⟨(tan_mem_Ioo_iff hdom.1).mp ((Real.tan_arctan (ξ 0)).symm ▸ hξ.1),
      (tan_mem_Ioo_iff hdom.2).mp ((Real.tan_arctan (ξ 1)).symm ▸ hξ.2)⟩,
      equiangularChart_arctanVec a i ξ⟩
/-- The six closed equi-angular cubed-sphere patches on `[-π/4, π/4]²` cover `sphereSurface a`
(`0 < a`). -/
theorem sphereSurface_eq_iUnion_equiangularChart {a : ℝ} (ha : 0 < a) :
    sphereSurface a = ⋃ i : Fin 6, ofLp '' (equiangularChart a i '' equiangularClosedBox) := by
  simp_rw [image_equiangularChart_closedBox]; exact sphereSurface_eq_iUnion_gnomonicChart ha
/-- Distinct open equi-angular cubed-sphere patches on `(-π/4, π/4)²` are pairwise disjoint
(`0 < a`). -/
theorem pairwise_disjoint_openImage_equiangularChart {a : ℝ} (ha : 0 < a) :
    Pairwise fun i j : Fin 6 ↦
      Disjoint (equiangularChart a i '' equiangularOpenBox)
        (equiangularChart a j '' equiangularOpenBox) := by
  intro i j hij; rw [image_equiangularChart_openBox, image_equiangularChart_openBox]
  exact pairwise_disjoint_openImage_gnomonicChart ha hij
/-- Along every paired seam `p` and `cubedSphereSeam p` on `[-π/4, π/4]²`, `equiangularChart`
traces the exact same spatial curve in `ℝ³` for all `θ : ℝ` without parameter reversal. -/
theorem equiangularChart_boxSideParam_seam (a : ℝ) (p : Fin 6 × Fin 4) (θ : ℝ) :
    equiangularChart a (cubedSphereSeam p).1
        (boxSideParam ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4]
          (cubedSphereSeam p).2 θ) =
      equiangularChart a p.1
        (boxSideParam ![-(Real.pi / 4), -(Real.pi / 4)] ![Real.pi / 4, Real.pi / 4] p.2 θ) := by
  have htan_side : ∀ s : Fin 4,
      (toLp 2
        ![Real.tan ((boxSideParam ![-(Real.pi / 4), -(Real.pi / 4)]
            ![Real.pi / 4, Real.pi / 4] s θ) 0),
          Real.tan ((boxSideParam ![-(Real.pi / 4), -(Real.pi / 4)]
            ![Real.pi / 4, Real.pi / 4] s θ) 1)] : ℝ²) =
        boxSideParam ![-1, -1] ![1, 1] s (Real.tan θ) := fun s ↦ by
    fin_cases s <;> ext k <;> fin_cases k <;> simp [Real.tan_pi_div_four]
  rw [equiangularChart_def, equiangularChart_def, htan_side, htan_side]
  exact gnomonicChart_boxSideParam_seam a p (Real.tan θ)

end Papers.arxiv_2310_16237

end
