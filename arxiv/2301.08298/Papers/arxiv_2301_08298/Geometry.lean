module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology

/-!
# Planar Geometry, Symmetries, and Subtriangle Separation of the Sierpinski Gasket

This module formalizes the planar Euclidean geometry of the Sierpinski gasket $S \subset
\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) for Marta Llorente, María Eugenia Mera, and Manuel
Morán, *"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Planar coordinates, similitudes, and similarity dimension**: `euclideanVec2`,
   `sierpinskiShift`, `sierpinskiVertex`, `sierpinskiSim`,
   `isHyperbolicIFSWith_sierpinskiSim`, `dist_wordMap_sierpinskiSim`, and
   `sierpinskiDim` ($s = \log 3 / \log 2$).
2. **Gasket $S$, coding map $\pi$, cylinders $S_w$, convex triangle $T$, and connectedness**:
   `sierpinskiGasket`, `sierpinskiCodingMap`, `sierpinskiCylinder`,
   `sierpinskiTriangle`, `sierpinskiSubtriangle`, diameters, singleton overlaps,
   and `isConnected_sierpinskiGasket`.
3. **Feasible open sets, open rhombus $\mathcal{R}$, OSC/SOSC, and typical balls $\mathcal{B}$**:
   `IsSierpinskiFeasibleOpenSet`, `sierpinskiRhombus`,
   `satisfiesOSC_sierpinskiSim`, and `IsTypicalSierpinskiBall`.
4. **Symmetries $\pi_0, \pi_1, \pi_2, \pi_4$, internal homothety $h$, separation, and barycenter**:
   `sierpinskiReflect`, `sierpinskiReflectH4`, `sierpinskiHomothety`,
   closed-ball separation lemmas, and `sierpinskiBarycenter`.

## Main declarations

- `euclideanVec2`, `sierpinskiShift`, `sierpinskiVertex`,
  `sierpinskiSim`, `sierpinskiDim`, `sierpinskiGasket`,
  `sierpinskiCodingMap`, `sierpinskiCylinder`, `sierpinskiTriangle`,
  `sierpinskiSubtriangle`, `isConnected_sierpinskiGasket`.
- `IsSierpinskiFeasibleOpenSet`, `sierpinskiRhombus`,
  `isSierpinskiFeasibleOpenSet_sierpinskiRhombus`,
  `satisfiesOSC_sierpinskiSim`, `IsTypicalSierpinskiBall`.
- `sierpinskiReflect`, `sierpinskiReflectH4`, `sierpinskiHomothety`,
  `closedBall_inter_subset_zero_union_one`,
  `mem_zero_one_one_and_closedBall_inter_eq`,
  `closedBall_inter_eq_zero_union_one_zero`, `sierpinskiBarycenter`,
  `dist_sierpinskiBarycenter_bounds`.

## Source correspondence

- Section 1.1:
  similitudes, gasket, coding map, cylinders, convex triangle, feasible open sets, open rhombus,
  and typical balls.
- Section 2.1--2.2:
  reflections, internal homothety, ball-cylinder separation lemmas, and connectedness of $S$.
- Section 3:
  `sierpinskiBarycenter` and sharp radius bounds $[\sqrt{3}/12, \sqrt{3}/3]$.

## Formalization Notes

None in the geometric foundations formalized in this module.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-! ### Section 1: Planar Euclidean Helpers, Similitudes, and Similarity Dimension -/

section PlanarIFS

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl
private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates $(x, y)$. -/
@[expose]
noncomputable def euclideanVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
lemma euclideanVec2_def (x y : ℝ) :
    euclideanVec2 x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := rfl
@[simp, grind =] lemma euclideanVec2_apply_zero (x y : ℝ) : euclideanVec2 x y 0 = x := rfl
@[simp, grind =] lemma euclideanVec2_apply_one (x y : ℝ) : euclideanVec2 x y 1 = y := rfl
@[simp] lemma euclideanVec2_eta (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanVec2 (v 0) (v 1) = v := by ext i; rcases fin2_eq i with rfl | rfl <;> rfl
private lemma ext_coord {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by rw [← euclideanVec2_eta u, ← euclideanVec2_eta v, h0, h1]
lemma euclideanVec2_zero_zero : euclideanVec2 0 0 = 0 := ext_coord rfl rfl
@[simp, grind =] lemma euclideanVec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    euclideanVec2 x₁ y₁ = euclideanVec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
@[simp] lemma euclideanVec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanVec2 x₁ y₁ + euclideanVec2 x₂ y₂ = euclideanVec2 (x₁ + x₂) (y₁ + y₂) :=
  ext_coord rfl rfl
@[simp] lemma euclideanVec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanVec2 x₁ y₁ - euclideanVec2 x₂ y₂ = euclideanVec2 (x₁ - x₂) (y₁ - y₂) :=
  ext_coord rfl rfl
@[simp] lemma euclideanVec2_neg (x y : ℝ) :
    -euclideanVec2 x y = euclideanVec2 (-x) (-y) := ext_coord rfl rfl
@[simp] lemma smul_euclideanVec2 (c x y : ℝ) :
    c • euclideanVec2 x y = euclideanVec2 (c * x) (c * y) := ext_coord rfl rfl

/-- Squared Euclidean norm $\|(x, y)\|^2 = x^2 + y^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_euclideanVec2 (x y : ℝ) : ‖euclideanVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
@[simp] theorem norm_euclideanVec2 (x y : ℝ) :
    ‖euclideanVec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (euclideanVec2 x y)), norm_sq_euclideanVec2]

/-- Squared Euclidean distance $\mathrm{dist}((x_1, y_1), (x_2, y_2))^2 = (x_1 - x_2)^2 +
(y_1 - y_2)^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_euclideanVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclideanVec2 x₁ y₁) (euclideanVec2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, euclideanVec2_sub, norm_sq_euclideanVec2]
@[simp] theorem dist_euclideanVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclideanVec2 x₁ y₁) (euclideanVec2 x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, euclideanVec2_sub, norm_euclideanVec2]
private lemma dist_sq_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [← dist_sq_euclideanVec2 (u 0) (u 1) (v 0) (v 1), euclideanVec2_eta, euclideanVec2_eta]
private lemma continuous_coord (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
private lemma continuous_euclideanVec2_of_continuous {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ euclideanVec2 (f x) (g x) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  rcases fin2_eq i with rfl | rfl; exacts [hf, hg]

/-- Translation vectors $v_0 = (0, 0)$, $v_1 = (1/2, 0)$, and $v_2 = (1/4, \sqrt{3}/4)$ defining
the Sierpinski gasket similitudes in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def sierpinskiShift (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := match i with
  | 0 => euclideanVec2 0 0 | 1 => euclideanVec2 (1 / 2) 0
  | 2 => euclideanVec2 (1 / 4) (Real.sqrt 3 / 4)
lemma sierpinskiShift_def (i : Fin 3) :
    sierpinskiShift i = match i with
      | 0 => euclideanVec2 0 0 | 1 => euclideanVec2 (1 / 2) 0
      | 2 => euclideanVec2 (1 / 4) (Real.sqrt 3 / 4) := rfl
@[simp, grind =] lemma sierpinskiShift_zero : sierpinskiShift 0 = euclideanVec2 0 0 := rfl
@[simp, grind =] lemma sierpinskiShift_one : sierpinskiShift 1 = euclideanVec2 (1 / 2) 0 := rfl
@[simp, grind =] lemma sierpinskiShift_two :
    sierpinskiShift 2 = euclideanVec2 (1 / 4) (Real.sqrt 3 / 4) := rfl

/-- Vertices $z_i = 2 v_i$ ($i \in \{0, 1, 2\}$) of the unit equilateral triangle:
$z_0 = (0, 0)$, $z_1 = (1, 0)$, and $z_2 = (1/2, \sqrt{3}/2)$. -/
@[expose] noncomputable def sierpinskiVertex (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • sierpinskiShift i
lemma sierpinskiVertex_def (i : Fin 3) : sierpinskiVertex i = (2 : ℝ) • sierpinskiShift i := rfl
@[simp, grind =] lemma sierpinskiVertex_zero : sierpinskiVertex 0 = euclideanVec2 0 0 := by
  rw [sierpinskiVertex_def, sierpinskiShift_zero, smul_euclideanVec2]; norm_num
@[simp, grind =] lemma sierpinskiVertex_one : sierpinskiVertex 1 = euclideanVec2 1 0 := by
  rw [sierpinskiVertex_def, sierpinskiShift_one, smul_euclideanVec2]; norm_num
@[simp, grind =] lemma sierpinskiVertex_two :
    sierpinskiVertex 2 = euclideanVec2 (1 / 2) (Real.sqrt 3 / 2) := by
  rw [sierpinskiVertex_def, sierpinskiShift_two, smul_euclideanVec2]; ring_nf

/-- Any two distinct vertices $z_i \ne z_j$ lie at unit Euclidean distance $\mathrm{dist}(z_i, z_j)
= 1$. -/
theorem dist_sierpinskiVertex_of_ne {i j : Fin 3} (hij : i ≠ j) :
    dist (sierpinskiVertex i) (sierpinskiVertex j) = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · simp
  · simp only [sierpinskiVertex_zero, sierpinskiVertex_two, dist_sq_euclideanVec2]
    ring_nf; rw [hsq3]; ring
  · simp
  · exact (hij rfl).elim
  · simp only [sierpinskiVertex_one, sierpinskiVertex_two, dist_sq_euclideanVec2]
    ring_nf; rw [hsq3]; ring
  · simp only [sierpinskiVertex_two, sierpinskiVertex_zero, dist_sq_euclideanVec2]
    ring_nf; rw [hsq3]; ring
  · simp only [sierpinskiVertex_two, sierpinskiVertex_one, dist_sq_euclideanVec2]
    ring_nf; rw [hsq3]; ring
  · exact (hij rfl).elim
/-- The three vertices $z_0, z_1, z_2$ are pairwise distinct. -/
theorem injective_sierpinskiVertex : Function.Injective sierpinskiVertex := fun _ _ hij ↦ by
  by_contra hne; have h1 := dist_sierpinskiVertex_of_ne hne; rw [hij, dist_self] at h1
  norm_num at h1

/-- The three contracting similitudes $f_i(x) = \tfrac{1}{2} x + v_i$ ($i \in \{0, 1, 2\}$)
generating the Sierpinski gasket on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def sierpinskiSim (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x + sierpinskiShift i
lemma sierpinskiSim_def (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiSim i x = (1 / 2 : ℝ) • x + sierpinskiShift i := rfl
@[simp] lemma sierpinskiSim_apply_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    sierpinskiSim i x k = (1 / 2 : ℝ) * x k + sierpinskiShift i k := rfl
/-- Each vertex $z_i$ is the fixed point of the corresponding similitude $f_i$. -/
@[simp, grind =] theorem sierpinskiSim_vertex_self (i : Fin 3) :
    sierpinskiSim i (sierpinskiVertex i) = sierpinskiVertex i := by
  rw [sierpinskiSim_def, sierpinskiVertex_def, smul_smul]; norm_num
  exact (two_smul ℝ (sierpinskiShift i)).symm
/-- Symmetry of midpoint vertices: $f_i(z_j) = f_j(z_i)$ for all $i, j \in \{0, 1, 2\}$. -/
theorem sierpinskiSim_vertex_comm (i j : Fin 3) :
    sierpinskiSim i (sierpinskiVertex j) = sierpinskiSim j (sierpinskiVertex i) := by
  ext k; simp only [sierpinskiSim_apply_coord, sierpinskiVertex_def]; dsimp; ring
/-- Exact distance contraction $\mathrm{dist}(f_i(x), f_i(y)) = \tfrac{1}{2} \mathrm{dist}(x, y)$
for each Sierpinski similitude $f_i$. -/
@[simp] theorem dist_sierpinskiSim (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (sierpinskiSim i x) (sierpinskiSim i y) = (1 / 2 : ℝ) * dist x y := by
  rw [sierpinskiSim_def, sierpinskiSim_def, dist_eq_norm, dist_eq_norm,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
/-- Every branch $f_i$ of the Sierpinski IFS is injective. -/
theorem injective_sierpinskiSim (i : Fin 3) : Function.Injective (sierpinskiSim i) :=
  fun x y hxy ↦ dist_eq_zero.mp (by
    have hd := dist_sierpinskiSim i x y; rw [hxy, dist_self] at hd; linarith)
/-- Every branch $f_i$ of the Sierpinski IFS is bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_sierpinskiSim (i : Fin 3) : Function.Bijective (sierpinskiSim i) :=
  ⟨injective_sierpinskiSim i, fun y ↦ ⟨(2 : ℝ) • (y - sierpinskiShift i), by
    ext k; simp only [sierpinskiSim_apply_coord]; dsimp; ring⟩⟩
/-- The Sierpinski IFS satisfies `Dynamics.IsInjectiveIFS`. -/
theorem isInjectiveIFS_sierpinskiSim : IsInjectiveIFS sierpinskiSim :=
  isInjectiveIFS_iff.mpr injective_sierpinskiSim
/-- Each branch $f_i$ is a contracting similarity with contraction ratio $1/2$. -/
theorem isContractingSimilarity_sierpinskiSim (i : Fin 3) :
    IsContractingSimilarity (1 / 2) (sierpinskiSim i) :=
  isContractingSimilarity_iff.mpr ⟨by norm_num, by norm_num, dist_sierpinskiSim i⟩
/-- The Sierpinski IFS $\Psi = \{f_0, f_1, f_2\}$ is hyperbolic with contraction factor $1/2$. -/
theorem isHyperbolicIFSWith_sierpinskiSim : IsHyperbolicIFSWith (1 / 2) sierpinskiSim :=
  isHyperbolicIFSWith_iff.mpr ⟨by norm_num, fun i ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_sierpinskiSim]; push_cast; exact le_rfl⟩
/-- Exact distance scaling $\mathrm{dist}(f_w(x), f_w(y)) = (1/2)^{|w|} \mathrm{dist}(x, y)$ for
composite word maps $f_w$. -/
@[simp] theorem dist_wordMap_sierpinskiSim (w : Word (Fin 3)) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (wordMap sierpinskiSim w x) (wordMap sierpinskiSim w y) =
      (1 / 2 : ℝ) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordMap_cons, List.length_cons, pow_succ', Function.comp_apply, Function.comp_apply,
      dist_sierpinskiSim, ih, mul_assoc]
/-- Image of a closed ball under $f_i$: $f_i(B(x, d)) = B(f_i(x), \tfrac{1}{2} d)$. -/
theorem image_sierpinskiSim_closedBall (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiSim i '' Metric.closedBall x d =
      Metric.closedBall (sierpinskiSim i x) ((1 / 2 : ℝ) * d) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_closedBall, dist_sierpinskiSim]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (by norm_num)
  · intro hy; obtain ⟨z, rfl⟩ := (bijective_sierpinskiSim i).2 y
    refine ⟨z, Metric.mem_closedBall.mpr ?_, rfl⟩
    have h := Metric.mem_closedBall.mp hy; rw [dist_sierpinskiSim] at h; linarith

/-- Similarity dimension $s = \dim S = \frac{\log 3}{\log 2}$ of the Sierpinski gasket. -/
@[expose] noncomputable def sierpinskiDim : ℝ := Real.log 3 / Real.log 2
lemma sierpinskiDim_def : sierpinskiDim = Real.log 3 / Real.log 2 := rfl
/-- The similarity dimension $s = \log 3 / \log 2$ is strictly positive. -/
theorem sierpinskiDim_pos : 0 < sierpinskiDim :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
/-- The similarity dimension $s = \log 3 / \log 2$ satisfies $1 < s$. -/
theorem one_lt_sierpinskiDim : 1 < sierpinskiDim := by
  rw [sierpinskiDim_def, one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)
/-- The similarity dimension $s = \log 3 / \log 2$ satisfies $s < 2$. -/
theorem sierpinskiDim_lt_two : sierpinskiDim < 2 := by
  rw [sierpinskiDim_def, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlog4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    calc (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 := by norm_num
      _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) := (Real.log_pow 2 2).symm
      _ = Real.log 4 := by norm_num
  rw [hlog4]; exact Real.log_lt_log (by norm_num) (by norm_num)
/-- Base-$2$ scaling identity $2^s = 3$ for $s = \log 3 / \log 2$. -/
@[simp] theorem two_rpow_sierpinskiDim : (2 : ℝ) ^ sierpinskiDim = 3 := by
  rw [sierpinskiDim_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]
/-- Contraction ratio power $(1/2)^s = 1/3$ for $s = \log 3 / \log 2$. -/
theorem half_rpow_sierpinskiDim : (1 / 2 : ℝ) ^ sierpinskiDim = 1 / 3 := by
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), two_rpow_sierpinskiDim, one_div]
/-- Moran similarity-dimension equation $\sum_{i = 0}^2 (1/2)^s = 1$. -/
theorem sum_half_rpow_sierpinskiDim : (∑ _i : Fin 3, (1 / 2 : ℝ) ^ sierpinskiDim) = 1 := by
  rw [half_rpow_sierpinskiDim]; norm_num
end PlanarIFS

/-! ### Section 2: Sierpinski Gasket, Coding Map, Cylinders, Triangle, and Connectedness -/

section GasketTriangleAndConnectedness

/-- The Sierpinski gasket $S \subset \mathbb{R}^2$, defined as the unique nonempty compact
attractor of `Dynamics.sierpinskiSim`. -/
@[expose]
noncomputable def sierpinskiGasket : Set (EuclideanSpace ℝ (Fin 2)) :=
  (isHyperbolicIFSWith_sierpinskiSim.attractor : Set (EuclideanSpace ℝ (Fin 2)))
lemma sierpinskiGasket_def :
    sierpinskiGasket =
      (isHyperbolicIFSWith_sierpinskiSim.attractor : Set (EuclideanSpace ℝ (Fin 2))) := rfl
/-- The Sierpinski gasket $S$ is compact. -/
theorem isCompact_sierpinskiGasket : IsCompact sierpinskiGasket :=
  isHyperbolicIFSWith_sierpinskiSim.attractor.isCompact
/-- The Sierpinski gasket $S$ is closed. -/
theorem isClosed_sierpinskiGasket : IsClosed sierpinskiGasket := isCompact_sierpinskiGasket.isClosed
/-- The Sierpinski gasket $S$ is bounded. -/
theorem isBounded_sierpinskiGasket : Bornology.IsBounded sierpinskiGasket :=
  isCompact_sierpinskiGasket.isBounded
/-- The Sierpinski gasket $S$ is nonempty. -/
theorem sierpinskiGasket_nonempty : sierpinskiGasket.Nonempty :=
  isHyperbolicIFSWith_sierpinskiSim.attractor.nonempty

/-- Self-similar decomposition $S = \bigcup_{i = 0}^2 f_i(S)$ of the Sierpinski gasket. -/
theorem sierpinskiGasket_eq_iUnion :
    sierpinskiGasket = ⋃ i : Fin 3, sierpinskiSim i '' sierpinskiGasket := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sierpinskiSim.attractor_eq]
  exact (iUnion_image_attractor isHyperbolicIFSWith_sierpinskiSim.isHyperbolicIFS).symm
/-- Fixed-point identity $F(S) = S$ for the set-level Hutchinson operator on $S$. -/
theorem setHutchinsonOp_sierpinskiGasket :
    setHutchinsonOp sierpinskiSim sierpinskiGasket = sierpinskiGasket := by
  rw [setHutchinsonOp_apply, ← sierpinskiGasket_eq_iUnion]
/-- Forward invariance $f_i(S) \subseteq S$ of the Sierpinski gasket under each branch $f_i$. -/
theorem image_sierpinskiSim_sierpinskiGasket_subset (i : Fin 3) :
    sierpinskiSim i '' sierpinskiGasket ⊆ sierpinskiGasket := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sierpinskiSim.attractor_eq]
  exact image_attractor_subset isHyperbolicIFSWith_sierpinskiSim.isHyperbolicIFS i

/-- Uniqueness of the Sierpinski gasket: any nonempty compact set $K \subset \mathbb{R}^2$
satisfying $\bigcup_{i = 0}^2 f_i(K) = K$ equals $S$. -/
theorem eq_sierpinskiGasket_of_isCompact_nonempty {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : Fin 3, sierpinskiSim i '' K) = K) : K = sierpinskiGasket := by
  let B : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) := ⟨⟨K, hK_comp⟩, hK_ne⟩
  have hB : B = isHyperbolicIFSWith_sierpinskiSim.isHyperbolicIFS.attractor :=
    eq_attractor_of_iUnion_image_eq isHyperbolicIFSWith_sierpinskiSim.isHyperbolicIFS hK_eq
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sierpinskiSim.attractor_eq]
  exact congr_arg SetLike.coe hB

/-- The canonical geometric coding map $\pi : (\mathbb{N} \to \mathrm{Fin}\,3) \to
\mathbb{R}^2$ onto the Sierpinski gasket $S$. -/
@[expose]
noncomputable def sierpinskiCodingMap : (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 2) :=
  (existsUnique_codingMap isHyperbolicIFSWith_sierpinskiSim).choose
lemma sierpinskiCodingMap_def :
    sierpinskiCodingMap = (existsUnique_codingMap isHyperbolicIFSWith_sierpinskiSim).choose := rfl
/-- `Dynamics.sierpinskiCodingMap` satisfies `Dynamics.IsCodingMap` for `(sierpinskiSim, S)`. -/
theorem isCodingMap_sierpinskiCodingMap :
    IsCodingMap sierpinskiSim sierpinskiGasket sierpinskiCodingMap :=
  (existsUnique_codingMap isHyperbolicIFSWith_sierpinskiSim).choose_spec.1
/-- The range of `Dynamics.sierpinskiCodingMap` equals `Dynamics.sierpinskiGasket`. -/
@[simp] theorem range_sierpinskiCodingMap :
    Set.range sierpinskiCodingMap = sierpinskiGasket := isCodingMap_sierpinskiCodingMap.range_eq
@[simp] lemma sierpinskiCodingMap_seqPrepend (i : Fin 3) (ω : ℕ → Fin 3) :
    sierpinskiCodingMap (seqPrepend i ω) = sierpinskiSim i (sierpinskiCodingMap ω) :=
  isCodingMap_sierpinskiCodingMap.map_seqPrepend i ω

/-- Every constant symbolic sequence $(i, i, i, \dots)$ projects to the vertex $z_i$. -/
@[simp] theorem sierpinskiCodingMap_const (i : Fin 3) :
    sierpinskiCodingMap (fun _ ↦ i) = sierpinskiVertex i := by
  have hprep : seqPrepend i (fun _ : ℕ ↦ i) = (fun _ : ℕ ↦ i) := by funext n; cases n <;> rfl
  have hfix : sierpinskiSim i (sierpinskiCodingMap (fun _ ↦ i)) =
      sierpinskiCodingMap (fun _ ↦ i) := by rw [← sierpinskiCodingMap_seqPrepend, hprep]
  have hd := dist_sierpinskiSim i (sierpinskiCodingMap (fun _ ↦ i)) (sierpinskiVertex i)
  rw [hfix, sierpinskiSim_vertex_self] at hd; exact dist_eq_zero.mp (by linarith)
/-- Every equilateral vertex $z_i$ belongs to the Sierpinski gasket $S$. -/
@[simp] theorem sierpinskiVertex_mem_sierpinskiGasket (i : Fin 3) :
    sierpinskiVertex i ∈ sierpinskiGasket := by
  rw [← sierpinskiCodingMap_const i]; exact isCodingMap_sierpinskiCodingMap.mem_attractor _

/-- The geometric coding map $\pi : (\mathbb{N} \to \mathrm{Fin}\,3) \to \mathbb{R}^2$ is not
injective: $\pi(0, 1, 1, \dots) = \pi(1, 0, 0, \dots) = (1/2, 0)$. -/
theorem not_injective_sierpinskiCodingMap : ¬ Function.Injective sierpinskiCodingMap := by
  intro hinj
  let ω₀ : ℕ → Fin 3 := seqPrepend 0 (fun _ ↦ 1)
  let ω₁ : ℕ → Fin 3 := seqPrepend 1 (fun _ ↦ 0)
  have heq : sierpinskiCodingMap ω₀ = sierpinskiCodingMap ω₁ := by
    simp only [ω₀, ω₁, sierpinskiCodingMap_seqPrepend, sierpinskiCodingMap_const]
    exact sierpinskiSim_vertex_comm 0 1
  have h01 : (0 : Fin 3) = 1 := by simpa [ω₀, ω₁] using congr_fun (hinj heq) 0
  omega

/-- The $k$-th generation cylinder set $S_w = f_w(S)$ of the Sierpinski gasket ($S_{[]} = S$). -/
@[expose] noncomputable def sierpinskiCylinder (w : Word (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 2)) := ifsCell sierpinskiSim sierpinskiGasket w
lemma sierpinskiCylinder_def (w : Word (Fin 3)) :
    sierpinskiCylinder w = ifsCell sierpinskiSim sierpinskiGasket w := rfl
lemma sierpinskiCylinder_eq_image_wordMap (w : Word (Fin 3)) :
    sierpinskiCylinder w = wordMap sierpinskiSim w '' sierpinskiGasket :=
  ifsCell_def sierpinskiSim sierpinskiGasket w
@[simp, grind =] lemma sierpinskiCylinder_nil : sierpinskiCylinder [] = sierpinskiGasket :=
  ifsCell_nil sierpinskiSim sierpinskiGasket
@[simp, grind =] lemma sierpinskiCylinder_cons (i : Fin 3) (w : Word (Fin 3)) :
    sierpinskiCylinder (i :: w) = sierpinskiSim i '' sierpinskiCylinder w :=
  ifsCell_cons sierpinskiSim sierpinskiGasket i w
lemma sierpinskiCylinder_singleton (i : Fin 3) :
    sierpinskiCylinder [i] = sierpinskiSim i '' sierpinskiGasket :=
  ifsCell_singleton sierpinskiSim sierpinskiGasket i
lemma sierpinskiCylinder_append (w₁ w₂ : Word (Fin 3)) :
    sierpinskiCylinder (w₁ ++ w₂) = wordMap sierpinskiSim w₁ '' sierpinskiCylinder w₂ :=
  ifsCell_append sierpinskiSim sierpinskiGasket w₁ w₂
/-- Every cylinder $S_w$ is contained in the Sierpinski gasket $S$. -/
theorem sierpinskiCylinder_subset_sierpinskiGasket (w : Word (Fin 3)) :
    sierpinskiCylinder w ⊆ sierpinskiGasket :=
  ifsCell_subset_of_mapsTo image_sierpinskiSim_sierpinskiGasket_subset w
/-- Extending a word shrinks the corresponding cylinder: $S_{w_1 w_2} \subseteq S_{w_1}$. -/
theorem sierpinskiCylinder_append_subset (w₁ w₂ : Word (Fin 3)) :
    sierpinskiCylinder (w₁ ++ w₂) ⊆ sierpinskiCylinder w₁ := by
  rw [sierpinskiCylinder_append, sierpinskiCylinder_eq_image_wordMap]
  exact image_mono (sierpinskiCylinder_subset_sierpinskiGasket w₂)
/-- Every cylinder $S_w$ is compact. -/
theorem isCompact_sierpinskiCylinder (w : Word (Fin 3)) : IsCompact (sierpinskiCylinder w) :=
  isCompact_ifsCell isHyperbolicIFSWith_sierpinskiSim.continuous isCompact_sierpinskiGasket w
/-- Every cylinder $S_w$ is nonempty. -/
theorem sierpinskiCylinder_nonempty (w : Word (Fin 3)) : (sierpinskiCylinder w).Nonempty :=
  ifsCell_nonempty sierpinskiGasket_nonempty w

/-- Decomposition of $S$ into its three first-generation cylinders $S_0 \cup S_1 \cup S_2$. -/
theorem sierpinskiGasket_eq_union_three :
    sierpinskiGasket =
      sierpinskiCylinder [0] ∪ sierpinskiCylinder [1] ∪ sierpinskiCylinder [2] := by
  ext x; rw [sierpinskiGasket_eq_iUnion]
  simp only [mem_iUnion, mem_union, sierpinskiCylinder_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by
      rcases fin3_eq i with rfl | rfl | rfl
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi,
    fun h ↦ by rcases h with (h0 | h1) | h2; exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]⟩

/-- Decomposition of any cylinder $S_w$ into $S_{w0} \cup S_{w1} \cup S_{w2}$. -/
theorem sierpinskiCylinder_eq_union_children (w : Word (Fin 3)) :
    sierpinskiCylinder w =
      sierpinskiCylinder (w ++ [0]) ∪ sierpinskiCylinder (w ++ [1]) ∪
        sierpinskiCylinder (w ++ [2]) := by
  rw [sierpinskiCylinder_append, sierpinskiCylinder_append, sierpinskiCylinder_append,
    ← image_union, ← image_union, ← sierpinskiGasket_eq_union_three,
    ← sierpinskiCylinder_eq_image_wordMap]

/-- The solid equilateral triangle $T = \mathrm{conv}\{z_0, z_1, z_2\} \subset \mathbb{R}^2$. -/
@[expose] noncomputable def sierpinskiTriangle :
    Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range sierpinskiVertex)
lemma sierpinskiTriangle_def : sierpinskiTriangle = convexHull ℝ (Set.range sierpinskiVertex) := rfl
/-- The solid subtriangle $T_w = f_w(T)$ associated with a finite word $w \in \{0, 1, 2\}^*$. -/
@[expose] noncomputable def sierpinskiSubtriangle
    (w : Word (Fin 3)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  wordMap sierpinskiSim w '' sierpinskiTriangle
lemma sierpinskiSubtriangle_def (w : Word (Fin 3)) :
    sierpinskiSubtriangle w = wordMap sierpinskiSim w '' sierpinskiTriangle := rfl
@[simp, grind =] lemma sierpinskiSubtriangle_nil : sierpinskiSubtriangle [] = sierpinskiTriangle :=
  by simp [sierpinskiSubtriangle_def]
@[simp, grind =] lemma sierpinskiSubtriangle_cons (i : Fin 3) (w : Word (Fin 3)) :
    sierpinskiSubtriangle (i :: w) = sierpinskiSim i '' sierpinskiSubtriangle w := by
  simp [sierpinskiSubtriangle_def, image_comp]
lemma sierpinskiSubtriangle_singleton (i : Fin 3) :
    sierpinskiSubtriangle [i] = sierpinskiSim i '' sierpinskiTriangle := by
  simp [sierpinskiSubtriangle_def]
/-- The equilateral triangle $T$ is convex. -/
theorem convex_sierpinskiTriangle : Convex ℝ sierpinskiTriangle := convex_convexHull ℝ _
/-- Every vertex $z_i$ belongs to $T$. -/
@[simp] theorem sierpinskiVertex_mem_sierpinskiTriangle (i : Fin 3) :
    sierpinskiVertex i ∈ sierpinskiTriangle := subset_convexHull ℝ _ ⟨i, rfl⟩
/-- The equilateral triangle $T$ is nonempty. -/
theorem sierpinskiTriangle_nonempty : sierpinskiTriangle.Nonempty :=
  ⟨sierpinskiVertex 0, sierpinskiVertex_mem_sierpinskiTriangle 0⟩
/-- The equilateral triangle $T$ is compact. -/
theorem isCompact_sierpinskiTriangle : IsCompact sierpinskiTriangle :=
  (Set.finite_range sierpinskiVertex).isCompact_convexHull ℝ

/-- Exact linear-inequality characterization of the equilateral triangle $T$:
$x \in T \iff 0 \le x_1 \wedge x_1 \le \sqrt{3}\, x_0 \wedge x_1 \le \sqrt{3}\, (1 - x_0)$. -/
theorem mem_sierpinskiTriangle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sierpinskiTriangle ↔
      0 ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 * x 0 ∧ x 1 ≤ Real.sqrt 3 * (1 - x 0) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · let H : Set (EuclideanSpace ℝ (Fin 2)) :=
      {u | 0 ≤ u 1 ∧ u 1 ≤ Real.sqrt 3 * u 0 ∧ u 1 ≤ Real.sqrt 3 * (1 - u 0)}
    refine fun hx ↦ convexHull_min (t := H) ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; rcases fin3_eq i with rfl | rfl | rfl
      · simp [H]
      · simp [H, hs3.le]
      · simp only [H, Set.mem_ofPred_eq, sierpinskiVertex_two, euclideanVec2_apply_zero,
          euclideanVec2_apply_one]
        exact ⟨by positivity, by linarith, by linarith⟩
    · intro u ⟨hu0, hu1, hu2⟩ v ⟨hv0, hv1, hv2⟩ a b ha hb hab
      change 0 ≤ a * u 1 + b * v 1 ∧ a * u 1 + b * v 1 ≤ Real.sqrt 3 * (a * u 0 + b * v 0) ∧
        a * u 1 + b * v 1 ≤ Real.sqrt 3 * (1 - (a * u 0 + b * v 0))
      have hcomb : 1 - (a * u 0 + b * v 0) = a * (1 - u 0) + b * (1 - v 0) := by
        linear_combination -hab
      refine ⟨add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0), by nlinarith, ?_⟩
      rw [hcomb]; nlinarith
  · rintro ⟨hx0, hx1, hx2⟩
    let c₂ := 2 * x 1 / Real.sqrt 3; let c₁ := x 0 - x 1 / Real.sqrt 3
    let c₀ := 1 - x 0 - x 1 / Real.sqrt 3
    have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) hs3.le
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; rw [sub_nonneg, div_le_iff₀ hs3]; linarith
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; rw [sub_nonneg, div_le_iff₀ hs3]; linarith
    have hsum : c₀ + (c₁ + c₂) = 1 := by dsimp [c₀, c₁, c₂]; ring
    rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with h12_zero | h12_pos
    · have hc₂0 : c₂ = 0 := by linarith
      have hc₁0 : c₁ = 0 := by linarith
      have hx1_eq : x 1 = 0 := by
        rcases div_eq_zero_iff.mp hc₂0 with h | h; · linarith
        · exact absurd h hs3.ne'
      have hx0_eq : x 0 = 0 := by dsimp [c₁] at hc₁0; rw [hx1_eq] at hc₁0; linarith
      rw [ext_coord (by simp [hx0_eq]) (by simp [hx1_eq] : x 1 = sierpinskiVertex 0 1)]
      exact sierpinskiVertex_mem_sierpinskiTriangle 0
    · let t := c₂ / (c₁ + c₂)
      have ht0 : 0 ≤ t := div_nonneg hc₂ h12_pos.le
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one h12_pos]; linarith
      let p := (1 - t) • sierpinskiVertex 1 + t • sierpinskiVertex 2
      have hp : p ∈ sierpinskiTriangle :=
        convex_sierpinskiTriangle (sierpinskiVertex_mem_sierpinskiTriangle 1)
          (sierpinskiVertex_mem_sierpinskiTriangle 2) ht1 ht0 (sub_add_cancel 1 t)
      have hxp := convex_sierpinskiTriangle (sierpinskiVertex_mem_sierpinskiTriangle 0) hp
        hc₀ h12_pos.le hsum
      have hmul1 : (c₁ + c₂) * (1 - t) = c₁ := by dsimp [t]; field_simp [h12_pos.ne']; ring
      have hmul2 : (c₁ + c₂) * t = c₂ := mul_div_cancel₀ c₂ h12_pos.ne'
      have hp_eq : c₀ • sierpinskiVertex 0 + (c₁ + c₂) • p = x := by
        dsimp [p]; rw [smul_add, smul_smul, smul_smul, hmul1, hmul2]
        refine ext_coord ?_ ?_
        · change c₀ * (sierpinskiVertex 0) 0 + (c₁ * (sierpinskiVertex 1) 0 +
              c₂ * (sierpinskiVertex 2) 0) = x 0
          simp only [sierpinskiVertex_zero, sierpinskiVertex_one, sierpinskiVertex_two,
            euclideanVec2_apply_zero]; dsimp [c₁, c₂]; ring
        · change c₀ * (sierpinskiVertex 0) 1 + (c₁ * (sierpinskiVertex 1) 1 +
              c₂ * (sierpinskiVertex 2) 1) = x 1
          simp only [sierpinskiVertex_zero, sierpinskiVertex_one, sierpinskiVertex_two,
            euclideanVec2_apply_one]; dsimp [c₁, c₂]; field_simp [hs3.ne']; ring
      rwa [hp_eq] at hxp
/-- Every branch $f_i$ maps the equilateral triangle $T$ into itself. -/
theorem image_sierpinskiSim_sierpinskiTriangle_subset (i : Fin 3) :
    sierpinskiSim i '' sierpinskiTriangle ⊆ sierpinskiTriangle := by
  rintro _ ⟨u, hu, rfl⟩
  rcases mem_sierpinskiTriangle_iff.mp hu with ⟨hu0, hu1, hu2⟩
  rw [mem_sierpinskiTriangle_iff]
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
      sierpinskiShift_two, euclideanVec2_apply_zero, euclideanVec2_apply_one] <;>
    exact ⟨by linarith, by linarith, by linarith⟩
/-- The Sierpinski gasket $S$ is contained in the equilateral triangle $T$. -/
theorem sierpinskiGasket_subset_sierpinskiTriangle : sierpinskiGasket ⊆ sierpinskiTriangle := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sierpinskiSim.attractor_eq]
  exact attractor_subset_of_mapsTo isHyperbolicIFSWith_sierpinskiSim.isHyperbolicIFS
    isCompact_sierpinskiTriangle.isClosed sierpinskiTriangle_nonempty
    fun i x hx ↦ image_sierpinskiSim_sierpinskiTriangle_subset i ⟨x, hx, rfl⟩
/-- Every cylinder $S_w$ is contained in the corresponding solid subtriangle $T_w$. -/
theorem sierpinskiCylinder_subset_sierpinskiSubtriangle (w : Word (Fin 3)) :
    sierpinskiCylinder w ⊆ sierpinskiSubtriangle w :=
  image_mono sierpinskiGasket_subset_sierpinskiTriangle
/-- Any two points of the solid equilateral triangle $T$ lie at Euclidean distance at most $1$. -/
theorem dist_le_one_of_mem_sierpinskiTriangle {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiTriangle) (hy : y ∈ sierpinskiTriangle) : dist x y ≤ 1 := by
  have hvertex : ∀ j : Fin 3, sierpinskiTriangle ⊆ Metric.closedBall (sierpinskiVertex j) 1 := by
    intro j; refine convexHull_min (fun _ ⟨i, hi⟩ ↦ ?_) (convex_closedBall _ _)
    subst hi; rw [Metric.mem_closedBall]
    by_cases hij : i = j; · subst hij; simp
    · rw [dist_sierpinskiVertex_of_ne hij]
  have hy_sub : Set.range sierpinskiVertex ⊆ Metric.closedBall y 1 := by
    rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_comm]
    exact Metric.mem_closedBall.mp (hvertex j hy)
  exact Metric.mem_closedBall.mp (convexHull_min hy_sub (convex_closedBall y 1) hx)

/-- The Euclidean diameter of the Sierpinski gasket $S$ equals $1$. -/
@[simp] theorem diam_sierpinskiGasket : Metric.diam sierpinskiGasket = 1 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦
      dist_le_one_of_mem_sierpinskiTriangle (sierpinskiGasket_subset_sierpinskiTriangle hx)
        (sierpinskiGasket_subset_sierpinskiTriangle hy)) ?_
  rw [← dist_sierpinskiVertex_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
  exact Metric.dist_le_diam_of_mem isBounded_sierpinskiGasket
    (sierpinskiVertex_mem_sierpinskiGasket 0) (sierpinskiVertex_mem_sierpinskiGasket 1)

/-- The Euclidean diameter of the $k$-cylinder $S_w$ equals $(1/2)^{|w|}$. -/
@[simp] theorem diam_sierpinskiCylinder (w : Word (Fin 3)) :
    Metric.diam (sierpinskiCylinder w) = (1 / 2 : ℝ) ^ w.length := by
  refine le_antisymm ?_ ?_
  · have hle := diam_ifsCell_le isHyperbolicIFSWith_sierpinskiSim isBounded_sierpinskiGasket w
    rw [diam_sierpinskiGasket, mul_one] at hle; simpa [sierpinskiCylinder_def] using hle
  · have hp (i : Fin 3) : wordMap sierpinskiSim w (sierpinskiVertex i) ∈ sierpinskiCylinder w :=
      ⟨sierpinskiVertex i, sierpinskiVertex_mem_sierpinskiGasket i, rfl⟩
    have hdist : dist (wordMap sierpinskiSim w (sierpinskiVertex 0))
        (wordMap sierpinskiSim w (sierpinskiVertex 1)) = (1 / 2 : ℝ) ^ w.length := by
      rw [dist_wordMap_sierpinskiSim, dist_sierpinskiVertex_of_ne (by decide), mul_one]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isCompact_sierpinskiCylinder w).isBounded (hp 0) (hp 1)

/-- Pairwise intersection of first-generation subtriangles: for $i \ne j$,
$T_i \cap T_j = \{f_i(z_j)\}$. -/
theorem sierpinskiSubtriangle_inter_eq_singleton {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiSubtriangle [i] ∩ sierpinskiSubtriangle [j] =
      {sierpinskiSim i (sierpinskiVertex j)} := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hxi, hxj⟩
    rw [sierpinskiSubtriangle_singleton] at hxi hxj
    rcases hxi with ⟨u, hu, rfl⟩; rcases hxj with ⟨v, hv, hveq⟩
    rcases mem_sierpinskiTriangle_iff.mp hu with ⟨hu0, hu1, hu2⟩
    rcases mem_sierpinskiTriangle_iff.mp hv with ⟨hv0, hv1, hv2⟩
    have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hveq
    have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hveq
    rw [mem_singleton_iff]; congr 1; refine ext_coord ?_ ?_
    all_goals
      rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        first
        | exact (hij rfl).elim
        | (simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
              sierpinskiShift_two, sierpinskiVertex_zero, sierpinskiVertex_one,
              sierpinskiVertex_two, euclideanVec2_apply_zero, euclideanVec2_apply_one] at hc0 hc1 ⊢
           nlinarith)
  · rw [singleton_subset_iff]
    exact ⟨by rw [sierpinskiSubtriangle_singleton]
              exact ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiTriangle j, rfl⟩,
      by rw [sierpinskiSubtriangle_singleton, sierpinskiSim_vertex_comm i j]
         exact ⟨sierpinskiVertex i, sierpinskiVertex_mem_sierpinskiTriangle i, rfl⟩⟩

/-- Pairwise intersection of first-generation gasket cylinders: for $i \ne j$,
$S_i \cap S_j = \{f_i(z_j)\}$. -/
theorem sierpinskiCylinder_inter_eq_singleton {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiCylinder [i] ∩ sierpinskiCylinder [j] =
      {sierpinskiSim i (sierpinskiVertex j)} := by
  refine Subset.antisymm
    ((inter_subset_inter (sierpinskiCylinder_subset_sierpinskiSubtriangle [i])
      (sierpinskiCylinder_subset_sierpinskiSubtriangle [j])).trans
      (sierpinskiSubtriangle_inter_eq_singleton hij).subset) ?_
  rw [singleton_subset_iff]
  exact ⟨by rw [sierpinskiCylinder_singleton]
            exact ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j, rfl⟩,
    by rw [sierpinskiCylinder_singleton, sierpinskiSim_vertex_comm i j]
       exact ⟨sierpinskiVertex i, sierpinskiVertex_mem_sierpinskiGasket i, rfl⟩⟩

/-- An equilateral vertex $z_i$ never lies in a distinct cylinder $S_j$ ($j \ne i$). -/
theorem sierpinskiVertex_notMem_sierpinskiCylinder_singleton {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiVertex i ∉ sierpinskiCylinder [j] := by
  intro hmem
  have hmem_i : sierpinskiVertex i ∈ sierpinskiCylinder [i] := by
    rw [sierpinskiCylinder_singleton, ← sierpinskiSim_vertex_self i]
    exact ⟨sierpinskiVertex i, sierpinskiVertex_mem_sierpinskiGasket i, rfl⟩
  have hinter : sierpinskiVertex i ∈ sierpinskiCylinder [i] ∩ sierpinskiCylinder [j] :=
    ⟨hmem_i, hmem⟩
  rw [sierpinskiCylinder_inter_eq_singleton hij, mem_singleton_iff,
    ← sierpinskiSim_vertex_self i] at hinter
  exact hij (injective_sierpinskiVertex (injective_sierpinskiSim i hinter))

private noncomputable def gasketStage (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (setHutchinsonOp sierpinskiSim)^[m] sierpinskiTriangle

private lemma gasketStage_succ (m : ℕ) :
    gasketStage (m + 1) = setHutchinsonOp sierpinskiSim (gasketStage m) :=
  Function.iterate_succ_apply' _ m _

private lemma gasketStage_eq_biUnion (m : ℕ) :
    gasketStage m = ⋃ w ∈ wordsOfLength (Fin 3) m, sierpinskiSubtriangle w := by
  induction m with
  | zero => simp [gasketStage]
  | succ m ih =>
    rw [gasketStage_succ, setHutchinsonOp_apply, ih]
    ext x; simp only [mem_iUnion, mem_image, mem_wordsOfLength_iff]
    exact ⟨fun ⟨i, y, ⟨w, hw, hy⟩, hxy⟩ ↦
        ⟨i :: w, by simp [hw], by rw [sierpinskiSubtriangle_cons]; exact ⟨y, hy, hxy⟩⟩,
      fun ⟨w, hw, hxw⟩ ↦ by
        cases w with
        | nil => simp at hw
        | cons i u =>
          rw [sierpinskiSubtriangle_cons] at hxw; rcases hxw with ⟨y, hy, rfl⟩
          exact ⟨i, y, ⟨u, Nat.succ.inj hw, hy⟩, rfl⟩⟩

/-- The Sierpinski gasket $S \subset \mathbb{R}^2$ is topologically connected. -/
theorem isConnected_sierpinskiGasket : IsConnected sierpinskiGasket := by
  have hS_sub : ∀ m : ℕ, sierpinskiGasket ⊆ gasketStage m := fun m ↦ by
    induction m with
    | zero => exact sierpinskiGasket_subset_sierpinskiTriangle
    | succ m ih =>
      rw [← setHutchinsonOp_sierpinskiGasket, gasketStage_succ]; exact setHutchinsonOp_mono ih
  have hK_anti : Antitone gasketStage := antitone_nat_of_succ_le fun m ↦ by
    induction m with
    | zero =>
      rw [gasketStage_succ, setHutchinsonOp_apply]
      exact iUnion_subset fun i ↦ image_sierpinskiSim_sierpinskiTriangle_subset i
    | succ m ih =>
      calc gasketStage (m + 2)
          = setHutchinsonOp sierpinskiSim (gasketStage (m + 1)) := gasketStage_succ (m + 1)
        _ ⊆ setHutchinsonOp sierpinskiSim (gasketStage m) := setHutchinsonOp_mono ih
        _ = gasketStage (m + 1) := (gasketStage_succ m).symm
  have hK_comp : ∀ m : ℕ, IsCompact (gasketStage m) := fun m ↦ by
    induction m with
    | zero => exact isCompact_sierpinskiTriangle
    | succ m ih =>
      rw [gasketStage_succ, setHutchinsonOp_apply]
      exact isCompact_iUnion fun i ↦ ih.image (isHyperbolicIFSWith_sierpinskiSim.continuous i)
  have hK_conn : ∀ m : ℕ, IsConnected (gasketStage m) := fun m ↦ by
    induction m with
    | zero => exact convex_sierpinskiTriangle.isConnected sierpinskiTriangle_nonempty
    | succ m ih =>
      let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ sierpinskiSim i '' gasketStage m
      have hA_conn : ∀ i : Fin 3, IsConnected (A i) := fun i ↦
        ih.image (sierpinskiSim i) (isHyperbolicIFSWith_sierpinskiSim.continuous i).continuousOn
      have hz_mem : ∀ i : Fin 3, sierpinskiVertex i ∈ gasketStage m := fun i ↦
        hS_sub m (sierpinskiVertex_mem_sierpinskiGasket i)
      have h01 : (A 0 ∩ A 1).Nonempty :=
        ⟨sierpinskiSim 0 (sierpinskiVertex 1), ⟨sierpinskiVertex 1, hz_mem 1, rfl⟩,
          sierpinskiSim_vertex_comm 0 1 ▸ ⟨sierpinskiVertex 0, hz_mem 0, rfl⟩⟩
      have h012 : ((A 0 ∪ A 1) ∩ A 2).Nonempty :=
        ⟨sierpinskiSim 0 (sierpinskiVertex 2), Or.inl ⟨sierpinskiVertex 2, hz_mem 2, rfl⟩,
          sierpinskiSim_vertex_comm 0 2 ▸ ⟨sierpinskiVertex 0, hz_mem 0, rfl⟩⟩
      have hunion_eq : A 0 ∪ A 1 ∪ A 2 = gasketStage (m + 1) := by
        ext x; rw [gasketStage_succ, setHutchinsonOp_apply]
        simp only [mem_iUnion, mem_union, A]
        exact ⟨fun h ↦ by rcases h with (h0 | h1) | h2; exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩],
          fun ⟨i, hi⟩ ↦ by
            rcases fin3_eq i with rfl | rfl | rfl
            · exact Or.inl (Or.inl hi)
            · exact Or.inl (Or.inr hi)
            · exact Or.inr hi⟩
      exact hunion_eq ▸
        IsConnected.union h012 (IsConnected.union h01 (hA_conn 0) (hA_conn 1)) (hA_conn 2)
  have hK_iInter : (⋂ m : ℕ, gasketStage m) = sierpinskiGasket := by
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_iInter hS_sub)
    have hdist : ∀ m : ℕ, ∃ y ∈ sierpinskiGasket, dist x y ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
      have hxm : x ∈ gasketStage m := mem_iInter.mp hx m
      rw [gasketStage_eq_biUnion] at hxm
      rcases mem_iUnion₂.mp hxm with ⟨w, hw, u, hu, rfl⟩
      refine ⟨wordMap sierpinskiSim w (sierpinskiVertex 0),
        sierpinskiCylinder_subset_sierpinskiGasket w
          ⟨sierpinskiVertex 0, sierpinskiVertex_mem_sierpinskiGasket 0, rfl⟩, ?_⟩
      rw [dist_wordMap_sierpinskiSim, mem_wordsOfLength_iff.mp hw]
      have hd1 := dist_le_one_of_mem_sierpinskiTriangle hu
        (sierpinskiVertex_mem_sierpinskiTriangle 0)
      exact (mul_le_mul_of_nonneg_left hd1 (by positivity)).trans (mul_one _).le
    choose y hy_mem hy_dist using hdist
    have htend : Tendsto y atTop (𝓝 x) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      filter_upwards [(tendsto_order.mp hpow).2 ε hε] with m hm
      rw [dist_comm]; exact (hy_dist m).trans_lt hm
    exact isClosed_sierpinskiGasket.mem_of_tendsto htend (Eventually.of_forall hy_mem)
  refine ⟨sierpinskiGasket_nonempty, isPreconnected_closed_iff.mpr ?_⟩
  intro F₁ F₂ hF₁ hF₂ hcover hSF₁ hSF₂
  by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
  have hdisjC : Disjoint (sierpinskiGasket ∩ F₁) (sierpinskiGasket ∩ F₂) :=
    Set.disjoint_left.mpr fun z ⟨hzS, hz1⟩ ⟨_, hz2⟩ ↦ by
      have hz : z ∈ sierpinskiGasket ∩ (F₁ ∩ F₂) := ⟨hzS, hz1, hz2⟩; rwa [h_empty] at hz
  obtain ⟨U, V, hU, hV, hC₁U, hC₂V, hdisjUV⟩ := normal_separation
    (isClosed_sierpinskiGasket.inter hF₁) (isClosed_sierpinskiGasket.inter hF₂) hdisjC
  let D : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ gasketStage m ∩ (U ∪ V)ᶜ
  have hD_empty : ∃ m : ℕ, D m = ∅ := by
    by_contra h_all; push Not at h_all
    have hD_comp : ∀ m : ℕ, IsCompact (D m) :=
      fun m ↦ (hK_comp m).inter_right (hU.union hV).isClosed_compl
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
      (fun m ↦ inter_subset_inter_left _ (hK_anti (Nat.le_succ m)))
      h_all (hD_comp 0) (fun m ↦ (hD_comp m).isClosed)
    have hwS : w ∈ sierpinskiGasket := hK_iInter ▸ mem_iInter.mpr fun m ↦ (mem_iInter.mp hw m).1
    exact (mem_iInter.mp hw 0).2
      ((hcover hwS).imp (fun h1 ↦ hC₁U ⟨hwS, h1⟩) fun h2 ↦ hC₂V ⟨hwS, h2⟩)
  rcases hD_empty with ⟨m, hm⟩
  have hKm_sub : gasketStage m ⊆ U ∪ V := fun z hz ↦ by
    by_contra hzUV; have hmem : z ∈ D m := ⟨hz, hzUV⟩; rwa [hm] at hmem
  rcases hSF₁ with ⟨z₁, hz₁S, hz₁F⟩; rcases hSF₂ with ⟨z₂, hz₂S, hz₂F⟩
  obtain ⟨z, _, hzU, hzV⟩ := (hK_conn m).isPreconnected U V hU hV hKm_sub
    ⟨z₁, hS_sub m hz₁S, hC₁U ⟨hz₁S, hz₁F⟩⟩ ⟨z₂, hS_sub m hz₂S, hC₂V ⟨hz₂S, hz₂F⟩⟩
  exact Set.disjoint_left.mp hdisjUV hzU hzV

end GasketTriangleAndConnectedness

/-! ### Section 3: Feasible Open Sets, Open Rhombus, OSC/SOSC, and Typical Balls -/

section FeasibleOpenSetAndRhombus

/-- A set $\mathcal{R} \subset \mathbb{R}^2$ is a feasible open set for the Sierpinski gasket if
$\mathcal{R}$ is open, forward-invariant under every branch $f_i$, and its three images
$f_0(\mathcal{R}), f_1(\mathcal{R}), f_2(\mathcal{R})$ are pairwise disjoint. -/
@[expose]
def IsSierpinskiFeasibleOpenSet (R : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsOpen R ∧ (∀ i : Fin 3, sierpinskiSim i '' R ⊆ R) ∧
    Pairwise fun i j ↦ Disjoint (sierpinskiSim i '' R) (sierpinskiSim j '' R)
lemma isSierpinskiFeasibleOpenSet_def (R : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSierpinskiFeasibleOpenSet R = (IsOpen R ∧ (∀ i : Fin 3, sierpinskiSim i '' R ⊆ R) ∧
      Pairwise fun i j ↦ Disjoint (sierpinskiSim i '' R) (sierpinskiSim j '' R)) := rfl
@[simp, grind =] lemma isSierpinskiFeasibleOpenSet_iff {R : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSierpinskiFeasibleOpenSet R ↔ IsOpen R ∧ (∀ i : Fin 3, sierpinskiSim i '' R ⊆ R) ∧
      Pairwise fun i j ↦ Disjoint (sierpinskiSim i '' R) (sierpinskiSim j '' R) := Iff.rfl

/-- The open rhombus $\mathcal{R} \subset \mathbb{R}^2$, defined as the topological interior of
the union of $T$ and its reflection across the horizontal edge $[z_0, z_1]$ opposite $z_2$. -/
@[expose]
noncomputable def sierpinskiRhombus : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (sierpinskiTriangle ∪ (fun x ↦ euclideanVec2 (x 0) (-x 1)) '' sierpinskiTriangle)
lemma sierpinskiRhombus_def :
    sierpinskiRhombus = interior (sierpinskiTriangle ∪
      (fun x ↦ euclideanVec2 (x 0) (-x 1)) '' sierpinskiTriangle) := rfl
/-- The open rhombus $\mathcal{R}$ is open. -/
theorem isOpen_sierpinskiRhombus : IsOpen sierpinskiRhombus := isOpen_interior
/-- The open rhombus $\mathcal{R}$ is bounded. -/
theorem isBounded_sierpinskiRhombus : Bornology.IsBounded sierpinskiRhombus := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ euclideanVec2 (x 0) (-x 1) :=
    continuous_euclideanVec2_of_continuous (continuous_coord 0) (continuous_coord 1).neg
  exact (isCompact_sierpinskiTriangle.union
    (isCompact_sierpinskiTriangle.image hcont)).isBounded.subset interior_subset

private lemma mem_closedRhombus_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sierpinskiTriangle ∪ (fun y ↦ euclideanVec2 (y 0) (-y 1)) '' sierpinskiTriangle ↔
      -Real.sqrt 3 * x 0 ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 * x 0 ∧
        -Real.sqrt 3 * (1 - x 0) ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 * (1 - x 0) := by
  constructor
  · rintro (hx | ⟨u, hu, rfl⟩)
    · rcases mem_sierpinskiTriangle_iff.mp hx with ⟨h0, h1, h2⟩
      exact ⟨by linarith, h1, by linarith, h2⟩
    · rcases mem_sierpinskiTriangle_iff.mp hu with ⟨h0, h1, h2⟩
      simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_or_gt 0 (x 1) with hx1 | hx1
    · exact Or.inl (mem_sierpinskiTriangle_iff.mpr ⟨hx1, h2, h4⟩)
    · refine Or.inr ⟨euclideanVec2 (x 0) (-x 1), mem_sierpinskiTriangle_iff.mpr ?_, ?_⟩
      · simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one]
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one, neg_neg, euclideanVec2_eta]

/-- Exact linear-inequality characterization of the open rhombus $\mathcal{R}$:
$x \in \mathcal{R} \iff -\sqrt{3}\, x_0 < x_1 < \sqrt{3}\, x_0 \wedge
-\sqrt{3}\, (1 - x_0) < x_1 < \sqrt{3}\, (1 - x_0)$. -/
theorem mem_sierpinskiRhombus_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sierpinskiRhombus ↔
      -Real.sqrt 3 * x 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧
        -Real.sqrt 3 * (1 - x 0) < x 1 ∧ x 1 < Real.sqrt 3 * (1 - x 0) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | -Real.sqrt 3 * y 0 < y 1 ∧ y 1 < Real.sqrt 3 * y 0 ∧
      -Real.sqrt 3 * (1 - y 0) < y 1 ∧ y 1 < Real.sqrt 3 * (1 - y 0)}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const.mul (continuous_coord 0)) (continuous_coord 1)).inter <|
      (isOpen_lt (continuous_coord 1) (continuous_const.mul (continuous_coord 0))).inter <|
      (isOpen_lt (continuous_const.mul (continuous_const.sub (continuous_coord 0)))
        (continuous_coord 1)).inter <|
      isOpen_lt (continuous_coord 1)
        (continuous_const.mul (continuous_const.sub (continuous_coord 0)))
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpert (δ : ℝ) (hδ : |δ| < ε) :
        euclideanVec2 (x 0) (x 1 + δ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (abs_nonneg _ |>.trans_lt hδ).le,
        dist_sq_eq_coord]
      simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one]
      have hd : (x 0 - x 0) ^ 2 + (x 1 + δ - x 1) ^ 2 = |δ| ^ 2 := by rw [sq_abs]; ring
      rw [hd]; exact pow_lt_pow_left₀ hδ (abs_nonneg _) two_ne_zero
    have hp := mem_closedRhombus_iff.mp
      (hball (hpert (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)))
    have hm := mem_closedRhombus_iff.mp
      (hball (hpert (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)))
    simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one] at hp hm
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hU_sub : U ⊆ sierpinskiTriangle ∪
        (fun y ↦ euclideanVec2 (y 0) (-y 1)) '' sierpinskiTriangle :=
      fun _ ⟨h1, h2, h3, h4⟩ ↦ mem_closedRhombus_iff.mpr ⟨h1.le, h2.le, h3.le, h4.le⟩
    exact fun hx ↦ interior_maximal hU_sub hU_open hx

/-- The open rhombus $\mathcal{R}$ is a feasible open set for the Sierpinski gasket. -/
theorem isSierpinskiFeasibleOpenSet_sierpinskiRhombus :
    IsSierpinskiFeasibleOpenSet sierpinskiRhombus := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine isSierpinskiFeasibleOpenSet_iff.mpr ⟨isOpen_sierpinskiRhombus, ?_, ?_⟩
  · intro i
    rintro _ ⟨u, hu, rfl⟩
    rcases mem_sierpinskiRhombus_iff.mp hu with ⟨hu1, hu2, hu3, hu4⟩
    rw [mem_sierpinskiRhombus_iff]
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
        sierpinskiShift_two, euclideanVec2_apply_zero, euclideanVec2_apply_one] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hveq⟩
    rcases mem_sierpinskiRhombus_iff.mp hu with ⟨hu1, hu2, hu3, hu4⟩
    rcases mem_sierpinskiRhombus_iff.mp hv with ⟨hv1, hv2, hv3, hv4⟩
    have hu0_bds : 0 < u 0 ∧ u 0 < 1 := ⟨by nlinarith, by nlinarith⟩
    have hv0_bds : 0 < v 0 ∧ v 0 < 1 := ⟨by nlinarith, by nlinarith⟩
    have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hveq
    have hc0s := congr_arg (Real.sqrt 3 * ·) hc0
    have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hveq
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      first
      | exact hij rfl
      | (simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
            sierpinskiShift_two, euclideanVec2_apply_zero, euclideanVec2_apply_one] at hc0 hc0s hc1
         linarith)

/-- Strong Open Set Condition witness: $\mathcal{R} \cap S$ is nonempty, witnessed by
$(1/2, 0) = f_0(z_1) \in \mathcal{R} \cap S$. -/
theorem sierpinskiRhombus_inter_sierpinskiGasket_nonempty :
    (sierpinskiRhombus ∩ sierpinskiGasket).Nonempty := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨euclideanVec2 (1 / 2) 0, ?_, ?_⟩
  · rw [mem_sierpinskiRhombus_iff]; simp only [euclideanVec2_apply_zero, euclideanVec2_apply_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hmem : sierpinskiSim 0 (sierpinskiVertex 1) ∈ sierpinskiGasket :=
      image_sierpinskiSim_sierpinskiGasket_subset 0
        ⟨sierpinskiVertex 1, sierpinskiVertex_mem_sierpinskiGasket 1, rfl⟩
    have heq : sierpinskiSim 0 (sierpinskiVertex 1) = euclideanVec2 (1 / 2) 0 :=
      ext_coord (by simp) (by simp)
    rwa [heq] at hmem

/-- The Sierpinski IFS $\Psi = \{f_0, f_1, f_2\}$ satisfies `Dynamics.SatisfiesOSC`. -/
theorem satisfiesOSC_sierpinskiSim : SatisfiesOSC sierpinskiSim := by
  rcases isSierpinskiFeasibleOpenSet_sierpinskiRhombus with ⟨hopen, hinv, hdisj⟩
  exact satisfiesOSC_iff.mpr ⟨sierpinskiRhombus, hopen, isBounded_sierpinskiRhombus,
    sierpinskiRhombus_inter_sierpinskiGasket_nonempty.mono inter_subset_left, hinv, hdisj⟩

/-- Predicate $(x, d) \in \mathcal{B}$ for typical closed balls $B(x, d)$: $x \in S$, $d > 0$,
and $B(x, d) \subseteq \mathcal{R}$ for some feasible open set $\mathcal{R}$ of $S$. -/
@[expose] def IsTypicalSierpinskiBall
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : Prop :=
  x ∈ sierpinskiGasket ∧ 0 < d ∧
    ∃ R : Set (EuclideanSpace ℝ (Fin 2)),
      IsSierpinskiFeasibleOpenSet R ∧ Metric.closedBall x d ⊆ R

lemma isTypicalSierpinskiBall_def (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    IsTypicalSierpinskiBall x d = (x ∈ sierpinskiGasket ∧ 0 < d ∧
      ∃ R : Set (EuclideanSpace ℝ (Fin 2)),
        IsSierpinskiFeasibleOpenSet R ∧ Metric.closedBall x d ⊆ R) := rfl
@[simp, grind =] lemma isTypicalSierpinskiBall_iff {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ} :
    IsTypicalSierpinskiBall x d ↔ x ∈ sierpinskiGasket ∧ 0 < d ∧
      ∃ R : Set (EuclideanSpace ℝ (Fin 2)),
        IsSierpinskiFeasibleOpenSet R ∧ Metric.closedBall x d ⊆ R := Iff.rfl

/-- Intended-domain inhabitation witness: the family $\mathcal{B}$ of typical closed balls is
nonempty. -/
theorem exists_isTypicalSierpinskiBall :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ), IsTypicalSierpinskiBall x d := by
  rcases sierpinskiRhombus_inter_sierpinskiGasket_nonempty with ⟨x, hxR, hxS⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_sierpinskiRhombus.mem_nhds hxR)
  exact ⟨x, ε / 2, hxS, half_pos hε, sierpinskiRhombus,
    isSierpinskiFeasibleOpenSet_sierpinskiRhombus,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩

end FeasibleOpenSetAndRhombus

/-! ### Section 4: Symmetries, Internal Homothety, Separation Lemmas, and Barycenter -/

section SymmetriesHomothetyAndSeparation

/-- Orthogonal reflections $\pi_0, \pi_1, \pi_2$ across the three altitudes $h_0, h_1, h_2$ of
the equilateral triangle $T$ passing through $z_0, z_1, z_2$ respectively. -/
@[expose] noncomputable def sierpinskiReflect
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => euclideanVec2 ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1)
      ((Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1)
  | 1 => euclideanVec2 (1 / 2 + (1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1)
      (Real.sqrt 3 / 2 - (Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1)
  | 2 => euclideanVec2 (1 - x 0) (x 1)
lemma sierpinskiReflect_def (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect i x = match i with
      | 0 => euclideanVec2 ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1)
          ((Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1)
      | 1 => euclideanVec2 (1 / 2 + (1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1)
          (Real.sqrt 3 / 2 - (Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1)
      | 2 => euclideanVec2 (1 - x 0) (x 1) := rfl
@[simp, grind =] lemma sierpinskiReflect_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect 0 x = euclideanVec2 ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1)
      ((Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1) := rfl
@[simp, grind =] lemma sierpinskiReflect_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect 1 x = euclideanVec2 (1 / 2 + (1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1)
      (Real.sqrt 3 / 2 - (Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1) := rfl
@[simp, grind =] lemma sierpinskiReflect_two_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect 2 x = euclideanVec2 (1 - x 0) (x 1) := rfl

/-- Each altitude reflection $\pi_i$ ($i \in \{0, 1, 2\}$) is an involution. -/
theorem involutive_sierpinskiReflect (i : Fin 3) :
    Function.Involutive (sierpinskiReflect i) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro x; rcases fin3_eq i with rfl | rfl | rfl
  · refine ext_coord ?_ ?_ <;>
      (simp only [sierpinskiReflect_zero_apply, euclideanVec2_apply_zero,
        euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring)
  · refine ext_coord ?_ ?_ <;>
      (simp only [sierpinskiReflect_one_apply, euclideanVec2_apply_zero,
        euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring)
  · exact ext_coord (by simp) rfl
/-- Every altitude reflection $\pi_i$ is bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_sierpinskiReflect (i : Fin 3) : Function.Bijective (sierpinskiReflect i) :=
  (involutive_sierpinskiReflect i).bijective
/-- Exact Euclidean distance preservation $\mathrm{dist}(\pi_i(x), \pi_i(y)) = \mathrm{dist}(x, y)$
for each altitude reflection $\pi_i$. -/
@[simp] theorem dist_sierpinskiReflect (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (sierpinskiReflect i x) (sierpinskiReflect i y) = dist x y := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_coord, dist_sq_eq_coord]
  rcases fin3_eq i with rfl | rfl | rfl
  · simp only [sierpinskiReflect_zero_apply, euclideanVec2_apply_zero, euclideanVec2_apply_one]
    ring_nf; rw [hsq3]; ring
  · simp only [sierpinskiReflect_one_apply, euclideanVec2_apply_zero, euclideanVec2_apply_one]
    ring_nf; rw [hsq3]; ring
  · simp only [sierpinskiReflect_two_apply, euclideanVec2_apply_zero, euclideanVec2_apply_one]
    ring
/-- Every altitude reflection $\pi_i$ is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_sierpinskiReflect (i : Fin 3) : Isometry (sierpinskiReflect i) :=
  Isometry.of_dist_eq (dist_sierpinskiReflect i)
/-- Image of a closed ball under $\pi_i$: $\pi_i(B(x, d)) = B(\pi_i(x), d)$. -/
theorem image_sierpinskiReflect_closedBall (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiReflect i '' Metric.closedBall x d =
      Metric.closedBall (sierpinskiReflect i x) d := by
  ext y; simp only [mem_image, Metric.mem_closedBall]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ by subst hzy; rwa [dist_sierpinskiReflect],
    fun hy ↦ ⟨sierpinskiReflect i y, by
      have h := dist_sierpinskiReflect i (sierpinskiReflect i y) x
      rw [involutive_sierpinskiReflect i y] at h
      rwa [← h], involutive_sierpinskiReflect i y⟩⟩

private def sierpinskiReflectPerm (i j : Fin 3) : Fin 3 :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
private lemma involutive_sierpinskiReflectPerm (i : Fin 3) :
    Function.Involutive (sierpinskiReflectPerm i) := fun j ↦ by
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> rfl
private lemma sierpinskiReflect_sierpinskiSim (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect i (sierpinskiSim j x) =
      sierpinskiSim (sierpinskiReflectPerm i j) (sierpinskiReflect i x) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm]; ring)
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm]; ring)
  · refine ext_coord ?_ (by simp [sierpinskiReflectPerm]; ring)
    simp only [sierpinskiReflectPerm, sierpinskiSim_apply_coord, sierpinskiShift_one,
      sierpinskiShift_two, sierpinskiReflect_zero_apply, euclideanVec2_apply_zero,
      euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm]; ring)
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm]; ring)
  · refine ext_coord ?_ (by simp [sierpinskiReflectPerm]; ring)
    simp only [sierpinskiReflectPerm, sierpinskiSim_apply_coord, sierpinskiShift_zero,
      sierpinskiShift_two, sierpinskiReflect_one_apply, euclideanVec2_apply_zero,
      euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm])
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) (by simp [sierpinskiReflectPerm])
  · exact ext_coord (by simp [sierpinskiReflectPerm]; ring) rfl

/-- Every altitude reflection $\pi_i$ maps the Sierpinski gasket $S$ onto itself: $\pi_i(S) = S$. -/
@[simp] theorem image_sierpinskiReflect_sierpinskiGasket (i : Fin 3) :
    sierpinskiReflect i '' sierpinskiGasket = sierpinskiGasket := by
  refine eq_sierpinskiGasket_of_isCompact_nonempty
    (isCompact_sierpinskiGasket.image (isometry_sierpinskiReflect i).continuous)
    (sierpinskiGasket_nonempty.image _) ?_
  ext y; simp only [mem_iUnion, mem_image]; constructor
  · rintro ⟨j, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨sierpinskiSim (sierpinskiReflectPerm i j) x,
      image_sierpinskiSim_sierpinskiGasket_subset _ ⟨x, hx, rfl⟩, ?_⟩
    rw [sierpinskiReflect_sierpinskiSim, involutive_sierpinskiReflectPerm i j]
  · rintro ⟨x, hx, rfl⟩; rw [sierpinskiGasket_eq_iUnion] at hx
    rcases mem_iUnion.mp hx with ⟨k, z, hz, rfl⟩
    exact ⟨sierpinskiReflectPerm i k, sierpinskiReflect i z, ⟨z, hz, rfl⟩,
      (sierpinskiReflect_sierpinskiSim i k z).symm⟩
private lemma image_sierpinskiReflect_sierpinskiCylinder (i : Fin 3) (w : Word (Fin 3)) :
    sierpinskiReflect i '' sierpinskiCylinder w =
      sierpinskiCylinder (w.map (sierpinskiReflectPerm i)) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, sierpinskiCylinder_cons, sierpinskiCylinder_cons, ← ih,
      ← image_comp, ← image_comp]
    congr 1; funext x; exact sierpinskiReflect_sierpinskiSim i j x
/-- Reflection $\pi_1$ across altitude $h_1$ maps cylinder $S_2$ onto $S_0$. -/
theorem image_sierpinskiReflect_one_two :
    sierpinskiReflect 1 '' sierpinskiCylinder [2] = sierpinskiCylinder [0] :=
  image_sierpinskiReflect_sierpinskiCylinder 1 [2]
/-- Reflection $\pi_2$ across altitude $h_2$ maps cylinder $S_1$ onto $S_0$. -/
theorem image_sierpinskiReflect_two_one :
    sierpinskiReflect 2 '' sierpinskiCylinder [1] = sierpinskiCylinder [0] :=
  image_sierpinskiReflect_sierpinskiCylinder 2 [1]
/-- Reflection $\pi_0$ across altitude $h_0$ maps cylinder $S_{02}$ onto $S_{01}$. -/
theorem image_sierpinskiReflect_zero_zero_two :
    sierpinskiReflect 0 '' sierpinskiCylinder [0, 2] = sierpinskiCylinder [0, 1] :=
  image_sierpinskiReflect_sierpinskiCylinder 0 [0, 2]
/-- For every $x \in S_{01}$, $\pi_2(f_1(x))$ lies in $S_{010} \subseteq S_{01}$. -/
theorem sierpinskiReflect_two_sierpinskiSim_one_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0, 1]) :
    sierpinskiReflect 2 (sierpinskiSim 1 x) ∈ sierpinskiCylinder [0, 1] := by
  have h1 : sierpinskiSim 1 x ∈ sierpinskiCylinder [1, 0, 1] := by
    rw [sierpinskiCylinder_cons]; exact ⟨x, hx, rfl⟩
  have h2 : sierpinskiReflect 2 (sierpinskiSim 1 x) ∈
      sierpinskiReflect 2 '' sierpinskiCylinder [1, 0, 1] := ⟨sierpinskiSim 1 x, h1, rfl⟩
  rw [image_sierpinskiReflect_sierpinskiCylinder] at h2
  exact sierpinskiCylinder_append_subset [0, 1] [0] h2

/-- Local reflection $\pi_4(x_0, x_1) = (1/2 - x_0, x_1)$ across the vertical altitude $h_4$ of
subtriangle $T_0$ passing through $f_2(z_0) = (1/4, \sqrt{3}/4)$. -/
@[expose] noncomputable def sierpinskiReflectH4
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := euclideanVec2 (1 / 2 - x 0) (x 1)
lemma sierpinskiReflectH4_def (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflectH4 x = euclideanVec2 (1 / 2 - x 0) (x 1) := rfl
@[simp, grind =] lemma sierpinskiReflectH4_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflectH4 x 0 = 1 / 2 - x 0 := rfl
@[simp, grind =] lemma sierpinskiReflectH4_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflectH4 x 1 = x 1 := rfl
/-- The local reflection $\pi_4$ is an involution. -/
theorem involutive_sierpinskiReflectH4 : Function.Involutive sierpinskiReflectH4 := fun x ↦
  ext_coord (by simp) rfl
@[simp] lemma sierpinskiReflectH4_sierpinskiReflectH4 (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflectH4 (sierpinskiReflectH4 x) = x := involutive_sierpinskiReflectH4 x
/-- The local reflection $\pi_4$ is bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_sierpinskiReflectH4 : Function.Bijective sierpinskiReflectH4 :=
  involutive_sierpinskiReflectH4.bijective
/-- Exact distance preservation $\mathrm{dist}(\pi_4(x), \pi_4(y)) = \mathrm{dist}(x, y)$ for
$\pi_4$. -/
@[simp] theorem dist_sierpinskiReflectH4 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (sierpinskiReflectH4 x) (sierpinskiReflectH4 y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_coord, dist_sq_eq_coord]
  simp only [sierpinskiReflectH4_apply_zero, sierpinskiReflectH4_apply_one]; ring
/-- The local reflection $\pi_4$ is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_sierpinskiReflectH4 : Isometry sierpinskiReflectH4 :=
  Isometry.of_dist_eq dist_sierpinskiReflectH4
private lemma sierpinskiReflectH4_sierpinskiSim_zero (u : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflectH4 (sierpinskiSim 0 u) = sierpinskiSim 0 (sierpinskiReflect 2 u) :=
  ext_coord (by simp; ring) (by simp)
/-- The local reflection $\pi_4$ preserves $S_0$: $\pi_4(S_0) = S_0$. -/
theorem image_sierpinskiReflectH4_zero :
    sierpinskiReflectH4 '' sierpinskiCylinder [0] = sierpinskiCylinder [0] := by
  rw [sierpinskiCylinder_singleton, ← image_comp,
    show sierpinskiReflectH4 ∘ sierpinskiSim 0 = sierpinskiSim 0 ∘ sierpinskiReflect 2 from
      funext sierpinskiReflectH4_sierpinskiSim_zero,
    image_comp, image_sierpinskiReflect_sierpinskiGasket]
/-- The local reflection $\pi_4$ maps $S_{00}$ onto $S_{01}$. -/
theorem image_sierpinskiReflectH4_zero_zero :
    sierpinskiReflectH4 '' sierpinskiCylinder [0, 0] = sierpinskiCylinder [0, 1] := by
  have h20 : sierpinskiReflect 2 '' sierpinskiCylinder [0] = sierpinskiCylinder [1] :=
    image_sierpinskiReflect_sierpinskiCylinder 2 [0]
  rw [sierpinskiCylinder_cons, ← image_comp,
    show sierpinskiReflectH4 ∘ sierpinskiSim 0 = sierpinskiSim 0 ∘ sierpinskiReflect 2 from
      funext sierpinskiReflectH4_sierpinskiSim_zero,
    image_comp, h20, ← sierpinskiCylinder_cons]
/-- Half-plane distance inequality for $\pi_4$: for every $x \in S_{00}$ and every
$y \in S_1 \cup S_2$, $\mathrm{dist}(\pi_4(x), y) \le \mathrm{dist}(x, y)$. -/
theorem dist_sierpinskiReflectH4_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0, 0])
    (hy : y ∈ sierpinskiCylinder [1] ∪ sierpinskiCylinder [2]) :
    dist (sierpinskiReflectH4 x) y ≤ dist x y := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hxT := sierpinskiCylinder_subset_sierpinskiSubtriangle [0, 0] hx
  rw [sierpinskiSubtriangle_cons, sierpinskiSubtriangle_singleton] at hxT
  rcases hxT with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rcases mem_sierpinskiTriangle_iff.mp hu with ⟨hu0, _, hu2⟩
  set z := sierpinskiSim 0 (sierpinskiSim 0 u)
  have hz0_le : z 0 ≤ 1 / 4 := by
    have hu0_le : u 0 ≤ 1 := by nlinarith
    simp only [z, sierpinskiSim_apply_coord, sierpinskiShift_zero, euclideanVec2_apply_zero]
    linarith
  have hy0_ge : 1 / 4 ≤ y 0 := by
    rcases hy with hy1 | hy2
    · rcases sierpinskiCylinder_subset_sierpinskiSubtriangle [1] hy1 with ⟨v, hv, rfl⟩
      rcases mem_sierpinskiTriangle_iff.mp hv with ⟨hv0, hv1, _⟩
      have hv0_ge : 0 ≤ v 0 := by nlinarith
      simp only [wordMap_singleton, sierpinskiSim_apply_coord, sierpinskiShift_one,
        euclideanVec2_apply_zero]; linarith
    · rcases sierpinskiCylinder_subset_sierpinskiSubtriangle [2] hy2 with ⟨v, hv, rfl⟩
      rcases mem_sierpinskiTriangle_iff.mp hv with ⟨hv0, hv1, _⟩
      have hv0_ge : 0 ≤ v 0 := by nlinarith
      simp only [wordMap_singleton, sierpinskiSim_apply_coord, sierpinskiShift_two,
        euclideanVec2_apply_zero]; linarith
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_coord, dist_sq_eq_coord]
  simp only [sierpinskiReflectH4_apply_zero, sierpinskiReflectH4_apply_one]; nlinarith

/-- Internal homothety $h(x_0, x_1) = (2 x_0 - 1/2, 2 x_1)$ of ratio $2$ centered at
$(1/2, 0) \in S_0 \cap S_1$. -/
@[expose] noncomputable def sierpinskiHomothety
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclideanVec2 (2 * x 0 - 1 / 2) (2 * x 1)
lemma sierpinskiHomothety_def (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiHomothety x = euclideanVec2 (2 * x 0 - 1 / 2) (2 * x 1) := rfl
@[simp, grind =] lemma sierpinskiHomothety_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiHomothety x 0 = 2 * x 0 - 1 / 2 := rfl
@[simp, grind =] lemma sierpinskiHomothety_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiHomothety x 1 = 2 * x 1 := rfl
/-- Exact ratio-$2$ Euclidean distance scaling
$\mathrm{dist}(h(x), h(y)) = 2\, \mathrm{dist}(x, y)$ for `sierpinskiHomothety`. -/
@[simp] theorem dist_sierpinskiHomothety (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (sierpinskiHomothety x) (sierpinskiHomothety y) = 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg), mul_pow,
    dist_sq_eq_coord, dist_sq_eq_coord]
  simp only [sierpinskiHomothety_apply_zero, sierpinskiHomothety_apply_one]; ring
/-- `sierpinskiHomothety` is bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_sierpinskiHomothety : Function.Bijective sierpinskiHomothety :=
  ⟨fun x y hxy ↦ dist_eq_zero.mp (by
      have hd := dist_sierpinskiHomothety x y; rw [hxy, dist_self] at hd; linarith),
   fun y ↦ ⟨euclideanVec2 ((y 0 + 1 / 2) / 2) (y 1 / 2),
     ext_coord (by simp; ring) (by simp; ring)⟩⟩
/-- Image of a closed ball under `sierpinskiHomothety`: $h(B(x, d)) = B(h(x), 2d)$. -/
theorem image_sierpinskiHomothety_closedBall (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiHomothety '' Metric.closedBall x d =
      Metric.closedBall (sierpinskiHomothety x) (2 * d) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_closedBall, dist_sierpinskiHomothety]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (by norm_num)
  · intro hy; obtain ⟨z, rfl⟩ := bijective_sierpinskiHomothety.2 y
    refine ⟨z, Metric.mem_closedBall.mpr ?_, rfl⟩
    have h := Metric.mem_closedBall.mp hy; rw [dist_sierpinskiHomothety] at h; linarith
private lemma sierpinskiHomothety_sierpinskiSim_zero_one (u : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiHomothety (sierpinskiSim 0 (sierpinskiSim 1 u)) = sierpinskiSim 0 u :=
  ext_coord (by simp) (by simp)
private lemma sierpinskiHomothety_sierpinskiSim_one_zero (u : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiHomothety (sierpinskiSim 1 (sierpinskiSim 0 u)) = sierpinskiSim 1 u :=
  ext_coord (by simp; ring) (by simp)
/-- The internal homothety $h$ maps $S_{01}$ onto $S_0$. -/
theorem image_sierpinskiHomothety_zero_one :
    sierpinskiHomothety '' sierpinskiCylinder [0, 1] = sierpinskiCylinder [0] := by
  rw [sierpinskiCylinder_cons, sierpinskiCylinder_singleton, ← image_comp, ← image_comp,
    sierpinskiCylinder_singleton]
  congr 1; funext u; exact sierpinskiHomothety_sierpinskiSim_zero_one u
/-- The internal homothety $h$ maps $S_{100}$ onto $S_{10}$. -/
theorem image_sierpinskiHomothety_one_zero_zero :
    sierpinskiHomothety '' sierpinskiCylinder [1, 0, 0] = sierpinskiCylinder [1, 0] := by
  rw [sierpinskiCylinder_cons, sierpinskiCylinder_cons, ← image_comp, ← image_comp]
  nth_rw 2 [sierpinskiCylinder_cons]
  congr 1; funext u; exact sierpinskiHomothety_sierpinskiSim_one_zero u
/-- The internal homothety $h$ maps every point of $S_{011}$ into $S_{01}$. -/
theorem sierpinskiHomothety_mem_zero_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0, 1, 1]) :
    sierpinskiHomothety x ∈ sierpinskiCylinder [0, 1] := by
  rw [sierpinskiCylinder_cons, sierpinskiCylinder_cons] at hx
  rcases hx with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [sierpinskiHomothety_sierpinskiSim_zero_one, sierpinskiCylinder_cons]; exact ⟨u, hu, rfl⟩

/-! #### 1-Lipschitz Linear Functionals for Subtriangle Separation -/

private noncomputable def linZero (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 1
private noncomputable def linMinus (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt 3 / 2) * u 0 - (1 / 2 : ℝ) * u 1
private noncomputable def linPlus (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt 3 / 2) * u 0 + (1 / 2 : ℝ) * u 1
private noncomputable def shiftZero : Fin 3 → ℝ | 0 => 0 | 1 => 0 | 2 => Real.sqrt 3 / 4
private noncomputable def shiftMinus : Fin 3 → ℝ | 0 => 0 | 1 => Real.sqrt 3 / 4 | 2 => 0
private noncomputable def shiftPlus : Fin 3 → ℝ
  | 0 => 0 | 1 => Real.sqrt 3 / 4 | 2 => Real.sqrt 3 / 4
private noncomputable def wordLinLo (f : Fin 3 → ℝ) : Word (Fin 3) → ℝ
  | [] => 0 | i :: w => (1 / 2 : ℝ) * wordLinLo f w + f i
private noncomputable def wordLinHi (f : Fin 3 → ℝ) : Word (Fin 3) → ℝ
  | [] => Real.sqrt 3 / 2 | i :: w => (1 / 2 : ℝ) * wordLinHi f w + f i
private lemma wordSubtriangle_bounds {L : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Fin 3 → ℝ}
    (hb : ∀ u ∈ sierpinskiTriangle, 0 ≤ L u ∧ L u ≤ Real.sqrt 3 / 2)
    (hs : ∀ i u, L (sierpinskiSim i u) = (1 / 2 : ℝ) * L u + f i)
    {w : Word (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sierpinskiSubtriangle w) :
    wordLinLo f w ≤ L x ∧ L x ≤ wordLinHi f w := by
  induction w generalizing x with
  | nil => exact hb x (by simpa using hx)
  | cons i w ih =>
    rw [sierpinskiSubtriangle_cons] at hx; rcases hx with ⟨y, hy, rfl⟩
    rcases ih hy with ⟨hlo, hhi⟩; rw [wordLinLo, wordLinHi, hs]; exact ⟨by linarith, by linarith⟩
private lemma sep_of_lin {L : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Fin 3 → ℝ}
    (hlip : ∀ u v, |L u - L v| ≤ dist u v)
    (hb : ∀ u ∈ sierpinskiTriangle, 0 ≤ L u ∧ L u ≤ Real.sqrt 3 / 2)
    (hs : ∀ i u, L (sierpinskiSim i u) = (1 / 2 : ℝ) * L u + f i)
    {w₁ w₂ : Word (Fin 3)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder w₁) (hy : y ∈ sierpinskiCylinder w₂) :
    wordLinLo f w₂ - wordLinHi f w₁ ≤ dist y x := by
  have hx' := wordSubtriangle_bounds hb hs (sierpinskiCylinder_subset_sierpinskiSubtriangle w₁ hx)
  have hy' := wordSubtriangle_bounds hb hs (sierpinskiCylinder_subset_sierpinskiSubtriangle w₂ hy)
  have hl := (le_abs_self (L y - L x)).trans (hlip y x)
  linarith
private lemma abs_linZero_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |linZero u - linZero v| ≤ dist u v := by
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_sq_eq_coord]
  dsimp [linZero]; nlinarith [sq_nonneg (u 0 - v 0)]
private lemma abs_linMinus_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |linMinus u - linMinus v| ≤ dist u v := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_sq_eq_coord]; dsimp [linMinus]
  have hid : ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) -
      ((Real.sqrt 3 / 2 * u 0 - 1 / 2 * u 1) - (Real.sqrt 3 / 2 * v 0 - 1 / 2 * v 1)) ^ 2 =
      ((1 / 2 : ℝ) * (u 0 - v 0) + (Real.sqrt 3 / 2) * (u 1 - v 1)) ^ 2 := by
    ring_nf; rw [hsq3]; ring
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * (u 0 - v 0) + (Real.sqrt 3 / 2) * (u 1 - v 1))]
private lemma abs_linPlus_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |linPlus u - linPlus v| ≤ dist u v := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_sq_eq_coord]; dsimp [linPlus]
  have hid : ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) -
      ((Real.sqrt 3 / 2 * u 0 + 1 / 2 * u 1) - (Real.sqrt 3 / 2 * v 0 + 1 / 2 * v 1)) ^ 2 =
      ((1 / 2 : ℝ) * (u 0 - v 0) - (Real.sqrt 3 / 2) * (u 1 - v 1)) ^ 2 := by
    ring_nf; rw [hsq3]; ring
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * (u 0 - v 0) - (Real.sqrt 3 / 2) * (u 1 - v 1))]
private lemma hb_linZero :
    ∀ u ∈ sierpinskiTriangle, 0 ≤ linZero u ∧ linZero u ≤ Real.sqrt 3 / 2 := fun u hu ↦ by
  rcases mem_sierpinskiTriangle_iff.mp hu with ⟨h0, h1, h2⟩
  exact ⟨h0, by dsimp [linZero]; linarith⟩
private lemma hb_linMinus :
    ∀ u ∈ sierpinskiTriangle, 0 ≤ linMinus u ∧ linMinus u ≤ Real.sqrt 3 / 2 := fun u hu ↦ by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases mem_sierpinskiTriangle_iff.mp hu with ⟨h0, h1, h2⟩
  dsimp [linMinus]; have : u 0 ≤ 1 := by nlinarith
  exact ⟨by linarith, by nlinarith⟩
private lemma hb_linPlus :
    ∀ u ∈ sierpinskiTriangle, 0 ≤ linPlus u ∧ linPlus u ≤ Real.sqrt 3 / 2 := fun u hu ↦ by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases mem_sierpinskiTriangle_iff.mp hu with ⟨h0, h1, h2⟩
  dsimp [linPlus]; have : 0 ≤ u 0 := by nlinarith
  exact ⟨by nlinarith, by linarith⟩
private lemma hs_linZero (i : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) :
    linZero (sierpinskiSim i u) = (1 / 2 : ℝ) * linZero u + shiftZero i := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [linZero, shiftZero, sierpinskiSim_apply_coord, sierpinskiShift_zero,
      sierpinskiShift_one, sierpinskiShift_two, euclideanVec2_apply_one]
private lemma hs_linMinus (i : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) :
    linMinus (sierpinskiSim i u) = (1 / 2 : ℝ) * linMinus u + shiftMinus i := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [linMinus, shiftMinus, sierpinskiSim_apply_coord, sierpinskiShift_zero,
      sierpinskiShift_one, sierpinskiShift_two, euclideanVec2_apply_zero,
      euclideanVec2_apply_one] <;> ring
private lemma hs_linPlus (i : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) :
    linPlus (sierpinskiSim i u) = (1 / 2 : ℝ) * linPlus u + shiftPlus i := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [linPlus, shiftPlus, sierpinskiSim_apply_coord, sierpinskiShift_zero,
      sierpinskiShift_one, sierpinskiShift_two, euclideanVec2_apply_zero,
      euclideanVec2_apply_one] <;> ring
private lemma sepZero {w₁ w₂ : Word (Fin 3)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder w₁) (hy : y ∈ sierpinskiCylinder w₂) :
    wordLinLo shiftZero w₂ - wordLinHi shiftZero w₁ ≤ dist y x :=
  sep_of_lin abs_linZero_sub_le_dist hb_linZero hs_linZero hx hy
private lemma sepMinus {w₁ w₂ : Word (Fin 3)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder w₁) (hy : y ∈ sierpinskiCylinder w₂) :
    wordLinLo shiftMinus w₂ - wordLinHi shiftMinus w₁ ≤ dist y x :=
  sep_of_lin abs_linMinus_sub_le_dist hb_linMinus hs_linMinus hx hy
private lemma sepPlus {w₁ w₂ : Word (Fin 3)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder w₁) (hy : y ∈ sierpinskiCylinder w₂) :
    wordLinLo shiftPlus w₂ - wordLinHi shiftPlus w₁ ≤ dist y x :=
  sep_of_lin abs_linPlus_sub_le_dist hb_linPlus hs_linPlus hx hy

/-- Separation between $S_{01}$ and $S \setminus (S_0 \cup S_{10})$ at scale $\sqrt{3}/8$:
for every $z \in S_{01}$ and $r < \sqrt{3}/8$,
$B(z, r) \cap S = B(z, r) \cap (S_0 \cup S_{10})$. -/
theorem closedBall_inter_eq_zero_union_one_zero {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hz : z ∈ sierpinskiCylinder [0, 1]) (hr : r < Real.sqrt 3 / 8) :
    Metric.closedBall z r ∩ sierpinskiGasket =
      Metric.closedBall z r ∩ (sierpinskiCylinder [0] ∪ sierpinskiCylinder [1, 0]) := by
  refine Subset.antisymm ?_
    (inter_subset_inter_right _
      (union_subset (sierpinskiCylinder_subset_sierpinskiGasket [0])
        (sierpinskiCylinder_subset_sierpinskiGasket [1, 0])))
  rintro y ⟨hy_ball, hyS⟩
  have hdist : dist y z ≤ r := Metric.mem_closedBall.mp hy_ball
  refine ⟨hy_ball, ?_⟩
  rw [sierpinskiGasket_eq_union_three] at hyS
  rcases hyS with (hy0 | hy1) | hy2
  · exact Or.inl hy0
  · rw [sierpinskiCylinder_eq_union_children [1]] at hy1
    dsimp only [List.cons_append, List.nil_append] at hy1
    rcases hy1 with (hy10 | hy11) | hy12
    · exact Or.inr hy10
    · exfalso; have hs := sepMinus hz hy11
      dsimp only [wordLinLo, wordLinHi, shiftMinus] at hs; linarith
    · exfalso; have hs := sepPlus hz hy12
      dsimp only [wordLinLo, wordLinHi, shiftPlus] at hs; linarith
  · exfalso; have hs := sepZero hz hy2
    dsimp only [wordLinLo, wordLinHi, shiftZero] at hs; linarith

/-- Separation between $S_{01}$ and $S_2$ at scale $\sqrt{3}/16$: for every $x \in S_{01}$ and
$d < \sqrt{3}/16$, $B(x, d) \cap S \subseteq S_0 \cup S_1$. -/
theorem closedBall_inter_subset_zero_union_one {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hx : x ∈ sierpinskiCylinder [0, 1]) (hd : d < Real.sqrt 3 / 16) :
    Metric.closedBall x d ∩ sierpinskiGasket ⊆
      sierpinskiCylinder [0] ∪ sierpinskiCylinder [1] := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [closedBall_inter_eq_zero_union_one_zero hx (by linarith)]
  exact inter_subset_right.trans
    (union_subset_union_right _ (sierpinskiCylinder_append_subset [1] [0]))

/-- Fine separation at the junction $S_0 \cap S_1$ on scale $\sqrt{3}/16$: if $x \in S_{01}$,
$d < \sqrt{3}/16$, and $B(x, d) \cap S_1 \ne \emptyset$, then $x \in S_{011}$ and
$B(x, d) \cap S = B(x, d) \cap (S_{01} \cup S_{100})$. -/
theorem mem_zero_one_one_and_closedBall_inter_eq {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hx : x ∈ sierpinskiCylinder [0, 1]) (hd : d < Real.sqrt 3 / 16)
    (hne : (Metric.closedBall x d ∩ sierpinskiCylinder [1]).Nonempty) :
    x ∈ sierpinskiCylinder [0, 1, 1] ∧
      Metric.closedBall x d ∩ sierpinskiGasket =
        Metric.closedBall x d ∩ (sierpinskiCylinder [0, 1] ∪ sierpinskiCylinder [1, 0, 0]) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx011 : x ∈ sierpinskiCylinder [0, 1, 1] := by
    rcases hne with ⟨y₁, hy₁_ball, hy₁_mem⟩
    have hdist₁ : dist y₁ x ≤ d := Metric.mem_closedBall.mp hy₁_ball
    have hx_decomp := hx
    rw [sierpinskiCylinder_eq_union_children [0, 1]] at hx_decomp
    dsimp only [List.cons_append, List.nil_append] at hx_decomp
    rcases hx_decomp with (hx010 | hx011) | hx012
    · exfalso; have hs := sepPlus hx010 hy₁_mem
      dsimp only [wordLinLo, wordLinHi, shiftPlus] at hs; linarith
    · exact hx011
    · exfalso; have hs := sepMinus hx012 hy₁_mem
      dsimp only [wordLinLo, wordLinHi, shiftMinus] at hs; linarith
  refine ⟨hx011, Subset.antisymm ?_
    (inter_subset_inter_right _
      (union_subset (sierpinskiCylinder_subset_sierpinskiGasket [0, 1])
        (sierpinskiCylinder_subset_sierpinskiGasket [1, 0, 0])))⟩
  rw [closedBall_inter_eq_zero_union_one_zero hx (by linarith)]
  rintro y ⟨hy_ball, hy010⟩
  have hdist : dist y x ≤ d := Metric.mem_closedBall.mp hy_ball
  refine ⟨hy_ball, ?_⟩
  rcases hy010 with hy0 | hy10
  · rw [sierpinskiCylinder_eq_union_children [0]] at hy0
    dsimp only [List.cons_append, List.nil_append] at hy0
    rcases hy0 with (hy00 | hy01) | hy02
    · exfalso; have hs := sepPlus hy00 hx011; rw [dist_comm] at hs
      dsimp only [wordLinLo, wordLinHi, shiftPlus] at hs; linarith
    · exact Or.inl hy01
    · exfalso; have hs := sepZero hx011 hy02
      dsimp only [wordLinLo, wordLinHi, shiftZero] at hs; linarith
  · rw [sierpinskiCylinder_eq_union_children [1, 0]] at hy10
    dsimp only [List.cons_append, List.nil_append] at hy10
    rcases hy10 with (hy100 | hy101) | hy102
    · exact Or.inr hy100
    · exfalso; have hs := sepMinus hx011 hy101
      dsimp only [wordLinLo, wordLinHi, shiftMinus] at hs; linarith
    · exfalso; have hs := sepPlus hx011 hy102
      dsimp only [wordLinLo, wordLinHi, shiftPlus] at hs; linarith

/-- Barycenter $x_b = (1/2, \sqrt{3}/6)$ of the equilateral triangle $T$. -/
@[expose] noncomputable def sierpinskiBarycenter :
    EuclideanSpace ℝ (Fin 2) := euclideanVec2 (1 / 2) (Real.sqrt 3 / 6)
lemma sierpinskiBarycenter_def :
    sierpinskiBarycenter = euclideanVec2 (1 / 2) (Real.sqrt 3 / 6) := rfl
@[simp, grind =] lemma sierpinskiBarycenter_apply_zero : sierpinskiBarycenter 0 = 1 / 2 := rfl
@[simp, grind =] lemma sierpinskiBarycenter_apply_one :
    sierpinskiBarycenter 1 = Real.sqrt 3 / 6 := rfl
/-- Every altitude reflection $\pi_i$ ($i \in \{0, 1, 2\}$) fixes the barycenter $x_b$. -/
@[simp] theorem sierpinskiReflect_sierpinskiBarycenter (i : Fin 3) :
    sierpinskiReflect i sierpinskiBarycenter = sierpinskiBarycenter := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases fin3_eq i with rfl | rfl | rfl
  · refine ext_coord ?_ (by simp; ring)
    simp only [sierpinskiBarycenter_def, sierpinskiReflect_zero_apply, euclideanVec2_apply_zero,
      euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring
  · refine ext_coord ?_ (by simp; ring)
    simp only [sierpinskiBarycenter_def, sierpinskiReflect_one_apply, euclideanVec2_apply_zero,
      euclideanVec2_apply_one]; ring_nf; rw [hsq3]; ring
  · exact ext_coord (by simp; ring) rfl
/-- Every vertex $z_i$ lies at circumscribed radius $\sqrt{3}/3$ from the barycenter $x_b$. -/
@[simp] theorem dist_sierpinskiVertex_sierpinskiBarycenter (i : Fin 3) :
    dist (sierpinskiVertex i) sierpinskiBarycenter = Real.sqrt 3 / 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), sierpinskiBarycenter_def]
  rcases fin3_eq i with rfl | rfl | rfl
  · rw [sierpinskiVertex_zero, dist_sq_euclideanVec2]; ring_nf; rw [hsq3]; ring
  · rw [sierpinskiVertex_one, dist_sq_euclideanVec2]; ring_nf; rw [hsq3]; ring
  · rw [sierpinskiVertex_two, dist_sq_euclideanVec2]; ring
/-- Every point of the Sierpinski gasket $S$ lies at distance between $\sqrt{3}/12$ and
$\sqrt{3}/3$ from the barycenter $x_b$. -/
theorem dist_sierpinskiBarycenter_bounds :
    ∀ x ∈ sierpinskiGasket,
      Real.sqrt 3 / 12 ≤ dist x sierpinskiBarycenter ∧
        dist x sierpinskiBarycenter ≤ Real.sqrt 3 / 3 := by
  intro x hx; constructor
  · have hdecomp := hx; rw [sierpinskiGasket_eq_union_three] at hdecomp
    rcases hdecomp with (hx0 | hx1) | hx2
    · have hb := (wordSubtriangle_bounds hb_linPlus hs_linPlus
        (sierpinskiCylinder_subset_sierpinskiSubtriangle [0] hx0)).2
      dsimp only [wordLinHi, shiftPlus] at hb
      have hl := (le_abs_self _).trans (abs_linPlus_sub_le_dist sierpinskiBarycenter x)
      rw [dist_comm] at hl
      have hxb : linPlus sierpinskiBarycenter = Real.sqrt 3 / 3 := by
        dsimp [linPlus, sierpinskiBarycenter]; ring
      linarith
    · have hb := (wordSubtriangle_bounds hb_linMinus hs_linMinus
        (sierpinskiCylinder_subset_sierpinskiSubtriangle [1] hx1)).1
      dsimp only [wordLinLo, shiftMinus] at hb
      have hl := (le_abs_self _).trans (abs_linMinus_sub_le_dist x sierpinskiBarycenter)
      have hxb : linMinus sierpinskiBarycenter = Real.sqrt 3 / 6 := by
        dsimp [linMinus, sierpinskiBarycenter]; ring
      linarith
    · have hb := (wordSubtriangle_bounds hb_linZero hs_linZero
        (sierpinskiCylinder_subset_sierpinskiSubtriangle [2] hx2)).1
      dsimp only [wordLinLo, shiftZero] at hb
      have hl := (le_abs_self _).trans (abs_linZero_sub_le_dist x sierpinskiBarycenter)
      have hxb : linZero sierpinskiBarycenter = Real.sqrt 3 / 6 := rfl
      linarith
  · have hT_sub : sierpinskiTriangle ⊆
        Metric.closedBall sierpinskiBarycenter (Real.sqrt 3 / 3) := by
      refine convexHull_min (fun _ ⟨i, hi⟩ ↦ ?_) (convex_closedBall _ _)
      subst hi; rw [Metric.mem_closedBall, dist_sierpinskiVertex_sierpinskiBarycenter]
    exact Metric.mem_closedBall.mp (hT_sub (sierpinskiGasket_subset_sierpinskiTriangle hx))
/-- The midpoint $f_0(f_1(z_2)) = (3/8, \sqrt{3}/8)$ attains the minimum distance $\sqrt{3}/12$
from $S$ to the barycenter $x_b$. -/
theorem dist_sierpinskiSim_zero_one_vertex_two_sierpinskiBarycenter :
    dist (sierpinskiSim 0 (sierpinskiSim 1 (sierpinskiVertex 2))) sierpinskiBarycenter =
      Real.sqrt 3 / 12 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq_coord]
  simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
    sierpinskiVertex_two, sierpinskiBarycenter_apply_zero, sierpinskiBarycenter_apply_one,
    euclideanVec2_apply_zero, euclideanVec2_apply_one]
  ring_nf; rw [hsq3]; ring
end SymmetriesHomothetyAndSeparation

end Papers.arxiv_2301_08298
